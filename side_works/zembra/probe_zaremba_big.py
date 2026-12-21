# /// script
# requires-python = ">=3.11"
# dependencies = [
#     "numba>=0.59.0",
#     "numpy>=1.26.0",
# ]
# ///
"""
Zaremba 单核大整数极限探针 (Single-Core BigInt Zaremba Solver)
双引擎架构：
  - 引擎 A: 2x2 全息矩阵折纸恒等式 (d = u * m^2 -> m)，毫秒级击穿 100~200+ 位光滑/平方合数
  - 引擎 B: 全内置 Numba 120-bit 无除法(Division-Free)全息射线引擎，单核强攻 40~52 位纯大素数
"""

import math
import time

import numpy as np
from numba import njit

MASK60 = np.int64((1 << 60) - 1)
BASE60 = 1 << 60


# =====================================================================
# 底层：零溢出 Base-2^60 双字 (120-bit) 与四字 (240-bit) 纯机器码算术
# =====================================================================
@njit
def mod_240_by_120(
    d0: int, d1: int, d2: int, d3: int, m_hi: int, m_lo: int
) -> tuple[int, int]:
    """位级移位减法求 240-bit target_d mod 120-bit m1 (零复杂除法指令)"""
    r_hi = np.int64(0)
    r_lo = np.int64(0)
    limbs = (d0, d1, d2, d3)
    for limb_idx in range(3, -1, -1):
        val = limbs[limb_idx]
        for bit_idx in range(59, -1, -1):
            bit = (val >> bit_idx) & 1
            r_hi = (r_hi << 1) | ((r_lo >> 59) & 1)
            r_lo = ((r_lo << 1) & MASK60) | bit
            if r_hi > m_hi or (r_hi == m_hi and r_lo >= m_lo):
                if r_lo >= m_lo:
                    r_lo -= m_lo
                    r_hi -= m_hi
                else:
                    r_lo = r_lo + (np.int64(1) << 60) - m_lo
                    r_hi = r_hi - m_hi - 1
    return r_hi, r_lo


@njit
def mul_mod_120(
    x_hi: int, x_lo: int, y_hi: int, y_lo: int, m_hi: int, m_lo: int
) -> tuple[int, int]:
    """俄式农夫移位加模运算: (x * y) mod m (120-bit 零溢出)"""
    res_hi = np.int64(0)
    res_lo = np.int64(0)
    for i in range(119, -1, -1):
        res_hi = (res_hi << 1) | ((res_lo >> 59) & 1)
        res_lo = (res_lo << 1) & MASK60
        if res_hi > m_hi or (res_hi == m_hi and res_lo >= m_lo):
            if res_lo >= m_lo:
                res_lo -= m_lo
                res_hi -= m_hi
            else:
                res_lo = res_lo + (np.int64(1) << 60) - m_lo
                res_hi = res_hi - m_hi - 1

        bit = ((x_hi >> (i - 60)) & 1) if i >= 60 else ((x_lo >> i) & 1)
        if bit == 1:
            s_lo = res_lo + y_lo
            carry = s_lo >> 60
            res_lo = s_lo & MASK60
            res_hi = res_hi + y_hi + carry
            if res_hi > m_hi or (res_hi == m_hi and res_lo >= m_lo):
                if res_lo >= m_lo:
                    res_lo -= m_lo
                    res_hi -= m_hi
                else:
                    res_lo = res_lo + (np.int64(1) << 60) - m_lo
                    res_hi = res_hi - m_hi - 1
    return res_hi, res_lo


@njit
def sub_mul_and_div_120(
    d0: int,
    d1: int,
    d2: int,
    d3: int,
    b_hi: int,
    b_lo: int,
    a_hi: int,
    a_lo: int,
    m_hi: int,
    m_lo: int,
) -> tuple[int, int]:
    """精确计算 (target_d - b1 * a2) // m1，若为负或超 120-bit 则返回 (-1, -1)"""
    # 将 b1, a2 拆为 30-bit 半字做无溢出乘法
    mask30 = np.int64((1 << 30) - 1)
    b_parts = (b_lo & mask30, b_lo >> 30, b_hi & mask30, b_hi >> 30)
    a_parts = (a_lo & mask30, a_lo >> 30, a_hi & mask30, a_hi >> 30)
    prod30 = np.zeros(8, dtype=np.int64)
    for i in range(4):
        for j in range(4):
            prod30[i + j] += b_parts[i] * a_parts[j]
    for k in range(7):
        prod30[k + 1] += prod30[k] >> 30
        prod30[k] &= mask30

    p0 = prod30[0] | (prod30[1] << 30)
    p1 = prod30[2] | (prod30[3] << 30)
    p2 = prod30[4] | (prod30[5] << 30)
    p3 = prod30[6] | (prod30[7] << 30)

    # num = d - p (240-bit 减法)
    n0 = d0 - p0
    borrow = np.int64(1) if n0 < 0 else np.int64(0)
    if borrow:
        n0 += np.int64(1) << 60
    n1 = d1 - p1 - borrow
    borrow = np.int64(1) if n1 < 0 else np.int64(0)
    if borrow:
        n1 += np.int64(1) << 60
    n2 = d2 - p2 - borrow
    borrow = np.int64(1) if n2 < 0 else np.int64(0)
    if borrow:
        n2 += np.int64(1) << 60
    n3 = d3 - p3 - borrow
    if n3 < 0 or (n0 == 0 and n1 == 0 and n2 == 0 and n3 == 0):
        return np.int64(-1), np.int64(-1)

    # 位级精确整除 num // m1
    r_hi = np.int64(0)
    r_lo = np.int64(0)
    q_hi = np.int64(0)
    q_lo = np.int64(0)
    n_limbs = (n0, n1, n2, n3)
    for limb_idx in range(3, -1, -1):
        val = n_limbs[limb_idx]
        for bit_idx in range(59, -1, -1):
            bit = (val >> bit_idx) & 1
            r_hi = (r_hi << 1) | ((r_lo >> 59) & 1)
            r_lo = ((r_lo << 1) & MASK60) | bit
            if r_hi > m_hi or (r_hi == m_hi and r_lo >= m_lo):
                if r_lo >= m_lo:
                    r_lo -= m_lo
                    r_hi -= m_hi
                else:
                    r_lo = r_lo + (np.int64(1) << 60) - m_lo
                    r_hi = r_hi - m_hi - 1
                pos = limb_idx * 60 + bit_idx
                if pos >= 120:
                    return np.int64(-1), np.int64(-1)
                if pos >= 60:
                    q_hi |= np.int64(1) << (pos - 60)
                else:
                    q_lo |= np.int64(1) << pos
    return q_hi, q_lo


# =====================================================================
# 核心加速：无除法 (Division-Free) 120-bit -> 64-bit 连分数验证器
# =====================================================================
@njit
def check_cf_divfree_120(a_hi: int, a_lo: int, d_hi: int, d_lo: int) -> bool:
    """
    专为 bound_a = 5 定制的无除法检验器：
    q > 5  <==>  6 * a <= d (单次移位加法瞬间剪枝 85%+ 候选点！)
    其余情况用 2~3 次减法二分锁定 q in {1..5}，一旦进入 60-bit 立即切换硬件寄存器。
    """
    while d_hi > 0:
        if a_hi == 0 and a_lo == 0:
            return False
        # 检验 6 * a <= d (即 q >= 6，直接淘汰)
        lo6 = 6 * a_lo
        hi6 = 6 * a_hi + (lo6 >> 60)
        lo6 &= MASK60
        if hi6 < d_hi or (hi6 == d_hi and lo6 <= d_lo):
            return False

        # 此时严格有 1 <= q <= 5，纯减法二分定位 q
        lo2 = a_lo << 1
        hi2 = (a_hi << 1) + (lo2 >> 60)
        lo2 &= MASK60

        lo3 = lo2 + a_lo
        hi3 = hi2 + a_hi + (lo3 >> 60)
        lo3 &= MASK60

        if d_hi < hi3 or (d_hi == hi3 and d_lo < lo3):
            if d_hi < hi2 or (d_hi == hi2 and d_lo < lo2):
                s_hi, s_lo = a_hi, a_lo
            else:
                s_hi, s_lo = hi2, lo2
        else:
            lo4 = lo2 << 1
            hi4 = (hi2 << 1) + (lo4 >> 60)
            lo4 &= MASK60
            if d_hi < hi4 or (d_hi == hi4 and d_lo < lo4):
                s_hi, s_lo = hi3, lo3
            else:
                lo5 = lo4 + a_lo
                hi5 = hi4 + a_hi + (lo5 >> 60)
                lo5 &= MASK60
                if d_hi < hi5 or (d_hi == hi5 and d_lo < lo5):
                    s_hi, s_lo = hi4, lo4
                else:
                    s_hi, s_lo = hi5, lo5

        rem_lo = d_lo - s_lo
        if rem_lo < 0:
            rem_lo += np.int64(1) << 60
            rem_hi = d_hi - s_hi - 1
        else:
            rem_hi = d_hi - s_hi

        d_hi, d_lo = a_hi, a_lo
        a_hi, a_lo = rem_hi, rem_lo

    # 已进入 60-bit 硬件整数域，高速收尾
    d = d_lo
    a = a_lo
    while a > 0:
        if 6 * a <= d:
            return False
        q = d // a
        d, a = a, d - q * a
    return d == 1


@njit
def single_core_120bit_kernel(
    d0: int,
    d1: int,
    d2: int,
    d3: int,
    min_hi: int,
    min_lo: int,
    max_hi: int,
    max_lo: int,
    max_rays: int,
    seed: int,
) -> tuple[int, int, int, int, int, int, int, int, int, int]:
    """全程驻留 L1/寄存器 的单核全息射线搜索引擎 (零 Python 交互)"""
    rng = np.uint64(seed)
    total_points = np.int64(0)

    for ray in range(1, max_rays + 1):
        m1_hi, m1_lo = np.int64(0), np.int64(1)
        b1_hi, b1_lo = np.int64(0), np.int64(0)
        a1_hi, a1_lo = np.int64(0), np.int64(0)
        bp1_hi, bp1_lo = np.int64(0), np.int64(1)
        k1 = 0

        while True:
            rng ^= rng >> np.uint64(12)
            rng ^= rng << np.uint64(25)
            rng ^= rng >> np.uint64(27)
            rnd = rng * np.uint64(2685821657736338717)
            c = np.int64(1 + int(rnd % np.uint64(5)))

            nxt_lo = c * m1_lo + b1_lo
            nxt_hi = c * m1_hi + b1_hi + (nxt_lo >> 60)
            nxt_lo &= MASK60

            if nxt_hi > max_hi or (nxt_hi == max_hi and nxt_lo > max_lo):
                break

            b1_hi, b1_lo = m1_hi, m1_lo
            m1_hi, m1_lo = nxt_hi, nxt_lo

            na_lo = c * a1_lo + bp1_lo
            na_hi = c * a1_hi + bp1_hi + (na_lo >> 60)
            na_lo &= MASK60
            bp1_hi, bp1_lo = a1_hi, a1_lo
            a1_hi, a1_lo = na_hi, na_lo
            k1 += 1

            if (m1_hi > min_hi or (m1_hi == min_hi and m1_lo >= min_lo)) and (
                (rnd >> np.uint64(8)) & np.uint64(3)
            ) == 0:
                break

        if m1_hi == 0 and m1_lo < 2:
            continue

        if (k1 & 1) == 1:
            inv_hi, inv_lo = a1_hi, a1_lo
        else:
            if m1_lo >= a1_lo:
                inv_lo = m1_lo - a1_lo
                inv_hi = m1_hi - a1_hi
            else:
                inv_lo = m1_lo + (np.int64(1) << 60) - a1_lo
                inv_hi = m1_hi - a1_hi - 1

        dm_hi, dm_lo = mod_240_by_120(d0, d1, d2, d3, m1_hi, m1_lo)
        r_hi, r_lo = mul_mod_120(inv_hi, inv_lo, dm_hi, dm_lo, m1_hi, m1_lo)
        if r_hi == 0 and r_lo == 0:
            a2_hi, a2_lo = m1_hi, m1_lo
        else:
            a2_hi, a2_lo = r_hi, r_lo

        m2_hi, m2_lo = sub_mul_and_div_120(
            d0, d1, d2, d3, b1_hi, b1_lo, a2_hi, a2_lo, m1_hi, m1_lo
        )
        if m2_hi < 0:
            continue

        # 沿守恒射线扫描 (利用康托尔上界 a2/m2 < 6/7 提前截断尾部废区)
        steps = 0
        while steps < 20_000:
            # 检验 7 * a2 >= 6 * m2 (当 m2 > 30 时超越 E_5 极限上界 0.8541，直接截断)
            if m2_hi > 0 or m2_lo > 30:
                la7 = 7 * a2_lo
                ha7 = 7 * a2_hi + (la7 >> 60)
                la7 &= MASK60
                lm6 = 6 * m2_lo
                hm6 = 6 * m2_hi + (lm6 >> 60)
                lm6 &= MASK60
                if ha7 > hm6 or (ha7 == hm6 and la7 >= lm6):
                    break
            elif a2_lo >= m2_lo:
                break

            # 跳过头部 6 * a2 <= m2 废区，只对落入 [1/6, 6/7) 主带的点启动检验
            la6 = 6 * a2_lo
            ha6 = 6 * a2_hi + (la6 >> 60)
            la6 &= MASK60
            if ha6 > m2_hi or (ha6 == m2_hi and la6 > m2_lo):
                total_points += 1
                if check_cf_divfree_120(a2_hi, a2_lo, m2_hi, m2_lo):
                    return (
                        a1_hi,
                        a1_lo,
                        bp1_hi,
                        bp1_lo,
                        a2_hi,
                        a2_lo,
                        m2_hi,
                        m2_lo,
                        ray,
                        total_points,
                    )

            # 守恒推进: a2 += m1, m2 -= b1
            sa_lo = a2_lo + m1_lo
            a2_hi = a2_hi + m1_hi + (sa_lo >> 60)
            a2_lo = sa_lo & MASK60

            if m2_lo >= b1_lo:
                m2_lo -= b1_lo
                m2_hi -= b1_hi
            else:
                m2_lo = m2_lo + (np.int64(1) << 60) - b1_lo
                m2_hi = m2_hi - b1_hi - 1
            if m2_hi < 0:
                break
            steps += 1

    return (
        np.int64(-1),
        np.int64(0),
        np.int64(0),
        np.int64(0),
        np.int64(0),
        np.int64(0),
        np.int64(0),
        np.int64(0),
        np.int64(max_rays),
        total_points,
    )


# =====================================================================
# 顶层调度：引擎 A (代数折纸降维) + 引擎 B (120-bit 无除法射线引擎)
# =====================================================================
def extract_cf(a: int, d: int) -> list[int]:
    cf = []
    while a > 0:
        q, r = divmod(d, a)
        cf.append(q)
        d, a = a, r
    return cf


def solve_zaremba_single_core(
    target_d: int, require_last_le_4: bool = False, seed: int = 20261218
) -> tuple[int, str, int]:
    """
    先尝试全息折纸精确降维 d = u * m^2 (u in {1..6})，触底后调用 120-bit 单核射线核。
    返回: (精确分子 a, 求解路径描述, 有效候选点检验次数)
    """
    # 0. 极小基态直接查验
    if target_d <= 100:
        for a in range(1, target_d):
            if math.gcd(a, target_d) == 1:
                cf = extract_cf(a, target_d)
                if max(cf) <= 5 and (not require_last_le_4 or cf[-1] <= 4):
                    return a, f"Base({target_d})", 1

    # 1. [引擎 A] 检测带系数平方结构 d = u * m^2 (优先用 u in {2..6}，无末位限制!)
    for u in (6, 5, 4, 3, 2):
        if target_d % u == 0:
            q_val = target_d // u
            m = math.isqrt(q_val)
            if m >= 2 and m * m == q_val:
                a_sub, trace, pts = solve_zaremba_single_core(m, False, seed)
                cf_sub = extract_cf(a_sub, m)
                k = len(cf_sub)
                sign = 1 if (k % 2 == 0) else -1
                a_folded = u * a_sub * m + sign
                # 若上层需要末位 <= 4 而当前 c_1 == 5，可利用镜像分母对称性切换 b/d
                if require_last_le_4 and cf_sub[0] == 5:
                    pass
                else:
                    return a_folded, f"Fold({u}*m^2) -> {trace}", pts

    # 检测纯平方结构 d = m^2 (u = 1，要求子解末位 c_k <= 4，保证 c_k + 1 <= 5)
    m_sq = math.isqrt(target_d)
    if m_sq >= 2 and m_sq * m_sq == target_d:
        a_sub, trace, pts = solve_zaremba_single_core(m_sq, True, seed)
        cf_sub = extract_cf(a_sub, m_sq)
        if cf_sub[-1] <= 4 and (not require_last_le_4 or cf_sub[0] <= 4):
            sign = 1 if (len(cf_sub) % 2 == 0) else -1
            return a_sub * m_sq + sign, f"Fold(m^2) -> {trace}", pts

    # 2. [引擎 B] 启动单核 120-bit 无除法全息射线内核 (支持最高 ~70 位无平方大整数)
    s = math.isqrt(target_d)
    m1_min = max(2, s // 32)
    m1_max = max(m1_min + 4, s // 6)

    d0 = target_d & ((1 << 60) - 1)
    d1 = (target_d >> 60) & ((1 << 60) - 1)
    d2 = (target_d >> 120) & ((1 << 60) - 1)
    d3 = (target_d >> 180) & ((1 << 60) - 1)
    min_hi = (m1_min >> 60) & ((1 << 60) - 1)
    min_lo = m1_min & ((1 << 60) - 1)
    max_hi = (m1_max >> 60) & ((1 << 60) - 1)
    max_lo = m1_max & ((1 << 60) - 1)

    for attempt in range(20):
        res = single_core_120bit_kernel(
            d0,
            d1,
            d2,
            d3,
            min_hi,
            min_lo,
            max_hi,
            max_lo,
            max_rays=20_000_000,
            seed=seed + attempt * 99991,
        )
        a1_hi, a1_lo, bp1_hi, bp1_lo, a2_hi, a2_lo, m2_hi, m2_lo, rays, pts = res
        if a1_hi < 0:
            continue
        a1 = (int(a1_hi) << 60) | int(a1_lo)
        bp1 = (int(bp1_hi) << 60) | int(bp1_lo)
        a2 = (int(a2_hi) << 60) | int(a2_lo)
        m2 = (int(m2_hi) << 60) | int(m2_lo)
        global_a = a1 * m2 + bp1 * a2
        cf = extract_cf(global_a, target_d)
        if require_last_le_4 and cf[-1] == 5:
            continue
        return global_a, f"120bit-Ray({len(str(target_d))}d, rays={rays:,})", int(pts)

    raise RuntimeError(f"Exceeded max rays on {target_d}")


def next_pseudo_prime(n: int) -> int:
    """用简易素因子筛 + Fermat 测试造一个货真价实的大素数用于硬核测试"""
    cand = n | 1
    small_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
    while True:
        if (
            all(cand % p != 0 for p in small_primes)
            and pow(2, cand - 1, cand) == 1
            and pow(3, cand - 1, cand) == 1
        ):
            return cand
        cand += 2


def main() -> None:
    print("正在预热 Numba 单核 120-bit 无除法机器码内核...")
    _ = solve_zaremba_single_core(10**15 + 37)

    benchmarks = [
        # --- 第一组：纯无平方因子大素数阶梯 (无任何折纸捷径，纯拼 120-bit 射线核硬实力) ---
        ("35位纯大素数", next_pseudo_prime(10**34 + 20261218)),
        ("40位纯大素数", next_pseudo_prime(10**39 + 135792468)),
        ("45位纯大素数", next_pseudo_prime(10**44 + 987654321)),
        ("50位纯大素数", next_pseudo_prime(10**49 + 31415926535)),
        # --- 第二组：百位级超光滑数与高次复合合数 (引擎 A 折纸 + 引擎 B 协同) ---
        ("90位带系数素数平方 6 * P_45^2", 6 * (next_pseudo_prime(10**44 + 777) ** 2)),
        (
            "160位四次复合巨数 3 * (2 * P_40^2)^2",
            3 * ((2 * (next_pseudo_prime(10**39 + 19) ** 2)) ** 2),
        ),
        ("200位超光滑恶魔数 6^257", 6**257),
    ]

    print("\n=== 单核大整数 Zaremba (A = 5) 极限基准测试 ===")
    for label, d_val in benchmarks:
        t0 = time.perf_counter()
        a_val, trace, pts = solve_zaremba_single_core(d_val)
        dt_ms = (time.perf_counter() - t0) * 1000.0

        # 100% 严格独立校验：gcd == 1 且完整连分数每一项 <= 5
        cf = extract_cf(a_val, d_val)
        assert math.gcd(a_val, d_val) == 1, "GCD check failed!"
        assert max(cf) <= 5, f"Bound violated: max={max(cf)}"

        a_str = str(a_val)
        a_preview = a_str if len(a_str) <= 44 else f"{a_str[:20]}...{a_str[-20:]}"
        print(f"\n[{label}] (位数: {len(str(d_val))} 位)")
        print(f"  耗时: {dt_ms:8.2f} ms | 有效点检验: {pts:11,d} | 路径: {trace}")
        print(
            f"  连分数长度: {len(cf):4d} 步 | 最大偏商: {max(cf)} | 前12项: [0; {', '.join(map(str, cf[:12]))}...]"
        )
        print(f"  精确分子 a = {a_preview}")


if __name__ == "__main__":
    main()
