import math

from sympy import SparseMatrix, igcd

# 最小秩 2 椭圆曲线 389.a1: y^2 + y = x^3 + x^2 - 2x (N = 389, g = 32, r = 2)
N = 389
A1, A2, A3, A4, A6 = 0, 1, 1, -2, 0


def compute_ap(p: int) -> int:
    pts = 1
    for x in range(p):
        rhs = (x**3 + A2 * x**2 + A4 * x + A6) % p
        for y in range(p):
            lhs = (y**2 + A1 * x * y + A3 * y) % p
            if lhs == rhs:
                pts += 1
    return p + 1 - pts


PRIMES = [2, 3, 5, 7, 11]
AP_EXACT = {p: compute_ap(p) for p in PRIMES}
print("389.a1 精确 ap:", AP_EXACT)  # {2: -2, 3: -2, 5: -3, 7: -5, 11: -4}


def mk_p1(c: int, d: int) -> int:
    c_mod, d_mod = c % N, d % N
    if c_mod == 0:
        return N
    return (d_mod * pow(c_mod, N - 2, N)) % N


def lift_p1(x: int) -> tuple[int, int]:
    return (1, x) if x < N else (0, 1)


def act_p1(M: tuple[int, int, int, int], x: int) -> int:
    u, v = lift_p1(x)
    a, b, c, d = M
    return mk_p1(u * a + v * c, u * b + v * d)


def heilbronn_merel(n: int) -> list[tuple[int, int, int, int]]:
    mats = []
    for a in range(1, n + 1):
        for b in range(a):
            if b == 0:
                if n % a == 0:
                    d = n // a
                    for c in range(d):
                        mats.append((a, 0, c, d))
            else:
                for c in range(n):
                    num = n + b * c
                    if num % a == 0:
                        d = num // a
                        if c < d:
                            mats.append((a, b, c, d))
    return mats


def solve_cocycle(sign: int) -> list[int]:
    """sign = +1 求偶闭链 ψ⁺; sign = -1 求奇闭链 ψ⁻"""
    entries = {}
    row_idx = 0

    def add_eq(d: dict[int, int]):
        nonlocal row_idx
        d = {k: v for k, v in d.items() if v != 0}
        if d:
            for col, val in d.items():
                entries[(row_idx, col)] = val
            row_idx += 1

    S, T, I = (0, -1, 1, 0), (0, -1, 1, -1), (-1, 0, 0, 1)
    for x in range(N + 1):
        # ι 对称性: ψ(I x) - sign * ψ(x) = 0
        ix = act_p1(I, x)
        d_sym = {ix: 1}
        d_sym[x] = d_sym.get(x, 0) - sign
        add_eq(d_sym)
        # 二项关系: ψ(x) + ψ(S x) = 0
        sx = act_p1(S, x)
        d2 = {x: 1}
        d2[sx] = d2.get(sx, 0) + 1
        add_eq(d2)
        # 三项关系: ψ(x) + ψ(T x) + ψ(T^2 x) = 0
        tx = act_p1(T, x)
        t2x = act_p1(T, tx)
        d3 = {}
        for idx in (x, tx, t2x):
            d3[idx] = d3.get(idx, 0) + 1
        add_eq(d3)

    for ell, a_ell in AP_EXACT.items():
        H_ell = heilbronn_merel(ell)
        for x in range(N + 1):
            d_h = {x: -a_ell}
            for M_mat in H_ell:
                mx = act_p1(M_mat, x)
                d_h[mx] = d_h.get(mx, 0) + 1
            add_eq(d_h)

    ns = SparseMatrix(row_idx, N + 1, entries).nullspace()
    assert len(ns) == 1, f"sign={sign} 期望 1 维，实际 {len(ns)} 维"
    vec = ns[0]
    lcm_den = math.lcm(*(val.q for val in vec))
    int_vec = [int(val * lcm_den) for val in vec]
    g_all = igcd(*int_vec)
    psi = [v // g_all for v in int_vec]
    # 规范首个非零元素为正
    for v in psi:
        if v != 0:
            if v < 0:
                psi = [-u for u in psi]
            break
    return psi


psi_plus = solve_cocycle(+1)
psi_minus = solve_cocycle(-1)

print(
    f"✅ ψ⁺ 求解成功! winding ψ⁺(∞) = {psi_plus[N]}, ψ⁺(0) = {psi_plus[0]}, cusp_gcd = {igcd(*(abs(v) for v in psi_plus[1:N]))}"
)
print(
    f"✅ ψ⁻ 求解成功! winding ψ⁻(∞) = {psi_minus[N]}, ψ⁻(0) = {psi_minus[0]}, cusp_gcd = {igcd(*(abs(v) for v in psi_minus))}"
)

# 计算二维克利福德外积矩阵 (ψ⁺(x) ψ⁻(y) - ψ⁻(x) ψ⁺(y)) 的全局本原 GCD!
wedge_gcd = 0
for x in range(1, 40):
    for y in range(x + 1, 40):
        w = abs(psi_plus[x] * psi_minus[y] - psi_minus[x] * psi_plus[y])
        wedge_gcd = igcd(wedge_gcd, w)
print(f"🔥 二阶模符号鞋带楔积 (ψ⁺ ∧ ψ⁻) 非退化! 前40分量外积 GCD = {wedge_gcd}")

print(
    "\ndef cocycle389a1PlusArr : Array ℤ :=\n  #[" + ", ".join(map(str, psi_plus)) + "]"
)
print(
    "\ndef cocycle389a1MinusArr : Array ℤ :=\n  #["
    + ", ".join(map(str, psi_minus))
    + "]"
)
