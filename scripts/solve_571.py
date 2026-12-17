import math

from sympy import SparseMatrix, igcd

N = 571
# 曲线方程 (Cremona 571a1 / LMFDB 571.b1, |Ш| = 4):
# y^2 + a1*x*y + a3*y = x^3 + a2*x^2 + a4*x + a6
A1, A2, A3, A4, A6 = 0, -1, 1, -929, -10595


def compute_ap(p: int) -> int:
    pts = 1  # 无穷远点
    for x in range(p):
        rhs = (x**3 + A2 * x**2 + A4 * x + A6) % p
        for y in range(p):
            lhs = (y**2 + A1 * x * y + A3 * y) % p
            if lhs == rhs:
                pts += 1
    return p + 1 - pts


PRIMES = [2, 3, 5, 7]
AP_EXACT = {p: compute_ap(p) for p in PRIMES}
print("精确点计数算得 ap:", AP_EXACT)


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


# 用稀疏字典构建方程组
entries = {}
row_idx = 0


def add_eq(d: dict[int, int]):
    global row_idx
    d = {k: v for k, v in d.items() if v != 0}
    if d:
        for col, val in d.items():
            entries[(row_idx, col)] = val
        row_idx += 1


S, T, I = (0, -1, 1, 0), (0, -1, 1, -1), (-1, 0, 0, 1)

for x in range(N + 1):
    # 1. 偶对称: psi(I x) - psi(x) = 0
    ix = act_p1(I, x)
    if ix != x:
        add_eq({ix: 1, x: -1})
    # 2. 二项关系: psi(x) + psi(S x) = 0
    sx = act_p1(S, x)
    d = {x: 1}
    d[sx] = d.get(sx, 0) + 1
    add_eq(d)
    # 3. 三项关系: psi(x) + psi(T x) + psi(T^2 x) = 0
    tx = act_p1(T, x)
    t2x = act_p1(T, tx)
    d = {}
    for idx in (x, tx, t2x):
        d[idx] = d.get(idx, 0) + 1
    add_eq(d)

# 4. Hecke 特征方程: (T_l^* - a_l) psi = 0
for ell, a_ell in AP_EXACT.items():
    H_ell = heilbronn_merel(ell)
    for x in range(N + 1):
        d = {x: -a_ell}
        for M_mat in H_ell:
            mx = act_p1(M_mat, x)
            d[mx] = d.get(mx, 0) + 1
        add_eq(d)

print(f"正在求解 {row_idx} x {N + 1} 稀疏精确零空间...")
ns = SparseMatrix(row_idx, N + 1, entries).nullspace()
print(f"零空间维数: {len(ns)}")
assert len(ns) == 1, f"期望唯一 1 维特征直线，实际维数: {len(ns)}"

vec = ns[0]
lcm_den = math.lcm(*(val.q for val in vec))
int_vec = [int(val * lcm_den) for val in vec]
g_all = igcd(*int_vec)
psi = [v // g_all for v in int_vec]
if psi[N] < 0:
    psi = [-v for v in psi]

cusp_gcd = igcd(*(abs(psi[x]) for x in range(1, N)))
winding = abs(psi[N])
print(
    f"✅ 求解成功! global_gcd = {igcd(*psi)}, winding |ψ(∞)| = {winding}, cuspidalPeriodGcd = {cusp_gcd}"
)
print(f"✅ L(571.a1, 1) / Ω = {winding} / {2 * cusp_gcd} = {winding / (2 * cusp_gcd)}")
print("\ndef cocycle571a1Arr : Array ℤ :=\n  #[" + ", ".join(map(str, psi)) + "]")
