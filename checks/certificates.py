"""Exact checks of the algebra printed in the article (sympy, a few seconds).

Every line that starts with "ok" is an identity of polynomials or rational functions that was
verified symbolically. The script stops with an AssertionError if one of them fails.
"""
import sympy as sp

a, b, x, y = sp.symbols("a b x y", positive=True)


def ok(name, expr):
    assert sp.simplify(sp.together(expr)) == 0, name
    print("ok ", name)


def nonneg(name, expr, denominator):
    """`expr`, after a = 2 + x and b = 2 + y, equals (polynomial with coefficients >= 0) / denominator."""
    p = sp.expand(sp.cancel(sp.together((expr * denominator).subs({a: 2 + x, b: 2 + y}))))
    poly = sp.Poly(p, x, y)
    assert all(c >= 0 for c in poly.coeffs()), name
    print("ok ", name, " -> all", len(poly.coeffs()), "coefficients are nonnegative")
    return poly


D = a + b + 1
nu = a * b + 3 * a + b
omega = b + 3 * a * (b + 1) / (a + 1)
sigma = b * (omega - b)
Y = (a + 1) * (b + 1) / D
Ym = a * (b + 2) / D
s2 = a * (b + 2) / nu                       # s^2
tau2 = (b + 1) ** 2 / (b**2 * s2)

print("== induction step ==")
ok("S0/Y- = b^2 D", a * b**2 * (b + 2) / Ym - b**2 * D)
ok("S0 tau^2 = (b+1)^2 nu", a * b**2 * (b + 2) * tau2 - (b + 1) ** 2 * nu)
ok("S0 tau^2/Y = D (b^2 + omega)", a * b**2 * (b + 2) * tau2 / Y - D * (b**2 + omega))
ok("nu (1 - s^2) = D - 1", nu * (1 - s2) - (D - 1))
ok("Y^2/(Y- tau^2) = (a+1)^2 b^2/(D nu)", Y**2 / (Ym * tau2) - (a + 1) ** 2 * b**2 / (D * nu))

# D S0 J(Y) = sum_i G(w_i, u_i; q_i). Both sides depend on the data only through the sums below.
z, L2, Q = sp.symbols("z L2 Q")             # z = sum l h, L2 = sum l^2, Q = sum q^2 u + (b+1-q)^2 w
S0 = a * b**2 * (b + 2)
left = D * (S0 / Ym * (Y - 1 + 3 - L2 - z) - S0 * tau2 * ((2 - z) / Y - 2)) - nu * Q
right = (omega * D**2 * z - b**2 * D**2 * L2 - omega * 2 * b * D + 3 * b**2 * D) + nu * (2 * b * D + 3 * b**2 * D) - nu * Q
ok("D S0 J(Y) = sum G", left - right)
q = sp.symbols("q")
ok("(q-1)(2b+1-q) = b^2 - (b+1-q)^2", (q - 1) * (2 * b + 1 - q) - b**2 + (b + 1 - q) ** 2)

print("== one orbital ==")
w, u, s = sp.symbols("w u s", positive=True)


def G(w, u, q):
    return (w - 1) * (omega * u - b**2 * w) + nu * ((1 - q**2) * u + (q - 1) * (2 * b + 1 - q) * w)


qf = (b + 1) * w / (w + u)
v = u - b * w
ok("G at the free maximiser", G(w, u, qf) - sigma * (w - 1)
   - (sigma * (w - 1) ** 2 + omega * (w - 1) * v + nu * v**2 / (w + u)))
beta = omega / nu
qs = sp.symbols("qs")                       # qs^2 = 1 + beta (w - 1)
e = sp.expand(G(w, u, qs) - w * (2 * (b + 1) * nu * (qs - 1) - (omega + b**2) * (w - 1)))
ok("G at q^2 = 1 + beta (w - 1)", sp.expand(e).coeff(qs, 0) + sp.expand(e).coeff(qs, 1) * qs
   + sp.expand(e).coeff(qs, 2) * (1 + beta * (w - 1)))
qm = 1 + b * (1 - s)
K = b**2 * w * (D - w) + (omega * (w - 1) - nu * (qm**2 - 1)) * u
diff = sp.expand(sp.together(G(w, u, qm) - K))
ok("G at q_m", sp.simplify(diff.subs(s**2, s2)) if diff.has(s) else diff)
ok("nu (q_m^2 - 1)", sp.simplify((nu * (qm**2 - 1) - (2 * b * (b + 1) * nu * (1 - s) - b**2 * nu * (1 - s**2)))))

print("== parameters (a = 2 + x, b = 2 + y) ==")
E = b**2 * (3 * D - 2) + (3 * b + 2) * (D - 2) - sp.Rational(20, 9) * b * (b + 1) * (D - 1)
ok("nu - omega", nu - omega - a * ((a - 2) * b + 3 * a) / (a + 1))
Hp = 2 * (b + 1) * omega * (2 * nu - omega) / (4 * nu - 3 * omega) - omega - b**2
nonneg("4 nu - 3 omega > 0", 4 * nu - 3 * omega, a + 1)
P1 = nonneg("5 b^2 - H+ >= 0", (4 * nu - 3 * omega) * (5 * b**2 - Hp), (a + 1) ** 2)
P2 = nonneg("E - 5 b^2 >= 0", E - 5 * b**2, 9)
P3 = nonneg("(D+1) b^2 - 2 sigma >= 0", (D + 1) * b**2 - 2 * sigma, (a + 1) / b)
P4 = nonneg("(D+1) E - 2 D sigma >= 0", (D + 1) * E - 2 * D * sigma, 9 * (a + 1))


def table(P):
    dx, dy = P.degree(x), P.degree(y)
    return [[int(P.coeff_monomial(x**i * y**j)) for j in range(dy + 1)] for i in range(dx + 1)]


assert table(P1) == [[0, 504, 243, 0], [360, 1218, 618, 54], [267, 710, 374, 44], [40, 108, 60, 8]]
assert P2.as_expr().equals(24 + 29 * y + 27 * y**2 + 7 * y**3 + x * (60 + 35 * y + 7 * y**2))
assert P3.as_expr().equals(2 * x**2 + (12 + 5 * x + x**2) * y + (3 + x) * y**2)
assert table(P4) == [[432, 1026, 843, 234, 21], [648, 681, 440, 102, 7], [420, 314, 116, 14, 0], [60, 35, 7, 0, 0]]
print("ok  the four tables are the ones printed in the article")

print("== six particles ==")
lam, p, x1, d, c = sp.symbols("lam p x1 d c")
xb = (4 * (lam - 1) + p) / 3                # mean of tr Delta^2 over the three rotations
r = d**2 / (d + 1) ** 2
kap = (4 * d + 3) / (d + 1) ** 2
ok("average of (I)", 6 * (lam * (1 + xb / 2) - 4 + (p - xb) / 2) - (lam + 2) * (p + 4 * lam - 10))
cb = (p - xb) / 4
ok("mean of c", cb - (p - 2 * lam + 2) / 6)
ok("average of (III)", ((p + xb) / 4 - (lam - 1 + cb) * (r * lam - 1) - kap * lam)
   - ((lam - 1) * (2 - r * lam) + cb * (3 - r * lam) - kap * lam))
ok("bound for six particles", (lam - 1) * (2 - r * lam) + (2 - lam) * (3 - r * lam) - kap * lam
   - (4 - 2 * (d + 2) / (d + 1) * lam))
k = 1 / (d + 1)
ok("kappa", 6 * k - (2 * d + 3) * k**2 - kap)

print("== consecutive degrees ==")
n, m, kk = sp.symbols("n m k", integer=True, positive=True)


def Phi(A, B, C):
    f = sp.factorial
    return f(A + B) * f(A + C) * f(B + C) / (f(A) * f(B) * f(C) * f(A + B + C))


for A in range(1, 7):
    for B in range(0, 7):
        for C in range(0, 7):
            nn, mm = A + B, A + B + C
            assert Phi(A, B, C) == sp.Rational(nn * (mm - nn + A), A * mm) * Phi(A - 1, B, C)
            assert Phi(A, B, C) == Phi(B, A, C) == Phi(A, C, B)
            assert Phi(A, B, C) >= Phi(A - 1, B, C)
print("ok  Yang's values satisfy the recursion exactly (all a <= 6, b, c <= 6)")
print("all checks passed")
