"""Finite controls only. Pure Python 3, no external packages or input files."""
from functools import lru_cache
from fractions import Fraction as F


def require(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


@lru_cache(None)
def phi(n):
    """Low coefficients first, by exact division of X^n - 1."""
    require(1 <= n <= 168, n)
    a = [-1] + [0] * (n - 1) + [1]
    for k in range(1, n):
        if n % k:
            continue
        f = phi(k)
        q = [0] * (len(a) - len(f) + 1)
        for j in range(len(q) - 1, -1, -1):
            q[j] = a[j + len(f) - 1]
            for i, v in enumerate(f):
                a[i+j] -= v * q[j]
        require(not any(a), (n, k))
        a = q
    return tuple(a)


def cosine_table(m):
    """2 cos(j pi/m) as coordinate vectors in Z[X]/Phi_(2m)."""
    f = phi(2*m)
    a = [1] + [0] * (len(f) - 2)
    powers = []
    for _ in range(2*m):
        powers.append(a)
        a = [u - a[-1]*v for u, v in zip([0] + a[:-1], f)]
    require(a == powers[0], "period")
    return [tuple(u+v for u, v in zip(powers[j], powers[-j]))
            for j in range(2*m)]


def predicted(n, m):
    # Coordinates b,c,L in pi/n, d in pi/m. All signs and orders.
    s = m // n
    rows = {(0, 0, L, L*s) for L in range(1, n)}
    for t in range(1-n//2, n//2):
        if t:
            rows.update(((t, 0, n//2, m//2), (0, t, n//2, m//2)))
    if n % 4 == 0 and m % 3 == 0:
        for t in (-n//4, n//4):
            for L, d in ((n//4, m//3), (3*n//4, 2*m//3)):
                rows.update(((t, 0, L, d), (0, t, L, d)))
            rows.add((t, t, n//2, m//3))
            rows.add((t, -t, n//2, 2*m//3))
    return rows


def grid(n, m):
    require(2 <= n <= m <= 84 and n % 2 == 0 and m % n == 0, (n, m))
    s = m // n
    w = cosine_table(m)
    targets = {tuple(4*v for v in w[d]): d for d in range(1, m)}
    require(len(targets) == m - 1, "distinct cosine values")
    # 4 C(d) = 2[C(b-c)-C(b+c)] + sum C(b +/- c +/- L).
    # Precompute C(x+L)+C(x-L) including the factor-free endpoints x=0.
    def C(j):
        return w[(s*j) % (2*m)]
    pairs = {(x, L): tuple(u+v for u, v in zip(C(x+L), C(x-L)))
             for x in range(n) for L in range(1, n)}
    found = set()
    for b in range(1-n//2, n//2):
        for c in range(1-n//2, n//2):
            x, y = abs(b-c), abs(b+c)
            diff = [2*(u-v) for u, v in zip(C(x), C(y))]
            for L in range(1, n):
                rhs = tuple(t+u+v for t, u, v in
                            zip(diff, pairs[x, L], pairs[y, L]))
                if rhs in targets:
                    found.add((b, c, L, targets[rhs]))
    if n == m == 12:
        # Editors' examples and deliberate false sign/supplement variants.
        for row in [(0,3,3,4), (0,3,9,8), (3,3,6,4), (3,-3,6,8)]:
            require(row in found, row)
        for row in [(0,3,9,4), (3,-3,6,4), (3,3,3,4)]:
            require(row not in found, row)
    expected = predicted(n, m)
    require(found == expected, sorted(found ^ expected)[:10])
    genuine = sum(bool(b*c) and 2*L != n for b, c, L, d in found)
    exceptional = sum(bool(b or c) and (bool(b*c) or 2*L != n)
                      for b, c, L, d in found)
    print(f"N={n}, M={m}, triples={(n-1)**3}, total={len(found)}, "
          f"nontrivial={exceptional}, general={genuine}")


def area_control():
    # Isosceles right triangle with equal legs a. The opposite side d
    # has cos(d)=cos(a)^2. The base angle A has
    # cos(A)^2 = cos(a)^2 (1-cos(d))^2 / (sin(a)^2 sin(d)^2).
    for a, x, expected in [(90, F(0), F(-2)), (45, F(1,2), F(-2,3))]:
        cos_A_sq = x*(1-x)**2 / ((1-x)*(1-x*x))
        twice_cos_2A = 4*cos_A_sq - 2
        require(twice_cos_2A == expected, a)
        print(f"right isosceles legs={a} degrees, 2 cos(2A)={twice_cos_2A}")


def modular_control():
    """Test the mod-2 screen for two tuples at N=12, in Z[zeta_24]."""
    w = cosine_table(12)
    for L in (6, 3):
        # b=c=3, d=4 in units of pi/12. Direct signed expansion.
        residual = tuple(4*d - 2*u + 2*v - p - q - r - s
                         for d, u, v, p, q, r, s in
                         zip(w[4], w[0], w[6], w[6+L], w[6-L], w[L], w[-L]))
        require(all(t % 2 == 0 for t in residual), "mod 2 filter")
        expected = tuple(0 if L == 6 else -2*t for t in w[3])
        require(residual == expected, "direct residual")
        require(all(t % 4 == 0 for t in residual) == (L == 6), "mod 4 filter")
        print(f"L={L*15} degrees, residual in power basis={residual}")


if __name__ == "__main__":
    require(phi(4) == (1,0,1) and phi(12) == (1,0,-1,0,1), "Phi control")
    area_control()
    modular_control()
    for n, m in [(12,12), (24,24), (28,84), (60,60)]:
        grid(n,m)
