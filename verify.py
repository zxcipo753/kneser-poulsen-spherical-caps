"""Exact algebra and rational witnesses for the spherical cap comparison.

Every CLI selection runs the entire certificate. No data files are used.
Polynomial equalities are coefficient comparisons over the rationals.
"""
import argparse
import json
from fractions import Fraction as F
from math import comb, factorial


class Rejection(ValueError):
    """A proposed certificate violates the specified predicate."""


def require(condition, reason):
    if not condition:
        raise Rejection(reason)


class Poly:
    """Sparse polynomials with sorted tuples of variable names as monomials."""

    def __init__(self, data):
        if isinstance(data, dict):
            self.terms = {key: value for key, value in data.items() if value}
        elif isinstance(data, (int, F)):
            self.terms = {(): data} if data else {}
        else:
            raise TypeError("Expected rational scalar or coefficient dictionary")

    def __eq__(self, other):
        return self.terms == poly(other).terms

    def __neg__(self):
        return Poly({key: -a for key, a in self.terms.items()})

    def __add__(self, other):
        data = dict(self.terms)
        for key, a in poly(other).terms.items():
            data[key] = data.get(key, 0) + a
        return Poly(data)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) + (-self)

    def __mul__(self, other):
        data = {}
        for i, a in self.terms.items():
            for j, b in poly(other).terms.items():
                key = tuple(sorted(i + j))
                data[key] = data.get(key, 0) + a * b
        return Poly(data)

    __rmul__ = __mul__

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, "Polynomial exponent must be natural")
        result = Poly(1)
        for _ in range(n):
            result = result * self
        return result

    def d(self, name):
        data = {}
        for key, a in self.terms.items():
            if name in key:
                i = key.index(name)
                data[key[:i] + key[i + 1:]] = a * key.count(name)
        return Poly(data)

    def flow(self, derivatives):
        return sum((self.d(name) * v for name, v in derivatives.items()), Poly(0))

    def at(self, name, value):
        return sum((Poly({tuple(x for x in key if x != name): a}) *
                    value ** key.count(name) for key, a in self.terms.items()), Poly(0))

    def coefficient(self, name, power):
        return Poly({tuple(x for x in key if x != name): a
                     for key, a in self.terms.items() if key.count(name) == power})


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def variables(names):
    return tuple(Poly({(name,): 1}) for name in names.split())


class Audit:
    def __init__(self):
        self.controls = {}
        self.families = {}
        self.identities = 0

    def reject(self, reason, predicate, *args):
        require(reason and reason not in self.controls.values(), "Repeated rejection")
        try:
            predicate(*args)
        except Rejection as err:
            require(str(err) == reason, "Rejected for the wrong mathematical reason")
            self.controls["NC_%03d" % (len(self.controls) + 1)] = reason
        else:
            raise ValueError("Corruption accepted: " + reason)

    def equation(self, label, computed, claimed, *mutants):
        def compare(value, why):
            require(poly(computed) == poly(value), why)
        compare(claimed, label)
        self.identities += 1
        for error, broken in mutants:
            why = label + " rejected " + error
            self.reject(why, compare, broken, why)

    def check(self, family, predicate, valid, *corruptions):
        predicate(*valid)
        self.families[family] = self.families.get(family, 0) + 1
        for reason, args in corruptions:
            self.reject(reason, predicate, *args)


def dot(x, y):
    require(len(x) == len(y), "Unequal vector dimensions")
    return sum(a * b for a, b in zip(x, y))


def gram(points):
    return [[dot(x, y) for y in points] for x in points]


def elimination(matrix):
    """Return rank and signed determinant (None for a rectangular matrix)."""
    rows = [[F(v) for v in row] for row in matrix]
    n, m = len(rows), len(rows[0])
    require(all(len(row) == m for row in rows), "Matrix must be rectangular")
    rank, det = 0, 1
    for col in range(m):
        pivot = next((j for j in range(rank, n) if rows[j][col]), None)
        if pivot is None:
            continue
        if rank != pivot:
            rows[rank], rows[pivot] = rows[pivot], rows[rank]
            det = -det
        entry = rows[rank][col]
        det *= entry
        for j in range(rank + 1, n):
            if rows[j][col]:
                scale = F(rows[j][col], entry)
                rows[j] = [a - scale * b for a, b in zip(rows[j], rows[rank])]
        rank += 1
        if rank == n:
            break
    if n != m:
        return rank, None
    return rank, det if rank == n else 0


def unit(n, i):
    return tuple(int(j == i) for j in range(n))


def times(a, v):
    return tuple(a * x for x in v)


def combined_rank(p, q):
    a, b = gram(p), gram(q)
    total = [[e + f for e, f in zip(x, y)] for x, y in zip(a, b)]
    stacked = [x + y for x, y in zip(p, q)]
    require(total == gram(stacked), "Stacked Gram sum is inconsistent")
    r = elimination(stacked)[0]
    require(r == elimination(total)[0], "Gram reduction lost the common kernel")
    return r


def expansion(p, q, expected_rank):
    require(len(p) == len(q) > 0, "Endpoint label counts differ")
    require(all(len(x) == len(p[0]) for x in p + q), "Endpoint spaces differ")
    require(all(dot(x, x) == 1 for x in p), "Initial center left the unit sphere")
    require(all(dot(y, y) == 1 for y in q), "Final center left the unit sphere")
    a, b = gram(p), gram(q)
    require(all(e >= f for row, col in zip(a, b) for e, f in zip(row, col)),
            "A reversed Gram entry contracts a spherical distance")
    require(combined_rank(p, q) == expected_rank, "Paired columns have the wrong joint rank")


def basis_expansion(b, count):
    first = [unit(b, i) for i in range(b)]
    return first + first[:count], first + [times(-1, x) for x in first[:count]]


def pencil_dimensions(b, n, r, ra, rb, zeros, ones):
    require(1 <= ra <= b and 1 <= rb <= b, "An endpoint rank exceeds its ambient dimension")
    require(max(ra, rb) <= r <= min(n, ra + rb), "Impossible size of the paired span")
    require(zeros == r - ra, "Wrong nullity for the initial form")
    require(ones == r - rb, "Wrong nullity for the final form")
    require(zeros + ones <= r, "The two pure blocks overlap")


def shell_and_rank(audit):
    eq = audit.equation
    t, theta, x, y, u, v = variables("t theta x y u v")
    ell = (1 - t) * theta + t * (1 - theta)
    eq("Gram pencil polarization", ell * x * y,
       (1 - t) * (theta * x * y) + t * ((1 - theta) * x * y),
       ("an uncomplemented final eigenvalue", theta * x * y))
    eq("Gram slope", (ell * x * y).d("t"), (1 - 2 * theta) * x * y,
       ("swapping the two endpoints", (2 * theta - 1) * x * y))
    eq("Affine squared norm", ell.at("t", 0) + ell.at("t", 1), 1)
    eq("Cross terms in the squared distance", (x - y) ** 2,
       x ** 2 + y ** 2 - 2 * x * y, ("using a sum of centers", (x + y) ** 2))
    eq("Off-diagonal velocity", (x * y).flow({"x": u, "y": v}), u * y + x * v,
       ("discarding the second order of the pair", u * y),
       ("antisymmetric grouping", u * y - x * v))
    eq("Unit diagonal tangent", (x ** 2).flow({"x": u}), 2 * x * u,
       ("a missing radial factor", x * u))
    z, r, h, hp, g, gp = variables("z r h hp g gp")
    eq("Shell derivative in a fixed direction", (z ** 2 + r ** 2).d("z") * u,
       2 * z * u, ("a half-sized directional derivative", z * u))
    eq("Normal polar substitution", (z ** 2 + r ** 2).d("r"), 2 * r,
       ("a three-dimensional area density", 2 * r ** 2))
    eq("Product rule for the smoothed test", (h * g).flow({"h": hp * u, "g": gp * v}),
       hp * u * g + gp * v * h, ("losing a differentiated CDF", hp * u * g))
    eq("Four-normal integration by parts", (r * hp - h).flow({"r": 1, "hp": gp, "h": hp}),
       r * gp, ("retaining a spurious boundary density", r * gp + hp))
    # Compactly supported radial polynomial on [0,1], after cancelling powers of pi.
    for m in range(3, 11):
        f = (1 - r) ** m
        for a in (1, 2):
            deriv = f.d("r") if a == 1 else f.d("r").d("r")
            integrand = (-1) ** a * r ** (a - 1) * deriv
            mass = sum(F(c, len(key) + 1) for key, c in integrand.terms.items())
            require(mass == 1, "Radial descent has the wrong endpoint mass")
    s, delta, d = variables("s delta d")
    eq("Difference quotient normalization",
       (s + delta) ** 2 - 2 * s ** 2 + (s - delta) ** 2, 2 * delta ** 2,
       ("a first difference in place of curvature", 2 * s * delta + delta ** 2))
    eq("Two normal dimensions on the circle", 2 * (1 + 1), 1 + 1 + 2)
    eq("Three pure rows per side", (d + 4) - (d + 1), 3)
    eq("Four pure rows per side", (d + 5) - (d + 1), 4)
    eq("Remaining rows in full rank", (d + 5) - 8, d - 3,
       ("the Euclidean anchor count", d - 4))
    eq("Slack radial power", (d + 5) - 2 - 1, d + 2,
       ("retaining both fixed coordinates", d + 4))
    eq("Fourth-root convexity margin", d + 2 - 4 - F(1, 2) * (d - 3),
       F(1, 2) * (d - 1), ("a mismatched number of mixed rows", F(1, 2) * d))
    p, q = basis_expansion(4, 4)
    audit.check("expansions", expansion, (p, q, 8),
                ("Endpoint label counts differ", (p, q[:-1], 8)),
                ("Endpoint spaces differ", (p, [x + (0,) for x in q], 8)),
                ("Initial center left the unit sphere", ([times(2, p[0])] + p[1:], q, 8)),
                ("Final center left the unit sphere", (p, [times(F(1, 2), q[0])] + q[1:], 8)),
                ("A reversed Gram entry contracts a spherical distance", (q, p, 8)),
                ("Paired columns have the wrong joint rank", (p, p, 8)))
    audit.check("pencils", pencil_dimensions, (4, 8, 8, 4, 4, 4, 4),
                ("An endpoint rank exceeds its ambient dimension", (4, 8, 8, 5, 4, 3, 4)),
                ("Impossible size of the paired span", (4, 8, 8, 3, 4, 5, 4)),
                ("Wrong nullity for the initial form", (4, 8, 8, 4, 4, 3, 4)),
                ("Wrong nullity for the final form", (4, 8, 8, 4, 4, 4, 3)))
    for b in range(2, 12):
        for count in range(2, min(5, b) + 1):
            p, q = basis_expansion(b, count)
            # Redundant labels stress exact kernel handling.
            audit.check("expansions", expansion, (p + p[:2], q + q[:2], b + count))
            audit.check("pencils", pencil_dimensions, (b, len(p) + 2, b + count, b, b, count, count))
    # An unbalanced pair of endpoint ranks, including a fifth pure row.
    p = [unit(5, 0)] * 9
    q = [unit(5, j) for j in range(5)] + [times(-1, unit(5, j)) for j in range(4)]
    audit.check("expansions", expansion, (p, q, 6))
    audit.check("pencils", pencil_dimensions, (5, 9, 6, 1, 5, 5, 1))


def congruence(side, columns, theta, extra):
    n = 2 * side + 1
    require(elimination(columns)[0] == n, "The proposed reduction matrix is not onto")
    require(all(0 <= th <= 1 for th in theta), "An eigenvalue lies outside the positive pencil")
    require(sum(th != 0 for th in theta) <= side + 1 and
            sum(th != 1 for th in theta) <= side + 1, "A pure row was converted into an extra mixed row")
    def weighted(x, y, weights):
        return sum(a * b * th for a, b, th in zip(x, y, weights))
    a = [[weighted(x, y, theta) for y in columns] for x in columns]
    b = [[dot(x, y) - val for y, val in zip(columns, row)] for x, row in zip(columns, a)]
    require(all(a[i][i] == b[i][i] == 1 for i in range(len(a))),
            "The proposed congruence fails the endpoint unit diagonal")
    require(all(a[i][j] >= b[i][j] for i in range(len(a)) for j in range(i)),
            "The mixed column breaks the off-diagonal order")
    require(elimination(a)[0] == elimination(b)[0] == side + 1,
            "The two endpoint ranks are not the claimed ranks")
    require(abs(elimination(columns[:n])[1]) == 2 ** side * extra, "The inverse cut Jacobian is wrong")
    for t in (F(1, 11), F(1, 2), F(7, 9)):
        weights = [(1 - t) * th + t * (1 - th) for th in theta]
        pencil = [[(1 - t) * ai + t * bi for ai, bi in zip(arow, brow)] for arow, brow in zip(a, b)]
        require(pencil == [[weighted(x, y, weights) for y in columns] for x in columns],
                "The frozen columns do not realize the affine pencil")
        require(elimination(pencil)[0] == n, "The interior pencil dropped rank")
        product = 1
        for val in weights:
            product *= val
        require(product == tau(t) ** side * weights[-1], "The last mixed denominator was miscounted")
        det = elimination([row[:n] for row in pencil[:n]])[1]
        require(det == product * (2 ** side * extra) ** 2, "The Gram determinant does not match the cut density")


def reduction_examples(audit):
    for side in (3, 4):
        p, q = basis_expansion(side, side)
        first = [x + y + (0,) for x, y in zip(p, q)]
        extra = F(9, 7)
        # The complementary weights 11/27,16/27 give the two unit diagonal entries.
        last = times(F(4, 7), unit(side, 0)) + times(F(1, 7), unit(side, 0)) + (extra,)
        cols = first + [last]
        theta = [1] * side + [0] * side + [F(11, 27)]
        repeats = first[:3] if side == 3 else []
        audit.check("simultaneous_forms", congruence, (side, cols + repeats, theta, extra))
        if side == 4:
            bad = times(F(1, 7), unit(side, 0)) + times(F(4, 7), unit(side, 0)) + (extra,)
            audit.reject("The proposed reduction matrix is not onto", congruence,
                         side, first + first[:1], theta, extra)
            audit.reject("An eigenvalue lies outside the positive pencil", congruence,
                         side, cols, theta[:-1] + [F(-1, 27)], extra)
            audit.reject("A pure row was converted into an extra mixed row", congruence,
                         side, cols, [F(1, 2)] + theta[1:], extra)
            audit.reject("The proposed congruence fails the endpoint unit diagonal", congruence,
                         side, cols, theta[:-1] + [F(1, 2)], extra)
            audit.reject("The mixed column breaks the off-diagonal order", congruence,
                         side, first + [bad], theta[:-1] + [F(16, 27)], extra)
            audit.reject("The inverse cut Jacobian is wrong", congruence, side, cols, theta, F(7, 9))


def tau(t):
    return t * (1 - t)


def interval_certificates(audit):
    eq = audit.equation
    l, u, t, a, b, v, c = variables("l u t a b v c")
    T = (t - l) * (u - t)
    L = u - l
    tp = T.d("t")
    def ell(s):
        return (1 - s) * a + s * b

    def residual(f):
        return L * f(t) - (u - t) * f(l) - (t - l) * f(u)

    eq("Removing the time poles", residual(lambda s: a * s + b * (1 - s)), 0,
       ("a surviving affine endpoint contribution", L * (a * t + b * (1 - t))))
    eq("Quadratic interpolation residual", residual(tau), L * T,
       ("interchanging the root orientation", -L * T))
    num = (L * tau(t) * ell(l) * ell(u) - (u - t) * tau(l) * ell(t) * ell(u)
           - (t - l) * tau(u) * ell(t) * ell(l))
    eq("Three-denominator identity in (5)", num, L * T * a * b,
       ("dropping the final endpoint value", L * T * a),
       ("squaring the initial value instead of taking the product", L * T * a ** 2),
       ("linear rather than quadratic curvature", L * (u - t) * a * b))
    denom = ell(l) * ell(u) * ell(t)
    eq("Remaining factor after root removal", v * residual(tau) * denom - c * num,
       L * T * (v * denom - c * a * b),
       ("a convex correction to the level", L * T * (v * denom + c * a * b)))
    eq("Endpoint-zero denominator limit", num.at("a", 0), 0)
    eq("Constant denominator limit", num.at("b", a), L * T * a ** 2)
    # Clear ell(t)^3 from the second derivative of a reciprocal.
    e = ell(t)
    reciprocal_second = -e.d("t").d("t") * e + 2 * e.d("t") ** 2
    eq("Concavity numerator of D", -c * a * b * reciprocal_second,
       -2 * c * a * b * (b - a) ** 2,
       ("a missing endpoint weight", -2 * c * (b - a) ** 2))
    eq("Endpoint pole sum", t + (1 - t), 1)
    eq("Root separation invariant", tp ** 2 + 4 * T, L ** 2,
       ("half of the quadratic correction", tp ** 2 + 2 * T))
    eq("Left simple root slope", tp.at("t", l), L, ("the outward sign", -L))
    eq("Right simple root slope", tp.at("t", u), -L, ("the inward sign", L))
    eq("Root speed at the left end times squared length and D",
       -tau(l) * tp.at("t", l), -tau(l) * L,
       ("propagating the upper endpoint velocity", tau(l) * L))
    eq("Root speed at the right end times squared length and D",
       -tau(u) * tp.at("t", u), tau(u) * L,
       ("omitting the boundary Jacobian", L))
    s, xi, dl, du, ls, us, rl, ru = variables("s xi dl du ls us rl ru")
    chi = (L * (t + s * xi) + (u - t) * (ls - l - s * dl)
           + (t - l) * (us - u - s * du))
    eq("Interval map at the lower endpoint", chi.at("t", l).at("xi", dl), L * ls,
       ("discarding the lower correction", L * (l + s * dl)))
    eq("Interval map at the upper endpoint", chi.at("t", u).at("xi", du), L * us,
       ("discarding the upper correction", L * (u + s * du)))
    chi_corrected = chi.at("ls", l + s * dl + s ** 2 * rl).at("us", u + s * du + s ** 2 * ru)
    eq("Transport map at zero increment", chi_corrected.at("s", 0), L * t)
    eq("Velocity of the corrected transport", chi_corrected.d("s").at("s", 0), L * xi,
       ("linearizing the velocity from its endpoints", (u - t) * dl + (t - l) * du))
    eq("Jacobian of transport at zero", chi_corrected.at("s", 0).d("t"), L)
    f, fp, fpp, w, z, y = variables("f fp fpp w z y")
    # Q = z^2 y^2 with z = sqrt(T), y = sqrt(D).
    eq("Square-root first variation after clearing the two powers of tau",
       (tau(t) * v).d("v") * w, tau(t) * w,
       ("treating the level increment as constant in Q", w))
    # Clear both denominators from the asserted product xi * w * A_v.
    velocity_num, velocity_den = -tau(t) * tp, L ** 2 * y ** 2
    A_den = tau(t) * z * y
    eq("Transported density after clearing both denominators",
       velocity_num * w * L ** 2 * z * y ** 3, -tp * w * velocity_den * A_den,
       ("omitting the factor T prime", -w * velocity_den * A_den))
    eq("Square-root singularity order", (z * y) ** 3, z ** 3 * y ** 3,
       ("losing one factor of D", z ** 3 * y))
    eq("Transport derivative after clearing twice T to the three halves",
       2 * T * tp.d("t") - tp ** 2, -L ** 2,
       ("reversing the singular derivative", L ** 2))
    # The sum of derivatives in (6), after multiplication by 2 L^2 T^(3/2).
    combined = -L ** 2 * f - 2 * T * (tp.d("t") * f + tp * fp) + tp ** 2 * f
    eq("Singular endpoint cancellation", combined, -2 * T * tp * fp,
       ("leaving the nonintegrable term", -2 * T * tp * fp - L ** 2 * f),
       ("forgetting transport of the differentiated weight", 0))
    eq("Integration by parts for (7)", (2 * z * fp).flow({"z": tp, "fp": 2 * z * fpp}),
       2 * tp * fp + 4 * z ** 2 * fpp,
       ("dropping the derivative of the square root", 4 * z ** 2 * fpp))
    # d(log f), with Z = ell' / ell and Y = D' / D.
    Z, Y, D2, W = variables("Z Y D2 W")
    log_derivative = -F(1, 2) * Z - F(3, 2) * Y
    log_second = log_derivative.flow({"Z": -Z ** 2, "Y": D2 - Y ** 2})
    eq("Logarithmic time curvature", log_second,
       F(1, 2) * Z ** 2 + F(3, 2) * (Y ** 2 - D2),
       ("assuming an affine D", F(1, 2) * Z ** 2 + F(3, 2) * Y ** 2),
       ("using a positive power of the mixed denominator",
        -F(1, 2) * Z ** 2 + F(3, 2) * (Y ** 2 - D2)))
    eq("Time weight as a sum of squares", (f * log_derivative).flow(
        {"f": f * log_derivative, "Z": -Z ** 2, "Y": -W - Y ** 2}),
        f * (log_derivative ** 2 + F(1, 2) * Z ** 2 + F(3, 2) * (Y ** 2 + W)),
        ("discarding the squared logarithmic slope", f * log_second.at("D2", -W)))


def weight_parameters(m, k):
    require(isinstance(m, int) and m >= 4, "Chord weight lacks the prescribed fourth power")
    require(k >= 0, "Mixed block size is negative")
    require(2 * m >= 8 + k, "Cauchy bound fails for the proposed weight")


def diagonal_parameters(alpha, beta):
    require(alpha >= 0, "An affine denominator is negative at zero")
    require(beta >= 0, "An affine denominator is negative at one")
    require(alpha + beta > 0, "An affine denominator vanishes identically")


def jacobians(audit):
    eq = audit.equation
    t, r, a, b, x, s = variables("t r a b x s")
    ell = a * (1 - t) + b * t
    # One extra mixed entry. Both sides use squared determinants.
    for side in (3, 4):
        computed = (1 - t) ** side * t ** side * ell
        eq("Squared time determinant for block size %d" % side,
           computed, tau(t) ** side * ell,
           ("a missing mixed eigenvalue", tau(t) ** side))
    eq("One more diagonal row", s * ell, s * (a + (b - a) * t))
    eq("Frozen linear cut", (s * a) * x, a * (s * x),
       ("a second spatial scaling", a * s ** 2 * x))
    eq("Squared norm in frozen coordinates", (s * x) ** 2, s ** 2 * x ** 2,
       ("an inverse first power instead of an inverse square", s * x ** 2))
    eq("Free coordinate interval length squared", (r - (-r)) ** 2, 4 * r ** 2,
       ("a one-sided fiber", r ** 2))
    eq("Radial slack determinant recurrence", r ** 2 * r, r ** 3)
    for n in range(2, 15):
        alpha = [F(2 * (j + 1), n * (n + 1)) for j in range(n)]
        require(sum(alpha) == 1, "Unnormalized simplex")
        rho = F(3, 7)
        mat = [[alpha[i]] + [rho * (int(i == j) - int(i == n - 1))
                             for j in range(n - 1)] for i in range(n)]
        det = elimination(mat)[1]
        require(det == (-rho) ** (n - 1), "Radial simplex determinant")
        require([sum(row[j] for row in mat) for j in range(n)] == [1] + [0] * (n - 1),
                "Simplex row sum failed")
    audit.check("affine_denominators", diagonal_parameters, (0, 1),
                ("An affine denominator is negative at zero", (-1, 2)),
                ("An affine denominator is negative at one", (2, -1)),
                ("An affine denominator vanishes identically", (0, 0)))
    for pair in ((1, 0), (1, 1), (F(2, 3), F(1, 3))):
        audit.check("affine_denominators", diagonal_parameters, pair)
    audit.check("weight_exponents", weight_parameters, (5, 2),
                ("Chord weight lacks the prescribed fourth power", (3, 0)),
                ("Mixed block size is negative", (5, -1)),
                ("Cauchy bound fails for the proposed weight", (5, 3)))
    for d in range(3, 101):
        audit.check("weight_exponents", weight_parameters, (d + 2, d - 3))


def chord_certificates(audit):
    eq = audit.equation
    x, l0, p, u, w, a, b, t0, dt = variables("x l0 p u w a b t0 dt")
    ell = l0 + p * x
    y = u + w * x
    # Consecutive quotient-rule numerators, with one factor ell cancelled.
    first = (y ** 2).d("x") * ell - y ** 2 * p
    second = first.d("x") * ell - 2 * first * p
    eq("Perspective Hessian numerator", second, 2 * (w * ell - y * p) ** 2,
       ("an incorrect sign between the two slopes", 2 * (w * ell + y * p) ** 2),
       ("omission of denominator variation", 2 * w ** 2 * ell ** 2))
    eq("Reciprocal affine remainder", l0 * ell - p * x * ell + p ** 2 * x ** 2, l0 ** 2,
       ("dropping the second-order pole remainder", l0 * ell - p * x * ell))
    t = t0 + dt * x
    eq("Fourth-degree line coefficient", (-tau(t) * y ** 2).coefficient("x", 4),
       dt ** 2 * w ** 2, ("a negative quartic coefficient", -dt ** 2 * w ** 2))
    eq("Cubic pure block truncation", (t * y ** 2).coefficient("x", 4), 0)
    eq("Denominator root lies outside the open interval",
       -(-a) * ((b - a) - (-a)), a * b,
       ("an interior sign for minus tau at the pole", -a * b))
    eq("Zero remainder for a time-endpoint root",
       (-tau(t) * y ** 2).at("t0", -dt * x), 0)
    # Clear l^4 in the line second derivative of V for a term -C/l.
    c, C, g, gp, gpp, gppp, z = variables("c C g gp gpp gppp z")
    eq("Reciprocal contribution to V second derivative",
       -8 * C * p ** 2 * ell + 6 * C * p ** 3 * x,
       -2 * C * p ** 2 * (ell + 3 * l0),
       ("treating a moving denominator as constant", -8 * C * p ** 2 * ell),
       ("negating the concavity remainder", -2 * C * p ** 2 * (ell - 3 * l0)))
    gpoly = a + b * x - c * x ** 2
    eq("Quadratic contribution to V curvature",
       (2 * gpoly + x * gpoly.d("x")).d("x").d("x"), -8 * c,
       ("using just the curvature of g", -2 * c))
    deriv = {"x": 1, "g": gp, "gp": gpp, "gpp": gppp}
    V = 2 * g + x * gp
    eq("Chord slope", (z - x ** 2 * g).flow(deriv), -x * V,
       ("discarding the change of g", -2 * x * g))
    eq("Chord speed derivative", V.flow(deriv), 3 * gp + x * gpp,
       ("differentiating only the explicit x", gp))
    eq("Chord speed curvature", V.flow(deriv).flow(deriv), 4 * gpp + x * gppp,
       ("a missing product term", 3 * gpp + x * gppp))
    eq("Tangent bound on the ratio", 3 * g - V, g - x * gp,
       ("using the opposite tangent", g + x * gp))
    h, hp, hpp, B, Bp, v, vp, s = variables("h hp hpp B Bp v vp s")
    # Shape derivative of Q+sB, times x V - s B'.
    speed_den = x * v - s * Bp
    eq("Root equation under level displacement", (-x * v + s * Bp) * B + B * speed_den, 0,
       ("freezing the derivative of the time factor", -x * v * B + B * speed_den))
    eq("Polar Jacobian cancellation", x * h * B * B, h * B ** 2 * x,
       ("using a Cartesian area element on a ray", h * B ** 2))
    # At s = 0 multiply d/ds [h / (B(V - s B'/x))] by x B V^3.
    numerator = hp * B * v - h * Bp * v - h * B * vp + h * Bp * v
    eq("Cancellation of the two tau derivatives", numerator, B * (hp * v - h * vp),
       ("omitting explicit level dependence", B * (hp * v - h * vp) - h * Bp * v),
       ("the opposite lower-root orientation", -B * (hp * v - h * vp)))
    length, root = variables("length root")
    for sign in (-1, 1):
        eq("Endpoint square-root substitution for sign %d" % sign,
           (x ** 2 * g).at("x", sign * length).at("g", root ** 2), (length * root) ** 2)
    eq("Difference of chord endpoint contributions", (x * g).at("x", -length).at("g", root),
       -length * root, ("losing the negative endpoint sign", length * root))
    G, D, T, U, beta, R = variables("G D T U beta R")
    K = hp - h * D
    normalized = K.flow({"hp": hpp, "h": hp, "D": -T - D ** 2}) + (F(1, 2) * G - 2 * D) * K
    linear = F(1, 2) * G - 3 * D
    constant = 3 * D ** 2 - F(1, 2) * G * D + T
    eq("Derivative of the chord function in (12)", normalized, hpp + linear * hp + constant * h,
       ("a missing derivative of V inverse squared", hpp + (linear + 2 * D) * hp + constant * h),
       ("substitution of positive V curvature", hpp + linear * hp + (constant - 2 * T) * h))
    disc = 3 * constant - linear ** 2
    eq("Negative discriminant of the weight quadratic", disc,
       3 * T + F(3, 2) * G * D - F(1, 4) * G ** 2,
       ("a lost mixed term", 3 * T - F(1, 4) * G ** 2),
       ("the opposite sign on the square of G", 3 * T + F(3, 2) * G * D + F(1, 4) * G ** 2))
    eq("Completion of the weight square",
       3 * (F(3, 4) * hp ** 2 + linear * hp * h + constant * h ** 2),
       (F(3, 2) * hp + linear * h) ** 2 + disc * h ** 2)
    # Substitute R D = 3G - xU and R T = U + residual >= U.
    residual, margin = variables("residual margin")
    bound = ((3 - F(3, 2) * beta) * U + (4 - F(1, 4) * beta) * G ** 2)
    scaled = 3 * (U + residual) + F(3, 2) * G * (3 * G - x * U) - F(1, 4) * (2 + x * G) * G ** 2
    eq("Discriminant after multiplication by R", scaled, bound.at("beta", x * G) + 3 * residual,
       ("a wrong coefficient of negative g curvature",
        bound.at("beta", x * G) - x * G * U + 3 * residual))
    eq("Positive coefficient certificate with beta below one", bound.at("beta", 1 - margin),
       F(3, 2) * (1 + margin) * U + F(1, 4) * (15 + margin) * G ** 2,
       ("using beta above one", bound.at("beta", 1 + margin)))
    eq("Logarithm of a positive gap after clearing the square",
       (-gp * (v - g)).flow({"gp": gpp, "g": gp}) - 2 * gp ** 2,
       -(v - g) * gpp - gp ** 2)
    A, X, Z, b1, b2, Z2, S, W = variables("A X Z b1 b2 Z2 S W")
    P = A * X - b1 * Z - b2 * Z2
    eq("Power weight affine logarithmic derivative", P.flow(
       {"X": -X ** 2, "Z": -Z ** 2, "Z2": -Z2 ** 2}),
       b1 * Z ** 2 + b2 * Z2 ** 2 - A * X ** 2,
       ("a positive power on the denominator", -b1 * Z ** 2 - b2 * Z2 ** 2 - A * X ** 2))
    # b=sum b_j, S=sum b_j Z_j, W=sum b_j Z_j^2.
    p0 = A * X - S
    gap = (1 + b) * (p0 ** 2 + W - A * X ** 2)
    sos = A * (A - 1 - b) * X ** 2 + b * p0 ** 2 - 2 * p0 * S + W + b * W - S ** 2
    eq("Weighted Cauchy gap", gap, sos,
       ("dropping the necessary exponent margin", sos - A * (A - 1 - b) * X ** 2))
    eq("Pair term in weighted variance", (b1 + b2) * (b1 * Z ** 2 + b2 * Z2 ** 2)
       - (b1 * Z + b2 * Z2) ** 2, b1 * b2 * (Z - Z2) ** 2,
       ("a sum instead of a difference of logarithmic slopes", b1 * b2 * (Z + Z2) ** 2))
    f, fp, fpp = variables("f fp fpp")
    dh = (f ** 4).flow({"f": fp})
    d2h = dh.flow({"f": fp, "fp": fpp})
    eq("Fourth-root curvature", f ** 4 * d2h - F(3, 4) * dh ** 2, 4 * f ** 7 * fpp,
       ("assuming log convexity of the full weight", f ** 4 * d2h - dh ** 2))
    for m in range(4, 10):
        for order in range(3):
            value = x ** m
            for _ in range(order):
                value = value.d("x")
            require(value.at("x", 0) == 0, "Positive-part jet does not match zero")


def complement(value, threshold, sign, strict):
    transformed = -value > sign * threshold if strict else -value >= sign * threshold
    reason = ("Antipodal complement misclassifies equality" if value == threshold else
              "Antipodal complement did not negate a nonzero threshold")
    require(transformed == (value < threshold), reason)


def threshold_rules(values, cuts, closed, strict):
    require(closed == all(x >= c for x, c in zip(values, cuts)),
            "Closed cap intersection lost a boundary point")
    gaps = [x - c for x, c in zip(values, cuts)]
    n = max(g.denominator for g in gaps)
    require(strict == all(x >= c + F(1, n) for x, c in zip(values, cuts)),
            "The common positive margin fails at a strict cut")


def bernstein(n, k, x):
    if k < 0 or k > n:
        return Poly(0)
    return comb(n, k) * x ** k * (1 - x) ** (n - k)


def two_sphere(audit):
    eq = audit.equation
    z, a, ap, b, bp, u, v, x, y, s = variables("z a ap b bp u v x y s")
    eq("Archimedes area element after clearing one minus height squared",
       (z ** 2 + 1 - z ** 2) * (1 - z ** 2), 1 - z ** 2,
       ("treating the latitude radius as fixed", 1))
    wronskian = ap * b - a * bp
    eq("Spherical Wronskian derivative",
       wronskian.flow({"a": ap, "ap": u ** 2 * a, "b": bp, "bp": v ** 2 * b}),
       (u ** 2 - v ** 2) * a * b,
       ("a sum of squares in the divided difference", (u ** 2 + v ** 2) * a * b),
       ("a reversed comparison", (v ** 2 - u ** 2) * a * b))
    eq("Spherical Wronskian boundary values",
       wronskian.at("b", 0).at("bp", -1) - wronskian.at("a", 0).at("ap", 1),
       a - b, ("a nonnegative right endpoint slope", -a - b))
    eq("Ordered Gram cross terms", (a * x + b * y) ** 2 - (u * x + v * y) ** 2
       - (a ** 2 - u ** 2) * x ** 2 - (b ** 2 - v ** 2) * y ** 2,
       2 * x * y * (a * b - u * v),
       ("counting each pair only once", x * y * (a * b - u * v)))
    eq("Ordered mixed derivative", (x ** 3 * y ** 2).d("x").d("y"),
       6 * x ** 2 * y, ("forgetting a multiplicity", 3 * x ** 2 * y))
    # Independent coefficient check through total degree 20 in the two squared norms.
    for total in range(21):
        for j in range(total + 1):
            p, q = 2 * j + 1, 2 * (total - j) + 1
            beta = F(factorial(p) * factorial(q), factorial(p + q + 1))
            require(beta * F(1, factorial(p) * factorial(q)) == F(1, factorial(2 * total + 3)),
                    "Incorrect spherical divided-difference coefficient")
    # Exact identities in the Bernstein input, including the derivative scale 1/2.
    for n in range(1, 11):
        basis = [bernstein(n, j, x) for j in range(n + 1)]
        eq("Bernstein partition of unity", sum(basis), 1)
        eq("Binomial mean", sum(F(j, n) * basis[j] for j in range(n + 1)), x)
        eq("Bernstein variance", sum((F(j, n) - x) ** 2 * basis[j] for j in range(n + 1)),
           F(1, n) * x * (1 - x))
        for j in range(n + 1):
            delta = bernstein(n - 1, j - 1, x) - bernstein(n - 1, j, x)
            eq("Bernstein derivative", basis[j].d("x") * F(1, 2), F(n, 2) * delta)
    eq("Bernstein rescaling from the diameter", ((s + 1) * F(1, 2)).d("s"), F(1, 2),
       ("differentiation on the unit interval without rescaling", 1))
    vals = [F(-1), F(-1, 3), F(0), F(3, 7), F(1)]
    cuts = [F(-1), F(-1, 2), F(0), F(1, 4), F(1)]
    audit.check("thresholds", threshold_rules, (vals, cuts, True, False),
                ("Closed cap intersection lost a boundary point", (vals, cuts, False, False)),
                ("The common positive margin fails at a strict cut", (vals, cuts, True, True)))
    audit.check("thresholds", threshold_rules, (vals, [z - F(1, 31) for z in cuts], True, True))
    audit.check("thresholds", complement, (1, 1, -1, True),
                ("Antipodal complement misclassifies equality", (1, 1, -1, False)),
                ("Antipodal complement did not negate a nonzero threshold", (0, F(1, 2), 1, True)))
    for val in vals:
        for cut in cuts + [-2, 2]:
            audit.check("thresholds", complement, (val, cut, -1, True))
            # At equality the closed approximation must be past all its support.
            eps = F(1, 11) if val >= cut else F(cut - val, 2)
            require((val >= cut and val >= cut - eps) or val < cut - eps,
                    "Bump support failed to separate a strict lower value")


def base_centers():
    h, H = F(7, 25), F(5, 13)
    a, big = F(24, 25), F(12, 13)
    u = (F(1, 3), F(2, 3), F(2, 3))
    p = [unit(4, 0), unit(4, 0)]
    q = [unit(4, 0), times(-1, unit(4, 0))]
    for j in range(3):
        for sign in (1, -1):
            p.append((a,) + times(h, unit(3, j)))
            q.append((0,) + times(sign, unit(3, j)))
    p.append((big,) + times(-H, u))
    q.append((0,) + u)
    return p, q


def split(points):
    # Keep the positive child last so it is the next site to split.
    new = [x + (0,) for x in points[:-1]]
    for sign in (-1, 1):
        new.append(times(F(3, 5), points[-1]) + (sign * F(4, 5),))
    return new


def witness(k):
    p, q = base_centers()
    delta = F(1, 2 ** (14 + k) * (6 + k))
    cuts = [F(1, 2), F(0)] + [F(x[0], 4) - delta for x in p[2:]]
    for _ in range(k):
        p, q = split(p), split(q)
        cuts = cuts[:-1] + [F(3, 5) * cuts[-1]] * 2
    return p, q, cuts


def ridge_data(p, q, cuts):
    require(len(cuts) == len(p) == len(q), "A transverse cut was deleted")
    require(all(-1 < c < 1 for c in cuts), "A proposed witness cap is outside the strict threshold range")
    require(dot(p[0], p[1]) - dot(q[0], q[1]) == 2, "The active pair lost its strict Gram drop")
    require(all(x[4:] == y[4:] for x, y in zip(p, q)), "The two split coordinates are no longer common")
    require(cuts[0] + cuts[1] == F(1, 2), "The active initial scalar differs from one quarter")
    require(cuts[0] - cuts[1] == F(1, 2), "The active final scalar differs from one quarter")
    normals = [x[1:4] + y[1:4] + x[4:] for x, y in zip(p[2:], q[2:])]
    require(all(dot(n, n) > 0 for n in normals), "A transverse normal vanished")
    require(elimination(normals)[0] == len(p) - 3, "The transverse cuts lost a spanning direction")
    require(all(F(x[0] + y[0], 4) > c for x, y, c in zip(p[2:], q[2:], cuts[2:])),
            "The origin is not strictly inside the transverse polytope")


def transverse_limits(h, big_h, u, x_cap, y_cap, slack_cap, power):
    require(h > 0 and big_h > h, "The last cut fails to bound the weighted transverse sum")
    require(min(u) >= F(1, 3) and sum(u) == F(5, 3),
            "The positive coordinate bound for the transverse direction fails")
    upper = F(1, min(u)) * (F(1 + sum(u), big_h - h) + F(sum(u), h))
    require(F(1, h) < x_cap and upper < x_cap, "The X enclosure is too narrow")
    require(1 + h * x_cap <= y_cap, "The Y enclosure is too narrow")
    require(1 + h * x_cap + y_cap < slack_cap, "An axial slack exceeds its enclosure")
    require(1 + (big_h * x_cap + y_cap) * sum(u) < slack_cap,
            "The final oblique slack exceeds its enclosure")
    require(F(slack_cap, 2 ** power) < F(1, 128), "Scaling fails the uniform transverse norm bound")


def time_bounds(s0, s1, s2, inner, outer, radius):
    require(0 < s0 < s1 < s2, "The three levels are out of order")
    require(2 * s1 == s0 + s2, "The tested squared radii do not form a midpoint triple")
    require(s0 <= F(1, 4), "The purported zero level has positive time support")
    require(0 < inner < outer < F(1, 2), "The certified windows leave the open time strip")
    require(radius > 0, "The transverse comparison needs a positive radius bound")
    lower_time = F(1, 2) - inner
    lower_tau = tau(lower_time)
    require(F(1, 16 * lower_tau) + F(radius ** 2, lower_time) < s1,
            "The inner time window is not contained in the middle sublevel")
    required = F(1, 16 * s2)
    require(F(1, 4) - required < outer ** 2,
            "The upper sublevel can extend past the proposed outer window")
    require(2 * 16 * 2 * inner > F(2 * outer, required ** 2),
            "The time bounds do not certify a strict midpoint defect")


def changed(items, index, val):
    return items[:index] + [val] + items[index + 1:]


def obstruction(audit):
    eq = audit.equation
    p, q, cuts = witness(0)
    audit.check("expansions", expansion, (p, q, 8))
    eq("Base transverse rank", abs(elimination([x[1:] + y[1:]
        for x, y in zip(p[2:8], q[2:8])])[1]), (2 * F(7, 25)) ** 3,
        ("dependent axial signs", 0))
    require(F(24, 25) * F(12, 13) - F(7, 25) * F(5, 13) == F(253, 325) > F(2, 3),
            "Axial versus oblique Gram separation")
    audit.check("ridges", ridge_data, (p, q, cuts),
                ("A transverse cut was deleted", (p, q, cuts[:-1])),
                ("A proposed witness cap is outside the strict threshold range",
                 (p, q, changed(cuts, 2, F(-5, 4)))),
                ("The active pair lost its strict Gram drop", (p, changed(q, 1, q[0]), cuts)),
                ("The active initial scalar differs from one quarter", (p, q, changed(cuts, 0, F(3, 4)))),
                ("The active final scalar differs from one quarter",
                 (p, q, [F(3, 8), F(1, 8)] + cuts[2:])),
                ("A transverse normal vanished", (changed(p, 3, p[0]), changed(q, 3, q[0]), cuts)),
                ("The transverse cuts lost a spanning direction",
                 (changed(changed(p, 2, p[4]), 3, p[5]), changed(changed(q, 2, q[4]), 3, q[5]), cuts)),
                ("The origin is not strictly inside the transverse polytope",
                 (p, q, changed(cuts, 2, F(6, 25)))))
    for k in range(1, 9):
        p, q, cuts = witness(k)
        audit.check("expansions", expansion, (p, q, k + 8))
        audit.check("ridges", ridge_data, (p, q, cuts))
        require(len(p) == 9 + k and all(len(x) == 4 + k for x in p), "Split dimension count")
        if k == 1:
            other = q[-1][:-1] + (-q[-1][-1],)
            audit.reject("The two split coordinates are no longer common", ridge_data,
                         p, changed(q, len(q) - 1, other), cuts)
    for b in range(5, 14):
        p, q = basis_expansion(b, 5)
        audit.check("expansions", expansion, (p, q, b + 5))
        cols = [x + y for x, y in zip(p, q)]
        require(gram(cols) == [list(times(2, unit(b + 5, i))) for i in range(b + 5)],
                "Overflow example does not have orthogonal stacked columns")
    x, y, z, s, t, j, m, h, H, U = variables("x y z s t j m h H U")
    left, right = F(3, 5), F(4, 5)
    eq("Split preserves the unit norm", left ** 2 + right ** 2, 1,
       ("equal short components", 2 * left ** 2))
    eq("Gram drop with an unsplit neighbor", left * x - left * y, left * (x - y),
       ("squaring the single-label scaling", left ** 2 * (x - y)))
    eq("Siblings have equal endpoint products",
       (left ** 2 - right ** 2) - (left ** 2 - right ** 2), 0,
       ("using the same sign in one final coordinate", -2 * right ** 2))
    plus, minus = left * s + right * z, left * s - right * z
    eq("Recovery of the old slack", plus + minus, 2 * left * s,
       ("making both split constraints point upwards", 2 * plus))
    eq("New coordinate from the split difference", plus - minus, 2 * right * z,
       ("recovering the old direction by subtraction", 2 * left * s))
    require(F(left, right) == F(3, 4) and 2 * left == F(6, 5) < 2,
            "The split cannot use the doubled enclosure")
    eq("Weighted axial inequalities imply the oblique bound",
       (s - H * x + y) + (h * x + U * s - y), (1 + U) * s - (H - h) * x,
       ("using the opposite oblique normal", (1 + U) * s + (H - h) * x))
    limits = (F(7, 25), F(5, 13), (F(1, 3), F(2, 3), F(2, 3)), 100, 29, 120, 14)
    audit.check("enclosures", transverse_limits, limits,
                ("The last cut fails to bound the weighted transverse sum", (limits[0], limits[0]) + limits[2:]),
                ("The positive coordinate bound for the transverse direction fails",
                 limits[:2] + ((0, 1, 1),) + limits[3:]),
                ("The X enclosure is too narrow", limits[:3] + (90,) + limits[4:]),
                ("The Y enclosure is too narrow", limits[:4] + (28,) + limits[5:]),
                ("An axial slack exceeds its enclosure", limits[:5] + (57, 14)),
                ("The final oblique slack exceeds its enclosure", limits[:5] + (110, 14)),
                ("Scaling fails the uniform transverse norm bound", limits[:-1] + (13,)))
    eq("Transverse norm induction after clearing the denominator",
       2 ** 14 * (j + 6) * 120 * m, 120 * (2 ** 14 * m) * (6 + j),
       ("forgetting the three Y coordinates", 120 * (2 ** 14 * m) * (3 + j)))
    require(F(120, 2 ** 14) < F(1, 128), "Uniform norm comparison")
    det = elimination([[1, 1], [1, -1]])[1]
    eq("Active cut inverse determinant", F(1, abs(det)), F(1, 2),
       ("using the determinant instead of its reciprocal", abs(det)))
    eq("Sum of active scalar cuts", F(1, 2) * ((x + y) + (x - y)), x,
       ("allowing dependence on the final scalar", x + y))
    eq("Difference of active scalar cuts", F(1, 2) * ((x + y) - (x - y)), y,
       ("reversing the second equation", -y))
    eq("Time pole coefficient on the ridge", F(1, 4) ** 2 * t + F(1, 4) ** 2 * (1 - t),
       F(1, 16), ("using the square of the active threshold", F(1, 4)))
    eq("Distance from the central time", tau(t), F(1, 4) - (t - F(1, 2)) ** 2,
       ("an outward quadratic", F(1, 4) + (t - F(1, 2)) ** 2))
    levels = (F(1, 4), F(33, 128), F(17, 64))
    windows = (F(1, 12), F(1, 8), F(1, 128))
    audit.check("time_windows", time_bounds, levels + windows,
                ("The three levels are out of order", levels[::-1] + windows),
                ("The tested squared radii do not form a midpoint triple",
                 (levels[0], F(65, 256), levels[2]) + windows),
                ("The purported zero level has positive time support",
                 tuple(s + F(1, 512) for s in levels) + windows),
                ("The certified windows leave the open time strip",
                 levels + (windows[0], F(1, 2), windows[2])),
                ("The transverse comparison needs a positive radius bound", levels + windows[:2] + (0,)),
                ("The inner time window is not contained in the middle sublevel",
                 levels + windows[:2] + (F(1, 20),)),
                ("The upper sublevel can extend past the proposed outer window",
                 levels + (windows[0], F(1, 9), windows[2])),
                ("The time bounds do not certify a strict midpoint defect",
                 levels + (F(1, 16),) + windows[1:]))
    lower = tau(F(1, 2) - windows[0])
    upper = F(1, 16 * levels[2])
    old_slopes = (0, 1, -1, 0)
    jumps = tuple(b - a for a, b in zip(old_slopes, old_slopes[1:]))
    r0, r1, r2 = variables("r0 r1 r2")
    eq("Test by the smoothed tent", dot(jumps, (r0, r1, r2)), r0 - 2 * r1 + r2,
       ("a positive center atom", r0 + 2 * r1 + r2))
    require(dot(jumps, levels) == 0 and sum(jumps) == 0, "Tent does not annihilate affine weights")
    require(lower == F(35, 144) and F(1, 16 * lower) == F(9, 35), "Middle level pole bound")
    require(upper == F(4, 17) and F(1, 4) - upper == F(1, 68) < F(1, 64), "Upper level time support")
    require(64 * windows[0] == F(16, 3) > F(289, 64) == F(2 * windows[1], upper ** 2),
            "Strict midpoint gap")
    return {"inner_level_margin": str(levels[1] - F(9, 35) - F(12, 5 * 128 ** 2)),
            "midpoint_gap_per_half_volume_at_least": str(F(16, 3) - F(289, 64)),
            "rank_overflow_dimensions": [4, 12], "split_dimensions": [3, 11]}


def run():
    audit = Audit()
    shell_and_rank(audit)
    reduction_examples(audit)
    interval_certificates(audit)
    jacobians(audit)
    chord_certificates(audit)
    two_sphere(audit)
    witness_report = obstruction(audit)
    require(len(audit.controls) == len(set(audit.controls.values())) >= 80,
            "Insufficient distinct rejected mathematical corruptions")
    return {"status": "PASS", "controls": audit.controls,
            "negative_control_count": len(audit.controls),
            "coefficient_or_scalar_equalities": audit.identities,
            "positive_predicate_runs": audit.families,
            "obstruction": witness_report,
            "scope": "Exact algebra and rational configurations. The integral proofs are analytic."}


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--mode", choices=("quick", "standard", "full", "neg_controls", "selfcheck", "all"),
                        default="all", help="All choices run the same complete certificate.")
    parser.parse_args()
    print(json.dumps(run(), sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
