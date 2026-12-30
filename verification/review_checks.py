"""Finite diagnostics for the flat EW review. Run with Python 3.9 or later."""
from fractions import Fraction
from itertools import product
from math import exp, factorial, fsum, isclose, log, pi, sqrt


def check(ok, case):
    if not ok:
        raise AssertionError(case)


def cost(weights, gaps, ends, mask):
    """Merge intervening gaps by minimum. Fixed endpoints have weight zero."""
    selected = [i for i in range(len(weights)) if mask & (1 << i)]
    total = sum(weights[i] for i in selected)
    if ends:
        selected = [0] + [i + 1 for i in selected]
    if ends == 2:
        selected.append(len(weights) + 1)
    merged = [min(gaps[i:j]) for i, j in zip(selected, selected[1:])]
    return total - sum(merged) + (min(merged) if ends == 2 else 0)


def configurations():
    """Test the subset inequality and the support of the alternating sum."""
    count = 0
    for k in range(1, 6):
        masks = range(1 << k)
        subsets = [[j for j in masks if i & j == j] for i in masks]
        sign = [(-1) ** bin(i).count("1") for i in masks]
        for ends in (0, 1, 2):
            for bits in product((0, 1), repeat=2*k - 1 + ends):
                count += 1
                case = (k, ends, bits)
                s = [cost(bits[:k], bits[k:], ends, i) for i in masks]
                for i in masks:
                    for j in range(i):
                        check(s[i | j] + s[i & j] <= s[i] + s[j], (case, i, j))
                good = [int(all(s[j] >= 0 for j in row)) for row in subsets]
                d = [sum(sign[i ^ j] * good[j] for j in subsets[i]) for i in masks]
                for i in masks:
                    check(sum(d[j] for j in subsets[i]) == good[i], (case, i))
                    if i and d[i]:
                        check(s[i] < 0 and all(s[i] <= s[j] for j in subsets[i]), (case, i))
    print(count, "binary configurations with zero, one or two fixed endpoints")


def coefficients():
    """Compare the power series with the inverse exponential integral at g=2."""
    # z A' = A U, U = exp(A), A'(0) = 1.
    a, u = [Fraction(0), Fraction(1)], [Fraction(1), Fraction(1)]
    for k in range(2, 41):
        a.append(sum(a[i]*u[k-i] for i in range(1, k)) / (k-1))
        u.append(sum(i*a[i]*u[k-i] for i in range(1, k+1)) / k)
    check(2*a[2] == 2 and u[2] == Fraction(3, 2), "coefficients of degree two")
    z = 2 / (4*pi)
    lo, hi = 0.1, 0.3
    for _ in range(64):
        mid = (lo + hi) / 2
        log_z = log(mid) + fsum((-mid)**j/(j*factorial(j)) for j in range(1, 30))
        if log_z < log(z):
            lo = mid
        else:
            hi = mid
    A = (lo + hi) / 2
    variance = A * exp(A) / z
    series = fsum(k * float(a[k]) * z**(k-1) for k in range(1, len(a)))
    fixed = fsum(float(uk) * z**k for k, uk in enumerate(u))
    check(isclose(series, variance, rel_tol=1e-13), "free series")
    check(isclose(fixed, exp(A), rel_tol=1e-13), "fixed endpoint series")
    observed = (round(A, 5), round(variance, 5), round(sqrt(variance-1), 3),
                round(100*(1-1/variance)))
    check(observed == (0.19097, 1.45236, 0.673, 31), "README example")
    print(f"g=2, A={A:.12g}, variance coefficient={variance:.12g}")


def two_frequencies():
    """Check the algebra with exact rationals, including cancellation at one frequency."""
    count = 0
    for D, L, C, tau, g in product((1, 2, 5), (1, 3), range(-4, 5), (1, 10), range(11)):
        tau, g = Fraction(tau, 100), Fraction(g, 100)
        x, y = tau*C - D*g, tau*(C+L) - D*g
        check(y-x == L*tau and C*y-(C+L)*x == D*L*g, (x, y))
        check(D*L*(tau+g) <= (2*D+abs(C)+abs(C+L))*max(abs(x), abs(y)), (x, y))
        count += 1
    print(count, "exact two-frequency checks")


def absolute_contraction():
    """A signed contraction may vanish while a mixed difference is nonzero.

    Two times, two atoms at each time, counting measure, symmetric extension.
    This is a test of an inference for general kernels, not a PAM example.
    At frequency pi the two phases are -1 and 1.
    """
    q, phase = (1, 2), (-1, 1)
    block = ((4, -2), (-2, 1))
    delta = [z - 1 for z in phase]
    signed = [sum(f * x for f, x in zip(row, q)) for row in block]
    absolute = [sum(abs(f * x) for f, x in zip(row, q)) for row in block]
    mixed = [sum(f * x for f, x in zip(row, delta)) for row in block]
    term = sum(z * m**2 for z, m in zip(phase, mixed))
    check(signed == [0, 0] and term == -48, "signed cancellation")
    check(abs(term) <= pi**2 * sum(d**2 for d in absolute), "absolute bound")
    print("Signed contraction zero, mixed term", term)


def weighted_displacement():
    """Check the square expansion in Lemma 5.1 on a symmetric two-state chain."""
    K = ((Fraction(3, 4), Fraction(1, 4)), (Fraction(1, 4), Fraction(3, 4)))
    states = range(2)
    P = [[sum(K[i][k]*K[k][j] for k in states) for j in states] for i in states]
    check(all(K[i][j] <= 2*P[i][j] for i in states for j in states), "kernel domination")

    def evolve(values):
        return [sum(P[i][j]*values[j] for j in states) for i in states]

    count = 0
    for f in product(range(-2, 3), repeat=2):
        g = evolve(f)
        for h in product(range(3), repeat=2):
            earlier = evolve(h)
            drop = sum(earlier[i]*f[i]**2 - h[i]*g[i]**2 for i in states)
            check(drop == sum(h[i]*P[i][j]*(f[j]-g[i])**2
                              for i in states for j in states), "weighted square identity")
            error = sum(h[i]**2*K[i][j]*(f[j]-g[i])**2 for i in states for j in states)
            check(0 <= error <= 2*max(h)*drop, "weighted displacement")
            count += 1
    print(count, "exact weighted displacement checks")


if __name__ == "__main__":
    configurations()
    coefficients()
    two_frequencies()
    absolute_contraction()
    weighted_displacement()
