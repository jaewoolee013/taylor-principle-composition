"""Rational checks for the two policy rules, the unit pair and the double root.
Run with Python 3.9 or newer. This file uses only the standard library.
"""
from fractions import Fraction as F
from itertools import permutations
from math import comb


def check(condition, message):
    if not condition:
        raise ValueError(message)


def invariants(inputs):
    # Coordinates are lagged output, inflation, rate, current output and inflation.
    h, g, r, b, k, v, p, y = map(F, inputs)
    I = [[F(i == j) for j in range(5)] for i in range(5)]
    M = [I[3], I[4], [], [], []]
    for ly, lp, lr, Y, pi in I:
        R = r * lr + (1 - r) * (p * pi + y * Y)
        next_pi = g * pi + (pi - g * lp - k * (v * Y + (Y - h*ly)/(1-h))) / b
        next_Y = (1+h)*Y - h*ly + (1-h)*(R - next_pi)
        for row, term in zip(M[2:], (R, next_Y, next_pi)):
            row.append(term)
    # Coefficients of b det(z I - M) in ascending order, via Leibniz.
    coef = [F(0)]*6
    for perm in permutations(range(5)):
        inversions = sum(perm[i] > perm[j] for i in range(5) for j in range(i+1, 5))
        term = [b * (-1)**inversions]
        for i, j in enumerate(perm):
            term = [-M[i][j]*x + I[i][j]*t for x, t in zip(term+[0], [0]+term)]
        coef = [x+t for x,t in zip(coef, term)]
    A, B, D = 1+(1-h)*v, r+(1-r)*p, (1-h)*(1-r)*y
    for z in range(-1, 5):
        Q = (z-1)*(z-h)*(z-r) - D*z*z
        expected = Q*(z-g)*(b*z-1) - k*(A*z-h)*z*z*(z-B)
        check(sum(c*z**i for i,c in enumerate(coef)) == expected, "characteristic polynomial")
    c = (1-b)*(1-g)/(k*(1+v))
    G = p+c*y
    check(sum(coef) == (1-h)*(1-r)*k*(1+v)*(G-1), "long-run identity")
    # Cayley transform, exterior mapped to the right half-plane.
    cayley = [F(0)]*6
    for j, a in enumerate(coef):
        for i in range(j+1):
            for s in range(6-j):
                cayley[i+s] += a*comb(j,i)*comb(5-j,s)*(-1)**s
    q, U, E = h*g*r, h*g+h*r+g*r, (1-h)*(1-g)*(1-r)
    M0, C = U-3*q-b*(1-q), (1-b)*(1-U+2*q)-b*E

    def signs(u):
        J = 4*q*u*u+2*M0*u-(1-b)*E+(g-b)*D+k*(h*(B-1)-(A-h))
        K = sum(coef)+2*u*(C+b*D+k*A-2*(q-b)*u)
        return tuple((w > 0)-(w < 0) for w in (J, K))

    return c, G, coef, cayley, signs


def regular_routh(poly):
    # The regular algorithm applies only after removing known axis factors.
    top, lower = poly[::-1][::2]+[0]*len(poly), poly[::-1][1::2]+[0]*len(poly)
    pivots = [top[0], lower[0]]
    while len(pivots) < len(poly):
        check(lower[0] != 0, "singular Routh table")
        top, lower = lower, [top[j+1] - top[0]*lower[j+1]/lower[0]
                             for j in range(len(lower)-1)]+[0]
        pivots.append(lower[0])
    check(all(pivots), "root on the imaginary axis")
    return sum(a*b < 0 for a,b in zip(pivots, pivots[1:]))


def main():
    base = (F(99,100), F(199,200), F(249,250), F(9,10), F(109,4851000), 6)
    for label, p, y, outside, sign in (
        ("A", F(2141,2180), F(1,10), 4, -1), ("B", F(362,545), F(1,5), 2, 1)
    ):
        c, G, coeffs, poly, signs = invariants((*base, p, y))
        check((c, G) == (F(693,218), F(13,10)), "policy coefficients")
        for u in (F(1,3800), F(13,50000)):
            check(signs(u) == (sign, sign), "signs of J and K")
        check(regular_routh(poly) == outside, "policy root count")
        print(label, "G =", G, "split =", (5-outside, 0, outside))
    _, _, _, poly, signs = invariants((*([F(9,10)]*3), F(1,10), F(89,3375), 20, F(272,267), 0))
    check(signs(F(1,12)) == (0,0), "contact")
    # Exact division by 1 + 23 s^2, followed by the regular cubic.
    rem = poly[:]
    for j in range(4):
        rem[j+2] -= 23 * rem[j]
    check(rem[4:] == [0,0] and regular_routh(rem[:4]) == 2, "contact root count")
    print("Unit pair, split =", (1,2,2))

    h = g = b = F(1,2)
    r, k, v, z = F(1,3), F(3,16), F(1), F(2)
    _, _, coeffs, _, _ = invariants((h,g,r,b,k,v,F(5,2),0))
    shifted = [sum(a*comb(i,j)*z**(i-j) for i,a in enumerate(coeffs) if i >= j)
               for j in range(3)]
    check(shifted == [0,0,F(5,2)], "multiplicity at 2")
    A = 1+(1-h)*v
    Q, H = (z-1)*(z-h)*(z-r), (A*z-h)*(z-r)
    dQ, dH = (z-h)*(z-r)+(z-1)*(z-r)+(z-1)*(z-h), A*(z-r)+(A*z-h)
    minor = -k*(1-h)*b*z*z*(H*dQ-Q*dH)
    check(minor == F(-25,12), "derivative row")
    print("Repeated root at 2, derivative minor =", minor)


if __name__ == "__main__":
    main()
