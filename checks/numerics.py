"""Independent numerical search for the largest eigenvalue (numpy only, about one minute).

For unit forms phi, chi, psi of degrees K, L, J in M = K + L + J orbitals the largest eigenvalue of a
K-particle reduced density matrix of N = K + L fermions is the maximum of |vol(phi ^ chi ^ psi)|^2.
The program maximises over one factor at a time (each step is exact, so the value never decreases),
from random complex starting points, and compares the best value found with
    Phi(a,b,c) = (a+b)! (a+c)! (b+c)! / (a! b! c! (a+b+c)!),   a = K//2, b = L//2, c = J//2.
This is evidence, not a proof: a search can only give lower bounds for the maximum.
"""
import sys
import time
from itertools import combinations
from math import factorial as f

import numpy as np


def phi_value(K, L, J):
    a, b, c = K // 2, L // 2, J // 2
    return f(a + b) * f(a + c) * f(b + c) / (f(a) * f(b) * f(c) * f(a + b + c))


def tensor(K, L, J):
    """index arrays (i, j, k) and signs of the trilinear form in the determinant bases"""
    M = K + L + J
    idx = [{c: n for n, c in enumerate(combinations(range(M), r))} for r in (K, L, J)]
    I, Jx, Kx, S = [], [], [], []
    full = set(range(M))
    for A in idx[0]:
        rest = sorted(full.difference(A))
        sA = sum(A) - K * (K - 1) // 2      # moves A to the front
        pos = {o: n for n, o in enumerate(rest)}
        for B in combinations(rest, L):
            C = tuple(o for o in rest if o not in B)
            sB = sum(pos[o] for o in B) - L * (L - 1) // 2
            I.append(idx[0][A]); Jx.append(idx[1][B]); Kx.append(idx[2][C]); S.append(1 - 2 * ((sA + sB) % 2))
    return [np.array(v) for v in (I, Jx, Kx)], np.array(S, float), [len(d) for d in idx]


def partial(ix, S, sizes, vs, t):
    o = [r for r in range(3) if r != t]
    p = S * vs[o[0]][ix[o[0]]] * vs[o[1]][ix[o[1]]]
    out = np.bincount(ix[t], p.real, sizes[t]) + 1j * np.bincount(ix[t], p.imag, sizes[t])
    return out.conj()


def search(K, L, J, seconds, rng):
    ix, S, sizes = tensor(K, L, J)
    best, starts, hits, target, t0 = 0.0, 0, 0, phi_value(K, L, J), time.time()
    while starts < 3 or time.time() - t0 < seconds:
        vs = [rng.normal(size=s) + 1j * rng.normal(size=s) for s in sizes]
        vs = [v / np.linalg.norm(v) for v in vs]
        old = 0.0
        for it in range(4000):
            for t in range(3):
                g = partial(ix, S, sizes, vs, t)
                val = np.linalg.norm(g)
                vs[t] = g / val
            if val**2 - old < 1e-13:
                break
            old = val**2
        starts += 1
        best = max(best, val**2)
        hits += abs(val**2 - target) < 1e-7
    return best, starts, hits, target


# legs (K, L, J), search time in seconds; the first list is covered by the theorems of the article,
# the second is not. (5,5,4) is settled by B. Kuprel (iis:2612.01685); (3,3,3) and (3,3,5) are open.
proved = [((2, 2, 2), 2), ((2, 1, 3), 2), ((2, 3, 3), 2), ((2, 4, 3), 2), ((2, 5, 3), 3), ((3, 3, 2), 2),
          ((3, 3, 4), 3), ((3, 5, 2), 3), ((3, 5, 4), 3), ((3, 4, 3), 3), ((3, 4, 4), 3), ((4, 4, 2), 2), ((4, 4, 4), 3)]
other_cases = [((3, 3, 3), 3), ((3, 3, 5), 4), ((5, 5, 4), 12)]
rng = np.random.default_rng(20261222)
bad = 0
print(" K  N  M    value found    Phi          starts  reached")
for legs, seconds in proved + other_cases:
    K, L, J = legs
    best, starts, hits, target = search(K, L, J, seconds, rng)
    note = "   (not covered by the article)" if (legs, seconds) in other_cases else ""
    print(f"{K:2d} {K+L:2d} {K+L+J:2d}   {best:.9f}   {target:.9f}   {starts:5d}   {hits:5d}{note}")
    sys.stdout.flush()
    bad += best > target + 1e-7
print("no value above Phi was found" if not bad else f"{bad} CASES ABOVE Phi")
sys.exit(int(bad > 0))
