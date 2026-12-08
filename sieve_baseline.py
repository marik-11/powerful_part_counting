import sys
import numpy as np
from math import isqrt


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.nonzero(s)[0]


def count(J, ta=2, tb=1, seg=1 << 21):
    N = 10 ** J
    pr = [int(p) for p in primes_upto(isqrt(N) + 1)]
    res = {"e": [0, 0], "c": [0, 0]}
    lo = 1
    while lo <= N:
        hi = min(lo + seg - 1, N)
        n = np.arange(lo, hi + 1, dtype=np.int64)
        rem = n.copy()
        se = np.ones(n.size, dtype=np.int64)
        sc = np.ones(n.size, dtype=np.int64)
        for p in pr:
            if p * p > hi:
                break
            s = (lo + p - 1) // p * p
            if s > hi:
                continue
            sl = slice(s - lo, None, p)
            idx = np.arange(s - lo, n.size, p)
            r = rem[idx]
            e = np.zeros(idx.size, dtype=np.int64)
            a = np.zeros(idx.size, dtype=np.int64)
            b = np.zeros(idx.size, dtype=np.int64)
            w = np.ones(idx.size, dtype=np.int64)
            while True:
                m = (r % p == 0)
                if not m.any():
                    break
                r = np.where(m, r // p, r)
                e += m
            rem[idx] = r
            emax = int(e.max())
            fe = np.zeros(emax + 1, dtype=np.int64)
            fc = np.zeros(emax + 1, dtype=np.int64)
            for ee in range(1, emax + 1):
                fc[ee] = sum(p ** j for j in range(1, ee + 1))
                fe[ee] = sum(p ** d for d in range(1, ee + 1) if ee % d == 0)
            se[idx] *= fe[e]
            sc[idx] *= fc[e]
        big = rem > 1
        se = se * np.where(big, rem, 1)
        sc = sc * np.where(big, rem, 1)
        res["e"][0] += int((se * tb > ta * n).sum())
        res["e"][1] += int((se * tb == ta * n).sum())
        res["c"][0] += int((sc * tb > ta * n).sum())
        res["c"][1] += int((sc * tb == ta * n).sum())
        lo = hi + 1
    return res


if __name__ == "__main__":
    ta = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    tb = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    print(count(int(sys.argv[1]), ta, tb))
