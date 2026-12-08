import sys
import numpy as np
from math import isqrt

LIM = 2048


def primes_upto(n):
    s = np.ones(n + 1, dtype=bool)
    s[:2] = False
    for i in range(2, isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = False
    return [int(p) for p in np.nonzero(s)[0]]


class Squarefree:
    def __init__(self, X):
        self.L = isqrt(X)
        R = isqrt(X // 4) + 2
        sf = np.ones(self.L + 1, dtype=np.int64)
        sf[0] = 0
        for p in primes_upto(isqrt(self.L) + 1):
            sf[p * p::p * p] = 0
        self.flags = sf
        self.table = np.cumsum(sf)
        mu = np.ones(R + 1, dtype=np.int8)
        for p in primes_upto(R):
            mu[p::p] *= -1
            if p * p <= R:
                mu[p * p::p * p] = 0
        mu[0] = 0
        self.mertens = np.cumsum(mu, dtype=np.int64)

    def __call__(self, z):
        if z <= self.L:
            return int(self.table[z])
        M = self.mertens
        s = isqrt(z)
        c = min(int(round(z ** (1 / 3))), s)
        t = 0
        for e in range(1, c + 1):
            m = int(M[e] - M[e - 1])
            if m:
                t += m * (z // (e * e))
        e = c + 1
        while e <= s:
            q = z // (e * e)
            hi = min(isqrt(z // q), s)
            t += q * int(M[hi] - M[e - 1])
            e = hi + 1
        return t


def count(J, mode=0, ta=2, tb=1):
    X = 10 ** J
    sf = Squarefree(X)
    R = isqrt(X // 4) + 2
    pr = primes_upto(max(R, 100000))
    isprime = np.zeros(R + 1, dtype=np.int32)
    isprime[[p for p in pr if p <= R]] = 1
    pi = np.cumsum(isprime)
    P10 = [10 ** j for j in range(J + 1)]
    tr = ta / tb
    ab = [0] * (J + 1)
    pf = [0] * (J + 1)
    stack = []

    sqfree = 0
    for n in range(1, LIM):
        if all(n % (d * d) for d in range(2, isqrt(n) + 1)):
            sqfree |= 1 << n
    multiples = {p: sum(1 << n for n in range(p, LIM, p)) for p in pr if p < LIM}

    def smooth_sum(i, z, sg):
        t = sg * sf(z)
        for a in range(i, len(stack)):
            p = stack[a]
            if p > z:
                break
            t += smooth_sum(a, z // p, -sg)
        return t

    def coprime_count(q0):
        if q0 >= LIM:
            return smooth_sum(0, q0, 1)
        v = sqfree & ((2 << q0) - 1)
        for p in stack:
            if p > q0:
                break
            v &= ~multiples[p]
        return v.bit_count()

    def local_gain(p):
        return 1 + 1 / p if mode == 0 else p / (p - 1)

    def tail_gain(r, i):
        g = 1.0
        while i < len(pr) and pr[i] ** 2 <= r:
            q = pr[i]
            r //= q * q
            g *= local_gain(q)
            i += 1
        return g

    def local_sigma(p, e):
        if mode == 0:
            return sum(p ** d for d in range(1, e + 1) if e % d == 0)
        return sum(p ** d for d in range(1, e + 1))

    table = {"limit": 0, "cum": None}

    def build_table(vmax):
        f = sf.flags[:vmax + 1].copy()
        for p in stack:
            if p > vmax:
                break
            f[p::p] = 0
        table["cum"] = np.cumsum(f)
        table["limit"] = vmax

    def lookup(v):
        if v > table["limit"]:
            return coprime_count(v)
        return int(table["cum"][v])

    def icbrt(y):
        r = int(round(y ** (1 / 3)))
        while r ** 3 > y:
            r -= 1
        while (r + 1) ** 3 <= y:
            r += 1
        return r

    def bulk(k, s, sg):
        bs = tb * sg
        full = bs >= ta * k
        d = 1 if full else ta * k - bs
        T = 0 if full else bs // d
        exact = (not full) and bs % d == 0
        plim = float("inf") if full else (T - 1 if exact else T)
        table["limit"] = 0
        yt = P10[J] // k
        ht = min(isqrt(yt), plim, R)
        if ht >= pr[s]:
            vt = yt // (pr[s] * pr[s])
            vl = yt // (ht * ht)
            cnt = int(pi[ht]) - s
            if vt >= LIM and min(cnt, vt - vl + 1) * 64 >= vt:
                build_table(vt)
        j = J
        while j >= 1 and P10[j] >= k:
            y = P10[j] // k
            hi = min(isqrt(y), plim, R)
            if hi >= pr[s]:
                e = int(pi[hi])
                vmax = y // (pr[s] * pr[s])
                vmin = y // (hi * hi)
                if e - s <= vmax - vmin + 1:
                    for t in range(s, e):
                        ab[j] += lookup(y // (pr[t] * pr[t]))
                else:
                    prev = s
                    for v in range(vmax, vmin - 1, -1):
                        up = min(isqrt(y // v), hi)
                        c = int(pi[up])
                        if c > prev:
                            ab[j] += (c - prev) * lookup(v)
                            prev = c
            if exact and 1 < T <= R:
                if T * T <= y and int(pi[T]) > s and int(pi[T]) - int(pi[T - 1]) == 1:
                    pf[j] += lookup(y // (T * T))
            j -= 1

    def visit(k, idx, sg):
        if k > 1 and tb * sg >= ta * k:
            strict = tb * sg > ta * k
            j = J
            while j >= 1 and P10[j] >= k:
                q = coprime_count(P10[j] // k)
                if strict:
                    ab[j] += q
                else:
                    pf[j] += q
                j -= 1
        h = sg / k
        c3 = icbrt(X // k)
        i = idx
        stopped = False
        while i < len(pr) and pr[i] <= c3:
            p = pr[i]
            if h * local_gain(p) * tail_gain(X // (k * p * p), i + 1) < tr - 1e-9:
                stopped = True
                break
            stack.append(p)
            kk = k * p
            e = 2
            while True:
                kk *= p
                visit(kk, i + 1, sg * local_sigma(p, e))
                if kk > X // p:
                    break
                e += 1
            stack.pop()
            i += 1
        if not stopped and i < len(pr) and k <= X // (pr[i] * pr[i]):
            bulk(k, i, sg)

    sys.setrecursionlimit(10000)
    visit(1, 0, 1)
    return ab, pf


if __name__ == "__main__":
    J = int(sys.argv[1])
    mode = int(sys.argv[2]) if len(sys.argv) > 2 else 0
    ta = int(sys.argv[3]) if len(sys.argv) > 3 else 2
    tb = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    ab, pf = count(J, mode, ta, tb)
    for j in range(1, J + 1):
        print(f"1e{j} abundant={ab[j]} perfect={pf[j]}")
