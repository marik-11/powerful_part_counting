#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

typedef uint64_t u64;
typedef unsigned __int128 u128;
typedef long long ll;

#define LIM 2048
#define LIMW (LIM / 64)
#define TINY 65536
#define SEG (1 << 18)

static u64 X, L, R, tiny_lim;
static int J, MODE;
static u64 TA = 2, TB = 1;
static long double TR = 2.0L;
static uint64_t *bits;
static uint32_t *pref;
static uint64_t *pbits;
static uint64_t *cpw;
static uint32_t *cpp;
static u64 cp_limit;
static uint32_t *ppref;
static uint16_t tiny[TINY];
static int16_t *M;
static uint32_t *pr;
static size_t np, nsmall;
static u64 P10[20];
static ll A[20], P[20];
static u64 nodes, leaves, bulk_leaves;
static uint64_t SFW[LIMW];
static uint64_t (*MMW)[LIMW];
static u64 stk[40];
static size_t stki[40];
static int sw;

static inline u64 isq(u64 n)
{
    u64 r = (u64)sqrt((double)n);
    while (r * r > n) r--;
    while ((r + 1) * (r + 1) <= n) r++;
    return r;
}

static inline ll sf_table(u64 z)
{
    return pref[z >> 6] + __builtin_popcountll(bits[z >> 6] & ((2ULL << (z & 63)) - 1));
}

static ll sf_mertens(u64 z)
{
    u64 s = isq(z);
    u64 c = (u64)cbrtl((long double)z);
    if (c > s) c = s;
    ll t = 0;
    for (u64 e = 1; e <= c; e++) {
        int m = M[e] - M[e - 1];
        if (m) t += m * (ll)(z / (e * e));
    }
    for (u64 e = c + 1; e <= s;) {
        u64 q = z / (e * e);
        u64 hi = isq(z / q);
        if (hi > s) hi = s;
        t += (ll)q * (M[hi] - M[e - 1]);
        e = hi + 1;
    }
    return t;
}

static inline ll sf(u64 z)
{
    if (z <= tiny_lim) return tiny[z];
    return z <= L ? sf_table(z) : sf_mertens(z);
}

static ll smooth_sum(int i, u64 z, int sg)
{
    ll t = sg * sf(z);
    for (int a = i; a < sw; a++) {
        u64 p = stk[a];
        if (p > z) break;
        t += smooth_sum(a, z / p, -sg);
    }
    return t;
}

static ll coprime_count(u64 q0)
{
    if (q0 >= LIM) return smooth_sum(0, q0, 1);
    size_t nw = q0 >> 6;
    ll c = 0;
    for (size_t w = 0; w <= nw; w++) {
        uint64_t v = SFW[w];
        for (int t = 0; t < sw && stk[t] <= q0; t++) v &= ~MMW[stki[t]][w];
        if (w == nw) v &= (2ULL << (q0 & 63)) - 1;
        c += __builtin_popcountll(v);
    }
    return c;
}

static inline long double local_gain(u64 p)
{
    return MODE == 0 ? 1.0L + 1.0L / p : (long double)p / (p - 1);
}

static long double tail_gain(u64 r, size_t i)
{
    long double g = 1;
    for (; i < np; i++) {
        u64 q = pr[i];
        if (q * q > r) break;
        r /= q * q;
        g *= local_gain(q);
    }
    return g;
}

static u128 local_sigma(int e, const u128 *pw)
{
    u128 s = 0;
    for (int d = 1; d <= e; d++)
        if (MODE == 1 || e % d == 0) s += pw[d];
    return s;
}


static inline u64 pi_count(u64 t)
{
    return ppref[t >> 6] + __builtin_popcountll(pbits[t >> 6] & ((2ULL << (t & 63)) - 1));
}

static u64 icbrt(u64 y)
{
    u64 r = (u64)cbrtl((long double)y);
    while (r * r * r > y) r--;
    while ((r + 1) * (r + 1) * (r + 1) <= y) r++;
    return r;
}

static inline u64 clamp64(u128 v)
{
    return v > (u128)~0ULL ? ~0ULL : (u64)v;
}

static void build_coprime_table(u64 vmax)
{
    size_t nw = (vmax >> 6) + 1;
    memcpy(cpw, bits, nw * 8);
    for (int t = 0; t < sw && stk[t] <= vmax; t++)
        for (u64 m = stk[t]; m <= vmax; m += stk[t]) cpw[m >> 6] &= ~(1ULL << (m & 63));
    uint32_t acc = 0;
    for (size_t w = 0; w < nw; w++) { cpp[w] = acc; acc += __builtin_popcountll(cpw[w]); }
    cp_limit = vmax;
}

static inline ll coprime_lookup(u64 v)
{
    if (v > cp_limit) return coprime_count(v);
    return cpp[v >> 6] + __builtin_popcountll(cpw[v >> 6] & ((2ULL << (v & 63)) - 1));
}

static void bulk_children(u64 k, size_t s, u128 sg)
{
    u128 bs = (u128)TB * sg;
    int all = bs >= (u128)TA * k;
    u128 d = all ? 1 : (u128)TA * k - bs;
    u128 T = all ? 0 : bs / d;
    int exact = !all && bs % d == 0;
    u64 plim = all ? ~0ULL : clamp64(exact ? T - 1 : T);
    cp_limit = 0;
    {
        u64 yt = P10[J] / k;
        u64 ht = isq(yt);
        if (ht > plim) ht = plim;
        if (ht >= pr[s]) {
            u64 vt = yt / ((u64)pr[s] * pr[s]);
            u64 vl = yt / (ht * ht);
            u64 cnt = pi_count(ht) - s;
            u64 work = cnt < vt - vl + 1 ? cnt : vt - vl + 1;
            if (vt >= LIM && work * 64 >= vt) build_coprime_table(vt);
        }
    }
    for (int j = J; j >= 1 && P10[j] >= k; j--) {
        u64 y = P10[j] / k;
        u64 hi = isq(y);
        if (hi > plim) hi = plim;
        if (hi > R) hi = R;
        if (hi >= pr[s]) {
            u64 e = pi_count(hi);
            u64 vmax = y / ((u64)pr[s] * pr[s]);
            u64 vmin = y / (hi * hi);
            if (j == J) bulk_leaves += e - s;
            if (e - s <= vmax - vmin + 1) {
                for (u64 t = s; t < e; t++) A[j] += coprime_lookup(y / ((u64)pr[t] * pr[t]));
            } else {
                u64 prev = s;
                for (u64 v = vmax; v >= vmin; v--) {
                    u64 up = isq(y / v);
                    if (up > hi) up = hi;
                    u64 c = pi_count(up);
                    if (c > prev) {
                        A[j] += (ll)(c - prev) * coprime_lookup(v);
                        prev = c;
                    }
                }
            }
        }
        if (exact && T > 1 && T <= (u128)R) {
            u64 t = (u64)T;
            if (t * t <= y && pi_count(t) > s && pi_count(t) - pi_count(t - 1) == 1) {
                P[j] += coprime_lookup(y / (t * t));
                if (j == J) bulk_leaves++;
            }
        }
    }
}

static void visit(u64 k, size_t idx, u128 sg)
{
    nodes++;
    if (k > 1 && (u128)TB * sg >= (u128)TA * k) {
        int strict = (u128)TB * sg > (u128)TA * k;
        leaves++;
        for (int j = J; j >= 1 && P10[j] >= k; j--) {
            ll q = coprime_count(P10[j] / k);
            if (strict) A[j] += q; else P[j] += q;
        }
    }
    long double h = (long double)sg / (long double)k;
    u64 c3 = icbrt(X / k);
    size_t i = idx;
    int stopped = 0;
    for (; i < np && pr[i] <= c3; i++) {
        u64 p = pr[i];
        if (h * local_gain(p) * tail_gain(X / (k * p * p), i + 1) < TR - 1e-9L) { stopped = 1; break; }
        u128 pw[64];
        pw[0] = 1;
        pw[1] = p;
        stk[sw] = p;
        stki[sw++] = i;
        u64 kk = k * p;
        for (int e = 2;; e++) {
            kk *= p;
            pw[e] = pw[e - 1] * p;
            visit(kk, i + 1, sg * local_sigma(e, pw));
            if (kk > X / p) break;
        }
        sw--;
    }
    if (!stopped && i < np && k <= X / ((u64)pr[i] * pr[i])) bulk_children(k, i, sg);
}

static void coreful_perfect_from_perfect(void)
{
    static const int mersenne[] = {2, 3, 5, 7, 13, 17, 19};
    for (int j = 1; j <= J; j++) {
        ll total = 0;
        for (size_t t = 0; t < sizeof mersenne / sizeof *mersenne; t++) {
            u64 q = mersenne[t];
            u64 r = (1ULL << q) - 1;
            u128 n0 = ((u128)1 << q) * r * r;
            if (n0 > P10[j]) continue;
            stk[0] = 2;
            stk[1] = r;
            sw = 2;
            total += smooth_sum(0, P10[j] / (u64)n0, 1);
        }
        P[j] = total;
    }
    sw = 0;
}

static void coreful_triperfect_from_triperfect(void)
{
    static const struct { u64 n0; int np; u64 p[6]; } tp[] = {
        {3600ULL, 3, {2, 3, 5}},
        {28224ULL, 3, {2, 3, 7}},
        {1071645696ULL, 4, {2, 3, 11, 31}},
        {1651818858099200ULL, 6, {2, 5, 7, 19, 37, 73}},
        {532098668445696ULL, 5, {2, 3, 11, 43, 127}},
        {317519577357516800ULL, 6, {2, 5, 7, 19, 31, 151}},
    };
    for (int j = 1; j <= J; j++) {
        ll total = 0;
        for (size_t t = 0; t < sizeof tp / sizeof *tp; t++) {
            if (tp[t].n0 > P10[j]) continue;
            sw = tp[t].np;
            for (int a = 0; a < sw; a++) stk[a] = tp[t].p[a];
            total += smooth_sum(0, P10[j] / tp[t].n0, 1);
        }
        P[j] = total;
    }
    sw = 0;
}

static void sieve_primes(u64 n)
{
    size_t cap = n / 10 + 1000;
    pr = malloc(cap * 4);
    u64 sq = isq(n) + 1;
    uint8_t *base = calloc(sq + 1, 1);
    size_t nb = 0;
    uint32_t *bp = malloc((sq / 2 + 10) * 4);
    for (u64 i = 2; i <= sq; i++) {
        if (base[i]) continue;
        bp[nb++] = i;
        for (u64 j = i * i; j <= sq; j += i) base[j] = 1;
    }
    free(base);
    uint8_t *seg = malloc(SEG);
    for (u64 lo = 0; lo <= n; lo += SEG) {
        u64 hi = lo + SEG - 1 < n ? lo + SEG - 1 : n;
        memset(seg, 1, hi - lo + 1);
        for (size_t t = 0; t < nb; t++) {
            u64 p = bp[t];
            if (p * p > hi) break;
            u64 s = (lo + p - 1) / p * p;
            if (s < p * p) s = p * p;
            for (u64 j = s; j <= hi; j += p) seg[j - lo] = 0;
        }
        for (u64 i = lo < 2 ? 2 : lo; i <= hi; i++) {
            if (!seg[i - lo]) continue;
            if (np >= cap) { cap *= 2; pr = realloc(pr, cap * 4); }
            pr[np++] = i;
        }
    }
    free(seg);
    free(bp);
}

static void build_primebits(void)
{
    size_t W = (R >> 6) + 2;
    pbits = calloc(W, 8);
    ppref = malloc(W * 4);
    for (size_t i = 0; i < np && pr[i] <= R; i++) pbits[pr[i] >> 6] |= 1ULL << (pr[i] & 63);
    uint32_t acc = 0;
    for (size_t w = 0; w < W; w++) { ppref[w] = acc; acc += __builtin_popcountll(pbits[w]); }
}

static void build_squarefree(void)
{
    size_t W = (L >> 6) + 2;
    bits = malloc(W * 8);
    pref = malloc(W * 4);
    memset(bits, 0xff, W * 8);
    u64 blk = 1 << 21;
    for (u64 lo = 0; lo <= L; lo += blk) {
        u64 hi = lo + blk - 1 < L ? lo + blk - 1 : L;
        for (size_t i = 0; i < np && (u64)pr[i] * pr[i] <= hi; i++) {
            u64 s = (u64)pr[i] * pr[i];
            u64 j = (lo + s - 1) / s * s;
            for (; j <= hi; j += s) bits[j >> 6] &= ~(1ULL << (j & 63));
        }
    }
    bits[0] &= ~1ULL;
    uint32_t acc = 0;
    for (size_t w = 0; w < W; w++) { pref[w] = acc; acc += __builtin_popcountll(bits[w]); }
    tiny_lim = L < TINY - 1 ? L : TINY - 1;
    for (u64 z = 0; z <= tiny_lim; z++) tiny[z] = sf_table(z);
}

static void build_mertens(void)
{
    M = malloc((R + 1) * 2);
    int8_t *mu = malloc(SEG);
    uint32_t *cof = malloc(SEG * 4);
    int s = 0;
    u64 sq = isq(R) + 1;
    for (u64 lo = 0; lo <= R; lo += SEG) {
        u64 hi = lo + SEG - 1 < R ? lo + SEG - 1 : R;
        u64 len = hi - lo + 1;
        for (u64 i = 0; i < len; i++) { mu[i] = 1; cof[i] = 1; }
        for (size_t t = 0; t < np && pr[t] <= sq; t++) {
            u64 p = pr[t];
            for (u64 j = (lo + p - 1) / p * p; j <= hi; j += p) { mu[j - lo] = -mu[j - lo]; cof[j - lo] *= p; }
            u64 p2 = p * p;
            for (u64 j = (lo + p2 - 1) / p2 * p2; j <= hi; j += p2) mu[j - lo] = 0;
        }
        for (u64 i = 0; i < len; i++) {
            u64 n = lo + i;
            int m = mu[i];
            if (n == 0) m = 0;
            else if (cof[i] != n) m = -m;
            s += m;
            if (s > 32767 || s < -32768) { fprintf(stderr, "overflow\n"); exit(1); }
            M[n] = s;
        }
    }
    free(mu);
    free(cof);
}

static void build_masks(void)
{
    for (int n = 1; n < LIM; n++) {
        int ok = 1;
        for (int d = 2; d * d <= n; d++) if (n % (d * d) == 0) ok = 0;
        if (ok) SFW[n >> 6] |= 1ULL << (n & 63);
    }
    nsmall = 0;
    while (nsmall < np && pr[nsmall] < LIM) nsmall++;
    MMW = calloc(nsmall, sizeof *MMW);
    for (size_t i = 0; i < nsmall; i++)
        for (u64 n = pr[i]; n < LIM; n += pr[i]) MMW[i][n >> 6] |= 1ULL << (n & 63);
}

int main(int argc, char **argv)
{
    J = atoi(argv[1]);
    MODE = argc > 2 ? atoi(argv[2]) : 0;
    if (MODE >= 2 && argc > 3) { fprintf(stderr, "modes 2 and 3 have no threshold\n"); return 1; }
    if (argc > 4) { TA = strtoull(argv[3], 0, 10); TB = strtoull(argv[4], 0, 10); }
    TR = (long double)TA / TB;
    P10[0] = 1;
    for (int i = 1; i < 20; i++) P10[i] = P10[i - 1] * 10;
    X = P10[J];
    L = isq(X);
    R = isq(X / 4) + 2;
    u64 pl = R > 100000 ? R : 100000;
    sieve_primes(pl);
    build_primebits();
    build_squarefree();
    build_mertens();
    build_masks();
    {
        size_t cw = (icbrt(X / 4) >> 6) + 4;
        cpw = malloc(cw * 8);
        cpp = malloc(cw * 4);
    }
    if (MODE == 2) coreful_perfect_from_perfect();
    else if (MODE == 3) coreful_triperfect_from_triperfect();
    else visit(1, 0, 1);
    printf("J=%d mode=%d nodes=%llu K=%llu\n", J, MODE, (unsigned long long)nodes, (unsigned long long)(leaves + bulk_leaves));
    for (int j = 1; j <= J; j++) printf("1e%d abundant=%lld perfect=%lld\n", j, A[j], P[j]);
    return 0;
}
