// Verify the sharp open ray by strict ordering on certified chains. See ../README.md.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using Z = int64_t;
// Bit 0 is the target. Bit i+1 is the input x+i.
constexpr int N = 10;
// Polynomial variable Y = x + floor(width/2). Certify strict order for Y > pivot.
Z pivot;
struct Poly {
    array<int, N + 1> a{};
    int d = -1;
    int lead() const { return a[d]; }
    void normalize() {
        while (d >= 0 && !a[d])
            --d;
    }
};
Poly product(const Poly &a, const Poly &b) {
    Poly c;
    c.d = a.d + b.d;
    for (int i = 0; i <= a.d; i++)
        for (int j = 0; j <= b.d; j++)
            c.a[i + j] += a.a[i] * b.a[j];
    return c;
}
Poly sum(const Poly &a, const Poly &b, int sign) {
    Poly c;
    c.d = max(a.d, b.d);
    for (int i = 0; i <= c.d; i++)
        c.a[i] = a.a[i] + sign * b.a[i];
    c.normalize();
    return c;
}
struct Rat {
    Poly p, q;
};
using List = vector<Rat>;
List table[1 << N];
int countBits(int m) { return __builtin_popcount(m); }
void nonnegative(Z value) {
    if (value < 0)
        throw runtime_error("Horner certificate failed");
}
// Branches have norm <= 121500. Use 64 bits for comparisons of two
// branches that may reuse the same indices. Stop Horner evaluation once
// the leading partial value dominates every possible next coefficient.
constexpr Z cap = 15000000000LL;
void positive(const Poly &p) {
    Z v = 0;
    for (int i = p.d; i >= 0 && v <= cap / pivot; --i) {
        v = v * pivot + p.a[i];
        nonnegative(v);
    }
}
// Degree-k coefficient of a.p*b.q - b.p*a.q.
Z cross(const Rat &a, const Rat &b, int k) {
    Z v = 0;
    for (int i = max(0, k - b.q.d); i <= min(a.p.d, k); i++)
        v += Z(a.p.a[i]) * b.q.a[k - i];
    for (int i = max(0, k - b.p.d); i <= min(a.q.d, k); i++)
        v -= Z(a.q.a[i]) * b.p.a[k - i];
    return v;
}
// Lexicographic order at positive infinity is exact, even for coincident limits.
bool lessRat(const Rat &a, const Rat &b) {
    int u = a.p.d + b.q.d, v = b.p.d + a.q.d;
    if (u != v)
        return u < v;
    Z t = Z(a.p.lead()) * b.q.lead() - Z(b.p.lead()) * a.q.lead();
    if (t)
        return t < 0;
    for (int i = u - 1; i >= 0; i--) {
        Z c = cross(a, b, i);
        if (c)
            return c < 0;
    }
    return false;
}
// A successful test proves a < b on the entire open ray.
bool proven(const Rat &a, const Rat &b) {
    int top = max(a.p.d + b.q.d, b.p.d + a.q.d);
    Z v = 0;
    bool different = false;
    for (int i = top; i >= 0 && v <= cap / pivot; i--) {
        v = v * pivot + cross(b, a, i);
        if (v < 0)
            return false;
        different |= v != 0;
    }
    return different;
}
void proveLess(const Rat &a, const Rat &b) {
    if (!proven(a, b))
        throw runtime_error("intersecting or uncertified branches");
}
vector<List> chains[1 << N];
// Comparisons against the neighbors suffice by transitivity within a chain.
void avoid(int mask, const Rat &x) {
    if (chains[mask].empty())
        throw runtime_error("missing branch list");
    for (auto &l : chains[mask]) {
        auto it = lower_bound(l.begin(), l.end(), x, lessRat);
        if (it != l.end())
            proveLess(x, *it);
        if (it != l.begin())
            proveLess(*prev(it), x);
    }
}
// At an unoriented node one magnitude is the sum or product of the other two.
template <class F> void combine(const Rat &a, const Rat &b, F f) {
    auto ac = product(a.p, b.p), ad = product(a.p, b.q), bc = product(a.q, b.p),
         bd = product(a.q, b.q);
    f(Rat{sum(ad, bc, 1), bd});
    f(Rat{ac, bd});
    f(Rat{ad, bc});
    f(Rat{bc, ad});
    auto diff = sum(ad, bc, -1);
    if (diff.d >= 0) {
        if (diff.lead() < 0)
            for (int i = 0; i <= diff.d; i++)
                diff.a[i] = -diff.a[i];
        positive(diff);
        f(Rat{diff, bd});
    }
}
void build(int s, int d, int t) {
    auto &l = table[s];
    if (countBits(s) == 1) {
        int i = __builtin_ctz(s);
        Rat z;
        z.p.d = (i != 0);
        z.p.a[0] = i ? (i - 1 - d / 2) : t;
        if (i)
            z.p.a[1] = 1;
        z.q.d = 0;
        z.q.a[0] = 1;
        positive(z.p);
        l.push_back(z);
        chains[s].push_back(l);
        return;
    }
    for (int u = (s - 1) & s; u; u = (u - 1) & s)
        if (u < (s ^ u))
            for (auto &a : table[u])
                for (auto &b : table[s ^ u])
                    combine(a, b, [&](const Rat &x) { l.push_back(x); });
    sort(l.begin(), l.end(), lessRat);
    l.erase(unique(l.begin(), l.end(),
                   [](auto &a, auto &b) { return !lessRat(a, b) && !lessRat(b, a); }),
            l.end());
    l.shrink_to_fit();
    // Distinct functions may cross. Keep separate chains when necessary.
    for (auto &x : l) {
        size_t j = 0;
        while (j < chains[s].size() && !proven(chains[s][j].back(), x))
            ++j;
        if (j == chains[s].size())
            chains[s].emplace_back();
        chains[s][j].push_back(x);
    }
}
void certify(int d, int t, int last) {
    pivot = last + d / 2;
    int full = (1 << (d + 1)) - 1;
    Z total = 0, edges = 0, triples = 0;
    for (int s = 1; s <= full; s++) {
        table[s].clear();
        chains[s].clear();
        if (countBits(s) <= (d + 1) / 2)
            build(s, d, t);
        total += table[s].size();
    }
    cout << "width " << d << ", target " << t << ", x > " << last << ", branch values " << total
         << endl;
// Check every nonempty support of original inputs with the target attached.
#pragma omp parallel for schedule(dynamic) reduction(+ : edges, triples)
    for (int s = 1; s <= full; s += 2) {
        int n = countBits(s);
        if (n < 2)
            continue;
        // An edge with equally many leaves on both sides.
        if (n % 2 == 0)
            for (int i = (s - 1) & s; i; i = (i - 1) & s) {
                int j = s ^ i;
                if (2 * countBits(i) == n && (i & 1)) {
                    ++edges;
                    for (auto &x : table[i])
                        avoid(j, x);
                }
            }
        // Otherwise all three branches of a centroid have strictly fewer than half.
        auto key = [](int a) { return make_pair(countBits(a), a); };
        for (int i = (s - 1) & s; i; i = (i - 1) & s) {
            int rem = s ^ i;
            if (2 * countBits(i) >= n || 3 * countBits(i) < n)
                continue;
            for (int j = (rem - 1) & rem; j; j = (j - 1) & rem) {
                int k = rem ^ j;
                if (key(k) > key(j) || key(j) > key(i))
                    continue;
                ++triples;
                for (auto &a : table[j])
                    for (auto &b : table[k])
                        combine(a, b, [&](const Rat &x) { avoid(i, x); });
            }
        }
    }
    cout << "pass, edge splits " << edges << ", three-way splits " << triples << endl;
}
int main() {
    int targets[] = {0, 0, 0, 0, 5, 7, 13, 29, 67, 134};
    for (int d = 4; d <= 9; ++d) {
        int m = (d - 1) / 2, t = targets[d], last = t;
        for (int i = 0; i < m; i++)
            last *= d - m;
        certify(d, t, last - m);
    }
}
