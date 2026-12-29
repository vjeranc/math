#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using Z = std::int64_t;
struct Rational {
    Z p, q;
    bool operator==(const Rational& other) const { return p == other.p && q == other.q; }
};
struct Hash {
    std::size_t operator()(const Rational& v) const {
        return std::uint64_t(v.p)*0x9e3779b97f4a7c15ULL ^ std::uint64_t(v.q);
    }
};

Z first_gap(int width, int x, bool integral) {
    // At most six inputs, all in [0,88]. Each raw |p|+|q| is at most 89^6
    // because this norm is submultiplicative for each of the four operations.
    int full = (1 << width) - 1;
    std::array<std::unordered_set<Rational, Hash>, 64> values;
    std::unordered_set<Z> found;
    for (int s = 1; s <= full; ++s) {
        auto record = [&](Z p, Z q) {
            if (q == 0) return;
            if (q < 0) { p = -p; q = -q; }
            if (integral && p % q != 0) return;
            if (p >= 0 && p % q == 0) found.insert(p/q);
            if (s == full) return;  // full support cannot be a subexpression
            Z g = std::gcd(p, q);
            values[s].insert({p/g, q/g});
        };
        for (int i = 0; i < width; ++i)
            if (s == (1 << i)) record(x+i, 1);
        for (int a = (s-1)&s; a; a = (a-1)&s) {
            int b = s ^ a;
            if (a > b) continue;
            for (auto u : values[a]) for (auto v : values[b]) {
                Z ad = u.p*v.q, bc = u.q*v.p, bd = u.q*v.q;
                record(ad+bc, bd);
                record(ad-bc, bd);
                record(bc-ad, bd);
                record(u.p*v.p, bd);
                record(ad, bc);
                record(bc, ad);
            }
        }
    }
    Z gap = 0;
    while (found.count(gap)) ++gap;
    return gap;
}

using namespace std;
using U = uint64_t;
constexpr U p = (U(1) << 61) - 1;
inline U reduce_once(U x) { return x < p ? x : x - p; }
inline U multiply(U a, U b) {
    __uint128_t t = __uint128_t(a) * b;
    return reduce_once((t & p) + (t >> 61));
}
U inverse(U a) {
    U v = 1;
    for (U e = p - 2; e; e >>= 1, a = multiply(a, a))
        if (e & 1) v = multiply(v, a);
    return v;
}

// All values are nonzero and identified with their negatives.
struct Entry { U x, inv; };
array<U, 5> choices(Entry a, Entry b) {
    auto canon = [](U x) { return min(x, p - x); };
    return {canon(reduce_once(a.x + b.x)), canon(reduce_once(a.x + p - b.x)),
            canon(multiply(a.x, b.x)), canon(multiply(a.x, b.inv)),
            canon(multiply(b.x, a.inv))};
}

struct Catalogue {
    unordered_set<U> keys;
    vector<Entry> entries;
};
array<Catalogue, 1 << 10> branches;
int count_bits(int mask) { return __builtin_popcount(mask); }

template<class Visit>
void join(int mask, Visit visit) {
    for (int i = (mask-1)&mask; i; i = (i-1)&mask) {
        int j = mask ^ i;
        if (i > j) continue;
        for (auto a : branches[i].entries)
            for (auto b : branches[j].entries)
                for (auto v : choices(a, b))
                    if (v) visit(v);
    }
}

void exclude(int width, int target, int x) {
    // Lucas-Lehmer test for 2^61 - 1.
    U q = 4;
    for (int i = 0; i < 59; ++i) q = reduce_once(multiply(q, q) + p - 2);
    if (q) throw runtime_error("Prime check failed");

    // Bit 0 is the target leaf. The other bits denote the consecutive inputs.
    int full = (1 << (width+1)) - 1;
    for (int s = 1; s <= full; ++s) {
        if (count_bits(s) > 4) continue;
        auto& table = branches[s];
        if (count_bits(s) == 1)
            table.keys.insert(s == 1 ? target : x + __builtin_ctz(s) - 1);
        else
            join(s, [&](U v) { table.keys.insert(v); });
        for (auto v : table.keys) table.entries.push_back({v, inverse(v)});
    }

    auto order = [](int m) { return make_pair(count_bits(m), m); };
    for (int s = 1; s <= full; s += 2) {
        int n = count_bits(s);
        for (int i = (s-1)&s; i; i = (i-1)&s) {
            int rem = s ^ i;
            // A central edge splits the leaves in half. Use each cut once.
            if (2*count_bits(i) == n && (i&1)) {
                if (n == 10) {
                    // Five-leaf branches occur only here. Keep one side at a time.
                    unordered_set<U> left;
                    join(i, [&](U v) { left.insert(v); });
                    join(rem, [&](U v) {
                        if (left.count(v)) throw runtime_error("Central edge hit");
                    });
                } else {
                    for (auto v : branches[i].keys)
                        if (branches[rem].keys.count(v)) throw runtime_error("Edge hit");
                }
            }

            // At a central vertex, i is the largest of three parts, all < n/2.
            if (2*count_bits(i) >= n || 3*count_bits(i) < n) continue;
            for (int j = (rem-1)&rem; j; j = (j-1)&rem) {
                int k = rem ^ j;
                if (order(k) > order(j) || order(j) > order(i)) continue;
                for (auto a : branches[j].entries)
                    for (auto b : branches[k].entries)
                        for (auto v : choices(a,b))
                            if (branches[i].keys.count(v)) throw runtime_error("Vertex hit");
            }
        }
    }
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    int width = stoi(argv[1]), target = stoi(argv[2]), first = stoi(argv[3]);
    if (width < 4 || width > 9 || target < 1 || target > 134 ||
        first < 0 || first > (width <= 6 ? 83 : 3002)) return 2;
    if (width <= 6) {
        for (int x = 0; x <= first; ++x)
            for (bool integer_only : {true, false})
                if ((first_gap(width, x, integer_only) == target) != (x == first))
                    throw runtime_error("Incorrect first occurrence");
    } else {
        exclude(width, target, first);
    }
}
