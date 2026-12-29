// Emit one candidate per start for check.py. The search uses pruning,
// so a miss is inconclusive. The separate checker needs no search logic.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using Value = std::uint64_t;
constexpr int cutoff = 1 << 16;
constexpr int backward_limit = 116;
constexpr int forward_limit = 228;

struct Path {
    // Letters in search order. A set bit represents a triple step.
    std::array<Value, 4> bits{};
    int ups = 0, downs = 0;
    // The most restrictive slope d/u. An infinite slope has u=0.
    int u = 0, d = 1;

    void extend(bool up, bool backward) {
        const int i = ups + downs;
        if (up) {
            bits[i/64] |= Value{1} << (i%64);
            ++ups;
        } else {
            ++downs;
        }
        // A prefix puts a lower bound on the final slope, a suffix an upper bound.
        if (backward ? downs*u < d*ups : downs*u > d*ups) {
            u = ups;
            d = downs;
        }
    }

    std::string word(bool backward) const {
        std::string s;
        for (int i = 0; i < ups + downs; ++i)
            s += ((bits[i/64] >> (i%64)) & 1) ? 'U' : 'D';
        if (backward) std::reverse(s.begin(), s.end());
        return s;
    }
};

using Endings = std::vector<std::vector<Path>>;

Endings prepare() {
    Endings endings(cutoff);
    using Layer = std::vector<std::unordered_map<int, Path>>;
    Layer layer(backward_limit+1), next(backward_limit+1);
    layer[0][1] = {};
    for (int length = 1; length <= backward_limit; ++length) {
        for (int a = 0; a < length; ++a) {
            for (const auto& [x, tail] : layer[a]) {
                auto prepend = [&](int y, bool up) {
                    if (y <= 0 || y >= cutoff) return;
                    Path w = tail;
                    w.extend(up, true);
                    if (10*w.d < 17*w.u) return;  // search heuristic
                    auto [it, fresh] = next[w.ups].emplace(y,w);
                    // Of tails with the same counts, keep the least restrictive.
                    if (!fresh && it->second.d*w.u < w.d*it->second.u)
                        it->second = w;
                };
                prepend(2*x, false);
                if (x%3 == 1) prepend((x-1)/3, true);
            }
            layer[a].clear();
        }
        for (int a = 0; a <= length; ++a)
            for (const auto& [y,w] : next[a]) endings[y].push_back(w);
        layer.swap(next);
    }
    return endings;
}

using State = std::pair<Value, Path>;

std::string seek(const Endings& endings, unsigned n, int depth, unsigned width, int slope) {
    const int limit = 17 * std::bit_width(n-1);
    Path first;
    first.u = 1;
    first.d = 0;
    first.extend(true, false);
    std::vector<State> layer{{3ULL*n+1, first}}, next;
    for (int length = 1; length <= depth && length < limit; ++length) {
        next.clear();
        for (const auto& [x,p] : layer) {
            if (x == 1) continue;
            if (x < cutoff) {
                for (const Path& s : endings[x]) {
                    const int a = p.ups+s.ups, b = p.downs+s.downs;
                    if (a+b > limit) break;
                    if (b*p.u > p.d*a && b*s.u < s.d*a && std::gcd(a,b)==1)
                        return p.word(false) + s.word(true);
                }
            }
            if (length == depth) continue;
            if (x%2 == 0) {
                Path q = p;
                q.extend(false, false);
                if (100*q.d < slope*q.u) next.emplace_back(x/2, q);
            }
            if (x < (Value{1}<<48)) {
                Path q = p;
                q.extend(true, false);
                next.emplace_back(3*x+1, q);
            }
        }
        std::sort(next.begin(), next.end(), [](const State& a, const State& b) {
            if (a.first != b.first) return a.first < b.first;
            if (a.second.ups != b.second.ups) return a.second.ups < b.second.ups;
            return a.second.d*b.second.u < b.second.d*a.second.u;
        });
        next.erase(std::unique(next.begin(), next.end(), [](const State& a, const State& b) {
            return a.first==b.first && a.second.ups==b.second.ups;
        }), next.end());
        if (next.size() > width) next.resize(width);
        layer.swap(next);
    }
    return {};
}

int main(int argc, char** argv) {
    const auto limit = argc>1 ? std::stoul(argv[1]) : 1UL<<20;
    if (limit < 2 || limit > (1UL<<20)) return 2;
    const auto endings = prepare();
    for (unsigned n = 2; n <= limit; ++n) {
        std::string w = seek(endings,n,100,12,300);
        if (w.empty()) w = seek(endings,n,126,180,300);
        for (int slope : {190,200,210,220,240,300}) {
            if (!w.empty()) break;
            w = seek(endings,n,forward_limit,180,slope);
        }
        if (w.empty()) {
            std::cerr << "No witness found for " << n << '\n';
            return 1;
        }
        std::cout << n << ' ' << w << '\n';
    }
}
