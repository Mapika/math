// Independent scalar replay of the starter-six certificate.
// Build with c++ -O3 -std=c++17 kuca_six_family_review.cpp, then run ./a.out.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Word = std::vector<unsigned char>;
constexpr int base = 2304, period = 192, cut = 1344, rows = 66;

void require(bool condition, const char* check, int width, int site) {
    if (!condition) {
        std::cerr << check << " failed at width " << width << ", site " << site << '\n';
        std::exit(1);
    }
}

Word companion(int width) {
    const int lag = 2 * width + 3;
    Word padded(rows * width + lag);
    padded[lag] = 1;
    for (int i = lag + 1; i < static_cast<int>(padded.size()); ++i) {
        padded[i] = (padded[i - 3] + padded[i - width] + padded[i - lag] == 1);
    }
    return Word(padded.begin() + lag, padded.end());
}

void check_seam(const Word& word, int width, int margin) {
    for (int start = 0; start < static_cast<int>(word.size()); start += width) {
        for (int offset = -margin; offset <= margin; ++offset) {
            const int site = start + cut + offset;
            require(word[site] == word[site + period], "insertion seam", width, site);
        }
    }
}

void check_expansion(const Word& wide, int width, const Word& narrow, int representative) {
    const int extra = width - representative;
    for (int i = 0; i < static_cast<int>(wide.size()); ++i) {
        int column = i % width;
        if (column >= cut + extra) column -= extra;
        else if (column >= cut) column = cut + (column - cut) % period;
        require(wide[i] == narrow[(i / width) * representative + column],
                "folded array", width, i);
    }
}

int force_rows(Word marks, int width, bool representative, const Word* narrow = nullptr,
               int narrow_width = 0) {
    const int length = static_cast<int>(marks.size());
    const int lag = 2 * width + 3;
    Word narrow_marks;
    if (narrow) narrow_marks = *narrow;
    auto advance = [](Word& current, int b) {
        Word next = current;
        const int lag = 2 * b + 3;
        for (int i = 0; i + lag < static_cast<int>(current.size()); ++i) {
            if (current[i] + current[i + 3] + current[i + b] + current[i + lag] >= 3) {
                next[i] = next[i + 3] = next[i + b] = next[i + lag] = 1;
            }
        }
        current.swap(next);
    };
    for (int round = 0; round <= 200; ++round) {
        if (narrow) check_expansion(marks, width, narrow_marks, narrow_width);
        int full_run = 0;
        for (int start = 0; start < length; start += width) {
            auto begin = marks.begin() + start;
            bool full = std::find(begin, begin + width, 0) == begin + width;
            full_run = full ? full_run + 1 : 0;
            if (full_run == 3) return round;
        }
        if (representative) check_seam(marks, width, 3);
        advance(marks, width);
        if (narrow) advance(narrow_marks, narrow_width);
    }
    require(false, "reflected forcing", width, lag);
    return -1;
}

std::uint64_t check_pairs(const Word& word, int width) {
    std::vector<int> anchors;
    const int radius = std::min(24, (width - 1) / 2);
    for (int i = 0; i < 64 * width; ++i) {
        const int r = i % width;
        if (word[i] && (r <= radius || (r >= width - radius && i / width + 1 < 64)))
            anchors.push_back(i);
    }
    require(word[3] && word[2 * width], "exceptional odd pair", width, 2 * width + 3);
    auto start = anchors.begin();
    for (int s = 2 * width + 1; s < 112 * width; ++s) {
        if (s == 2 * width + 3) continue;
        while (start != anchors.end() && s - *start >= static_cast<int>(word.size())) ++start;
        int first = -1;
        bool two = false;
        for (auto it = start; it != anchors.end() && *it <= s; ++it) {
            if (!word[s - *it]) continue;
            const int lower = std::min(*it, s - *it);
            if (first < 0) first = lower;
            else if (lower != first) {
                two = true;
                break;
            }
        }
        require(two, "distinct unordered pairs", width, s);
    }
    return 110ULL * width - 2;
}

void check_greedy(int b) {
    const int limit = 230 * b;
    Word counts(limit + 1);
    std::vector<int> terms = {6, b};
    counts[12] = counts[6 + b] = counts[2 * b] = 1;
    for (int x = b + 1; x <= limit; ++x) {
        if (counts[x] != 1) continue;
        if (x % 2 == 0) require(x == 2 * b || x == 4 * b + 6, "extra even term", b, x);
        terms.push_back(x);
        for (int y : terms) {
            if (x + y > limit) break;
            if (counts[x + y] < 2) ++counts[x + y];
        }
    }
    for (int x : {2 * b, 4 * b + 6})
        require(std::binary_search(terms.begin(), terms.end(), x), "missing even term", b, x);
    const auto word = companion(b);
    for (int i = 0; i < static_cast<int>(word.size()); ++i) {
        const int x = b + 2 * i;
        require(word[i] == std::binary_search(terms.begin(), terms.end(), x),
                "greedy odd term", b, x);
    }
}

int main() {
    std::vector<int> widths;
    for (int b = 13; b < base + period; ++b) {
        if (std::gcd(b, 6) != 1) continue;
        widths.push_back(b);
        if (b < 120) check_greedy(b);
    }
    for (int b : {2497, 2687, 2881, 4991, 12001}) widths.push_back(b);
    std::array<int, 2> maxima{};
    std::uint64_t total = 0;
    for (int b : widths) {
        const auto a = companion(b);
        total += check_pairs(a, b);
        const bool rep = b >= base && b < base + period;
        if (rep) check_seam(a, b, 24);
        const bool expanded = b >= base + period;
        const int folded_width = expanded ? base + (b - base) % period : b;
        Word folded;
        if (expanded) {
            folded = companion(folded_width);
            check_expansion(a, b, folded, folded_width);
        }
        constexpr std::array<int, 3> ends = {0, 25, 56};
        for (int j = 0; j < 2; ++j) {
            const int lo = ends[j], hi = ends[j + 1];
            Word window(a.begin() + lo * b, a.begin() + hi * b);
            Word folded_window;
            if (expanded) folded_window.assign(folded.begin() + lo * folded_width,
                                               folded.begin() + hi * folded_width);
            const int rounds = force_rows(window, b, rep, expanded ? &folded_window : nullptr,
                                          folded_width);
            maxima[j] = std::max(maxima[j], rounds);
        }
    }
    std::cout << widths.size() << " widths; " << total << " nonexceptional sums; maximum "
              << maxima[0] << " and " << maxima[1] << " forcing rounds.\n";
}
