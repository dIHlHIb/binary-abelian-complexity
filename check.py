#!/usr/bin/env python3
"""Independent finite checks for the binary substitution paper. Python 3.9+."""
from functools import lru_cache

if not __debug__:
    raise SystemExit("Run without -O, since checks use assertions.")


def blocks(q):
    return tuple(tuple(int(i in ones) for i in range(q))
                 for ones in ((2, 12), (6, 7, 8)))


def check_table(q):
    # Use actual concatenated blocks. Each test window has length q+s.
    w = blocks(q)
    expected00 = {-2: (-1, 0), -1: (-1, 0), 2: (0, 1), 3: (0, 1)}
    for s in expected00:
        pairs = []
        for x in range(2):
            for y in range(2):
                word = w[x] + w[y]
                gains = []
                for i in range(q):
                    end = i + q + s
                    if q <= end < 2*q:
                        gain = sum(word[i:end]) - sum(w[x])
                        gains.append(gain)
                        if word[i] == word[end] == 1 and abs(s) == 2:
                            pairs.append((x, y, i, gain))
                    elif end < q:
                        assert not any(word[:i] + word[end:q])
                        assert word[i] == word[end] == 0
                    else:
                        for z in range(2):
                            triple = word + w[z]
                            assert not any(triple[i:q] + triple[2*q:end])
                            assert triple[i] == 0
                            assert sum(triple[i:end]) == sum(w[y])
                expected = (expected00[s], (-1, 2), (-2, 1),
                            (min(s, 0), max(s, 0)))
                assert (min(gains), max(gains)) == expected[2*x+y]
        if abs(s) == 2:
            assert pairs == [(1, 1, 6 if s == 2 else 8, s)]


def extrema(q):
    """Exact recursion on inclusive factors, for arbitrary lengths and offsets.

    Key (x,y) specifies the first and LAST bit in a factor. Value (l,h)
    gives extreme full weights, including both endpoints. There are no
    predicted deficits or distinguished input digits in this computation.
    """
    w = blocks(q)
    prefix = [[sum(row[:i]) for i in range(q+1)] for row in w]

    @lru_cache(None)
    def solve(length):
        if length == 1:
            return {(x,x): (x,x) for x in range(2)}
        if length == 2:
            return {(x,y): (x+y,x+y) for x in range(2) for y in range(2)}
        out = {}
        for i in range(q):
            d, j = divmod(i+length-1, q)
            for (x,y), (lo,hi) in solve(d+1).items():
                # Expand the complete preimage, then trim the two ends.
                shift = 2*(d+1) - prefix[x][i] - (2+y-prefix[y][j+1])
                key = w[x][i], w[y][j]
                a,b = out.get(key, (length+1, -1))
                out[key] = min(a,lo+shift), max(b,hi+shift)
        return out

    def values(n):
        row = solve(n)
        return min(t[0] for t in row.values()), max(t[1] for t in row.values())

    return solve, values


def check_small(q, solve):
    # Every factor through length q^2+1 is present in this sample, since
    # all letter pairs occur and we expand each pair twice.
    w = blocks(q)
    ww = [sum((w[x] for x in row), ()) for row in w]
    sample = ww[0] + ww[0] + ww[1] + ww[1] + ww[0]
    for length in list(range(1,2*q+5)) + [q*q-1, q*q, q*q+1]:
        table = {}
        weight = sum(sample[:length])
        for i in range(len(sample)-length+1):
            if i:
                weight += sample[i+length-1] - sample[i-1]
            key = sample[i], sample[i+length-1]
            lo, hi = table.get(key, (weight, weight))
            table[key] = min(lo, weight), max(hi, weight)
        assert table == solve(length)


def check_threshold(q, values):
    count = 0
    for a in (1, 2, 3, 7, 19, 50):
        for sign in (-1, 1):
            n = 1
            for _ in range(a):
                n = q*n + sign*2
            for b in range(1, 3*a+4):
                n = q*n - sign*2
                if b not in (1, 3*a-1, 3*a, 3*a+1, 3*a+2, 3*a+3):
                    continue
                lo,hi = values(n)
                l,h = values(n+1)
                assert (l-lo, h-hi) == ((0, int(b >= 3*a)) if sign == -1
                                        else (int(b >= 3*a+2), 0))
                count += 1
    return count


def main():
    for q in range(16, 65):
        check_table(q)
    print("Correction table, exceptional offsets and wrap cases OK for q = 16..64")
    for q in (16, 17, 32):
        solve, values = extrema(q)
        check_small(q, solve)
        n = check_threshold(q, values)
        print(f"q = {q}: direct factors and {n} threshold tests OK")
        solve.cache_clear()


if __name__ == "__main__":
    main()
