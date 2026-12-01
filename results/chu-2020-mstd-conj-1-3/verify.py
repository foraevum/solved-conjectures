"""Exact finite cases and the universal fringe certificate for the density conjecture."""
from itertools import combinations


def sums(a, b):
    result = 0
    while a:
        bit = a & -a
        result |= b << (bit.bit_length() - 1)
        a ^= bit
    return result


def reverse(a, n):
    return int(format(a, f"0{n}b")[::-1], 2)


def surplus(a, n):
    return sums(a, a).bit_count() - sums(a, reverse(a, n)).bit_count()


def check_small():
    # Endpoints need not be present. Check the upper bound for each ambient length.
    tested = 0
    profile = []
    for n in range(16, 28):
        full = (1 << n) - 1
        maximizers = []
        for h in range(8):
            for holes in combinations(range(n), h):
                a = full ^ sum(1 << i for i in holes)
                # A positive surplus requires a missing positive difference.
                # At offsets t >= 2h each hole kills at most two of t+1 pairs.
                if any(a & (a >> (n-1-t)) == 0 for t in range(min(2*h, n-1))):
                    if surplus(a, n) > 0:
                        assert h == 7, (n, holes)
                        maximizers.append(holes)
                tested += 1
        profile.append(len(maximizers))
        if n < 19:
            masks = {sum(1 << i for i in holes) for holes in maximizers}
            representatives = {
                16: {0x13B1, 0x1674, 0x1B91},
                17: {0x1BC8, 0x2762, 0x2C74, 0x3472, 0x46E4},
                18: {0x27B0, 0x4EC4, 0x5874, 0x6872},
            }[n]
            assert masks == representatives | {reverse(x,n) for x in representatives}
        if n >= 19:
            expected = set()
            for low, high in [((1,4,5,6), (3,4,6)), ((2,4,5,6), (3,5,6))]:
                for left, right in [(low, high), (high, low)]:
                    expected.add(tuple(sorted((*left, *(n-1-i for i in right)))))
            assert set(maximizers) == expected
        # Explicit lower construction, independently check every small n.
        left, right = ((2, 4, 5, 6), (3, 5, 6)) if n == 16 else ((1, 4, 5, 6), (3, 4, 6))
        holes = set(left) | {n - 1 - i for i in right}
        a = full ^ sum(1 << i for i in holes)
        assert a.bit_count() == n - 7 and surplus(a, n) > 0
    assert profile == [6, 10, 8] + [4]*9
    return tested, profile


def qualifying_fringes(h):
    rows = []
    winners = []
    for s in range(h):
        width = s + 1
        full = (1 << width) - 1
        count = 0
        # Translate the occupied hull to [0,m] before invoking this lemma.
        for left in range(1, full + 1, 2):
            for right in range(1, full + 1, 2):
                if 2 * width - left.bit_count() - right.bit_count() > h:
                    continue
                cross = sums(left, right) & full
                if cross & (1 << s):
                    continue
                count += 1
                loss = 2 * width - (sums(left, left) & full).bit_count() - (sums(right, right) & full).bit_count()
                if 2 * (width - cross.bit_count()) > loss:
                    winners.append((s, left, right))
        rows.append(count)
    return rows, winners


def padded_survivors(width):
    """Screen both end masks, allowing either endpoint to be absent."""
    low = (1 << width) - 1
    window = (1 << (2 * width)) - 1
    padding = window ^ low
    self_counts = [
        (sums(a | padding, a | padding) & window).bit_count()
        for a in range(low + 1)
    ]
    survivors = set()
    for a in range(low + 1):
        for b in range(low + 1):
            if a.bit_count() + b.bit_count() < width:
                continue
            cross_count = (sums(a, b) & low).bit_count()
            if self_counts[a] + self_counts[b] > 2 * (width + cross_count):
                survivors.add((a, b))
    return survivors


def check_large():
    rows6, no_winners = qualifying_fringes(6)
    rows7, winners = qualifying_fringes(7)
    assert not no_winners
    expected = {(6, 11, 23), (6, 23, 11), (6, 13, 39), (6, 39, 13)}
    assert set(winners) == expected
    assert not padded_survivors(6)
    assert padded_survivors(7) == {(left, right) for _, left, right in expected}
    # For n >= 28 the offsets 0..13 at opposite ends are disjoint.
    # Fill every unforced entry. Deeper self-sums have >= 8 disjoint representations.
    mask = (1 << 14) - 1
    for _, left, right in winners:
        assert 14 - left.bit_count() - right.bit_count() == 7
        high = mask ^ 127
        left |= high
        right |= high
        miss_diff = mask ^ (sums(left, right) & mask)
        miss_lo = mask ^ (sums(left, left) & mask)
        miss_hi = mask ^ (sums(right, right) & mask)
        assert miss_diff == 1 << 6 and miss_lo.bit_count() + miss_hi.bit_count() == 1
        for n in (28, 29, 73, 200):
            holes = {i for i in range(7) if not left >> i & 1}
            holes |= {n - 1 - i for i in range(7) if not right >> i & 1}
            assert surplus(((1 << n) - 1) ^ sum(1 << i for i in holes), n) == 1
    print("Eligible ordered mask pairs by last offset, budgets 6 and 7:", rows6, rows7)
    print("Positive certificates (offset, left occupied mask, right occupied mask):", sorted(winners))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print("Small-interval cases and maximizer counts:", check_small())
    check_large()
    print("PASS: N(n)=n-7 for n>=16; exactly four extremizers for n>=19.")
