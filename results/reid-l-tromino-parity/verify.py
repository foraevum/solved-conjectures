"""Exact-cover checks on rectangles and transfer certificates for scaled L boards."""

from functools import lru_cache


def rectangle_placements(width, height):
    """Index all 2 by 2 boxes with one missing corner by the cells they cover."""
    by_cell = [[] for _ in range(width * height)]
    for y in range(height - 1):
        for x in range(width - 1):
            base = width * y + x
            box = (base, base + 1, base + width, base + width + 1)
            for missing in box:
                tile = tuple(cell for cell in box if cell != missing)
                mask = sum(1 << cell for cell in tile)
                for cell in tile:
                    by_cell[cell].append(mask)
    return by_cell


def exact_cover_count(by_cell, board):
    """Count tilings wholly contained in the supplied board mask."""

    @lru_cache(None)
    def count(remaining):
        if remaining == 0:
            return 1
        first = (remaining & -remaining).bit_length() - 1
        return sum(
            count(remaining ^ tile)
            for tile in by_cell[first]
            if remaining & tile == tile
        )

    return count(board)


def rectangle_count(width, height):
    return exact_cover_count(rectangle_placements(width, height), (1 << (width * height)) - 1)


def rectangle_tilings(width, height):
    by_cell = rectangle_placements(width, height)

    def visit(remaining, chosen):
        if remaining == 0:
            yield frozenset(chosen)
            return
        first = (remaining & -remaining).bit_length() - 1
        for tile in by_cell[first]:
            if remaining & tile == tile:
                yield from visit(remaining ^ tile, chosen + (tile,))

    return visit((1 << (width * height)) - 1, ())


def rectangle_pair(width, height, tiling):
    def indices(tile):
        while tile:
            bit = tile & -tile
            yield bit.bit_length() - 1
            tile ^= bit

    occupied = {min(i % width for i in indices(tile)) + 1 for tile in tiling}
    cut = next(c for c in range(1, width + 1) if c not in occupied)

    def reflect(i):
        y, x = divmod(i, width)
        return y * width + (cut - 1 - x if x < cut else x)

    return frozenset(sum(1 << reflect(i) for i in indices(tile)) for tile in tiling)


def verify_rectangles():
    if not __debug__:
        raise RuntimeError("Enable assertions to check the certificates.")
    for width, height in ((1, 1), (2, 3), (3, 4), (4, 6), (5, 6), (10, 3), (12, 3)):
        tilings = set(rectangle_tilings(width, height))
        assert len(tilings) == rectangle_count(width, height)
        for tiling in tilings:
            mate = rectangle_pair(width, height, tiling)
            assert mate in tilings and mate != tiling
            assert rectangle_pair(width, height, mate) == tiling
    assert rectangle_count(2, 3) == 2
    assert rectangle_count(3, 4) == 4
    for width in (10, 12):
        counts = [rectangle_count(width, height) for height in range(1, 9)]
        assert all(n % 2 == 0 for n in counts)
        print(f"Rectangle width {width}, exact counts at heights 1 through 8: {counts}")



# Transfer on the scaled L with a width-2m lower arm and a width-m upper arm.
# Bit S of each integer is the parity for the frontier whose occupied mask is S.
class BinaryRowTransfer:
    def __init__(self, width):
        self.lanes = []
        for column in range(width - 1):
            stride = 1 << column
            lane = (1 << stride) - 1
            span = 4 * stride
            while span < 1 << width:
                lane |= lane << span
                span *= 2
            self.lanes.append((stride, lane))
        self.boundary = 1 << (width - 1)

    def advance(self, frontier):
        # The two planes distinguish the carry into the lower-left corner.
        clear, carry = frontier, 0
        for stride, lane in self.lanes:
            a = clear & lane
            b = (clear >> stride) & lane
            c = (clear >> (2 * stride)) & lane
            d = (clear >> (3 * stride)) & lane
            u = carry & lane
            v = (carry >> stride) & lane
            z = (carry >> (3 * stride)) & lane
            clear = b | (v << stride) | (d << (2 * stride)) | ((a ^ z) << (3 * stride))
            carry = ((a << stride) | (a << (2 * stride)) |
                     ((b ^ c ^ u) << (3 * stride)))
        s = self.boundary
        return (clear >> s) | ((carry >> s) << s)


def seam_mask(frontier, width):
    """Complement the narrow mask and embed it in the wide interface."""
    all_cells = (1 << width) - 1
    reflected = 0
    while frontier:
        bit = frontier & -frontier
        mask = bit.bit_length() - 1
        reflected |= 1 << (all_cells ^ mask)
        frontier ^= bit
    return reflected


def require_certificate(condition, message):
    if not condition:
        raise ArithmeticError(message)


def verify_scaled_l(width, start, period, exponents, power):
    narrow, wide = BinaryRowTransfer(width), BinaryRowTransfer(2 * width)
    frontier = 1
    narrow_states = [frontier]
    for _ in range(start + period):
        frontier = narrow.advance(frontier)
        narrow_states.append(frontier)
    require_certificate(narrow_states[start] == narrow_states[start + period],
                        "narrow frontier failed its period check")
    probes = [seam_mask(state, width) for state in narrow_states[:-1]]
    aligned = {power * e for e in exponents}
    degree = max(aligned)
    require_certificate(min(aligned) - 1 >= start and
                        all((degree - e) % period == 0 for e in aligned),
                        "seam exponents failed their alignment check")
    wide_state = 1
    original_residual = aligned_residual = 0
    for height in range(1, degree + 1):
        wide_state = wide.advance(wide_state)
        if height in exponents:
            original_residual ^= wide_state
        if height in aligned:
            aligned_residual ^= wide_state
        h = height - 1
        index = h if h < start else start + (h - start) % period
        require_certificate((wide_state & probes[index]).bit_count() % 2 == 0,
                            f"scaled-L seam failed at {(width, height)}")
    require_certificate(original_residual == aligned_residual == 0,
                        "wide residual was nonzero")
    print(f"scaled L, width {width}: period {period}, complete frontier residual 0, "
          f"seam parities zero through height {degree}")


def check_box_transfers():
    """Build each small transfer column by trying actual three-corner tiles."""
    for width in range(1, 7):
        packed = BinaryRowTransfer(width)
        full = (1 << width) - 1
        for incoming in range(1 << width):
            states = {(incoming, 0)}
            for j in range(width - 1):
                next_states = set()
                for top, bottom in states:
                    for tile in (0, 0b0111, 0b1011, 0b1101, 0b1110):
                        top_mask = (tile & 3) << j
                        bottom_mask = (tile >> 2) << j
                        if top_mask & top or bottom_mask & bottom:
                            continue
                        state = top | top_mask, bottom | bottom_mask
                        if state[0] & (1 << j):
                            next_states.symmetric_difference_update({state})
                states = next_states
            expected = sum(1 << bottom for top, bottom in states if top == full)
            require_certificate(packed.advance(1 << incoming) == expected,
                                f"local box enumeration failed at {(width, incoming)}")


def check_scaled_seam():
    controls = {(1, 1): 1, (4, 1): 0, (4, 2): 4, (4, 3): 72, (4, 4): 409}
    for m in range(1, 5):
        width = 2 * m
        narrow, wide = BinaryRowTransfer(m), BinaryRowTransfer(width)
        thin = broad = 1
        for n in range(1, 5):
            broad = wide.advance(broad)
            board = sum(1 << (y * width + x) for y in range(2 * n)
                        for x in range(width if y < n else m))
            count = exact_cover_count(rectangle_placements(width, 2 * n), board)
            parity = (broad & seam_mask(thin, m)).bit_count() % 2
            require_certificate(parity == count % 2, f"scaled-L seam mismatch at {(m, n)}")
            if (m, n) in controls:
                require_certificate(count == controls[m, n], f"exact-cover mismatch at {(m, n)}")
            thin = narrow.advance(thin)


def verify_scaled_boards():
    check_box_transfers()
    check_scaled_seam()
    verify_scaled_l(10, 5, 6, {10, 16, 40, 58, 64, 76, 82, 88, 94, 100}, 1)
    verify_scaled_l(12, 4, 4, {34, 40, 42, 52, 58, 60, 64, 72, 78, 80,
                                82, 84, 92, 94, 96, 98, 100, 106, 108, 112}, 2)


if __name__ == "__main__":
    verify_rectangles()
    verify_scaled_boards()
