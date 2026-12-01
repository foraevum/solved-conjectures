"""Check regular-partition counts directly and by truncated Euler products."""


def partitions(total, upper):
    """Generate the unique nonincreasing tuple for each partition."""
    if total == 0:
        yield ()
        return
    for largest in range(min(total, upper), 0, -1):
        for tail in partitions(total - largest, largest):
            yield (largest,) + tail


def product_counts(k, limit):
    counts = [1] + [0] * limit
    for part in range(1, limit + 1):
        if part % k:
            for degree in range(part, limit + 1):
                counts[degree] += counts[degree - part]
    return counts


def check(k, expected):
    limit = 27
    counts = product_counts(k, limit)
    for n in range(limit + 1):
        enumerated = sum(
            all(part % k for part in partition)
            for partition in partitions(n, n)
        )
        if enumerated != counts[n]:
            raise ArithmeticError(f"Product and enumeration disagree at k={k}, n={n}")
    determinants = tuple(counts[n] ** 2 - counts[n-1] * counts[n+1] for n in (25, 26))
    if (counts[24:28], determinants) != expected:
        raise ArithmeticError(f"Incorrect boundary values for k={k}")
    print(f"k={k}: p(24..27)={counts[24:28]}, determinants={determinants}")


if __name__ == "__main__":
    check(26, ([1575, 1958, 2435, 3009], (-1361, 37603)))
    check(27, ([1575, 1958, 2436, 3009], (-2936, 42474)))
    check(28, ([1575, 1958, 2436, 3010], (-2936, 40516)))
    values = product_counts(29, 30)[28:31]
    direct = [sum(all(part % 29 for part in row) for row in partitions(n, n))
              for n in (28, 29, 30)]
    if direct != values or values[1] ** 2 - values[0] * values[2] != -1858:
        raise ArithmeticError("Incorrect determinant at k=n=29")
    print(f"k=29, n=29: neighboring counts={values}, determinant=-1858")
    print("Every modulus at least 28 has the same counts through 27: every part is at most 27.")
