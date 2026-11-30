"""Graph constructors and parameter ranges for the archived searches."""

from collections import Counter
from itertools import combinations
from math import comb

from graph_checks import graph


def barbell(p, q, length):
    path = range(length + 1)
    left = [0, *range(length + 1, length + p)]
    right = [length, *range(length + p, length + p + q - 1)]
    edges = [*zip(path, path[1:]), *combinations(left, 2), *combinations(right, 2)]
    return graph(p + q + length - 1, edges)


def barbell_hist(p, q, length):
    hist = Counter({d: length + 1 - d for d in range(1, length + 1)})
    hist[1] += comb(p - 1, 2) + comb(q - 1, 2)
    for d in range(1, length + 2):
        hist[d] += p + q - 2
    hist[length + 2] += (p - 1) * (q - 1)
    return hist


def matching(p, q, links):
    edges = [*combinations(range(p), 2), *combinations(range(p, p + q), 2)]
    edges.extend((i, p + i) for i in range(links))
    return graph(p + q, edges)


def hub(sizes, first_parts=None):
    r = len(sizes)
    if first_parts is None:
        first_parts = [size // 2 for size in sizes]
    if len(first_parts) != r or any(not 0 < part < size for part,size in zip(first_parts,sizes)):
        raise ValueError("Each satellite requires two nonempty parts")
    edges = list(combinations(range(2 * r), 2))
    start = 2 * r
    for i, size in enumerate(sizes):
        group = range(start, start + size)
        edges.extend(combinations(group, 2))
        for j, v in enumerate(group):
            gate = 2 * i if j < first_parts[i] else 2 * i + 1
            edges.append((gate, v))
        start += size
    return graph(start, edges)


def short_hist(n, edges, far_pairs):
    return Counter({1: edges, 2: comb(n, 2) - edges - far_pairs, 3: far_pairs})


BLOCKS = {"calibration": (2, 20), "barbells": range(1, 7),
          "matchings": range(1, 9), "two_satellites": range(2, 13),
          "three_satellites": range(2, 13)}


def cases(family, block):
    if family == "calibration":
        if block == 2:
            yield ["K2"], graph(2, [(0, 1)]), 2, 2, 1, Counter({1: 1})
        else:
            edges = [(u, v) for u, v in combinations(range(20), 2)
                     if (v // 4 - u // 4) % 5 in (0, 1, 4)]
            yield ["C5[K4]"], graph(20, edges), 17, 4, 19, Counter({1: 110, 2: 80})
    elif family in ("barbells", "matchings"):
        for p in range(2, 9):
            for q in range(p, 9):
                if family == "barbells":
                    length = block
                    n = p + q + length - 1
                    delta = n - 1 if length <= 2 else q + 2
                    yield ([p, q, length], barbell(p, q, length), p + q - 2, length + 3,
                           delta, barbell_hist(p, q, length))
                elif block <= p:
                    n = p + q
                    far = (p - block) * (q - block)
                    hist = short_hist(n, comb(p, 2) + comb(q, 2) + block, far)
                    yield [p, q, block], matching(p, q, block), n - 2, 4, n - 1, hist
    else:
        r = 2 if family == "two_satellites" else 3
        size = block
        n = r * (size + 2)
        edges = comb(2 * r, 2) + r * (comb(size, 2) + size)
        hist = short_hist(n, edges, comb(r, 2) * size**2)
        yield [r, size], hub([size] * r), n - 2 * r, 2 * r + 2, n - 1, hist


