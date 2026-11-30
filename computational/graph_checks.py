"""Exact graph certificates for Python 3.10 or later."""

import json
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path


# Graph representation and domination search adapted from the MIT-licensed Graffiti.pc 183 project.
def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def graph(n, edges):
    if n < 2:
        raise ValueError("At least two vertices are required")
    adj = [0] * n
    for u, v in edges:
        if not 0 <= u < v < n or adj[u] & (1 << v):
            raise ValueError(f"Invalid or repeated edge: {(u, v)}")
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def read_graph(path):
    rows = [tuple(map(int, line.split())) for line in path.read_text().splitlines()
            if line.strip() and not line.lstrip().startswith("#")]
    (n, m), *edges = rows
    if len(edges) != m:
        raise ValueError("Edge count differs from header")
    return graph(n, edges)


def neighbors(adj, mask):
    result = 0
    for u in vertices(mask):
        result |= adj[u]
    return result


def distances(adj, start):
    result = [-1] * len(adj)
    result[start] = 0
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in vertices(adj[u]):
            if result[v] == -1:
                result[v] = result[u] + 1
                queue.append(v)
    if -1 in result:
        raise ValueError("Disconnected graph")
    return result


def square_metrics(adj):
    # Construct the square from edges and two-edge walks.
    square = [(row | neighbors(adj, row)) & ~(1 << u) for u, row in enumerate(adj)]
    original_hist, square_hist = Counter(), Counter()
    for u in range(len(adj)):
        original = distances(adj, u)
        direct = distances(square, u)
        for v in range(u + 1, len(adj)):
            if direct[v] != (original[v] + 1) // 2:
                raise ValueError(f"Inconsistent distances for pair {(u, v)}")
            original_hist[original[v]] += 1
            square_hist[direct[v]] += 1
    w2 = sum(d * count for d, count in square_hist.items())
    return max(row.bit_count() for row in square), original_hist, square_hist, w2


def connected(adj, mask):
    reached = frontier = mask & -mask
    while frontier:
        frontier = neighbors(adj, frontier) & mask & ~reached
        reached |= frontier
    return reached == mask


def minimum_connected_dominating(adj):
    n = len(adj)
    full = (1 << n) - 1
    for k in range(1, n + 1):
        for subset in combinations(range(n), k):
            mask = sum(1 << v for v in subset)
            if mask | neighbors(adj, mask) == full and connected(adj, mask):
                return subset
    raise ValueError("No connected dominating set")


def is_bipartite(adj, mask):
    unseen = mask
    while unseen:
        frontier = unseen & -unseen
        while frontier:
            adjacent = neighbors(adj, frontier) & mask
            # An edge joining BFS levels of the same parity lies within one level.
            if adjacent & frontier:
                return False
            unseen &= ~frontier
            frontier = adjacent & unseen
    return True


def maximum_bipartite_order(adj):
    n = len(adj)
    best = 0

    def extend(mask, start, order):
        nonlocal best
        if not is_bipartite(adj, mask):
            return
        best = max(best, order)
        for v in range(start, n):
            if order + n - v <= best:
                break
            extend(mask | (1 << v), v + 1, order + 1)

    extend(0, 0, 0)
    return best


def exact_optima(adj):
    leaves = 2 if len(adj) == 2 else len(adj) - len(minimum_connected_dominating(adj))
    return leaves, maximum_bipartite_order(adj)


def verify_witness():
    path = Path(__file__).resolve().parents[1] / "counterexamples/original42.edges"
    adj = read_graph(path)
    n = len(adj)
    # Two color classes can take at most two vertices per clique.
    cover = [range(6), range(6, 18), range(18, 30), range(30, 42)]
    colors = [(0, 12, 18, 30), (1, 6, 19, 31)]
    if sorted(v for group in cover for v in group) != list(range(n)):
        raise ValueError("Incomplete vertex partition")
    for group in cover:
        if any(not (adj[u] & (1 << v)) for u, v in combinations(group, 2)):
            raise ValueError("Block is not complete")
    chosen = set(colors[0]) | set(colors[1])
    b = 2 * len(cover)
    if len(chosen) != b or sum(map(len, colors)) != b:
        raise ValueError("Incorrect size for bipartite certificate")
    for side in colors:
        if any(adj[u] & (1 << v) for u, v in combinations(side, 2)):
            raise ValueError("Color class contains an edge")

    cds = minimum_connected_dominating(adj)
    leaves = n - len(cds)
    delta, hist, hist2, w2 = square_metrics(adj)
    pairs = comb(n, 2)
    lhs, rhs = pairs * (leaves + b - delta), 2 * w2
    if (len(cds), b, delta, w2, lhs, rhs) != (6, 8, 41, 1293, 2583, 2586):
        raise ValueError("Graph certificate mismatch")
    return dict(n=n, m=hist[1], pairs=pairs, gamma_c=len(cds), dominating_set=cds,
                smaller_nonempty_sets_excluded=sum(comb(n, k) for k in range(1, len(cds))),
                L_s=leaves, b=b, colors=colors, square_delta=delta,
                graph_distances=dict(sorted(hist.items())), square_distances=dict(sorted(hist2.items())),
                W2=w2, scaled_left=lhs, scaled_right=rhs, scaled_difference=lhs-rhs,
                margin=str(Fraction(lhs-rhs, pairs)))


if __name__ == "__main__":
    print(json.dumps(verify_witness(), indent=2))
