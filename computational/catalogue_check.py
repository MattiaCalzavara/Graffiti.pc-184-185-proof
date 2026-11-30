"""Compute selected catalogue bounds on the balanced three-satellite graphs."""

from fractions import Fraction
from math import isqrt
from pathlib import Path

from investigate import atomic_save, profile, margins
from constructions import hub
from graph_checks import connected, distances, neighbors, read_graph, vertices

ROOT = Path(__file__).resolve().parents[1]


def mask(items):
    return sum(1 << v for v in items)


def independent_sets(adj, candidates, chosen=0):
    yield chosen
    while candidates:
        v = candidates & -candidates
        candidates ^= v
        yield from independent_sets(adj, candidates & ~adj[v.bit_length() - 1], chosen | v)


def largest_clique(adj, candidates):
    best = 0
    while candidates.bit_count() > best:
        bit = candidates & -candidates
        candidates ^= bit
        best = max(best, 1 + largest_clique(adj, candidates & adj[bit.bit_length() - 1]))
    return best


def count_edges(adj, chosen):
    return sum((adj[v] & chosen).bit_count() for v in vertices(chosen)) // 2


def check(condition, message):
    if not condition:
        raise ValueError(message)


def audit_degree_two_case():
    adj = hub([2, 2, 2])
    full = (1 << len(adj)) - 1
    degree_two = mask(v for v,row in enumerate(adj) if row.bit_count() == 2)
    outside = neighbors(adj, degree_two) & ~degree_two
    independent = independent_sets(adj, full)
    check(all(s == 0 or neighbors(adj,s).bit_count() > s.bit_count() for s in independent),
          "only the empty independent set is critical")
    check(outside.bit_count() == 6 and connected(adj, outside), "largest component has order six")
    check(all(row.bit_count() >= 2 for row in adj), "no pendants")
    check(all(connected(adj, full ^ (1 << v)) for v in range(len(adj))) and
          not connected(adj, full ^ 3), "vertex connectivity two")
    return dict(size=2, n=len(adj), rows={"413b":dict(lhs="0",relation=">=",rhs="12",holds=False)},
                degree_two_vertices=list(vertices(degree_two)), largest_component=list(vertices(outside)),
                minimum_vertex_cut=[0,1])


def audit(size):
    adj = read_graph(ROOT / "counterexamples/original42.edges") if size == 12 else hub([size] * 3)
    n = len(adj)
    full = (1 << n) - 1
    blocks = [list(range(6))] + [list(range(6+i*size, 6+(i+1)*size)) for i in range(3)]
    check(mask(v for block in blocks for v in block) == full, "partition")
    check(all(count_edges(adj, mask(b)) == len(b)*(len(b)-1)//2 for b in blocks), "clique cover")
    degrees = [row.bit_count() for row in adj]
    m = sum(degrees)//2
    mind = min(degrees)
    low = mask(v for v in range(n) if degrees[v] == mind)
    high = mask(v for v in range(n) if degrees[v] == max(degrees))
    pendants = mask(v for v in range(n) if degrees[v] == 1)
    d = [distances(adj, v) for v in range(n)]
    ecc = list(map(max, d))
    rad = min(ecc)
    diam = max(ecc)
    boundary = [v for v,e in enumerate(ecc) if e == diam]
    boundary_average = Fraction(sum(d[u][v] for u in boundary for v in boundary),
                                len(boundary)*(len(boundary)-1))
    even = [sum(x % 2 == 0 for x in row) for row in d]
    circles = [mask(u for u in range(n) if d[v][u] == rad) for v in range(n) if ecc[v] == rad]
    orders = [r.bit_count() for r in circles]
    independent = list(independent_sets(adj, full))

    def independence(subset):
        return max(s.bit_count() for s in independent if s & ~subset == 0)

    alpha = independence(full)
    i_number = min(s.bit_count() for s in independent if (s | neighbors(adj,s)) == full)
    local_max = max(independence(row) for row in adj)
    comp_local_max = max(largest_clique(adj, full & ~(row | (1 << u))) for u,row in enumerate(adj))
    deficiency_size = [(s.bit_count() - neighbors(adj,s).bit_count(), s.bit_count()) for s in independent]
    opt = max(deficiency_size)
    critical_union = 0
    for s, key in zip(independent, deficiency_size):
        if key == opt:
            critical_union |= s

    # Exhibit a perfect matching, a Hamilton cycle, a 2-vertex cut and a maximum 2-independent set.
    matching = [pair for b in blocks for pair in zip(b[::2], b[1::2])]
    cycle = [v for i,b in enumerate(blocks[1:]) for v in (2*i,*b,2*i+1)]
    two_independent = [0,2, *blocks[1][-2:], *blocks[2][-2:], *blocks[3][:2]]
    check(len(matching)*2 == n and len({v for p in matching for v in p}) == n and
          all(adj[u] >> v & 1 for u,v in matching), "perfect matching")
    check(len(cycle) == n and len(set(cycle)) == n and
          all(adj[u] >> v & 1 for u,v in zip(cycle,cycle[1:]+cycle[:1])), "Hamilton cycle")
    check(all(connected(adj, full ^ (1 << v)) for v in range(n)) and not connected(adj,full ^ 3), "kappa")
    check(len(set(two_independent)) == 2*len(blocks) and
          all((adj[u] & mask(two_independent)).bit_count() <= 1 for u in two_independent), "2-independent set")
    check(pendants == 0, "no pendants or supports")
    four_cycle = [0, blocks[1][0], blocks[1][-1], 1]
    check(all(adj[u] >> v & 1 for u,v in zip(four_cycle, four_cycle[1:]+four_cycle[:1])), "four-cycle")
    degree_sum = annihilation = 0
    for degree in sorted(degrees):
        degree_sum += degree
        if degree_sum > m:
            break
        annihilation += 1

    sq = [(row | neighbors(adj,row)) & ~(1 << u) for u,row in enumerate(adj)]
    h = profile(adj)
    sqcenter = full ^ mask(h["periphery"])  # the square has exactly two eccentricities
    check(h["radius"] == 1 and h["diameter"] == 2 and bool(sqcenter), "square center")
    dist_to_center = max(min(distances(sq,u)[v] for v in vertices(sqcenter))
                         for u in h["periphery"])
    leaves, b = 3*size, 8  # proved for every split in the manuscript
    extra = (neighbors(adj, high) & ~high).bit_count()
    # Exact radicals are recorded by their integer radicands and comparisons by squaring.
    radicand = 2*max(count_edges(adj,c) for c in circles)
    rows = {}

    def lower(number, lhs, rhs):
        rows[str(number)] = dict(lhs=str(lhs), relation=">=", rhs=str(rhs), holds=lhs >= rhs)

    def upper(number, lhs, rhs):
        rows[str(number)] = dict(lhs=str(lhs), relation="<=", rhs=str(rhs), holds=lhs <= rhs)

    lower(154, leaves, Fraction(1+max(orders),min(orders)))
    lower(155, leaves, 1+len(set(orders)))
    rows["157"] = dict(lhs=str(leaves), relation=">=", rhs=f"sqrt({radicand})", holds=leaves**2 >= radicand)
    lower(160, leaves, local_max)  # chi_C4 = 0
    lower(161, leaves, comp_local_max)
    lower(162, leaves, 0)  # positive minimum degree > 1
    lower(165, leaves, isqrt(2*extra) + (isqrt(2*extra)**2 < 2*extra))
    rows["166"] = dict(lhs=str(leaves), relation=">=", rhs=f"{extra}/sqrt({rad})", holds=leaves**2*rad >= extra**2)
    lower(169, leaves, 1+max(even)-min(even))
    lower(171, leaves, (max(even)-1)/boundary_average)
    lower(177, leaves+b, 2*alpha+sorted(degrees)[1])
    lower(180, leaves+b, 1+alpha+max(even))
    lower(182, leaves+b, max(sq[u].bit_count() for u in h["periphery"])+diam)
    lower(183, leaves+b, h["delta"]+2*h["radius"])
    for number, data in margins(h,leaves,b).items():
        lower(number, leaves+b, h["delta"]+2*Fraction(data["average"]))
    lower(186, leaves+b, neighbors(sq,sqcenter).bit_count()+2*dist_to_center)

    # Only the unconditional first clause of 412f is applicable.
    lower("412f", critical_union.bit_count(), len(matching))
    lower("413a", critical_union.bit_count(), 2*independence(full ^ low))
    upper("432a", i_number, annihilation + 2*min(even)-n)
    upper("448b", len(two_independent), (full ^ low).bit_count()+1)
    return dict(size=size,n=n,rows=rows, critical_maximum=list(opt), perfect_matching=matching,
                hamilton_cycle=cycle, minimum_vertex_cut=[0,1], two_independent_set=two_independent,
                annihilation=annihilation, independent_domination=i_number, alpha=alpha,
                even_distance_counts=sorted(set(even)),radial_circle_sizes=orders,
                boundary_average_in_original=str(boundary_average))


if __name__ == "__main__":
    result = {"2":audit_degree_two_case(), **{str(s):audit(s) for s in (10,12)}}
    for label,row in result.items():
        print("s =",label,"failures:",", ".join(k for k,v in row["rows"].items() if not v["holds"]))
    atomic_save(ROOT / "results/catalogue.json",result)
