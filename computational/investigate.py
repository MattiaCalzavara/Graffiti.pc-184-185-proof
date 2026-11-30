"""Exact checks for Written on the Wall II 184 and 185 (standard Python >= 3.10)."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path

from constructions import BLOCKS, barbell, cases, hub
from graph_checks import distances, exact_optima, graph, neighbors, read_graph, verify_witness, vertices

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"


def bridge_variant(sizes):
    """The first satellite is attached by one edge to port 0."""
    gates = 2 * len(sizes) - 1
    edges = list(combinations(range(gates), 2))
    start = gates
    for i, size in enumerate(sizes):
        group = range(start, start + size)
        edges.extend(combinations(group, 2))
        if i == 0:
            edges.append((0, start))
        else:
            for j, v in enumerate(group):
                edges.append((2*i - 1 + int(j >= size // 2), v))
        start += size
    return graph(start, edges)


def profile(adj):
    n = len(adj)
    square = [(row | neighbors(adj, row)) & ~(1 << u) for u, row in enumerate(adj)]
    metric = [distances(square, u) for u in range(n)]
    for u in range(n):
        if metric[u] != [(d + 1)//2 for d in distances(adj, u)]:
            raise ValueError(f"Square distance mismatch in row {u}")
    ecc = [max(row) for row in metric]
    periphery = [u for u, e in enumerate(ecc) if e == max(ecc)]
    total = sum(map(sum, metric))
    boundary_total = sum(sum(metric[u]) for u in periphery)
    row_histograms = Counter((row.count(1), row.count(2), row.count(3), sum(row)) for row in metric)
    return dict(n=n, edges=sum(x.bit_count() for x in adj)//2,
                delta=max(row.bit_count() for row in square), radius=min(ecc), diameter=max(ecc),
                periphery=periphery, all_ordered_sum=total, W2=total//2,
                peripheral_ordered_sum=boundary_total,
                row_histograms=[dict(d1=a, d2=b, d3=c, transmission=t, rows=k)
                                for (a,b,c,t),k in sorted(row_histograms.items())])


def margins(summary, leaves, b):
    n = summary["n"]
    excess = leaves + b - summary["delta"]
    result = {}
    for tag, count, total in [
        ("184", len(summary["periphery"])*(n-1), summary["peripheral_ordered_sum"]),
        ("185", n*(n-1), summary["all_ordered_sum"]),
    ]:
        result[tag] = dict(denominator=count, sum=total, average=str(Fraction(total, count)),
                           scaled_left=excess*count, scaled_right=2*total,
                           margin=str(Fraction(excess*count-2*total, count)))
    return result


def atomic_save(path, data):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(data, indent=2) + "\n")
    temp.replace(path)


def certificates():
    old = verify_witness()
    results = {}
    for name, sizes, variant, expected in [
        ("original42", (12,12,12), False, ("-7/41","-1/287")),
        ("original22", (5,5,6), False, ("-1/84","61/231")),
        ("bridge17", (6,3,3), True, ("-1/64","3/68")),
        ("bridge20", (7,4,4), True, ("-23/361","-1/95")),
    ]:
        file = ROOT / "counterexamples" / (name + ".edges")
        adj = read_graph(file)
        if adj != (bridge_variant(sizes) if variant else hub(sizes)):
            raise ValueError(f"Edge list differs from the construction: {name}")
        leaves, b = (old["L_s"], old["b"]) if name == "original42" else exact_optima(adj)
        row = profile(adj)
        row.update(L_s=leaves, b=b, sizes=sizes)
        row.update(margins(row, leaves, b))
        if tuple(row[k]["margin"] for k in ("184", "185")) != expected:
            raise ValueError((name, row))
        results[name] = row
    return results


def balanced(total, count):
    small, large_count = divmod(total, count)
    return (small,) * (count - large_count) + (small+1,) * large_count


def literature_controls():
    _, cycle_blowup, *_ = next(cases("calibration", 20))
    graphs = [("C5[K4]", cycle_blowup)]
    graphs.extend((f"D{length}", barbell(3,3,length)) for length in range(5,13))
    result = {}
    for name, adj in graphs:
        row = profile(adj)
        leaves, b = exact_optima(adj)
        m = margins(row, leaves, b)
        result[name] = dict(n=len(adj), L_s=leaves, b=b, square_delta=row["delta"],
                            margin184=m["184"]["margin"], margin185=m["185"]["margin"])
    screens = {}
    for name in ("barbells", "matchings", "two_satellites", "three_satellites"):
        count = 0
        best = {}
        failures = {"184": 0, "185": 0}
        for block in BLOCKS[name]:
            for parameters, adj, leaves, b, *_ in cases(name, block):
                count += 1
                for key, data in margins(profile(adj), leaves, b).items():
                    margin = Fraction(data["margin"])
                    failures[key] += int(margin < 0)
                    if key not in best or margin < Fraction(best[key]["margin"]):
                        best[key] = dict(margin=str(margin), parameters=parameters)
        screens[name] = dict(count=count, failures=failures, minimum=best)
    return dict(reference_graphs=result, earlier_search_families=screens)


def family_checks():
    cases = []
    for size in range(2, 17):
        sizes = (size, size, size)
        cases.append((sizes, (size//2,)*3))
        if size >= 3:
            cases.append((sizes, (1, size//2, size-1)))
    cases.extend([((2,3), (1,2)), ((3,5,7), (2,1,6)), ((2,3,4,5), (1,2,1,4))])
    result = []
    for sizes, parts in cases:
        graph_rows = hub(sizes, parts)
        row = profile(graph_rows)
        gates = 2*len(sizes)
        total = sum(sizes)
        n = total + gates
        far = sum(a*b for a,b in combinations(sizes,2))
        leaves, b = total, gates+2
        h = Counter({(n-1,0): gates})
        for s in sizes:
            h[gates+s-1,total-s] += s
        observed = {(item["d1"],item["d2"]):item["rows"] for item in row["row_histograms"]}
        if (row["n"] != n or row["delta"] != n-1 or row["radius"] != 1 or row["diameter"] != 2
                or row["periphery"] != list(range(gates,n)) or row["W2"] != comb(n,2)+far
                or row["peripheral_ordered_sum"] != total*(n-1)+2*far or observed != h):
            raise ValueError(("metric formula", sizes, parts))
        if n <= 18 and exact_optima(graph_rows) != (leaves,b):
            raise ValueError(("extremal invariants", sizes, parts))
        m = margins(row, leaves, b)
        expected = [1-Fraction(4*far,k*(n-1)) for k in (total,n)]
        if [Fraction(m[key]["margin"]) for key in ("184","185")] != expected:
            raise ValueError(("margin formula", sizes, parts))
        result.append(dict(sizes=sizes, first_parts=parts, n=n, far=far,
                           margin184=str(expected[0]), margin185=str(expected[1]),
                           optima_exhaustively_checked=n <= 18))
    return result


def size_search(variant, through):
    """Maximum far-pair count by smoothing the undistinguished sizes, for every n,r."""
    blocks = {}
    for n in range(7 if variant else 8, through+1):
        best = {}
        for r in range(2, (n+int(variant))//4 + 1):
            gates = 2*r-int(variant)
            total = n-gates
            if variant:
                candidates = [(a, *balanced(total-a,r-1)) for a in range(2,total-2*(r-1)+1)]
            else:
                candidates = [balanced(total,r)]
            for sizes in candidates:
                far = sum(a*b for a,b in combinations(sizes,2))
                if variant:
                    far += (gates-1)*(sizes[0]-1)
                peripheral_order = n-1 if variant else total
                for key, denom in [("184",peripheral_order*(n-1)), ("185",n*(n-1))]:
                    margin = Fraction(denom-4*far, denom)
                    if key not in best or margin < Fraction(best[key]["margin"]):
                        best[key] = dict(margin=str(margin), r=r, sizes=sizes, far=far)
        blocks[n] = best
    return blocks


def canon(adj):
    """Exact isomorphism key. Try every ordering within stable colour classes."""
    n = len(adj)
    colors = [row.bit_count() for row in adj]
    while True:
        sig = [(colors[u], tuple(sorted(colors[v] for v in vertices(row)))) for u,row in enumerate(adj)]
        ids = {v:i for i,v in enumerate(sorted(set(sig)))}
        next_colors = [ids[v] for v in sig]
        stable = len(set(colors)) == len(ids)
        colors = next_colors
        if stable:
            break
    parts = []
    for color in sorted(set(colors)):
        group = tuple(v for v in range(n) if colors[v] == color)
        # Any permutation of pairwise twins is an automorphism.
        twins = all((adj[u] ^ adj[v]) & ~((1<<u) | (1<<v)) == 0 for u,v in combinations(group,2))
        parts.append([group] if twins else permutations(group))
    least = None
    for perm in product(*parts):
        order = sum(perm, ())
        key = 0
        for i,u in enumerate(order):
            for j in range(i):
                key = (key << 1) | ((adj[u] >> order[j]) & 1)
        if least is None or key < least:
            least = key
    return least


def census(through, recompute=False):
    # Removing a leaf of a spanning tree leaves a connected induced graph.
    previous = [[0]]
    counts = [0,1,1,2,6,21,112,853,11117]
    saved = {}
    for n in range(2, through+1):
        ck = RESULTS / f"census-{n}.json"
        if ck.exists() and not recompute:
            block = json.loads(ck.read_text())
            previous = block["representatives"]
            if (len(previous) != counts[n] or block["n"] != n
                    or block["summary"]["count"] != len(previous)):
                raise ValueError(f"Invalid census checkpoint {ck}")
            saved[n] = block["summary"]
            continue
        reps = {}
        for adj in previous:
            for mask in range(1,1<<(n-1)):
                child = [row | (((mask>>i)&1) << (n-1)) for i,row in enumerate(adj)] + [mask]
                key = canon(child)
                if key not in reps:
                    reps[key] = child
        previous = list(reps.values())
        if len(previous) != counts[n]:
            raise ValueError((n, len(previous), counts[n]))
        minima = {}
        for adj in previous:
            p = profile(adj)
            for k,v in margins(p, *exact_optima(adj)).items():
                m = Fraction(v["margin"])
                minima[k] = min(minima.get(k,m), m)
        saved[n] = dict(count=len(previous), min_margin={k:str(v) for k,v in minima.items()})
        atomic_save(ck, dict(n=n, summary=saved[n], representatives=previous))
        print(f"Order {n}: {saved[n]}", flush=True)
    return saved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=("certificates","family","sizes","census","controls"))
    parser.add_argument("--through", type=int, default=8, choices=range(2,9))
    parser.add_argument("--recompute", action="store_true", help="rebuild every census order from scratch")
    args = parser.parse_args()
    RESULTS.mkdir(exist_ok=True)
    if args.task == "certificates":
        result = certificates()
    elif args.task == "family":
        result = family_checks()
    elif args.task == "controls":
        result = literature_controls()
    elif args.task == "sizes":
        result = {name:size_search(variant,through) for name,variant,through in
                  [("original",False,42),("bridge",True,20)]}
    else:
        result = census(args.through, args.recompute)
    atomic_save(RESULTS / (args.task + ".json"), result)
    print(f"Saved results/{args.task}.json")

if __name__ == "__main__":
    main()
