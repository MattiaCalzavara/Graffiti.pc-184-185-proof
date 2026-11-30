# Independent review of Graffiti.pc 184 and 185

English rendering of the independent review supplied on 29 November 2026. The historical findings below describe the version the reviewer examined. The release response appears at the end.

**Verdict.** Both universal inequalities are false. The graphs of orders 20 and 42 violate both. Those of orders 17 and 22 violate 184 and have strictly positive margin for 185. Lean and Nanoda confirm the two universal refutations using the 42-vertex witness. The written proofs and reproduced computational certificates cover the other three graphs.

## Findings

The reviewer identified no critical or major defect in the refutations, invariants, family thresholds or translation to Lean. Two minor clarifications were requested.

1. The opening of Section 3 implicitly assumes three outer cliques of the **same** order. The formula 5s+5 for peripheral transmission uses that assumption. For the graph with outer orders (5,5,6), the row sums in the three cliques are 32, 32 and 31. [Manuscript](paper/note.tex)
2. The documentation of the bounded maximum should state its fallback. The function returns zero for an identically false predicate. Its attainment lemma already requires a candidate within the bound, and the extrema used in the proof are attained. [Definition and lemma](Common184185/Finite.lean#L111)

## From the catalogue to the Lean statements

The reviewer compared both entries and their definitions on printed pages 107–108. Both range over simple connected graphs of order at least two. Maximum leaves and induced bipartite order belong to G. Maximum degree and the distance averages belong to its square H. For 184, each peripheral origin is paired with every other vertex. A pair of distinct peripheral vertices contributes twice. For 185, ordering the pairs doubles both numerator and denominator. [Official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

- Graph n uses a symmetric irreflexive relation on Fin n. Relabelling preserves the invariants. The quantified statements require the order bound and connectedness alone. [Graphs](Common184185/Graph.lean) · [Statements](Common184185.lean)
- TreeOn builds a spanning tree by adding each new vertex along one edge. Removing a leaf recursively from an arbitrary tree gives the converse. Leaf means exactly one tree neighbor. Bip requires proper two-coloring of every edge induced by the chosen set, including disconnected induced subgraphs. [Trees](Common184185/Trees.lean) · [Bipartitions](Common184185/Graph.lean)
- The square excludes loops and permits paths of one or two edges between distinct vertices. Removing waits from a walk gives a walk of equal or shorter length. The square contains every original edge and is connected. The fallback for unreachable vertices is therefore immaterial. Eccentricity attains its maximum on the finite nonempty vertex set. Consequently both origin sets are nonempty and the cleared denominator |U|(n−1) is positive. The diagonal terms included in the sums are zero. [Distances](Common184185/Metric.lean) · [Sums and bounds](Common184185.lean)

## Independent numerical checks

The reviewer regenerated the four certificates and compared their JSON. A separate Floyd–Warshall calculation read the four edge lists, constructed the square from original distances one and two, and checked every square distance against the ceiling of half the original distance. The sums below use ordered peripheral origins (T_B) or all origins (T_V). [Edge lists](counterexamples/) · [Certificates](results/certificates.json)

| Order | Edges | Maximum leaves | Bipartite number | Square maximum degree | Peripheral vertices | T_B | T_V | Margin 184 | Margin 185 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 38 | 11 | 8 | 16 | 16 | 386 | 402 | −1/64 | +3/68 |
| 20 | 52 | 14 | 8 | 19 | 19 | 553 | 572 | −23/361 | −1/95 |
| 22 | 66 | 16 | 8 | 21 | 16 | 506 | 632 | −1/84 | +61/231 |
| 42 | 249 | 36 | 8 | 41 | 36 | 2340 | 2586 | −7/41 | −1/287 |

In all four cases the left side exceeds the square maximum degree by three. At order 42, each central row sums to 41 and each peripheral row contains 17 ones and 24 twos. Clearing denominators gives 4428 < 4680 for 184 and 5166 < 5172 for 185. The corresponding comparisons at order 20 are 1083 < 1106 and 1140 < 1144.

At every order the verifier finds a minimum connected dominating set of size six by searching in increasing cardinality. At order 42 it excludes 974,981 smaller nonempty sets. For the smaller graphs the bipartite search prunes a branch only when its chosen set already fails bipartiteness or the remaining vertices cannot improve the best size. At order 42 the four-clique cover gives the upper bound eight. Independent sets {0,12,18,30} and {1,6,19,31} attain it. [Verifier](computational/graph_checks.py) · [Construction comparison](computational/investigate.py)

## Parametric arguments and search bounds

With r ≥ 2 and nonempty parts, each satellite together with its two ports supplies at least two vertices to any connected dominating set. Avoiding the satellite requires both ports. Entering it requires leaving it to reach a vertex dominating another satellite. The 2r ports attain the bound. In a tree of order at least three the internal vertices form a connected dominating set. Attaching every outside vertex to a tree on a minimum connected dominating set gives at least n−γ_c leaves. Hence Lₛ=n−2r. An induced four-cycle and r−1 isolated edges attain the clique-cover bound b=2r+2. The census code handles the two-vertex tree separately.

With S the total outer order and F the sum of products of sizes over distinct unordered satellite pairs, exactly those F pairs have square distance two. Both endpoints belong to the periphery. Thus T_B=S(n−1)+2F and T_V=n(n−1)+2F. For equal orders the margins are (5−s)/(3s+5) and (−3s²+33s+30)/[(3s+6)(3s+5)]. The first vanishes at five. The second numerator is positive through 11, equals −6 at 12 and decreases thereafter. Both thresholds hold for every permitted split.

In the bridge variant both bridge endpoints are cut vertices and must belong to every connected dominating set. With the other ports they give γ_c=2r. The four-cycle for the bipartite lower bound can be taken at the second satellite. Only z is universal in the square. The additional far pairs, numbering (2r−2)(s₁−1), join another port to a vertex of the first satellite other than the bridge endpoint. Original distance four still gives square distance two. These counts and the peripheral cardinality n−1 give the formulas of Section 3.

At fixed n and r, maximizing F minimizes the sum of the squares of the outer sizes. In the bridge variant the distinguished size is held fixed while balancing the remainder. The denominators stay fixed in each optimization. The reviewer reproduced the archived parameter ranges and the first orders (22,42) and (17,20) in the two respective classes. The reviewer also regenerated the existing census through order eight and matched the archived JSON. Among 12,112 connected representatives, both minimum margins were one at order two and zero at every order from three to eight. Global minimality remains open. [Parameter records](results/sizes.json) · [Census](results/census.json)

## Formal audit

The reviewer ran ./verify.sh in a fresh copy without build products and compared its successful output with the distributed transcript. Lean 4.36.0 built with warnings as errors. The proof-source scan passed. Both axiom reports contained precisely propext, Classical.choice and Quot.sound. The 249 exported edges matched original42.edges. Fresh kernel replay succeeded, and Nanoda checked 4,001 declarations from the two theorem roots with a hard-error axiom allowlist. The formal chain proves connectedness, the two extremal values, the square metric, maximum degree, periphery and both sums. Each final theorem applies the asserted universal statement to this witness. The parametric proofs and bounded Python enumerations have the scope described in the manuscript. [Kernel checks](check_lean.sh) · [Transcript](results/lean-nanoda.txt) · [Formal witness](Common184185/Witness.lean) · [Refutations](Common184185.lean#L155)

## Response in the revised release

Section 3 now states the equal-order hypothesis explicitly and records the three transmissions for the unequal example. The documentation of maximum now gives the zero fallback and names the witness condition for attainment. The executable definitions and theorem statements are unchanged.
