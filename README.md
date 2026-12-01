# A common family of counterexamples to Graffiti.pc Conjectures 184 and 185

[![Reserved Zenodo DOI 10.5281/zenodo.24659187](docs/doi.svg)](https://doi.org/10.5281/zenodo.24659187)

**Mattia Calzavara · University of Padova · 1 December 2026**

Research preprint. The 29 November technical audit is complete. Journal peer review is pending. [Paper (PDF)](paper/Calzavara_Graffiti_pc_184-185_Counterexamples.pdf) · [LaTeX source](paper/note.tex) · [arXiv source archive](docs/arxiv-source.tar.gz) · [Verification transcript](results/lean-nanoda.txt)

The 30 November 2026 catalogue update lists Conjecture 185 as **closed, counterexample** and credits Yuval Dobzinski's submission of 25 November 2026. Working with OpenAI Codex, Dobzinski gave the same central K₆ with three satellite cliques, including the 42-vertex example. Calzavara independently rediscovered this family and showed that it also refutes Conjecture 184. The catalogue lists **184 as open, pending review** of Calzavara's submission of 30 November 2026. [Official catalogue, entries 184 and 185](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## The two statements

Let G be a finite simple connected graph on at least two vertices and H its square. Let Lₛ be the maximum number of leaves in a spanning tree of G and b the maximum order of an induced bipartite subgraph of G. For a nonempty set U in H, write d̄(U) for the sum of distances over ordered pairs (u,v) with u in U and v distinct from u, divided by |U|(|V|−1).

| Entry | Proposed inequality |
|---|---|
| 184 | Lₛ + b ≥ Δ(H) + 2d̄(B), where B is the periphery of H |
| 185 | Lₛ + b ≥ Δ(H) + 2d̄(V), where V is the full vertex set |

The catalogue announced both statements on 8 August 2005. Its definition of periphery uses maximum eccentricity in H. [DeLaViña, Written on the Wall II, entries 184–185](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## Results

Attach three disjoint outer cliques of size s to a central six-clique. Split each outer clique into two nonempty parts, and join each part to its own central vertex. The paper proves that 184 fails exactly for s ≥ 6 and 185 exactly for s ≥ 12. At s = 12 the 36 peripheral rows each contain 17 ones and 24 twos. The peripheral and full means are 65/41 and 431/287. The left side is 44 and the maximum degree in the square is 41.

| Vertices | Outer sizes | Construction | Margin 184 | Margin 185 | Evidence |
|---:|---|---|---:|---:|---|
| 42 | 12, 12, 12 | Two ports each | −7/41 | −1/287 | Paper, Lean, Python |
| 22 | 5, 5, 6 | Two ports each | −1/84 | 61/231 | Paper, Python |
| 20 | 7, 4, 4 | One bridge | −23/361 | −1/95 | Paper, Python |
| 17 | 6, 3, 3 | One bridge | −1/64 | 3/68 | Paper, Python |

Margins are left side minus right side. The paper proves the formulas for arbitrary nonempty splits and the bridge variant. Exact parameter enumeration gives smallest orders (22,42) and (17,20) within the two respective classes. A prior exhaustive census covered all 12,112 connected simple graphs of orders 2–8 up to isomorphism, with no violations. Global minimum orders remain undetermined. [Edge lists](counterexamples/) · [Exact certificates](results/certificates.json) · [Class search](results/sizes.json) · [Census](results/census.json)

[Independent technical review and response](REVIEW.md)

## Formal proof

The public theorems are [Common184185.refute184](Common184185.lean#L155) and [Common184185.refute185](Common184185.lean#L158). Each negates the universal catalogue statement, with the positive average denominator cleared. Both proofs use the same graph on Fin 42. Genuine spanning trees and induced two-colorable subsets are quantified over in the definitions of the two optima. Square adjacency, shortest-path distances, periphery membership and sums are proved from the graph. The 249 Lean edges agree with the edge list.

The complete build and fresh Lean kernel replay passed. Both axiom reports list exactly propext, Classical.choice and Quot.sound. Nanoda accepted all 4,001 dependency declarations under a hard-error axiom allowlist. [Formal definitions](Common184185.lean) · [Graph and extremal proofs](Common184185/Witness.lean) · [Clean verification](results/lean-nanoda.txt)

## Reproduction

From the repository root, use Bash, Python 3.10 or newer and the Lean release pinned in lean-toolchain. The recorded run used Python 3.14.6, Lean 4.36.0 and Lake 5.0.0-src+611c117. No external Lean packages or Python modules are required. The pinned Lean release supplies leanchecker, leanexport and nanoda_bin through Lake. With elan installed, the first build can download the pinned toolchain. [Lean release](https://github.com/leanprover/lean4/releases/tag/v4.36.0)

    ./verify.sh

This builds Lean, prints both axiom lists, compares the Lean edges, runs fresh kernel replay and Nanoda, recomputes all four certificates, checks the distributed paper copies and exercises the Pages files over HTTP. The two proof kernels can be run on their own with ./check_lean.sh. For a pristine build, run the command in a new checkout. Independent Python checks on their own take the following form.

    python3 -B computational/graph_checks.py
    python3 -B computational/investigate.py certificates

For the full bounded experiments, the following commands reproduce the archived metrics and parameter ranges. The census regenerates each order from scratch and checkpoints after every order.

    python3 -B computational/investigate.py family
    python3 -B computational/investigate.py sizes
    python3 -B computational/investigate.py controls
    python3 -B computational/investigate.py census --through 8 --recompute

The computed JSON files are written to results/. The independent edge verifier constructs the square and checks breadth-first distances against half-rounded-up original distances. At order 42 it excludes 974,981 smaller connected-domination candidates and certifies the induced bipartite optimum using a clique cover and color classes. At the three smaller orders both optima are obtained by unrestricted subset search.

## Paper and website

Build the manuscript with TeX Live 2026 (pdfTeX 1.40.29 and latexmk 4.87 in the recorded run).

    cd paper
    latexmk -pdf -jobname=Calzavara_Graffiti_pc_184-185_Counterexamples -interaction=nonstopmode -halt-on-error note.tex

All figures and references are embedded in note.tex. To rebuild from the submission archive, extract docs/arxiv-source.tar.gz into an empty directory and run the same latexmk command there.

To preview GitHub Pages from the repository root, run the following and open http://127.0.0.1:8000/ in a browser.

    python3 -m http.server 8000 --bind 127.0.0.1 --directory docs

Run python3 -B computational/check_site.py to check response bodies and internal anchors. It starts its own HTTP server. Where the operating environment prohibits a TCP listener, it serves the same HTTP exchanges over local stream socket pairs. Pass --require-tcp to require a browser-accessible loopback listener. [Public repository](https://github.com/MattiaCalzavara/Graffiti.pc-184-185-proof) · [GitHub Pages project URL](https://mattiacalzavara.github.io/Graffiti.pc-184-185-proof/).

## References and disclosure

- E. DeLaViña. *Written on the Wall II*, entries 184 and 185. [Official catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
- E. DeLaViña and B. Waller. Spanning trees with many leaves and average distance. *Electronic Journal of Combinatorics* 15 (2008), R33. [Article](https://doi.org/10.37236/757)
- K. Mehta. Diameter-two reduction for the leaf and bipartite bounds, 12 August 2026. [Research note](https://github.com/Kuberwastaken/c5-k4/blob/main/results/expansion/wowii_173_wall.md)
- Google DeepMind. Formal Conjectures, WrittenOnTheWallII collection. [Directory](https://github.com/google-deepmind/formal-conjectures/tree/main/FormalConjectures/WrittenOnTheWallII) · [Source and priority audit](results/source-audit.txt)

The author supplied the peripheral average 65/41 and its implication for 184. OpenAI Codex assisted in the mathematical investigation, independent rediscovery of the two-port family and development of the bridge variant, development of the proofs, Lean formalization, computational experiments, literature search, and preparation of the manuscript and figures. Lean and Nanoda checked the formal derivations.

**Citation.** Calzavara, Mattia (2026). *A common family of counterexamples to Graffiti.pc Conjectures 184 and 185*. Research preprint, University of Padova, revised 1 December 2026. [DOI 10.5281/zenodo.24659187](https://doi.org/10.5281/zenodo.24659187) (reserved; Zenodo publication pending). Machine-readable citation metadata accompany the note. [CITATION.cff](CITATION.cff)

**License.** The repository follows the MIT license of the preceding Graffiti.pc 183 proof. The finite-graph infrastructure adapts Calzavara's MIT-licensed sources at revision 6e20d7d0884d85f671de4030c2672bb865f61e1f. The notice is preserved in LICENSE and the adapted modules. [License](LICENSE) · [Upstream source](https://github.com/MattiaCalzavara/Graffiti.pc-183-proof/tree/6e20d7d0884d85f671de4030c2672bb865f61e1f)
