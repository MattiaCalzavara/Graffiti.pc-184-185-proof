# Final scientific and publication report

**Mattia Calzavara · University of Padova · 1 December 2026**

The 29 November revision addresses both minor observations in the independent review. Section 3 identifies the equal-size assumption for its transmission formula and gives the asymmetric order-22 row sums. The Lean documentation states the fallback of the bounded maximum. [Review and response](REVIEW.md)

The 30 November 2026 catalogue update lists Conjecture 185 as **closed, counterexample** and credits Yuval Dobzinski's submission of 25 November 2026. Working with OpenAI Codex, Dobzinski gave the same central K₆ with three satellite cliques, including the 42-vertex example. Calzavara independently rediscovered this family and showed that it also refutes Conjecture 184. The catalogue lists **184 as open, pending review** of Calzavara's submission of 30 November 2026. [Official catalogue, entries 184 and 185](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

## Scientific outcome

The two universal inequalities in *Written on the Wall II* are false. In the original family with three equal outer cliques of size s, the exact margins are (5−s)/(3s+5) for 184 and (−3s²+33s+30)/[(3s+6)(3s+5)] for 185. The first failures are s=6 and s=12. The manuscript proves these identities from connected domination, a clique cover with an attaining bipartite subgraph, and the distance distribution of the graph square. It also proves the analogous formulas for unequal sizes and for a satellite attached by a single bridge. [Research note](paper/Calzavara_Graffiti_pc_184-185_Counterexamples.pdf)

| Vertices | Edges | Maximum leaves | Bipartite number | Square maximum degree | Margin 184 | Margin 185 |
|---:|---:|---:|---:|---:|---:|---:|
| 17 | 38 | 11 | 8 | 16 | −1/64 | 3/68 |
| 20 | 52 | 14 | 8 | 19 | −23/361 | −1/95 |
| 22 | 66 | 16 | 8 | 21 | −1/84 | 61/231 |
| 42 | 249 | 36 | 8 | 41 | −7/41 | −1/287 |

**Formal results.** Common184185.refute184 and Common184185.refute185 negate the universal connected-graph statements. Both quantify over every labelled finite simple graph of order at least two. The graph-square definition implements paths of length at most two and excludes loops. Allowing a waiting step in the walk relation leaves the least walk length unchanged because waiting steps can be erased. Peripheral vertices maximize eccentricity in the square. The ordered denominators remove the diagonal, whose contribution to the numerator is zero. Every finite simple graph admits a labelling of this form. The checker establishes the extremal bounds over actual spanning trees and induced two-colorable sets. [Definitions and main theorems](Common184185.lean)

**Exact computational certificates.** The independent graph verifier read all four supplied edge lists. The 42-vertex graph has exactly 36 peripheral vertices, with row sum 65. The six central rows sum to 41 each. The comparisons with denominators cleared are 4428 < 4680 and 5166 < 5172. The 20-vertex bridge witness gives 1083 < 1106 and 1140 < 1144. Only the 42-vertex witness is formalized in Lean. [Certificate data](results/certificates.json)

**Bounded exhaustive results.** The archived parameter searches establish first orders (22,42) within the original construction class and (17,20) within the one-bridge class. The earlier exhaustive census covers connected simple graphs of orders 2 through 8. Its 12,112 representatives satisfy both bounds. Finalization reused these records and ran the four witness verifications. Global minimum orders remain unresolved. The literature search includes Mehta's and DeepMind's public materials. Limits of retrieval and prior collateral examples are documented in the audit. [Census](results/census.json) · [Source audit](results/source-audit.txt)

The revised abstract, introduction, conclusion, website and citation materials credit Dobzinski. The official landing page dates the update to 30 November. The entry details follow the author’s reading of the register; the current comment table was unavailable for an independent download. The November audit retains its dated snapshot.

## Checks performed

- Built the pinned Lean 4.36.0 project and rebuilt it in a new temporary copy without build products or access to sibling modules through imports. The main proof roots have exactly the three standard axioms propext, Classical.choice and Quot.sound. The proof-source scan, the 249-edge comparison, fresh Lean kernel replay and independent Nanoda check all passed. Nanoda accepted 4,001 declarations. [Transcript](results/lean-nanoda.txt)
- Ran the independent Python certificate comparison on all four input graphs from the temporary copy. The returned exact results match the shipped JSON. Confirmed the same four pairs of margins in the paper, README and website. Checked the two theorem line links and local README paths.
- Rebuilt the paper from the standalone repository and from the extracted submission archive. Both PDFs matched the distributed PDF byte for byte with the recorded TeX Live 2026 toolchain. Inspected all four rendered pages, both TikZ figures, equations, table and bibliography. The final TeX log had no unresolved references, significant warnings or overfull boxes. [Verified file digests](results/paper-sha256.txt)
- Served the Pages HTML and all seven local resources over HTTP, compared response bodies with the intended files, and checked all internal anchors and exact filename case. The sandbox denied TCP listener creation. The successful local HTTP test used connected stream socket pairs with the standard Python HTTP handler. [Clean-run log](results/verification.txt) · [External link checks and limitations](results/pages-links.txt)
- During the 28 November packaging checks, attempted Chromium and Firefox headless rendering at 1280×900 and 390×844. Both browsers aborted during startup in this environment. Desktop and mobile screenshots, a conventional loopback TCP test, and hosted GitHub Actions remain unverified locally. The supplied workflow runs the loopback test and requests both browser captures on Ubuntu after publication. Pages deployment and Zenodo publication are managed by the author.
- Inspected the release tree for absolute local paths, local file URLs, temporary files, caches and build products. The earlier 183 and Gaetz–Gao projects served as read-only references. The MIT notice matches the 183 project and covers the adapted infrastructure. The preprint identifies AI contributions and its pending independent peer review.

## Release contents

| Location | Contents |
|---|---|
| README.md, CITATION.cff, LICENSE | Research summary, reproduction, citation and license |
| Common184185.lean, Common184185/, DumpEdges.lean | Two public refutations, finite graph library, witness and edge export |
| check_lean.sh, verify.sh | Kernel audit and standard release checks |
| computational/, counterexamples/, results/ | Python verification, edge lists, exact data, source audit and logs |
| paper/ | Complete LaTeX source with embedded figures and references, compiled PDF |
| docs/ | GitHub Pages site, paper downloads, arXiv archive and verification evidence |
| .github/workflows/verification.yml | Routine hosted verification, with the costly census reserved for manual reproduction |

## Publication by the author

1. The public repository is [Graffiti.pc-184-185-proof](https://github.com/MattiaCalzavara/Graffiti.pc-184-185-proof). Keep the reviewed release at its root on main. Record the commit identifier and inspect the verification workflow after it runs.
2. In repository Settings → Pages, select **Deploy from a branch**, choose **main** and **/docs**, then save. Open the resulting site, check the PDF and source downloads, and inspect the page at desktop and mobile widths. [GitHub Pages documentation](https://docs.github.com/en/pages/getting-started-with-github-pages/configuring-a-publishing-source-for-your-github-pages-site)
3. Create one preprint record covering both conjectures. For Zenodo, deposit the reviewed release ZIP and the standalone paper PDF. Use the author, affiliation, title and date from CITATION.cff. Record the tagged revision, select the applicable license, and use the existing reservation 10.5281/zenodo.24659187 for this joint record.
4. For a possible arXiv submission, upload the source archive and select note.tex as the main pdfLaTeX document. The two figures and bibliography are embedded. Inspect the PDF produced by arXiv before submission. [Submission sources](docs/arxiv-source.tar.gz)

The author retains control of publication. All verification described above was local.
