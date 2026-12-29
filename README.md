# Diameter of the two-color necklace swap graph

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/diameter-of-the-two-color-necklace-swap-graph
- **Repository:** https://github.com/mathdiscoveries/diameter-of-the-two-color-necklace-swap-graph
- **License:** Apache-2.0

## Build and Check

The default Lake targets in `lakefile.toml` are `DiameterOfTheTwoColorNecklaceSwapGraph` (which imports `DiameterOfTheTwoColorNecklaceSwapGraph.Basic` and `DiameterOfTheTwoColorNecklaceSwapGraph.Sanity`), `Challenge`, and `Solution`. The standalone axiom-audit file `DiameterOfTheTwoColorNecklaceSwapGraph/Verify.lean` (`92` `#print axioms` checks) is built explicitly as a separate target:

```bash
lake build
lake build DiameterOfTheTwoColorNecklaceSwapGraph.Verify
```

## Prior Work and Antecedents

- **G. T. Toussaint**, *"A comparison of rhythmic similarity measures"* (`https://doi.org/10.5281/zenodo.1416812`, ISMIR 2004 / TR SOCS-TR-2004.6) — Early definition of rhythmic swap distance on binary sequences.
- **G. T. Toussaint**, *"The geometry of musical rhythm"* (`https://doi.org/10.1007/11589440_20`, LNCS 3742, 2005, 198–212) — Cyclic/necklace swap distance on binary rhythms, bracelets versus necklaces, and earth-mover distance connection.
- **Y. J. Pinzón Ardila, R. Clifford, and M. Mohamed**, *"Necklace swap problem for rhythmic similarity measures"* (`https://doi.org/10.1007/11575832_27`, SPIRE 2005, LNCS 3772, 234–245) — Paper-level background citation (abstract and bibliographic metadata checked; paywalled chapter not read): algorithmic pairwise cyclic swap distance between two fixed binary necklaces.
- **Y. J. Pinzón Ardila, R. Clifford, C. S. Iliopoulos, G. M. Landau, and M. Mohamed**, *"Necklace swap problem for rhythmic similarity measures"* (`https://doi.org/10.1142/S0219876208001583`, *Int. J. Comput. Methods* 5(3), 2008, 351–363) — Paper-level background citation (abstract, bibliographic metadata, and citation cross-check in Bremner et al. checked; paywalled body not read): extended journal algorithm for pairwise cyclic swap distance.
- **David Bremner, Timothy M. Chan, Erik D. Demaine, Jeff Erickson, Ferran Hurtado, John Iacono, Stefan Langerman, Mihai Pătraşcu, and Perouz Taslakian**, *"Necklaces, convolutions, and X+Y"* (`https://doi.org/10.1007/s00453-012-9734-3`, *Algorithmica* 69, 2014, 294–314, [arXiv:1212.4771](https://arxiv.org/abs/1212.4771)) — Background source on circular necklace alignment algorithms under rotation and cyclic distances.
- **R. Fabila-Monroy, D. Flores-Peñaloza, C. Huemer, F. Hurtado, J. Urrutia, and D. R. Wood**, *"Token graphs"* (`https://arxiv.org/abs/0910.4774`, *Graphs Combin.* 28, 2012, 365–380) — Connectivity and diameter bounds for unquotiented k-token graphs prior to cyclic rotational quotienting.
- **M. A. Reyes, C. Dalfó, M. A. Fiol, and A. Messegué**, *"A general method to find the spectrum and eigenspaces of the k-token of a cycle, and 2-token through continuous fractions"* (`https://arxiv.org/abs/2403.20148`, 2024) — The path-shaped base graph of the 2-token graph of a cycle under rotations gives D(2, n) = D(n, 2) = ⌊n/2⌋ for every positive integer n. The theorem `necklace_swap_diameter` extends this case to all positive counts using gap transfers and matching costs.
- **Ron M. Adin, Noga Alon, and Yuval Roichman**, *"Circular sorting"* (`https://arxiv.org/abs/2502.14398`, 2025) — Diameter of the adjacent-swap graph of cyclic permutations (Theorem 1.1), the labeled analogue of the necklace swap graph.
- **Anke van Zuylen, James Bieron, Frans Schalekamp, and Gexin Yu**, *"A tight upper bound on the number of cyclically adjacent transpositions to sort a permutation"* (`https://doi.org/10.1016/j.ipl.2016.06.006`, *Inform. Process. Lett.* 116, 2016, 718–722; arXiv:1402.4867) — Upper bound on the number of cyclically adjacent transpositions that sort a permutation (Theorem 1).
- Roy H. Jennings, "Flip Graphs, Yoke Graphs and Diameter" ([arXiv:1802.00869](https://arxiv.org/abs/1802.00869)).
- Jens Walter Fischer, "On the connectivity and diameter of Token graphs from a vertex induced sub-graph perspective" ([arXiv:2212.14634](https://arxiv.org/abs/2212.14634)).
- Duncan Adamson, Nathan Flaherty, Igor Potapov, Paul G. Spirakis, "Structural and Combinatorial Properties of 2-swap Word Permutation Graphs" ([arXiv:2307.01648](https://arxiv.org/abs/2307.01648)).
- Ron M. Adin, Eli Bagno, Yuval Roichman, "Conjugating full cycles by adjacent transpositions: diameter and sorting time" ([arXiv:2601.12597](https://arxiv.org/abs/2601.12597)).
- Yiting Cai, Cristina Dalfó, Blas Fernández, Miquel Àngel Fiol, "On generalized $k$-token graphs with distinguishable tokens and a maximum capacity of $s$ tokens per vertex" ([arXiv:2611.06275](https://arxiv.org/abs/2611.06275)).
- Cristina Dalfó, Blas Fernández, Miquel Àngel Fiol, Mónica A. Reyes, "On generalized token graphs with tokens of different colors" ([arXiv:2611.08186](https://arxiv.org/abs/2611.08186)).
- Michael J. Pelsmajer, Marcus Schaefer, Daniel Štefankovič, "Crossing Numbers of Graphs with Rotation Systems" ([doi:10.1007/s00453-009-9343-y](https://doi.org/10.1007/s00453-009-9343-y)).
- Godfried Toussaint, "Computational geometric aspects of rhythm, melody, and voice-leading" ([doi:10.1016/j.comgeo.2007.01.003](https://doi.org/10.1016/j.comgeo.2007.01.003)).
- Joseph N. Straus, "Voice Leading in Set-Class Space" ([doi:10.1215/00222909-2007-002](https://doi.org/10.1215/00222909-2007-002)).
- J. N. Straus, "Uniformity, Balance, and Smoothness in Atonal Voice Leading" ([doi:10.1525/mts.2003.25.2.305](https://doi.org/10.1525/mts.2003.25.2.305)).

The literature search also covered Gray codes, string distances, cyclic optimization and musical rhythms.

- **Takao Ueda**, *"Gray codes for necklaces"* ([doi:10.1016/S0012-365X(99)00348-9](https://doi.org/10.1016/S0012-365X(99)00348-9)). The literature search incorrectly listed DOI `10.1016/S0012-365X(99)00344-0`.
- **Torsten Mütze**, *"Combinatorial Gray Codes — an Updated Survey"* ([arXiv:2202.01280](https://arxiv.org/abs/2202.01280), [doi:10.37236/11023](https://doi.org/10.37236/11023)).
- **Misa Nakanishi**, *"Transposition diameter on circular binary strings"* ([arXiv:1701.03542](https://arxiv.org/abs/1701.03542), [doi:10.25596/jalc-2024-049](https://doi.org/10.25596/jalc-2024-049)).
- **Bhadrachalam Chitturi, Hal Sudborough, Walter Voit, and Xuerong Feng**, *"Adjacent Swaps on Strings"* ([doi:10.1007/978-3-540-69733-6_30](https://doi.org/10.1007/978-3-540-69733-6_30)).
- **Michel Marie Deza and Elena Deza**, *"Distances on Strings and Permutations"* ([doi:10.1007/978-3-662-44342-2_11](https://doi.org/10.1007/978-3-662-44342-2_11)). Chapter 11 of *Encyclopedia of Distances*.
- **Andre Rodrigues Oliveira, Klairton Lima Brito, Alexsandro Oliveira Alexandrino, Gabriel Siqueira, Ulisses Dias, and Zanoni Dias**, *"Rearrangement Distance Problems: An updated survey"* ([doi:10.1145/3653295](https://doi.org/10.1145/3653295)).
- **Thi Thoi Tran, Delphine Sinoquet, Sébastien Da Veiga, and Marcel Mongeau**, *"Derivative-free mixed binary necklace optimization for cyclic-symmetry optimal design problems"* ([doi:10.1007/s11081-021-09685-1](https://doi.org/10.1007/s11081-021-09685-1)).
- **Danny Z. Chen, Xuehou Tan, Haitao Wang, and Gangshan Wu**, *"Optimal Point Movement for Covering Circular Regions"* ([arXiv:1107.1012](https://arxiv.org/abs/1107.1012)).
- **Perouz Taslakian**, *"Musical rhythms in the Euclidean plane"* ([doi:10.82308/5120](https://doi.org/10.82308/5120)). McGill University thesis.
- **William A. Sethares and Ryan Budney**, *"Topology of Musical Data"* ([arXiv:1307.1201](https://arxiv.org/abs/1307.1201), [doi:10.1080/17459737.2013.850597](https://doi.org/10.1080/17459737.2013.850597)).

The following works concern paths in graphs and appear in the broader literature search.

- **Ian Short and Mairi Walker**, *"Geodesic Rosen continued fractions"* ([arXiv:1310.1585](https://arxiv.org/abs/1310.1585), [doi:10.1093/qmath/haw025](https://doi.org/10.1093/qmath/haw025)).
- **Yinhu Zhai and Yinhe Wang**, *"Label-based routing for a family of small-world Farey graphs"* ([doi:10.1038/srep25621](https://doi.org/10.1038/srep25621)). The literature search incorrectly listed DOI `10.1038/srep23121`.
- **Yichen Wang, Ervin Győri, Casey Tompkins, and Xiamiao Zhao**, *"The number of induced paths in outerplanar graphs"* ([arXiv:2604.11525](https://arxiv.org/abs/2604.11525)).
- **Jing Yu and Jie-Xiang Zhu**, *"The Maximum Number of Shortest Paths in Graphs"* ([arXiv:2609.02334](https://arxiv.org/abs/2609.02334)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `lake build DiameterOfTheTwoColorNecklaceSwapGraph.Verify`, and local specification comparisons recorded in `DiameterOfTheTwoColorNecklaceSwapGraph/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
