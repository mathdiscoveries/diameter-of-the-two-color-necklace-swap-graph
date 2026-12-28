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
- **D. Bremner, T. M. Chan, E. D. Demaine, J. Erickson, F. Hurtado, J. Iacono, S. Langerman, M. Pătraşcu, and P. Taslakian**, *"Necklaces, convolutions, and X+Y"* (`https://doi.org/10.1007/s00453-012-9734-3`, *Algorithmica* 69, 2014, 294–314) — Background source on circular necklace alignment algorithms under rotation and cyclic distances.
- **R. Fabila-Monroy, D. Flores-Peñaloza, C. Huemer, F. Hurtado, J. Urrutia, and D. R. Wood**, *"Token graphs"* (`https://arxiv.org/abs/0910.4774`, *Graphs Combin.* 28, 2012, 365–380) — Connectivity and diameter bounds for unquotiented k-token graphs prior to cyclic rotational quotienting.
- **M. A. Reyes, C. Dalfó, M. A. Fiol, and A. Messegué**, *"A general method to find the spectrum and eigenspaces of the k-token of a cycle, and 2-token through continuous fractions"* (`https://arxiv.org/abs/2403.20148`, 2024) — Rotational-orbit base graph of the 2-token graph of a cycle, yielding the s = 2 or t = 2 specialization.
- **Anke van Zuylen, James Bieron, Frans Schalekamp, and Gexin Yu**, *"A tight upper bound on the number of cyclically adjacent transpositions to sort a permutation"* (`https://doi.org/10.1016/j.ipl.2016.06.006`, *Inform. Process. Lett.* 116, 2016, 718–722; arXiv:1402.4867) — Upper bound on the number of cyclically adjacent transpositions that sort a permutation (Theorem 1).
- Roy H. Jennings, "Flip Graphs, Yoke Graphs and Diameter" ([arXiv:1802.00869](https://arxiv.org/abs/1802.00869)).
- Jens Walter Fischer, "On the connectivity and diameter of Token graphs from a vertex induced sub-graph perspective" ([arXiv:2212.14634](https://arxiv.org/abs/2212.14634)).
- Duncan Adamson, Nathan Flaherty, Igor Potapov, Paul G. Spirakis, "Structural and Combinatorial Properties of 2-swap Word Permutation Graphs" ([arXiv:2307.01648](https://arxiv.org/abs/2307.01648)).
- **Ron M. Adin, Noga Alon, and Yuval Roichman**, *"Circular sorting"* (`https://arxiv.org/abs/2502.14398`, 2025) — Diameter of the adjacent-swap graph of cyclic permutations (Theorem 1.1), the labeled analogue of the necklace swap graph.
- Ron M. Adin, Eli Bagno, Yuval Roichman, "Conjugating full cycles by adjacent transpositions: diameter and sorting time" ([arXiv:2601.12597](https://arxiv.org/abs/2601.12597)).
- Yiting Cai, Cristina Dalfó, Blas Fernández, Miquel Àngel Fiol, "On generalized $k$-token graphs with distinguishable tokens and a maximum capacity of $s$ tokens per vertex" ([arXiv:2611.06275](https://arxiv.org/abs/2611.06275)).
- Cristina Dalfó, Blas Fernández, Miquel Àngel Fiol, Mónica A. Reyes, "On generalized token graphs with tokens of different colors" ([arXiv:2611.08186](https://arxiv.org/abs/2611.08186)).
- Michael J. Pelsmajer, Marcus Schaefer, Daniel Štefankovič, "Crossing Numbers of Graphs with Rotation Systems" ([doi:10.1007/s00453-009-9343-y](https://doi.org/10.1007/s00453-009-9343-y)).
- Godfried Toussaint, "Computational geometric aspects of rhythm, melody, and voice-leading" ([doi:10.1016/j.comgeo.2007.01.003](https://doi.org/10.1016/j.comgeo.2007.01.003)).
- Joseph N. Straus, "Voice Leading in Set-Class Space" ([doi:10.1215/00222909-2007-002](https://doi.org/10.1215/00222909-2007-002)).
- J. N. Straus, "Uniformity, Balance, and Smoothness in Atonal Voice Leading" ([doi:10.1525/mts.2003.25.2.305](https://doi.org/10.1525/mts.2003.25.2.305)).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `lake build DiameterOfTheTwoColorNecklaceSwapGraph.Verify`, and local specification comparisons recorded in `DiameterOfTheTwoColorNecklaceSwapGraph/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
