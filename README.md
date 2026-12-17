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

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Local Lean 4 kernel checks (`lake build`, `lake build DiameterOfTheTwoColorNecklaceSwapGraph.Verify`, and local specification comparisons recorded in `DiameterOfTheTwoColorNecklaceSwapGraph/receipt.json`) have been run; independent Palomar Comparator verification and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
