# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic integer-only verification and number generation for the necklace swap graph paper. | Sections 1, 4, 7 | 15 s |
| `paper/figures/make_discovery_architecture.py` | Section 1 Discovery & Proof Architecture: (i) what was found, (ii) how it was found, (iii) how each part was proved, with the unsettled odd-content question in its own row and a flat 'Unsettled' tag. | not named in the text | 2 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner: the necklace graph, a farthest pair, its potential, the diameter formula and the even-content diametral pairs. | not named in the text | 1 s |
| `paper/figures/necklace_common.py` | Exact helpers shared by the figure scripts (integers only). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib.

These files belong to the edition 2026-12-21-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `c06802df03d6eeae020c763500885d345482704d593823ee4411e3a9f1b71227`; of this copy: `0527825f1f3536bbe67938db8bd75114280f11691d4aea1787648bbf31ce40a9`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
