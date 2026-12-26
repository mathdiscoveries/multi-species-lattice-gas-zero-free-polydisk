# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Self-contained hermetic verification script for multi-species-lattice-gas-zero-free-polydisk. | Section 9 | 1 s |
| `paper/figures/make_figures.py` | Generate publication-grade figures (hero PNG + vector PDFs) for multi-species-lattice-gas-zero-free-polydisk. | not named in the text | 9 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

Left out, because the drawing script runs but does not write it the same again: `figures/figures.out`. No statement of the paper rests on it.

These files belong to the edition 2026-12-21-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `7ab13a05e9d28405397aed1dc5b02441507f55fc90c8c84fbcd629c57f581a5d`; of this copy: `dd3691a12ac3a6de93075e64baa85155491da76268fd56f3565cc2e82a32c285`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `eb930f908f5ac2b28978030152e251e5b270416c2df1a30eddac3854d9bc9d9b`; of this copy: `470d14876363070b8dbb145f3ce13268080150ff41876dc2376baa0468cdce28`.
