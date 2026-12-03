# The Riemann hypothesis: a statement to trust, with a machine-checked proof

This repository contains a statement of the Riemann hypothesis in Lean 4 that is written to be read and trusted by
a mathematician, and a proof of it that is checked by Lean.

The statement and the proof are kept apart:

| file | what it is | who must read it |
|---|---|---|
| [`src/Foundations.lean`](src/Foundations.lean) | **the book**: the definitions and the claims | the reader |
| [`src/Main.lean`](src/Main.lean) | **the theorem**: all claims of the book hold | the reader |
| `src/Proofs/` | the proofs | nobody: Lean checks them |

## The book

`src/Foundations.lean` imports nothing: no Mathlib, and not Lean's own numbers either. It redefines the symbols `0`,
`1`, `+`, `-`, `*`, `<`, `≤` for its own use and introduces everything by its characteristic property:

- the integers: an ordered commutative ring in which every non-empty set of positive elements has a least one;
- the real numbers: an ordered field in which every non-empty set bounded above has a least upper bound;
- the complex numbers: pairs of real numbers;
- the sum of a series, power series, analytic functions, the exponential function, the logarithm and the zeta
  function: each is a property (`HasSum m a L`, `IsAnalyticAt f z`, `IsExp E`, `IsLog E x y`, `IsZeta ζ`), never a
  formula with a default value. There is no division and no "sum of a divergent series".

It ends with the structure `Claims`, which lists what the book claims and does not prove:

- a number system exists; the integers, the real numbers and the inclusion of the integers are unique;
- a series has at most one sum;
- there is exactly one exponential function, and every positive real number has exactly one logarithm;
- the zeta function has exactly one value at every `s ≠ 1`;
- **the Riemann hypothesis**: for every `s` with `0 < Re s < 1` and every zeta function `ζ`, if `ζ s = 0` then
  `Re s + Re s = 1`.

## The theorem

`src/Main.lean` contains one theorem and nothing else:

```lean
theorem RH.claims : RH.Foundations.Claims := RH.Proofs.Foundations.claims
```

## The proofs

Nothing under `src/Proofs/` needs to be read or trusted; it cannot change what the claims mean.

- `src/Proofs/Foundations/` identifies the notions of the book with those of Mathlib (integers, real and complex
  numbers, limits, `Complex.exp`, `AnalyticAt`, `riemannZeta`), proves the first eight claims from Mathlib, and
  deduces the book's Riemann hypothesis from Mathlib's statement `RiemannHypothesis`.
- `src/Proofs/Imported/Compact/` is the compact edition of the Lean proof of the Riemann hypothesis
  ([lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`, folder `grh-compact/`), a rewriting of
  Levent Alpöge's proof. It proves Mathlib's `RiemannHypothesis`. Its 794 files are unchanged except for the prefix
  of their import lines; see `PROVENANCE.tsv` and `NOTICE`.

## Checking

```
lake exe cache get          # Mathlib's compiled files
lake build                  # Lean checks every proof (see below for a shortcut)
lake env lean Check.lean    # what was proved, and from which axioms
sha256sum -c FROZEN.sha256  # the book is the frozen one
```

To skip the compilation of the proofs, download the compiled files from the
[release `build`](../../releases/tag/build) and unpack them in the repository root before `lake build`
(Linux or macOS, 64-bit; 0.9 GB download, 8 GB unpacked):

```
tar -xJf theory-layer-rh-build.tar.xz    # creates .lake/build
```

Lake then recognises the proofs as already compiled and `lake build` finishes in seconds. Without the download,
`lake build` compiles the 800 proof files itself, which takes about an hour on a large machine.

`Check.lean` is three lines. Its expected output is

```
RH.claims : RH.Foundations.Claims
'RH.claims' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The second line is Lean's own report of the axioms the proof depends on. Only the three standard axioms appear; a
gap anywhere in the proofs (`sorry`) or an added axiom would be listed there.

What a reader trusts in the end: the text of the book, the six lines of `Main.lean`, and the Lean kernel.

Toolchain: Lean v4.35.0 (`lean-toolchain`), Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`.

## Use of AI

🤖 Most of this repository was written by an AI system (Claude, by Anthropic), working under the direction of
Anton Mellit.

- **The book** (`src/Foundations.lean`) was drafted by Claude and revised over many rounds on the owner's
  instructions. The owner read and approved the final text; the design decisions (no Mathlib, everything introduced
  by its characteristic property, existence and uniqueness claims) are his.
- **The bridge** (`src/Proofs/Foundations/`) was written by Claude. Its proofs have not been reviewed by a human; they
  are checked by Lean only.
- **The compact edition** (`src/Proofs/Imported/Compact/`) is the work of its authors, who describe it as a rewriting,
  with Claude, of Levent Alpöge's proof, itself written with Claude. See its `NOTICE` and `ATTRIBUTION.md`.
- **This README, `NOTICE` and `Check.lean`** were written by Claude and checked by the owner.

## Licence

Apache License 2.0; see `LICENSE` and `NOTICE`.
