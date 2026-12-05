# LFPT — Lawvere's Fixed Point Theorem in Lean 4

A formalization of **Lawvere's Fixed Point Theorem** in **Lean 4** using **Mathlib**.

## Project Structure

- `LFPT.lean`: Core Lean 4 formalization, including the definitions of `diag` and `graph`, and the proof of `lawvere_fixed_point`.
- `LFPT.md`: Accompanying notes and documentation.
- `lakefile.toml` / `lake-manifest.json` / `lean-toolchain`: Lean 4 and Lake configuration and dependency files.

## Theorem Overview

In a category $\mathcal{C}$ with binary products (`HasBinaryProducts`) and a terminal object (`HasTerminal`), given morphisms $\text{ev} : P \times A \to Y$ and $g : A \to P$ satisfying the point-surjectivity condition (every morphism $f : A \to Y$ is represented by some point $x : \top \to A$ via $g$ and $\text{ev}$), every endomorphism $t : Y \to Y$ has a fixed point $y : \top \to Y$ such that $y \gg t = y$.

## Getting Started

1. Make sure you have [elan / Lean 4](https://leanprover.github.io/) and Lake installed.
2. Fetch the Mathlib cache and build the project from the root directory:

```bash
lake exe cache get
lake build