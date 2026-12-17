<p align="center">
  <img src="./assets/readme/banner-en.png" width="100%" alt="LFPT — Lawvere's Fixed Point Theorem formalized in Lean 4">
</p>

<div align="center">

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-4D6BFE?style=flat-square)](./lean-toolchain)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-6A5ACD?style=flat-square)](./lakefile.toml)
[![Lean Action CI](https://github.com/MaZiteng3534/Lawvere-s-Fixed-Point-Theorem-Lean4/actions/workflows/lean_action_ci.yml/badge.svg?branch=master)](https://github.com/MaZiteng3534/Lawvere-s-Fixed-Point-Theorem-Lean4/actions/workflows/lean_action_ci.yml)
[![License](https://img.shields.io/badge/License-Not%20specified-lightgrey?style=flat-square)](#10-license)

</div>

---

## 1. What Is LFPT?

LFPT is a Lean 4 and Mathlib formalization of Lawvere's fixed point theorem. In a category with binary products and a terminal object, it shows that a point-surjective evaluation map forces every endomorphism of the codomain to have a fixed point, and it packages the contradiction with a fixed-point-free endomorphism as a separate corollary.

- The formalization lives in [LFPT.lean](./LFPT.lean): 47 lines containing two definitions and two theorems, with no auxiliary modules to follow.
- `lawvere_fixed_point` accepts any endomorphism `t : Y ⟶ Y` and constructs `y : ⊤_ C ⟶ Y` satisfying `y ≫ t = y` from a point-surjectivity witness.
- `no_weaklyPointSurjective` reuses the main theorem: a `t` with no fixed point contradicts the same hypotheses.
- The project pins Lean `4.36.0` and Mathlib `v4.36.0`, so the toolchain and dependency revisions can be checked directly in the repository.

## 2. Theorem Statement

The signature below is taken from [LFPT.lean](./LFPT.lean#L16-L19). The hypothesis `hg` is the point-surjectivity condition: for every `f : A ⟶ Y`, there is a witness `x : ⊤_ C ⟶ A` such that every `a : ⊤_ C ⟶ A` satisfies `prod.lift (x ≫ g) a ≫ ev = a ≫ f`.

```lean
theorem lawvere_fixed_point (ev : P ⨯ A ⟶ Y) (g : A ⟶ P)
    (hg : ∀ f : A ⟶ Y, ∃ x : ⊤_ C ⟶ A,
      ∀ a : ⊤_ C ⟶ A, prod.lift (x ≫ g) a ≫ ev = a ≫ f)
    (t : Y ⟶ Y) : ∃ y : ⊤_ C ⟶ Y, y ≫ t = y
```

The section context requires `[Category.{v} C]`, `[HasBinaryProducts C]`, and `[HasTerminal C]`. The objects `A`, `Y`, and `P` live in `C`; `u` and `v` are the universe levels of the category and its morphisms.

## 3. Proof Path

![The LFPT proof in five steps, from the diagonal construction to the fixed point](./assets/readme/flow-en.png)

| Step | Action in Lean | Result |
|---|---|---|
| 1. Set the goal | Fix an arbitrary `t : Y ⟶ Y` | Find a morphism `y` out of the terminal object such that `y ≫ t = y` |
| 2. Apply point-surjectivity | Apply `hg` to `diag A ≫ graph ev g ≫ t : A ⟶ Y` | Obtain a witness `x : ⊤_ C ⟶ A` and the identity `hx` |
| 3. Build the candidate | Set `y := prod.lift (x ≫ g) x ≫ ev` | Obtain a morphism from the terminal object to `Y` |
| 4. Simplify the composite | Use `prod.hom_ext`, `simp`, and `Category.assoc` to establish `hδ`, `hG`, and `hkey` | Derive `y ≫ t = x ≫ (diag A ≫ graph ev g ≫ t)` |
| 5. Finish the proof | Combine `hkey` with the symmetric form of `hx x` | Conclude `y ≫ t = y` |

The two constructions are defined in [LFPT.lean](./LFPT.lean#L11-L14):

| Name | Lean definition | Role |
|---|---|---|
| `diag` | `prod.lift (𝟙 X) (𝟙 X)` | Sends `X` diagonally into `X ⨯ X` |
| `graph` | `prod.lift (prod.fst ≫ g) prod.snd ≫ ev` | Sends `A ⨯ A` to `Y` through `g` and `ev` |

For the corollary, `no_weaklyPointSurjective` first obtains a fixed point `y` from `lawvere_fixed_point`; the hypothesis `ht : ∀ y, y ≫ t ≠ y` then closes the goal with `ht y hy : False`.

## 4. Quick Start

### 4.1 Prerequisites

| Requirement | Details |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.36.0`, selected by [lean-toolchain](./lean-toolchain) |
| Lake | Installed with Lean 4; [lakefile.toml](./lakefile.toml) defines the default target `LFPT` |
| Network access | Needed on the first run to fetch dependencies and the Mathlib cache from GitHub and the Mathlib cache service |
| Existing dependencies | A populated `.lake/packages` directory can be reused; `.lake` is ignored by Git |

Install [elan](https://leanprover.github.io/elan/) first if needed. Running `lake` from the repository root selects the version named in `lean-toolchain` automatically.

### 4.2 Clone and Build

```bash
git clone https://github.com/MaZiteng3534/Lawvere-s-Fixed-Point-Theorem-Lean4.git
cd Lawvere-s-Fixed-Point-Theorem-Lean4
lake exe cache get
lake build
```

On the Windows machine used to validate this revision, the installed toolchain and dependencies passed `lake build` with exit code 0 across 18,252 jobs. The output included a Mathlib module-system advisory recommending `module` at the start of the file; it did not prevent the target from being produced.

### 4.3 Check the Public Theorems in Lean

After the build, import the library in a Lean file to inspect both declarations:

```lean
import LFPT

#check @CategoryTheory.Lawvere.lawvere_fixed_point
#check @CategoryTheory.Lawvere.no_weaklyPointSurjective
```

## 5. Core API and Commands

| Name | Kind | Purpose |
|---|---|---|
| `CategoryTheory.Lawvere.diag` | Definition | The diagonal morphism `X ⟶ X ⨯ X` |
| `CategoryTheory.Lawvere.graph` | Definition | Builds `A ⨯ A ⟶ Y` from `ev` and `g` |
| `CategoryTheory.Lawvere.lawvere_fixed_point` | Theorem | Produces a fixed point of any `t : Y ⟶ Y` under point-surjectivity |
| `CategoryTheory.Lawvere.no_weaklyPointSurjective` | Theorem | Derives `False` from point-surjectivity and a fixed-point-free `t` |
| `lake exe cache get` | Command | Downloads the Mathlib build cache matching the pinned dependencies |
| `lake build` | Command | Builds the default target `LFPT`; also the local verification command |

## 6. Configuration and Layout

| File or directory | Purpose |
|---|---|
| [LFPT.lean](./LFPT.lean) | Core formalization: `diag`, `graph`, `lawvere_fixed_point`, and `no_weaklyPointSurjective` |
| [lakefile.toml](./lakefile.toml) | Package name `LFPT`, default target, Lean options, and the Mathlib `v4.36.0` requirement |
| [lake-manifest.json](./lake-manifest.json) | Pins Mathlib and its transitive dependencies to exact Git revisions for reproducible dependency resolution |
| [lean-toolchain](./lean-toolchain) | Pins Lean to `leanprover/lean4:v4.36.0` |
| [README.md](./README.md) | Project overview, theorem statement, build instructions, and proof outline |
| [banner-en.png](./assets/readme/banner-en.png) | 1200 × 600 project banner |
| [flow-en.png](./assets/readme/flow-en.png) | 1200 × 1148 proof diagram |
| [lean_action_ci.yml](./.github/workflows/lean_action_ci.yml) | Runs `lean-action` and `docgen-action` on push, pull request, or manual dispatch |
| [update.yml](./.github/workflows/update.yml) | Manually triggered Mathlib dependency-update workflow |
| [create-release.yml](./.github/workflows/create-release.yml) | Runs the release-tag action when `lean-toolchain` changes on `main` or `master` |

```text
LFPT/
├── LFPT.lean
├── lakefile.toml
├── lake-manifest.json
├── lean-toolchain
├── README.md
├── assets/readme/
│   ├── banner-en.png
│   └── flow-en.png
└── .github/workflows/
    ├── create-release.yml
    ├── lean_action_ci.yml
    └── update.yml
```

## 7. Design Notes

- **One file holds every definition and proof.** [LFPT.lean](./LFPT.lean) is only 47 lines. The main proof uses `obtain`, `refine`, and `calc` directly, which makes it practical to read alongside the theorem statement or inspect in a seminar. The tradeoff is an unqualified `import Mathlib` instead of a minimal import list, so a cold build inherits the scale of Mathlib.
- **The statement is categorical rather than set-theoretic.** It assumes only `HasBinaryProducts`, `HasTerminal`, and composition. The witnesses in `hg` are generalized elements out of the terminal object, and the proof explicitly uses `prod.hom_ext` to check equality of product morphisms.
- **The negative form is kept as a corollary.** `no_weaklyPointSurjective` does not repeat the diagonal argument; it invokes `lawvere_fixed_point` and immediately contradicts the fixed-point-free assumption. This keeps the dependency between the positive theorem and its contradiction form explicit.
- **Dependency versions are reproducible.** [lakefile.toml](./lakefile.toml) names the Mathlib release tag, [lake-manifest.json](./lake-manifest.json) records the exact revision of every dependency, and [lean-toolchain](./lean-toolchain) fixes the compiler version.

## 8. Verification and Continuous Integration

| Check | How it works |
|---|---|
| Local build | Run `lake build` at the repository root to build the default target `LFPT` |
| Push and pull-request checks | [lean_action_ci.yml](./.github/workflows/lean_action_ci.yml) runs on `push`, `pull_request`, and `workflow_dispatch`, invoking `leanprover/lean-action@v1` and then `leanprover-community/docgen-action@v1` |
| Dependency updates | [update.yml](./.github/workflows/update.yml) uses `workflow_dispatch`; when an update is available, it creates a pull request or issue according to its configuration |
| Release tagging | [create-release.yml](./.github/workflows/create-release.yml) watches `lean-toolchain` changes on `main` and `master` and calls `leanprover-community/lean-release-tag@v1` |

The exit status and output of `lake build` determine whether a change preserves the formalization locally. Results for the same workflows on GitHub are available from the repository's Actions tab.

## 9. FAQ

**The build suggests adding `module` at the top of the file. Is that required?** The project does not currently use the module system. The advisory comes from importing all of Mathlib in this Lean version, and the build still finished with exit code 0 during validation. Adopting modules would be a separate change that should be rechecked against every declaration.

**Why pin a Mathlib tag in one file and a full commit SHA in another?** [lakefile.toml](./lakefile.toml) uses the readable tag `v4.36.0`, while [lake-manifest.json](./lake-manifest.json) records the resolved revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Together they make the intended release and the exact dependency tree visible.

**Can the project still build if `lake exe cache get` fails?** Yes, `lake build` can proceed if the local environment is able to compile Mathlib from source. The cache command only downloads prebuilt artifacts; it is not a logical prerequisite of the formalization.

## 10. License

This repository does **not** include a `LICENSE` file, so no permission to copy, modify, or redistribute the code is explicitly granted. Contact the repository maintainer to confirm licensing before reusing the code.
