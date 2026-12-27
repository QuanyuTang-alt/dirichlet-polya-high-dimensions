# Verifying this development

## Entry points

All paths are relative to the repository root. This is a standalone Lake
project. It needs no source files from the manuscript or from an
earlier version of the formalization.

| File | Purpose |
| --- | --- |
| [lean-toolchain](../lean-toolchain), [lakefile.toml](../lakefile.toml), [lake-manifest.json](../lake-manifest.json) | Lean 4.37.1 and the exact Git revisions of Mathlib and its dependencies |
| [Challenge.lean](../Challenge.lean) | The independent statement, including all definitions, with only Mathlib imports |
| [Solution.lean](../Solution.lean) | The six proved declarations |
| [HighDimPolya.lean](../HighDimPolya.lean) | Library entry point, including the min–max identification |
| [verification/Audit.lean](../verification/Audit.lean) | A transitive axiom check and fifteen explicit axiom reports |
| [comparator.json](../comparator.json) | Compared declarations and allowed axioms |
| [formalization.yaml](../formalization.yaml) | Authorship, source, scope, proof history and review status |

The main target is [`DirichletPolya.main_theorem_v19`](../Solution.lean#L84-L110).
Comparator also checks the earlier counting form (`main_theorem`), the explicit exponent (`quantitative_counting_bound`),
the fixed coefficient (`counting_bound`), the eigenvalue inequality
(`strict_polya`) and the spectral and heat-content facts (`spectral_data`).
The audit also reports the dependencies of the equivalence with the complex
variational formulation (`DirichletPolya.complexTrialLevels_eq`), the generator
on Schwartz functions (`DirichletPolya.FreeHeat.generator`), and the heat
loss identity (`DirichletPolya.alpha_eq_heat_pairing`). The audit includes the
underlying theorems
`HighDimPolya.Quantitative.deficit16`, `HighDimPolya.dirichlet_counting_bound`
and `HighDimPolya.strict_dirichlet_polya`.

The [expanded statement of Theorem 1](../verification/Audit.lean#L54-L77)
uses Euclidean volume, the inclusive count and the whole-space heat
semigroup pairing directly. Lean checks that the public theorem implies
this formulation including the strict condition at the threshold and
both positive constants quantified before the dimension. The audit retains the corresponding checks of the earlier
explicit rate and strict eigenvalue inequality.

## Build and audit

Start with a fresh checkout. [Elan](https://github.com/leanprover/elan) reads
the toolchain file. Use the committed Lake manifest to reproduce the build.

```sh
lean --version
lake exe cache get
lake build
lake env lean verification/Audit.lean
```

To build just the proof, use `lake build Solution`. A full build also checks the
separate Challenge and reports its six statement placeholders. No proof
uses those placeholders. The two entry points have the same declaration names
in separate Lean environments, so import only one of them at a time.

The audit imports the proof library and Solution. For each project declaration
in that environment it computes `Lean.collectAxioms` and fails on any dependency
outside `propext`, `Classical.choice` and `Quot.sound`. It also checks that all
six target declarations were included. To inspect the five results
interactively, use a separate Lean file at the project root.

```lean
module
import Solution

#print DirichletPolya.main_theorem_v19
#print DirichletPolya.main_theorem
#print DirichletPolya.quantitative_counting_bound
#print DirichletPolya.counting_bound
#print DirichletPolya.strict_polya
#print axioms DirichletPolya.main_theorem_v19
#print axioms DirichletPolya.main_theorem
#print axioms DirichletPolya.quantitative_counting_bound
#print axioms DirichletPolya.counting_bound
#print axioms DirichletPolya.strict_polya
```

## Statement comparison and independent replay

On Linux, use a non-root account with bubblewrap and working user namespaces.
After fetching the pinned dependencies, run

```sh
./scripts/verify-comparator.sh
```

The script calls the toolchain’s `lake comparator` with its sandbox enabled.
It uses a temporary copy of the configuration to select the bundled
`con-ron` in verified mode with one worker, in addition to Lean’s own kernel.
It leaves [comparator.json](../comparator.json) unchanged. The
[verification workflow](../.github/workflows/lean.yml) performs the build,
audit and replay on a fresh hosted runner. The complete dependency closure
of the six proofs can take substantial time and memory to replay.

## Source preflight

With Python 3.11 or newer and a virtual environment, run

```sh
python -m pip install PyYAML==6.0.3 jsonschema==4.25.1
python scripts/check-project.py
sha256sum --check --quiet verification/SHA256SUMS
```

On macOS the checksum command is `shasum -a 256 -c verification/SHA256SUMS`.
The [preflight script](../scripts/check-project.py) downloads the public
[v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)
at a pinned revision and verifies its SHA-256 digest. For an offline run, pass
`--schema /path/to/v0.4.schema.json`. Validation is local. The script checks
metadata, source layout and the import graph, and compares the statement
definitions and theorem signatures as text. Comparator checks them as Lean
declarations. The checksums cover the proof sources and verification inputs
listed in the [manifest](../verification/SHA256SUMS).

## Registry information

The intended project directory is the repository root. The configuration
path is `comparator.json` and the metadata path is `formalization.yaml`.
[Palomar’s submission guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
describes the public repository, exact commit and authorization requirements.
The registry runs its own checkers and performs a separate editorial review.
This project makes no claim of registry acceptance or priority.
