# Simple local polynomial density estimators — Theorem 1

Matias D. Cattaneo, Michael Jansson, and Xinwei Ma (2020). [*Simple Local Polynomial Density Estimators*](https://doi.org/10.1080/01621459.2019.1635480). *Journal of the American Statistical Association, 115(531), 1449-1455*. Archived preprint: [arXiv:1811.11512v2](https://arxiv.org/abs/1811.11512v2).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 16 |
| Physical Lean lines | 5,659 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 125 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `Statlib.Imported.Theorem_1` | [Main.lean:10](proof/src/ProverJobs/job_114a9016_4b91_49c8_b40f_2e74e1ef5633/Main.lean#L10) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

No external citation axioms are used by the main theorem.

## Verification

From `proof/`:

```sh
lake update
lake exe cache get
python3 verify.py
```

Verification compiles the complete retained Lean source package against pinned Lean/Mathlib dependencies and the checked Statlib `.olean` cache, then checks the selected target declarations against their external-axiom allowlists. The internal library source tree is not included in this dependency cache.

## License and permitted use

The original Lean formalization contributions in [proof/src/](proof/src/) are [MIT-licensed](../../LICENSES/MIT.txt), including commercial reuse subject to the MIT notice requirements. Imported dependencies are separately licensed.

The supplied Statlib `.olean` library caches are separate from the paper inputs and proof-source grant. They are limited to noncommercial reproduction and verification of this archive: no commercial use, extraction for other projects, or reverse engineering to recover or reconstruct library content, subject to independent upstream rights and applicable law. See the [cache license](../../LICENSES/CACHE-VERIFICATION.txt). Source reuse does not authorize commercial use of Statlib.

The cited paper and input materials retain their original rights; this repository does not grant permission to commercially exploit or relicense them. See [license scope and upstream notices](../../LICENSE).
