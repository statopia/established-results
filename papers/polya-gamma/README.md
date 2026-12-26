# Polya-Gamma latent variables for logistic models — Theorem 1

Nicholas G. Polson, James G. Scott, and Jesse Windle (2013). [*Bayesian Inference for Logistic Models Using Polya-Gamma Latent Variables*](https://doi.org/10.1080/01621459.2013.829001). *Journal of the American Statistical Association, 108(504), 1339-1349*. Archived preprint: [arXiv:1205.0310v3](https://arxiv.org/abs/1205.0310v3).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 8 |
| Physical Lean lines | 759 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `Statlib.Imported.Theorem_1` | [Main.lean:9](proof/src/ProverJobs/job_1b4d3732_edda_4495_ac1e_a4f3bdff09c7/Main.lean#L9) |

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
