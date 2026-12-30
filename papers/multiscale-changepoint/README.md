# Multiscale Change Point Inference — Theorem 2.1

Klaus Frick, Axel Munk, and Hannes Sieling (2014). [*Multiscale Change Point Inference*](https://doi.org/10.1111/rssb.12047). *Journal of the Royal Statistical Society: Series B (Statistical Methodology), 76(3), 495–580*. Archived preprint: [arXiv:1301.7212v3](https://arxiv.org/abs/1301.7212v3).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 30 |
| Physical Lean lines | 10,587 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 1 |
| Cached Statlib modules | 125 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2.1 | `PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported.Theorem_2_1` | [Result_r1_a7edaea13d9d423086856733cefdef66.lean:18](proof/src/ProverJobs/job_03b223d3_c7c4_4ec5_bf44_579e01f65288/PaperProofInterfaces/Result_r1_a7edaea13d9d423086856733cefdef66.lean#L18) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ext_brownian_scaling_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:18](proof/src/ProverJobs/job_03b223d3_c7c4_4ec5_bf44_579e01f65288/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L18) |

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
