# Stochastic gradient descent: a nonlinear time series perspective — Theorem 1

Jiaqi Li, Zhipeng Lou, Stefan Richter, and Wei Biao Wu (2026). [*Stochastic Gradient Descent: A Nonlinear Time Series Perspective*](https://arxiv.org/abs/2610.20894v1). arXiv:2610.20894v1.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 16 |
| Physical Lean lines | 3,058 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 2 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported.Theorem_1` | [Result_r2_e5622bd1fd1144f0a150a1125194e6cb.lean:18](proof/src/ProverJobs/job_09f932fb_9a73_48f2_aae9_80079ccef8bc/PaperProofInterfaces/Result_r2_e5622bd1fd1144f0a150a1125194e6cb.lean#L18) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ext_rio_s_inequality_rio_2009_euclidean_martingale_d7613c49` | [Node_d7613c4983579c33b2c2.lean:19](proof/src/ProverJobs/job_09f932fb_9a73_48f2_aae9_80079ccef8bc/ExternalNodes/Node_d7613c4983579c33b2c2.lean#L19) |
| `PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ext_wu_and_shao_2004_remark_1_stationary_law_103826e3` | [Node_103826e30030eda123b2.lean:37](proof/src/ProverJobs/job_09f932fb_9a73_48f2_aae9_80079ccef8bc/ExternalNodes/Node_103826e30030eda123b2.lean#L37) |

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
