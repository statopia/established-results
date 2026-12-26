# Decorrelated score tests for sparse high-dimensional models — Theorem 3.14

Yang Ning and Han Liu (2017). [*A general theory of hypothesis tests and confidence regions for sparse high dimensional models*](https://doi.org/10.1214/16-AOS1448). *The Annals of Statistics, 45(1), 158-195*. Archived preprint: [arXiv:1412.8765](https://arxiv.org/abs/1412.8765).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 13 |
| Physical Lean lines | 2,221 |
| Passed / selected tasks (main + supporting) | 2/2 (1+1) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 3.14 | `PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported.Theorem_3_14` | [Result_r2_8cef6a2bbe544b38b673e2a15f201ce2.lean:24](proof/src/ProverJobs/job_48af25df_8e9b_4351_a1f7_effc529831bf/PaperProofInterfaces/Result_r2_8cef6a2bbe544b38b673e2a15f201ce2.lean#L24) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma A.1 | `PaperProofTasks.job_paper_eef61787c81343ce92fb8969f884c7f4.Statlib.Imported.paper_eef61787c81343ce92fb8969f884c7f4` | [Result_r3_9737f000bb5d4f64b56472e01dc1741e.lean:23](proof/src/ProverJobs/job_48af25df_8e9b_4351_a1f7_effc529831bf/PaperProofInterfaces/Result_r3_9737f000bb5d4f64b56472e01dc1741e.lean#L23) |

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
