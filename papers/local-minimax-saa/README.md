# Geometry, local minimax risk, and SAA in linear stochastic optimization — Theorem 3.2

Hanbo Yang and Ming Yuan (2026). [*Geometry, Local Minimax Risk, and the Limits of Sample Average Approximation in Linear Stochastic Optimization*](https://arxiv.org/abs/2611.25007v1). arXiv:2611.25007v1.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 34 |
| Physical Lean lines | 5,588 |
| Passed / selected tasks (main + supporting) | 2/2 (1+1) |
| Used external references (main result) | 1 |
| Cached Statlib modules | 330 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 3.2 | `Statlib.Imported.Theorem_3_2` | [Main.lean:10](proof/src/ProverJobs/job_37cdba13_fb1d_48f3_8450_3cf0df2fb038/Main.lean#L10) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma B.1 (Minimax identity on compact local sets) | `PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711.Statlib.Imported.paper_da08869728d544f2bae0f7bc264e1711` | [Main.lean:19](proof/src/ProverJobs/job_paper_da08869728d544f2bae0f7bc264e1711/Main.lean#L19) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_paper_da08869728d544f2bae0f7bc264e1711.ext_statistical_minimax_theorem_liese_and_miescke_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:52](proof/src/ProverJobs/job_paper_da08869728d544f2bae0f7bc264e1711/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L52) |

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
