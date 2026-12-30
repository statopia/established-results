# Combining p-values via averaging — Theorem 2

Vladimir Vovk and Ruodu Wang (2020). [*Combining p-values via averaging*](https://doi.org/10.1093/biomet/asaa027). *Biometrika, 107(4), 791–808*. Archived preprint: [arXiv:1212.4966v5](https://arxiv.org/abs/1212.4966v5).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 10 |
| Physical Lean lines | 1,450 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 1 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2 | `PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426.Statlib.Imported.Theorem_2` | [Result_r1_ebcfbe18f5f54c1aaa444fee7957078c.lean:18](proof/src/ProverJobs/job_82f50b39_f552_4c55_9de4_7a37fb704426/PaperProofInterfaces/Result_r1_ebcfbe18f5f54c1aaa444fee7957078c.lean#L18) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426.ExternalRevision_127e04825133495da6295b0634f09e428fa3bf07e31062902147f5869c941875.citation` | [Node_c4bffab613f5b3f074dc.lean:27](proof/src/ProverJobs/job_82f50b39_f552_4c55_9de4_7a37fb704426/ExternalNodes/Node_c4bffab613f5b3f074dc.lean#L27) |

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
