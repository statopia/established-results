# Statistical-computational gaps in graph combinatorial testing — Theorem 1

Ikjun Choi, Pratik Patil, and Alessandro Rinaldo (2026). [*On Statistical-Computational Gaps in Graph Combinatorial Testing Problems*](https://arxiv.org/abs/2610.41995v1). arXiv:2610.41995v1.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 16 |
| Physical Lean lines | 3,886 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 2 |
| Cached Statlib modules | 4 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported.Theorem_1` | [Result_r1_732c66f9ca4f4e769a7294c016ea3278.lean:19](proof/src/ProverJobs/job_742bd711_f389_411c_b5a7_e2b6f3684c98/PaperProofInterfaces/Result_r1_732c66f9ca4f4e769a7294c016ea3278.lean#L19) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ext_finner_s_inequality_finner_1992_theorem_2_1_db4d645b` | [Node_db4d645b77957b8d955d.lean:22](proof/src/ProverJobs/job_742bd711_f389_411c_b5a7_e2b6f3684c98/ExternalNodes/Node_db4d645b77957b8d955d.lean#L22) |
| `PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ext_hoeffding_s_sampling_comparison_hoeffding_1963_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:15](proof/src/ProverJobs/job_742bd711_f389_411c_b5a7_e2b6f3684c98/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L15) |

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
