# Variance-sensitivity tradeoffs via Hellinger-Kantorovich geometry — Theorem 3.13

Adam Quinn Jaffe, Congwei Yang, Nicolas Garcia Trillos, and Bodhisattva Sen (2026). [*Optimal tradeoffs between variance and sensitivity, via Hellinger-Kantorovich geometry*](https://arxiv.org/abs/2610.35858v1). arXiv:2610.35858v1.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 46 |
| Physical Lean lines | 9,472 |
| Passed / selected tasks (main + supporting) | 3/3 (1+2) |
| Used external references (main result) | 2 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 3.13 | `PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported.Theorem_3_13` | [Result_r1_ec6bad3cf3e848c797974a1074abbee8.lean:20](proof/src/ProverJobs/job_226f99d3_d205_4147_83fe_f52617aceafe/PaperProofInterfaces/Result_r1_ec6bad3cf3e848c797974a1074abbee8.lean#L20) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2.8 | `PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.paper_768a09fec23f4871b55eb8805e5502f9` | [Result_r1_b04fd81a8702430fb600617d702dabce.lean:19](proof/src/ProverJobs/job_226f99d3_d205_4147_83fe_f52617aceafe/PaperProofInterfaces/Result_r1_b04fd81a8702430fb600617d702dabce.lean#L19) |
| Proposition 2.4 | `PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.paper_c3ab47a9c8b24320b4e5e42219b96daa` | [Result_r1_c86f66d60bef4ad9ba0c7b2ac6772712.lean:19](proof/src/ProverJobs/job_226f99d3_d205_4147_83fe_f52617aceafe/PaperProofInterfaces/Result_r1_c86f66d60bef4ad9ba0c7b2ac6772712.lean#L19) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.ext_proposition_2_6_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:40](proof/src/ProverJobs/job_226f99d3_d205_4147_83fe_f52617aceafe/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L40) |
| `PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.ext_mollifier_convergence_at_lebesgue_points_leo17_db4d645b` | [Node_db4d645b77957b8d955d.lean:22](proof/src/ProverJobs/job_paper_c3ab47a9c8b24320b4e5e42219b96daa/ExternalNodes/Node_db4d645b77957b8d955d.lean#L22) |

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
