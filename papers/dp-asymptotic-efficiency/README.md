# Exact asymptotic efficiency under differential privacy — Theorem 4.1

T. Tony Cai and Yicheng Li (2026). [*Exact Asymptotic Efficiency under Differential Privacy*](https://arxiv.org/abs/2612.34285v1). arXiv:2612.34285v1.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 171 |
| Physical Lean lines | 26,077 |
| Passed / selected tasks (main + supporting) | 17/17 (1+16) |
| Used external references (main result) | 1 |
| Cached Statlib modules | 126 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 4.1 | `PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Theorem_4_1` | [Result_r1_304698f3b08040acb3fe4e681e710d9a.lean:25](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_304698f3b08040acb3fe4e681e710d9a.lean#L25) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma S2.7 | `PaperProofTasks.job_paper_81ad8f93bab54ac6a8ddb5694bb51922.Statlib.Imported.paper_81ad8f93bab54ac6a8ddb5694bb51922` | [Result_r1_08a4d46113b64d5fa34400b059fd0af8.lean:22](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_08a4d46113b64d5fa34400b059fd0af8.lean#L22) |
| Lemma S4.12 | `PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.paper_fd15edea3fe345489d38a70cd2606bb2` | [Result_r1_447fa76b15bf4d62bfa618737aacc3a4.lean:22](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_447fa76b15bf4d62bfa618737aacc3a4.lean#L22) |
| Lemma S4.8 | `PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.paper_156c0183d48647038cb71783d616c931` | [Result_r1_4c27c6cbe0b4410d80774ce4be838f8b.lean:22](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_4c27c6cbe0b4410d80774ce4be838f8b.lean#L22) |
| Lemma S1.1 | `PaperProofTasks.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb.Statlib.Imported.paper_7cfdf1f611e34dd5ac39c225b10f48bb` | [Result_r1_4db4dd1515c8433fa7fecc4539c9134c.lean:17](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_4db4dd1515c8433fa7fecc4539c9134c.lean#L17) |
| Lemma S4.7 | `PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported.paper_dc9d6285b4f9460abe55e5ced7d0b4b4` | [Result_r1_51a2111e56f44dbcadcb6111313f2ca2.lean:17](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_51a2111e56f44dbcadcb6111313f2ca2.lean#L17) |
| Lemma S2.5 (Identification of limits on model directions) | `PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.paper_c7efbe3dec514f4fb91f1f32e5b98ff7` | [Result_r1_54195be40e534d78a7ca0a9e143d72cf.lean:23](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_54195be40e534d78a7ca0a9e143d72cf.lean#L23) |
| Lemma S4.5 | `PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.paper_b8373908d6d64bf085b2d496ff7601b0` | [Result_r1_590f29daa42f4b148951c58b41f94808.lean:23](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_590f29daa42f4b148951c58b41f94808.lean#L23) |
| Lemma 2.1 (DP contraction through total variation) | `PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.paper_06ea64073b234d37b7abe16b8f7eb0a7` | [Result_r1_638e6ccf16f040c69cf7ac278f141ef7.lean:18](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_638e6ccf16f040c69cf7ac278f141ef7.lean#L18) |
| Lemma S2.6 (Risk bounds for limiting output laws) | `PaperProofTasks.job_paper_6e478283300c415086ecbcc48828fabe.Statlib.Imported.paper_6e478283300c415086ecbcc48828fabe` | [Result_r1_6715d4b9a1324a31b5b721fa1ef0e29f.lean:24](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_6715d4b9a1324a31b5b721fa1ef0e29f.lean#L24) |
| Lemma S4.1 | `PaperProofTasks.job_paper_50cde5a216c940e780cdd3ed3b2004e5.Statlib.Imported.paper_50cde5a216c940e780cdd3ed3b2004e5` | [Result_r1_6b240a1b6bb24fbb9b6fb71ff4939002.lean:23](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_6b240a1b6bb24fbb9b6fb71ff4939002.lean#L23) |
| Lemma 2.4 | `PaperProofTasks.job_paper_7a89bef7e52a424494ded6432486883a.Statlib.Imported.paper_7a89bef7e52a424494ded6432486883a` | [Result_r1_6ec469e5b236456485b344bc4675dc74.lean:22](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_6ec469e5b236456485b344bc4675dc74.lean#L22) |
| Lemma S1.2 | `PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported.paper_aa287005286d4281ab8cc578f24831df` | [Result_r1_94c9ec8b8ece4aacb63f52f775a7cec2.lean:17](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_94c9ec8b8ece4aacb63f52f775a7cec2.lean#L17) |
| Lemma S4.2 | `PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.paper_32062f97ac0b476fa42a9d5b7bfcc463` | [Result_r1_c50d8dad7a9c475cbf7c8a1e427d986e.lean:23](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_c50d8dad7a9c475cbf7c8a1e427d986e.lean#L23) |
| Lemma S1.4 | `PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.paper_851b789ed48e4a0faf7157b60f7036c1` | [Result_r1_d78ad66fe32f4a9e9235f9f41d6b8f86.lean:18](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_d78ad66fe32f4a9e9235f9f41d6b8f86.lean#L18) |
| Theorem S2.9 | `PaperProofTasks.job_paper_811002266c1544618e543d58bfb35d57.Statlib.Imported.paper_811002266c1544618e543d58bfb35d57` | [Result_r1_e759945e213047b9b51f12f4c3a9b688.lean:26](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r1_e759945e213047b9b51f12f4c3a9b688.lean#L26) |
| Lemma S2.3 (Extension to the full tangent space) | `PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.paper_48c2b9c471de4f22888891587f59e1f2` | [Result_r2_e0d6ae1c17f74de097d37cc1f36adc3d.lean:23](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/PaperProofInterfaces/Result_r2_e0d6ae1c17f74de097d37cc1f36adc3d.lean#L23) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ext_classical_local_asymptotic_minimax_theorem_31_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:37](proof/src/ProverJobs/job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L37) |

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
