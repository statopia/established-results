# False discoveries on the Lasso path — Theorem 2.1

Weijie Su, Malgorzata Bogdan, and Emmanuel J. Candes (2017). [*False discoveries occur early on the Lasso path*](https://doi.org/10.1214/16-AOS1521). *The Annals of Statistics, 45(5), 2133-2150*. Archived preprint: [arXiv:1511.01957](https://arxiv.org/abs/1511.01957).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 126 |
| Physical Lean lines | 30,601 |
| Passed / selected tasks (main + supporting) | 6/6 (1+5) |
| Used external references (main result) | 8 |
| Cached Statlib modules | 330 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2.1 | `PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported.Theorem_2_1` | [Result_r1_52afeb7c478c4d06939e164182436dc5.lean:21](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/PaperProofInterfaces/Result_r1_52afeb7c478c4d06939e164182436dc5.lean#L21) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma C.5 | `PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Statlib.Imported.paper_f0bae735adf84e0d8c6b1da2d6fa035e` | [Result_r1_2b0d1dc2e1f04dcb8f3d920c494c868f.lean:19](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/PaperProofInterfaces/Result_r1_2b0d1dc2e1f04dcb8f3d920c494c868f.lean#L19) |
| Lemma C.2 | `PaperProofTasks.job_paper_8945e22e78e547b2b5e201640b6e9a9b.Statlib.Imported.paper_8945e22e78e547b2b5e201640b6e9a9b` | [Result_r1_5733a8df9a7d4780a8f8518bbe436dd1.lean:19](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/PaperProofInterfaces/Result_r1_5733a8df9a7d4780a8f8518bbe436dd1.lean#L19) |
| Lemma B.5 | `PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported.paper_77ab50c3588e49a89da73da905e7ef98` | [Result_r1_6edf93b1cb6d4e9cbad107e383acdf41.lean:21](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/PaperProofInterfaces/Result_r1_6edf93b1cb6d4e9cbad107e383acdf41.lean#L21) |
| Lemma C.3 | `PaperProofTasks.job_paper_42a0781ef6a04abc9d08225ad78278d5.Statlib.Imported.paper_42a0781ef6a04abc9d08225ad78278d5` | [Result_r1_abd4a5af817c45fea75119cdced0f1a6.lean:19](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/PaperProofInterfaces/Result_r1_abd4a5af817c45fea75119cdced0f1a6.lean#L19) |
| Lemma B.3 | `PaperProofTasks.job_paper_35341d850cba43bc9908238c313b5003.Statlib.Imported.paper_35341d850cba43bc9908238c313b5003` | [Result_r1_fd2afc89b3784aa78859a48a8ca1d774.lean:17](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/PaperProofInterfaces/Result_r1_fd2afc89b3784aa78859a48a8ca1d774.lean#L17) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ExternalRevision_9ce5adbe097aaf031b9d3b5726168df60fc6a107fb4ba2353ca6c4f7d90fb81f.citation` | [Node_fe5361a482b929246a7a.lean:68](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/ExternalNodes/Node_fe5361a482b929246a7a.lean#L68) |
| `PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ext_gaussian_largest_singular_value_limit_7ea1fb34` | [Node_7ea1fb34675429f4cdcc.lean:23](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/ExternalNodes/Node_7ea1fb34675429f4cdcc.lean#L23) |
| `PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ext_lemma_a_1_fixed_penalty_discovery_limits_theorem_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:46](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L46) |
| `PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ext_theorem_1_5_of_3_6feb5544` | [Node_6feb554408b5a14b67be.lean:44](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/ExternalNodes/Node_6feb554408b5a14b67be.lean#L44) |
| `PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ext_theorem_1_8_of_3_6a906ddb` | [Node_6a906ddb55dadd3ef02b.lean:52](proof/src/ProverJobs/job_680368e7_aa2f_4e22_a6da_aae2f71a5403/ExternalNodes/Node_6a906ddb55dadd3ef02b.lean#L52) |
| `PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.ext_gaussian_wishart_spectral_edge_limits_see_36_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:30](proof/src/ProverJobs/job_paper_77ab50c3588e49a89da73da905e7ef98/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L30) |
| `PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.ext_kashin_s_theorem_theorem_f_1_in_3_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:23](proof/src/ProverJobs/job_paper_77ab50c3588e49a89da73da905e7ef98/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L23) |
| `PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.ext_gaussian_smallest_singular_value_lower_tail_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:15](proof/src/ProverJobs/job_paper_b3f5a20377f741d5ba0cc3fe548adf11/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L15) |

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
