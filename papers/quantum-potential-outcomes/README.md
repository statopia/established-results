# Quantum potential outcomes: identification and inference — Proposition 1, Theorems 3–6, S1, Corollary 1, and Propositions S1, S4

Guoyu Zhang, Zhenhua Lin, and Fang Yao (2026). [*Quantum Potential Outcomes: Identification and Inference*](https://arxiv.org/abs/2612.44935v1). arXiv:2612.44935v1.

Retained input materials: [main.pdf](input/main.pdf) (official arXiv v1 PDF, 33 pages).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 159 |
| Physical Lean lines | 23,842 |
| Passed / selected tasks (main + supporting) | 19/19 (9+10) |
| Used external references (main results) | 3 |
| Cached Statlib modules | 135 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorems

| Result | Lean declaration | Source |
| --- | --- | --- |
| Proposition 1 (CHSH bound under simultaneous potential outcomes and locality) | `PaperProofTasks.job_bbdf8dd9_002d_4924_b193_a0f8b33ecdf0.Statlib.Imported.CHSH_bound_under_simultaneous_potential_outcomes_and_locality` | [Result_r1_86deb4a0f835426abc07c26d33c90a35.lean:17](proof/src/ProverJobs/job_bbdf8dd9_002d_4924_b193_a0f8b33ecdf0/PaperProofInterfaces/Result_r1_86deb4a0f835426abc07c26d33c90a35.lean#L17) |
| Theorem 3 (interior point identification) | `PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported.thm_interior` | [Result_r1_b59a8eb117b24b6ea1785d9b6ef1c430.lean:22](proof/src/ProverJobs/job_577d4d6e_0c65_48f7_852e_66550ba78e91/PaperProofInterfaces/Result_r1_b59a8eb117b24b6ea1785d9b6ef1c430.lean#L22) |
| Corollary 1 (sharp identified set for the ATE) | `PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported.Sharp_identified_set_for_the_ATE` | [Result_r1_1436193f311e47ff91a5a4325014198a.lean:22](proof/src/ProverJobs/job_18b83ee3_b397_4bef_a1ed_f9fbd664641d/PaperProofInterfaces/Result_r1_1436193f311e47ff91a5a4325014198a.lean#L22) |
| Theorem 4 (unbiased estimation, exact variance, and Neyman conservativeness) | `PaperProofTasks.job_fc8ffc53_e4b8_4c27_8492_36c0fda11861.Statlib.Imported.Unbiased_estimation_and_exact_variance_of_the_ATE` | [Result_r1_ced18bf9a3364ad79e10ebdc493ab8e1.lean:25](proof/src/ProverJobs/job_fc8ffc53_e4b8_4c27_8492_36c0fda11861/PaperProofInterfaces/Result_r1_ced18bf9a3364ad79e10ebdc493ab8e1.lean#L25) |
| Theorem 5 (asymptotic normality and conservative Wald interval) | `PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.Asymptotic_normality_of_the_ATE_estimator` | [Result_r1_f8dd20cbf8dc429f85bfd19dc4325476.lean:20](proof/src/ProverJobs/job_37b44542_f9ca_474d_9e69_46bf1ff752ba/PaperProofInterfaces/Result_r1_f8dd20cbf8dc429f85bfd19dc4325476.lean#L20) |
| Theorem 6 (simultaneous confidence-region inversion for the ATE) | `PaperProofTasks.job_73f43576_6839_4265_8acd_27595866d8c8.Statlib.Imported.Simultaneous_confidence_region_inversion_for_the_ATE` | [Result_r1_dfbba4ff563345e2a7469b4a1387afd4.lean:20](proof/src/ProverJobs/job_73f43576_6839_4265_8acd_27595866d8c8/PaperProofInterfaces/Result_r1_dfbba4ff563345e2a7469b4a1387afd4.lean#L20) |
| Theorem S1 (worst-case identified-set width) | `PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Statlib.Imported.Worst_case_identified_set_width` | [Result_r1_7bdecd85536046d3b43e26eed0a87b7b.lean:17](proof/src/ProverJobs/job_4f45153e_ad9c_406b_b04c_192af0c12dcc/PaperProofInterfaces/Result_r1_7bdecd85536046d3b43e26eed0a87b7b.lean#L17) |
| Proposition S1 (SDP strong duality) | `PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported.Dual_representations` | [Result_r1_c6743932a68b48c886fda90610603ec7.lean:22](proof/src/ProverJobs/job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04/PaperProofInterfaces/Result_r1_c6743932a68b48c886fda90610603ec7.lean#L22) |
| Proposition S4 (Bonferroni simultaneous confidence region) | `PaperProofTasks.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.Statlib.Imported.Bonferroni_simultaneous_confidence_region_2` | [Result_r2_5f1a36bb636d4e088cfaba56b687fc23.lean:23](proof/src/ProverJobs/job_89d1a393_c089_421e_8620_5dd57d2c3fe0/PaperProofInterfaces/Result_r2_5f1a36bb636d4e088cfaba56b687fc23.lean#L23) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Proposition 2 (Pointwise identification) | `PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported.paper_3f9958a560764a4d9e6b23ad90f922ac` | [Result_r1_fd239805228d4509a1ddd77ffe47ef4d.lean:21](proof/src/ProverJobs/job_577d4d6e_0c65_48f7_852e_66550ba78e91/PaperProofInterfaces/Result_r1_fd239805228d4509a1ddd77ffe47ef4d.lean#L21) |
| Theorem 2 (Sharp identified set) | `PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.paper_415da7dee9f34bf39a3b1b19ce2fda42` | [Result_r1_89302deffe08485280b9b9636054589c.lean:21](proof/src/ProverJobs/job_18b83ee3_b397_4bef_a1ed_f9fbd664641d/PaperProofInterfaces/Result_r1_89302deffe08485280b9b9636054589c.lean#L21) |
| Theorem S2 (Exact variance of general linear contrasts) | `PaperProofTasks.job_paper_f30625881c024928a08967f7f974f404.Statlib.Imported.paper_f30625881c024928a08967f7f974f404` | [Result_r1_1fd3701ab6744e70b10e6682b9011b5b.lean:22](proof/src/ProverJobs/job_fc8ffc53_e4b8_4c27_8492_36c0fda11861/PaperProofInterfaces/Result_r1_1fd3701ab6744e70b10e6682b9011b5b.lean#L22) |
| Proposition S3 (Arm sample variance and conservative Neyman variance) | `PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported.paper_a86c91bf9e9545858ac01f1b80db5a74` | [Result_r1_7dcf3c5cbd094a3aba2193441ad785bd.lean:23](proof/src/ProverJobs/job_fc8ffc53_e4b8_4c27_8492_36c0fda11861/PaperProofInterfaces/Result_r1_7dcf3c5cbd094a3aba2193441ad785bd.lean#L23) |
| Proposition S2 (Unbiasedness of arm and contrast means) | `PaperProofTasks.job_paper_05ea1362cdbd42718ac73b0f540aa8e0.Statlib.Imported.paper_05ea1362cdbd42718ac73b0f540aa8e0` | [Result_r1_db9d5b6fc9234e439ac014944dda5cf6.lean:22](proof/src/ProverJobs/job_fc8ffc53_e4b8_4c27_8492_36c0fda11861/PaperProofInterfaces/Result_r1_db9d5b6fc9234e439ac014944dda5cf6.lean#L22) |
| Theorem S3 (Asymptotic normality) | `PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.paper_6ad28b33e2714e509841429aaca21660` | [Result_r2_d1864c717193404e844d08f16ec465f9.lean:19](proof/src/ProverJobs/job_37b44542_f9ca_474d_9e69_46bf1ff752ba/PaperProofInterfaces/Result_r2_d1864c717193404e844d08f16ec465f9.lean#L19) |
| Theorem 2 (Sharp identified set, confidence-inversion task group) | `PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49.Statlib.Imported.paper_2644e03e3d494fbd91d13f36e229fc49` | [Result_r1_d0cee54a2cfc4c5f8064d3384dd09a50.lean:17](proof/src/ProverJobs/job_73f43576_6839_4265_8acd_27595866d8c8/PaperProofInterfaces/Result_r1_d0cee54a2cfc4c5f8064d3384dd09a50.lean#L17) |
| Theorem S2 (Exact variance, Bonferroni task group) | `PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Statlib.Imported.paper_b4cb5f86864541ea9f6f90c14f79621e` | [Result_r1_11107132dfd947cbadfd8a62cc3ef97d.lean:19](proof/src/ProverJobs/job_89d1a393_c089_421e_8620_5dd57d2c3fe0/PaperProofInterfaces/Result_r1_11107132dfd947cbadfd8a62cc3ef97d.lean#L19) |
| Theorem S3 (Asymptotic normality, Bonferroni task group) | `PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported.paper_595886d3665f44b1b2a9beba071ca29f` | [Result_r1_298785b5ca7f4ad9b5b84a430f93204d.lean:21](proof/src/ProverJobs/job_89d1a393_c089_421e_8620_5dd57d2c3fe0/PaperProofInterfaces/Result_r1_298785b5ca7f4ad9b5b84a430f93204d.lean#L21) |
| Proposition S3 (Arm sample variance, Bonferroni task group) | `PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116.Statlib.Imported.paper_8134fe64ce9945b48037b4910070d116` | [Result_r1_56af5c82664e4105836192f09cfab43a.lean:21](proof/src/ProverJobs/job_89d1a393_c089_421e_8620_5dd57d2c3fe0/PaperProofInterfaces/Result_r1_56af5c82664e4105836192f09cfab43a.lean#L21) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorems. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.ext_complete_randomization_central_limit_theorem_li_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:66](proof/src/ProverJobs/job_paper_6ad28b33e2714e509841429aaca21660/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L66) |
| `PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.ext_slater_s_theorem_for_semidefinite_programs_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:26](proof/src/ProverJobs/job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L26) |
| `PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.ext_complete_randomization_central_limit_theorem_li_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:48](proof/src/ProverJobs/job_paper_595886d3665f44b1b2a9beba071ca29f/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L48) |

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
