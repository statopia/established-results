# Quantum potential outcomes: identification and inference — Theorems 3, 5, S1, Corollary 1, and Proposition S1

Guoyu Zhang, Zhenhua Lin, and Fang Yao (2026). [*Quantum Potential Outcomes: Identification and Inference*](https://arxiv.org/abs/2612.44935v1). arXiv:2612.44935v1.

Retained input materials: [main.pdf](input/main.pdf) (official arXiv v1 PDF, 33 pages).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 72 |
| Physical Lean lines | 11,489 |
| Passed / selected tasks (main + supporting) | 8/8 (5+3) |
| Used external references (main results) | 2 |
| Cached Statlib modules | 125 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorems

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 5 (asymptotic normality and conservative Wald interval) | `PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.Asymptotic_normality_of_the_ATE_estimator` | [Result_r1_f8dd20cbf8dc429f85bfd19dc4325476.lean:20](proof/src/ProverJobs/job_37b44542_f9ca_474d_9e69_46bf1ff752ba/PaperProofInterfaces/Result_r1_f8dd20cbf8dc429f85bfd19dc4325476.lean#L20) |
| Theorem 3 (interior point identification) | `PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported.thm_interior` | [Result_r1_b59a8eb117b24b6ea1785d9b6ef1c430.lean:22](proof/src/ProverJobs/job_577d4d6e_0c65_48f7_852e_66550ba78e91/PaperProofInterfaces/Result_r1_b59a8eb117b24b6ea1785d9b6ef1c430.lean#L22) |
| Corollary 1 (sharp identified set for the ATE) | `PaperProofTasks.job_18b83ee3_b397_4bef_a1ed_f9fbd664641d.Statlib.Imported.Sharp_identified_set_for_the_ATE` | [Result_r1_1436193f311e47ff91a5a4325014198a.lean:22](proof/src/ProverJobs/job_18b83ee3_b397_4bef_a1ed_f9fbd664641d/PaperProofInterfaces/Result_r1_1436193f311e47ff91a5a4325014198a.lean#L22) |
| Theorem S1 (worst-case identified-set width) | `PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Statlib.Imported.Worst_case_identified_set_width` | [Result_r1_7bdecd85536046d3b43e26eed0a87b7b.lean:17](proof/src/ProverJobs/job_4f45153e_ad9c_406b_b04c_192af0c12dcc/PaperProofInterfaces/Result_r1_7bdecd85536046d3b43e26eed0a87b7b.lean#L17) |
| Proposition S1 (SDP strong duality) | `PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.Statlib.Imported.Dual_representations` | [Result_r1_c6743932a68b48c886fda90610603ec7.lean:22](proof/src/ProverJobs/job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04/PaperProofInterfaces/Result_r1_c6743932a68b48c886fda90610603ec7.lean#L22) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Theorem S3 (Asymptotic normality) | `PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.paper_6ad28b33e2714e509841429aaca21660` | [Result_r2_d1864c717193404e844d08f16ec465f9.lean:19](proof/src/ProverJobs/job_37b44542_f9ca_474d_9e69_46bf1ff752ba/PaperProofInterfaces/Result_r2_d1864c717193404e844d08f16ec465f9.lean#L19) |
| Proposition 2 (Pointwise identification) | `PaperProofTasks.job_paper_3f9958a560764a4d9e6b23ad90f922ac.Statlib.Imported.paper_3f9958a560764a4d9e6b23ad90f922ac` | [Result_r1_fd239805228d4509a1ddd77ffe47ef4d.lean:21](proof/src/ProverJobs/job_577d4d6e_0c65_48f7_852e_66550ba78e91/PaperProofInterfaces/Result_r1_fd239805228d4509a1ddd77ffe47ef4d.lean#L21) |
| Theorem 2 (Sharp identified set) | `PaperProofTasks.job_paper_415da7dee9f34bf39a3b1b19ce2fda42.Statlib.Imported.paper_415da7dee9f34bf39a3b1b19ce2fda42` | [Result_r1_89302deffe08485280b9b9636054589c.lean:21](proof/src/ProverJobs/job_18b83ee3_b397_4bef_a1ed_f9fbd664641d/PaperProofInterfaces/Result_r1_89302deffe08485280b9b9636054589c.lean#L21) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorems. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.ext_complete_randomization_central_limit_theorem_li_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:66](proof/src/ProverJobs/job_paper_6ad28b33e2714e509841429aaca21660/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L66) |
| `PaperProofTasks.job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04.ext_slater_s_theorem_for_semidefinite_programs_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:26](proof/src/ProverJobs/job_b7cf22d8_e7c6_40b9_a113_996d3ff76c04/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L26) |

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
