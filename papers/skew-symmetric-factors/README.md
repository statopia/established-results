# Skew-symmetric factor models — Theorem 3.2

Anna Bykhovskaya, Tomas Espana, and Jianqing Fan (2026). [*Skew-Symmetric Factor Models*](https://arxiv.org/abs/2611.28301v1). arXiv:2611.28301v1.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 37 |
| Physical Lean lines | 7,913 |
| Passed / selected tasks (main + supporting) | 2/2 (1+1) |
| Used external references (main result) | 7 |
| Cached Statlib modules | 310 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 3.2 | `PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported.Theorem_3_2` | [Result_r1_9df77139e61d473f838646a3c365d447.lean:17](proof/src/ProverJobs/job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb/PaperProofInterfaces/Result_r1_9df77139e61d473f838646a3c365d447.lean#L17) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Proposition A.8 | `PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported.paper_890e1abc5f6f44b08ad0235c42a1ccae` | [Result_r1_122782d8907c444b8131a93df08935da.lean:18](proof/src/ProverJobs/job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb/PaperProofInterfaces/Result_r1_122782d8907c444b8131a93df08935da.lean#L18) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ext_bai_yin_largest_eigenvalue_theorem_bai_1999_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:28](proof/src/ProverJobs/job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L28) |
| `PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ext_empirical_spectral_distribution_rank_inequality_db4d645b` | [Node_db4d645b77957b8d955d.lean:16](proof/src/ProverJobs/job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb/ExternalNodes/Node_db4d645b77957b8d955d.lean#L16) |
| `PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ext_rouche_s_theorem_d7613c49` | [Node_d7613c4983579c33b2c2.lean:35](proof/src/ProverJobs/job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb/ExternalNodes/Node_d7613c4983579c33b2c2.lean#L35) |
| `PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.ext_semicircle_law_bai_and_silverstein_2010_theorem_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:30](proof/src/ProverJobs/job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L30) |
| `PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ext_bai_and_silverstein_2010_theorem_2_5_103826e3` | [Node_103826e30030eda123b2.lean:35](proof/src/ProverJobs/job_paper_890e1abc5f6f44b08ad0235c42a1ccae/ExternalNodes/Node_103826e30030eda123b2.lean#L35) |
| `PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ext_bai_and_silverstein_2010_theorem_5_2_f9016d08` | [Node_f9016d0889b0c03e9436.lean:31](proof/src/ProverJobs/job_paper_890e1abc5f6f44b08ad0235c42a1ccae/ExternalNodes/Node_f9016d0889b0c03e9436.lean#L31) |
| `PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ext_isotropic_local_semicircle_law_bloemendal_et_al_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:43](proof/src/ProverJobs/job_paper_890e1abc5f6f44b08ad0235c42a1ccae/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L43) |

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
