# Inference in high-dimensional linear mediation models — Theorem 3.1

Samriddha Lahiry, Rajarshi Mukherjee, and Pragya Sur (2026). [*Inference in High-Dimensional Linear Mediation Models*](https://arxiv.org/abs/2611.25864v2). arXiv:2611.25864v2.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 42 |
| Physical Lean lines | 8,950 |
| Passed / selected tasks (main + supporting) | 3/3 (1+2) |
| Used external references (main result) | 3 |
| Cached Statlib modules | 346 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 3.1 | `PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Theorem_3_1` | [Result_r1_70129849cac14050a96fbaed1c001a8a.lean:24](proof/src/ProverJobs/job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7/PaperProofInterfaces/Result_r1_70129849cac14050a96fbaed1c001a8a.lean#L24) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma D.2 | `PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.Statlib.Imported.paper_7e4fa6bee9994a13855d532e82307589` | [Result_r1_0a176a0951f64b4086c2427149602915.lean:20](proof/src/ProverJobs/job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7/PaperProofInterfaces/Result_r1_0a176a0951f64b4086c2427149602915.lean#L20) |
| Lemma D.5 | `PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.paper_a4a7bcc5340e4e499c8f263cf64a53f0` | [Result_r1_898e0d23e4cc4b11a8c425878fb9ef6f.lean:24](proof/src/ProverJobs/job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7/PaperProofInterfaces/Result_r1_898e0d23e4cc4b11a8c425878fb9ef6f.lean#L24) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ext_lemma_d_1_adapting_bai_and_silverstein_spectral_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:43](proof/src/ProverJobs/job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L43) |
| `PaperProofTasks.job_paper_7e4fa6bee9994a13855d532e82307589.ext_yin_and_zhou_theorem_2_3_gaussian_identity_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:56](proof/src/ProverJobs/job_paper_7e4fa6bee9994a13855d532e82307589/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L56) |
| `PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.ext_marcenko_pastur_theorem_gaussian_sample_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:43](proof/src/ProverJobs/job_paper_a4a7bcc5340e4e499c8f263cf64a53f0/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L43) |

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
