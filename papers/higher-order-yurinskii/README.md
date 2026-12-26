# Higher-order Yurinskii coupling — Theorem 2.2

Matias D. Cattaneo, Ricardo P. Masini, and William G. Underwood (2026). [*Higher-order Yurinskii coupling*](https://arxiv.org/abs/2611.41795v1). arXiv:2611.41795v1.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 29 |
| Physical Lean lines | 6,334 |
| Passed / selected tasks (main + supporting) | 2/2 (1+1) |
| Used external references (main result) | 2 |
| Cached Statlib modules | 68 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2.2 | `PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Statlib.Imported.Theorem_2_2` | [Result_r1_95e56d5833c8444cac2a7db97ac4d785.lean:21](proof/src/ProverJobs/job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83/PaperProofInterfaces/Result_r1_95e56d5833c8444cac2a7db97ac4d785.lean#L21) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma F.2 (Higher-order Lindeberg interpolation) | `PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported.paper_8667a531399f48ca9eb1f4447c47faff` | [Result_r1_dfafe82f5e814559b16c656b5fa3185c.lean:20](proof/src/ProverJobs/job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83/PaperProofInterfaces/Result_r1_dfafe82f5e814559b16c656b5fa3185c.lean#L20) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.ext_strassen_s_theorem_pollard_2002_section_10_3_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:19](proof/src/ProverJobs/job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L19) |
| `PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.ext_hermite_orthogonality_samworth_and_shah_2026_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:15](proof/src/ProverJobs/job_paper_8667a531399f48ca9eb1f4447c47faff/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L15) |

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
