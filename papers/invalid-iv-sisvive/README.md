# Instrumental variables estimation with invalid instruments (sisVIVE) — Theorem 2

Hyunseung Kang, Anru Zhang, T. Tony Cai, and Dylan S. Small (2016). [*Instrumental Variables Estimation With Some Invalid Instruments and its Application to Mendelian Randomization*](https://doi.org/10.1080/01621459.2014.994705). *Journal of the American Statistical Association, 111(513), 132-144*. Archived preprint: [arXiv:1401.5755v3](https://arxiv.org/abs/1401.5755v3).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 21 |
| Physical Lean lines | 2,167 |
| Passed / selected tasks (main + supporting) | 3/3 (1+2) |
| Used external references (main result) | 1 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2 | `PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Statlib.Imported.Theorem_2` | [Result_r1_b8130bbcc6364061a760eeda21274ae9.lean:19](proof/src/ProverJobs/job_16eda4be_78ce_4d74_9cb2_5e36fc046be7/PaperProofInterfaces/Result_r1_b8130bbcc6364061a760eeda21274ae9.lean#L19) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma 1 | `PaperProofTasks.job_paper_5cbd69039d64412b8466e306f4f74ff6.Statlib.Imported.paper_5cbd69039d64412b8466e306f4f74ff6` | [Result_r1_1b7f16b6242848a1a43e95f41951e424.lean:17](proof/src/ProverJobs/job_16eda4be_78ce_4d74_9cb2_5e36fc046be7/PaperProofInterfaces/Result_r1_1b7f16b6242848a1a43e95f41951e424.lean#L17) |
| Theorem 3 (Fast two-step numerical algorithm) | `PaperProofTasks.job_paper_422a0935dab441029212cab68102f3ff.Statlib.Imported.paper_422a0935dab441029212cab68102f3ff` | [Result_r1_493d4376fff043ac9c43054b41c61248.lean:18](proof/src/ProverJobs/job_16eda4be_78ce_4d74_9cb2_5e36fc046be7/PaperProofInterfaces/Result_r1_493d4376fff043ac9c43054b41c61248.lean#L18) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.ext_lemma_5_1_of_cai_and_zhang_2013_db4d645b` | [Node_db4d645b77957b8d955d.lean:22](proof/src/ProverJobs/job_16eda4be_78ce_4d74_9cb2_5e36fc046be7/ExternalNodes/Node_db4d645b77957b8d955d.lean#L22) |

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
