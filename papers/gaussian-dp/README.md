# Gaussian Differential Privacy — Theorem 3.5

Jinshuo Dong, Aaron Roth, and Weijie J. Su (2022). [*Gaussian Differential Privacy*](https://doi.org/10.1111/rssb.12454). *Journal of the Royal Statistical Society: Series B (Statistical Methodology), 84(1), 3–37*. Archived preprint: [arXiv:1905.02383v3](https://arxiv.org/abs/1905.02383v3).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 50 |
| Physical Lean lines | 13,433 |
| Passed / selected tasks (main + supporting) | 4/4 (1+3) |
| Used external references (main result) | 1 |
| Cached Statlib modules | 146 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 3.5 | `PaperProofTasks.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Statlib.Imported.Theorem_3_5` | [Result_r1_e163b6c4691740d59a40e822b52b6c48.lean:21](proof/src/ProverJobs/job_df7d0595_850e_461d_b7d9_5d4a1ca583e8/PaperProofInterfaces/Result_r1_e163b6c4691740d59a40e822b52b6c48.lean#L21) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Theorem 3.4 | `PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported.paper_fb3895549f964f7a9bc1e0f0c3059920` | [Result_r1_2bab36f7fcc945378df779150de24aa8.lean:23](proof/src/ProverJobs/job_df7d0595_850e_461d_b7d9_5d4a1ca583e8/PaperProofInterfaces/Result_r1_2bab36f7fcc945378df779150de24aa8.lean#L23) |
| Proposition 2.2 | `PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e.Statlib.Imported.paper_d2aa8a9862674b06987cb55e1e55457e` | [Result_r1_4082df6be3064176beae2d62dbfa3b18.lean:18](proof/src/ProverJobs/job_df7d0595_850e_461d_b7d9_5d4a1ca583e8/PaperProofInterfaces/Result_r1_4082df6be3064176beae2d62dbfa3b18.lean#L18) |
| Appendix A, Lemma A.7 | `PaperProofTasks.job_paper_f6dbaf75542c4b518fe5cc1c627ed5b9.Statlib.Imported.paper_f6dbaf75542c4b518fe5cc1c627ed5b9` | [Result_r1_de8fb553c6f848bda93e8e3a9543999b.lean:17](proof/src/ProverJobs/job_df7d0595_850e_461d_b7d9_5d4a1ca583e8/PaperProofInterfaces/Result_r1_de8fb553c6f848bda93e8e3a9543999b.lean#L17) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ExternalRevision_eed91f06546a497083732f4e63311c80e29418f32a2f28c15d1d42ea03f12910.citation` | [Node_13360b83451cafccdc65.lean:27](proof/src/ProverJobs/job_paper_fb3895549f964f7a9bc1e0f0c3059920/ExternalNodes/Node_13360b83451cafccdc65.lean#L27) |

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
