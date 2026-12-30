# Localized conformal prediction — Theorem 2.1

Leying Guan (2023). [*Localized conformal prediction: a generalized inference framework for conformal prediction*](https://doi.org/10.1093/biomet/asac040). *Biometrika, 110(1), 33–50*. Archived preprint: [arXiv:2106.08460v2](https://arxiv.org/abs/2106.08460v2).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 14 |
| Physical Lean lines | 984 |
| Passed / selected tasks (main + supporting) | 2/2 (1+1) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2.1 | `PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Statlib.Imported.Theorem_2_1` | [Result_r1_744d28b3f80c4a20b9bc2e6a2190cedd.lean:20](proof/src/ProverJobs/job_e15ec255_7752_4c5f_a4bd_5d4db7874b27/PaperProofInterfaces/Result_r1_744d28b3f80c4a20b9bc2e6a2190cedd.lean#L20) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma A.1 | `PaperProofTasks.job_paper_32b118b64eef422e8d4461aec6a4f567.Statlib.Imported.paper_32b118b64eef422e8d4461aec6a4f567` | [Result_r1_20bd081e844e47338103fa0b06d499a0.lean:18](proof/src/ProverJobs/job_e15ec255_7752_4c5f_a4bd_5d4db7874b27/PaperProofInterfaces/Result_r1_20bd081e844e47338103fa0b06d499a0.lean#L18) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

No external citation axioms are used by the main theorem.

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
