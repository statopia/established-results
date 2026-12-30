# A useful variant of the Davis-Kahan theorem for statisticians — Theorem 2

Yi Yu, Tengyao Wang, and Richard J. Samworth (2015). [*A useful variant of the Davis-Kahan theorem for statisticians*](https://doi.org/10.1093/biomet/asv008). *Biometrika, 102(2), 315–323*. Archived preprint: [arXiv:1405.0680v1](https://arxiv.org/abs/1405.0680v1).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 17 |
| Physical Lean lines | 1,565 |
| Passed / selected tasks (main + supporting) | 2/2 (1+1) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 9 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2 | `PaperProofTasks.job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea.Statlib.Imported.Theorem_2` | [Result_r1_3dea24cc0b1a4ad9b595e9b1fd5d219d.lean:17](proof/src/ProverJobs/job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea/PaperProofInterfaces/Result_r1_3dea24cc0b1a4ad9b595e9b1fd5d219d.lean#L17) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma 5 | `PaperProofTasks.job_paper_f960fd04eb7242c796c2f83f798bf670.Statlib.Imported.paper_f960fd04eb7242c796c2f83f798bf670` | [Result_r1_67616ce2ebb143c4b02ad1c8249668eb.lean:17](proof/src/ProverJobs/job_f6f86ad3_60c3_493c_8c07_7dcb3a8646ea/PaperProofInterfaces/Result_r1_67616ce2ebb143c4b02ad1c8249668eb.lean#L17) |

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
