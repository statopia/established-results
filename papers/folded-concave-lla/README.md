# Strong oracle optimality of folded concave penalized estimation — Theorem 1

Jianqing Fan, Lingzhou Xue, and Hui Zou (2014). [*Strong oracle optimality of folded concave penalized estimation*](https://doi.org/10.1214/13-AOS1198). *The Annals of Statistics, 42(3), 819-849*. Archived preprint: [arXiv:1210.5992v1](https://arxiv.org/abs/1210.5992v1).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 5 |
| Physical Lean lines | 298 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 0 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `PaperProofTasks.job_6a88d4c8_2d62_4595_a910_f8ac740be703.Statlib.Imported.Theorem_1` | [Result_r1_876d97549c784ec88f674269c14aa10d.lean:18](proof/src/ProverJobs/job_6a88d4c8_2d62_4595_a910_f8ac740be703/PaperProofInterfaces/Result_r1_876d97549c784ec88f674269c14aa10d.lean#L18) |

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
