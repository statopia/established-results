# Ridge regression and classification — Theorem 2.1

Edgar Dobriban and Stefan Wager (2018). [*High-dimensional asymptotics of prediction: Ridge regression and classification*](https://doi.org/10.1214/17-AOS1549). *The Annals of Statistics, 46(1), 247-279*. Archived preprint: [arXiv:1507.03003](https://arxiv.org/abs/1507.03003).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 21 |
| Physical Lean lines | 5,699 |
| Passed / selected tasks (main + supporting) | 1/1 (1+0) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 330 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2.1 | `PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported.Theorem_2_1` | [Result_r1_ce8d58940dde4bb1ae5d5aea9afc4ab4.lean:18](proof/src/ProverJobs/job_0c592e56_9f9e_42f9_a629_b90a2424207b/PaperProofInterfaces/Result_r1_ce8d58940dde4bb1ae5d5aea9afc4ab4.lean#L18) |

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
