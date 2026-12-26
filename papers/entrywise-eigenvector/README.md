# Entrywise eigenvector analysis of random matrices — Theorem 2.1

Emmanuel Abbe, Jianqing Fan, Kaizheng Wang, and Yiqiao Zhong (2020). [*Entrywise eigenvector analysis of random matrices with low expected rank*](https://doi.org/10.1214/19-AOS1854). *The Annals of Statistics, 48(3), 1452-1474*. Archived preprint: [arXiv:1709.09565](https://arxiv.org/abs/1709.09565).

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 36 |
| Physical Lean lines | 6,631 |
| Passed / selected tasks (main + supporting) | 3/3 (1+2) |
| Used external references (main result) | 0 |
| Cached Statlib modules | 330 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 2.1 | `PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem_2_1` | [Result_r1_7d09d5f44a474c099eab078cb1f697d7.lean:23](proof/src/ProverJobs/job_6d1e021e_99e6_4e64_8aa2_8d507228ced6/PaperProofInterfaces/Result_r1_7d09d5f44a474c099eab078cb1f697d7.lean#L23) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Lemma 2 | `PaperProofTasks.job_paper_158000960e604483908feb67dc2053ab.Statlib.Imported.paper_158000960e604483908feb67dc2053ab` | [Result_r1_0ce83b5d8e4d4ec79963ec6ebf6beaea.lean:21](proof/src/ProverJobs/job_6d1e021e_99e6_4e64_8aa2_8d507228ced6/PaperProofInterfaces/Result_r1_0ce83b5d8e4d4ec79963ec6ebf6beaea.lean#L21) |
| Lemma 3 | `PaperProofTasks.job_paper_2b4fb1b5708642ac9acba8b66ac88e15.Statlib.Imported.paper_2b4fb1b5708642ac9acba8b66ac88e15` | [Result_r1_fa01cdecab1f407191d92b3df4f99c55.lean:22](proof/src/ProverJobs/job_6d1e021e_99e6_4e64_8aa2_8d507228ced6/PaperProofInterfaces/Result_r1_fa01cdecab1f407191d92b3df4f99c55.lean#L22) |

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
