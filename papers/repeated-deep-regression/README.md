# Deep Regression for Repeated Measurements — Theorem 1

Shunxing Yan, Fang Yao and Hang Zhou (2025). [Deep Regression for Repeated Measurements](https://doi.org/10.1080/01621459.2025.2458344). *Journal of the American Statistical Association, 120(552), 2461–2472*. Related preprint: [arXiv:2302.13908v2](https://arxiv.org/abs/2302.13908v2). The supplied revised manuscript numbers this result Theorem 1 (`thm:thm1`); the published paper numbers it Theorem 2.1. Supporting results use the revised supplement's Lemmas S.1 and S.2 (`lem:lema1`, `lem:lema2`).

The main theorem bounds expected integrated squared prediction error by a positive universal constant times the approximation error, `(b1^2+b2^2)/n`, and `(rstar+1/(n*m)) * (b1^2+b2^2*log(n)^2+b3^2*log(n*m)^2)`.

The selected formulation assumes positive `b1` and `rstar`, nonnegative noise/process scales `b2,b3`, centered independent measurement errors, independent design samples and subject processes, and exponential moments bounded by **2**. Zero scales explicitly require almost-surely zero corresponding variables. It uses the finite-subclass expected-supremum convention for the localized Rademacher fixed point. The approximation error is retained without requiring the regression function to belong to the candidate class.

The formalization makes additional regularity explicit: bounded measurable class members; a **countable pointwise-dense subclass** in the main theorem and both supporting tasks; the displayed integrability assumptions; jointly measurable fitted functions; and, in the main repeated-measurements model, measurable process slices relative to the process-block sigma-algebra and orthogonality `E[phi(X_ij) U_i(X_ij)] = 0` for bounded measurable `phi`. The finite-subclass convention in the input text alone does not supply the countable-density condition. These Lean contracts specify the scope of the archived result.

Lemma S.1 controls the population/empirical squared-error deviation; its normalized squared-loss process satisfies the countable sequential-separability premise by bounded dominated convergence. Lemma S.2 controls the truncated measurement-error correlation. Talagrand interfaces are restricted to countable index classes or explicitly countably approximable processes; finite-class calls supply these premises directly.

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 115 |
| Physical Lean lines | 32,670 |
| Passed / tasks (main + supporting) | 3/3 (1+2) |
| Used external citation interfaces (main result) | 3 |
| Cached Statlib modules | 8 |

[Revised manuscript](input/main.tex) · [Revised supplement](input/supp.tex) · [Main theorem input specification](input/theorems.yaml) · [Supporting input statements](input/supporting/) · [Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem and supporting entries

Each result's `Main.lean` contains its proved declaration. Import-only interface modules preserve the module paths used by supporting proofs.

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 (revised manuscript; journal Theorem 2.1) | `PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported.Theorem_1_thm_thm1_Deep_Regression_for_Repeated_Measurements` | [Main.lean:23](proof/src/ProverJobs/e2e_r6_drep1_20261207/Main.lean#L23) |
| Lemma S.1 (lem:lema1) | `PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported.paper_01c6a64047f34ddc8571c7c136ef6dab` | [Main.lean:24](proof/src/ProverJobs/job_paper_01c6a64047f34ddc8571c7c136ef6dab/Main.lean#L24) |
| Lemma S.2 (lem:lema2) | `PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported.paper_f9594dd6298f4f5f80ad99dbefb1ae52` | [Main.lean:26](proof/src/ProverJobs/job_paper_f9594dd6298f4f5f80ad99dbefb1ae52/Main.lean#L26) |

## External references and use locations

The main theorem uses 3 distinct citation axiom declarations, representing one bibliographic result: Massart, *About the constants in Talagrand's concentration inequalities for empirical processes* (2000), Theorem 4 ([DOI](https://doi.org/10.1214/aop/1019160263)). Repeated interfaces in different task namespaces count separately, following the collection's axiom-dependency convention. These remain explicit external assumptions.

| Reference | Axiom declaration | Proof use location |
| --- | --- | --- |
| Massart (2000), Theorem 4: Talagrand concentration | [ext_model_4](proof/src/ProverJobs/e2e_r6_drep1_20261207/ExternalNodes/Node_103826e30030eda123b2.lean#L44) | [Node_117693495_24596a49_4ec6c798.lean:526](proof/src/ProverJobs/e2e_r6_drep1_20261207/ProvedNodes/Node_117693495_24596a49_4ec6c798.lean#L526) |
| Massart (2000), Theorem 4: Talagrand concentration | [ExternalRevision_c4dc75bc954da59b692294af14480d897fd899669225620c9ca307a80cdcacba.citation](proof/src/ProverJobs/job_paper_01c6a64047f34ddc8571c7c136ef6dab/ExternalNodes/Node_b2cc1bfc444053ead1cb.lean#L29) | [Main.lean:468](proof/src/ProverJobs/job_paper_01c6a64047f34ddc8571c7c136ef6dab/Main.lean#L468) |
| Massart (2000), Theorem 4: Talagrand concentration | [ext_model_2](proof/src/ProverJobs/job_paper_f9594dd6298f4f5f80ad99dbefb1ae52/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L44) | [Node_568977205_9904abdd_4f06005a.lean:823](proof/src/ProverJobs/job_paper_f9594dd6298f4f5f80ad99dbefb1ae52/ProvedNodes/Node_568977205_9904abdd_4f06005a.lean#L823) |

Verification compiles the complete retained source import closure with the pinned public Lean/Mathlib dependencies and supplied Statlib caches, and inspects every selected theorem's recursive axiom dependencies. The internal Statlib library is supplied only as required `.olean` caches for verification, without its source tree.

## License and permitted use

The original Lean formalization contributions in [proof/src/](proof/src/) are [MIT-licensed](../../LICENSES/MIT.txt), including commercial reuse subject to the MIT notice requirements. Imported dependencies are separately licensed.

The supplied Statlib `.olean` library caches are separate from the paper inputs and proof-source grant. They are limited to noncommercial reproduction and verification of this archive: no commercial use, extraction for other projects, or reverse engineering to recover or reconstruct library content, subject to independent upstream rights and applicable law. See the [cache license](../../LICENSES/CACHE-VERIFICATION.txt). Source reuse does not authorize commercial use of Statlib.

The cited paper and input materials retain their original rights; this repository does not grant permission to commercially exploit or relicense them. See [license scope and upstream notices](../../LICENSE).
