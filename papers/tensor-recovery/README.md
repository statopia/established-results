# Tensor recovery — Theorems 1 and 2

Zhixin Huang, Ziyuan Chen, Fang Yao and Ying Yang (2026). [*Tensor Recovery with Heterogeneous Mode Structures*](https://arxiv.org/abs/2611.30435v1). arXiv:2611.30435v1.

The selected results concern the population-quadratic tensor estimator with low-rank, group-sparse, graph-Laplacian and autoregressive penalties. Write `Δ = M̃ − M*`, let `μ > 0` be the population-curvature constant, and put `η = ξ + 2Ψ`. Theorem 1 proves the two simultaneous Frobenius oracle bounds

```math
\|\Delta\|_F\leq\min\left\{
\frac{\eta+\sqrt{\eta^2+4\mu Q(M^*)}}{4\mu},
\frac{\xi}{2\mu}+\sqrt{\frac{\xi^2}{4\mu^2}+\frac{2R(M^*)+Q(M^*)}{\mu}}
\right\},
```

and the quadratic structural-error bound

```math
Q(\Delta)\leq Q(M^*)+\frac{\eta^2}{8\mu}.
```

Theorem 2 applies these inequalities simultaneously with probability at least `1 − 2 exp(−t)`, for `t ≥ 1`, using the statistical tuning parameters. As in the public theorem, the score radii are assumed to satisfy the common-event probability bound in equation (4.4). The two concentration results below are separately checked supporting targets; their entry declarations are not used by the selected Theorem 2 proof.

The Lean statements make measurability, square-integrability of the design, integrability of the population score terms, positive curvature, minimization and structural penalty conditions explicit. Mode unfoldings are represented by Frobenius-compatible linear equivalences in a `TensorFrame`; the concentration instance additionally uses a `SourceTensorFrame` with the product-of-mode-dimensions identity. The deterministic interface retains empty structural families, including the case with neither a low-rank nor a sparse penalty.

The retained [main paper](input/main.pdf) is the official 35-page arXiv v1 PDF. Theorem 1 starts on page 16, with its displayed conclusions on page 17; Theorem 2 is on page 19. The [theorem locator](input/theorems.yaml) records the selected statements and supporting labels. The public main PDF refers to supplementary results without including their full statements or proofs.

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 102 |
| Physical Lean lines | 20,157 |
| Passed / selected tasks (main + supporting) | 5/5 (2+3) |
| Used external references (main results) | 0 |
| Used external references (all selected targets) | 1 |
| Cached Statlib modules | 307 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorems

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1: deterministic oracle inequalities | `Statlib.Imported.heterogeneous_deterministic_bound` | [Main.lean:12](proof/src/ProverJobs/paper_fresh_20261107t172547669297z_tensor_heterogeneous/Main.lean#L12) |
| Theorem 2: recovery for score radii satisfying (4.4) | `PaperProofTasks.paper_fresh_20261108t030912895486z_tensor_theorem2.Statlib.Imported.Theorem_2_thm_independent_trace_recovery_statistical_recovery_under_independent_trace_regression` | [Main.lean:18](proof/src/ProverJobs/paper_fresh_20261108t030912895486z_tensor_theorem2/Main.lean#L18) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Independent-score concentration (Proposition S.1) | `PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported.paper_fa341fb857e343928db836ec50a55c46` | [Main.lean:53](proof/src/ProverJobs/job_paper_fa341fb857e343928db836ec50a55c46/Main.lean#L53) |
| Deterministic-bound interface for Theorem 2 | `PaperProofTasks.job_paper_536ca7b617ad43d59d0980b8aab5669b.Statlib.Imported.paper_536ca7b617ad43d59d0980b8aab5669b` | [Main.lean:16](proof/src/ProverJobs/job_paper_536ca7b617ad43d59d0980b8aab5669b/Main.lean#L16) |
| Weighted Orlicz-Bernstein lemma | `PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.paper_4c6ff5aa99574cfb8a4a99693cfbc6c8` | [Main.lean:22](proof/src/ProverJobs/job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8/Main.lean#L22) |

The deterministic-bound supporting instance connects Theorem 2 to the retained Theorem 1 proof. The other two supporting entries establish the score-concentration and weighted Orlicz-Bernstein results under their stated conditions. Internal helper modules, including the concentration task's single-goal module, are included in source statistics rather than counted as additional selected tasks. Task counts describe selected task instances: the deterministic-bound interface is a supporting instance of Theorem 1, not a third main theorem.

## Proof structure and use locations

| Consumer | Result used | Use location |
| --- | --- | --- |
| Theorem 2 | Deterministic-bound supporting instance | [Recovery on the score event](proof/src/ProverJobs/paper_fresh_20261108t030912895486z_tensor_theorem2/ProvedNodes/Node_3615329251_5882032b_5d7ac0c7.lean#L111) |
| Deterministic-bound supporting instance | Theorem 1 | [Deterministic bridge](proof/src/ProverJobs/job_paper_536ca7b617ad43d59d0980b8aab5669b/Main.lean#L65) |
| Independent-score concentration | Weighted Orlicz-Bernstein result | [Single-goal concentration proof](proof/src/ProverJobs/job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7/Main.lean#L84) |

Theorem 2 proves that the score event is contained in the simultaneous recovery event and transfers its assumed probability lower bound by monotonicity. The separately selected concentration proof controls score norms with explicit radii; it is retained as an independent result rather than claimed as an invoked premise of Theorem 2.

## External reference used and use location

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem(s). Neither main theorem uses a nonstandard citation axiom. Across all five selected targets, the concentration and weighted Bernstein results use one retained external interface:

| Reference | Declaration and source | Direct use |
| --- | --- | --- |
| Tropp (2012), derived single-summand Orlicz–Bernstein θ-form | `PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ext_model_2` — [citation:33](proof/src/ProverJobs/job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L33) | [Weighted Bernstein proof:68](proof/src/ProverJobs/job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8/Main.lean#L68) |

Joel A. Tropp (2012). [*User-Friendly Tail Bounds for Sums of Random Matrices*](https://doi.org/10.1007/s10208-011-9099-z). *Foundations of Computational Mathematics, 12, 389–434*, Theorem 6.2 and its matrix-MGF proof (Lemma 6.8). [Author's preprint](https://tropp.caltech.edu/papers/Tro11-User-Friendly-preprint.pdf).

The retained external interface is a derived Orlicz–Bernstein θ-form. For each symmetric summand `X_i`, it requires both `‖E[X_i²]‖op ≤ σ² c_i²` and `‖‖X_i‖op‖ψ₁ ≤ K |c_i|`. Its logarithmic factor uses the single-summand ratio `K/σ`; the sum scale `σ ‖c‖₂` appears only in the variance term. The consumer proves these individual bounds from the original assumptions using singleton dilation instances, then chooses θ to obtain the weighted bound. The single-summand Orlicz-to-moment interpolation and its reduction to Tropp's matrix-MGF argument remain part of this explicit external citation assumption, rather than a separately formalized proof or a verbatim statement of Theorem 6.2. It is not a dependency of either main result.

## Verification

From `proof/`:

```sh
lake update
lake exe cache get
python3 verify.py
```

Verification compiles all retained source modules against pinned Lean/Mathlib dependencies and the checked Statlib `.olean` cache, then checks the five targets against their per-target external-axiom allowlists. The full internal Statlib source tree is not included in the dependency cache.

## License and permitted use

Original Lean formalization contributions in [proof/src/](proof/src/) are [MIT-licensed](../../LICENSES/MIT.txt), including commercial reuse subject to the notice requirements. Imported dependencies are separately licensed.

The supplied Statlib `.olean` library caches are separate from the paper inputs and proof-source grant. They are limited to noncommercial reproduction and verification of this archive: no commercial use, extraction for other projects, or reverse engineering to recover or reconstruct library content, subject to independent upstream rights and applicable law. See the [cache license](../../LICENSES/CACHE-VERIFICATION.txt). Source reuse does not authorize commercial use of Statlib.

The paper and input PDF retain their [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) license; they are excluded from the proof-source MIT grant. See [license scope and upstream notices](../../LICENSE).
