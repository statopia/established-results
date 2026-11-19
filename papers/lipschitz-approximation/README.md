# Lipschitz-controlled approximation — Theorem 4.1

Jiaxin Shi, Ziyuan Chen, Jian Huang and Hansheng Wang (2026). [*Optimal Deep Nonparametric Regression with Uniformly Bounded Lipschitz Constants*](https://arxiv.org/abs/2611.23979v1). arXiv:2611.23979v1.

Theorem 4.1 constructs ReLU networks that uniformly approximate Hölder functions on the unit cube, with fixed width and a split spectral norm product (SSNP) budget independent of the approximation resolution. For every positive dimension `d` and smoothness `s > d/2 + 1`, constants `C ≥ 1`, `Wapp ≥ 1` and `Gapp ≥ 1` are chosen depending only on `d,s`. For every `B₀ ≥ 0`, every function in the stated Hölder ball and every integer `D ≥ 1`, a represented network has

- exactly `ceil(C D log₂(2D))` hidden layers;
- width at most `Wapp`;
- representation-specific SSNP at most `max(1,B₀) Gapp`;
- uniform approximation error at most `C B₀ D^(−s/d)`.

The formalization uses derivatives within the closed cube and the Euclidean Hölder norm. Its network evaluation applies ReLU to the input as well as the hidden layers; on `[0,1]^d` this agrees with the paper's network because the input is nonnegative. Width includes input and output dimensions, and SSNP uses the spectral norms of admissible submatrices, including the affine output layer. The approximation theorem is the selected main result; the paper's statistical risk bounds are outside this selection.

The retained [main paper](input/main.pdf) is the official 22-page arXiv v1 PDF; Theorem 4.1 is on page 9. The [theorem locator](input/theorems.yaml) identifies the public paper, page and main statement. Supporting labels below identify mathematical proof components; the public Main PDF references appendices but does not contain those appendix proofs.

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 914 |
| Physical Lean lines | 280,059 |
| Passed / selected tasks (main + supporting) | 19/19 (1+18) |
| Used external references (main result) | 1 |
| Cached Statlib modules | 243 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 4.1 | `PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported.Theorem_4_1_thm_lnn_holder_approx` | [Main.lean:20](proof/src/ProverJobs/paper_fresh_20261111t095820039z_lipschitz41/Main.lean#L20) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Proposition 4.1: monomial approximation | `PaperProofTasks.job_paper_8fc4655fc8ae41a28436a39831a04bdb.Statlib.Imported.paper_8fc4655fc8ae41a28436a39831a04bdb` | [Main.lean:18](proof/src/ProverJobs/job_paper_8fc4655fc8ae41a28436a39831a04bdb/Main.lean#L18) |
| Proposition 4.2: order-zero component | `PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.paper_2a10a4b6c0e543228f8b96c35c324207` | [Main.lean:18](proof/src/ProverJobs/job_paper_2a10a4b6c0e543228f8b96c35c324207/Main.lean#L18) |
| Proposition 4.3: intermediate-order components | `PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.paper_65d8fbb029ad4463a86415def759b52e` | [Main.lean:18](proof/src/ProverJobs/job_paper_65d8fbb029ad4463a86415def759b52e/Main.lean#L18) |
| Proposition 4.4: high-order components | `PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported.paper_9d36a24ba0204bbdb87808c7b65712b0` | [Main.lean:21](proof/src/ProverJobs/job_paper_9d36a24ba0204bbdb87808c7b65712b0/Main.lean#L21) |
| k-fold product construction (`lem:xk`) | `PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.paper_d74d92e956af485fba4679cc0a460516` | [Main.lean:26](proof/src/ProverJobs/job_paper_d74d92e956af485fba4679cc0a460516/Main.lean#L26) |
| Network splitting operations | `PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.paper_33e631f4510547698aa6a79a62f1e3ce` | [Main.lean:18](proof/src/ProverJobs/job_paper_33e631f4510547698aa6a79a62f1e3ce/Main.lean#L18) |
| Order-zero construction: Case 2, Step 5 | `PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.paper_f367a057f4a44a01b64864a6cf587ded` | [Main.lean:19](proof/src/ProverJobs/job_paper_f367a057f4a44a01b64864a6cf587ded/Main.lean#L19) |
| Order-zero construction: two-layer max update | `PaperProofTasks.job_paper_1bc45251575e4383b5ee278a9443401b.Statlib.Imported.paper_1bc45251575e4383b5ee278a9443401b` | [Main.lean:17](proof/src/ProverJobs/job_paper_1bc45251575e4383b5ee278a9443401b/Main.lean#L17) |
| Mixed centered differences | `PaperProofTasks.job_paper_9c516593dfc847cbafcd42148254d9e9.Statlib.Imported.paper_9c516593dfc847cbafcd42148254d9e9` | [Main.lean:17](proof/src/ProverJobs/job_paper_9c516593dfc847cbafcd42148254d9e9/Main.lean#L17) |
| Cross-detail construction | `PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.paper_58ef3aa1feae41d38cce0394258399c4` | [Main.lean:19](proof/src/ProverJobs/job_paper_58ef3aa1feae41d38cce0394258399c4/Main.lean#L19) |
| Tent insertion | `PaperProofTasks.job_paper_32b330ab82eb4a2188b8b13c7f825739.Statlib.Imported.paper_32b330ab82eb4a2188b8b13c7f825739` | [Main.lean:18](proof/src/ProverJobs/job_paper_32b330ab82eb4a2188b8b13c7f825739/Main.lean#L18) |
| Multivariate one-sided reset | `PaperProofTasks.job_paper_79948d677d28410bbdf90d4dc851e7df.Statlib.Imported.paper_79948d677d28410bbdf90d4dc851e7df` | [Main.lean:21](proof/src/ProverJobs/job_paper_79948d677d28410bbdf90d4dc851e7df/Main.lean#L21) |
| Multivariate masked tent insertion | `PaperProofTasks.job_paper_843d9e07552f482ab5dff2d35640265e.Statlib.Imported.paper_843d9e07552f482ab5dff2d35640265e` | [Main.lean:22](proof/src/ProverJobs/job_paper_843d9e07552f482ab5dff2d35640265e/Main.lean#L22) |
| Multiplication (`lem:xy`) | `PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.paper_9f402fdfb62b4a96b06ca2cc3eb488cc` | [Main.lean:19](proof/src/ProverJobs/job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc/Main.lean#L19) |
| Max/min network | `PaperProofTasks.job_paper_1f269690e11e4a14bac65dd77123e07b.Statlib.Imported.paper_1f269690e11e4a14bac65dd77123e07b` | [Main.lean:18](proof/src/ProverJobs/job_paper_1f269690e11e4a14bac65dd77123e07b/Main.lean#L18) |
| Square approximation (`lem:x2`) | `PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.paper_5a2a9ed20cb24557815b594d27203e7e` | [Main.lean:18](proof/src/ProverJobs/job_paper_5a2a9ed20cb24557815b594d27203e7e/Main.lean#L18) |
| Sawtooth approximation properties | `PaperProofTasks.job_paper_6ba634bafaf74eaba7c25ea022b0c3b7.Statlib.Imported.paper_6ba634bafaf74eaba7c25ea022b0c3b7` | [Main.lean:16](proof/src/ProverJobs/job_paper_6ba634bafaf74eaba7c25ea022b0c3b7/Main.lean#L16) |
| Sawtooth interpolation identity | `PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.paper_fa835b70b2ff4a0ea67643c5379a4f0c` | [Main.lean:16](proof/src/ProverJobs/job_paper_fa835b70b2ff4a0ea67643c5379a4f0c/Main.lean#L16) |

The 18 supporting tasks are separately selected proof targets. Internal helper modules are included in file and line counts, rather than counted as additional tasks. The build lists all 19 entry declarations and checks each recursive axiom dependency set.

## Proof structure and supporting-result use

Theorem 4.1 combines a Taylor quasi-interpolation error bound with the order-zero, intermediate-order and high-order constructions (Propositions 4.2–4.4), then uses parallel summation, depth padding and scaling by the Hölder radius.

| Consumer | Supporting result | Use location |
| --- | --- | --- |
| Order-zero construction | Two-layer max-update task | [Direct theorem call](proof/src/ProverJobs/job_paper_2a10a4b6c0e543228f8b96c35c324207/ProvedNodes/Node_3846820891_2285537d_a06646ea.lean#L39) |
| Multiplication construction | Square-approximation task | [Square-network adapter](proof/src/ProverJobs/job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc/SquareBridge.lean#L11) and [construction entry](proof/src/ProverJobs/job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc/ProvedNodes/Node_2783067670_1a5aea03_ce4f0c1f.lean#L44) |
| High-order localized terms | k-fold product task | [Product-network bridge](proof/src/ProverJobs/job_paper_9d36a24ba0204bbdb87808c7b65712b0/ProvedNodes/Node_537712323_9792991f_5300c29b.lean#L49) |

The square adapter preserves network depth, layer dimensions, evaluation and SSNP while translating between the two network representations. Proposition 4.1 (monomial approximation) is retained as an independently verified corollary of the product construction. Localized terms use the product result directly to retain its output-range and exact-zero properties when multiplying local windows and coordinate factors. Selected-task totals count separately verified targets, rather than the number of supporting entry declarations called by the main theorem.

## External reference used and use location

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded. This retained citation remains an assumption.

| Reference | Declaration and source | Direct use |
| --- | --- | --- |
| Petersen–Voigtlaender, Lemma A.8: Hölder Taylor approximation | `PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.ext_model_1` — [citation:44](proof/src/ProverJobs/paper_fresh_20261111t095820039z_lipschitz41/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L44) | [Taylor remainder bridge:66](proof/src/ProverJobs/paper_fresh_20261111t095820039z_lipschitz41/ProvedNodes/Node_2456598134_3fe877b6_ba996475.lean#L66) |

Philipp Petersen and Felix Voigtlaender (2018). [*Optimal approximation of piecewise smooth functions using deep ReLU neural networks*](https://doi.org/10.1016/j.neunet.2018.08.019). *Neural Networks, 108, 296–330*, Lemma A.8. Fixed preprint: [arXiv:1709.05289v4](https://arxiv.org/abs/1709.05289v4).

The retained centered-cube lemma supplies a Taylor approximation with coefficients and error controlled uniformly over the Hölder ball. Translation to the unit cube, boundary centers and the zero-radius case are proved locally. Paper-internal supporting statements are supplied by the actual retained proofs.

## Verification

From `proof/`:

```sh
lake update
lake exe cache get
python3 verify.py
```

Verification compiles the complete retained Lean source package against pinned Lean/Mathlib dependencies and the checked Statlib `.olean` cache, then checks the 19 selected targets against their external-axiom allowlists. The internal library source tree is not included in this dependency cache.

## License and permitted use

The original Lean formalization contributions in [proof/src/](proof/src/) are [MIT-licensed](../../LICENSES/MIT.txt), including commercial reuse subject to the MIT notice requirements. Imported dependencies are separately licensed.

The supplied Statlib `.olean` library caches are separate from the paper inputs and proof-source grant. They are limited to noncommercial reproduction and verification of this archive: no commercial use, extraction for other projects, or reverse engineering to recover or reconstruct library content, subject to independent upstream rights and applicable law. See the [cache license](../../LICENSES/CACHE-VERIFICATION.txt). Source reuse does not authorize commercial use of Statlib.

The cited paper and input materials retain their original rights; this repository does not grant permission to commercially exploit or relicense them. See [license scope and upstream notices](../../LICENSE).
