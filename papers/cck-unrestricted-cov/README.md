# High-dimensional Gaussian approximations without covariance restrictions — Theorem 1

Victor Chernozhukov, Denis Chetverikov, Kengo Kato, and Yuta Koike (2026). [*Sharp High-Dimensional Gaussian Approximations over Rectangles without Covariance Restrictions*](https://arxiv.org/abs/2611.21474v2). arXiv:2611.21474v2.

Retained input materials: [main.pdf](input/main.pdf) and [supp.pdf](input/supp.pdf).

| Basic statistic | Value |
| --- | ---: |
| Lean source files | 209 |
| Physical Lean lines | 60,987 |
| Passed / selected tasks (main + supporting) | 10/10 (1+9) |
| Used external references (main result) | 4 |
| Cached Statlib modules | 367 |

[Lean source](proof/src/) · [Targets and build configuration](proof/build.json)

## Main theorem

| Result | Lean declaration | Source |
| --- | --- | --- |
| Theorem 1 | `PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported.Theorem_1` | [Result_r1_abe50a83051b43cfad2da9efe2b5455d.lean:22](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_abe50a83051b43cfad2da9efe2b5455d.lean#L22) |

## Supporting tasks

| Task | Lean declaration | Source |
| --- | --- | --- |
| Proposition 1 | `PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.paper_d580405c9d8446b2b739fbd63d9071e1` | [Result_r1_03ef5095e03c4833a754c6595156c349.lean:24](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_03ef5095e03c4833a754c6595156c349.lean#L24) |
| Lemma B.4 | `PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.paper_bf7981984b764f51b5f93fb0305e3835` | [Result_r1_144cb0fb09c14d4e9f5d463822b67658.lean:23](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_144cb0fb09c14d4e9f5d463822b67658.lean#L23) |
| Proposition H.1 | `PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported.paper_3dfa0199a8784a6aaa3bfad56b66a530` | [Result_r1_1ae76c9337e941d4b945c334539a01cf.lean:20](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_1ae76c9337e941d4b945c334539a01cf.lean#L20) |
| Lemma C.1 | `PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9.Statlib.Imported.paper_33dfce6398b44bebb59676e6705fdbb9` | [Result_r1_582d4b1f6fd846cbb6157625eb945833.lean:18](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_582d4b1f6fd846cbb6157625eb945833.lean#L18) |
| Lemma 1 | `PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.paper_f343686b07f6487f805e7e9ce4f31aa1` | [Result_r1_98ca4caab3c24fa18d437bca26f44517.lean:19](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_98ca4caab3c24fa18d437bca26f44517.lean#L19) |
| Lemma B.2 | `PaperProofTasks.job_paper_fc010abe39464249a2995b3bed299544.Statlib.Imported.paper_fc010abe39464249a2995b3bed299544` | [Result_r1_ae01ba2240094afdb6ce155964a2a01d.lean:26](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_ae01ba2240094afdb6ce155964a2a01d.lean#L26) |
| Lemma B.5 | `PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.paper_379036c7d15f4650a20af3ccc6ac4232` | [Result_r1_dd95f0d6b6804e43af563216767cd226.lean:25](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_dd95f0d6b6804e43af563216767cd226.lean#L25) |
| Lemma G.2 | `PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.paper_01e83d9fb8b74bec8195365f08afe244` | [Result_r1_e2bcd504702d4abe9d1a578e472f86e4.lean:18](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_e2bcd504702d4abe9d1a578e472f86e4.lean#L18) |
| Lemma B.1 | `PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.paper_6301158a2c3c46ba91347a7aea3da575` | [Result_r1_e487c5fe862b4165adc65787f96710da.lean:23](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/PaperProofInterfaces/Result_r1_e487c5fe862b4165adc65787f96710da.lean#L23) |

## External references used

Used external references count distinct citation axioms in the actual recursive dependencies of the selected main theorem. Standard Lean axioms, library imports, unused declarations and explicit hypotheses are excluded.

| Declaration | Source |
| --- | --- |
| `PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ext_dirksen_s_mixed_tail_chaining_bound_21_theorem_3_d7613c49` | [Node_d7613c4983579c33b2c2.lean:31](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/ExternalNodes/Node_d7613c4983579c33b2c2.lean#L31) |
| `PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ext_gaussian_majorizing_measure_theorem_as_recalled_c83676eb` | [Node_c83676ebf49d8404681a.lean:25](proof/src/ProverJobs/job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9/ExternalNodes/Node_c83676ebf49d8404681a.lean#L25) |
| `PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ext_lemma_3_of_cordero_erausquin_fradelizi_and_4e38c0b2` | [Node_4e38c0b212aeaf238af1.lean:21](proof/src/ProverJobs/job_paper_3dfa0199a8784a6aaa3bfad56b66a530/ExternalNodes/Node_4e38c0b212aeaf238af1.lean#L21) |
| `PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.ext_prekopa_s_marginal_log_concavity_theorem_32_6515c10a` | [Node_6515c10a3b2a6920f75d.lean:19](proof/src/ProverJobs/job_paper_bf7981984b764f51b5f93fb0305e3835/ExternalNodes/Node_6515c10a3b2a6920f75d.lean#L19) |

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
