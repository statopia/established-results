# Paper Formalization Benchmark

Comparative full-paper formalization benchmark across 21 rigorous-proposition statistics papers (5 Annals of Statistics, 5 JASA, and 11 recent arXiv statistical theory preprints) and four same-model paired system–model configurations:

- `prover_gpt-6.2`: Statopia Prover + `gpt-6.2-sol (high)`
- `codex_gpt-6.2`: Codex + `gpt-6.2-sol (high)`
- `prover_deepseek-v4.1`: Statopia Prover + `deepseek-v4.1-flash-1214`
- `codex_deepseek-v4.1`: Codex + `deepseek-v4.1-flash-1214`

## Directory layout

- [`prompts/baseline_prompt.md`](prompts/baseline_prompt.md) — Standardized formalization prompt used for Codex.
- [`prompts/audit_phase1_paper_spec_prompt.md`](prompts/audit_phase1_paper_spec_prompt.md) — Phase 1 paper-only ground-truth specification prompt.
- [`prompts/audit_phase2_blind_audit_prompt.md`](prompts/audit_phase2_blind_audit_prompt.md) — Phase 2 independent blind-audit grading prompt (`Gemini Neon (XHigh)`).
- [`summary.json`](summary.json) — Machine-readable summary of all 21 papers and 80 evaluated runs.
- `papers/<paper>/` — Per-paper archive containing:
  - `input/` — Source paper files (`main.pdf`, `supp.pdf`, and TeX sources where supplied).
  - `lean/<system>/` — Lean 4 source files for each evaluated configuration.
  - `audit/` — Phase 1 `paper_spec.json` and Phase 2 blind-audit JSON reports (`<system>.json`).

> **Note on blind-audit file paths:** During Phase 2 blind evaluation, submissions were anonymized before being shown to the judge (`Statlib` → `DomainLib`, subtask package IDs → `Subtask_k`) per the audit protocol. The `lean/` folders here preserve the original, non-anonymized Lean 4 sources, while `audit/` preserves the blind-audit reports.

## Results (21 papers)

| Paper & Target Theorem | Prover+gpt-6.2 (S/R) | Ax | L/m | Codex+gpt-6.2 (S/R) | Ax | L/m | Prover+ds-v4.1 (S/R) | Ax | L/m | Codex+ds-v4.1 (S/R) | Ax | L/m |
| --- | :---: | ---: | ---: | :---: | ---: | ---: | :---: | ---: | ---: | :---: | ---: | ---: |
| [AoS 03, Theorem 2.1](papers/aos_03_ridge_rmt/) | 5/5 | 0 | 73.4 | 1/1 | 3 | 31.2 | 4/4 | 0 | 66.4 | 1/1 | 3 | 39.6 |
| [AoS 04, Theorem 3.14](papers/aos_04_decorrelated_score/) | 5/5 | 0 | 29.2 | 5/5 | 0 | 28.0 | 5/5 | 0 | 48.5 | 5/5 | 0 | 42.3 |
| [AoS 05, Theorem 2.1](papers/aos_05_entrywise_eigenvector/) | 5/5 | 0 | 112.2 | 5/5 | 4 | 64.5 | 5/5 | 5 | 70.7 | 4/5 | 5 | 44.8 |
| [AoS 07, Theorem 2.1](papers/aos_07_lasso_path_fdr/) | 4/5 | 8 | 98.1 | 4/5 | 7 | 72.9 | — | — | — | 1/1 | 17 | 36.8 |
| [AoS 09, Theorem 1](papers/aos_09_folded_concave_lla/) | 5/5 | 0 | 27.6 | 5/5 | 0 | 60.0 | 5/5 | 0 | 16.0 | 5/5 | 0 | 29.4 |
| [JASA 02, Theorem 1](papers/jasa_02_polya_gamma/) | 5/4 | 0 | 26.7 | 5/5 | 0 | 43.0 | 5/5 | 0 | 22.5 | 1/1 | 1 | 52.8 |
| [JASA 03, Theorem 1](papers/jasa_03_local_poly_density/) | 5/5 | 0 | 137.6 | 4/4 | 1 | 68.2 | 4/4 | 1 | 102.0 | 4/5 | 0 | 30.9 |
| [JASA 09, Theorem 2](papers/jasa_09_invalid_iv_sisvive/) | 5/5 | 1 | 64.2 | 4/5 | 2 | 86.3 | 4/5 | 2 | 72.1 | 5/5 | 1 | 41.2 |
| [JASA 10, Theorem 14](papers/jasa_10_set_valued_classifiers/) | 5/5 | 0 | 28.8 | 5/5 | 0 | 85.7 | 4/5 | 1 | 52.0 | 3/4 | 1 | 43.6 |
| [JASA 11, Theorem 1](papers/jasa_11_adaptive_huber_regression/) | 5/5 | 0 | 35.6 | 5/5 | 0 | 74.2 | 5/5 | 0 | 48.0 | 5/5 | 0 | 45.2 |
| [arXiv 01, Theorem 1](papers/arxiv_01_cck_unrestricted_cov/) | 5/5 | 4 | 45.2 | 0/0 | — | — | — | — | — | 0/0 | — | — |
| [arXiv 02, Theorem 2.2](papers/arxiv_02_higher_order_yurinskii/) | 5/5 | 2 | 78.6 | 5/5 | 4 | 58.4 | 5/5 | 3 | 57.4 | 4/5 | 3 | 40.2 |
| [arXiv 03, Theorem 1](papers/arxiv_03_robust_gp_contraction/) | 5/5 | 0 | 35.4 | 5/5 | 0 | 53.5 | 5/5 | 0 | 62.9 | 4/5 | 0 | 47.1 |
| [arXiv 04, Theorem 3.2](papers/arxiv_04_skew_symmetric_factors/) | 5/5 | 7 | 39.3 | 4/5 | 7 | 55.4 | 3/4 | 7 | 43.3 | 4/4 | 5 | 25.6 |
| [arXiv 05, Theorem 3.1](papers/arxiv_05_hd_linear_mediation/) | 5/5 | 3 | 41.6 | 5/5 | 5 | 61.0 | — | — | — | 1/1 | 5 | 40.2 |
| [arXiv 06, Theorem 3.2](papers/arxiv_06_local_minimax_saa/) | 5/5 | 1 | 93.0 | 4/5 | 6 | 46.3 | 4/5 | 0 | 78.8 | 5/4 | 2 | 39.2 |
| [arXiv 07, Theorem 3.11](papers/arxiv_07_robust_nonparam_minimax/) | 5/5 | 1 | 59.1 | 5/5 | 1 | 67.5 | 5/5 | 2 | 57.8 | 1/1 | 3 | 21.1 |
| [arXiv 08, Theorem 3.13](papers/arxiv_08_hellinger_kantorovich_cr/) | 5/5 | 2 | 63.9 | 5/5 | 3 | 58.2 | 5/5 | 0 | 58.9 | 1/1 | 0 | 38.0 |
| [arXiv 09, Theorem 1](papers/arxiv_09_sgd_nonlinear_ts/) | 5/4 | 2 | 55.2 | 5/5 | 3 | 53.6 | 5/5 | 2 | 78.6 | 4/5 | 3 | 38.3 |
| [arXiv 10, Theorem 1](papers/arxiv_10_graph_comb_testing_gaps/) | 5/5 | 2 | 55.2 | 5/5 | 6 | 57.4 | 4/5 | 3 | 127.1 | 4/5 | 7 | 43.0 |
| [arXiv 11, Theorem 4.1](papers/arxiv_11_lipschitz_nn/) | 5/5 | 0 | 191.5 | 5/5 | 0 | 67.9 | — | — | — | 0/0 | — | — |
| **All evaluated (n=21, 21, 17, 21)** | 4.95/4.90 | 1.57 | 66.3 | 4.33/4.52 | 2.60 | 59.7 | 4.53/4.82 | 1.53 | 62.5 | 2.95/3.24 | 2.95 | 38.9 |
| **21-paper gpt-6.2 paired** | **4.95/4.90** | **1.57** | **66.3** | 4.33/4.52 | 2.60 | 59.7 | — | — | — | — | — | — |
| **17-paper DeepSeek paired** | — | — | — | — | — | — | **4.53/4.82** | **1.53** | **62.5** | 3.53/3.88 | 2.00 | 39.0 |

**S/R** reports independent `Gemini Neon (XHigh)` blind-audit scores for Statement & Axiom Faithfulness (*S*) and Proof-Route Faithfulness (*R*): `0/0` denotes an unproved attempt; `1/1` denotes a compiled zero-`sorry` submission invalidated by severe or catastrophic statement/axiom distortion. **Ax** counts custom axioms in the Lean kernel transitive closure; **L/m** reports throughput in non-duplicate Lean lines per minute. Standalone verifiable Statopia Prover proof packages (with checked Statlib `.olean` dependency caches) are archived under [`../papers/`](../papers/README.md).

## License and permitted use

Original Lean proof files produced by Statopia Prover and baseline evaluation runs in `paper_benchmark/papers/*/lean/` are [MIT-licensed](../LICENSES/MIT.txt), subject to preserving upstream notices. Paper input materials in `input/` retain their original rights and are excluded from MIT. See [license scope](../LICENSE).
