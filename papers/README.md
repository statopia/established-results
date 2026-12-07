# Paper results

One directory per paper. Each contains only input materials, Lean sources, required binary caches, build tools/configuration and a result README. HMC groups both selected theorems; Dobriban and Lei are separate papers.

| Paper | Lean files | Lean lines | Cached modules | Used external references | Passed / tasks (main + supporting) |
| --- | ---: | ---: | ---: | ---: | ---: |
| [CCK — Gaussian comparison and anti-concentration](cck/README.md) | 78 | 12,223 | 122 | 1 | 6/6 (1+5) |
| [Gaussian approximation — Theorem 3.1](gaussian/README.md) | 88 | 15,056 | 90 | 3 | 6/6 (1+5) |
| [DP clustering — Theorem 1](dp-clustering/README.md) | 218 | 34,932 | 4 | 0 | 16/16 (1+15) |
| [Dynamic Matrix Recovery — Theorem 1](dynamic-matrix/README.md) | 28 | 4,827 | 307 | 0 | 2/2 (1+1) |
| [Residual spectral matching — first main theorem (Theorem 4.1)](residual-matching/README.md) | 329 | 71,973 | 348 | 5 | 5/5 (1+4) |
| [DCF — Theorem 1](dcf/README.md) | 164 | 41,336 | 91 | 1 | 5/5 (1+4) |
| [Lipschitz-controlled approximation — Theorem 4.1](lipschitz-approximation/README.md) | 914 | 280,059 | 243 | 1 | 19/19 (1+18) |
| [Tensor recovery — Theorems 1–2](tensor-recovery/README.md) | 102 | 20,157 | 307 | 0 | 5/5 (2+3) |
| [ProTrans — Theorem 1 (corrected model-shift bound)](protrans/README.md) | 88 | 11,643 | 44 | 0 | 10/10 (1+9) |
| [Deep Regression for Repeated Measurements — Theorem 1 (revised manuscript)](repeated-deep-regression/README.md) | 115 | 32,670 | 8 | 3 | 3/3 (1+2) |
| [Nonparametric Prior Learning — Theorems 2.4 and 3.3 (specified formulations)](nonparametric-prior-learning/README.md) | 154 | 34,200 | 31 | 1 | 2/2 (2+0) |
| [HulC — Theorem 1](hulc/README.md) | 15 | 1,397 | 1 | 0 | 2/2 (1+1) |
| [Hamiltonian Monte Carlo](hmc/README.md) | 73 | 7,214 | 2 | 1 | 8/8 (2+6) |
| [Data thinning — Theorem 1](data-thinning/README.md) | 5 | 125 | 0 | 0 | 1/1 (1+0) |
| [EILLS — Theorem 4.2](eills/README.md) | 11 | 2,079 | 0 | 0 | 1/1 (1+0) |
| [Conformalized quantile regression](cqr/README.md) | 6 | 394 | 5 | 0 | 6/6 (1+5) |
| [Dobriban — BH/FDR counterexample](dobriban/README.md) | 6 | 1,789 | 1 | 0 | 1/1 (1+0) |
| [Lei — BH/FDR interfaces](lei/README.md) | 17 | 2,786 | 1 | 0 | 3/3 (1+2) |

Lines count the current Lean source files, including supporting modules. Used external references count distinct citation axioms in the actual recursive proof dependencies of the selected main theorem(s), counted once per paper. Citations used only by independent supporting tasks, unused declarations, library imports and explicit theorem hypotheses are excluded. Passed/tasks counts selected main and supporting tasks under their permitted external assumptions, excluding internal helper modules and fixed seed modules. Total: **101/101 tasks (21 main + 80 supporting), 16 used external references**.

DP counts selected task instances under the contracts stated in its summary; its two denom1 instances correspond to one source lemma.

## Paper references

- **CCK** — Victor Chernozhukov, Denis Chetverikov and Kengo Kato (2015). [Comparison and anti-concentration bounds for maxima of Gaussian random vectors](https://doi.org/10.1007/s00440-014-0565-9). *Probability Theory and Related Fields, 162, 47–70*. Archived preprint: [arXiv:1301.4807v4](https://arxiv.org/abs/1301.4807v4). [Archived result](cck/README.md).
- **Gaussian approximation** — Miles E. Lopes, Zhenhua Lin and Hans-Georg Müller (2020). [Bootstrapping Max Statistics in High Dimensions: Near-Parametric Rates Under Weak Variance Decay and Application to Functional and Multinomial Data](https://doi.org/10.1214/19-AOS1844). *The Annals of Statistics, 48(2), 1214–1229*. Archived preprint: [arXiv:1807.04429v2](https://arxiv.org/abs/1807.04429v2). [Archived result](gaussian/README.md).
- **DP clustering** — Filippo Ascolani, Antonio Lijoi, Giovanni Rebaudo and Giacomo Zanella (2023). [Clustering consistency with Dirichlet process mixtures](https://doi.org/10.1093/biomet/asac051). *Biometrika, 110(2), 551–558*. Archived preprint: [arXiv:2205.12924v1](https://arxiv.org/abs/2205.12924v1). [Archived result](dp-clustering/README.md).
- **Dynamic Matrix Recovery** — Ziyuan Chen, Ying Yang and Fang Yao (2024). [Dynamic Matrix Recovery](https://doi.org/10.1080/01621459.2023.2297468). *Journal of the American Statistical Association, 119(548), 2996–3007*. Related preprint: [arXiv:2305.10524](https://arxiv.org/abs/2305.10524). [Archived result](dynamic-matrix/README.md).
- **ProTrans** — Ziyuan Chen, Yifan Jiang, Jingyuan Liu and Fang Yao (2026). [Deconfounding via Profiled Transfer Learning](https://doi.org/10.1080/01621459.2026.2686441). *Journal of the American Statistical Association*. Related preprint: [arXiv:2508.11622](https://arxiv.org/abs/2508.11622). [Archived result](protrans/README.md).
- **Deep regression** — Shunxing Yan, Fang Yao and Hang Zhou (2025). [Deep Regression for Repeated Measurements](https://doi.org/10.1080/01621459.2025.2458344). *Journal of the American Statistical Association, 120(552), 2461–2472*. Archived preprint: [arXiv:2302.13908v2](https://arxiv.org/abs/2302.13908v2). [Archived result](repeated-deep-regression/README.md).
- **Nonparametric prior learning** — Junxiong Jia, Deyu Meng, Zongben Xu and Fang Yao (2026). [Nonparametric Prior Learning in Differential Equation Modeling](https://doi.org/10.1080/01621459.2026.2625449). *Journal of the American Statistical Association*. Archived preprint: [arXiv:2310.12436v2](https://arxiv.org/abs/2310.12436v2). [Archived result](nonparametric-prior-learning/README.md).
- **HulC** — Arun Kumar Kuchibhotla, Sivaraman Balakrishnan and Larry Wasserman (2024). [The HulC: Confidence Regions from Convex Hulls](https://doi.org/10.1093/jrsssb/qkad134). *Journal of the Royal Statistical Society Series B: Statistical Methodology, 86(3), 586–622*. Archived preprint: [arXiv:2105.14577v2](https://arxiv.org/abs/2105.14577v2). [Archived result](hulc/README.md).
- **HMC** — Samuel Livingstone, Michael Betancourt, Simon Byrne and Mark Girolami (2019). [On the Geometric Ergodicity of Hamiltonian Monte Carlo](https://doi.org/10.3150/18-BEJ1083). *Bernoulli, 25(4A), 3109–3138*. Archived preprint: [arXiv:1601.08057v5](https://arxiv.org/abs/1601.08057v5). The archived v5 includes the corrigendum. [Archived result](hmc/README.md).
- **Data thinning** — Ameer Dharamshi, Anna Neufeld, Keshav Motwani, Lucy L. Gao, Daniela Witten and Jacob Bien (2025). [Generalized Data Thinning Using Sufficient Statistics](https://doi.org/10.1080/01621459.2024.2353948). *Journal of the American Statistical Association, 120(549), 511–523*. Archived preprint: [arXiv:2303.12931v3](https://arxiv.org/abs/2303.12931v3). [Archived result](data-thinning/README.md).
- **EILLS** — Jianqing Fan, Cong Fang, Yihong Gu and Tong Zhang (2024). [Environment Invariant Linear Least Squares](https://doi.org/10.1214/24-AOS2435). *The Annals of Statistics, 52(5), 2268–2292*. Archived preprint: [arXiv:2303.03092v3](https://arxiv.org/abs/2303.03092v3). [Archived result](eills/README.md).
- **Conformalized quantile regression** — Yaniv Romano, Evan Patterson and Emmanuel J. Candès (2019). [Conformalized Quantile Regression](https://proceedings.neurips.cc/paper/2019/hash/5103c3584b063c431bd1268e9b5e76fb-Abstract.html). *Advances in Neural Information Processing Systems, 32 (NeurIPS 2019)*. Archived preprint: [arXiv:1905.03222v1](https://arxiv.org/abs/1905.03222v1). [Archived result](cqr/README.md).
- **Dobriban** — Edgar Dobriban (2026). [The Benjamini–Hochberg Procedure Can Fail to Control the FDR for Correlated Two-Sided Gaussian Tests](https://arxiv.org/abs/2607.12208v1). *arXiv preprint, 2607.12208v1*. [Archived result](dobriban/README.md).
- **Lei** — Lihua Lei (2026). [No Universal Multiplicative FDR Bound for the Benjamini–Hochberg Procedure with Correlated Two-Sided Gaussian Tests](https://arxiv.org/abs/2607.14812v1). *arXiv preprint, 2607.14812v1*. [Archived result](lei/README.md).

- **Residual spectral matching** — Ziyuan Chen and Fang Yao. [*Residual spectral matching: a new perspective for matrix completion*](residual-matching/input/main.tex). Supplied revised manuscript and supplement (undated), first main theorem (Theorem 4.1). Related public preprint: [*Matrix Completion via Residual Spectral Matching* (2024), arXiv:2412.10005v2](https://arxiv.org/abs/2412.10005v2). [Archived result](residual-matching/README.md).



- **DCF** — Kaijie Xue and Fang Yao (2020). [*Distribution and correlation-free two-sample test of high-dimensional means*](https://doi.org/10.1214/19-AOS1848). *The Annals of Statistics, 48(3), 1304–1328*. Related preprint: [arXiv:1904.07416v1](https://arxiv.org/abs/1904.07416v1). [Archived result](dcf/README.md).

- **Lipschitz-controlled approximation** — Jiaxin Shi, Ziyuan Chen, Jian Huang and Hansheng Wang (2026). [*Optimal Deep Nonparametric Regression with Uniformly Bounded Lipschitz Constants*](https://arxiv.org/abs/2611.23979v1). arXiv:2611.23979v1. [Archived result](lipschitz-approximation/README.md).

- **Tensor recovery** — Zhixin Huang, Ziyuan Chen, Fang Yao and Ying Yang (2026). [*Tensor Recovery with Heterogeneous Mode Structures*](https://arxiv.org/abs/2611.30435v1). arXiv:2611.30435v1. [Archived results](tensor-recovery/README.md).

## License and permitted use

Original `.lean` contributions in each paper's `proof/src/` are [MIT-licensed](../LICENSES/MIT.txt). The supplied Statlib `.olean` caches are limited to noncommercial verification of this archive; commercial use, extraction for reuse and reverse engineering to recover library content are prohibited, subject to independent upstream rights and applicable law. Paper input materials retain their original rights and are excluded from MIT. Source reuse does not authorize commercial use of Statlib. See [license scope](../LICENSE) and the [cache license](../LICENSES/CACHE-VERIFICATION.txt).
