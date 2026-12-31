# Some Established Results for Statistical Problems via Statopia Prover

Some selected Lean 4 formalization results verified using [Statopia Prover](https://prover.statopia.ai/).

Technical report: Ziyuan Chen, Tong Gan, Wei Zhang, Ruofei Fang, Boyue Tang, Zhenhua Lin and Fang Yao (2026). [*Statopia: A Prover–Library Ecosystem for Automated Formalization and Proof Discovery in Statistics*](https://arxiv.org/abs/2611.11110). arXiv:2611.11110.

- [Statopia Prover](https://prover.statopia.ai/)
- [Statlib](https://statlib.statopia.ai/)

The collection contains 83 statistics problems, six guided IMO results, 45 papers (56 main developments and 137 supporting tasks), a 21-paper comparative formalization benchmark, and a neural-network approximation component.

- [Paper results](papers/README.md)
- [Paper formalization benchmark](paper_benchmark/README.md)
- [Statistics benchmark](statistics-benchmark/README.md)
- [IMO results](imo-2026/README.md)
- [Neural-network approximation](statlib-contributions/neural-network-approximation/SUMMARY.md)

Every paper, benchmark task and IMO task has `input/`, `proof/` and a result summary. `proof/` contains Lean sources, the required Statlib cache, exact targets and pinned build configuration. Source line counts include supporting modules. Results are checked under their stated hypotheses and the external citations actually used by their proofs.

The archived proofs depend on our internal Statlib library. The dependency caches contain only compiled `.olean` files, provided so that the accompanying Lean proof sources can be compiled and verified with the pinned Lean/Mathlib toolchain. The full internal Statlib library source tree is not distributed in this repository.

| Paper | Lean files | Lean lines | Cached modules | Used external references | Passed / tasks (main + supporting) |
| --- | ---: | ---: | ---: | ---: | ---: |
| [CCK — Theorem 2 (covariance-only bound)](papers/cck/README.md) | 78 | 12,223 | 122 | 1 | 6/6 (1+5) |
| [Gaussian approximation — Theorem 3.1](papers/gaussian/README.md) | 88 | 15,056 | 90 | 3 | 6/6 (1+5) |
| [DP clustering — Theorem 1](papers/dp-clustering/README.md) | 218 | 34,932 | 4 | 0 | 16/16 (1+15) |
| [Dynamic Matrix Recovery — Theorem 1](papers/dynamic-matrix/README.md) | 28 | 4,827 | 307 | 0 | 2/2 (1+1) |
| [Residual spectral matching — first main theorem (Theorem 4.1)](papers/residual-matching/README.md) | 329 | 71,973 | 348 | 5 | 5/5 (1+4) |
| [DCF — Theorem 1](papers/dcf/README.md) | 164 | 41,336 | 91 | 1 | 5/5 (1+4) |
| [Lipschitz-controlled approximation — Theorem 4.1](papers/lipschitz-approximation/README.md) | 914 | 280,059 | 243 | 1 | 19/19 (1+18) |
| [Tensor recovery — Theorems 1–2](papers/tensor-recovery/README.md) | 102 | 20,157 | 307 | 0 | 5/5 (2+3) |
| [ProTrans — Theorem 1 (corrected model-shift bound)](papers/protrans/README.md) | 88 | 11,643 | 44 | 0 | 10/10 (1+9) |
| [Deep Regression for Repeated Measurements — Theorem 1 (revised manuscript)](papers/repeated-deep-regression/README.md) | 115 | 32,670 | 8 | 3 | 3/3 (1+2) |
| [Nonparametric Prior Learning — Theorems 2.4 and 3.3 (specified formulations)](papers/nonparametric-prior-learning/README.md) | 154 | 34,200 | 31 | 1 | 2/2 (2+0) |
| [HulC — Theorem 1](papers/hulc/README.md) | 15 | 1,397 | 1 | 0 | 2/2 (1+1) |
| [HMC — Theorems 2.2 (i–ii) and 5.14](papers/hmc/README.md) | 73 | 7,214 | 2 | 1 | 8/8 (2+6) |
| [Data thinning — Theorem 1](papers/data-thinning/README.md) | 5 | 125 | 0 | 0 | 1/1 (1+0) |
| [EILLS — Theorem 4.2](papers/eills/README.md) | 11 | 2,079 | 0 | 0 | 1/1 (1+0) |
| [CQR — Theorem 1 (lower-coverage core)](papers/cqr/README.md) | 6 | 394 | 5 | 0 | 6/6 (1+5) |
| [Dobriban — Theorem 1 (certificate)](papers/dobriban/README.md) | 6 | 1,789 | 1 | 0 | 1/1 (1+0) |
| [Lei — Theorem 3.1 (interfaces)](papers/lei/README.md) | 17 | 2,786 | 1 | 0 | 3/3 (1+2) |
| [Ridge regression and classification — Theorem 2.1](papers/ridge-regression-rmt/README.md) | 21 | 5,699 | 330 | 0 | 1/1 (1+0) |
| [Decorrelated score tests for sparse high-dimensional models — Theorem 3.14](papers/decorrelated-score/README.md) | 13 | 2,221 | 0 | 0 | 2/2 (1+1) |
| [Entrywise eigenvector analysis of random matrices — Theorem 2.1](papers/entrywise-eigenvector/README.md) | 36 | 6,631 | 330 | 0 | 3/3 (1+2) |
| [False discoveries on the Lasso path — Theorem 2.1](papers/lasso-path-fdr/README.md) | 126 | 30,601 | 330 | 8 | 6/6 (1+5) |
| [Strong oracle optimality of folded concave penalized estimation — Theorem 1](papers/folded-concave-lla/README.md) | 5 | 298 | 0 | 0 | 1/1 (1+0) |
| [Polya-Gamma latent variables for logistic models — Theorem 1](papers/polya-gamma/README.md) | 8 | 759 | 0 | 0 | 1/1 (1+0) |
| [Simple local polynomial density estimators — Theorem 1](papers/local-polynomial-density/README.md) | 16 | 5,659 | 125 | 0 | 1/1 (1+0) |
| [Instrumental variables estimation with invalid instruments (sisVIVE) — Theorem 2](papers/invalid-iv-sisvive/README.md) | 21 | 2,167 | 0 | 1 | 3/3 (1+2) |
| [Least ambiguous set-valued classifiers — Theorem 14](papers/set-valued-classifiers/README.md) | 9 | 1,179 | 0 | 0 | 1/1 (1+0) |
| [Adaptive Huber regression — Theorem 1](papers/adaptive-huber-regression/README.md) | 12 | 1,575 | 0 | 0 | 1/1 (1+0) |
| [High-dimensional Gaussian approximations without covariance restrictions — Theorem 1](papers/cck-unrestricted-cov/README.md) | 209 | 60,987 | 367 | 4 | 10/10 (1+9) |
| [Higher-order Yurinskii coupling — Theorem 2.2](papers/higher-order-yurinskii/README.md) | 29 | 6,334 | 68 | 2 | 2/2 (1+1) |
| [Robust Gaussian process posterior contraction — Theorem 1](papers/robust-gp-contraction/README.md) | 11 | 1,798 | 0 | 0 | 1/1 (1+0) |
| [Skew-symmetric factor models — Theorem 3.2](papers/skew-symmetric-factors/README.md) | 37 | 7,913 | 310 | 7 | 2/2 (1+1) |
| [Inference in high-dimensional linear mediation models — Theorem 3.1](papers/hd-linear-mediation/README.md) | 42 | 8,950 | 346 | 3 | 3/3 (1+2) |
| [Geometry, local minimax risk, and SAA in linear stochastic optimization — Theorem 3.2](papers/local-minimax-saa/README.md) | 34 | 5,588 | 330 | 1 | 2/2 (1+1) |
| [Minimaxity in robust nonparametric regression — Theorem 3.11](papers/robust-nonparam-minimax/README.md) | 17 | 4,272 | 0 | 1 | 1/1 (1+0) |
| [Variance-sensitivity tradeoffs via Hellinger-Kantorovich geometry — Theorem 3.13](papers/hellinger-kantorovich-cr/README.md) | 46 | 9,472 | 0 | 2 | 3/3 (1+2) |
| [Stochastic gradient descent: a nonlinear time series perspective — Theorem 1](papers/sgd-nonlinear-ts/README.md) | 16 | 3,058 | 0 | 2 | 1/1 (1+0) |
| [Statistical-computational gaps in graph combinatorial testing — Theorem 1](papers/graph-combinatorial-testing/README.md) | 16 | 3,886 | 4 | 2 | 1/1 (1+0) |
| [A useful variant of the Davis-Kahan theorem for statisticians — Theorem 2](papers/davis-kahan/README.md) | 17 | 1,565 | 9 | 0 | 2/2 (1+1) |
| [Combining p-values via averaging — Theorem 2](papers/pvalue-averaging/README.md) | 10 | 1,450 | 0 | 1 | 1/1 (1+0) |
| [Localized conformal prediction — Theorem 2.1](papers/localized-conformal/README.md) | 14 | 984 | 0 | 0 | 2/2 (1+1) |
| [Gaussian Differential Privacy — Theorem 3.5](papers/gaussian-dp/README.md) | 50 | 13,433 | 146 | 1 | 4/4 (1+3) |
| [Multiscale Change Point Inference — Theorem 2.1](papers/multiscale-changepoint/README.md) | 30 | 10,587 | 125 | 1 | 1/1 (1+0) |
| [Exact asymptotic efficiency under differential privacy — Theorem 4.1](papers/dp-asymptotic-efficiency/README.md) | 171 | 26,077 | 126 | 1 | 17/17 (1+16) |
| [Quantum potential outcomes: identification and inference — Proposition 1, Theorems 3–6, S1, Corollary 1, and Propositions S1, S4](papers/quantum-potential-outcomes/README.md) | 159 | 23,842 | 135 | 3 | 19/19 (9+10) |

Used external references count distinct citation axioms in the actual recursive proof dependencies of the selected main theorem(s), counted once per paper. Citations used only by independent supporting tasks, unused declarations, library imports and explicit theorem hypotheses are excluded. Passed/tasks gives the total with its main/supporting split.

## Paper references

- **CCK** — Victor Chernozhukov, Denis Chetverikov and Kengo Kato (2015). [Comparison and anti-concentration bounds for maxima of Gaussian random vectors](https://doi.org/10.1007/s00440-014-0565-9). *Probability Theory and Related Fields, 162, 47–70*. Archived preprint: [arXiv:1301.4807v4](https://arxiv.org/abs/1301.4807v4). [Archived result](papers/cck/README.md).
- **Gaussian approximation** — Miles E. Lopes, Zhenhua Lin and Hans-Georg Müller (2020). [Bootstrapping Max Statistics in High Dimensions: Near-Parametric Rates Under Weak Variance Decay and Application to Functional and Multinomial Data](https://doi.org/10.1214/19-AOS1844). *The Annals of Statistics, 48(2), 1214–1229*. Archived preprint: [arXiv:1807.04429v2](https://arxiv.org/abs/1807.04429v2). [Archived result](papers/gaussian/README.md).
- **DP clustering** — Filippo Ascolani, Antonio Lijoi, Giovanni Rebaudo and Giacomo Zanella (2023). [Clustering consistency with Dirichlet process mixtures](https://doi.org/10.1093/biomet/asac051). *Biometrika, 110(2), 551–558*. Archived preprint: [arXiv:2205.12924v1](https://arxiv.org/abs/2205.12924v1). [Archived result](papers/dp-clustering/README.md).
- **Dynamic Matrix Recovery** — Ziyuan Chen, Ying Yang and Fang Yao (2024). [Dynamic Matrix Recovery](https://doi.org/10.1080/01621459.2023.2297468). *Journal of the American Statistical Association, 119(548), 2996–3007*. Related preprint: [arXiv:2305.10524](https://arxiv.org/abs/2305.10524). [Archived result](papers/dynamic-matrix/README.md).
- **ProTrans** — Ziyuan Chen, Yifan Jiang, Jingyuan Liu and Fang Yao (2026). [Deconfounding via Profiled Transfer Learning](https://doi.org/10.1080/01621459.2026.2686441). *Journal of the American Statistical Association*. Related preprint: [arXiv:2508.11622](https://arxiv.org/abs/2508.11622). [Archived result](papers/protrans/README.md).
- **Deep regression** — Shunxing Yan, Fang Yao and Hang Zhou (2025). [Deep Regression for Repeated Measurements](https://doi.org/10.1080/01621459.2025.2458344). *Journal of the American Statistical Association, 120(552), 2461–2472*. Archived preprint: [arXiv:2302.13908v2](https://arxiv.org/abs/2302.13908v2). [Archived result](papers/repeated-deep-regression/README.md).
- **Nonparametric prior learning** — Junxiong Jia, Deyu Meng, Zongben Xu and Fang Yao (2026). [Nonparametric Prior Learning in Differential Equation Modeling](https://doi.org/10.1080/01621459.2026.2625449). *Journal of the American Statistical Association*. Archived preprint: [arXiv:2310.12436v2](https://arxiv.org/abs/2310.12436v2). [Archived result](papers/nonparametric-prior-learning/README.md).
- **HulC** — Arun Kumar Kuchibhotla, Sivaraman Balakrishnan and Larry Wasserman (2024). [The HulC: Confidence Regions from Convex Hulls](https://doi.org/10.1093/jrsssb/qkad134). *Journal of the Royal Statistical Society Series B: Statistical Methodology, 86(3), 586–622*. Archived preprint: [arXiv:2105.14577v2](https://arxiv.org/abs/2105.14577v2). [Archived result](papers/hulc/README.md).
- **HMC** — Samuel Livingstone, Michael Betancourt, Simon Byrne and Mark Girolami (2019). [On the Geometric Ergodicity of Hamiltonian Monte Carlo](https://doi.org/10.3150/18-BEJ1083). *Bernoulli, 25(4A), 3109–3138*. Archived preprint: [arXiv:1601.08057v5](https://arxiv.org/abs/1601.08057v5). The archived v5 includes the corrigendum. [Archived result](papers/hmc/README.md).
- **Data thinning** — Ameer Dharamshi, Anna Neufeld, Keshav Motwani, Lucy L. Gao, Daniela Witten and Jacob Bien (2025). [Generalized Data Thinning Using Sufficient Statistics](https://doi.org/10.1080/01621459.2024.2353948). *Journal of the American Statistical Association, 120(549), 511–523*. Archived preprint: [arXiv:2303.12931v3](https://arxiv.org/abs/2303.12931v3). [Archived result](papers/data-thinning/README.md).
- **EILLS** — Jianqing Fan, Cong Fang, Yihong Gu and Tong Zhang (2024). [Environment Invariant Linear Least Squares](https://doi.org/10.1214/24-AOS2435). *The Annals of Statistics, 52(5), 2268–2292*. Archived preprint: [arXiv:2303.03092v3](https://arxiv.org/abs/2303.03092v3). [Archived result](papers/eills/README.md).
- **Conformalized quantile regression** — Yaniv Romano, Evan Patterson and Emmanuel J. Candès (2019). [Conformalized Quantile Regression](https://proceedings.neurips.cc/paper/2019/hash/5103c3584b063c431bd1268e9b5e76fb-Abstract.html). *Advances in Neural Information Processing Systems, 32 (NeurIPS 2019)*. Archived preprint: [arXiv:1905.03222v1](https://arxiv.org/abs/1905.03222v1). [Archived result](papers/cqr/README.md).
- **Dobriban** — Edgar Dobriban (2026). [The Benjamini–Hochberg Procedure Can Fail to Control the FDR for Correlated Two-Sided Gaussian Tests](https://arxiv.org/abs/2607.12208v1). *arXiv preprint, 2607.12208v1*. [Archived result](papers/dobriban/README.md).
- **Lei** — Lihua Lei (2026). [No Universal Multiplicative FDR Bound for the Benjamini–Hochberg Procedure with Correlated Two-Sided Gaussian Tests](https://arxiv.org/abs/2607.14812v1). *arXiv preprint, 2607.14812v1*. [Archived result](papers/lei/README.md).

- **Residual spectral matching** — Ziyuan Chen and Fang Yao. [*Residual spectral matching: a new perspective for matrix completion*](papers/residual-matching/input/main.tex). Supplied revised manuscript and supplement (undated), first main theorem (Theorem 4.1). Related public preprint: [*Matrix Completion via Residual Spectral Matching* (2024), arXiv:2412.10005v2](https://arxiv.org/abs/2412.10005v2). [Archived result](papers/residual-matching/README.md).



- **DCF** — Kaijie Xue and Fang Yao (2020). [*Distribution and correlation-free two-sample test of high-dimensional means*](https://doi.org/10.1214/19-AOS1848). *The Annals of Statistics, 48(3), 1304–1328*. Related preprint: [arXiv:1904.07416v1](https://arxiv.org/abs/1904.07416v1). [Archived result](papers/dcf/README.md).

- **Lipschitz-controlled approximation** — Jiaxin Shi, Ziyuan Chen, Jian Huang and Hansheng Wang (2026). [*Optimal Deep Nonparametric Regression with Uniformly Bounded Lipschitz Constants*](https://arxiv.org/abs/2611.23979v1). arXiv:2611.23979v1. [Archived result](papers/lipschitz-approximation/README.md).

- **Tensor recovery** — Zhixin Huang, Ziyuan Chen, Fang Yao and Ying Yang (2026). [*Tensor Recovery with Heterogeneous Mode Structures*](https://arxiv.org/abs/2611.30435v1). arXiv:2611.30435v1. [Archived results](papers/tensor-recovery/README.md).

- **Ridge regression and classification** — Edgar Dobriban and Stefan Wager (2018). [*High-dimensional asymptotics of prediction: Ridge regression and classification*](https://doi.org/10.1214/17-AOS1549). *The Annals of Statistics, 46(1), 247-279*. Archived preprint: [arXiv:1507.03003](https://arxiv.org/abs/1507.03003). [Archived result](papers/ridge-regression-rmt/README.md).
- **Decorrelated score tests for sparse high-dimensional models** — Yang Ning and Han Liu (2017). [*A general theory of hypothesis tests and confidence regions for sparse high dimensional models*](https://doi.org/10.1214/16-AOS1448). *The Annals of Statistics, 45(1), 158-195*. Archived preprint: [arXiv:1412.8765](https://arxiv.org/abs/1412.8765). [Archived result](papers/decorrelated-score/README.md).
- **Entrywise eigenvector analysis of random matrices** — Emmanuel Abbe, Jianqing Fan, Kaizheng Wang, and Yiqiao Zhong (2020). [*Entrywise eigenvector analysis of random matrices with low expected rank*](https://doi.org/10.1214/19-AOS1854). *The Annals of Statistics, 48(3), 1452-1474*. Archived preprint: [arXiv:1709.09565](https://arxiv.org/abs/1709.09565). [Archived result](papers/entrywise-eigenvector/README.md).
- **False discoveries on the Lasso path** — Weijie Su, Malgorzata Bogdan, and Emmanuel J. Candes (2017). [*False discoveries occur early on the Lasso path*](https://doi.org/10.1214/16-AOS1521). *The Annals of Statistics, 45(5), 2133-2150*. Archived preprint: [arXiv:1511.01957](https://arxiv.org/abs/1511.01957). [Archived result](papers/lasso-path-fdr/README.md).
- **Strong oracle optimality of folded concave penalized estimation** — Jianqing Fan, Lingzhou Xue, and Hui Zou (2014). [*Strong oracle optimality of folded concave penalized estimation*](https://doi.org/10.1214/13-AOS1198). *The Annals of Statistics, 42(3), 819-849*. Archived preprint: [arXiv:1210.5992v1](https://arxiv.org/abs/1210.5992v1). [Archived result](papers/folded-concave-lla/README.md).
- **Polya-Gamma latent variables for logistic models** — Nicholas G. Polson, James G. Scott, and Jesse Windle (2013). [*Bayesian Inference for Logistic Models Using Polya-Gamma Latent Variables*](https://doi.org/10.1080/01621459.2013.829001). *Journal of the American Statistical Association, 108(504), 1339-1349*. Archived preprint: [arXiv:1205.0310v3](https://arxiv.org/abs/1205.0310v3). [Archived result](papers/polya-gamma/README.md).
- **Simple local polynomial density estimators** — Matias D. Cattaneo, Michael Jansson, and Xinwei Ma (2020). [*Simple Local Polynomial Density Estimators*](https://doi.org/10.1080/01621459.2019.1635480). *Journal of the American Statistical Association, 115(531), 1449-1455*. Archived preprint: [arXiv:1811.11512v2](https://arxiv.org/abs/1811.11512v2). [Archived result](papers/local-polynomial-density/README.md).
- **Instrumental variables estimation with invalid instruments (sisVIVE)** — Hyunseung Kang, Anru Zhang, T. Tony Cai, and Dylan S. Small (2016). [*Instrumental Variables Estimation With Some Invalid Instruments and its Application to Mendelian Randomization*](https://doi.org/10.1080/01621459.2014.994705). *Journal of the American Statistical Association, 111(513), 132-144*. Archived preprint: [arXiv:1401.5755v3](https://arxiv.org/abs/1401.5755v3). [Archived result](papers/invalid-iv-sisvive/README.md).
- **Least ambiguous set-valued classifiers** — Mauricio Sadinle, Jing Lei, and Larry Wasserman (2019). [*Least Ambiguous Set-Valued Classifiers With Bounded Error Levels*](https://doi.org/10.1080/01621459.2017.1395341). *Journal of the American Statistical Association, 114(525), 223-234*. Archived preprint: [arXiv:1609.00451v2](https://arxiv.org/abs/1609.00451v2). [Archived result](papers/set-valued-classifiers/README.md).
- **Adaptive Huber regression** — Qiang Sun, Wen-Xin Zhou, and Jianqing Fan (2020). [*Adaptive Huber Regression*](https://doi.org/10.1080/01621459.2018.1543124). *Journal of the American Statistical Association, 115(529), 254-265*. Archived preprint: [arXiv:1706.06991v2](https://arxiv.org/abs/1706.06991v2). [Archived result](papers/adaptive-huber-regression/README.md).
- **High-dimensional Gaussian approximations without covariance restrictions** — Victor Chernozhukov, Denis Chetverikov, Kengo Kato, and Yuta Koike (2026). [*Sharp High-Dimensional Gaussian Approximations over Rectangles without Covariance Restrictions*](https://arxiv.org/abs/2611.21474v2). arXiv:2611.21474v2. [Archived result](papers/cck-unrestricted-cov/README.md).
- **Higher-order Yurinskii coupling** — Matias D. Cattaneo, Ricardo P. Masini, and William G. Underwood (2026). [*Higher-order Yurinskii coupling*](https://arxiv.org/abs/2611.41795v1). arXiv:2611.41795v1. [Archived result](papers/higher-order-yurinskii/README.md).
- **Robust Gaussian process posterior contraction** — Ismael Castillo, Paul Egels, Riccardo Lazzarini, and Botond Szabo (2026). [*Robust Gaussian process regression: posterior contraction*](https://arxiv.org/abs/2611.11582v1). arXiv:2611.11582v1. [Archived result](papers/robust-gp-contraction/README.md).
- **Skew-symmetric factor models** — Anna Bykhovskaya, Tomas Espana, and Jianqing Fan (2026). [*Skew-Symmetric Factor Models*](https://arxiv.org/abs/2611.28301v1). arXiv:2611.28301v1. [Archived result](papers/skew-symmetric-factors/README.md).
- **Inference in high-dimensional linear mediation models** — Samriddha Lahiry, Rajarshi Mukherjee, and Pragya Sur (2026). [*Inference in High-Dimensional Linear Mediation Models*](https://arxiv.org/abs/2611.25864v2). arXiv:2611.25864v2. [Archived result](papers/hd-linear-mediation/README.md).
- **Geometry, local minimax risk, and SAA in linear stochastic optimization** — Hanbo Yang and Ming Yuan (2026). [*Geometry, Local Minimax Risk, and the Limits of Sample Average Approximation in Linear Stochastic Optimization*](https://arxiv.org/abs/2611.25007v1). arXiv:2611.25007v1. [Archived result](papers/local-minimax-saa/README.md).
- **Minimaxity in robust nonparametric regression** — Yikun Li and Matey Neykov (2026). [*Minimaxity in Robust Nonparametric Regression: from Heavy-Tailed to Sub-Gaussian Assumptions*](https://arxiv.org/abs/2611.17744v1). arXiv:2611.17744v1. [Archived result](papers/robust-nonparam-minimax/README.md).
- **Variance-sensitivity tradeoffs via Hellinger-Kantorovich geometry** — Adam Quinn Jaffe, Congwei Yang, Nicolas Garcia Trillos, and Bodhisattva Sen (2026). [*Optimal tradeoffs between variance and sensitivity, via Hellinger-Kantorovich geometry*](https://arxiv.org/abs/2610.35858v1). arXiv:2610.35858v1. [Archived result](papers/hellinger-kantorovich-cr/README.md).
- **Stochastic gradient descent: a nonlinear time series perspective** — Jiaqi Li, Zhipeng Lou, Stefan Richter, and Wei Biao Wu (2026). [*Stochastic Gradient Descent: A Nonlinear Time Series Perspective*](https://arxiv.org/abs/2610.20894v1). arXiv:2610.20894v1. [Archived result](papers/sgd-nonlinear-ts/README.md).
- **Statistical-computational gaps in graph combinatorial testing** — Ikjun Choi, Pratik Patil, and Alessandro Rinaldo (2026). [*On Statistical-Computational Gaps in Graph Combinatorial Testing Problems*](https://arxiv.org/abs/2610.41995v1). arXiv:2610.41995v1. [Archived result](papers/graph-combinatorial-testing/README.md).
- **A useful variant of the Davis-Kahan theorem for statisticians** — Yi Yu, Tengyao Wang, and Richard J. Samworth (2015). [*A useful variant of the Davis-Kahan theorem for statisticians*](https://doi.org/10.1093/biomet/asv008). *Biometrika, 102(2), 315–323*. Archived preprint: [arXiv:1405.0680v1](https://arxiv.org/abs/1405.0680v1). [Archived result](papers/davis-kahan/README.md).
- **Combining p-values via averaging** — Vladimir Vovk and Ruodu Wang (2020). [*Combining p-values via averaging*](https://doi.org/10.1093/biomet/asaa027). *Biometrika, 107(4), 791–808*. Archived preprint: [arXiv:1212.4966v5](https://arxiv.org/abs/1212.4966v5). [Archived result](papers/pvalue-averaging/README.md).
- **Localized conformal prediction** — Leying Guan (2023). [*Localized conformal prediction: a generalized inference framework for conformal prediction*](https://doi.org/10.1093/biomet/asac040). *Biometrika, 110(1), 33–50*. Archived preprint: [arXiv:2106.08460v2](https://arxiv.org/abs/2106.08460v2). [Archived result](papers/localized-conformal/README.md).
- **Gaussian Differential Privacy** — Jinshuo Dong, Aaron Roth, and Weijie J. Su (2022). [*Gaussian Differential Privacy*](https://doi.org/10.1111/rssb.12454). *Journal of the Royal Statistical Society: Series B (Statistical Methodology), 84(1), 3–37*. Archived preprint: [arXiv:1905.02383v3](https://arxiv.org/abs/1905.02383v3). [Archived result](papers/gaussian-dp/README.md).
- **Multiscale Change Point Inference** — Klaus Frick, Axel Munk, and Hannes Sieling (2014). [*Multiscale Change Point Inference*](https://doi.org/10.1111/rssb.12047). *Journal of the Royal Statistical Society: Series B (Statistical Methodology), 76(3), 495–580*. Archived preprint: [arXiv:1301.7212v3](https://arxiv.org/abs/1301.7212v3). [Archived result](papers/multiscale-changepoint/README.md).
- **Exact asymptotic efficiency under differential privacy** — T. Tony Cai and Yicheng Li (2026). [*Exact Asymptotic Efficiency under Differential Privacy*](https://arxiv.org/abs/2612.34285v1). arXiv:2612.34285v1. [Archived result](papers/dp-asymptotic-efficiency/README.md).
- **Quantum potential outcomes: identification and inference** — Guoyu Zhang, Zhenhua Lin, and Fang Yao (2026). [*Quantum Potential Outcomes: Identification and Inference*](https://arxiv.org/abs/2612.44935v1). arXiv:2612.44935v1. [Archived result](papers/quantum-potential-outcomes/README.md).

## License and permitted use

- **Original paper proof code:** the original `.lean` contributions in each `papers/<paper>/proof/src/` are [MIT-licensed](LICENSES/MIT.txt), including commercial reuse subject to preserving the notice.
- **Built-in library caches:** the supplied Statlib `.olean` caches are restricted to noncommercial reproduction and verification of this archive. Commercial use, extraction for other projects and reverse engineering to recover or reconstruct library content are prohibited under the [cache license](LICENSES/CACHE-VERIFICATION.txt), subject to independent upstream rights and applicable law.
- **Paper inputs:** PDFs, TeX and other reference materials retain their original rights and are excluded from MIT. No additional permission to commercially exploit paper content is granted.

The proof-source permission does not grant permission to commercially use Statlib. Dependencies retain their applicable licenses. See [license scope and upstream notices](LICENSE).

To build a single task, enter its `proof/` directory:

```sh
lake update
lake exe cache get
python3 verify.py
```

At the collection root, `make setup` installs public dependencies, `make check` checks file/cache hashes, and `make verify` compiles every configured result and checks target axioms. Lean and Mathlib versions are pinned. The neural wrapper uses the root build entry and cache under `verification/`; its implementation sources and scope are described in its summary.
