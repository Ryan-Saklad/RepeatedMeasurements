# When Do Repeated Measurements Match Exact Observations?

Self-contained Lean 4 formalization of the sharp universal minimax risk comparisons between
repeated noisy measurements and exact observations under exogenous finite randomized sampling
designs, covering independent readings, common within-site covariance caps, and arbitrary
positive definite ordered correlation matrices.

## Mathematical Overview

An exogenous finite randomized design draws a sample set $A_\omega$ of population sites with
probability $p_\omega$, assigns each selected site $i \in A_\omega$ a positive count
$k(\omega, i)$ of noisy readings, and asks to estimate a draw-dependent linear target
$B_\omega x$ (or scalar target $\sum_i b_{\omega i} x_i$) of unknown site means
$x \in [-1, 1]^N$ under positive semidefinite quadratic loss. For a fixed site, let $w_\omega$
be the squared seminorm of its target coefficient under the loss in draw $\omega$.
With $k(\omega,i)=0$ for an omitted site, its count profile is
$a_k=\mathbb{E}[w_\omega \mathbf{1}_{\{k(\omega,i)=k\}}]/\mathbb{E}[w_\omega]$.
Sites with zero expected weight impose no condition. For effective counts $\nu_k$,
the profile test at factor $C \ge 1$ requires $C \nu_k > 1$ for each $k>0$ with $a_k>0$ and
$\sum_{k > 0:\, a_k > 0} a_k / (C \nu_k - 1) \le a_0$.

1. **Theorem 1 (Transfer of exact guarantees and factor-one equivalence,
   `transfer_and_factor_one_exact`):** For independent site readings with second moments at most
   $1$ ($\nu_k = k$), if the profile condition holds at every site for factor $C \ge 1$, then
   every exact sign-cube risk guarantee $R$ transfers to an explicit continuous multilinear
   polynomial estimator on empirical site averages with repeated risk at most $C R$, for both
   scalar and positive semidefinite vector losses. At $C = 1$, exact-cube and
   repeated-measurement attainable risk bounds coincide for unrestricted rules, linear rules,
   and binary sign readings.
2. **Theorem 2 (Sharpness for a prescribed profile, `sharpness_for_prescribed_profile`):** For
   every prescribed common finite frequency profile $(a_t, k_t)$ (including irrational weights
   and the zero-omission regime $a_0 = 0$), every factor $C$ violating the profile condition
   fails strictly on a finite randomized design for the population mean, separating one linear
   exact rule from every arbitrary estimator of the repeated binary readings.
3. **Corollary 3 (Equal numbers of readings, `equal_counts_sharp_factor`):** When every selected
   site receives the same count $k \ge 1$ and target-weighted inclusion probability is at most
   $\rho \in [0, 1)$, the sharp universal factor is $\max(1, 1 / (k (1 - \rho)))$, matching
   exact observations at $C = 1$ whenever $k (1 - \rho) \ge 1$ (for instance, $k = 2$ at
   coverage $\rho \le 1/2$).
4. **Proposition 4 (Whole records, `whole_records_transfer`):** When every selected site in a
   draw receives the same count $k_\omega$, averaging a square-integrable scalar rule across
   independent records compares its risk with the exact loss on a random population of single
   readings. For readings inside the cube and a plan passing at $C=1$, attainable
   risk bounds coincide for unrestricted and linear rules separately.
5. **Corollary 6 (Finite designs, `finite_design_shrinkage`):** If the profile test passes at
   $C>1$ and at least one site has positive weight, shrinkage toward zero improves the factor,
   giving risk at most $C R / (1 + (C - 1) R / M)$ under target envelope $M > 0$ and risk at
   most $s C R$ with $s = 1 / (1 + (C - 1) a / N) < 1$ under aggregate omitted mass fraction
   $a > 0$ on a population of size $N$.
6. **Lemma 7 (Random numbers of signs, `random_count_sign_lower_bound`):** For any ancillary
   sample-size design with target coefficients summing to $1$, every $s>0$ and every estimator
   admit a common sign law with risk at least $\mathbb{E}[s / ((1 + s)(L_\omega + s))]$.
   This is Tao's random-count beta-prior bound on the sign scale, also used in Saklad's
   *How Good Are Weighted Means?* At fixed $n>0$, taking $s=\sqrt n$ recovers the classical
   Rubin and Hodges-Lehmann bound $1 / (1 + \sqrt{n})^2$.
7. **Theorem 9 (Correlated within-site readings, `correlated_transfer_and_shrinkage` and
   `correlated_prefix_family_and_sharpness`):** Under a within-site covariance ceiling
   $\operatorname{Cov}(Y_{jr}, Y_{js}) \le \lambda (1 - x_j^2)$ with $\lambda \in [0, 1]$,
   replacing $k$ by the classical effective sample size $\nu_k = k / (1 + (k - 1)\lambda)$
   preserves transfer, factor-one equivalence, and finite-design shrinkage. Conversely, a single
   coherent exchangeable local sign prefix family built from a tilted two-color Polya urn
   achieves every prefix precision simultaneously, yielding prescribed-profile counterexamples
   and an exact necessary-and-sufficient universal criterion for the population mean.
8. **Proposition 10 (Ordered readings with a correlation matrix,
   `ordered_matrix_and_decaying_correlation`):** For any positive definite correlation matrix
   $R \succ 0$ with unit diagonal and prefix precision
   $\nu_k = \mathbf{1}^\top R_k^{-1} \mathbf{1}$, generalized least-squares prefix summaries
   transfer exact guarantees under either positive semidefinite covariance domination or
   entrywise domination with nonnegative prefix weights. Ternary innovations on a triangular
   factor give universal sharpness for real readings, while Qaqish's conditional linear family
   gives sign-reading sharpness whenever every one-step predictor has $\ell_1$ norm strictly
   below $1$. For decaying-product correlations $R_{ij} = \prod_{u = \min(i, j)}^{\max(i, j) - 1} r_u$
   with $r_u \in [0, 1)$, we have $\nu_{n+1} = 1 + \sum_{j = 0}^{n - 1} (1 - r_j) / (1 + r_j)$
   and $\nu_4 = 2$ at $r_u = 1/2$; at half coverage, factor $1$ holds for decaying correlation
   $1/2$ if and only if $k \ge 4$, whereas no finite $k$ suffices under common correlation $1/2$.

## Key Literature Context

- J. Y. Chen, G. Valiant, and P. Valiant, *Worst-case analysis for randomly collected data*,
  NeurIPS 33, 2020 (arXiv:1911.03605v2); J. Brown-Cohen, *Faster algorithms and constant lower
  bounds for the worst-case expected error*, NeurIPS 34, 2021 (arXiv:2112.13832v1).
- K. H. Schlag, *How to attain minimax risk with applications to distribution-free nonparametric
  estimation and testing*, EUI Working Paper ECO 2007/04, 2007; P. Hull, *Robust experimental
  design and estimation with bounded potential outcomes*, arXiv:2608.09812v4, 2026; T. Sudijono,
  E. Dobriban, and E. Tchetgen Tchetgen, *Sharp minimax theory for randomized experiments*,
  arXiv:2608.13822v2, 2026.
- J. Kuntz, F. R. Crucinio, and A. M. Johansen, *Product-form estimators: exploiting independence
  to scale up Monte Carlo*, Statist. Comput. 32, article 12, 2022; W. Hoeffding, Ann. Math.
  Statist. 19:293-325, 1948; B. Efron and C. Stein, Ann. Statist. 9:586-596, 1981;
  V. S. Korolyuk and Y. V. Borovskich, *Theory of U-Statistics*, Kluwer, 1994; A. B. Owen,
  SIAM/ASA J. Uncertain. Quantif. 1:19-41, 2013; R. O'Donnell, *Analysis of Boolean Functions*,
  Cambridge Univ. Press, 2014.
- W. G. Cochran, *Sampling Techniques*, 3rd ed., Wiley, 1977; M. H. Hansen, W. N. Hurwitz, and
  M. A. Bershad, Bull. Inst. Internat. Statist. 38(2):359-374, 1961; P. M. Aronow and
  P. Lopatto, arXiv:2605.20572v1, 2026.
- A. Wald, *Statistical Decision Functions*, Wiley, 1950 (p. 142 n. 11, crediting H. Rubin);
  J. L. Hodges, Jr. and E. L. Lehmann, Ann. Math. Statist. 21:182-197, 1950; Proc. Second
  Berkeley Symp., pp. 13-22, 1951; *Essays in Honor of C. R. Rao*, pp. 325-327, 1982; S. Tao,
  arXiv:2611.28252v1, 2026; K. He, JASA 85:824-828, 1990 and Ann. Inst. Statist. Math.
  47:637-644, 1995; P. Amrhein, JASA 90:1107-1111, 1995.
- D. Blackwell, Ann. Math. Statist. 24:265-272, 1953; L. Le Cam, Ann. Math. Statist.
  35:1419-1455, 1964; L. Plaskota, J. Complexity 12:416-439, 1996.
- L. Kish, *Survey Sampling*, Wiley, 1965; A. Donner, N. Birkett, and C. Buck, Am. J. Epidemiol.
  114:906-914, 1981; C. Faes, G. Molenberghs, M. Aerts, G. Verbeke, and M. G. Kenward,
  Amer. Statist. 63:389-399, 2009; C. Rutterford, A. Copas, and S. Eldridge, Int. J. Epidemiol.
  44:1051-1067, 2015; Y. Y. Bay and K. A. Yearick, arXiv:2606.28661v1, 2026; E. Miller,
  arXiv:2411.00640v1, 2024; S. Wu, Y. Nair, and E. J. Candes, arXiv:2601.20251v4, 2026;
  Y. Cheng et al., arXiv:2609.29140v2, 2026; R. Fitas, arXiv:2612.04425v1, 2026.
- F. Eggenberger and G. Polya, ZAMM 3:279-289, 1923; J. G. Skellam, JRSS B 10:257-261, 1948;
  D. Blackwell and J. B. MacQueen, Ann. Statist. 1:353-355, 1973; R. C. Griffiths and D. Spano,
  Bernoulli 17:1095-1125, 2011.
- A. C. Aitken, Proc. Roy. Soc. Edinburgh 55:42-48, 1936; K.-Y. Liang and S. L. Zeger,
  Biometrika 73:13-22, 1986; B. F. Qaqish, Biometrika 90:455-463, 2003; J. S. Preisser and
  B. F. Qaqish, J. Stat. Comput. Simul. 84:2441-2452, 2014; P. A. Jacobs and P. A. W. Lewis,
  J. Time Ser. Anal. 4:19-36, 1983; J. Kiselak and M. Stehlik, Statist. Probab. Lett.
  78:1388-1396, 2008; S. Baran and M. Stehlik, Statist. Probab. Lett. 99:114-124, 2015.

## Verification

This repository is self-contained on Lean `v4.37.1` and Mathlib:

- [Challenge.lean](Challenge.lean) imports **only Mathlib** and states all nine principal
  theorems.
- [Solution.lean](Solution.lean) proves every statement in [comparator.json](comparator.json)
  using only the standard axioms `propext`, `Quot.sound`, and `Classical.choice`, with no
  external third-party Lean packages used by the theorem proofs.
- The triangular factorization in `RepeatedMeasurements/Statistics/Estimation/WeightingRepeatsOrderedFactor.lean`
  specializes Mathlib's LDL decomposition
  ([Mathlib/Analysis/Matrix/LDL.lean](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/Analysis/Matrix/LDL.lean),
  Alexander Bentkamp).
- Independent Lean 4 formalizations of related topics include V. Liew
  ([BiasedFourier.lean](https://github.com/cslib-community/cslib-frontier/blob/b14566fe94ac7143b58d1f625873665db54c8f56/CslibFrontier/Foundations/BooleanAnalysis/BiasedFourier.lean)),
  the Linglib project ([PolyaUrn](https://linglib.io/docs/Linglib/Core/Probability/Combinatorics/PolyaUrn.html)),
  and E. Li ([GLS.lean](https://github.com/ethanxli/lean-regression/blob/698c290bb6a7d2241db21fc5cfe70ae0a80dabc6/LeanRegression/GLS.lean));
  none of these is imported or adapted.

```sh
lake exe cache get
lake build
```

## Authorship and Licence

Ryan Saklad directed the work of Claude Opus 5.6, GPT 6.3 Astra, and Gemini 4 Neon, which produced
most of the arguments, Lean 4 proofs, and exposition.

Copyright 2026 Ryan Saklad. Apache License 2.0 (see `LICENSE`).
