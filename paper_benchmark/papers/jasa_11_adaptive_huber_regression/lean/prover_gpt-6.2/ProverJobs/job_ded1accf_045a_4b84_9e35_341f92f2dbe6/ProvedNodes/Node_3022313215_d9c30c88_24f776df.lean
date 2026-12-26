import Lean
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Vocabulary
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Base
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.ProvedNodes.Node_2306366995_dcf75175_2603ac99
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.ProvedNodes.Node_4215313671_3926b152_03b2e125

namespace PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem huber_deterministic_localization_d9c30c88 : ∀ (n d : ℕ) [NeZero n] [NeZero d]
    (L cl cu tau t C : ℝ)
    (hL : 0 < L) (hcl : 0 < cl) (hTau : 0 < tau) (ht : 0 < t)
    (hC : 32 * L ^ 2 / cl < C)
    (hSample : t / (n : ℝ) ≤ 1 / (C * (d : ℝ) ^ 2))
    (rows : Fin n → Fin d → ℝ) (y eps : Fin n → ℝ)
    (betaStar b : Fin d → ℝ)
    (hRows : ∀ (i : Fin n) (j : Fin d), |rows i j| ≤ L)
    (hGram : huberGramCondition rows cl cu)
    (hResponse : ∀ i : Fin n, y i = huberDot (rows i) betaStar + eps i)
    (hMin : IsMinOn (huberEmpiricalLoss tau rows y) Set.univ b)
    (hScore : ∀ j : Fin d,
      |(n : ℝ)⁻¹ * (∑ i : Fin n, (rows i j / L) * max (-1) (min 1 (eps i / tau)))| ≤
        2 * t / (n : ℝ))
    (hTail : (n : ℝ)⁻¹ * (∑ i : Fin n, if tau / 2 < |eps i| then (1 : ℝ) else 0) ≤
      9 * t / (n : ℝ)),
    huberLq 2 (b - betaStar) ≤
      4 * cl⁻¹ * L * Real.rpow (d : ℝ) (1 / 2) * tau * t / (n : ℝ) := by
  /- @proof-region region.target-node.session.760954936168a64f begin -/
  classical
  intro n d hn hd L cl cu tau t C hL hcl hTau ht hC hSample rows y eps betaStar b
    hRows hGram hResponse hMin hScore hTail
  have hnn : n ≠ 0 := hn.out
  have hdn : d ≠ 0 := hd.out
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : 1 ≤ (d : ℝ) := by
    exact_mod_cast (show 1 ≤ d by omega)
  have hCpos : 0 < C := lt_trans (by positivity) hC
  have hConst : 32 * L ^ 2 < C * cl := (div_lt_iff₀ hcl).mp hC
  have hSample' : (t / (n : ℝ)) * (C * (d : ℝ) ^ 2) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp hSample
  have hSmall : L ^ 2 * (d : ℝ) * (t / (n : ℝ)) < cl / 32 := by
    have hDsq : (d : ℝ) ≤ (d : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hd1) hdpos.le]
    have haux : C * (L ^ 2 * (d : ℝ) * (t / (n : ℝ))) ≤ L ^ 2 := by
      calc
        _ ≤ L ^ 2 * ((t / (n : ℝ)) * (C * (d : ℝ)^2)) := by
          have hh := mul_nonneg (sub_nonneg.mpr hDsq)
            (show 0 ≤ L^2 * (t / (n : ℝ)) * C by positivity)
          linarith only [hh]
        _ ≤ L ^ 2 := by simpa using mul_le_mul_of_nonneg_left hSample' (sq_nonneg L)
    apply (lt_of_mul_lt_mul_left ?_ hCpos.le)
    linarith only [haux, hConst]
  let S (v : Fin d → ℝ) : ℝ := ∑ j, (v j)^2
  let N (v : Fin d → ℝ) : ℝ := Real.sqrt (S v)
  let M : ℝ := L * Real.sqrt (d : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM2 : M^2 = L^2 * (d : ℝ) := by
    dsimp [M]
    rw [mul_pow, Real.sq_sqrt hdpos.le]
  have hS (v : Fin d → ℝ) : 0 ≤ S v := Finset.sum_nonneg fun j _ => sq_nonneg (v j)
  have hN (v : Fin d → ℝ) : 0 ≤ N v := Real.sqrt_nonneg _
  have hN2 (v : Fin d → ℝ) : (N v)^2 = S v := Real.sq_sqrt (hS v)
  have hDotSelf (v : Fin d → ℝ) : huberDot v v = S v := by
    simp only [huberDot, S, pow_two]
  have hSqBound (v : Fin d → ℝ) (a : ℝ) (hv : ∀ j, |v j| ≤ a) :
      S v ≤ (d : ℝ) * a^2 := by
    calc
      S v ≤ ∑ _j : Fin d, a^2 := by
        apply Finset.sum_le_sum
        intro j hj
        have ha := hv j
        have hp := abs_nonneg (v j)
        have hs := mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a + |v j| by linarith)
        rw [show (a - |v j|) * (a + |v j|) = a^2 - (v j)^2 by rw [← sq_abs (v j)]; ring] at hs
        linarith only [hs]
      _ = _ := by simp
  have hCS (u v : Fin d → ℝ) : |huberDot u v| ≤ N u * N v := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
    change (huberDot u v)^2 ≤ S u * S v at hc
    rw [← hN2 u, ← hN2 v, ← mul_pow, ← sq_abs (huberDot u v)] at hc
    by_contra! hh
    have hp := mul_nonneg (hN u) (hN v)
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < |huberDot u v| + N u * N v by linarith)]
  have hRowNorm (i : Fin n) : N (rows i) ≤ M := by
    have hh := hSqBound (rows i) L (hRows i)
    rw [← hN2, mul_comm (d : ℝ), ← hM2] at hh
    by_contra! hh'
    nlinarith [mul_pos (sub_pos.mpr hh') (show 0 < N (rows i) + M by linarith [hN (rows i)])]
  have hGramRows (v : Fin d → ℝ) :
      cl * S v ≤ (n : ℝ)⁻¹ * ∑ i, (huberDot (rows i) v)^2 := by
    have hh := (hGram.2 v).1
    rw [hDotSelf] at hh
    convert hh using 1
    simp only [huberDot, Matrix.mulVec, dotProduct, huberGram, pow_two, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm (f := fun (i : Fin n) (j : Fin d) => ∑ k : Fin d,
      (n : ℝ)⁻¹ * (rows i k * v k * (rows i j * v j)))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    apply Finset.sum_congr rfl
    intro i hi
    ring
  let F := huberEmpiricalLoss tau rows y
  let psi (z : ℝ) := max (-tau) (min tau z)
  let G (a : Fin d → ℝ) (j : Fin d) : ℝ :=
    -((n : ℝ)⁻¹) * ∑ i : Fin n, psi (y i - huberDot (rows i) a) * rows i j
  obtain ⟨hConv, hDiff⟩ := huber_empirical_differential_dcf75175 n d rows y tau hTau
  change ConvexOn ℝ Set.univ F at hConv
  change ∀ a, ∃ D : (Fin d → ℝ) →L[ℝ] ℝ,
    HasFDerivAt F D a ∧ ∀ v, D v = huberDot (G a) v at hDiff
  have hFd (a v : Fin d → ℝ) : fderiv ℝ F a v = huberDot (G a) v := by
    obtain ⟨D, hD, hp⟩ := hDiff a
    rw [hD.fderiv, hp]
  have hDifferentiable (a : Fin d → ℝ) : DifferentiableAt ℝ F a := by
    obtain ⟨D, hD, _⟩ := hDiff a
    exact hD.differentiableAt
  have hStation (v : Fin d → ℝ) : huberDot (G b) v = 0 := by
    obtain ⟨D, hD, hp⟩ := hDiff b
    have hloc : IsLocalMin F b := hMin.isLocalMin (by simp)
    rw [← hp, hloc.hasFDerivAt_eq_zero hD]
    rfl
  have hPsiScale (z : ℝ) : psi z = tau * max (-1) (min 1 (z / tau)) := by
    rw [mul_max_of_nonneg _ _ hTau.le, mul_min_of_nonneg _ _ hTau.le]
    have hz : tau * (z / tau) = z := by field_simp
    simp [psi, hz]
  have hDotAdd (a u v : Fin d → ℝ) :
      huberDot a (u + v) = huberDot a u + huberDot a v := by
    simp only [huberDot, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hDotSub (u v a : Fin d → ℝ) :
      huberDot (u - v) a = huberDot u a - huberDot v a := by
    simp only [huberDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hDotNeg (a v : Fin d → ℝ) : huberDot a (-v) = -huberDot a v := by
    simp [huberDot]
  have hDotSmul (a v : Fin d → ℝ) (s : ℝ) : huberDot a (s • v) = s * huberDot a v := by
    simp only [huberDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hResidual (v : Fin d → ℝ) (i : Fin n) :
      y i - huberDot (rows i) (betaStar + v) = eps i - huberDot (rows i) v := by
    rw [hResponse, hDotAdd]
    ring
  have hResidualStar (i : Fin n) : y i - huberDot (rows i) betaStar = eps i := by
    rw [hResponse]
    ring
  have hScoreG (j : Fin d) : |G betaStar j| ≤ 2 * L * tau * (t / (n : ℝ)) := by
    let q (i : Fin n) := max (-1 : ℝ) (min 1 (eps i / tau))
    have hscore : |(n : ℝ)⁻¹ * ∑ i, (rows i j / L) * q i| ≤ 2 * t / (n : ℝ) := hScore j
    have hg : G betaStar j = -(L * tau) * ((n : ℝ)⁻¹ * ∑ i, (rows i j / L) * q i) := by
      simp only [G, hResidualStar, hPsiScale, q]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      field_simp
      <;> ring
    rw [hg, abs_mul, abs_neg, abs_of_pos (mul_pos hL hTau)]
    calc
      _ ≤ L * tau * (2 * t / (n : ℝ)) := mul_le_mul_of_nonneg_left hscore (by positivity)
      _ = _ := by ring
  have hScoreNorm : N (G betaStar) ≤ 2 * M * tau * (t / (n : ℝ)) := by
    have hh := hSqBound _ _ hScoreG
    have hs := Real.sqrt_le_sqrt hh
    change N (G betaStar) ≤ _ at hs
    rw [Real.sqrt_mul hdpos.le, Real.sqrt_sq (by positivity)] at hs
    dsimp [M]
    linarith only [hs]
  have hPair (a v : Fin d → ℝ) : huberDot (G a) v =
      -((n : ℝ)⁻¹) * ∑ i, psi (y i - huberDot (rows i) a) * huberDot (rows i) v := by
    simp only [huberDot, G, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (f := fun (j : Fin d) (i : Fin n) =>
      (-((n : ℝ)⁻¹) * (psi (y i - ∑ k, rows i k * a k) * rows i j)) * v j)]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hPairDiff (v : Fin d → ℝ) : huberDot (G (betaStar + v) - G betaStar) v =
      (n : ℝ)⁻¹ * ∑ i, (psi (eps i) - psi (eps i - huberDot (rows i) v)) *
        huberDot (rows i) v := by
    simp only [hDotSub, hPair, hResidual, hResidualStar, sub_mul, Finset.sum_sub_distrib]
    ring
  let r : ℝ := tau / (2 * M)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrM : M * r = tau / 2 := by dsimp [r]; field_simp
  let I (i : Fin n) : ℝ := if tau / 2 < |eps i| then 1 else 0
  let B : ℝ := (n : ℝ)⁻¹ * ∑ i, I i
  have hB : B ≤ 9 * t / (n : ℝ) := hTail
  have hBM : B * M^2 ≤ cl / 2 := by
    have hb := mul_le_mul_of_nonneg_right hB (sq_nonneg M)
    rw [hM2] at hb ⊢
    refine hb.trans ?_
    have he : 9 * t / (n : ℝ) * (L^2 * (d : ℝ)) = 9 * (L^2 * (d : ℝ) * (t / (n : ℝ))) := by ring
    rw [he]
    linarith only [hSmall, hcl]
  have hPsiMono : Monotone psi := fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)
  have hPsiId (z : ℝ) (hz : |z| ≤ tau) : psi z = z := by
    obtain ⟨ha, hb⟩ := abs_le.mp hz
    simp only [psi, min_eq_right hb, max_eq_right ha]
  have hCurv (v : Fin d → ℝ) (hv : N v ≤ r) :
      (cl / 2) * (N v)^2 ≤ huberDot (G (betaStar + v) - G betaStar) v := by
    let u (i : Fin n) := huberDot (rows i) v
    let W := M^2 * (N v)^2
    have hAbs (i : Fin n) : |u i| ≤ M * N v :=
      (hCS (rows i) v).trans (mul_le_mul_of_nonneg_right (hRowNorm i) (hN v))
    have hTerm (i : Fin n) : u i ^ 2 - I i * W ≤ (psi (eps i) - psi (eps i - u i)) * u i := by
      have hnon : 0 ≤ (psi (eps i) - psi (eps i - u i)) * u i := by
        by_cases hi : 0 ≤ u i
        · exact mul_nonneg (sub_nonneg.mpr (hPsiMono (by linarith))) hi
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hPsiMono (by linarith))) (by linarith)
      by_cases hi : tau / 2 < |eps i|
      · have hs : (u i)^2 ≤ W := by
          have hh := mul_le_mul (hAbs i) (hAbs i) (abs_nonneg _) (mul_nonneg hM.le (hN v))
          simpa only [← pow_two, sq_abs, mul_pow, W] using hh
        simp only [I, if_pos hi, one_mul]
        exact (sub_nonpos.mpr hs).trans hnon
      · have heps : |eps i| ≤ tau / 2 := le_of_not_gt hi
        have hu : |u i| ≤ tau / 2 := (hAbs i).trans (hrM ▸ mul_le_mul_of_nonneg_left hv hM.le)
        have hres : |eps i - u i| ≤ tau := by
          have hh := abs_sub_le (eps i) 0 (u i)
          simp only [sub_zero, zero_sub, abs_neg] at hh
          linarith only [hh, heps, hu]
        rw [hPsiId _ (by linarith only [heps, hTau]), hPsiId _ hres]
        simp only [I, if_neg hi, zero_mul, sub_zero]
        ring_nf
        exact le_rfl
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => hTerm i)
      (inv_nonneg.mpr hnpos.le)
    rw [hPairDiff]
    change _ ≤ (n : ℝ)⁻¹ * ∑ i, (psi (eps i) - psi (eps i - u i)) * u i
    refine le_trans ?_ hsum
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hg := hGramRows v
    rw [← hN2] at hg
    change _ ≤ (n : ℝ)⁻¹ * ∑ i, u i ^ 2 at hg
    have hb := mul_le_mul_of_nonneg_right hBM (sq_nonneg (N v))
    change ((n : ℝ)⁻¹ * ∑ i, I i) * M^2 * (N v)^2 ≤ _ at hb
    dsimp only [W]
    linarith only [hg, hb]
  have hNsmul (v : Fin d → ℝ) (s : ℝ) (hs : 0 ≤ s) : N (s • v) = s * N v := by
    have hsum : S (s • v) = s^2 * S v := by
      simp only [S, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    dsimp only [N]
    rw [hsum, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs]
  let v := b - betaStar
  let eta : ℝ := if N v ≤ r then 1 else r / N v
  have hEtaPos : 0 < eta := by
    dsimp only [eta]
    split_ifs with hh
    · norm_num
    · exact div_pos hr (hr.trans (lt_of_not_ge hh))
  have hEtaLe : eta ≤ 1 := by
    dsimp only [eta]
    split_ifs with hh
    · exact le_rfl
    · have hvpos := hr.trans (lt_of_not_ge hh)
      exact (div_le_iff₀ hvpos).mpr (by linarith only [lt_of_not_ge hh])
  let w := eta • v
  have hwN : N w = eta * N v := hNsmul v eta hEtaPos.le
  have hwTrunc (hh : ¬ N v ≤ r) : N w = r := by
    rw [hwN]
    dsimp only [eta]
    rw [if_neg hh]
    field_simp [(hr.trans (lt_of_not_ge hh)).ne']
  have hwLe : N w ≤ r := by
    by_cases hh : N v ≤ r
    · simp [hwN, eta, hh]
    · exact (hwTrunc hh).le
  let Ds (a c : Fin d → ℝ) : ℝ :=
    (F a - F c - fderiv ℝ F c (a - c)) + (F c - F a - fderiv ℝ F a (c - a))
  have hDs (a c : Fin d → ℝ) : Ds a c = huberDot (G a - G c) (a - c) := by
    dsimp only [Ds]
    rw [hFd, hFd, show c - a = -(a - c) by abel, hDotNeg, hDotSub]
    ring
  have hSeg : Ds (betaStar + w) betaStar ≤ eta * Ds b betaStar :=
    statopia_math_node_4215313671_3926b152 d F betaStar b eta hConv hEtaPos hEtaLe
      (hDifferentiable _) (hDifferentiable _) (hDifferentiable _)
  have hSeg' : huberDot (G (betaStar + w) - G betaStar) w ≤ -huberDot (G betaStar) w := by
    rw [hDs, hDs, add_sub_cancel_left] at hSeg
    calc
      _ ≤ eta * huberDot (G b - G betaStar) v := hSeg
      _ = -huberDot (G betaStar) w := by
        dsimp only [w]
        rw [hDotSmul, hDotSub, hStation]
        ring
  have hQuad : (cl / 2) * (N w)^2 ≤ (2 * M * tau * (t / (n : ℝ))) * N w := calc
    _ ≤ huberDot (G (betaStar + w) - G betaStar) w := hCurv w hwLe
    _ ≤ -huberDot (G betaStar) w := hSeg'
    _ ≤ |huberDot (G betaStar) w| := neg_le_abs _
    _ ≤ N (G betaStar) * N w := hCS _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hScoreNorm (hN w)
  let R : ℝ := 4 * M * tau * (t / (n : ℝ)) / cl
  have hwR : N w ≤ R := by
    by_cases hh : N w = 0
    · rw [hh]
      dsimp only [R]
      positivity
    · have hwpos := lt_of_le_of_ne (hN w) (Ne.symm hh)
      have ha : ((cl / 2) * N w) * N w ≤ (2 * M * tau * (t / (n : ℝ))) * N w := by
        linarith only [hQuad]
      have hb := le_of_mul_le_mul_right ha hwpos
      apply (le_div_iff₀ hcl).mpr
      linarith only [hb]
  have hRr : R < r := by
    apply lt_of_mul_lt_mul_left _ hM.le
    rw [hrM, show M * R = 4 * (L^2 * (d : ℝ) * (t / (n : ℝ))) * tau / cl by
      dsimp only [R]
      rw [← hM2]
      ring]
    apply (div_lt_iff₀ hcl).mpr
    linarith only [mul_lt_mul_of_pos_right hSmall hTau, mul_pos hTau hcl]
  have hvLe : N v ≤ r := by
    by_contra hh
    exact (not_le_of_gt hRr) ((hwTrunc hh) ▸ hwR)
  have hvR : N v ≤ R := by
    rw [hwN, show eta = 1 by simp [eta, hvLe], one_mul] at hwR
    exact hwR
  change (∑ j : Fin d, (|v j| : ℝ) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
    4 * cl⁻¹ * L * (d : ℝ) ^ (1 / (2 : ℝ)) * tau * t / (n : ℝ)
  simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow]
  change N v ≤ _
  dsimp only [R, M] at hvR
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hvR
  /- @proof-region region.target-node.session.760954936168a64f end -/

end Statlib.Imported

