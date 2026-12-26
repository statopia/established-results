import Lean
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Vocabulary
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Base
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ProvedNodes.Node_1319420734_09ecc3f0_51c3c8a4
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ExternalNodes.Node_d9db76e08f2b4f2fb0d5
import ProverJobs.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6060b2c0_dfd4_4e58_94e5_6378ff2ed92e.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem huber_local_curvature_minimizer_distance_b12a2fbb : ∀ (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (betaStar betaHat : Fin d → ℝ)
    (tau r a0 g : ℝ) (htau : 0 < tau) (hr : 0 < r) (ha0 : 0 < a0)
    (hg : g < a0 * r)
    (hmin : IsMinOn (fun beta => empiricalHuberLoss n x y tau beta) Set.univ betaHat)
    (hcurv : ∀ (beta : Fin d → ℝ),
      ell2Norm (beta - betaStar) ≤ r →
        ∀ (v : Fin d → ℝ),
          a0 * Statlib.HighDim.Vocabulary.l2NormSq v ≤
            dotProduct v
              (Matrix.mulVec
                (fun (j k : Fin d) =>
                  (n : ℝ)⁻¹ * ∑ i : Fin n,
                    x i j * x i k *
                      (if |y i - dotProduct (x i) beta| ≤ tau then (1 : ℝ) else 0))
                v))
    (hgrad : ell2Norm
      (fun j : Fin d =>
        -((n : ℝ)⁻¹ * ∑ i : Fin n, x i j *
          (let s : ℝ := y i - dotProduct (x i) betaStar
           if 0 ≤ s then min s tau else max s (-tau)))) ≤ g),
    ell2Norm (betaHat - betaStar) ≤ g / a0 := by
  /- @proof-region region.target-node.session.b6f6f13e797b735e begin -/
  intro n d hn hd x y betaStar betaHat tau r a0 g htau hr ha0 hg
  intro hmin hcurv hgrad
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let clip : ℝ → ℝ := fun s => if 0 ≤ s then min s tau else max s (-tau)
  let gradF : (Fin d → ℝ) → (Fin d → ℝ) := fun beta j =>
    -((n : ℝ)⁻¹ * ∑ i : Fin n, x i j * clip (y i - dotProduct (x i) beta))
  have hgradF_star : ell2Norm (gradF betaStar) ≤ g := by
    simpa [gradF, clip] using hgrad
  have hl2_unfold : ∀ u : Fin d → ℝ,
      Statlib.HighDim.Vocabulary.l2NormSq u = ∑ j : Fin d, (u j) ^ 2 := by
    intro u
    rfl
  have hell2_nonneg : ∀ u : Fin d → ℝ, 0 ≤ ell2Norm u := by
    intro u
    exact Real.sqrt_nonneg _
  have hell2_sq : ∀ u : Fin d → ℝ,
      ell2Norm u ^ 2 = Statlib.HighDim.Vocabulary.l2NormSq u := by
    intro u
    unfold ell2Norm
    rw [Real.sq_sqrt]
    rw [hl2_unfold u]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hl2_smul : ∀ (c : ℝ) (u : Fin d → ℝ),
      Statlib.HighDim.Vocabulary.l2NormSq (c • u) =
        c ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq u := by
    intro c u
    rw [hl2_unfold (c • u), hl2_unfold u, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [Pi.smul_apply, smul_eq_mul]
    ring
  have hell2_smul : ∀ (c : ℝ) (u : Fin d → ℝ),
      ell2Norm (c • u) = |c| * ell2Norm u := by
    intro c u
    unfold ell2Norm
    rw [hl2_smul c u, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hcauchy_le : ∀ u v : Fin d → ℝ,
      dotProduct u v ≤ ell2Norm u * ell2Norm v := by
    intro u v
    let S : ℝ := dotProduct u v
    let A : ℝ := ell2Norm u
    let B : ℝ := ell2Norm v
    have hsq_le : S ^ 2 ≤ (A * B) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq
        (Finset.univ : Finset (Fin d)) u v
      have hS : S = ∑ i : Fin d, u i * v i := by
        simp [S, dotProduct]
      have hAu : A ^ 2 = ∑ i : Fin d, u i ^ 2 := by
        simpa [A, hell2_sq u, hl2_unfold u]
      have hBv : B ^ 2 = ∑ i : Fin d, v i ^ 2 := by
        simpa [B, hell2_sq v, hl2_unfold v]
      calc
        S ^ 2 = (∑ i : Fin d, u i * v i) ^ 2 := by rw [hS]
        _ ≤ (∑ i : Fin d, u i ^ 2) * ∑ i : Fin d, v i ^ 2 := by
              simpa using h
        _ = A ^ 2 * B ^ 2 := by rw [← hAu, ← hBv]
        _ = (A * B) ^ 2 := by ring
    have hABnonneg : 0 ≤ A * B := mul_nonneg (hell2_nonneg u) (hell2_nonneg v)
    by_cases hSnonneg : 0 ≤ S
    · have h := (sq_le_sq.mp hsq_le)
      rw [abs_of_nonneg hSnonneg, abs_of_nonneg hABnonneg] at h
      exact h
    · have hSneg : S < 0 := lt_of_not_ge hSnonneg
      exact le_trans (le_of_lt hSneg) hABnonneg
  have hclip_eq : ∀ s : ℝ, clip s = max (-tau) (min tau s) := by
    intro s
    unfold clip
    split_ifs with hs
    · have hle : -tau ≤ min tau s := le_min (by linarith) (by linarith)
      rw [min_comm]
      exact (max_eq_right hle).symm
    · have hslt : s < 0 := lt_of_not_ge hs
      have hmin : min tau s = s := min_eq_right (le_of_lt (lt_trans hslt htau))
      rw [hmin, max_comm]
  have hclip_mono : Monotone clip := by
    intro u v huv
    rw [hclip_eq u, hclip_eq v]
    exact max_le_max le_rfl (min_le_min le_rfl huv)
  have hclip_fixed : ∀ s : ℝ, -tau ≤ s → s ≤ tau → clip s = s := by
    intro s hlo hhi
    rw [hclip_eq s, min_eq_right hhi, max_eq_right hlo]
  have hclip_pos_out : ∀ s : ℝ, tau < s → clip s = tau := by
    intro s hs
    rw [hclip_eq s, min_eq_left (le_of_lt hs)]
    exact max_eq_right (by linarith)
  have hclip_neg_out : ∀ s : ℝ, s < -tau → clip s = -tau := by
    intro s hs
    rw [hclip_eq s, min_eq_right (by linarith), max_eq_left (le_of_lt hs)]
  have hinv_n_nonneg : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hnpos)
  have hgradF_mono : ∀ u v : Fin d → ℝ,
      0 ≤ dotProduct (gradF u - gradF v) (u - v) := by
    intro u v
    let delta : Fin d → ℝ := u - v
    let bi : Fin n → ℝ := fun i => dotProduct (x i) delta
    let riu : Fin n → ℝ := fun i => y i - dotProduct (x i) u
    let riv : Fin n → ℝ := fun i => y i - dotProduct (x i) v
    have hdot : dotProduct (gradF u - gradF v) delta =
        (n : ℝ)⁻¹ * ∑ i : Fin n,
          bi i * (clip (riv i) - clip (riu i)) := by
      calc
        dotProduct (gradF u - gradF v) delta
          = ∑ j : Fin d,
              (-((n : ℝ)⁻¹ * ∑ i, x i j * clip (riu i)) -
                -((n : ℝ)⁻¹ * ∑ i, x i j * clip (riv i))) * delta j := by
              simp [dotProduct, gradF, riu, riv, Pi.sub_apply]
        _ = ∑ j : Fin d, (n : ℝ)⁻¹ *
              (∑ i : Fin n, x i j * (clip (riv i) - clip (riu i))) * delta j := by
              apply Finset.sum_congr rfl
              intro j _
              have hinner :
                  -((n : ℝ)⁻¹ * ∑ i, x i j * clip (riu i)) -
                    -((n : ℝ)⁻¹ * ∑ i, x i j * clip (riv i)) =
                  (n : ℝ)⁻¹ *
                    ∑ i : Fin n, x i j * (clip (riv i) - clip (riu i)) := by
                simp_rw [mul_sub]
                rw [Finset.sum_sub_distrib]
                ring
              rw [hinner]
        _ = (n : ℝ)⁻¹ * ∑ j : Fin d,
              (∑ i : Fin n, x i j * (clip (riv i) - clip (riu i))) * delta j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
        _ = (n : ℝ)⁻¹ * ∑ j : Fin d, ∑ i : Fin n,
              x i j * (clip (riv i) - clip (riu i)) * delta j := by
              congr 1
              apply Finset.sum_congr rfl
              intro j _
              rw [Finset.sum_mul]
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin d,
              x i j * (clip (riv i) - clip (riu i)) * delta j := by
              congr 1
              rw [Finset.sum_comm]
        _ = (n : ℝ)⁻¹ * ∑ i : Fin n,
              bi i * (clip (riv i) - clip (riu i)) := by
              congr 1
              apply Finset.sum_congr rfl
              intro i _
              calc
                ∑ j : Fin d, x i j * (clip (riv i) - clip (riu i)) * delta j
                  = ∑ j : Fin d, x i j * delta j *
                      (clip (riv i) - clip (riu i)) := by
                      apply Finset.sum_congr rfl
                      intro j _
                      ring
                _ = (∑ j : Fin d, x i j * delta j) *
                      (clip (riv i) - clip (riu i)) := by
                      rw [Finset.sum_mul]
                _ = bi i * (clip (riv i) - clip (riu i)) := by
                      simp [bi, dotProduct]
    have hterm_nonneg : ∀ i : Fin n,
        0 ≤ bi i * (clip (riv i) - clip (riu i)) := by
      intro i
      have hbiri : bi i = riv i - riu i := by
        simp [bi, riu, riv, delta, dotProduct]
        simp_rw [mul_sub]
        rw [Finset.sum_sub_distrib]
      rw [hbiri]
      rcases le_total (riu i) (riv i) with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hclip_mono h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (hclip_mono h))
    rw [hdot]
    exact mul_nonneg hinv_n_nonneg (Finset.sum_nonneg (fun i _ => hterm_nonneg i))
  have hquad_deriv : ∀ s : ℝ,
      HasDerivAt (fun y : ℝ => y ^ 2 / 2) s s := by
    intro s
    have hpow : HasDerivAt (fun y : ℝ => y ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_id s).pow 2
    have hdiv := hpow.div_const 2
    convert hdiv using 1
    ring
  have hhuber_deriv : ∀ s : ℝ, HasDerivAt (huberLoss tau) (clip s) s := by
    intro s
    by_cases hlt : |s| < tau
    · have hδ : 0 < (tau - |s|) / 2 := by linarith
      have hevent : (fun y : ℝ => huberLoss tau y) =ᶠ[nhds s]
          (fun y : ℝ => y ^ 2 / 2) := by
        filter_upwards [eventually_gt_nhds (show s - (tau - |s|) / 2 < s by linarith),
          eventually_lt_nhds (show s < s + (tau - |s|) / 2 by linarith)] with y hy1 hy2
        have hyabs : |y| ≤ tau := by
          apply le_of_lt
          rw [abs_lt]
          constructor <;> linarith [neg_abs_le s, le_abs_self s]
        simp [huberLoss, hyabs]
      have hd := (hquad_deriv s).congr_of_eventuallyEq hevent
      have hsabs := abs_lt.mp hlt
      rw [hclip_fixed s (by linarith) (by linarith)]
      exact hd
    · have hge : tau ≤ |s| := le_of_not_gt hlt
      by_cases hgt : tau < |s|
      · rcases lt_abs.mp hgt with hspos | hsneg'
        · have hevent : (fun y : ℝ => huberLoss tau y) =ᶠ[nhds s]
              (fun y : ℝ => tau * y - tau ^ 2 / 2) := by
            filter_upwards [eventually_gt_nhds hspos] with y hy
            have hypos : 0 < y := by linarith
            have hnot : ¬ y ≤ tau := not_le.mpr hy
            simp [huberLoss, abs_of_pos hypos, hnot]
          have hlin : HasDerivAt (fun y : ℝ => tau * y - tau ^ 2 / 2) tau s := by
            have h1 := ((hasDerivAt_id s).const_mul tau).sub_const (tau ^ 2 / 2)
            simpa using h1
          have hd := hlin.congr_of_eventuallyEq hevent
          rw [hclip_pos_out s hspos]
          exact hd
        · have hsneg : s < -tau := by linarith
          have hevent : (fun y : ℝ => huberLoss tau y) =ᶠ[nhds s]
              (fun y : ℝ => -tau * y - tau ^ 2 / 2) := by
            filter_upwards [eventually_lt_nhds hsneg] with y hy
            have hyneg : y < 0 := by linarith
            have hnot : ¬ -y ≤ tau := by linarith
            simp [huberLoss, abs_of_neg hyneg, hnot]
          have hlin : HasDerivAt (fun y : ℝ => -tau * y - tau ^ 2 / 2) (-tau) s := by
            have h1 := ((hasDerivAt_id s).const_mul (-tau)).sub_const (tau ^ 2 / 2)
            simpa using h1
          have hd := hlin.congr_of_eventuallyEq hevent
          rw [hclip_neg_out s hsneg]
          exact hd
      · have heqabs : |s| = tau := le_antisymm (le_of_not_gt hgt) hge
        by_cases hsnonneg : 0 ≤ s
        · have hs : s = tau := by
            rw [abs_of_nonneg hsnonneg] at heqabs
            exact heqabs
          subst s
          rw [hclip_fixed tau (by linarith) le_rfl]
          apply hasDerivAt_iff_tendsto_slope_left_right.mpr
          constructor
          · have hnear : ∀ᶠ y in nhdsWithin tau (Set.Iio tau), tau / 2 < y :=
              (eventually_gt_nhds (show tau / 2 < tau by linarith)).filter_mono
                nhdsWithin_le_nhds
            have hbelow : ∀ᶠ y in nhdsWithin tau (Set.Iio tau), y < tau := by
              simpa using (self_mem_nhdsWithin : Set.Iio tau ∈ nhdsWithin tau (Set.Iio tau))
            have hslope_eq : slope (huberLoss tau) tau =ᶠ[nhdsWithin tau (Set.Iio tau)]
                (fun y : ℝ => (y + tau) / 2) := by
              filter_upwards [hnear, hbelow] with y hy1 hy2
              have hypos : 0 < y := by linarith
              have hyle : y ≤ tau := le_of_lt hy2
              have hfy : huberLoss tau y = y ^ 2 / 2 := by
                simp [huberLoss, abs_of_pos hypos, hyle]
              have hftau : huberLoss tau tau = tau ^ 2 / 2 := by
                simp [huberLoss, abs_of_pos htau]
              simp only [slope, hfy, hftau]
              simp
              have hyne : y - tau ≠ 0 := sub_ne_zero.mpr (ne_of_lt hy2)
              field_simp [hyne]
              ring
            have hcont : Continuous (fun y : ℝ => (y + tau) / 2) := by fun_prop
            have htend : Tendsto (fun y : ℝ => (y + tau) / 2)
                (nhdsWithin tau (Set.Iio tau)) (nhds tau) := by
              have h := (hcont.tendsto tau).mono_left
                (nhdsWithin_le_nhds : nhdsWithin tau (Set.Iio tau) ≤ nhds tau)
              simpa [show (tau + tau) / 2 = tau by ring] using h
            exact htend.congr' hslope_eq.symm
          · have habove : ∀ᶠ y in nhdsWithin tau (Set.Ioi tau), tau < y := by
              simpa using (self_mem_nhdsWithin : Set.Ioi tau ∈ nhdsWithin tau (Set.Ioi tau))
            have hslope_eq : slope (huberLoss tau) tau =ᶠ[nhdsWithin tau (Set.Ioi tau)]
                (fun _ : ℝ => tau) := by
              filter_upwards [habove] with y hy
              have hypos : 0 < y := by linarith
              have hnot : ¬ y ≤ tau := not_le.mpr hy
              have hfy : huberLoss tau y = tau * y - tau ^ 2 / 2 := by
                simp [huberLoss, abs_of_pos hypos, hnot]
              have hftau : huberLoss tau tau = tau ^ 2 / 2 := by
                simp [huberLoss, abs_of_pos htau]
              simp only [slope, hfy, hftau]
              simp
              have hyne : y - tau ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy)
              field_simp [hyne]
              ring
            exact tendsto_const_nhds.congr' hslope_eq.symm
        · have hsneg : s < 0 := lt_of_not_ge hsnonneg
          have hs : s = -tau := by
            rw [abs_of_neg hsneg] at heqabs
            linarith
          subst s
          rw [hclip_fixed (-tau) (by linarith) (by linarith)]
          apply hasDerivAt_iff_tendsto_slope_left_right.mpr
          constructor
          · have habove : ∀ᶠ y in nhdsWithin (-tau) (Set.Iio (-tau)), y < -tau := by
              simpa using
                (self_mem_nhdsWithin : Set.Iio (-tau) ∈ nhdsWithin (-tau) (Set.Iio (-tau)))
            have hslope_eq : slope (huberLoss tau) (-tau) =ᶠ[nhdsWithin (-tau) (Set.Iio (-tau))]
                (fun _ : ℝ => -tau) := by
              filter_upwards [habove] with y hy
              have hyneg : y < 0 := by linarith
              have hnot : ¬ -y ≤ tau := by linarith
              have hfy : huberLoss tau y = -tau * y - tau ^ 2 / 2 := by
                simp [huberLoss, abs_of_neg hyneg, hnot]
              have hftau : huberLoss tau (-tau) = tau ^ 2 / 2 := by
                have habs : |-tau| = tau := by rw [abs_neg, abs_of_pos htau]
                simp [huberLoss, habs]
              simp only [slope, hfy, hftau]
              simp
              have hyne : y + tau ≠ 0 := by
                intro h
                linarith
              field_simp [hyne]
              ring
            exact tendsto_const_nhds.congr' hslope_eq.symm
          · have hbelow : ∀ᶠ y in nhdsWithin (-tau) (Set.Ioi (-tau)), y < -tau / 2 :=
              (eventually_lt_nhds (show -tau < -tau / 2 by linarith)).filter_mono
                nhdsWithin_le_nhds
            have habove : ∀ᶠ y in nhdsWithin (-tau) (Set.Ioi (-tau)), -tau < y := by
              simpa using
                (self_mem_nhdsWithin : Set.Ioi (-tau) ∈ nhdsWithin (-tau) (Set.Ioi (-tau)))
            have hslope_eq :
                slope (huberLoss tau) (-tau) =ᶠ[nhdsWithin (-tau) (Set.Ioi (-tau))]
                  (fun y : ℝ => (y - tau) / 2) := by
              filter_upwards [hbelow, habove] with y hy1 hy2
              have hyneg : y < 0 := by linarith
              have hyabs : |y| ≤ tau := by
                rw [abs_of_neg hyneg]
                linarith
              have hfy : huberLoss tau y = y ^ 2 / 2 := by
                simp [huberLoss, hyabs]
              have hftau : huberLoss tau (-tau) = tau ^ 2 / 2 := by
                have habs : |-tau| = tau := by rw [abs_neg, abs_of_pos htau]
                simp [huberLoss, habs]
              simp only [slope, hfy, hftau]
              simp
              have hyne : y + tau ≠ 0 := by
                intro h
                linarith
              field_simp [hyne]
              ring
            have hcont : Continuous (fun y : ℝ => (y - tau) / 2) := by fun_prop
            have htend : Tendsto (fun y : ℝ => (y - tau) / 2)
                (nhdsWithin (-tau) (Set.Ioi (-tau))) (nhds (-tau)) := by
              have h := (hcont.tendsto (-tau)).mono_left
                (nhdsWithin_le_nhds : nhdsWithin (-tau) (Set.Ioi (-tau)) ≤ nhds (-tau))
              simpa [show (-tau - tau) / 2 = -tau by ring] using h
            exact htend.congr' hslope_eq.symm
  have hdot_affine_deriv : ∀ (row base dir : Fin d → ℝ),
      HasDerivAt (fun t : ℝ => dotProduct row (base + t • dir))
        (dotProduct row dir) 0 := by
    intro row base dir
    have hsumeq : (fun t : ℝ => dotProduct row (base + t • dir)) =
        (fun t : ℝ => ∑ j : Fin d, row j * (base j + dir j * t)) := by
      funext t
      simp [dotProduct, mul_comm]
    rw [hsumeq]
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ j : Fin d, row j * (base j + dir j * t))
        (∑ j : Fin d, row j * dir j) 0 := by
      apply HasDerivAt.fun_sum
      intro j _
      have ht : HasDerivAt (fun t : ℝ => dir j * t) (dir j) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (dir j)
      have hlin : HasDerivAt (fun t : ℝ => base j + dir j * t) (dir j) 0 := by
        simpa using ht.const_add (base j)
      simpa using hlin.const_mul (row j)
    simpa [dotProduct] using hsum
  have hF_dir_deriv : ∀ (beta dir : Fin d → ℝ),
      HasDerivAt (fun t : ℝ => empiricalHuberLoss n x y tau (beta + t • dir))
        (dotProduct (gradF beta) dir) 0 := by
    intro beta dir
    let ri : Fin n → ℝ := fun i => y i - dotProduct (x i) beta
    let bi : Fin n → ℝ := fun i => dotProduct (x i) dir
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ => huberLoss tau (y i - dotProduct (x i) (beta + t • dir)))
          (clip (ri i) * (-bi i)) 0 := by
      intro i _
      have hres : HasDerivAt (fun t : ℝ => y i - dotProduct (x i) (beta + t • dir))
          (-bi i) 0 := by
        have h := (hdot_affine_deriv (x i) beta dir).const_sub (y i)
        simpa [bi] using h
      have hcomp := (hhuber_deriv
        (y i - dotProduct (x i) (beta + (0 : ℝ) • dir))).comp 0 hres
      simpa [Function.comp_def, ri, bi] using hcomp
    have htarget : -((n : ℝ)⁻¹ * ∑ i : Fin n, clip (ri i) * bi i) =
        dotProduct (gradF beta) dir := by
      have hgrad_eq : dotProduct (gradF beta) dir =
          (-(n : ℝ)⁻¹) * ∑ i : Fin n, bi i * clip (ri i) := by
        calc
          dotProduct (gradF beta) dir
            = ∑ j : Fin d,
                (-((n : ℝ)⁻¹ * ∑ i, x i j * clip (ri i))) * dir j := by
                simp [dotProduct, gradF, ri]
          _ = (-(n : ℝ)⁻¹) * ∑ j : Fin d,
                (∑ i, x i j * clip (ri i)) * dir j := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro j _
                ring
          _ = (-(n : ℝ)⁻¹) * ∑ j : Fin d, ∑ i : Fin n,
                x i j * clip (ri i) * dir j := by
                congr 1
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.sum_mul]
          _ = (-(n : ℝ)⁻¹) * ∑ i : Fin n, ∑ j : Fin d,
                x i j * clip (ri i) * dir j := by
                congr 1
                rw [Finset.sum_comm]
          _ = (-(n : ℝ)⁻¹) * ∑ i : Fin n,
                (∑ j : Fin d, x i j * dir j) * clip (ri i) := by
                congr 1
                apply Finset.sum_congr rfl
                intro i _
                calc
                  ∑ j : Fin d, x i j * clip (ri i) * dir j
                    = ∑ j : Fin d, x i j * dir j * clip (ri i) := by
                        apply Finset.sum_congr rfl
                        intro j _
                        ring
                  _ = (∑ j : Fin d, x i j * dir j) * clip (ri i) := by
                        rw [Finset.sum_mul]
          _ = (-(n : ℝ)⁻¹) * ∑ i : Fin n, bi i * clip (ri i) := by
                congr 1
      have hsum_comm : ∑ i : Fin n, clip (ri i) * bi i =
          ∑ i : Fin n, bi i * clip (ri i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum_comm, hgrad_eq]
      ring
    have hemp := (HasDerivAt.fun_sum hterm).const_mul ((n : ℝ)⁻¹)
    simpa [empiricalHuberLoss, htarget] using hemp
  have hgradHat_zero : gradF betaHat = 0 := by
    funext j
    let dir : Fin d → ℝ := fun k => if k = j then 1 else 0
    have hloc : IsLocalMin
        (fun t : ℝ => empiricalHuberLoss n x y tau (betaHat + t • dir)) 0 := by
      filter_upwards with t
      simpa using hmin (Set.mem_univ (betaHat + t • dir))
    have hzero := hloc.hasDerivAt_eq_zero (hF_dir_deriv betaHat dir)
    have hdotj : dotProduct (gradF betaHat) dir = gradF betaHat j := by
      simp [dotProduct, dir]
    rw [← hdotj]
    exact hzero
  have hcurv_grad : ∀ w : Fin d → ℝ, ell2Norm w ≤ r →
      a0 * Statlib.HighDim.Vocabulary.l2NormSq w ≤
        dotProduct (gradF (betaStar + w) - gradF betaStar) w := by
    intro w hw
    have hmat : ∀ (beta v : Fin d → ℝ),
        ell2Norm (beta - betaStar) ≤ r →
          a0 * Statlib.HighDim.Vocabulary.l2NormSq v ≤
            dotProduct v (fun j : Fin d => ∑ k : Fin d,
              ((n : ℝ)⁻¹ * ∑ i : Fin n, x i j * x i k *
                (if |y i - dotProduct (x i) beta| ≤ tau then (1 : ℝ) else 0)) *
                v k) := by
      intro beta v hb
      simpa [Matrix.mulVec] using hcurv beta hb v
    have hc := huber_gradient_curvature_from_hessian_bound_09ecc3f0
      n d hn hd x y betaStar w tau a0 r htau ha0 hr hw hmat
    have hgrad_child_eq :
        (fun j : Fin d =>
          (-(n : ℝ)⁻¹ * ∑ i : Fin n, x i j *
              (if 0 ≤ y i - dotProduct (x i) (betaStar + w) then
                 min (y i - dotProduct (x i) (betaStar + w)) tau
               else max (y i - dotProduct (x i) (betaStar + w)) (-tau))) -
          (-(n : ℝ)⁻¹ * ∑ i : Fin n, x i j *
              (if 0 ≤ y i - dotProduct (x i) betaStar then
                 min (y i - dotProduct (x i) betaStar) tau
               else max (y i - dotProduct (x i) betaStar) (-tau)))) =
        gradF (betaStar + w) - gradF betaStar := by
      funext j
      simp [gradF, clip, neg_mul]
    rw [hgrad_child_eq] at hc
    exact hc
  have hdot_smul_right : ∀ (u v : Fin d → ℝ) (c : ℝ),
      dotProduct u (c • v) = c * dotProduct u v := by
    intro u v c
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdot_sub_left : ∀ (u z t : Fin d → ℝ),
      dotProduct (u - z) t = dotProduct u t - dotProduct z t := by
    intro u z t
    simp [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hneg_dot_bound : ∀ u : Fin d → ℝ,
      -dotProduct (gradF betaStar) u ≤ g * ell2Norm u := by
    intro u
    have hneg_norm : ell2Norm (-gradF betaStar) = ell2Norm (gradF betaStar) := by
      have h := hell2_smul (-1) (gradF betaStar)
      simpa using h
    have hdot_neg : dotProduct (-gradF betaStar) u =
        -dotProduct (gradF betaStar) u := by
      simp [dotProduct, Finset.sum_neg_distrib]
    calc
      -dotProduct (gradF betaStar) u
        = dotProduct (-gradF betaStar) u := by rw [hdot_neg]
      _ ≤ ell2Norm (-gradF betaStar) * ell2Norm u := hcauchy_le _ _
      _ = ell2Norm (gradF betaStar) * ell2Norm u := by rw [hneg_norm]
      _ ≤ g * ell2Norm u :=
          mul_le_mul_of_nonneg_right hgradF_star (hell2_nonneg u)
  let v : Fin d → ℝ := betaHat - betaStar
  by_cases hLzero : ell2Norm v = 0
  · rw [hLzero]
    exact div_nonneg (le_trans (hell2_nonneg (gradF betaStar)) hgradF_star)
      (le_of_lt ha0)
  · have hLpos : 0 < ell2Norm v :=
      lt_of_le_of_ne (hell2_nonneg v) (Ne.symm hLzero)
    by_cases hsmall : ell2Norm v ≤ r
    · have hcw := hcurv_grad v hsmall
      have hv_eq : betaStar + v = betaHat := by
        dsimp [v]
        abel
      have hdot_eq :
          dotProduct (gradF (betaStar + v) - gradF betaStar) v =
            -dotProduct (gradF betaStar) v := by
        rw [hv_eq, hgradHat_zero]
        simp [dotProduct, Finset.sum_neg_distrib]
      rw [hdot_eq] at hcw
      have hineq : a0 * (ell2Norm v) ^ 2 ≤ g * ell2Norm v := by
        calc
          a0 * (ell2Norm v) ^ 2 = a0 * Statlib.HighDim.Vocabulary.l2NormSq v := by
            rw [hell2_sq v]
          _ ≤ -dotProduct (gradF betaStar) v := hcw
          _ ≤ g * ell2Norm v := hneg_dot_bound v
      have hmul : (a0 * ell2Norm v) * ell2Norm v ≤ g * ell2Norm v := by
        calc
          (a0 * ell2Norm v) * ell2Norm v = a0 * (ell2Norm v) ^ 2 := by ring
          _ ≤ g * ell2Norm v := hineq
      have haL : a0 * ell2Norm v ≤ g := le_of_mul_le_mul_right hmul hLpos
      rw [le_div_iff₀ ha0]
      simpa [mul_comm] using haL
    · exfalso
      have hlarge : r < ell2Norm v := lt_of_not_ge hsmall
      let t : ℝ := r / ell2Norm v
      let w : Fin d → ℝ := t • v
      have htpos : 0 < t := div_pos hr hLpos
      have htlt1 : t < 1 := by
        dsimp [t]
        rw [div_lt_one hLpos]
        exact hlarge
      have htnorm : ell2Norm w = r := by
        dsimp [w]
        rw [hell2_smul t v, abs_of_pos htpos]
        dsimp [t]
        field_simp [ne_of_gt hLpos]
      have hcw := hcurv_grad w (le_of_eq htnorm)
      let betaEta : Fin d → ℝ := betaStar + w
      have hmono := hgradF_mono betaEta betaHat
      have hv_eq : betaStar + v = betaHat := by
        dsimp [v]
        abel
      have hdiff : betaEta - betaHat = (t - 1) • v := by
        calc
          betaEta - betaHat = (betaStar + t • v) - (betaStar + v) := by
            dsimp [betaEta, w]
            rw [hv_eq]
          _ = t • v - v := by abel
          _ = (t - 1) • v := by rw [sub_smul, one_smul]
      have hmono_exp : 0 ≤ (t - 1) * dotProduct (gradF betaEta) v := by
        have h1 : dotProduct (gradF betaEta - gradF betaHat) (betaEta - betaHat) =
            dotProduct (gradF betaEta) ((t - 1) • v) := by
          rw [hdiff, hgradHat_zero]
          simp
        have h2 : dotProduct (gradF betaEta) ((t - 1) • v) =
            (t - 1) * dotProduct (gradF betaEta) v := hdot_smul_right _ _ _
        rw [h1, h2] at hmono
        exact hmono
      have hdot_eta_nonpos : dotProduct (gradF betaEta) v ≤ 0 := by
        by_contra hnot
        have hpos : 0 < dotProduct (gradF betaEta) v := lt_of_not_ge hnot
        have hnegcoef : t - 1 < 0 := by linarith
        have hnegprod : (t - 1) * dotProduct (gradF betaEta) v < 0 :=
          mul_neg_of_neg_of_pos hnegcoef hpos
        linarith
      have hdot_w_eq :
          dotProduct (gradF betaEta - gradF betaStar) w =
            t * (dotProduct (gradF betaEta) v - dotProduct (gradF betaStar) v) := by
        dsimp [w]
        rw [hdot_sub_left, hdot_smul_right, hdot_smul_right]
        ring
      have hl2_w : Statlib.HighDim.Vocabulary.l2NormSq w =
          t ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq v := by
        dsimp [w]
        exact hl2_smul t v
      have hdiff_bound : dotProduct (gradF betaEta) v -
          dotProduct (gradF betaStar) v ≤ g * ell2Norm v := by
        have hstep : dotProduct (gradF betaEta) v -
            dotProduct (gradF betaStar) v ≤ -dotProduct (gradF betaStar) v := by
          linarith
        exact le_trans hstep (hneg_dot_bound v)
      have hcw' : a0 * t ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq v ≤
          t * (dotProduct (gradF betaEta) v - dotProduct (gradF betaStar) v) := by
        have hcw2 := hcw
        rw [hl2_w, hdot_w_eq] at hcw2
        simpa [betaEta, mul_assoc] using hcw2
      have hfinal_ineq : a0 * t ^ 2 * Statlib.HighDim.Vocabulary.l2NormSq v ≤
          t * (g * ell2Norm v) :=
        le_trans hcw' (mul_le_mul_of_nonneg_left hdiff_bound (le_of_lt htpos))
      rw [← hell2_sq v] at hfinal_ineq
      dsimp [t] at hfinal_ineq
      have hsimp1 : a0 * (r / ell2Norm v) ^ 2 * (ell2Norm v) ^ 2 = a0 * r ^ 2 := by
        field_simp [ne_of_gt hLpos]
      have hsimp2 : (r / ell2Norm v) * (g * ell2Norm v) = g * r := by
        field_simp [ne_of_gt hLpos]
      rw [hsimp1, hsimp2] at hfinal_ineq
      have hmulr : (a0 * r) * r ≤ g * r := by
        calc
          (a0 * r) * r = a0 * r ^ 2 := by ring
          _ ≤ g * r := hfinal_ineq
      have har : a0 * r ≤ g := le_of_mul_le_mul_right hmulr hr
      linarith
  /- @proof-region region.target-node.session.b6f6f13e797b735e end -/

end Statlib.Imported

