import Lean
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Vocabulary
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.Base
import ProverJobs.job_paper_e0836cda78ba4264a99f746c44209f17.ProvedNodes.Node_404251538_2fba7429_a75e92f1

namespace PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e0836cda78ba4264a99f746c44209f17.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem semicircle_stieltjes_quadratic_identity_b2c5c46b : ∀ (μ_sc : Measure ℝ)
    (hμ_sc : μ_sc = volume.withDensity (fun t : ℝ =>
      ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        Real.sqrt (max (4 - t ^ 2) (0 : ℝ)))))
    (m_sc : ℂ → ℂ)
    (hm_sc : ∀ z : ℂ, 0 < z.im →
      m_sc z = ∫ t : ℝ, ((t : ℂ) - z)⁻¹ ∂μ_sc)
    (z : ℂ) (hz : 0 < z.im),
    (m_sc z) ^ 2 + z * m_sc z + (1 : ℂ) = 0 := by
  /- @proof-region region.target-node.session.f146770c4be1082d begin -/
  intro μ_sc hμ_sc m_sc hm_sc z hz
  let Z : UpperHalfPlane := ⟨z, hz⟩
  have hm_eq : m_sc z = Statlib.RandomMatrix.Vocabulary.stieltjesTransform
      ⟨Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
        Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩ Z := by
    have hdens : (fun t : ℝ => ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        Real.sqrt (max (4 - t ^ 2) (0 : ℝ)))) =
        (fun t : ℝ => ENNReal.ofReal (if -2 ≤ t ∧ t ≤ 2 then
          Real.sqrt (4 - t ^ 2) / (2 * Real.pi) else 0)) := by
      funext t
      by_cases ht : -2 ≤ t ∧ t ≤ 2
      · rw [if_pos ht]
        have hmax : max (4 - t ^ 2) (0 : ℝ) = 4 - t ^ 2 := by
          apply max_eq_left
          nlinarith [ht.1, ht.2]
        rw [hmax]
        congr 1
        rw [div_eq_mul_inv]
        ring
      · rw [if_neg ht]
        have hnonpos : 4 - t ^ 2 ≤ 0 := by
          have h1 : t < -2 ∨ 2 < t := by
            by_contra h
            push_neg at h
            exact ht h
          rcases h1 with h | h <;> nlinarith
        rw [max_eq_right hnonpos, Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero]
    rw [hm_sc z hz, hμ_sc]
    simp only [Statlib.RandomMatrix.Vocabulary.stieltjesTransform,
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
      Statlib.RandomMatrix.Vocabulary.semicircleDensity]
    rw [hdens]
    simp [Z]
  let mF : ℂ → ℂ := fun w : ℂ =>
    ∫ t : ℝ, ((t : ℂ) - w)⁻¹ ∂Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  haveI hprob : IsProbabilityMeasure Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
    Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
  have h_ana : AnalyticOn ℂ mF {w : ℂ | 0 < w.im} := by
    simpa [mF] using
      (analytic_on_upper_half_plane_stieltjes_integral_2fba7429
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure)
  have h_large : ∃ R : ℝ, 0 < R ∧ ∀ w : ℂ, 0 < w.im → R < ‖w‖ →
      mF w ^ 2 + w * mF w + (1 : ℂ) = 0 := by
    rcases Statlib.RandomMatrix.stieltjesTransform_semicircleMeasure_eq_tsum_catalan with
      ⟨R₀, hR₀pos, hCat⟩
    refine ⟨max R₀ 3, ?_, ?_⟩
    · exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_right _ _)
    · intro w hw hRw
      let Z : UpperHalfPlane := ⟨w, hw⟩
      have hwR0 : R₀ ≤ ‖w‖ :=
        le_trans (le_max_left _ _) (le_of_lt hRw)
      have hm_series : mF w =
          -∑' j : ℕ, (catalan j : ℂ) / w ^ (2 * j + 1) := by
        have hst : mF w = Statlib.RandomMatrix.Vocabulary.stieltjesTransform
            ⟨Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
              Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure⟩ Z := by
          simp [mF, Statlib.RandomMatrix.Vocabulary.stieltjesTransform, Z]
        rw [hst]
        exact hCat Z hwR0
      have hwgt3 : (3 : ℝ) < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hRw
      have hwpos : (0 : ℝ) < ‖w‖ := lt_trans (by norm_num) hwgt3
      have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hwpos)
      let u : ℂ := (w ^ 2)⁻¹
      have hu_norm : ‖u‖ < 1 / 4 := by
        have hnorm : ‖u‖ = (‖w‖ ^ 2)⁻¹ := by
          dsimp [u]
          rw [norm_inv, norm_pow]
        rw [hnorm]
        have hfour : (4 : ℝ) < ‖w‖ ^ 2 := by nlinarith
        calc
          (‖w‖ ^ 2)⁻¹ < (4 : ℝ)⁻¹ := by
            exact inv_strictAnti₀ (by norm_num) hfour
          _ = 1 / 4 := by norm_num
      have hcat_le : ∀ n : ℕ, (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by
        intro n
        have h1 : catalan n ≤ Nat.centralBinom n := by
          rw [catalan_eq_centralBinom_div]
          exact Nat.div_le_self _ _
        have h2 : Nat.centralBinom n ≤ 2 ^ (2 * n) := by
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.choose_le_two_pow (2 * n) n
        have h3 : (2 : ℕ) ^ (2 * n) = 4 ^ n := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        have hn : catalan n ≤ 4 ^ n := le_trans h1 (by simpa [h3] using h2)
        exact_mod_cast hn
      have hgeom : Summable (fun n : ℕ => (4 * ‖u‖) ^ n) := by
        apply summable_geometric_of_norm_lt_one
        rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg u))]
        nlinarith
      have hnorm_sum : Summable (fun n : ℕ =>
          ‖(catalan n : ℂ) * u ^ n‖) := by
        refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_ hgeom
        intro n
        calc
          ‖(catalan n : ℂ) * u ^ n‖ = (catalan n : ℝ) * ‖u‖ ^ n := by
            rw [norm_mul, norm_pow]
            simp
          _ ≤ (4 : ℝ) ^ n * ‖u‖ ^ n := by
            exact mul_le_mul_of_nonneg_right (hcat_le n) (pow_nonneg (norm_nonneg u) n)
          _ = (4 * ‖u‖) ^ n := by rw [mul_pow]
      let f : ℕ → ℂ := fun n => (catalan n : ℂ) * u ^ n
      have hf_sum : Summable f := hnorm_sum.of_norm
      let S : ℂ := ∑' n, f n
      have hrecNat : ∀ n : ℕ,
          ∑ kl ∈ Finset.antidiagonal n, catalan kl.1 * catalan kl.2 =
            catalan (n + 1) := by
        intro n
        have h := congrArg (fun p : PowerSeries ℕ => PowerSeries.coeff (n + 1) p)
          PowerSeries.catalanSeries_sq_mul_X_add_one
        have hs : (∑ x ∈ Finset.antidiagonal (n + 1),
            if x.2 = 1 then ∑ y ∈ Finset.antidiagonal x.1,
              catalan y.1 * catalan y.2 else 0) = catalan (n + 1) := by
          simpa [PowerSeries.catalanSeries_coeff, PowerSeries.coeff_mul,
            pow_two, PowerSeries.coeff_X] using h
        have hred : (∑ x ∈ Finset.antidiagonal (n + 1),
            if x.2 = 1 then ∑ y ∈ Finset.antidiagonal x.1,
              catalan y.1 * catalan y.2 else 0) =
            ∑ y ∈ Finset.antidiagonal n, catalan y.1 * catalan y.2 := by
          rw [Finset.sum_eq_single (n, 1)]
          · simp
          · intro x hx hne
            by_cases hx2 : x.2 = 1
            · exfalso
              have hxsum : x.1 + x.2 = n + 1 := by
                simpa using hx
              have hx1 : x.1 = n := by omega
              exact hne (Prod.ext hx1 hx2)
            · simp [hx2]
          · intro hnot
            exfalso
            apply hnot
            simp
        rw [hred] at hs
        exact hs
      have hseries : (∑' j : ℕ, (catalan j : ℂ) / w ^ (2 * j + 1)) =
          w⁻¹ * S := by
        calc
          (∑' j : ℕ, (catalan j : ℂ) / w ^ (2 * j + 1))
              = ∑' j : ℕ, w⁻¹ * ((catalan j : ℂ) * u ^ j) := by
                apply tsum_congr
                intro j
                dsimp [u]
                have hpow : w ^ (2 * j + 1) = w * (w ^ 2) ^ j := by
                  rw [pow_add, pow_one, pow_mul, mul_comm]
                rw [hpow, div_eq_mul_inv, mul_inv_rev, inv_pow]
                ring
          _ = w⁻¹ * ∑' j : ℕ, (catalan j : ℂ) * u ^ j := by
                rw [tsum_mul_left]
          _ = w⁻¹ * S := rfl
      have hSS : S * S = ∑' n : ℕ, (catalan (n + 1) : ℂ) * u ^ n := by
        change (∑' n : ℕ, f n) * (∑' n : ℕ, f n) = _
        rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
          hnorm_sum hnorm_sum]
        apply tsum_congr
        intro n
        have hinner : (∑ kl ∈ Finset.antidiagonal n, f kl.1 * f kl.2) =
            u ^ n * ∑ kl ∈ Finset.antidiagonal n,
              (catalan kl.1 : ℂ) * (catalan kl.2 : ℂ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro kl hkl
          have hsumkl : kl.1 + kl.2 = n := by
            simpa using hkl
          dsimp [f]
          calc
            (catalan kl.1 : ℂ) * u ^ kl.1 *
                ((catalan kl.2 : ℂ) * u ^ kl.2)
                = ((catalan kl.1 : ℂ) * (catalan kl.2 : ℂ)) *
                    (u ^ kl.1 * u ^ kl.2) := by ring
            _ = u ^ n * ((catalan kl.1 : ℂ) * (catalan kl.2 : ℂ)) := by
                  rw [← pow_add, hsumkl, mul_comm]
        have hrecC : (∑ kl ∈ Finset.antidiagonal n,
            (catalan kl.1 : ℂ) * (catalan kl.2 : ℂ)) =
            (catalan (n + 1) : ℂ) := by
          exact_mod_cast hrecNat n
        rw [hinner, hrecC, mul_comm]
      have hS_eq : S = 1 + u * (S * S) := by
        have hsplit := hf_sum.tsum_eq_zero_add
        change S = f 0 + ∑' n : ℕ, f (n + 1) at hsplit
        have hf0 : f 0 = (1 : ℂ) := by
          dsimp [f]
          simp
        have htail : (∑' n : ℕ, f (n + 1)) = u * (S * S) := by
          calc
            (∑' n : ℕ, f (n + 1))
                = ∑' n : ℕ, u * ((catalan (n + 1) : ℂ) * u ^ n) := by
                  apply tsum_congr
                  intro n
                  dsimp [f]
                  rw [pow_succ]
                  ring
            _ = u * ∑' n : ℕ, (catalan (n + 1) : ℂ) * u ^ n := by
                  rw [tsum_mul_left]
            _ = u * (S * S) := by rw [hSS]
        rw [hf0, htail] at hsplit
        exact hsplit
      have hmS : mF w = -w⁻¹ * S := by
        rw [hm_series, hseries]
        ring
      have hw_inv : w * w⁻¹ = 1 := mul_inv_cancel₀ hw_ne
      have hpow_inv : (w⁻¹) ^ 2 = u := by
        dsimp [u]
        rw [inv_pow]
      have hSsub : u * S ^ 2 = S - 1 := by
        have htmp := congrArg (fun t : ℂ => t - 1) hS_eq
        have htmp' : S - 1 = u * S ^ 2 := by
          simpa [pow_two, mul_assoc] using htmp
        exact htmp'.symm
      rw [hmS]
      calc
        (-w⁻¹ * S) ^ 2 + w * (-w⁻¹ * S) + (1 : ℂ)
            = (w⁻¹) ^ 2 * S ^ 2 - w * w⁻¹ * S + 1 := by ring
        _ = u * S ^ 2 - S + 1 := by
              rw [hpow_inv, hw_inv]
              ring
        _ = 0 := by
              rw [hSsub]
              ring
  have h_zero_all : ∀ w : ℂ, 0 < w.im →
      mF w ^ 2 + w * mF w + (1 : ℂ) = 0 := by
    rcases h_large with ⟨R, hRpos, hLarge⟩
    let H : Set ℂ := {w : ℂ | 0 < w.im}
    let F : ℂ → ℂ := fun w => mF w ^ 2 + w * mF w + (1 : ℂ)
    have hHopen : IsOpen H := by
      simpa [H, UpperHalfPlane.upperHalfPlaneSet] using
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hm : DifferentiableOn ℂ mF H := h_ana.differentiableOn
    have hid : DifferentiableOn ℂ (fun w : ℂ => w) H :=
      differentiable_id.differentiableOn
    have hconst : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) H :=
      (differentiable_const (1 : ℂ)).differentiableOn
    have hFdiff : DifferentiableOn ℂ F H := by
      dsimp only [F]
      exact ((hm.pow 2).add (hid.mul hm)).add hconst
    have hFana : AnalyticOnNhd ℂ F H := hFdiff.analyticOnNhd hHopen
    let a : ℝ := R + 1
    let z0 : ℂ := (a : ℂ) * Complex.I
    have ha : 0 < a := by linarith
    have hz0mem : z0 ∈ H := by
      change 0 < z0.im
      simp [z0]
      exact ha
    have hz0norm : R < ‖z0‖ := by
      have hnorm : ‖z0‖ = a := by
        simp [z0, Complex.norm_I, abs_of_pos ha]
      rw [hnorm]
      linarith
    have hout : {w : ℂ | R < ‖w‖} ∈ nhds z0 := by
      exact (isOpen_lt continuous_const continuous_norm).mem_nhds hz0norm
    have hHmem : H ∈ nhds z0 := hHopen.mem_nhds hz0mem
    have hev : F =ᶠ[nhds z0] 0 := by
      filter_upwards [hout, hHmem] with w hwout hwH
      exact hLarge w hwH hwout
    have hpre : IsPreconnected H := by
      have hconn : IsConnected H :=
        Complex.isConnected_of_upperHalfPlane (r := 0) (s := H)
          (by intro w hw; change 0 < w.im at hw; exact hw)
          (by intro w hw; change 0 < w.im at hw; exact le_of_lt hw)
      exact hconn.isPreconnected
    have hEq : Set.EqOn F 0 H :=
      hFana.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre hz0mem hev
    intro w hw
    exact hEq (show w ∈ H from hw)
  rw [hm_eq]
  exact h_zero_all z hz
  /- @proof-region region.target-node.session.f146770c4be1082d end -/

end Statlib.Imported

