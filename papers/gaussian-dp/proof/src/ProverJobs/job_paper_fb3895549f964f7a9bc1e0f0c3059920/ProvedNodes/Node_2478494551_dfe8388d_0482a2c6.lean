import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_1969547285_68bfcfce_b05a8b9d

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem threshold_conjugate_duality_dfe8388d : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (L : Ω → ℝ≥0∞)
    (hL_meas : Measurable L)
    (hL_top : P {ω : Ω | L ω = ⊤} = 0)
    (hL_int : ∫⁻ ω, L ω ∂P < ⊤),
    let P_L : Measure Ω := P.withDensity L
    let S : ℝ → Set ℝ := fun α =>
      {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
        (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧
        y = ∫ ω, φ ω ∂P_L}
    let H : ℝ → ℝ := fun α => sSup (S α)
    let F : ℝ → ℝ := fun t =>
      (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ, 0 ≤ t →
      H α = sInf {z : ℝ | ∃ s : ℝ, 0 ≤ s ∧ z = F s + s * α} ∧
      F t = sSup {z : ℝ | ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧ z = H a - t * a} := by
  /- @proof-region region.target-node.session.85d1174b51afbcf7 begin -/
  intro Ω _ P hP L hL_meas hL_top hL_int
  dsimp only
  intro α hα t ht
  constructor
  · have hchild :=
      threshold_conjugate_sup_eq_inf_68bfcfce P hP L hL_meas hL_top hL_int α hα
    dsimp only at hchild
    have hSe : {y : ℝ | ∃ (φ : Ω → ℝ) (m : ℝ),
        Measurable φ ∧ (∀ ω : Ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        m = ∫ ω, φ ω ∂P ∧ m ≤ α ∧
        y = ∫ ω, φ ω ∂P.withDensity L}
      = {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
        (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧
        y = ∫ ω, φ ω ∂P.withDensity L} := by
      ext y
      constructor
      · rintro ⟨φ, m, hφ, hb, hm, hmα, hy⟩
        exact ⟨φ, hφ, hb, hm ▸ hmα, hy⟩
      · rintro ⟨φ, hφ, hb, hα', hy⟩
        exact ⟨φ, ∫ ω, φ ω ∂P, hφ, hb, rfl, hα', hy⟩
    have hF : ∀ u : ℝ,
        (∫⁻ ω, (L ω - ENNReal.ofReal u) ∂P).toReal
          = (∫⁻ ω, max (L ω - ENNReal.ofReal u) 0 ∂P).toReal := by
      intro u
      congr 1
      apply lintegral_congr
      intro ω
      exact (max_eq_left (show (0 : ℝ≥0∞) ≤ L ω - ENNReal.ofReal u from zero_le _)).symm
    rw [hSe] at hchild
    simp only [hF] at hchild
    exact hchild.2.2.2
  · have hdual : ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
        sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ a ∧
          y = ∫ ω, φ ω ∂P.withDensity L}
        = sInf {z : ℝ | ∃ s : ℝ, 0 ≤ s ∧
            z = (∫⁻ ω, max (L ω - ENNReal.ofReal s) 0 ∂P).toReal + s * a} := by
      intro a ha
      have hc :=
        threshold_conjugate_sup_eq_inf_68bfcfce P hP L hL_meas hL_top hL_int a ha
      dsimp only at hc
      have hSe : {y : ℝ | ∃ (φ : Ω → ℝ) (m : ℝ),
          Measurable φ ∧ (∀ ω : Ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          m = ∫ ω, φ ω ∂P ∧ m ≤ a ∧
          y = ∫ ω, φ ω ∂P.withDensity L}
        = {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ a ∧
          y = ∫ ω, φ ω ∂P.withDensity L} := by
        ext y
        constructor
        · rintro ⟨φ, m, hφ, hb, hm, hmα, hy⟩
          exact ⟨φ, hφ, hb, hm ▸ hmα, hy⟩
        · rintro ⟨φ, hφ, hb, hα', hy⟩
          exact ⟨φ, ∫ ω, φ ω ∂P, hφ, hb, rfl, hα', hy⟩
      have hF : ∀ u : ℝ,
          (∫⁻ ω, (L ω - ENNReal.ofReal u) ∂P).toReal
            = (∫⁻ ω, max (L ω - ENNReal.ofReal u) 0 ∂P).toReal := by
        intro u
        congr 1
        apply lintegral_congr
        intro ω
        exact (max_eq_left (show (0 : ℝ≥0∞) ≤ L ω - ENNReal.ofReal u from zero_le _)).symm
      rw [hSe] at hc
      simp only [hF] at hc
      exact hc.2.2.2
    let R : Set ℝ :=
      {z : ℝ | ∃ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 ∧
        z = sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ a ∧
          y = ∫ ω, φ ω ∂P.withDensity L} - t * a}
    have hR_nonempty : R.Nonempty := by
      refine ⟨sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ (0 : ℝ) ∧
          y = ∫ ω, φ ω ∂P.withDensity L} - t * 0, ⟨0, ?_, rfl⟩⟩
      constructor <;> norm_num
    have hR_upper : ∀ z ∈ R, z ≤
        (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal := by
      rintro z ⟨a, ha, rfl⟩
      have hHa := hdual a ha
      have hbdd : BddBelow {x : ℝ | ∃ s : ℝ, 0 ≤ s ∧
          x = (∫⁻ ω, max (L ω - ENNReal.ofReal s) 0 ∂P).toReal + s * a} := by
        refine ⟨0, ?_⟩
        rintro x ⟨s, hs, rfl⟩
        exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg hs ha.1)
      have hle : sInf {x : ℝ | ∃ s : ℝ, 0 ≤ s ∧
          x = (∫⁻ ω, max (L ω - ENNReal.ofReal s) 0 ∂P).toReal + s * a}
          ≤ (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal + t * a :=
        csInf_le hbdd ⟨t, ht, rfl⟩
      rw [← hHa] at hle
      linarith
    have hR_bdd : BddAbove R :=
      ⟨(∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal, hR_upper⟩
    change (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal = sSup R
    refine le_antisymm ?_ ?_
    · let A : Set Ω := {ω : Ω | ENNReal.ofReal t < L ω}
      have hA_meas : MeasurableSet A := hL_meas measurableSet_Ioi
      let ψ : Ω → ℝ := A.indicator (fun _ : Ω => (1 : ℝ))
      have hψ_meas : Measurable ψ := by
        exact (measurable_const : Measurable fun _ : Ω => (1 : ℝ)).indicator hA_meas
      have hψ_bounds : ∀ ω, 0 ≤ ψ ω ∧ ψ ω ≤ 1 := by
        intro ω
        by_cases hω : ω ∈ A
        · simp [ψ, Set.indicator, hω]
        · simp [ψ, Set.indicator, hω]
      let m : ℝ := P.real A
      have hm0 : 0 ≤ m := measureReal_nonneg
      have hm1 : m ≤ 1 := measureReal_le_one
      have hmIcc : m ∈ Set.Icc (0 : ℝ) 1 := ⟨hm0, hm1⟩
      have hψP : ∫ ω, ψ ω ∂P = m := by
        simpa [ψ, m] using integral_indicator_one (μ := P) hA_meas
      have hy_mem : ∫ ω, ψ ω ∂P.withDensity L ∈
          {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
            (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
            (∫ ω, φ ω ∂P) ≤ m ∧
            y = ∫ ω, φ ω ∂P.withDensity L} := by
        exact ⟨ψ, hψ_meas, hψ_bounds, le_of_eq hψP, rfl⟩
      have hcm :=
        threshold_conjugate_sup_eq_inf_68bfcfce P hP L hL_meas hL_top hL_int m hmIcc
      dsimp only at hcm
      have hSe_m : {y : ℝ | ∃ (φ : Ω → ℝ) (m' : ℝ),
          Measurable φ ∧ (∀ ω : Ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          m' = ∫ ω, φ ω ∂P ∧ m' ≤ m ∧
          y = ∫ ω, φ ω ∂P.withDensity L}
        = {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ m ∧
          y = ∫ ω, φ ω ∂P.withDensity L} := by
        ext y
        constructor
        · rintro ⟨φ, m', hφ, hb, hm', hm'α, hy⟩
          exact ⟨φ, hφ, hb, hm' ▸ hm'α, hy⟩
        · rintro ⟨φ, hφ, hb, hα', hy⟩
          exact ⟨φ, ∫ ω, φ ω ∂P, hφ, hb, rfl, hα', hy⟩
      rw [hSe_m] at hcm
      have hBdd_m : BddAbove {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ m ∧
          y = ∫ ω, φ ω ∂P.withDensity L} := hcm.2.1
      have hHm_ge : ∫ ω, ψ ω ∂P.withDensity L ≤
          sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
            (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
            (∫ ω, φ ω ∂P) ≤ m ∧
            y = ∫ ω, φ ω ∂P.withDensity L} :=
        le_csSup hBdd_m hy_mem
      have hL_ae : ∀ᵐ ω ∂P, L ω < ⊤ := by
        rw [MeasureTheory.ae_iff]
        have hset : {ω : Ω | ¬ L ω < ⊤} = {ω : Ω | L ω = ⊤} := by
          ext ω
          simp [lt_top_iff_ne_top]
        rw [hset]
        exact hL_top
      have hwith := integral_withDensity_eq_integral_toReal_smul hL_meas hL_ae ψ
      have hy_integral : ∫ ω, ψ ω ∂P.withDensity L
          = ∫ ω, (L ω).toReal * ψ ω ∂P := by
        simpa only [smul_eq_mul] using hwith
      have hIntL : Integrable (fun ω => (L ω).toReal) P :=
        integrable_toReal_of_lintegral_ne_top hL_meas.aemeasurable (ne_of_lt hL_int)
      have hprod_aems : AEStronglyMeasurable (fun ω => (L ω).toReal * ψ ω) P :=
        hIntL.aestronglyMeasurable.mul hψ_meas.aestronglyMeasurable
      have hprod_nonneg : 0 ≤ᶠ[ae P] (fun ω => (L ω).toReal * ψ ω) := by
        filter_upwards with ω
        exact mul_nonneg ENNReal.toReal_nonneg (hψ_bounds ω).1
      have hy_lin : ∫ ω, (L ω).toReal * ψ ω ∂P
          = (∫⁻ ω, ENNReal.ofReal ((L ω).toReal * ψ ω) ∂P).toReal :=
        integral_eq_lintegral_of_nonneg_ae hprod_nonneg hprod_aems
      have hof_eq : ∀ᵐ ω ∂P,
          ENNReal.ofReal ((L ω).toReal * ψ ω) = A.indicator L ω := by
        filter_upwards [hL_ae] with ω hωfin
        by_cases hω : ω ∈ A
        · have hψ1 : ψ ω = 1 := by simp [ψ, Set.indicator, hω]
          rw [hψ1, mul_one, Set.indicator_of_mem hω]
          exact ENNReal.ofReal_toReal hωfin.ne
        · have hψ0 : ψ ω = 0 := by simp [ψ, Set.indicator, hω]
          rw [hψ0, mul_zero, ENNReal.ofReal_zero]
          simp [Set.indicator, hω]
      have hlin_eq_indicator :
          (∫⁻ ω, ENNReal.ofReal ((L ω).toReal * ψ ω) ∂P)
            = ∫⁻ ω, A.indicator L ω ∂P :=
        lintegral_congr_ae hof_eq
      have hpoint : (fun ω : Ω => A.indicator L ω)
          = fun ω => (L ω - ENNReal.ofReal t)
              + A.indicator (fun _ : Ω => ENNReal.ofReal t) ω := by
        funext ω
        by_cases hω : ω ∈ A
        · have hindA : A.indicator L ω = L ω := by simp [Set.indicator, hω]
          have hindC : A.indicator (fun _ : Ω => ENNReal.ofReal t) ω
              = ENNReal.ofReal t := by simp [Set.indicator, hω]
          rw [hindA, hindC]
          exact (tsub_add_cancel_of_le (le_of_lt hω)).symm
        · have hindA : A.indicator L ω = 0 := by simp [Set.indicator, hω]
          have hindC : A.indicator (fun _ : Ω => ENNReal.ofReal t) ω = 0 := by
            simp [Set.indicator, hω]
          rw [hindA, hindC, add_zero, tsub_eq_zero_iff_le.mpr (le_of_not_gt hω)]
      have hsecond_meas : Measurable (A.indicator (fun _ : Ω => ENNReal.ofReal t)) :=
        (measurable_const : Measurable fun _ : Ω => ENNReal.ofReal t).indicator hA_meas
      have hdecomp : (∫⁻ ω, A.indicator L ω ∂P)
          = (∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P)
            + ENNReal.ofReal t * P A := by
        rw [hpoint, lintegral_add_right (fun ω => L ω - ENNReal.ofReal t) hsecond_meas]
        rw [lintegral_indicator hA_meas (fun _ : Ω => ENNReal.ofReal t), setLIntegral_const]
      have hraw_lt : (∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P) < ⊤ :=
        hcm.2.2.1 t ht
      have hraw_ne : (∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P) ≠ ⊤ :=
        ne_of_lt hraw_lt
      have hmul_ne : ENNReal.ofReal t * P A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P A)
      have htoReal_decomp :
          (∫⁻ ω, A.indicator L ω ∂P).toReal
            = (∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P).toReal + t * m := by
        rw [hdecomp, ENNReal.toReal_add hraw_ne hmul_ne]
        have hmul_toReal : (ENNReal.ofReal t * P A).toReal = t * m := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht]
          rfl
        rw [hmul_toReal]
      have hFt_raw :
          (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal
            = (∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P).toReal := by
        congr 1
        apply lintegral_congr
        intro ω
        exact max_eq_left (show (0 : ℝ≥0∞) ≤ L ω - ENNReal.ofReal t from zero_le _)
      have htoReal_decomp' :
          (∫⁻ ω, A.indicator L ω ∂P).toReal
            = (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal + t * m := by
        rw [htoReal_decomp, ← hFt_raw]
      have hy_eq : ∫ ω, ψ ω ∂P.withDensity L
          = (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal + t * m := by
        rw [hy_integral, hy_lin, hlin_eq_indicator]
        exact htoReal_decomp'
      have hmemR : sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ m ∧
          y = ∫ ω, φ ω ∂P.withDensity L} - t * m ∈ R :=
        ⟨m, hmIcc, rfl⟩
      have hle_sup : sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
          (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
          (∫ ω, φ ω ∂P) ≤ m ∧
          y = ∫ ω, φ ω ∂P.withDensity L} - t * m ≤ sSup R :=
        le_csSup hR_bdd hmemR
      have hle_wit :
          (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal ≤ sSup R := by
        have hcalc : (∫⁻ ω, max (L ω - ENNReal.ofReal t) 0 ∂P).toReal
            ≤ sSup {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
              (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
              (∫ ω, φ ω ∂P) ≤ m ∧
              y = ∫ ω, φ ω ∂P.withDensity L} - t * m := by
          linarith [hHm_ge, hy_eq]
        exact le_trans hcalc hle_sup
      exact hle_wit
    · exact csSup_le hR_nonempty hR_upper
  /- @proof-region region.target-node.session.85d1174b51afbcf7 end -/

end Statlib.Imported

