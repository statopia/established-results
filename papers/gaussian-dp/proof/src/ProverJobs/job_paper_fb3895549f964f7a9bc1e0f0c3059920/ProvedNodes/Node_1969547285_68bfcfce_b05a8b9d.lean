import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_210565193_eb430284_f10edc0e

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
theorem threshold_conjugate_sup_eq_inf_68bfcfce : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (L : Ω → ℝ≥0∞) (hL_meas : Measurable L)
    (hL_top : P {ω : Ω | L ω = ⊤} = 0)
    (hL_int : ∫⁻ ω, L ω ∂P < (⊤ : ℝ≥0∞))
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1),
    let PL : Measure Ω := P.withDensity L
    let S : ℝ → Set ℝ := fun a =>
      {y : ℝ | ∃ (φ : Ω → ℝ) (m : ℝ),
        Measurable φ ∧ (∀ ω : Ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        m = ∫ ω, φ ω ∂P ∧ m ≤ a ∧
        y = ∫ ω, φ ω ∂PL}
    let F : ℝ → ℝ := fun t =>
      (∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P).toReal
    (S α).Nonempty ∧ BddAbove (S α) ∧
      (∀ t : ℝ, 0 ≤ t →
        ∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P < (⊤ : ℝ≥0∞)) ∧
      sSup (S α) = sInf {x : ℝ | ∃ s : ℝ, 0 ≤ s ∧ x = F s + s * α} := by
  /- @proof-region region.target-node.session.4305ddebc44cd91a begin -/
  intro Ω _ P hP L hL_meas hL_top hL_int α hα
  let PL : Measure Ω := P.withDensity L
  let S : ℝ → Set ℝ := fun a =>
    {y : ℝ | ∃ (φ : Ω → ℝ) (m : ℝ),
      Measurable φ ∧ (∀ ω : Ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      m = ∫ ω, φ ω ∂P ∧ m ≤ a ∧
      y = ∫ ω, φ ω ∂PL}
  let F : ℝ → ℝ := fun t =>
    (∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P).toReal
  change (S α).Nonempty ∧ BddAbove (S α) ∧
    (∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P < (⊤ : ℝ≥0∞)) ∧
    sSup (S α) = sInf {x : ℝ | ∃ s : ℝ, 0 ≤ s ∧ x = F s + s * α}
  have hα0 : 0 ≤ α := hα.1
  have hα1 : α ≤ 1 := hα.2
  have hS_nonempty : (S α).Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨fun _ => 0, 0, measurable_const, ?_⟩
    refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩
    · simp
    · exact hα0
    · simp
  have hS_bdd : BddAbove (S α) := by
    refine ⟨(∫⁻ ω, L ω ∂P).toReal, ?_⟩
    intro y hy
    rcases hy with ⟨φ, m, hφ_meas, hφ_bounds, hm, hmle, hy⟩
    have hφ_nonneg : 0 ≤ᶠ[ae PL] φ :=
      Filter.Eventually.of_forall (fun ω => (hφ_bounds ω).1)
    have hφ_aesm : AEStronglyMeasurable φ PL := hφ_meas.aestronglyMeasurable
    have hint_eq : ∫ ω, φ ω ∂PL =
        (∫⁻ ω, ENNReal.ofReal (φ ω) ∂PL).toReal :=
      integral_eq_lintegral_of_nonneg_ae hφ_nonneg hφ_aesm
    have hg_meas : Measurable (fun ω => ENNReal.ofReal (φ ω)) :=
      hφ_meas.ennreal_ofReal
    have hwd : ∫⁻ ω, ENNReal.ofReal (φ ω) ∂PL =
        ∫⁻ ω, L ω * ENNReal.ofReal (φ ω) ∂P :=
      lintegral_withDensity_eq_lintegral_mul P hL_meas hg_meas
    have hle : (fun ω => L ω * ENNReal.ofReal (φ ω)) ≤ L := by
      intro ω
      have hφω_le_one : ENNReal.ofReal (φ ω) ≤ 1 := by
        simpa using ENNReal.ofReal_le_ofReal (hφ_bounds ω).2
      exact mul_le_of_le_one_right (zero_le (L ω)) hφω_le_one
    have hlin_le : ∫⁻ ω, ENNReal.ofReal (φ ω) ∂PL ≤ ∫⁻ ω, L ω ∂P := by
      rw [hwd]
      exact lintegral_mono hle
    calc
      y = ∫ ω, φ ω ∂PL := hy
      _ = (∫⁻ ω, ENNReal.ofReal (φ ω) ∂PL).toReal := hint_eq
      _ ≤ (∫⁻ ω, L ω ∂P).toReal :=
        ENNReal.toReal_mono (ne_top_of_lt hL_int) hlin_le
  have hF_finite : ∀ t : ℝ, 0 ≤ t →
      ∫⁻ ω, (L ω - ENNReal.ofReal t) ∂P < (⊤ : ℝ≥0∞) := by
    intro t ht
    exact lt_of_le_of_lt (lintegral_mono (fun ω => tsub_le_self)) hL_int
  have hAny_le : ∀ (y : ℝ), y ∈ S α → ∀ s : ℝ, 0 ≤ s →
      y ≤ F s + s * α := by
    intro y hy s hs
    rcases hy with ⟨φ, m, hφ_meas, hφ_bounds, hm, hmle, hy⟩
    let c : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (φ ω)
    let b : ℝ≥0∞ := ENNReal.ofReal s
    have hc_meas : Measurable c := hφ_meas.ennreal_ofReal
    have hc_le_one : ∀ ω, c ω ≤ 1 := by
      intro ω
      simpa [c] using ENNReal.ofReal_le_ofReal (hφ_bounds ω).2
    have hφ_nonneg_PL : 0 ≤ᶠ[ae PL] φ :=
      Filter.Eventually.of_forall (fun ω => (hφ_bounds ω).1)
    have hint_PL : ∫ ω, φ ω ∂PL = (∫⁻ ω, c ω ∂PL).toReal :=
      integral_eq_lintegral_of_nonneg_ae hφ_nonneg_PL hφ_meas.aestronglyMeasurable
    have hwd : ∫⁻ ω, c ω ∂PL = ∫⁻ ω, L ω * c ω ∂P :=
      lintegral_withDensity_eq_lintegral_mul P hL_meas hc_meas
    have hy_eq : y = (∫⁻ ω, L ω * c ω ∂P).toReal := by
      calc
        y = ∫ ω, φ ω ∂PL := hy
        _ = (∫⁻ ω, c ω ∂PL).toReal := hint_PL
        _ = (∫⁻ ω, L ω * c ω ∂P).toReal := by rw [hwd]
    have hpt : (fun ω => L ω * c ω) ≤
        fun ω => (L ω - b) + b * c ω := by
      intro ω
      change L ω * c ω ≤ (L ω - b) + b * c ω
      by_cases hω : L ω ≤ b
      · rw [tsub_eq_zero_of_le hω, zero_add]
        exact mul_le_mul_right' hω (c ω)
      · have hω' : b ≤ L ω := le_of_not_ge hω
        have hcancel : (L ω - b) + b = L ω := tsub_add_cancel_of_le hω'
        calc
          L ω * c ω = ((L ω - b) + b) * c ω := by rw [hcancel]
          _ = (L ω - b) * c ω + b * c ω := add_mul _ _ _
          _ ≤ (L ω - b) + b * c ω := by
            exact add_le_add
              (mul_le_of_le_one_right (zero_le (L ω - b)) (hc_le_one ω))
              le_rfl
    have hlin1 : ∫⁻ ω, L ω * c ω ∂P ≤
        ∫⁻ ω, ((L ω - b) + b * c ω) ∂P := lintegral_mono hpt
    have hbc_meas : Measurable (fun ω => b * c ω) :=
      measurable_const.mul hc_meas
    have hsplit : ∫⁻ ω, ((L ω - b) + b * c ω) ∂P =
        (∫⁻ ω, (L ω - b) ∂P) + ∫⁻ ω, b * c ω ∂P :=
      lintegral_add_right (fun ω => L ω - b) hbc_meas
    have hc_int_eq : ∫⁻ ω, c ω ∂P = ENNReal.ofReal (∫ ω, φ ω ∂P) := by
      have hint_P : ∫ ω, φ ω ∂P = (∫⁻ ω, c ω ∂P).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall (fun ω => (hφ_bounds ω).1))
          hφ_meas.aestronglyMeasurable
      have hc_le : ∫⁻ ω, c ω ∂P ≤ 1 := by
        calc
          ∫⁻ ω, c ω ∂P ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂P := lintegral_mono hc_le_one
          _ = 1 := by
            haveI : IsProbabilityMeasure P := hP
            simp
      have hc_top : ∫⁻ ω, c ω ∂P ≠ ⊤ :=
        ne_top_of_lt (lt_of_le_of_lt hc_le (by simp : (1 : ℝ≥0∞) < ⊤))
      rw [hint_P]
      exact (ENNReal.ofReal_toReal hc_top).symm
    have hintP_le : ∫ ω, φ ω ∂P ≤ α := by
      rw [hm] at hmle
      exact hmle
    have hc_int_le_alpha : ∫⁻ ω, c ω ∂P ≤ ENNReal.ofReal α := by
      rw [hc_int_eq]
      exact ENNReal.ofReal_le_ofReal hintP_le
    have hlin2 : ∫⁻ ω, ((L ω - b) + b * c ω) ∂P ≤
        (∫⁻ ω, (L ω - b) ∂P) + b * ENNReal.ofReal α := by
      rw [hsplit, lintegral_const_mul b hc_meas]
      exact add_le_add le_rfl (mul_le_mul_left' hc_int_le_alpha b)
    have hlin_all : ∫⁻ ω, L ω * c ω ∂P ≤
        (∫⁻ ω, (L ω - b) ∂P) + b * ENNReal.ofReal α :=
      le_trans hlin1 hlin2
    have hsub_ne : ∫⁻ ω, (L ω - b) ∂P ≠ ⊤ :=
      ne_top_of_lt (hF_finite s hs)
    have hb_ne : b ≠ ⊤ := by
      simp [b]
    have halpha_ne : ENNReal.ofReal α ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul_ne : b * ENNReal.ofReal α ≠ ⊤ :=
      ENNReal.mul_ne_top hb_ne halpha_ne
    have hR_ne : (∫⁻ ω, (L ω - b) ∂P) + b * ENNReal.ofReal α ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hsub_ne, hmul_ne⟩
    have htoReal := ENNReal.toReal_mono hR_ne hlin_all
    have hR_toReal :
        ((∫⁻ ω, (L ω - b) ∂P) + b * ENNReal.ofReal α).toReal =
          F s + s * α := by
      rw [ENNReal.toReal_add hsub_ne hmul_ne]
      rw [ENNReal.toReal_mul]
      simp [F, b, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal hα0]
    calc
      y = (∫⁻ ω, L ω * c ω ∂P).toReal := hy_eq
      _ ≤ ((∫⁻ ω, (L ω - b) ∂P) + b * ENNReal.ofReal α).toReal := htoReal
      _ = F s + s * α := hR_toReal
  have hInf_nonempty :
      ({x : ℝ | ∃ s : ℝ, 0 ≤ s ∧ x = F s + s * α}).Nonempty := by
    exact ⟨F 0 + 0 * α, 0, le_rfl, rfl⟩
  have hUpper : sSup (S α) ≤ sInf {x : ℝ | ∃ s : ℝ, 0 ≤ s ∧ x = F s + s * α} := by
    apply csSup_le hS_nonempty
    intro y hy
    apply le_csInf hInf_nonempty
    intro z hz
    rcases hz with ⟨s, hs, rfl⟩
    exact hAny_le y hy s hs
  refine ⟨hS_nonempty, hS_bdd, hF_finite, ?_⟩
  apply le_antisymm hUpper
  obtain ⟨φ, hφ_meas, hφ_bounds, hφ_intP, hφ_intPL_lower⟩ :=
    threshold_conjugate_equality_eb430284 P hP L hL_meas hL_top hL_int α hα
  have hmax : ∀ s : ℝ,
      (∫⁻ ω, max (L ω - ENNReal.ofReal s) 0 ∂P) =
      ∫⁻ ω, (L ω - ENNReal.ofReal s) ∂P := by
    intro s
    congr 1
    funext ω
    exact max_eq_left (zero_le (L ω - ENNReal.ofReal s))
  have hchild_lower :
      sInf {x : ℝ | ∃ s : ℝ, 0 ≤ s ∧ x = F s + s * α} ≤
        ∫ ω, φ ω ∂PL := by
    simpa [F, hmax] using hφ_intPL_lower
  have hφ_mem_S : (∫ ω, φ ω ∂PL) ∈ S α := by
    refine ⟨φ, ∫ ω, φ ω ∂P, hφ_meas, hφ_bounds, rfl, hφ_intP, rfl⟩
  exact le_trans hchild_lower (le_csSup hS_bdd hφ_mem_S)
  /- @proof-region region.target-node.session.4305ddebc44cd91a end -/

end Statlib.Imported

