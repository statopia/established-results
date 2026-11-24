import Statlib.StatFoundation.Vocabulary.OrliczNorm
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported
open MeasureTheory ProbabilityTheory

universe u_3 u_4
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_4024672141_2c685f23 : ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (f : Ω → ℝ) (hf : AEStronglyMeasurable f P)
    (hpsi : Statlib.Imported.psiOne f P = 0),
    f =ᵐ[P] 0 := by
  /- @proof-region region.target-node.session.d643e0e2bd6e8c74 begin -/
  intro Ω _ P _ f hf hpsi
  unfold Statlib.Imported.psiOne at hpsi
  unfold Statlib.StatFoundation.Vocabulary.subexponentialOrliczNorm at hpsi
  unfold Statlib.StatFoundation.Vocabulary.orliczNorm at hpsi
  unfold Statlib.StatFoundation.Vocabulary.psiOrlicz at hpsi
  simp only [Real.rpow_one, pow_one] at hpsi
  have hsmall : ∀ t₀ : ENNReal, 0 < t₀ → ∃ s, (0 < s ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (|f ω| / s.toReal) - 1) ∂P ≤ 1) ∧ s < t₀ := by
    intro t₀ ht₀
    by_contra h
    push_neg at h
    have hle : t₀ ≤ sInf {t : ENNReal | 0 < t ∧ ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (|f ω| / t.toReal) - 1) ∂P ≤ 1} :=
      le_sInf (fun b hb => h b hb)
    rw [hpsi] at hle
    exact absurd hle (not_le.mpr ht₀)
  have hall : ∀ t₀ : ENNReal, 0 < t₀ → ∫⁻ (ω : Ω), ENNReal.ofReal (Real.exp (|f ω| / t₀.toReal) - 1) ∂P ≤ 1 := by
    intro t₀ ht₀
    obtain ⟨s, ⟨hs_pos, hsint⟩, hst⟩ := hsmall t₀ ht₀
    by_cases htne : t₀ = ⊤
    · rw [htne]; simp
    · have hslt : s < ⊤ := lt_of_lt_of_le hst le_top
      have hsne : s ≠ ⊤ := ne_of_lt hslt
      have hstreal : s.toReal ≤ t₀.toReal := ENNReal.toReal_mono htne (le_of_lt hst)
      have hsposreal : 0 < s.toReal := ENNReal.toReal_pos (ne_of_gt hs_pos) hsne
      have hpt : ∀ ω : Ω, ENNReal.ofReal (Real.exp (|f ω| / t₀.toReal) - 1) ≤ ENNReal.ofReal (Real.exp (|f ω| / s.toReal) - 1) := by
        intro ω
        apply ENNReal.ofReal_le_ofReal
        have h1 : |f ω| / t₀.toReal ≤ |f ω| / s.toReal :=
          div_le_div_of_nonneg_left (abs_nonneg (f ω)) hsposreal hstreal
        exact sub_le_sub_right (Real.exp_le_exp.mpr h1) 1
      exact le_trans (MeasureTheory.lintegral_mono hpt) hsint
  have hlin : ∀ t₀ : ENNReal, 0 < t₀ → ∫⁻ (ω : Ω), ENNReal.ofReal (|f ω| / t₀.toReal) ∂P ≤ 1 := by
    intro t₀ ht₀
    refine le_trans (MeasureTheory.lintegral_mono (fun ω => ?_)) (hall t₀ ht₀)
    apply ENNReal.ofReal_le_ofReal
    have h := Real.add_one_le_exp (|f ω| / t₀.toReal)
    linarith
  set L : ENNReal := ∫⁻ (ω : Ω), ENNReal.ofReal (|f ω|) ∂P with hLdef
  have hLs : ∀ s : ℝ, 0 < s → L ≤ ENNReal.ofReal s := by
    intro s hs
    have htopos : (0 : ENNReal) < ENNReal.ofReal s := ENNReal.ofReal_pos.mpr hs
    have hb := hlin _ htopos
    rw [ENNReal.toReal_ofReal (le_of_lt hs)] at hb
    have h_ae : AEMeasurable (fun ω : Ω => ENNReal.ofReal (|f ω| / s)) P := by
      apply AEMeasurable.ennreal_ofReal
      exact (hf.aemeasurable.abs).div_const s
    have heq : (∫⁻ (ω : Ω), ENNReal.ofReal (|f ω| / s) ∂P) * ENNReal.ofReal s = L := by
      rw [← MeasureTheory.lintegral_mul_const'' (ENNReal.ofReal s) h_ae]
      rw [hLdef]
      apply MeasureTheory.lintegral_congr
      intro ω
      rw [← ENNReal.ofReal_mul (div_nonneg (abs_nonneg (f ω)) (le_of_lt hs))]
      congr 1
      exact div_mul_cancel₀ (|f ω|) (ne_of_gt hs)
    have hmul : (∫⁻ (ω : Ω), ENNReal.ofReal (|f ω| / s) ∂P) * ENNReal.ofReal s ≤ ENNReal.ofReal s := by
      have h1 : (∫⁻ (ω : Ω), ENNReal.ofReal (|f ω| / s) ∂P) * ENNReal.ofReal s ≤ 1 * ENNReal.ofReal s :=
        mul_le_mul_of_nonneg_right hb (zero_le _)
      simpa using h1
    rw [heq] at hmul
    exact hmul
  have hLtop : L ≠ ⊤ := by
    intro hL
    have h := hLs 1 one_pos
    rw [hL] at h
    exact ENNReal.ofReal_ne_top (le_antisymm h le_top).symm
  have hL0 : L = 0 := by
    by_contra hne
    have hpos : 0 < L.toReal := ENNReal.toReal_pos hne hLtop
    have hstep : L.toReal ≤ L.toReal / 2 := by
      have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (hLs (L.toReal / 2) (by linarith))
      rwa [ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ L.toReal / 2)] at h
    linarith
  have hint0 : ∫⁻ (ω : Ω), ENNReal.ofReal (|f ω|) ∂P = 0 := by
    rw [← hLdef]
    exact hL0
  have h_ae0 : AEMeasurable (fun ω : Ω => ENNReal.ofReal (|f ω|)) P :=
    (hf.aemeasurable.abs).ennreal_ofReal
  have hzero : (fun ω : Ω => ENNReal.ofReal (|f ω|)) =ᵐ[P] 0 :=
    (MeasureTheory.lintegral_eq_zero_iff' h_ae0).mp hint0
  have hzero' : ∀ᵐ ω ∂P, ENNReal.ofReal (|f ω|) = 0 := hzero
  have hfinal : ∀ᵐ ω ∂P, f ω = 0 := by
    filter_upwards [hzero'] with ω hω
    exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp hω) (abs_nonneg (f ω)))
  exact hfinal
  /- @proof-region region.target-node.session.d643e0e2bd6e8c74 end -/

end Statlib.Imported

