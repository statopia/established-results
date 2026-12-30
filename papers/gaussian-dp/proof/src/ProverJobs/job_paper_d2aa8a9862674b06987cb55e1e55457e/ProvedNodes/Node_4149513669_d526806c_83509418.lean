import Lean
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Vocabulary
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Base

namespace PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e

open MeasureTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e.Statlib.Imported

open MeasureTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem tradeoff_convexity_d526806c : ∀ {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (tradeOff P Q) := by
  /- @proof-region region.target-node.session.3e0f305cec1c0018 begin -/
  intro Ω _ P Q _ _
  rw [convexOn_iff_forall_pos]
  refine ⟨convex_Icc 0 1, ?_⟩
  intro α hα α' hα' t s ht hs hts
  simp only [smul_eq_mul]
  have hIntP : ∀ (f : Ω → ℝ), Measurable f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ 1) →
      Integrable f P := by
    intro f hfm hf0 hf1
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
    exact hf1 ω
  have hIntQ : ∀ (f : Ω → ℝ), Measurable f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ 1) →
      Integrable f Q := by
    intro f hfm hf0 hf1
    refine Integrable.of_bound hfm.aestronglyMeasurable 1 ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 ω)]
    exact hf1 ω
  let Feas : ℝ → Set ℝ := fun β =>
    {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ β ∧ y = 1 - ∫ ω, φ ω ∂Q}
  change sInf (Feas (t * α + s * α')) ≤
    t * sInf (Feas α) + s * sInf (Feas α')
  have hFeas_nonneg : ∀ (β : ℝ), ∀ ⦃y : ℝ⦄, y ∈ Feas β → 0 ≤ y := by
    intro β y hy
    rcases hy with ⟨φ, hφm, hφbd, hφP, hy_eq⟩
    rw [hy_eq]
    have hφ0 : ∀ ω, 0 ≤ φ ω := fun ω => (hφbd ω).1
    have hφ1 : ∀ ω, φ ω ≤ 1 := fun ω => (hφbd ω).2
    have hint : Integrable φ Q := hIntQ φ hφm hφ0 hφ1
    have hconst : Integrable (fun _ : Ω => (1 : ℝ)) Q := integrable_const 1
    have hle : ∫ ω, φ ω ∂Q ≤ 1 := by
      have hmono := integral_mono hint hconst hφ1
      simpa using hmono
    linarith
  have hFeas_bddBelow : ∀ β : ℝ, BddBelow (Feas β) := by
    intro β
    refine ⟨0, ?_⟩
    intro y hy
    exact hFeas_nonneg β hy
  have hFeas_nonempty : ∀ β : ℝ, 0 ≤ β → (Feas β).Nonempty := by
    intro β hβ
    refine ⟨1, ?_⟩
    refine ⟨fun _ : Ω => (0 : ℝ), measurable_const, ?_, ?_, ?_⟩
    · intro ω
      norm_num
    · simpa using hβ
    · simp
  have hA_ne : (Feas α).Nonempty := hFeas_nonempty α hα.1
  have hB_ne : (Feas α').Nonempty := hFeas_nonempty α' hα'.1
  let D : Set ℝ := {d : ℝ | ∃ a ∈ Feas α, ∃ b ∈ Feas α', d = t * a + s * b}
  have hD_ne : D.Nonempty := by
    rcases hA_ne with ⟨a, ha⟩
    rcases hB_ne with ⟨b, hb⟩
    exact ⟨t * a + s * b, a, ha, b, hb, rfl⟩
  have hD_bdd : BddBelow D := by
    refine ⟨0, ?_⟩
    rintro d ⟨a, ha, b, hb, rfl⟩
    exact add_nonneg (mul_nonneg ht.le (hFeas_nonneg α ha))
      (mul_nonneg hs.le (hFeas_nonneg α' hb))
  have hD_sInf : sInf D = t * sInf (Feas α) + s * sInf (Feas α') := by
    apply le_antisymm
    · rw [csInf_le_iff hD_bdd hD_ne]
      intro l hl
      have hstep : ∀ a ∈ Feas α, l ≤ t * a + s * sInf (Feas α') := by
        intro a ha
        have hdiv : (l - t * a) / s ≤ sInf (Feas α') := by
          apply le_csInf hB_ne
          intro b hb
          have hld : l ≤ t * a + s * b := hl ⟨a, ha, b, hb, rfl⟩
          exact (div_le_iff₀ hs).mpr (by nlinarith [hld])
        have hmul := (div_le_iff₀ hs).mp hdiv
        nlinarith
      have hdiv' : (l - s * sInf (Feas α')) / t ≤ sInf (Feas α) := by
        apply le_csInf hA_ne
        intro a ha
        have hle := hstep a ha
        exact (div_le_iff₀ ht).mpr (by nlinarith [hle])
      have hfin := (div_le_iff₀ ht).mp hdiv'
      nlinarith
    · apply le_csInf hD_ne
      rintro d ⟨a, ha, b, hb, rfl⟩
      exact add_le_add
        (mul_le_mul_of_nonneg_left (csInf_le (hFeas_bddBelow α) ha) ht.le)
        (mul_le_mul_of_nonneg_left (csInf_le (hFeas_bddBelow α') hb) hs.le)
  have hSub : D ⊆ Feas (t * α + s * α') := by
    intro d hd
    rcases hd with ⟨a, ha, b, hb, rfl⟩
    rcases ha with ⟨φ, hφm, hφbd, hφPle, ha_eq⟩
    rcases hb with ⟨ψ, hψm, hψbd, hψPle, hb_eq⟩
    have hφ0 : ∀ ω, 0 ≤ φ ω := fun ω => (hφbd ω).1
    have hφ1 : ∀ ω, φ ω ≤ 1 := fun ω => (hφbd ω).2
    have hψ0 : ∀ ω, 0 ≤ ψ ω := fun ω => (hψbd ω).1
    have hψ1 : ∀ ω, ψ ω ≤ 1 := fun ω => (hψbd ω).2
    let φt : Ω → ℝ := fun ω => t * φ ω + s * ψ ω
    have hφt_meas : Measurable φt := by
      dsimp [φt]
      exact (measurable_const.mul hφm).add (measurable_const.mul hψm)
    have hφt_bd : ∀ ω, 0 ≤ φt ω ∧ φt ω ≤ 1 := by
      intro ω
      constructor
      · dsimp [φt]
        exact add_nonneg (mul_nonneg ht.le (hφ0 ω)) (mul_nonneg hs.le (hψ0 ω))
      · dsimp [φt]
        calc
          t * φ ω + s * ψ ω ≤ t * 1 + s * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hφ1 ω) ht.le)
              (mul_le_mul_of_nonneg_left (hψ1 ω) hs.le)
          _ = 1 := by linarith
    have ht_le1 : t ≤ 1 := by linarith
    have hs_le1 : s ≤ 1 := by linarith
    have h_tφ_P : Integrable (fun ω => t * φ ω) P := by
      apply hIntP
      · exact measurable_const.mul hφm
      · intro ω; exact mul_nonneg ht.le (hφ0 ω)
      · intro ω
        calc
          t * φ ω ≤ t * 1 := mul_le_mul_of_nonneg_left (hφ1 ω) ht.le
          _ ≤ 1 := by linarith
    have h_sψ_P : Integrable (fun ω => s * ψ ω) P := by
      apply hIntP
      · exact measurable_const.mul hψm
      · intro ω; exact mul_nonneg hs.le (hψ0 ω)
      · intro ω
        calc
          s * ψ ω ≤ s * 1 := mul_le_mul_of_nonneg_left (hψ1 ω) hs.le
          _ ≤ 1 := by linarith
    have h_tφ_Q : Integrable (fun ω => t * φ ω) Q := by
      apply hIntQ
      · exact measurable_const.mul hφm
      · intro ω; exact mul_nonneg ht.le (hφ0 ω)
      · intro ω
        calc
          t * φ ω ≤ t * 1 := mul_le_mul_of_nonneg_left (hφ1 ω) ht.le
          _ ≤ 1 := by linarith
    have h_sψ_Q : Integrable (fun ω => s * ψ ω) Q := by
      apply hIntQ
      · exact measurable_const.mul hψm
      · intro ω; exact mul_nonneg hs.le (hψ0 ω)
      · intro ω
        calc
          s * ψ ω ≤ s * 1 := mul_le_mul_of_nonneg_left (hψ1 ω) hs.le
          _ ≤ 1 := by linarith
    have hlinP : ∫ ω, φt ω ∂P = t * ∫ ω, φ ω ∂P + s * ∫ ω, ψ ω ∂P := by
      dsimp [φt]
      rw [integral_add h_tφ_P h_sψ_P, integral_const_mul, integral_const_mul]
    have hlinQ : ∫ ω, φt ω ∂Q = t * ∫ ω, φ ω ∂Q + s * ∫ ω, ψ ω ∂Q := by
      dsimp [φt]
      rw [integral_add h_tφ_Q h_sψ_Q, integral_const_mul, integral_const_mul]
    have hφtPle : ∫ ω, φt ω ∂P ≤ t * α + s * α' := by
      rw [hlinP]
      exact add_le_add (mul_le_mul_of_nonneg_left hφPle ht.le)
        (mul_le_mul_of_nonneg_left hψPle hs.le)
    refine ⟨φt, hφt_meas, hφt_bd, hφtPle, ?_⟩
    rw [ha_eq, hb_eq, hlinQ]
    nlinarith [hts]
  have hC_bdd : BddBelow (Feas (t * α + s * α')) :=
    hFeas_bddBelow (t * α + s * α')
  have hCsInf : sInf (Feas (t * α + s * α')) ≤ sInf D :=
    csInf_le_csInf hC_bdd hD_ne hSub
  calc
    sInf (Feas (t * α + s * α')) ≤ sInf D := hCsInf
    _ = t * sInf (Feas α) + s * sInf (Feas α') := hD_sInf
  /- @proof-region region.target-node.session.3e0f305cec1c0018 end -/

end Statlib.Imported

