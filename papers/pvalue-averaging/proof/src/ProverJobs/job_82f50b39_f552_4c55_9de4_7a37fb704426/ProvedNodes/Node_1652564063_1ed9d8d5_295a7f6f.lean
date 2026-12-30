import Lean
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Vocabulary
import ProverJobs.job_82f50b39_f552_4c55_9de4_7a37fb704426.Base

namespace PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_82f50b39_f552_4c55_9de4_7a37fb704426.Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem canonical_mean_order_1ed9d8d5 : ∀ (K : ℕ) (hK : 0 < K)
    (φ : unitInterval → EReal) (hφ_cont : Continuous φ)
    (hφ_mono : StrictMono φ ∨ StrictAnti φ),
    Measurable (quasiArithmeticPMean (K := K) φ) ∧
      Monotone (quasiArithmeticPMean (K := K) φ) ∧
      (∀ p : Fin K → unitInterval,
        φ (quasiArithmeticPMean φ p) = averagingERealMean (fun i : Fin K => φ (p i))) := by
  /- @proof-region region.target-node.session.53e4b7292b0a15f5 begin -/
  intro K hK φ hφ_cont hφ_mono
  classical
  let i₀ : Fin K := ⟨0, hK⟩
  have hkR : (K : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hK)
  have hmean_mono : Monotone (averagingERealMean (K := K)) := by
    intro x y hxy
    by_cases hxbot : ∃ i, x i = ⊥
    · simpa only [averagingERealMean, if_pos hxbot] using
        (bot_le : (⊥ : EReal) ≤ averagingERealMean y)
    have hybot : ¬ ∃ i, y i = ⊥ := by
      rintro ⟨i, hi⟩
      exact hxbot ⟨i, le_bot_iff.mp (hi ▸ hxy i)⟩
    by_cases hytop : ∃ i, y i = ⊤
    · simpa only [averagingERealMean, if_neg hybot, if_pos hytop] using
        (le_top : averagingERealMean x ≤ (⊤ : EReal))
    have hxtop : ¬ ∃ i, x i = ⊤ := by
      rintro ⟨i, hi⟩
      exact hytop ⟨i, top_le_iff.mp (hi ▸ hxy i)⟩
    rw [averagingERealMean, averagingERealMean, if_neg hxbot, if_neg hxtop,
      if_neg hybot, if_neg hytop, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => EReal.toReal_le_toReal (hxy i)
        (fun hi => hxbot ⟨i, hi⟩) (fun hi => hytop ⟨i, hi⟩)) (by positivity)
  have hmean_const (z : EReal) : averagingERealMean (fun _ : Fin K => z) = z := by
    by_cases hzbot : z = ⊥
    · subst z
      unfold averagingERealMean
      rw [if_pos ⟨i₀, rfl⟩]
    have hb : ¬ ∃ i : Fin K, (fun _ : Fin K => z) i = ⊥ := by
      rintro ⟨i, hi⟩
      exact hzbot hi
    by_cases hztop : z = ⊤
    · subst z
      unfold averagingERealMean
      rw [if_neg hb, if_pos ⟨i₀, rfl⟩]
    have ht : ¬ ∃ i : Fin K, (fun _ : Fin K => z) i = ⊤ := by
      rintro ⟨i, hi⟩
      exact hztop hi
    unfold averagingERealMean
    rw [if_neg hb, if_neg ht]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ hkR, EReal.coe_toReal hztop hzbot]
  have hbetween (p : Fin K → unitInterval) (a b : EReal)
      (ha : ∀ i, a ≤ φ (p i)) (hb : ∀ i, φ (p i) ≤ b) :
      averagingERealMean (fun i => φ (p i)) ∈ Set.Icc a b := by
    constructor
    · simpa only [hmean_const] using
        (hmean_mono ha : averagingERealMean (fun _ : Fin K => a) ≤
          averagingERealMean (fun i => φ (p i)))
    · simpa only [hmean_const] using
        (hmean_mono hb : averagingERealMean (fun i => φ (p i)) ≤
          averagingERealMean (fun _ : Fin K => b))
  have hgen (p : Fin K → unitInterval) :
      φ (quasiArithmeticPMean φ p) = averagingERealMean (fun i => φ (p i)) := by
    unfold quasiArithmeticPMean
    apply Function.invFun_eq
    have hc : IsPreconnected (Set.univ : Set unitInterval) :=
      preconnectedSpace_iff_univ.mp inferInstance
    have hz (p : unitInterval) : (0 : unitInterval) ≤ p := unitInterval.nonneg p
    have ho (p : unitInterval) : p ≤ (1 : unitInterval) := unitInterval.le_one p
    rcases hφ_mono with hm | hm
    · obtain ⟨u, _, hu⟩ := hc.intermediate_value (Set.mem_univ (0 : unitInterval))
        (Set.mem_univ (1 : unitInterval)) hφ_cont.continuousOn
        (hbetween p _ _ (fun i => hm.monotone (hz (p i))) (fun i => hm.monotone (ho (p i))))
      exact ⟨u, hu⟩
    · obtain ⟨u, _, hu⟩ := hc.intermediate_value (Set.mem_univ (1 : unitInterval))
        (Set.mem_univ (0 : unitInterval)) hφ_cont.continuousOn
        (hbetween p _ _ (fun i => hm.antitone (ho (p i))) (fun i => hm.antitone (hz (p i))))
      exact ⟨u, hu⟩
  refine ⟨?_, ?_, hgen⟩
  · have hinj : Function.Injective φ := hφ_mono.elim (fun hm => hm.injective) (fun hm => hm.injective)
    apply (hφ_cont.isClosedEmbedding hinj).measurableEmbedding.measurable_comp_iff.mp
    have heq : φ ∘ quasiArithmeticPMean (K := K) φ =
        (fun p => averagingERealMean (fun i => φ (p i))) := funext hgen
    rw [heq]
    have hcoord (i : Fin K) : Measurable (fun p : Fin K → unitInterval => φ (p i)) :=
      hφ_cont.measurable.comp (measurable_pi_apply i)
    have htest (z : EReal) : MeasurableSet {p : Fin K → unitInterval | ∃ i, φ (p i) = z} := by
      have hsets (i : Fin K) : MeasurableSet {p : Fin K → unitInterval | φ (p i) = z} :=
        hcoord i (measurableSet_eq (a := z))
      rw [show {p : Fin K → unitInterval | ∃ i, φ (p i) = z} =
          ⋃ i : Fin K, {p : Fin K → unitInterval | φ (p i) = z} by ext p; simp]
      measurability
    have hsum : Measurable (fun p : Fin K → unitInterval => ∑ i : Fin K, (φ (p i)).toReal) :=
      Finset.measurable_sum Finset.univ (fun i _ => (hcoord i).ereal_toReal)
    simp only [averagingERealMean]
    exact Measurable.ite (htest ⊥) measurable_const
      (Measurable.ite (htest ⊤) measurable_const (hsum.div_const (K : ℝ)).coe_real_ereal)
  · intro p q hpq
    rcases hφ_mono with hm | hm
    · apply hm.le_iff_le.mp
      rw [hgen, hgen]
      exact hmean_mono (fun i => hm.monotone (hpq i))
    · apply hm.le_iff_ge.mp
      rw [hgen, hgen]
      exact hmean_mono (fun i => hm.antitone (hpq i))
  /- @proof-region region.target-node.session.53e4b7292b0a15f5 end -/

end Statlib.Imported

