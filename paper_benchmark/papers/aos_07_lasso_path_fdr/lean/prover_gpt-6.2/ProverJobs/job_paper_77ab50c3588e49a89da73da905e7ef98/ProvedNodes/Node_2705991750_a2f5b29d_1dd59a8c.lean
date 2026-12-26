import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem finite_product_square_energy_tendsto_a2f5b29d : ∀ (μ : Measure ℝ) (hProb : IsProbabilityMeasure μ)
    (hSquare : Integrable (fun x : ℝ => x ^ 2) μ)
    (B : ℝ) (hB : (∫ x : ℝ, x ^ 2 ∂μ) < B),
    Tendsto (fun k : ℕ => (Measure.pi (fun _ : Fin k => μ)).real
      {x : LassoVec k | (∑ j : Fin k, (x j) ^ 2) ≤ B * (k : ℝ)})
      atTop (𝓝 (1 : ℝ)) := by
  /- @proof-region region.target-node.session.59a0261177d33788 begin -/
  intro μ hProb hSquare B hB
  letI : IsProbabilityMeasure μ := hProb
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => μ)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i x => (x i) ^ 2
  have hXm (i : ℕ) : Measurable (X i) := by
    dsimp [X]
    fun_prop
  have hEval (i : ℕ) : MeasurePreserving (Function.eval i) P μ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => μ) i
  have hInd : iIndepFun X P :=
    iIndepFun_infinitePi (fun _ : ℕ => show Measurable (fun y : ℝ => y ^ 2) by fun_prop)
  have hID (i : ℕ) : IdentDistrib (X i) (fun y : ℝ => y ^ 2) P μ := by
    refine ⟨(hXm i).aemeasurable, hSquare.aestronglyMeasurable.aemeasurable, ?_⟩
    have hm : Measurable (fun y : ℝ => y ^ 2) := by fun_prop
    change Measure.map ((fun y : ℝ => y ^ 2) ∘ Function.eval i) P = _
    rw [← Measure.map_map hm (hEval i).measurable, (hEval i).map_eq]
  have hXi : Integrable (X 0) P :=
    ((hEval 0).integrable_comp hSquare.aestronglyMeasurable).2 hSquare
  let A : ℕ → (ℕ → ℝ) → ℝ :=
    fun k x => (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, X j x
  let M : ℝ := ∫ y : ℝ, y ^ 2 ∂μ
  have hAS : ∀ᵐ x ∂P, Tendsto (fun k => A k x) atTop (𝓝 M) := by
    have hs := strong_law_ae X hXi (fun _ _ hij => hInd.indepFun hij)
      (fun i => (hID i).trans (hID 0).symm)
    simpa only [A, M, smul_eq_mul, (hID 0).integral_eq] using hs
  let S : ℕ → Set (ℕ → ℝ) := fun k =>
    {x | (∑ j ∈ Finset.range k, X j x) ≤ B * (k : ℝ)}
  have hSm (k : ℕ) : MeasurableSet (S k) := by
    change MeasurableSet {x | (∑ j ∈ Finset.range k, X j x) ≤ B * (k : ℝ)}
    apply measurableSet_le <;> fun_prop (disch := assumption)
  have hlim : Tendsto (fun k => P.real (S k)) atTop (𝓝 (1 : ℝ)) := by
    letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
    let F : ℕ → (ℕ → ℝ) → ℝ := fun k => (S k).indicator 1
    have hFm (k : ℕ) : AEStronglyMeasurable (F k) P :=
      (measurable_const.indicator (hSm k)).aestronglyMeasurable
    have hFd (k : ℕ) : ∀ᵐ x ∂P, ‖F k x‖ ≤ (1 : ℝ) := by
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ S k <;> simp [F, hx]
    have hFt : ∀ᵐ x ∂P, Tendsto (fun k => F k x) atTop (𝓝 (1 : ℝ)) := by
      filter_upwards [hAS] with x hx
      have he : ∀ᶠ k in atTop, F k x = 1 := by
        filter_upwards [hx.eventually_lt_const hB, eventually_gt_atTop (0 : ℕ)] with k hk hkpos
        have hpos : 0 < (k : ℝ) := by exact_mod_cast hkpos
        have hmem : x ∈ S k := by
          change (∑ j ∈ Finset.range k, X j x) ≤ B * (k : ℝ)
          rw [mul_comm B]
          exact (inv_mul_le_iff₀ hpos).mp (le_of_lt hk)
        simp [F, hmem]
      apply tendsto_const_nhds.congr'
      filter_upwards [he] with k hk using hk.symm
    have hi (k : ℕ) : (∫ x, F k x ∂P) = P.real (S k) := integral_indicator_one (hSm k)
    simpa only [hi, integral_const, probReal_univ, one_smul] using
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hFm
        (integrable_const 1) hFd hFt
  have hfinite (k : ℕ) : P.real (S k) = (Measure.pi (fun _ : Fin k => μ)).real
      {x : LassoVec k | (∑ j : Fin k, (x j) ^ 2) ≤ B * (k : ℝ)} := by
    let e : Fin k ≃ ↥(Finset.range k) :=
      ⟨fun i => ⟨i.val, Finset.mem_range.mpr i.isLt⟩,
        fun j => ⟨j.val, Finset.mem_range.mp j.property⟩,
        fun _ => rfl, fun _ => rfl⟩
    let R : (ℕ → ℝ) → (↥(Finset.range k) → ℝ) := (Finset.range k).restrict
    have hR : MeasurePreserving R P (Measure.pi fun _ : ↥(Finset.range k) => μ) :=
      ⟨(Finset.range k).measurable_restrict, Measure.infinitePi_map_restrict (fun _ : ℕ => μ)⟩
    let Q := MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e.symm
    have hQ : MeasurePreserving Q (Measure.pi fun _ : ↥(Finset.range k) => μ)
        (Measure.pi fun _ : Fin k => μ) :=
      measurePreserving_piCongrLeft (fun _ : Fin k => μ) e.symm
    let T : Set (LassoVec k) := {x | (∑ j : Fin k, (x j) ^ 2) ≤ B * (k : ℝ)}
    have hT : MeasurableSet T := by
      change MeasurableSet {x : LassoVec k | (∑ j : Fin k, (x j) ^ 2) ≤ B * (k : ℝ)}
      apply measurableSet_le <;> fun_prop
    have hpre : (Q ∘ R) ⁻¹' T = S k := by
      ext x
      change ((∑ j : Fin k, (Q (R x) j) ^ 2) ≤ B * (k : ℝ)) ↔
        ((∑ j ∈ Finset.range k, X j x) ≤ B * (k : ℝ))
      have heval (j : Fin k) : Q (R x) j = x j.val := by
        change (MeasurableEquiv.piCongrLeft (fun _ : Fin k => ℝ) e.symm) (R x) j = _
        rw [MeasurableEquiv.coe_piCongrLeft]
        have hj := Equiv.piCongrLeft_apply_apply (fun _ : Fin k => ℝ) e.symm (R x) (e j)
        simpa only [Equiv.symm_apply_apply] using hj
      simp only [heval, X]
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (x j) ^ 2) k]
    have hp := (hQ.comp hR).measure_preimage hT.nullMeasurableSet
    rw [hpre] at hp
    exact congrArg ENNReal.toReal hp
  exact hlim.congr' (Eventually.of_forall hfinite)
  /- @proof-region region.target-node.session.59a0261177d33788 end -/

end

end Statlib.Imported

