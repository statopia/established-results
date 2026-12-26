import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_2811609327_81f17e42_9d6e0965

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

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
theorem lasso_response_energy_gaussian_product_transport_a203f978 : ∀ (n p : ℕ) (hnPos : 0 < n) (hpPos : 0 < p)
    (prior : Measure ℝ) (hProb : IsProbabilityMeasure prior)
    (s : ℝ≥0) (a t : ℝ),
    let P : Measure (LassoVec p) := Measure.pi (fun _ : Fin p => prior)
    let G : Measure (LassoVec n) := Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    let A (b : LassoVec p) : ℝ :=
      (∑ j : Fin p, (b j) ^ 2) / (p : ℝ) + ((n : ℝ) / (p : ℝ)) * (s : ℝ) ^ 2
    let B (w : LassoVec n) : ℝ := (∑ i : Fin n, (w i) ^ 2) / (n : ℝ)
    (lassoWorkingLaw n p prior s).real
        {sample : LassoSample n p |
          t < |(∑ i : Fin n, (lassoResponse sample i) ^ 2) / (p : ℝ) - a|} =
      (P.prod G).real {bw : LassoVec p × LassoVec n | t < |A bw.1 * B bw.2 - a|} := by
  /- @proof-region region.target-node.session.79b2abf93aa9ff6c begin -/
  intro n p hnPos hpPos prior hProb s a t P G A B
  let H : Measure (LassoVec p) := Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹))
  let D : Measure (LassoDesign n p) := Measure.pi (fun _ : Fin n => H)
  let Z : Measure (LassoVec n) := Measure.pi (fun _ : Fin n => gaussianReal 0 (s ^ 2))
  have hH : IsProbabilityMeasure H := by dsimp [H]; infer_instance
  letI : ∀ _ : Fin n, IsProbabilityMeasure H := fun _ => hH
  letI : IsProbabilityMeasure D := Measure.pi.instIsProbabilityMeasure (fun _ : Fin n => H)
  letI : IsProbabilityMeasure Z := by dsimp [Z]; infer_instance
  letI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  letI : IsProbabilityMeasure G := by dsimp [G]; infer_instance
  let sq (x : ℝ) : ℝ≥0 := Real.toNNReal (x ^ 2)
  let v (b : LassoVec p) : ℝ≥0 :=
    (∑ j : Fin p, sq (b j) * (n : ℝ≥0)⁻¹) + s ^ 2
  let R (b : LassoVec p) (xz : LassoDesign n p × LassoVec n) : LassoVec n :=
    lassoResponse (xz.1, b, xz.2)
  let S (b : LassoVec p) (w : LassoVec n) : LassoVec n :=
    fun i => Real.sqrt (v b : ℝ) * w i
  have hR (b : LassoVec p) : Measure.map (R b) (D.prod Z) = Measure.map (S b) G :=
    lasso_fixed_signal_gaussian_response_map_81f17e42 n p hnPos hpPos s b
  have henergy (b : LassoVec p) (w : LassoVec n) :
      (∑ i : Fin n, (S b w i) ^ 2) / (p : ℝ) = A b * B w := by
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnPos)
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpPos)
    have hsqrt : (Real.sqrt (v b : ℝ)) ^ 2 = (v b : ℝ) :=
      Real.sq_sqrt (NNReal.coe_nonneg _)
    simp only [S, mul_pow, hsqrt, ← Finset.mul_sum, A, B]
    have hv : (v b : ℝ) = (∑ j : Fin p, (b j) ^ 2) * (n : ℝ)⁻¹ + (s : ℝ) ^ 2 := by
      simp only [v, NNReal.coe_add, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_inv,
        NNReal.coe_natCast, NNReal.coe_pow, ← Finset.sum_mul]
      simp [sq, Real.coe_toNNReal _ (sq_nonneg _)]
    rw [hv]
    field_simp
    <;> ring
  let E : Set (LassoVec n) := {y | t < |(∑ i : Fin n, (y i) ^ 2) / (p : ℝ) - a|}
  let F : Set (LassoVec p × LassoVec n) := {bw | t < |A bw.1 * B bw.2 - a|}
  let K : Set (LassoVec p × (LassoDesign n p × LassoVec n)) :=
    {bxz | R bxz.1 bxz.2 ∈ E}
  have hE : MeasurableSet E := by
    dsimp [E]
    apply measurableSet_lt measurable_const
    fun_prop
  have hF : MeasurableSet F := by
    dsimp [F, A, B]
    apply measurableSet_lt measurable_const
    fun_prop
  have hK : MeasurableSet K := by
    change MeasurableSet ((fun bxz : LassoVec p × (LassoDesign n p × LassoVec n) =>
      R bxz.1 bxz.2) ⁻¹' E)
    apply hE.preimage
    apply measurable_pi_lambda
    intro i
    dsimp [R, lassoResponse]
    fun_prop
  have hsection (b : LassoVec p) : (D.prod Z) (Prod.mk b ⁻¹' K) = G (Prod.mk b ⁻¹' F) := by
    have hmR : Measurable (R b) := by
      apply measurable_pi_lambda
      intro i
      dsimp [R, lassoResponse]
      fun_prop
    have hmS : Measurable (S b) := by
      apply measurable_pi_lambda
      intro i
      dsimp [S]
      fun_prop
    have hpre : S b ⁻¹' E = Prod.mk b ⁻¹' F := by
      ext w
      change (t < |(∑ i : Fin n, (S b w i) ^ 2) / (p : ℝ) - a|) ↔
        (t < |A b * B w - a|)
      rw [henergy]
    change (D.prod Z) (R b ⁻¹' E) = G (Prod.mk b ⁻¹' F)
    rw [← hpre, ← Measure.map_apply hmR hE, hR, Measure.map_apply hmS hE]
  have hperm : MeasurePreserving (fun d : LassoSample n p => (d.2.1, d.1, d.2.2))
      (D.prod (P.prod Z)) (P.prod (D.prod Z)) := by
    have h₁ := (measurePreserving_prodAssoc D P Z).symm MeasurableEquiv.prodAssoc
    have h₂ : MeasurePreserving Prod.swap (D.prod P) (P.prod D) :=
      Measure.measurePreserving_swap
    exact (measurePreserving_prodAssoc P D Z).comp ((h₂.prod (MeasurePreserving.id Z)).comp h₁)
  simp only [Measure.real_def]
  congr 1
  change (D.prod (P.prod Z)) ((fun d : LassoSample n p => (d.2.1, d.1, d.2.2)) ⁻¹' K) =
    (P.prod G) F
  rw [hperm.measure_preimage hK.nullMeasurableSet, Measure.prod_apply hK, Measure.prod_apply hF]
  simp only [hsection]
  /- @proof-region region.target-node.session.79b2abf93aa9ff6c end -/

end

end Statlib.Imported

