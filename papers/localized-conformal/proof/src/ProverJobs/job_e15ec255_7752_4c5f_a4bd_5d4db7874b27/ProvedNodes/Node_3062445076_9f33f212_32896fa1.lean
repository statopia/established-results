import Lean
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Vocabulary
import ProverJobs.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Base

namespace PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e15ec255_7752_4c5f_a4bd_5d4db7874b27.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem iid_permutation_row_average_9f33f212 : ∀ {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Measure S) [IsProbabilityMeasure P]
    (Z : Fin (n + 1) → Ω → S)
    (hZ : ∀ i : Fin (n + 1), Measurable (Z i))
    (hIndep : iIndepFun Z μ)
    (hLaw : ∀ i : Fin (n + 1), IdentDistrib (Z i) id μ P)
    (B : Fin (n + 1) → Set (Fin (n + 1) → S))
    (hB : ∀ i : Fin (n + 1), MeasurableSet (B i))
    (hCov : ∀ (σ : Equiv.Perm (Fin (n + 1))) (z : Fin (n + 1) → S)
      (i : Fin (n + 1)), (z ∘ σ) ∈ B i ↔ z ∈ B (σ i)),
    let U : Ω → Fin (n + 1) → S := fun ω i => Z i ω
    μ.real (U ⁻¹' (B (Fin.last n))) =
      ∫ ω, (∑ i : Fin (n + 1),
        (B i).indicator (fun _ : Fin (n + 1) → S => (1 : ℝ)) (U ω) /
          ((n : ℝ) + 1)) ∂μ := by
  /- @proof-region region.target-node.session.c6bdc41c634727c0 begin -/
  classical
  intro Ω S _ _ n μ _ P _ Z hZ hIndep hLaw B hB hCov U
  let A : Fin (n + 1) → Set Ω := fun i => U ⁻¹' B i
  let F : Fin (n + 1) → Ω → ℝ := fun i ω =>
    (B i).indicator (fun _ => (1 : ℝ)) (U ω)
  change μ.real (A (Fin.last n)) =
    ∫ ω, ∑ i, F i ω / ((n : ℝ) + 1) ∂μ
  have hU : Measurable U := measurable_pi_lambda U hZ
  have hA (i : Fin (n + 1)) : MeasurableSet (A i) := hB i |>.preimage hU
  have hMarginal (i : Fin (n + 1)) : Measure.map (Z i) μ = P :=
    (hLaw i).map_eq.trans Measure.map_id
  have hJoint : Measure.map U μ = Measure.pi (fun _ : Fin (n + 1) => P) := by
    calc
      Measure.map U μ = Measure.pi (fun i => Measure.map (Z i) μ) :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ i).aemeasurable)).mp hIndep
      _ = _ := congrArg Measure.pi (funext hMarginal)
  have hPerm (σ : Equiv.Perm (Fin (n + 1))) :
      Measure.map (fun ω => U ω ∘ σ) μ = Measure.map U μ := by
    have hIndepσ : iIndepFun (fun i => Z (σ i)) μ :=
      (iIndepFun_precomp_of_bijective σ.bijective).mpr hIndep
    calc
      Measure.map (fun ω => U ω ∘ σ) μ =
          Measure.pi (fun i => Measure.map (Z (σ i)) μ) :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hZ (σ i)).aemeasurable)).mp hIndepσ
      _ = _ := (congrArg Measure.pi (funext fun i => hMarginal (σ i))).trans hJoint.symm
  have hRow (i : Fin (n + 1)) : μ.real (A i) = μ.real (A (Fin.last n)) := by
    let σ := Equiv.swap (Fin.last n) i
    have hσ : σ (Fin.last n) = i := Equiv.swap_apply_left _ _
    have hUσ : Measurable (fun ω => U ω ∘ σ) :=
      measurable_pi_lambda _ (fun j => hZ (σ j))
    have hPre : (fun ω => U ω ∘ σ) ⁻¹' B (Fin.last n) = A i := by
      ext ω
      change (U ω ∘ σ) ∈ B (Fin.last n) ↔ U ω ∈ B i
      simpa only [hσ] using hCov σ (U ω) (Fin.last n)
    have hm : (Measure.map (fun ω => U ω ∘ σ) μ) (B (Fin.last n)) =
        (Measure.map U μ) (B (Fin.last n)) :=
      congrArg (fun ν : Measure (Fin (n + 1) → S) => ν (B (Fin.last n))) (hPerm σ)
    rw [Measure.map_apply hUσ (hB _), Measure.map_apply hU (hB _), hPre] at hm
    exact congrArg ENNReal.toReal hm
  have hF (i : Fin (n + 1)) : F i = (A i).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    change (B i).indicator (fun _ => (1 : ℝ)) (U ω) =
      (U ⁻¹' B i).indicator (fun _ => (1 : ℝ)) ω
    by_cases h : U ω ∈ B i <;> simp [Set.indicator, h]
  have hInt (i : Fin (n + 1)) : Integrable (F i) μ := by
    rw [hF i]
    exact (integrable_const (1 : ℝ)).indicator (hA i)
  have hIntegral (i : Fin (n + 1)) : (∫ ω, F i ω ∂μ) = μ.real (A (Fin.last n)) := by
    rw [hF i, integral_indicator_const 1 (hA i)]
    simpa using hRow i
  simp_rw [← Finset.sum_div]
  rw [integral_div, integral_finset_sum _ (fun i _ => hInt i)]
  simp only [hIntegral, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hd : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ hd]
  /- @proof-region region.target-node.session.c6bdc41c634727c0 end -/

end

end Statlib.Imported

