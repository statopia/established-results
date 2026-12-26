import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_6ec7e00eb74349998033

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9

open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported
open PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem rectangle_sum_face_variance_4157ae88 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (zeta : Fin n → Ω → Fin r → ℝ)
    (hn : 0 < n) (hp : 0 < p) (hr : 0 < r) (hd : 0 ≤ delta)
    (hinj : Function.Injective (Matrix.mulVec Gamma))
    (hrow : ∀ j : Fin p, (∑ k : Fin r, (Gamma j k) ^ 2) = 1)
    (hz : ∀ i : Fin n, Measurable (zeta i))
    (hind : iIndepFun zeta P)
    (hzc : ∀ i : Fin n, (∫ ω, zeta i ω ∂P) = 0)
    (hzCov : ∀ j k : Fin r,
      (∑ i : Fin n, ∫ ω, zeta i ω j * zeta i ω k ∂P) =
        (1 : Matrix (Fin r) (Fin r) ℝ) j k)
    (hbound : ∀ i : Fin n, ∀ᵐ ω ∂P, rectangleFaceNorm Gamma (zeta i ω) ≤ delta),
    let S : Ω → Fin r → ℝ := fun ω => ∑ i : Fin n, zeta i ω
    ∀ alpha : Fin (2 * p),
      variance (fun ω => rectangleFaceProjection Gamma alpha (S ω)) P = 1 := by
  /- @proof-region region.target-node.session.02bb31c0c4052514 begin -/
  classical
  intro Ω _ P _ n p r delta Gamma zeta hn hp hr hd hinj hrow hz hind hzc hzCov hbound S alpha
  let A := Gamma.mulVecLin
  obtain ⟨B, hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let D : (Fin p → ℝ) →L[ℝ] (Fin r → ℝ) := B.toContinuousLinearMap
  have hDA (x : Fin r → ℝ) : D (Gamma.mulVec x) = x :=
    congrArg (fun f : (Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ) => f x) hB
  have hb (i : Fin n) : ∀ᵐ ω ∂P, ‖zeta i ω‖ ≤ ‖D‖ * delta := by
    filter_upwards [hbound i] with ω hω
    calc
      ‖zeta i ω‖ = ‖D (Gamma.mulVec (zeta i ω))‖ := by rw [hDA]
      _ ≤ ‖D‖ * ‖Gamma.mulVec (zeta i ω)‖ := D.le_opNorm _
      _ ≤ ‖D‖ * delta := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  have hproj : ∃ c : Fin r → ℝ, (∑ j, c j ^ 2) = 1 ∧
      ∀ x, rectangleFaceProjection Gamma alpha x = ∑ j, c j * x j := by
    unfold rectangleFaceProjection
    generalize Fin.cast (two_mul p) alpha = a
    refine Fin.addCases (motive := fun a => ∃ c : Fin r → ℝ, (∑ j, c j ^ 2) = 1 ∧
      ∀ x : Fin r → ℝ, Fin.addCases (fun j : Fin p => Gamma.mulVec x j)
        (fun j : Fin p => -(Gamma.mulVec x j)) a = ∑ j, c j * x j) ?_ ?_ a
    · intro j
      refine ⟨Gamma j, hrow j, fun x => ?_⟩
      rw [Fin.addCases_left]
      rfl
    · intro j
      refine ⟨fun k => -Gamma j k, by simpa using hrow j, fun x => ?_⟩
      rw [Fin.addCases_right]
      change -(∑ k, Gamma j k * x k) = ∑ k, -Gamma j k * x k
      simp
  obtain ⟨c, hc, hproj⟩ := hproj
  let L : (Fin r → ℝ) →L[ℝ] ℝ := ∑ j, c j • ContinuousLinearMap.proj j
  have hL (x : Fin r → ℝ) : L x = ∑ j, c j * x j := by
    simp [L, ContinuousLinearMap.sum_apply]
  let Y : Fin n → Ω → ℝ := fun i ω => L (zeta i ω)
  have hYm (i : Fin n) : Measurable (Y i) := L.continuous.measurable.comp (hz i)
  have hY (i : Fin n) : MemLp (Y i) 2 P := by
    refine MemLp.of_bound (hYm i).aestronglyMeasurable (‖L‖ * (‖D‖ * delta)) ?_
    filter_upwards [hb i] with ω hω
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hω (norm_nonneg _))
  have hzi (i : Fin n) : Integrable (zeta i) P := by
    exact (MemLp.of_bound (p := 1) (hz i).aestronglyMeasurable _ (hb i)).integrable le_rfl
  have hYc (i : Fin n) : (∫ ω, Y i ω ∂P) = 0 := by
    change (∫ ω, L (zeta i ω) ∂P) = 0
    rw [L.integral_comp_comm (hzi i), hzc i, map_zero]
  have hcoord (i : Fin n) (j : Fin r) : MemLp (fun ω => zeta i ω j) 2 P := by
    let E : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have hm : Measurable (fun ω => zeta i ω j) := E.continuous.measurable.comp (hz i)
    refine MemLp.of_bound hm.aestronglyMeasurable (‖D‖ * delta) ?_
    filter_upwards [hb i] with ω hω
    exact (norm_le_pi_norm (zeta i ω) j).trans hω
  have hvar : variance (∑ i, Y i) P = ∑ i, ∫ ω, Y i ω ^ 2 ∂P := by
    rw [IndepFun.variance_sum (fun i _ => hY i) (by
      intro i _ j _ hij
      exact (hind.indepFun hij).comp L.continuous.measurable L.continuous.measurable)]
    exact Finset.sum_congr rfl fun i _ =>
      variance_of_integral_eq_zero (hYm i).aemeasurable (hYc i)
  have hS : (fun ω => rectangleFaceProjection Gamma alpha (S ω)) = ∑ i, Y i := by
    funext ω
    rw [Finset.sum_apply, hproj, ← hL]
    change L (∑ i, zeta i ω) = ∑ i, L (zeta i ω)
    exact map_sum L _ _
  rw [hS, hvar]
  let m (i : Fin n) (j k : Fin r) := ∫ ω, zeta i ω j * zeta i ω k ∂P
  have hprod (i : Fin n) (j k : Fin r) :
      Integrable (fun ω => (c j * c k) * (zeta i ω j * zeta i ω k)) P :=
    ((hcoord i j).integrable_mul (hcoord i k)).const_mul _
  have hsq (i : Fin n) (ω : Ω) : Y i ω ^ 2 =
      ∑ j, ∑ k, (c j * c k) * (zeta i ω j * zeta i ω k) := by
    change (L (zeta i ω)) ^ 2 = _
    rw [hL, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hm (i : Fin n) : (∫ ω, Y i ω ^ 2 ∂P) = ∑ j, ∑ k, (c j * c k) * m i j k := by
    simp_rw [hsq i]
    rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => hprod i j k))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finset_sum _ (fun k _ => hprod i j k)]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  calc
    (∑ i, ∫ ω, Y i ω ^ 2 ∂P) = ∑ i, ∑ j, ∑ k, (c j * c k) * m i j k :=
      Finset.sum_congr rfl fun i _ => hm i
    _ = ∑ j, ∑ i, ∑ k, (c j * c k) * m i j k := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, (c j * c k) * m i j k :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ k, (c j * c k) * (1 : Matrix (Fin r) (Fin r) ℝ) j k := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, show (∑ i, m i j k) = _ from hzCov j k]
    _ = ∑ j, c j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [Matrix.one_apply, pow_two]
      · intro k _ hkj
        simp [Matrix.one_apply, Ne.symm hkj]
      · simp
    _ = 1 := hc
  /- @proof-region region.target-node.session.02bb31c0c4052514 end -/

end Statlib.Imported

