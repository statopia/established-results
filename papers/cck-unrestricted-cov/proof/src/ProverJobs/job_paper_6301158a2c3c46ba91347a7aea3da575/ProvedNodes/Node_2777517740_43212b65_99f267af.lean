import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem copy_moment_contractions_43212b65 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n r : ℕ) (Z : Fin n → Ω → Support r)
    (hZMeas : ∀ i : Fin n, Measurable (Z i))
    (hZBound : ∀ i : Fin n, ∃ C : ℝ, ∀ᵐ omega ∂P, ‖Z i omega‖ ≤ C)
    (hcov : ∀ j k : Fin r,
      (∑ i : Fin n, ∫ omega, (
        let x := EuclideanSpace.equiv (Fin r) ℝ (Z i omega)
        x j * x k) ∂P) = if j = k then 1 else 0),
    let e := EuclideanSpace.basisFun (Fin r) ℝ
    let coord := EuclideanSpace.equiv (Fin r) ℝ
    let mu := fun i : Fin n => Measure.map (Z i) P
    (∀ B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Support r) ℝ,
      ((∑ i : Fin n, ∫ z, B ![z, z] ∂(mu i)) =
        ∑ j : Fin r, B ![e j, e j]) ∧
      (∀ i : Fin n, Integrable (fun z : Support r => B ![z, z]) (mu i))) ∧
    (∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Support r) ℝ,
      ((∑ i : Fin n, ∫ z, T ![z, z, z] ∂(mu i)) =
        ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          T ![e j, e k, e l] * thirdTensor P Z j k l) ∧
      (∀ i : Fin n, Integrable (fun z : Support r => T ![z, z, z]) (mu i))) ∧
    (∀ (i : Fin n) (j k : Fin r),
      Integrable (fun omega : Ω => coord (Z i omega) j * coord (Z i omega) k) P) ∧
    (∀ (i : Fin n) (j k l : Fin r),
      Integrable (fun omega : Ω =>
        coord (Z i omega) j * coord (Z i omega) k * coord (Z i omega) l) P) := by
  /- @proof-region region.target-node.session.494e62ec96b7b93c begin -/
  classical
  intro Ω _ P _ n r Z hZMeas hZBound hcov e coord mu
  have hcoord (j : Fin r) : Continuous (fun x : Support r => coord x j) := by
    fun_prop
  have hcoord_le (x : Support r) (j : Fin r) : ‖coord x j‖ ≤ ‖x‖ :=
    PiLp.norm_apply_le x j
  have hbounded (i : Fin n) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂P, ‖Z i ω‖ ≤ C := by
    obtain ⟨C, hC⟩ := hZBound i
    exact ⟨max C 0, le_max_right _ _, hC.mono fun ω hω => hω.trans (le_max_left _ _)⟩
  have h2 (i : Fin n) (j k : Fin r) :
      Integrable (fun ω => coord (Z i ω) j * coord (Z i ω) k) P := by
    obtain ⟨C, hC, hAE⟩ := hbounded i
    have hm := ((hcoord j).measurable.comp (hZMeas i)).mul
      ((hcoord k).measurable.comp (hZMeas i))
    apply Integrable.of_bound hm.aestronglyMeasurable (C * C)
    filter_upwards [hAE] with ω hω
    rw [norm_mul]
    exact mul_le_mul ((hcoord_le _ _).trans hω) ((hcoord_le _ _).trans hω)
      (norm_nonneg _) hC
  have h3 (i : Fin n) (j k l : Fin r) :
      Integrable (fun ω => coord (Z i ω) j * coord (Z i ω) k * coord (Z i ω) l) P := by
    obtain ⟨C, hC, hAE⟩ := hbounded i
    have hm := (((hcoord j).measurable.comp (hZMeas i)).mul
      ((hcoord k).measurable.comp (hZMeas i))).mul
      ((hcoord l).measurable.comp (hZMeas i))
    apply Integrable.of_bound hm.aestronglyMeasurable (C * C * C)
    filter_upwards [hAE] with ω hω
    rw [norm_mul, norm_mul]
    exact mul_le_mul
      (mul_le_mul ((hcoord_le _ _).trans hω) ((hcoord_le _ _).trans hω)
        (norm_nonneg _) hC)
      ((hcoord_le _ _).trans hω) (norm_nonneg _) (mul_nonneg hC hC)
  have he (z : Support r) : (∑ j : Fin r, coord z j • e j) = z := by
    simpa only [EuclideanSpace.basisFun_repr] using e.sum_repr z
  have hslot {d : ℕ} (F : ContinuousMultilinearMap ℝ (fun _ : Fin d => Support r) ℝ)
      (v : Fin d → Support r) (a : Fin d) (z : Support r) :
      F (Function.update v a z) =
        ∑ j : Fin r, coord z j * F (Function.update v a (e j)) := by
    calc
      F (Function.update v a z) = F (Function.update v a (∑ j : Fin r, coord z j • e j)) :=
        congrArg (fun x => F (Function.update v a x)) (he z).symm
      _ = ∑ j : Fin r, F (Function.update v a (coord z j • e j)) :=
        F.toMultilinearMap.map_update_sum Finset.univ a (fun j => coord z j • e j) v
      _ = _ := Finset.sum_congr rfl fun j _ =>
        F.toMultilinearMap.map_update_smul v a (coord z j) (e j)
  have hBexp (B : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Support r) ℝ)
      (z : Support r) : B ![z, z] = ∑ j : Fin r, ∑ k : Fin r,
        B ![e j, e k] * (coord z j * coord z k) := by
    have u0 (x y w : Support r) : Function.update ![x, y] 0 w = ![w, y] := by
      funext a
      fin_cases a <;> simp [Function.update]
    have u1 (x y w : Support r) : Function.update ![x, y] 1 w = ![x, w] := by
      funext a
      fin_cases a <;> simp [Function.update]
    have s0 (x y : Support r) : B ![x, y] = ∑ j : Fin r, coord x j * B ![e j, y] := by
      simpa only [u0] using hslot B ![x, y] 0 x
    have s1 (x y : Support r) : B ![x, y] = ∑ k : Fin r, coord y k * B ![x, e k] := by
      simpa only [u1] using hslot B ![x, y] 1 y
    rw [s0 z z]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [s1 (e j) z, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hTexp (T : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Support r) ℝ)
      (z : Support r) : T ![z, z, z] = ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
        T ![e j, e k, e l] * (coord z j * coord z k * coord z l) := by
    have u0 (x y w v : Support r) : Function.update ![x, y, w] 0 v = ![v, y, w] := by
      funext a
      fin_cases a <;> simp [Function.update]
    have u1 (x y w v : Support r) : Function.update ![x, y, w] 1 v = ![x, v, w] := by
      funext a
      fin_cases a <;> simp [Function.update]
    have u2 (x y w v : Support r) : Function.update ![x, y, w] 2 v = ![x, y, v] := by
      funext a
      fin_cases a <;> simp [Function.update]
    have s0 (x y w : Support r) : T ![x, y, w] =
        ∑ j : Fin r, coord x j * T ![e j, y, w] := by
      simpa only [u0] using hslot T ![x, y, w] 0 x
    have s1 (x y w : Support r) : T ![x, y, w] =
        ∑ j : Fin r, coord y j * T ![x, e j, w] := by
      simpa only [u1] using hslot T ![x, y, w] 1 y
    have s2 (x y w : Support r) : T ![x, y, w] =
        ∑ j : Fin r, coord w j * T ![x, y, e j] := by
      simpa only [u2] using hslot T ![x, y, w] 2 w
    rw [s0 z z z]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [s1 (e j) z z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [s2 (e j) (e k) z]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hiSum {d : ℕ} (f : Fin d → Ω → ℝ) (hf : ∀ j, Integrable (f j) P) :
      Integrable (fun ω => ∑ j, f j ω) P :=
    integrable_finset_sum Finset.univ fun j _ => hf j
  have hIntSum {d : ℕ} (f : Fin d → Ω → ℝ) (hf : ∀ j, Integrable (f j) P) :
      (∫ ω, ∑ j, f j ω ∂P) = ∑ j, ∫ ω, f j ω ∂P :=
    integral_finset_sum Finset.univ fun j _ => hf j
  have hMap (i : Fin n) (f : Support r → ℝ) (hf : Continuous f)
      (hi : Integrable (fun ω => f (Z i ω)) P) :
      (∫ z, f z ∂(mu i)) = (∫ ω, f (Z i ω) ∂P) ∧ Integrable f (mu i) := by
    have hm : AEStronglyMeasurable f (mu i) := hf.measurable.aestronglyMeasurable
    exact ⟨integral_map (hZMeas i).aemeasurable hm,
      (integrable_map_measure hm (hZMeas i).aemeasurable).2 hi⟩
  refine ⟨?_, ?_, h2, h3⟩
  · intro B
    let f (i : Fin n) (j k : Fin r) (ω : Ω) :=
      B ![e j, e k] * (coord (Z i ω) j * coord (Z i ω) k)
    have hf (i : Fin n) (j k : Fin r) : Integrable (f i j k) P :=
      (h2 i j k).const_mul _
    have heq (i : Fin n) : (fun ω => B ![Z i ω, Z i ω]) =
        (fun ω => ∑ j, ∑ k, f i j k ω) := funext fun ω => hBexp B (Z i ω)
    have hcont : Continuous (fun z : Support r => B ![z, z]) := by
      apply B.cont.comp
      apply continuous_pi
      intro a
      fin_cases a <;> exact continuous_id
    have hm (i : Fin n) := hMap i (fun z => B ![z, z]) hcont (by
      rw [heq i]
      exact hiSum _ fun j => hiSum _ (hf i j))
    refine ⟨?_, fun i => (hm i).2⟩
    have hmoment (i : Fin n) :
        (∫ z, B ![z, z] ∂(mu i)) = ∑ j : Fin r, ∑ k : Fin r,
          B ![e j, e k] * (∫ ω, coord (Z i ω) j * coord (Z i ω) k ∂P) := by
      rw [(hm i).1]
      change (∫ ω, (fun w => B ![Z i w, Z i w]) ω ∂P) = _
      rw [heq i, hIntSum _ (fun j => hiSum _ (hf i j))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hIntSum _ (hf i j)]
      exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    calc
      _ = ∑ i : Fin n, ∑ j : Fin r, ∑ k : Fin r,
          B ![e j, e k] * (∫ ω, coord (Z i ω) j * coord (Z i ω) k ∂P) :=
        Finset.sum_congr rfl fun i _ => hmoment i
      _ = ∑ j : Fin r, ∑ i : Fin n, ∑ k : Fin r,
          B ![e j, e k] * (∫ ω, coord (Z i ω) j * coord (Z i ω) k ∂P) := Finset.sum_comm
      _ = ∑ j : Fin r, ∑ k : Fin r, ∑ i : Fin n,
          B ![e j, e k] * (∫ ω, coord (Z i ω) j * coord (Z i ω) k ∂P) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc (k : Fin r) :
            (∑ i : Fin n, ∫ ω, coord (Z i ω) j * coord (Z i ω) k ∂P) =
              if j = k then 1 else 0 := hcov j k
        simp only [← Finset.mul_sum, hc, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · intro T
    let f (i : Fin n) (j k l : Fin r) (ω : Ω) :=
      T ![e j, e k, e l] * (coord (Z i ω) j * coord (Z i ω) k * coord (Z i ω) l)
    have hf (i : Fin n) (j k l : Fin r) : Integrable (f i j k l) P :=
      (h3 i j k l).const_mul _
    have heq (i : Fin n) : (fun ω => T ![Z i ω, Z i ω, Z i ω]) =
        (fun ω => ∑ j, ∑ k, ∑ l, f i j k l ω) := funext fun ω => hTexp T (Z i ω)
    have hcont : Continuous (fun z : Support r => T ![z, z, z]) := by
      apply T.cont.comp
      apply continuous_pi
      intro a
      fin_cases a <;> exact continuous_id
    have hm (i : Fin n) := hMap i (fun z => T ![z, z, z]) hcont (by
      rw [heq i]
      exact hiSum _ fun j => hiSum _ fun k => hiSum _ (hf i j k))
    refine ⟨?_, fun i => (hm i).2⟩
    let m (i : Fin n) (j k l : Fin r) :=
      ∫ ω, coord (Z i ω) j * coord (Z i ω) k * coord (Z i ω) l ∂P
    have hmoment (i : Fin n) :
        (∫ z, T ![z, z, z] ∂(mu i)) = ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          T ![e j, e k, e l] * m i j k l := by
      rw [(hm i).1]
      change (∫ ω, (fun w => T ![Z i w, Z i w, Z i w]) ω ∂P) = _
      rw [heq i, hIntSum _ (fun j => hiSum _ fun k => hiSum _ (hf i j k))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hIntSum _ (fun k => hiSum _ (hf i j k))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hIntSum _ (hf i j k)]
      exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _
    calc
      _ = ∑ i : Fin n, ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r,
          T ![e j, e k, e l] * m i j k l := Finset.sum_congr rfl fun i _ => hmoment i
      _ = ∑ j : Fin r, ∑ i : Fin n, ∑ k : Fin r, ∑ l : Fin r,
          T ![e j, e k, e l] * m i j k l := Finset.sum_comm
      _ = ∑ j : Fin r, ∑ k : Fin r, ∑ i : Fin n, ∑ l : Fin r,
          T ![e j, e k, e l] * m i j k l := Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ j : Fin r, ∑ k : Fin r, ∑ l : Fin r, ∑ i : Fin n,
          T ![e j, e k, e l] * m i j k l :=
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = _ := by
        simp only [← Finset.mul_sum]
        rfl
  /- @proof-region region.target-node.session.494e62ec96b7b93c end -/

end

end Statlib.Imported

