import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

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
theorem statopia_math_node_3328477324_ffa20c63 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
    (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hy : ∀ j, Measurable (y j))
    (hYX : ∀ j ∈ Jidx D, Integrable (fun ω => y j ω • X j ω) P)
    (hU2 : ∀ j ∈ Jidx D, MemLp (centeredScore D X y P j) 2 P),
    (∀ j ∈ Jidx D, ∀ l : Fin k, ∀ i : Fin (F.nrows l), ∀ c : Fin (F.ncols l),
      (∫ ω, ((F.unf l (centeredScore D X y P j ω)) i c) ∂P) = 0)
    ∧ (∀ j ∈ Jidx D, ∀ l : Fin k, ∀ i : Fin (F.nrows l), ∀ c : Fin (F.ncols l),
      MemLp (fun ω => (F.unf l (centeredScore D X y P j ω)) i c) 2 P)
    ∧ (∀ j ∈ Jidx D, ∀ l : Fin k,
      Integrable (fun ω => (Statlib.HighDim.MatrixAnalysis.opNorm
        (F.unf l (centeredScore D X y P j ω))) ^ 2) P)
    ∧ (∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D → ∀ i i' : Fin (F.nrows l),
      Integrable (fun ω => (∑ c : Fin (F.ncols l),
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i' c)) P)
    ∧ (∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D → ∀ c c' : Fin (F.ncols l),
      Integrable (fun ω => (∑ i : Fin (F.nrows l),
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i c')) P) := by
  /- @proof-region region.target-node.session.d6abeb53ad5dc2cc begin -/
  classical
  intro k d E i1 i2 i3 i4 i5 Ω i6 P i7 D F hk X y hX hy hYX hU2
  haveI hfd : FiniteDimensional ℝ E :=
    FiniteDimensional.of_injective (F.unf ⟨0, hk⟩).toLinearMap (F.unf ⟨0, hk⟩).injective
  have hE_apply : ∀ (l : Fin k) (v : E),
      (LinearMap.toContinuousLinearMap (F.unf l).toLinearMap :
        E →L[ℝ] Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ) v = F.unf l v := by
    intro l v
    simp
  have hJ_apply : ∀ (l : Fin k) (i : Fin (F.nrows l)) (c : Fin (F.ncols l)) (v : E),
      (LinearMap.toContinuousLinearMap
        { toFun := fun v => (F.unf l v) i c
          map_add' := fun a b => by simp
          map_smul' := fun a b => by simp } : E →L[ℝ] ℝ) v = (F.unf l v) i c := by
    intro l i c v
    simp
  have hEntry : ∀ j ∈ Jidx D, ∀ l : Fin k, ∀ i : Fin (F.nrows l), ∀ c : Fin (F.ncols l),
      MemLp (fun ω => (F.unf l (centeredScore D X y P j ω)) i c) 2 P := by
    intro j hj l i c
    have h1 : MemLp (fun ω => (LinearMap.toContinuousLinearMap
        { toFun := fun v => (F.unf l v) i c
          map_add' := fun a b => by simp
          map_smul' := fun a b => by simp } : E →L[ℝ] ℝ)
        (centeredScore D X y P j ω)) 2 P :=
      (hU2 j hj).continuousLinearMap_comp
        (LinearMap.toContinuousLinearMap
          { toFun := fun v => (F.unf l v) i c
            map_add' := fun a b => by simp
            map_smul' := fun a b => by simp } : E →L[ℝ] ℝ)
    simpa only [hJ_apply] using h1
  have hcenter : ∀ j ∈ Jidx D, ∀ l : Fin k, ∀ i : Fin (F.nrows l), ∀ c : Fin (F.ncols l),
      (∫ ω, ((F.unf l (centeredScore D X y P j ω)) i c) ∂P) = 0 := by
    intro j hj l i c
    have hint : Integrable (fun ω => centeredScore D X y P j ω) P :=
      (hU2 j hj).integrable (by norm_num)
    have hmean : ∫ ω, centeredScore D X y P j ω ∂P = 0 := by
      have hdef : centeredScore D X y P j
          = fun ω => y j ω • X j ω - ∫ ω', y j ω' • X j ω' ∂P := rfl
      rw [hdef, integral_sub (hYX j hj) (integrable_const _)]
      have hc : ∫ ω, (∫ ω', y j ω' • X j ω' ∂P) ∂P
          = ∫ ω', y j ω' • X j ω' ∂P := by
        rw [integral_const]
        simp
      rw [hc, sub_self]
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (LinearMap.toContinuousLinearMap
        { toFun := fun v => (F.unf l v) i c
          map_add' := fun a b => by simp
          map_smul' := fun a b => by simp } : E →L[ℝ] ℝ) hint
    simp only [hmean, map_zero] at hcomm
    have hcongr : (fun ω => (F.unf l (centeredScore D X y P j ω)) i c)
        = fun ω => (LinearMap.toContinuousLinearMap
            { toFun := fun v => (F.unf l v) i c
              map_add' := fun a b => by simp
              map_smul' := fun a b => by simp } : E →L[ℝ] ℝ)
            (centeredScore D X y P j ω) := by
      funext ω
      exact (hJ_apply l i c (centeredScore D X y P j ω)).symm
    rw [hcongr]
    exact hcomm
  have hOp2 : ∀ j ∈ Jidx D, ∀ l : Fin k,
      Integrable (fun ω => (Statlib.HighDim.MatrixAnalysis.opNorm
        (F.unf l (centeredScore D X y P j ω))) ^ 2) P := by
    intro j hj l
    have hmat : MemLp (fun ω => F.unf l (centeredScore D X y P j ω)) 2 P := by
      have h1 : MemLp (fun ω => (LinearMap.toContinuousLinearMap (F.unf l).toLinearMap :
          E →L[ℝ] Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ)
          (centeredScore D X y P j ω)) 2 P :=
        (hU2 j hj).continuousLinearMap_comp
          (LinearMap.toContinuousLinearMap (F.unf l).toLinearMap :
            E →L[ℝ] Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ)
      simpa only [hE_apply] using h1
    have hfun : (fun ω => (Statlib.HighDim.MatrixAnalysis.opNorm
        (F.unf l (centeredScore D X y P j ω))) ^ 2)
        = fun ω => ‖F.unf l (centeredScore D X y P j ω)‖ ^ 2 := by
      funext ω
      rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2]
    rw [hfun]
    exact hmat.integrable_norm_pow'
  have hGramRow : ∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D → ∀ i i' : Fin (F.nrows l),
      Integrable (fun ω => (∑ c : Fin (F.ncols l),
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i' c)) P := by
    intro l j hj i i'
    have hprod : ∀ c : Fin (F.ncols l), Integrable (fun ω =>
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i' c) P := by
      intro c
      exact (hEntry j hj l i c).integrable_mul (hEntry j hj l i' c)
    have hsum := integrable_finset_sum (Finset.univ : Finset (Fin (F.ncols l)))
      (fun c _ => hprod c)
    simpa using hsum
  have hGramCol : ∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D → ∀ c c' : Fin (F.ncols l),
      Integrable (fun ω => (∑ i : Fin (F.nrows l),
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i c')) P := by
    intro l j hj c c'
    have hprod : ∀ i : Fin (F.nrows l), Integrable (fun ω =>
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i c') P := by
      intro i
      exact (hEntry j hj l i c).integrable_mul (hEntry j hj l i c')
    have hsum := integrable_finset_sum (Finset.univ : Finset (Fin (F.nrows l)))
      (fun i _ => hprod i)
    simpa using hsum
  exact ⟨hcenter, hEntry, hOp2, hGramRow, hGramCol⟩
  /- @proof-region region.target-node.session.d6abeb53ad5dc2cc end -/

end Statlib.Imported

