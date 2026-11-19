import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_1235169016_83866448 : ∀ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ)
    (I' I : Finset m) (J' J : Finset n)
    (hI : I' ⊆ I) (hJ : J' ⊆ J),
    opNorm (subMat A I' J') ≤ opNorm (subMat A I J) := by
  /- @proof-region region.target-node.session.7dbe1ac112b13285 begin -/
  intro m n _ _ _ A I' I J' J hI hJ
  have key : ∀ c ∈ {c : ℝ | ∃ x : EuclideanSpace ℝ ↥J', ‖x‖ = 1 ∧
      c = ‖(Matrix.toEuclideanLin (subMat A I' J')) x‖}, c ≤ opNorm (subMat A I J) := by
    rintro c ⟨x, hx, rfl⟩
    classical
    set incJ : ↥J' → ↥J := fun i => (⟨i.1, hJ i.2⟩ : ↥J) with hincJdef
    set incI : ↥I' → ↥I := fun i => (⟨i.1, hI i.2⟩ : ↥I) with hincIdef
    have hincJval : ∀ i : ↥J', (incJ i).1 = i.1 := fun i => by rw [hincJdef]
    have hincIval : ∀ i : ↥I', (incI i).1 = i.1 := fun i => by rw [hincIdef]
    have hincJ_inj : Function.Injective incJ := by
      intro a b hab
      exact Subtype.ext (by simpa only [hincJval] using congrArg Subtype.val hab)
    have hincI_inj : Function.Injective incI := by
      intro a b hab
      exact Subtype.ext (by simpa only [hincIval] using congrArg Subtype.val hab)
    set y : ↥J → ℝ := fun j => if h : ∃ i : ↥J', incJ i = j then x.ofLp h.choose else 0 with hydef
    have hy_inc : ∀ i : ↥J', y (incJ i) = x.ofLp i := by
      intro i
      have h : ∃ i' : ↥J', incJ i' = incJ i := ⟨i, rfl⟩
      have hch : h.choose = i := hincJ_inj (Classical.choose_spec h)
      have hval : y (incJ i) = x.ofLp h.choose := by
        rw [hydef]
        dsimp only
        exact dif_pos h
      rw [hval, hch]
    have hy_zero : ∀ j : ↥J, j ∉ (Finset.univ.image incJ) → y j = 0 := by
      intro j hj
      have hne : ¬ ∃ i : ↥J', incJ i = j := by
        rintro ⟨i, hi⟩
        exact hj (by rw [Finset.mem_image]; exact ⟨i, Finset.mem_univ i, hi⟩)
      rw [hydef]
      dsimp only
      exact dif_neg hne
    set Y : EuclideanSpace ℝ ↥J := WithLp.toLp 2 y with hYdef
    have hYofLp : Y.ofLp = y := by
      rw [hYdef]
    have hY1 : ‖Y‖ = 1 := by
      have hsum : ∑ j : ↥J, ‖Y.ofLp j‖ ^ 2 = ∑ i : ↥J', ‖x.ofLp i‖ ^ 2 := by
        have h1 : ∑ j : ↥J, ‖Y.ofLp j‖ ^ 2
            = ∑ j ∈ Finset.univ.image incJ, ‖Y.ofLp j‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro j _ hj
          have hj0 : Y.ofLp j = 0 := by
            rw [hYofLp]
            exact hy_zero j hj
          rw [hj0]
          simp
        have h2 : ∑ j ∈ Finset.univ.image incJ, ‖Y.ofLp j‖ ^ 2
            = ∑ i : ↥J', ‖Y.ofLp (incJ i)‖ ^ 2 := by
          refine Finset.sum_image ?_
          intro a _ b _ hab
          exact hincJ_inj hab
        have h3 : ∑ i : ↥J', ‖Y.ofLp (incJ i)‖ ^ 2 = ∑ i : ↥J', ‖x.ofLp i‖ ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hYofLp, hy_inc i]
        rw [h1, h2, h3]
      have hYx : ‖Y‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, hsum]
      rw [hYx, hx]
    obtain ⟨g, hg⟩ : ∃ g : EuclideanSpace ℝ ↥J →L[ℝ] EuclideanSpace ℝ ↥I,
        ∀ u, g u = (Matrix.toEuclideanLin (subMat A I J)) u :=
      ⟨LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (subMat A I J)), fun u => rfl⟩
    have hBdd : BddAbove {c : ℝ | ∃ u : EuclideanSpace ℝ ↥J, ‖u‖ = 1 ∧
        c = ‖(Matrix.toEuclideanLin (subMat A I J)) u‖} := by
      refine ⟨‖g‖, ?_⟩
      rintro c ⟨u, hu, rfl⟩
      calc ‖(Matrix.toEuclideanLin (subMat A I J)) u‖ = ‖g u‖ := by rw [hg u]
        _ ≤ ‖g‖ * ‖u‖ := ContinuousLinearMap.le_opNorm g u
        _ = ‖g‖ := by rw [hu, mul_one]
    have hcoord : ∀ i : ↥I', ((Matrix.toEuclideanLin (subMat A I' J')) x).ofLp i
        = ((Matrix.toEuclideanLin (subMat A I J)) Y).ofLp (incI i) := by
      intro i
      have hL : ((Matrix.toEuclideanLin (subMat A I' J')) x).ofLp i
          = ∑ j : ↥J', A i.1 j.1 * x.ofLp j := by
        rw [Matrix.ofLp_toEuclideanLin_apply]
        rfl
      have hR : ((Matrix.toEuclideanLin (subMat A I J)) Y).ofLp (incI i)
          = ∑ j : ↥J, A i.1 j.1 * Y.ofLp j := by
        rw [Matrix.ofLp_toEuclideanLin_apply]
        show (∑ j : ↥J, A (incI i).1 j.1 * Y.ofLp j) = ∑ j : ↥J, A i.1 j.1 * Y.ofLp j
        rw [hincIval i]
      rw [hL, hR]
      have h1 : (∑ j : ↥J, A i.1 j.1 * Y.ofLp j)
          = ∑ j ∈ Finset.univ.image incJ, A i.1 j.1 * Y.ofLp j := by
        refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
        intro j _ hj
        have hj0 : Y.ofLp j = 0 := by
          rw [hYofLp]
          exact hy_zero j hj
        rw [hj0, mul_zero]
      have h2 : (∑ j ∈ Finset.univ.image incJ, A i.1 j.1 * Y.ofLp j)
          = ∑ j : ↥J', A i.1 (incJ j).1 * Y.ofLp (incJ j) := by
        refine Finset.sum_image ?_
        intro a _ b _ hab
        exact hincJ_inj hab
      have h3 : (∑ j : ↥J', A i.1 (incJ j).1 * Y.ofLp (incJ j))
          = ∑ j : ↥J', A i.1 j.1 * x.ofLp j := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hincJval j, hYofLp, hy_inc j]
      rw [h1, h2, h3]
    have hstep : ‖(Matrix.toEuclideanLin (subMat A I' J')) x‖
        ≤ ‖(Matrix.toEuclideanLin (subMat A I J)) Y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have e1 : ∑ i : ↥I', ‖((Matrix.toEuclideanLin (subMat A I' J')) x).ofLp i‖ ^ 2
          = ∑ i : ↥I', ‖((Matrix.toEuclideanLin (subMat A I J)) Y).ofLp (incI i)‖ ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hcoord i]
      have e2 : ∑ j ∈ Finset.univ.image incI,
            ‖((Matrix.toEuclideanLin (subMat A I J)) Y).ofLp j‖ ^ 2
          = ∑ i : ↥I', ‖((Matrix.toEuclideanLin (subMat A I J)) Y).ofLp (incI i)‖ ^ 2 := by
        refine Finset.sum_image ?_
        intro a _ b _ hab
        exact hincI_inj hab
      have e3 : ∑ j ∈ Finset.univ.image incI,
            ‖((Matrix.toEuclideanLin (subMat A I J)) Y).ofLp j‖ ^ 2
          ≤ ∑ j : ↥I, ‖((Matrix.toEuclideanLin (subMat A I J)) Y).ofLp j‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
        intro j _ _
        positivity
      rw [e1, ← e2]
      exact e3
    calc ‖(Matrix.toEuclideanLin (subMat A I' J')) x‖
        ≤ ‖(Matrix.toEuclideanLin (subMat A I J)) Y‖ := hstep
      _ ≤ opNorm (subMat A I J) := le_csSup hBdd ⟨Y, hY1, rfl⟩
  have h0 : (0 : ℝ) ≤ opNorm (subMat A I J) := by
    apply Real.sSup_nonneg
    rintro c ⟨x, -, rfl⟩
    positivity
  rw [opNorm]
  exact Real.sSup_le key h0
  /- @proof-region region.target-node.session.7dbe1ac112b13285 end -/

end Statlib.Imported
end

