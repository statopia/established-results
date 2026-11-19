import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_1c32c16b8c6f451dadb7

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_4212480208_39076fc8 : ∀ {alpha beta alpha1 beta1 : Type}
    [Fintype alpha] [Fintype beta] [Fintype alpha1] [Fintype beta1]
    [DecidableEq alpha] [DecidableEq beta]
    (M : Matrix alpha beta ℝ) (M1 : Matrix alpha1 beta1 ℝ)
    (e1 : alpha ≃ alpha1) (e2 : beta ≃ beta1)
    (hM : ∀ (i : alpha) (j : beta), M1 (e1 i) (e2 j) = M i j),
    ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖
      = sSup {r : ℝ | ∃ v : beta1 → ℝ, v ≠ 0 ∧
          r = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
                (M1.mulVec v) /
              PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm v} := by
  /- @proof-region region.target-node.session.e4910821c84b8c06 begin -/
  intro alpha beta alpha1 beta1 _ _ _ _ _ _ M M1 e1 e2 hM
  classical
  have hnorm : ∀ {n : Type} [Fintype n] (w : n → ℝ),
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm w
        = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ n)‖ := by
    intro n _ w
    rw [EuclideanSpace.norm_eq]
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm]
  have hnonneg : ∀ {n : Type} [Fintype n] (u : n → ℝ),
      0 ≤ PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm u := by
    intro n _ u
    rw [hnorm u]
    exact norm_nonneg _
  have hsq : ∀ {n : Type} [Fintype n] (u : n → ℝ),
      (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm u) ^ 2
        = ∑ i, u i ^ 2 := by
    intro n _ u
    rw [hnorm u, EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hcomp : ∀ {n n' : Type} [Fintype n] [Fintype n'] (e : n ≃ n') (u : n' → ℝ),
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm (u ∘ ⇑e)
        = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm u := by
    intro n n' _ _ e u
    have h2 : (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
          (u ∘ ⇑e)) ^ 2
        = (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm u) ^ 2 := by
      rw [hsq (u ∘ ⇑e), hsq u]
      simp only [Function.comp_apply]
      exact Equiv.sum_comp e (fun k => u k ^ 2)
    nlinarith [hnonneg (u ∘ ⇑e), hnonneg u]
  have hL0 : ∀ {n : Type} [Fintype n],
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
        (0 : n → ℝ) = 0 := by
    intro n _
    have h : (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
        (0 : n → ℝ)) ^ 2 = 0 := by
      rw [hsq (0 : n → ℝ)]
      simp
    nlinarith [hnonneg (0 : n → ℝ)]
  have hLnorm : ∀ {n : Type} [Fintype n] (x : EuclideanSpace ℝ n),
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm x.ofLp
        = ‖x‖ := by
    intro n _ x
    have h : (PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
        x.ofLp) ^ 2 = ‖x‖ ^ 2 := by
      rw [hsq x.ofLp, EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    nlinarith [hnonneg x.ofLp, norm_nonneg x]
  set f : EuclideanSpace ℝ beta →L[ℝ] EuclideanSpace ℝ alpha :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap with hf
  have hfval : ∀ x : EuclideanSpace ℝ beta, f x = WithLp.toLp 2 (M.mulVec x.ofLp) := by
    intro x
    rw [hf]
    exact Matrix.toEuclideanLin_apply M x
  set S : Set ℝ := {r : ℝ | ∃ w : beta → ℝ, w ≠ 0 ∧
      r = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
            (M.mulVec w) /
          PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm w}
    with hS
  have hrle : ∀ r ∈ S, r ≤ ‖f‖ := by
    intro r hr
    rw [hS] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    have h1 : PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
        (M.mulVec w) = ‖f (WithLp.toLp 2 w)‖ := by
      rw [hfval, WithLp.ofLp_toLp]
      exact hnorm (M.mulVec w)
    have h2 : PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm w
        = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ beta)‖ := hnorm w
    rw [h1, h2]
    exact ContinuousLinearMap.ratio_le_opNorm f (WithLp.toLp 2 w)
  have hmem_nonneg : ∀ r ∈ S, 0 ≤ r := by
    intro r hr
    rw [hS] at hr
    obtain ⟨w, hw, rfl⟩ := hr
    exact div_nonneg (hnonneg _) (hnonneg _)
  have hbdd : BddAbove S := ⟨‖f‖, hrle⟩
  have hmain : ‖f‖ = sSup S := by
    by_cases hne : ∃ w : beta → ℝ, w ≠ 0
    · have hSne : S.Nonempty := by
        obtain ⟨w, hw⟩ := hne
        refine ⟨PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
          (M.mulVec w) /
            PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm w,
              ?_⟩
        rw [hS]
        exact ⟨w, hw, rfl⟩
      have h0 : 0 ≤ sSup S := by
        obtain ⟨r, hr⟩ := hSne
        exact le_trans (hmem_nonneg r hr) (le_csSup hbdd hr)
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_of_unit_norm h0 ?_
        intro x hx1
        have hLx1 : PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
            x.ofLp = 1 := by
          rw [hLnorm x]
          exact hx1
        have hwne : x.ofLp ≠ 0 := by
          intro h0
          rw [h0, hL0] at hLx1; exact one_ne_zero hLx1.symm
        have hmem : PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
              (M.mulVec x.ofLp) /
                PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
                  x.ofLp ∈ S := by
          rw [hS]
          exact ⟨x.ofLp, hwne, rfl⟩
        have hratio := le_csSup hbdd hmem
        have hfx : ‖f x‖
            = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
                (M.mulVec x.ofLp) := by
          rw [hfval]
          exact (hnorm (M.mulVec x.ofLp)).symm
        rw [hfx]
        have heq : PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
              (M.mulVec x.ofLp)
            = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
                (M.mulVec x.ofLp) /
              PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
                x.ofLp := by
          simp [hLx1]
        rw [heq]
        exact hratio
      · exact Real.sSup_le (fun r hr => hrle r hr) (norm_nonneg f)
    · have hSempty : S = ∅ := by
        ext r
        constructor
        · intro hr
          rw [hS] at hr
          obtain ⟨w, hw, -⟩ := hr
          exact absurd ⟨w, hw⟩ hne
        · intro hr
          exact absurd hr not_false
      have hle0 : ‖f‖ ≤ 0 := by
        refine ContinuousLinearMap.opNorm_le_bound f le_rfl ?_
        intro x
        have hx0 : ‖x‖ = 0 := by
          have h2 : x.ofLp = 0 := by
            by_contra h
            exact hne ⟨x.ofLp, h⟩
          rw [← hLnorm x, h2]
          exact hL0
        rw [zero_mul]
        calc ‖f x‖ ≤ ‖f‖ * ‖x‖ := ContinuousLinearMap.le_opNorm f x
          _ = 0 := by rw [hx0, mul_zero]
      rw [hSempty, Real.sSup_empty]
      exact le_antisymm hle0 (norm_nonneg f)
  have hsub : M = M1.submatrix ⇑e1 ⇑e2 := by
    funext i j
    exact (hM i j).symm
  have key : ∀ v : beta1 → ℝ,
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
          (M1.mulVec v)
        = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
            (M.mulVec (v ∘ ⇑e2)) ∧
      PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm v
        = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
            (v ∘ ⇑e2) := by
    intro v
    have hcc : (v ∘ ⇑e2) ∘ ⇑e2.symm = v := by
      funext j
      simp
    have hfun : M.mulVec (v ∘ ⇑e2) = M1.mulVec v ∘ ⇑e1 := by
      simp only [hsub, Matrix.submatrix_mulVec_equiv, hcc]
    constructor
    · have h2 := hcomp e1 (M1.mulVec v)
      rw [← hfun] at h2
      exact h2.symm
    · exact (hcomp e2 v).symm
  have hmemS1 : ∀ r : ℝ, (∃ v : beta1 → ℝ, v ≠ 0 ∧
      r = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
            (M1.mulVec v) /
          PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm v) ↔
      r ∈ S := by
    intro r
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hS]
      refine ⟨v ∘ ⇑e2, ?_, ?_⟩
      · intro h0
        apply hv
        funext k
        have hk := congrFun h0 (e2.symm k)
        simpa using hk
      · simp only [← (key v).1, ← (key v).2]
    · intro hr
      rw [hS] at hr
      obtain ⟨w, hw, rfl⟩ := hr
      refine ⟨w ∘ ⇑e2.symm, ?_, ?_⟩
      · intro h0
        apply hw
        funext k
        have hk := congrFun h0 (e2 k)
        simpa using hk
      · have hq := key (w ∘ ⇑e2.symm)
        have hcc : (w ∘ ⇑e2.symm) ∘ ⇑e2 = w := by
          funext k
          simp
        simp only [hq.1, hq.2, hcc]
  have hset : {r : ℝ | ∃ v : beta1 → ℝ, v ≠ 0 ∧
      r = PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm
            (M1.mulVec v) /
          PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported.l2norm v}
      = S := by
    ext r
    exact hmemS1 r
  rw [hmain]
  exact (congrArg sSup hset).symm
  /- @proof-region region.target-node.session.e4910821c84b8c06 end -/

end Statlib.Imported

