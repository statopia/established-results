import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
open Classical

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
theorem statopia_math_node_1697061030_a59862ca : ∀ (m : ℕ) (hm : 1 ≤ m) (p q : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin (p j)) (Fin (q j)) ℝ)
    (I : Finset (Fin (∑ j : Fin m, p j))) (J : Finset (Fin (∑ j : Fin m, q j))),
    submatrixNorm
        (fun (r : Fin (∑ j : Fin m, p j)) (c : Fin (∑ j : Fin m, q j)) =>
          if h : ((finSigmaFinEquiv (m := m) (n := p)).symm r).1
              = ((finSigmaFinEquiv (m := m) (n := q)).symm c).1 then
            A (((finSigmaFinEquiv (m := m) (n := p)).symm r).1)
              (((finSigmaFinEquiv (m := m) (n := p)).symm r).2)
              (Fin.cast (congrArg q h.symm)
                (((finSigmaFinEquiv (m := m) (n := q)).symm c).2))
          else 0) I J ≤
      ⨆ j : Fin m,
        submatrixNorm (A j)
          (Finset.univ.filter (fun t : Fin (p j) =>
            (finSigmaFinEquiv (m := m) (n := p)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
          (Finset.univ.filter (fun t : Fin (q j) =>
            (finSigmaFinEquiv (m := m) (n := q)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)) := by
  /- @proof-region region.target-node.session.1785fa23df20a046 begin -/
  intro m hm p q A I J
  set C : ℝ := ⨆ j : Fin m,
        submatrixNorm (A j)
          (Finset.univ.filter (fun t : Fin (p j) =>
            (finSigmaFinEquiv (m := m) (n := p)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
          (Finset.univ.filter (fun t : Fin (q j) =>
            (finSigmaFinEquiv (m := m) (n := q)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)) with hC
  have hnn : ∀ j : Fin m, 0 ≤ submatrixNorm (A j)
      (Finset.univ.filter (fun t : Fin (p j) =>
        (finSigmaFinEquiv (m := m) (n := p)
          (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
      (Finset.univ.filter (fun t : Fin (q j) =>
        (finSigmaFinEquiv (m := m) (n := q)
          (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)) := by
    intro j
    unfold submatrixNorm
    split_ifs with h
    · unfold matOpNorm
      exact norm_nonneg _
    · exact le_refl 0
  have hCnn : 0 ≤ C := by
    rw [hC]
    refine le_trans (hnn ⟨0, hm⟩) (le_ciSup
      (f := fun j : Fin m => submatrixNorm (A j)
        (Finset.univ.filter (fun t : Fin (p j) =>
          (finSigmaFinEquiv (m := m) (n := p)
            (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
        (Finset.univ.filter (fun t : Fin (q j) =>
          (finSigmaFinEquiv (m := m) (n := q)
            (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)))
      (Finite.bddAbove_range _) ⟨0, hm⟩)
  unfold submatrixNorm
  by_cases hIJ : I.Nonempty ∧ J.Nonempty
  · rw [if_pos hIJ]
    set M0 : Matrix ↥I ↥J ℝ := fun (i : ↥I) (j : ↥J) =>
      (fun (r : Fin (∑ j : Fin m, p j)) (c : Fin (∑ j : Fin m, q j)) =>
        if h : ((finSigmaFinEquiv (m := m) (n := p)).symm r).1
            = ((finSigmaFinEquiv (m := m) (n := q)).symm c).1 then
          A (((finSigmaFinEquiv (m := m) (n := p)).symm r).1)
            (((finSigmaFinEquiv (m := m) (n := p)).symm r).2)
            (Fin.cast (congrArg q h.symm) (((finSigmaFinEquiv (m := m) (n := q)).symm c).2))
        else 0) ↑i ↑j with hM0
    unfold matOpNorm
    refine ContinuousLinearMap.opNorm_le_bound _ hCnn ?_
    intro x
    change ‖(Matrix.toEuclideanLin M0) x‖ ≤ C * ‖x‖
    have hM0entry : ∀ (r : ↥I) (c : ↥J), M0 r c =
        (if h : ((finSigmaFinEquiv (m := m) (n := p)).symm r.val).1
            = ((finSigmaFinEquiv (m := m) (n := q)).symm c.val).1 then
          A (((finSigmaFinEquiv (m := m) (n := p)).symm r.val).1)
            (((finSigmaFinEquiv (m := m) (n := p)).symm r.val).2)
            (Fin.cast (congrArg q h.symm) (((finSigmaFinEquiv (m := m) (n := q)).symm c.val).2))
        else 0) := by
      intro r c
      rw [hM0]
    have hMsq : ‖(Matrix.toEuclideanLin M0) x‖ ^ 2
        = ∑ (r : ↥I), (M0.mulVec x.ofLp r) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
    have hxsq : ‖x‖ ^ 2 = ∑ (c : ↥J), (x.ofLp c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Real.norm_eq_abs, sq_abs]
    have cast_self : ∀ {n : ℕ} (h : n = n) (y : Fin n), Fin.cast h y = y := by
      intro n h y
      exact Fin.ext rfl
    have hblock : ∀ (j : Fin m) (r : Fin (p j)) (c : Fin (q j))
        (hr : finSigmaFinEquiv (m := m) (n := p) ⟨j, r⟩ ∈ I)
        (hc : finSigmaFinEquiv (m := m) (n := q) ⟨j, c⟩ ∈ J),
        M0 ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r⟩, hr⟩
           ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c⟩, hc⟩ = A j r c := by
      intro j r c hr hc
      rw [hM0entry]
      have e1 : (finSigmaFinEquiv (m := m) (n := p)).symm
          (finSigmaFinEquiv (m := m) (n := p) ⟨j, r⟩) = ⟨j, r⟩ :=
        Equiv.symm_apply_apply _ _
      have e2 : (finSigmaFinEquiv (m := m) (n := q)).symm
          (finSigmaFinEquiv (m := m) (n := q) ⟨j, c⟩) = ⟨j, c⟩ :=
        Equiv.symm_apply_apply _ _
      rw [e1, e2]
      rw [dif_pos rfl]
      show A j r (Fin.cast (congrArg q (rfl : j = j).symm) c) = A j r c
      rw [cast_self]
    have hcore : ‖(Matrix.toEuclideanLin M0) x‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
      rw [hMsq, hxsq]
      have key : ∀ (j : Fin m),
          (∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))),
              (M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩,
                (Finset.mem_filter.mp r.property).2⟩) ^ 2)
          ≤ submatrixNorm (A j)
                (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))
                (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) ^ 2
            * ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))),
                (x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩,
                  (Finset.mem_filter.mp c.property).2⟩) ^ 2 := by
        intro j
        let eJk : ((j' : Fin m) × ↥(Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J))) ≃ ↥J :=
          Equiv.ofBijective
            (fun s => ⟨finSigmaFinEquiv (m := m) (n := q) ⟨s.1, s.2.val⟩, (Finset.mem_filter.mp s.2.property).2⟩)
            ⟨fun a b hab => by
              obtain ⟨ja, ta, hta⟩ := a
              obtain ⟨jb, tb, htb⟩ := b
              have hval : finSigmaFinEquiv (m := m) (n := q) ⟨ja, ta⟩ = finSigmaFinEquiv (m := m) (n := q) ⟨jb, tb⟩ :=
                Subtype.ext_iff.mp hab
              have hσ : (⟨ja, ta⟩ : Sigma (fun i => Fin (q i))) = ⟨jb, tb⟩ :=
                (finSigmaFinEquiv (m := m) (n := q)).injective hval
              cases hσ
              exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)),
             fun c => ⟨⟨(finSigmaFinEquiv (m := m) (n := q)).symm c.val |>.1,
                ⟨(finSigmaFinEquiv (m := m) (n := q)).symm c.val |>.2,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact c.property⟩⟩⟩,
              by apply Subtype.ext
                 show finSigmaFinEquiv (m := m) (n := q) ⟨((finSigmaFinEquiv (m := m) (n := q)).symm c.val).1, ((finSigmaFinEquiv (m := m) (n := q)).symm c.val).2⟩ = c.val
                 rw [show (⟨((finSigmaFinEquiv (m := m) (n := q)).symm c.val).1, ((finSigmaFinEquiv (m := m) (n := q)).symm c.val).2⟩ : Sigma (fun i => Fin (q i))) = (finSigmaFinEquiv (m := m) (n := q)).symm c.val from rfl, Equiv.apply_symm_apply]⟩⟩
        have huniv : (Finset.univ : Finset ((j' : Fin m) × ↥(Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J)))) =
            (Finset.univ : Finset (Fin m)).sigma (fun j' => (Finset.univ : Finset ↥(Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J)))) := by
          ext s
          simp [Finset.mem_sigma]
        have hrow : ∀ r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)),
            M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩, (Finset.mem_filter.mp r.property).2⟩
            = ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))),
                (A j r.val c.val) * x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩, (Finset.mem_filter.mp c.property).2⟩ := by
          intro r
          let g : ↥J → ℝ := fun c => M0 ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩, (Finset.mem_filter.mp r.property).2⟩ c * x.ofLp c
          have hstep : M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩, (Finset.mem_filter.mp r.property).2⟩ = ∑ (c : ↥J), g c := rfl
          rw [hstep]
          have h1 : (∑ (c : ↥J), g c) = ∑ (s : ((j' : Fin m) × ↥(Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J)))), g (eJk s) :=
            (Fintype.sum_equiv eJk (fun s => g (eJk s)) g (fun s => rfl)).symm
          rw [h1]
          have h2 : (∑ (s : ((j' : Fin m) × ↥(Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J)))), g (eJk s))
              = ∑ (j' : Fin m), ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J))), g (eJk ⟨j', c⟩) := by
            simp only [huniv, Finset.sum_sigma]
          rw [h2]
          have h3 : (∑ (j' : Fin m), ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J))), g (eJk ⟨j', c⟩))
              = ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))), g (eJk ⟨j, c⟩) := by
            rw [Finset.sum_eq_single j]
            · intro j' _ hj'
              apply Finset.sum_eq_zero
              intro c _
              have hz : M0 ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩, (Finset.mem_filter.mp r.property).2⟩ (eJk ⟨j', c⟩) = 0 := by
                rw [hM0entry]
                have e1 : (finSigmaFinEquiv (m := m) (n := p)).symm (finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩) = ⟨j, r.val⟩ := Equiv.symm_apply_apply _ _
                have e2 : (finSigmaFinEquiv (m := m) (n := q)).symm (eJk ⟨j', c⟩).val = ⟨j', c.val⟩ := by
                  show (finSigmaFinEquiv (m := m) (n := q)).symm (finSigmaFinEquiv (m := m) (n := q) ⟨j', c.val⟩) = ⟨j', c.val⟩
                  exact Equiv.symm_apply_apply _ _
                rw [e1, e2, dif_neg (by exact fun h => hj' h.symm : ¬ (j = j'))]
              show g (eJk ⟨j', c⟩) = 0
              simp only [g, hz, zero_mul]
            · intro h
              exact absurd (Finset.mem_univ j) h
          rw [h3]
          apply Finset.sum_congr rfl
          intro c _
          rw [show g (eJk ⟨j, c⟩) = (A j r.val c.val) * x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩, (Finset.mem_filter.mp c.property).2⟩ from by
            simp only [g]
            rw [show eJk ⟨j, c⟩ = ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩, (Finset.mem_filter.mp c.property).2⟩ from rfl, hblock j r.val c.val (Finset.mem_filter.mp r.property).2 (Finset.mem_filter.mp c.property).2]]
        let Bj : Matrix ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)) ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) ℝ :=
          fun r c => A j r.val c.val
        let xj : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) → ℝ :=
          fun c => x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩, (Finset.mem_filter.mp c.property).2⟩
        have hLHS : (∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))), (M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩, (Finset.mem_filter.mp r.property).2⟩) ^ 2)
            = ∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))), (Bj.mulVec xj r) ^ 2 := by
          apply Finset.sum_congr rfl
          intro r _
          rw [hrow r]
          rfl
        rw [hLHS]
        unfold submatrixNorm
        by_cases hP : (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)).Nonempty
        · by_cases hQ : (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)).Nonempty
          · rw [if_pos (show (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)).Nonempty ∧ (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)).Nonempty from ⟨hP, hQ⟩)]
            let w : EuclideanSpace ℝ ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) := WithLp.toLp 2 xj
            let nrm : ℝ := matOpNorm (fun (i : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))) (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))) => (A j) i.val c.val)
            have hstr : (∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))), (Bj.mulVec xj r) ^ 2) = ‖(Matrix.toEuclideanLin Bj) w‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              apply Finset.sum_congr rfl
              intro r _
              rw [Matrix.ofLp_toEuclideanLin_apply, Real.norm_eq_abs, sq_abs]
            rw [hstr]
            have hw2 : ‖w‖ ^ 2 = ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))), (x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩, (Finset.mem_filter.mp c.property).2⟩) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              apply Finset.sum_congr rfl
              intro c _
              rw [Real.norm_eq_abs, sq_abs]
            have hop : ‖(Matrix.toEuclideanLin Bj) w‖ ≤ nrm * ‖w‖ := by
              have h := ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Bj)) w
              rw [show nrm = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Bj)‖ from rfl]
              exact h
            have hkey : ‖(Matrix.toEuclideanLin Bj) w‖ ^ 2 ≤ nrm ^ 2 * ‖w‖ ^ 2 := by
              have h1 : ‖(Matrix.toEuclideanLin Bj) w‖ * ‖(Matrix.toEuclideanLin Bj) w‖ ≤ (nrm * ‖w‖) * ‖(Matrix.toEuclideanLin Bj) w‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg _)
              have h2 : (nrm * ‖w‖) * ‖(Matrix.toEuclideanLin Bj) w‖ ≤ (nrm * ‖w‖) * (nrm * ‖w‖) := mul_le_mul_of_nonneg_left hop (mul_nonneg (by rw [show nrm = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Bj)‖ from rfl]; exact norm_nonneg _) (norm_nonneg _))
              calc ‖(Matrix.toEuclideanLin Bj) w‖ ^ 2
                  = ‖(Matrix.toEuclideanLin Bj) w‖ * ‖(Matrix.toEuclideanLin Bj) w‖ := by ring
                _ ≤ (nrm * ‖w‖) * ‖(Matrix.toEuclideanLin Bj) w‖ := h1
                _ ≤ (nrm * ‖w‖) * (nrm * ‖w‖) := h2
                _ = nrm ^ 2 * ‖w‖ ^ 2 := by ring
            rw [← hw2]
            exact hkey
          · rw [if_neg (show ¬ ((Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)).Nonempty ∧ (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)).Nonempty) from fun h => hQ h.2)]
            haveI : IsEmpty ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) := ⟨fun u => hQ ⟨u.val, u.property⟩⟩
            have hz : (∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))), (Bj.mulVec xj r) ^ 2) = 0 := by
              apply Finset.sum_eq_zero
              intro r _
              have hb : Bj.mulVec xj r = 0 := by
                show (∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))), Bj r c * xj c) = 0
                exact Finset.sum_eq_zero (fun c _ => False.elim (IsEmpty.false c))
              rw [hb]; norm_num
            rw [hz]
            simp
        · rw [if_neg (show ¬ ((Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)).Nonempty ∧ (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)).Nonempty) from fun h => hP h.1)]
          haveI : IsEmpty ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)) := ⟨fun u => hP ⟨u.val, u.property⟩⟩
          have hz : (∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))), (Bj.mulVec xj r) ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro r _
            exact False.elim (IsEmpty.false r)
          rw [hz]
          simp
      calc ∑ (r : ↥I), (M0.mulVec x.ofLp r) ^ 2
          = ∑ (j : Fin m),
              ∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))),
                (M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩,
                  (Finset.mem_filter.mp r.property).2⟩) ^ 2 := by
            let eI : ((j : Fin m) × ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))) ≃ ↥I :=
              Equiv.ofBijective
                (fun s => ⟨finSigmaFinEquiv (m := m) (n := p) ⟨s.1, s.2.val⟩, (Finset.mem_filter.mp s.2.property).2⟩)
                ⟨fun a b hab => by
                  obtain ⟨ja, ta, hta⟩ := a
                  obtain ⟨jb, tb, htb⟩ := b
                  have hval : finSigmaFinEquiv (m := m) (n := p) ⟨ja, ta⟩ = finSigmaFinEquiv (m := m) (n := p) ⟨jb, tb⟩ :=
                    Subtype.ext_iff.mp hab
                  have hσ : (⟨ja, ta⟩ : Sigma (fun i => Fin (p i))) = ⟨jb, tb⟩ :=
                    (finSigmaFinEquiv (m := m) (n := p)).injective hval
                  cases hσ
                  exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)),
                 fun c => ⟨⟨(finSigmaFinEquiv (m := m) (n := p)).symm c.val |>.1,
                    ⟨(finSigmaFinEquiv (m := m) (n := p)).symm c.val |>.2,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact c.property⟩⟩⟩,
                  by apply Subtype.ext
                     show finSigmaFinEquiv (m := m) (n := p) ⟨((finSigmaFinEquiv (m := m) (n := p)).symm c.val).1, ((finSigmaFinEquiv (m := m) (n := p)).symm c.val).2⟩ = c.val
                     rw [show (⟨((finSigmaFinEquiv (m := m) (n := p)).symm c.val).1, ((finSigmaFinEquiv (m := m) (n := p)).symm c.val).2⟩ : Sigma (fun i => Fin (p i))) = (finSigmaFinEquiv (m := m) (n := p)).symm c.val from rfl, Equiv.apply_symm_apply]⟩⟩
            rw [show (∑ (j : Fin m), ∑ (r : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))), (M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨j, r.val⟩, (Finset.mem_filter.mp r.property).2⟩) ^ 2)
                = ((Finset.univ : Finset (Fin m)).sigma (fun j => (Finset.univ : Finset ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))))).sum
                  (fun s => (M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨s.1, s.2.val⟩, (Finset.mem_filter.mp s.2.property).2⟩) ^ 2) from by
              rw [Finset.sum_sigma]]
            rw [show (Finset.univ : Finset (Fin m)).sigma (fun j => (Finset.univ : Finset ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)))) = Finset.univ from by
              ext s
              simp [Finset.mem_sigma]]
            exact (Fintype.sum_equiv eI (fun s => (M0.mulVec x.ofLp ⟨finSigmaFinEquiv (m := m) (n := p) ⟨s.1, s.2.val⟩, (Finset.mem_filter.mp s.2.property).2⟩) ^ 2) (fun r => (M0.mulVec x.ofLp r) ^ 2) (fun s => rfl)).symm
        _ ≤ ∑ (j : Fin m), submatrixNorm (A j)
                (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))
                (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) ^ 2
              * ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))),
                  (x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩,
                    (Finset.mem_filter.mp c.property).2⟩) ^ 2 := by
            exact Finset.sum_le_sum (fun j _ => key j)
        _ ≤ C ^ 2 * ∑ (j : Fin m),
              ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))),
                (x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩,
                  (Finset.mem_filter.mp c.property).2⟩) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum (fun j _ => ?_)
            have hle : submatrixNorm (A j)
                (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))
                (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) ≤ C := by
              rw [hC]
              exact le_ciSup (f := fun j' => submatrixNorm (A j')
                (Finset.univ.filter (fun t : Fin (p j') => finSigmaFinEquiv (m := m) (n := p) ⟨j', t⟩ ∈ I))
                (Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J)))
                (Finite.bddAbove_range _) j
            have hsq : submatrixNorm (A j)
                (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))
                (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) ^ 2 ≤ C ^ 2 := by
              nlinarith [hnn j, hle]
            exact mul_le_mul_of_nonneg_right hsq
              (Finset.sum_nonneg (fun c _ => sq_nonneg _))
        _ = C ^ 2 * ∑ (c : ↥J), (x.ofLp c) ^ 2 := by
            congr 1
            -- RHS reindex: ∑_j ∑_{c∈J_j} (x c)² = ∑_{c∈J} (x c)²
            -- Use Finset.sum_sigma (present despite static-index miss) to split the Σ-type sum.
            rw [show (∑ (j : Fin m), ∑ (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))), (x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨j, c.val⟩, (Finset.mem_filter.mp c.property).2⟩) ^ 2)
                = ((Finset.univ : Finset (Fin m)).sigma (fun j => (Finset.univ : Finset ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))))).sum
                  (fun s => (x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨s.1, s.2.val⟩, (Finset.mem_filter.mp s.2.property).2⟩) ^ 2) from by
              rw [Finset.sum_sigma]]
            let eJ : ((j : Fin m) × ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))) ≃ ↥J :=
              Equiv.ofBijective
                (fun s => ⟨finSigmaFinEquiv (m := m) (n := q) ⟨s.1, s.2.val⟩, (Finset.mem_filter.mp s.2.property).2⟩)
                ⟨fun a b hab => by
                  obtain ⟨ja, ta, hta⟩ := a
                  obtain ⟨jb, tb, htb⟩ := b
                  have hval : finSigmaFinEquiv (m := m) (n := q) ⟨ja, ta⟩ = finSigmaFinEquiv (m := m) (n := q) ⟨jb, tb⟩ :=
                    Subtype.ext_iff.mp hab
                  have hσ : (⟨ja, ta⟩ : Sigma (fun i => Fin (q i))) = ⟨jb, tb⟩ :=
                    (finSigmaFinEquiv (m := m) (n := q)).injective hval
                  cases hσ
                  exact Sigma.ext rfl (heq_of_eq (Subtype.ext rfl)),
                 fun c => ⟨⟨(finSigmaFinEquiv (m := m) (n := q)).symm c.val |>.1,
                    ⟨(finSigmaFinEquiv (m := m) (n := q)).symm c.val |>.2,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact c.property⟩⟩⟩,
                  by apply Subtype.ext
                     show finSigmaFinEquiv (m := m) (n := q) ⟨((finSigmaFinEquiv (m := m) (n := q)).symm c.val).1, ((finSigmaFinEquiv (m := m) (n := q)).symm c.val).2⟩ = c.val
                     rw [show (⟨((finSigmaFinEquiv (m := m) (n := q)).symm c.val).1, ((finSigmaFinEquiv (m := m) (n := q)).symm c.val).2⟩ : Sigma (fun i => Fin (q i))) = (finSigmaFinEquiv (m := m) (n := q)).symm c.val from rfl, Equiv.apply_symm_apply]⟩⟩
            rw [show (Finset.univ : Finset (Fin m)).sigma (fun j => (Finset.univ : Finset ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)))) = Finset.univ from by
              ext s
              simp [Finset.mem_sigma]]
            exact Fintype.sum_equiv eJ (fun s => (x.ofLp ⟨finSigmaFinEquiv (m := m) (n := q) ⟨s.1, s.2.val⟩, (Finset.mem_filter.mp s.2.property).2⟩) ^ 2) (fun c => (x.ofLp c) ^ 2) (fun s => rfl)
    calc ‖(Matrix.toEuclideanLin M0) x‖
        = √(‖(Matrix.toEuclideanLin M0) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ √(C ^ 2 * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hcore
      _ = C * ‖x‖ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hCnn, Real.sqrt_sq (norm_nonneg x)]
  · rw [if_neg hIJ]
    exact hCnn

  /- @proof-region region.target-node.session.1785fa23df20a046 end -/

end
end Statlib.Imported

