import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2930536332_b430e22e_1a5b2b03
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207


open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator.ReluNet))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ZeroAccumulator then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ZeroAccumulator))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported.ZeroAccumulator.ReluNet
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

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
theorem statopia_math_node_3757703136_0b2a04e5 : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : ReluNet d D w)
    (hD : 1 ≤ D) (hwout : w (D + 1) = 1)
    (hnc : ∃ v v' : Fin (w 0) → ℝ, Θ.eval hwout v ≠ Θ.eval hwout v'),
    0 < Θ.rho := by
  /- @proof-region region.target-node.session.43d1563bc043da53 begin -/
  intro d D w Θ hD hwout hnc
  have exists_entry : ∀ {m n : Type} (A : Matrix m n ℝ), A ≠ 0 → ∃ i j, A i j ≠ 0 := by
    intro m n A hA
    by_contra h
    push_neg at h
    exact hA (by funext i j; simpa using h i j)
  have mem_singleton_Iota : ∀ {m p : Type} [DecidableEq m] (A : Matrix m p ℝ) (b : m → ℝ)
      (i : m), ({i} : Finset m) ∈ Iota A b := by
    intro m p _ A b i
    simp only [Iota, Set.mem_setOf_eq, Finset.mem_singleton]
    rintro a rfl c rfl hac
    exact absurd rfl hac
  have sub_nonzero : ∀ {m n : Type} (A : Matrix m n ℝ) (I : Finset m) (J : Finset n)
      (i : m) (j : n), i ∈ I → j ∈ J → A i j ≠ 0 →
      A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n) ≠ 0 := by
    intro m n A I J i j hi hj hij hzero
    have hv : A i j = 0 := by
      have h1 := congrFun (congrFun hzero ⟨i, hi⟩) ⟨j, hj⟩
      simpa using h1
    exact hij hv
  have sub_pos : ∀ {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ) (I : Finset m) (J : Finset n) (i : m) (j : n),
      i ∈ I → j ∈ J → A i j ≠ 0 →
      0 < opNorm (A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n)) := by
    intro m n _ _ _ _ A I J i j hi hj hij
    have hne : A.submatrix (Subtype.val : ↥I → m) (Subtype.val : ↥J → n) ≠ 0 :=
      sub_nonzero A I J i j hi hj hij
    have hlin : Matrix.toEuclideanLin (A.submatrix (Subtype.val : ↥I → m)
        (Subtype.val : ↥J → n)) ≠ 0 := by
      intro h
      apply hne
      have h0 : Matrix.toEuclideanLin (0 : Matrix ↥I ↥J ℝ) = 0 := by simp
      exact EquivLike.injective (Matrix.toEuclideanLin (𝕜 := ℝ) (m := ↥I) (n := ↥J))
        (h.trans h0.symm)
    have hclm : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (A.submatrix
        (Subtype.val : ↥I → m) (Subtype.val : ↥J → n))) ≠ 0 := by
      intro h
      apply hlin
      refine LinearMap.ext fun v => ?_
      have hv := DFunLike.congr_fun h v
      simpa using hv
    exact norm_pos_iff.mpr hclm
  have hidstep : ∀ (m : ℕ), (∀ x y : Fin (w 0) → ℝ, Θ.hidVec m x = Θ.hidVec m y) →
      ∀ x y : Fin (w 0) → ℝ, Θ.hidVec (m + 1) x = Θ.hidVec (m + 1) y := by
    intro m hm x y
    by_cases h : m < D
    · have hx : ∀ z : Fin (w 0) → ℝ, Θ.hidVec (m + 1) z =
          fun i => relu ((∑ j : Fin (w m), Θ.W ⟨m, Nat.lt_succ_of_lt h⟩ i j * Θ.hidVec m z j)
            + Θ.b ⟨m, Nat.lt_succ_of_lt h⟩ i) := by
        intro z
        funext i
        simp only [hidVec, dif_pos h]
      rw [hx x, hx y, hm x y]
    · have hx : ∀ z : Fin (w 0) → ℝ, Θ.hidVec (m + 1) z = fun _ => (0 : ℝ) := by
        intro z
        funext i
        simp only [hidVec, dif_neg h]
      rw [hx x, hx y]
  have hidbase : ∀ (k : ℕ) (hk : k < D), Θ.W ⟨k, Nat.lt_succ_of_lt hk⟩ = 0 →
      ∀ x y : Fin (w 0) → ℝ, Θ.hidVec (k + 1) x = Θ.hidVec (k + 1) y := by
    intro k hk hWk x y
    have hsum : ∀ (z : Fin (w 0) → ℝ) (i : Fin (w (k + 1))),
        (∑ j : Fin (w k), Θ.W ⟨k, Nat.lt_succ_of_lt hk⟩ i j * Θ.hidVec k z j) = 0 := by
      intro z i
      rw [hWk]
      simp
    have hx : ∀ z : Fin (w 0) → ℝ, Θ.hidVec (k + 1) z =
        fun i => relu (Θ.b ⟨k, Nat.lt_succ_of_lt hk⟩ i) := by
      intro z
      funext i
      simp only [hidVec, dif_pos hk]
      rw [hsum z i, zero_add]
    rw [hx x, hx y]
  have hidconst : ∀ (k : ℕ) (hk : k < D), Θ.W ⟨k, Nat.lt_succ_of_lt hk⟩ = 0 →
      ∀ x y : Fin (w 0) → ℝ, Θ.hidVec D x = Θ.hidVec D y := by
    intro k hk hWk
    have hiter : ∀ t : ℕ, ∀ x y : Fin (w 0) → ℝ,
        Θ.hidVec (k + 1 + t) x = Θ.hidVec (k + 1 + t) y := by
      intro t
      induction t with
      | zero =>
          intro x y
          simpa using hidbase k hk hWk x y
      | succ t ih =>
          intro x y
          exact hidstep (k + 1 + t) ih x y
    intro x y
    have hkD : k + 1 + (D - (k + 1)) = D := by omega
    exact Eq.mp (congrArg (fun t => Θ.hidVec t x = Θ.hidVec t y) hkD)
      (hiter (D - (k + 1)) x y)
  have heval_const : (∀ x y : Fin (w 0) → ℝ, Θ.hidVec D x = Θ.hidVec D y) →
      ∀ x y : Fin (w 0) → ℝ, Θ.eval hwout x = Θ.eval hwout y := by
    intro hc x y
    have hxy : ∀ j : Fin (w D), Θ.hidVec D x j = Θ.hidVec D y j := fun j => congrFun (hc x y) j
    have hout : Θ.output x = Θ.output y := by
      funext i
      simp only [output]
      simp only [hxy]
    have hpt := congrFun hout ⟨0, by rw [hwout]; exact Nat.one_pos⟩
    simpa [eval] using hpt
  have hout_zero : Θ.W ⟨D, Nat.lt_succ_self D⟩ = 0 →
      ∀ x y : Fin (w 0) → ℝ, Θ.eval hwout x = Θ.eval hwout y := by
    intro hWD x y
    have hsum : ∀ (z : Fin (w 0) → ℝ) (i : Fin (w (D + 1))),
        (∑ j : Fin (w D), Θ.W ⟨D, Nat.lt_succ_self D⟩ i j * Θ.hidVec D z j) = 0 := by
      intro z i
      rw [hWD]
      simp
    have hout : ∀ z : Fin (w 0) → ℝ, Θ.output z = fun i => Θ.b ⟨D, Nat.lt_succ_self D⟩ i := by
      intro z
      funext i
      simp only [output]
      rw [hsum z i, zero_add]
    simp only [eval]
    rw [hout x, hout y]
  have hW : ∀ k : Fin (D + 1), Θ.W k ≠ 0 := by
    rintro ⟨n, hn⟩ hk
    obtain ⟨v, v', hvv⟩ := hnc
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | heq
    · exact hvv (heval_const (hidconst n hlt hk) v v')
    · subst heq
      exact hvv (hout_zero hk v v')
  have hfac : ∀ k : Fin (D + 1), 0 < Θ.ssnpFactor k := by
    rintro ⟨n, hn⟩
    rcases n with _ | n
    · obtain ⟨i, jj, hij⟩ := exists_entry (Θ.W ⟨0, hn⟩) (hW ⟨0, hn⟩)
      have hI : ({i} : Finset (Fin (w (0 + 1)))) ∈ Iota (Θ.W ⟨0, hn⟩) (Θ.b ⟨0, hn⟩) :=
        mem_singleton_Iota _ _ i
      have hJ : (Finset.univ : Finset (Fin (w 0))) ∈ Θ.levelIdx ⟨0, hn⟩ := by
        show (Finset.univ : Finset (Fin (w 0))) ∈ ({Finset.univ} : Set (Finset (Fin (w 0))))
        exact Set.mem_singleton _
      have hpos : 0 < opNorm ((Θ.W ⟨0, hn⟩).submatrix
          (Subtype.val : ↥({i} : Finset (Fin (w (0 + 1)))) → Fin (w (0 + 1)))
          (Subtype.val : ↥(Finset.univ : Finset (Fin (w 0))) → Fin (w 0))) :=
        sub_pos (Θ.W ⟨0, hn⟩) {i} Finset.univ i jj (by simp) (by simp) hij
      have hle := (statopia_math_node_2930536332_b430e22e (Θ.W ⟨0, hn⟩) (Θ.b ⟨0, hn⟩)
        (Θ.levelIdx ⟨0, hn⟩)).2.2.2.2 {i} hI Finset.univ hJ
      exact lt_of_lt_of_le hpos hle
    · obtain ⟨i, jj, hij⟩ := exists_entry (Θ.W ⟨n + 1, hn⟩) (hW ⟨n + 1, hn⟩)
      have hI : ({i} : Finset (Fin (w (n + 1 + 1)))) ∈ Iota (Θ.W ⟨n + 1, hn⟩) (Θ.b ⟨n + 1, hn⟩) :=
        mem_singleton_Iota _ _ i
      have hJ : ({jj} : Finset (Fin (w (n + 1)))) ∈ Θ.levelIdx ⟨n + 1, hn⟩ :=
        mem_singleton_Iota _ _ jj
      have hpos : 0 < opNorm ((Θ.W ⟨n + 1, hn⟩).submatrix
          (Subtype.val : ↥({i} : Finset (Fin (w (n + 1 + 1)))) → Fin (w (n + 1 + 1)))
          (Subtype.val : ↥({jj} : Finset (Fin (w (n + 1)))) → Fin (w (n + 1)))) :=
        sub_pos (Θ.W ⟨n + 1, hn⟩) {i} {jj} i jj (by simp) (by simp) hij
      have hle := (statopia_math_node_2930536332_b430e22e (Θ.W ⟨n + 1, hn⟩) (Θ.b ⟨n + 1, hn⟩)
        (Θ.levelIdx ⟨n + 1, hn⟩)).2.2.2.2 {i} hI {jj} hJ
      exact lt_of_lt_of_le hpos hle
  show 0 < ∏ k : Fin (D + 1), Θ.ssnpFactor k
  exact Finset.prod_pos fun k _ => hfac k
  /- @proof-region region.target-node.session.43d1563bc043da53 end -/

end

end Statlib.Imported

