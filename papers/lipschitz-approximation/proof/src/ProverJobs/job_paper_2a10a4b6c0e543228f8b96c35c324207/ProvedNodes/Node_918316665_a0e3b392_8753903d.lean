import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
open Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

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
theorem statopia_math_node_918316665_a0e3b392 : (∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) ∧
(∀ (W n m : ℕ) (Θs Ψ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (D0 : ℕ)
    (hd : Θs.depth = D0) (h0 : Θs.dim 0 = n) (ho : Θs.dim (D0 + 1) = m)
    (hi : Ψ.dim 0 = m)
    (hws : ∀ j, j ≤ D0 + 1 → Θs.dim j ≤ W)
    (hwΨ : ∀ j, j ≤ Ψ.depth + 1 → Ψ.dim j ≤ W),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = D0 + Ψ.depth) (hin : Θ.dim 0 = n)
      (hout : Θ.dim (Θ.depth + 1) = Ψ.dim (Ψ.depth + 1)),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ W) ∧
        ∀ (x : Fin n → ℝ) (i : Fin (Ψ.dim (Ψ.depth + 1))),
          Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
            Ψ.eval (fun q : Fin (Ψ.dim 0) =>
              Θs.eval (fun j : Fin (Θs.dim 0) => x (Fin.cast h0 j))
                (Fin.cast (hi.trans (((congrArg (fun t => Θs.dim (t + 1)) hd).trans ho).symm)) q)) i) ∧
(∀ (m : ℕ) (hm : 1 ≤ m) (p q : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin (p j)) (Fin (q j)) ℝ)
    (I : Finset (Fin (∑ j : Fin m, p j))) (J : Finset (Fin (∑ j : Fin m, q j))),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        (fun (r : Fin (∑ j : Fin m, p j)) (c : Fin (∑ j : Fin m, q j)) =>
          if h : ((finSigmaFinEquiv (m := m) (n := p)).symm r).1
              = ((finSigmaFinEquiv (m := m) (n := q)).symm c).1 then
            A (((finSigmaFinEquiv (m := m) (n := p)).symm r).1)
              (((finSigmaFinEquiv (m := m) (n := p)).symm r).2)
              (Fin.cast (congrArg q h.symm)
                (((finSigmaFinEquiv (m := m) (n := q)).symm c).2))
          else 0) I J ≤
      ⨆ j : Fin m,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
          (Finset.univ.filter (fun t : Fin (p j) =>
            (finSigmaFinEquiv (m := m) (n := p)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
          (Finset.univ.filter (fun t : Fin (q j) =>
            (finSigmaFinEquiv (m := m) (n := q)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J))) ∧
(∀ (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℝ)
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : Fin p) (j : Fin q) => if i ∈ I ∧ j ∈ J then W i j else (0 : ℝ)) =
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J) ∧
(∀ (N d : ℕ) (Theta0 Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (al mu : ℕ → ℝ) (halpos : ∀ k : ℕ, k ≤ d → 0 < al k)
    (hmupos : ∀ k : ℕ, k ≤ d → 0 < mu k)
    (phi : ∀ k : ℕ, k ≤ d + 1 → (Fin (Theta.dim k) ≃ Fin (Theta0.dim k) ⊕ Fin N))
    (hwt : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1)
      (i : Fin (Theta.dim (k + 1))) (q : Fin (Theta.dim k)),
      Theta.weight k i q =
        (match phi (k + 1) hk1 i, phi k (Nat.le_trans hk (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al k * Theta0.weight k a c
          | Sum.inr b, Sum.inr g => if b = g then mu k else 0
          | _, _ => 0))
    (j : ℕ) (hj : j ≤ d) (I : Finset (Fin (Theta.dim (j + 1))))
    (J : Finset (Fin (Theta.dim j))),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) I J ≤
      max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j)
        (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
          (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I))
        (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
          (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J))) (mu j)) ∧
(∀ (N d : ℕ) (Theta0 Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (al mu : ℕ → ℝ)
    (hd0 : Theta0.depth = d) (hd : Theta.depth = d)
    (halpos : ∀ k : ℕ, k ≤ d → 0 < al k)
    (phi : ∀ k : ℕ, k ≤ d + 1 → (Fin (Theta.dim k) ≃ (Fin (Theta0.dim k) ⊕ Fin N)))
    (hwt : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1)
      (i : Fin (Theta.dim (k + 1))) (q : Fin (Theta.dim k)),
      Theta.weight k i q =
        (match phi (k + 1) hk1 i, phi k (Nat.le_trans hk (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al k * Theta0.weight k a c
          | Sum.inr b, Sum.inr g => if b = g then mu k else 0
          | _, _ => 0))
    (hbs : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1) (i : Fin (Theta.dim (k + 1))),
      Theta.bias k i =
        (match phi (k + 1) hk1 i with
          | Sum.inl a => (∏ t ∈ Finset.range (k + 1), al t) * Theta0.bias k a
          | Sum.inr _ => 0))
    (j : ℕ) (hj : j ≤ d),
    (∀ (I : Finset (Fin (Theta.dim (j + 1)))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (j + 1) →
      (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
        (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta0 (j + 1)) ∧
    (∀ (J : Finset (Fin (Theta.dim j))), J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta j →
      (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
        (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta0 j)) ∧
(∀ (N d : ℕ) (Theta0 Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (al mu : ℕ → ℝ)
    (hd0 : Theta0.depth = d) (hd : Theta.depth = d)
    (halpos : ∀ j : ℕ, j ≤ d → 0 < al j)
    (hmupos : ∀ j : ℕ, j ≤ d → 0 < mu j)
    (phi : ∀ j : ℕ, j ≤ d + 1 → (Fin (Theta.dim j) ≃ Fin (Theta0.dim j) ⊕ Fin N))
    (hwt : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
      Theta.weight j i q =
        (match phi (j + 1) hj1 i, phi j (Nat.le_trans hj (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
          | Sum.inr b, Sum.inr g => if b = g then mu j else 0
          | _, _ => 0))
    (hbs : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1) (i : Fin (Theta.dim (j + 1))),
      Theta.bias j i =
        (match phi (j + 1) hj1 i with
          | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
          | Sum.inr _ => 0)),
    ∀ j : ℕ, j ≤ d → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j)) ∧
(∀ (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range n, 0 ≤ f j),
    ∃ al mu : ℕ → ℝ,
      (∀ j ∈ Finset.range n, 0 < al j) ∧
      (∀ j ∈ Finset.range n, 0 < mu j) ∧
      (∏ j ∈ Finset.range n, al j) = 1 ∧
      (∏ j ∈ Finset.range n, mu j) = 1 ∧
      (∀ j ∈ Finset.range n, max (al j * f j) (mu j) ≤ max (1 : ℝ) (f j)) ∧
      (∏ j ∈ Finset.range n, max (al j * f j) (mu j)) ≤
        max (1 : ℝ) (∏ j ∈ Finset.range n, f j)) := by
  /- @proof-region region.target-node.session.e16be6cd19dba87a begin -/
  have native_cross_statopia_math_node_3274047771_a3b24dd4 : ∀ (m n m' n' : Type) [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype m'] [Fintype n'] [DecidableEq n']
    (e : m ≃ m') (e' : n ≃ n') (A : Matrix m n ℝ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
    intro m n m' n' _ _ _ _ _ _ e e' A
    set fA : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) with hfA
    set fB : EuclideanSpace ℝ n' →L[ℝ] EuclideanSpace ℝ m' :=
      LinearMap.toContinuousLinearMap
        (Matrix.toEuclideanLin fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) with hfB
    change ‖fB‖ = ‖fA‖
    set τm : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] EuclideanSpace ℝ m' :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e with hτm
    set τn : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n' :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e' with hτn
    have key : fB = τm.toLinearIsometry.toContinuousLinearMap.comp
        (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap) := by
      refine ContinuousLinearMap.ext (fun y => ?_)
      refine WithLp.ofLp_injective 2 ?_
      have hy : (τn.symm y).ofLp = fun (j : n) => y.ofLp (e' j) := by
        rw [hτn, LinearIsometryEquiv.piLpCongrLeft_symm, LinearIsometryEquiv.piLpCongrLeft_apply]
        rfl
      have hL : (fB y).ofLp
          = fun (i' : m') => ∑ j' : n', A (e.symm i') (e'.symm j') * y.ofLp j' := by
        show ((Matrix.toEuclideanLin fun (i : m') (j : n') => A (e.symm i) (e'.symm j)) y).ofLp = _
        rw [Matrix.ofLp_toEuclideanLin_apply]
        funext i'
        rfl
      have hR : ((τm.toLinearIsometry.toContinuousLinearMap.comp
          (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap)) y).ofLp
          = fun (i' : m') => ∑ j' : n', A (e.symm i') (e'.symm j') * y.ofLp j' := by
        have h1 : (τm.toLinearIsometry.toContinuousLinearMap.comp
            (fA.comp τn.symm.toLinearIsometry.toContinuousLinearMap)) y
            = τm (fA (τn.symm y)) := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
          rfl
        rw [h1]
        have h2 : (τm (fA (τn.symm y))).ofLp
            = fun (i' : m') => (fA (τn.symm y)).ofLp (e.symm i') := by
          rw [hτm, LinearIsometryEquiv.piLpCongrLeft_apply]
          rfl
        rw [h2]
        have h3 : (fA (τn.symm y)).ofLp = A.mulVec (fun (j : n) => y.ofLp (e' j)) := by
          show ((Matrix.toEuclideanLin A) (τn.symm y)).ofLp = _
          rw [Matrix.ofLp_toEuclideanLin_apply, hy]
        rw [h3]
        funext i'
        have hmv : (A.mulVec (fun (j : n) => y.ofLp (e' j))) (e.symm i')
            = ∑ j : n, A (e.symm i') j * y.ofLp (e' j) := by
          rfl
        rw [hmv, ← Equiv.sum_comp e'.symm (fun j : n => A (e.symm i') j * y.ofLp (e' j))]
        simp
      rw [hL, hR]
    rw [key]
    have hstat : ∀ g : EuclideanSpace ℝ n' →L[ℝ] EuclideanSpace ℝ m,
        ‖τm.toLinearIsometry.toContinuousLinearMap.comp g‖ = ‖g‖ := by
      intro g
      refine ContinuousLinearMap.opNorm_ext
        (f := τm.toLinearIsometry.toContinuousLinearMap.comp g) (g := g) (fun y => ?_)
      have h1 : τm.toLinearIsometry.toContinuousLinearMap (g y) = τm (g y) := rfl
      rw [ContinuousLinearMap.comp_apply, h1]
      exact LinearIsometryEquiv.norm_map τm (g y)
    rw [hstat]
    exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv fA τn.symm
  have native_cross_statopia_math_node_1654039515_890a311e : ∀ (W n m : ℕ) (Θs Ψ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (D0 : ℕ)
    (hd : Θs.depth = D0) (h0 : Θs.dim 0 = n) (ho : Θs.dim (D0 + 1) = m)
    (hi : Ψ.dim 0 = m)
    (hws : ∀ j, j ≤ D0 + 1 → Θs.dim j ≤ W)
    (hwΨ : ∀ j, j ≤ Ψ.depth + 1 → Ψ.dim j ≤ W),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = D0 + Ψ.depth) (hin : Θ.dim 0 = n)
      (hout : Θ.dim (Θ.depth + 1) = Ψ.dim (Ψ.depth + 1)),
      (∀ j, j ≤ Θ.depth + 1 → Θ.dim j ≤ W) ∧
        ∀ (x : Fin n → ℝ) (i : Fin (Ψ.dim (Ψ.depth + 1))),
          Θ.eval (fun j : Fin (Θ.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
            Ψ.eval (fun q : Fin (Ψ.dim 0) =>
              Θs.eval (fun j : Fin (Θs.dim 0) => x (Fin.cast h0 j))
                (Fin.cast (hi.trans (((congrArg (fun t => Θs.dim (t + 1)) hd).trans ho).symm)) q)) i := by
    classical
    intro W n m Θs Ψ D0 hd h0 ho hi hws hwΨ
    set d : ℕ → ℕ := fun j => if j ≤ D0 then Θs.dim j else Ψ.dim (j - D0) with hddef
    have hdle : ∀ j, j ≤ D0 → d j = Θs.dim j := by
      intro j hj
      simp only [hddef]
      rw [if_pos hj]
    have hdgt : ∀ j, D0 < j → d j = Ψ.dim (j - D0) := by
      intro j hj
      simp only [hddef]
      rw [if_neg (by omega)]
    have hd1 : d (D0 + 1) = Ψ.dim 1 := by
      rw [hdgt (D0 + 1) (by omega)]
      congr 1
      omega
    have hda : ∀ j, j = D0 → d j = Θs.dim D0 := by
      intro j hj
      rw [hj]
      exact hdle D0 (le_refl D0)
    have hd1' : ∀ j, j = D0 → d (j + 1) = Ψ.dim 1 := by
      intro j hj
      rw [hj]
      exact hd1
    have hgt1 : ∀ j, D0 < j → d (j + 1) = Ψ.dim ((j - D0) + 1) := by
      intro j hj
      rw [hdgt (j + 1) (by omega)]
      congr 1
      omega
    set wlt : ∀ (j : ℕ), j < D0 → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
      (fun j hj i q => Θs.weight j (Fin.cast (hdle (j + 1) (by omega)) i) (Fin.cast (hdle j (by omega)) q)) with hwltdef
    set weq : ∀ (j : ℕ), j = D0 → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
      (fun j hj i q => ∑ p : Fin (Ψ.dim 0),
        Ψ.weight 0 (Fin.cast (hd1' j hj) i) p * Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) (Fin.cast (hda j hj) q)) with hweqdef
    set wgt : ∀ (j : ℕ), D0 < j → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
      (fun j hj i q => Ψ.weight (j - D0) (Fin.cast (hgt1 j hj) i) (Fin.cast (hdgt j hj) q)) with hwgtdef
    set blt : ∀ (j : ℕ), j < D0 → Fin (d (j + 1)) → ℝ :=
      (fun j hj i => Θs.bias j (Fin.cast (hdle (j + 1) (by omega)) i)) with hbltdef
    set beq : ∀ (j : ℕ), j = D0 → Fin (d (j + 1)) → ℝ :=
      (fun j hj i => (∑ p : Fin (Ψ.dim 0),
        Ψ.weight 0 (Fin.cast (hd1' j hj) i) p * Θs.bias D0 (Fin.cast (hi.trans ho.symm) p)) + Ψ.bias 0 (Fin.cast (hd1' j hj) i)) with hbeqdef
    set bgt : ∀ (j : ℕ), D0 < j → Fin (d (j + 1)) → ℝ :=
      (fun j hj i => Ψ.bias (j - D0) (Fin.cast (hgt1 j hj) i)) with hbgtdef
    set wfun : (j : ℕ) → Matrix (Fin (d (j + 1))) (Fin (d j)) ℝ :=
      (fun j => if h : j < D0 then wlt j h else if h2 : j = D0 then weq j h2 else wgt j (by omega)) with hwfdef
    set bfun : (j : ℕ) → Fin (d (j + 1)) → ℝ :=
      (fun j => if h : j < D0 then blt j h else if h2 : j = D0 then beq j h2 else bgt j (by omega)) with hbfdef
    let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN := ⟨D0 + Ψ.depth, d, wfun, bfun⟩
    have weight_lt : ∀ (j : ℕ) (hj : j < D0), Θ.weight j = wlt j hj := by
      intro j hj
      show wfun j = wlt j hj
      simp only [hwfdef]
      rw [dif_pos hj]
    have weight_eq : ∀ (j : ℕ) (hj : j = D0), Θ.weight j = weq j hj := by
      intro j hj
      show wfun j = weq j hj
      simp only [hwfdef]
      rw [dif_neg (by omega), dif_pos hj]
    have weight_gt : ∀ (j : ℕ) (hj : D0 < j), Θ.weight j = wgt j hj := by
      intro j hj
      show wfun j = wgt j hj
      simp only [hwfdef]
      rw [dif_neg (by omega), dif_neg (by omega)]
    have bias_lt : ∀ (j : ℕ) (hj : j < D0), Θ.bias j = blt j hj := by
      intro j hj
      show bfun j = blt j hj
      simp only [hbfdef]
      rw [dif_pos hj]
    have bias_eq : ∀ (j : ℕ) (hj : j = D0), Θ.bias j = beq j hj := by
      intro j hj
      show bfun j = beq j hj
      simp only [hbfdef]
      rw [dif_neg (by omega), dif_pos hj]
    have bias_gt : ∀ (j : ℕ) (hj : D0 < j), Θ.bias j = bgt j hj := by
      intro j hj
      show bfun j = bgt j hj
      simp only [hbfdef]
      rw [dif_neg (by omega), dif_neg (by omega)]
    have hin : Θ.dim 0 = n := (hdle 0 (by omega)).trans h0
    have hout : Θ.dim (Θ.depth + 1) = Ψ.dim (Ψ.depth + 1) := by
      show d (D0 + Ψ.depth + 1) = Ψ.dim (Ψ.depth + 1)
      rw [hdgt (D0 + Ψ.depth + 1) (by omega)]
      congr 1
      omega
    refine ⟨Θ, rfl, hin, hout, ?_, ?_⟩
    · intro j hj
      show d j ≤ W
      by_cases h : j ≤ D0
      · rw [hdle j h]
        exact hws j (by omega)
      · have h2 : D0 < j := by omega
        have hj' : j ≤ D0 + Ψ.depth + 1 := hj
        rw [hdgt j h2]
        exact hwΨ (j - D0) (by omega)
    · intro x i
      have ea : ∀ (N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (j : ℕ) (y : Fin (N.dim 0) → ℝ),
          N.evalAux (j + 1) y = fun i =>
            (if j < N.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (N.dim j), N.weight j i q * N.evalAux j y q) + N.bias j i) :=
        fun N j y => rfl
      have ea0 : ∀ (N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (y : Fin (N.dim 0) → ℝ), N.evalAux 0 y = y := fun N y => rfl
      have sum_cast : ∀ {a b : ℕ} (h : a = b) (g : Fin a → ℝ),
          (∑ q : Fin a, g q) = ∑ q : Fin b, g (Fin.cast h.symm q) := by
        intro a b h g
        cases h
        simp
      set X : Fin (Θ.dim 0) → ℝ := fun j => x (Fin.cast hin j) with hXdef
      set Xs : Fin (Θs.dim 0) → ℝ := fun j => x (Fin.cast h0 j) with hXsdef
      have wlt_eq : ∀ (j : ℕ) (hj : j < D0) (r : Fin (d (j + 1))) (q : Fin (d j)),
          wlt j hj r q = Θs.weight j (Fin.cast (hdle (j + 1) (by omega)) r) (Fin.cast (hdle j (by omega)) q) := by
        intro j hj r q
        rw [hwltdef]
      have blt_eq : ∀ (j : ℕ) (hj : j < D0) (r : Fin (d (j + 1))),
          blt j hj r = Θs.bias j (Fin.cast (hdle (j + 1) (by omega)) r) := by
        intro j hj r
        rw [hbltdef]
      have L1 : ∀ (j : ℕ) (hj : j ≤ D0),
          Θ.evalAux j X = fun q => Θs.evalAux j Xs (Fin.cast (hdle j hj) q) := by
        intro j
        induction j with
        | zero =>
          intro hj
          funext q
          show x (Fin.cast hin q) = x (Fin.cast h0 (Fin.cast (hdle 0 hj) q))
          have hq : (Fin.cast hin q : Fin n) = Fin.cast h0 (Fin.cast (hdle 0 hj) q) := Fin.ext rfl
          rw [hq]
        | succ j ih =>
          intro hj
          have hlt : j < D0 := by omega
          have hj' : j ≤ D0 := by omega
          funext q
          show (if j < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ q' : Fin (Θ.dim j), Θ.weight j q q' * Θ.evalAux j X q') + Θ.bias j q) =
              (if j < Θs.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ q' : Fin (Θs.dim j),
                  Θs.weight j (Fin.cast (hdle (j + 1) hj) q) q' * Θs.evalAux j Xs q') +
                  Θs.bias j (Fin.cast (hdle (j + 1) hj) q))
          have h1 : j < Θ.depth := by show j < D0 + Ψ.depth; omega
          have h2 : j < Θs.depth := by rw [hd]; omega
          rw [if_pos h1, if_pos h2]
          have inner : (∑ q' : Fin (Θ.dim j), Θ.weight j q q' * Θ.evalAux j X q') + Θ.bias j q =
              (∑ q' : Fin (Θs.dim j),
                Θs.weight j (Fin.cast (hdle (j + 1) hj) q) q' * Θs.evalAux j Xs q') +
                Θs.bias j (Fin.cast (hdle (j + 1) hj) q) := by
            rw [weight_lt j hlt, bias_lt j hlt]
            have hsum : (∑ q' : Fin (d j), wlt j hlt q q' * Θ.evalAux j X q') =
                (∑ q' : Fin (Θs.dim j),
                  Θs.weight j (Fin.cast (hdle (j + 1) hj) q) q' * Θs.evalAux j Xs q') := by
              rw [sum_cast (hdle j hj') (fun q' => wlt j hlt q q' * Θ.evalAux j X q')]
              apply Finset.sum_congr rfl
              intro q' _
              rw [wlt_eq j hlt q (Fin.cast (hdle j hj').symm q'), ih hj']
              simp only []
              rfl
            rw [hsum]
          rw [inner]
      have evalAux_congr : ∀ (N : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) {a b : ℕ} (h : a = b) (y : Fin (N.dim 0) → ℝ),
          N.evalAux a y = fun i => N.evalAux b y (Fin.cast (congrArg N.dim h) i) := by
        intro N a b h y
        cases h
        funext i
        rfl
      have hPt : ∀ t, d (D0 + t + 1) = Ψ.dim (t + 1) := by
        intro t
        rw [hdgt (D0 + t + 1) (by omega)]
        congr 1
        omega
      set hΨi : Ψ.dim 0 = Θs.dim (Θs.depth + 1) :=
        hi.trans (((congrArg (fun t => Θs.dim (t + 1)) hd).trans ho).symm) with hΨidef
      set w : Fin (Ψ.dim 0) → ℝ := fun q => Θs.eval Xs (Fin.cast hΨi q) with hwdef
      have hnot : ¬ (D0 < Θs.depth) := by rw [hd]; omega
      have hΘsTop : Θs.eval Xs = fun i =>
          Θs.evalAux (D0 + 1) Xs (Fin.cast (congrArg Θs.dim (by rw [hd] : Θs.depth + 1 = D0 + 1)) i) :=
        evalAux_congr Θs (by rw [hd]) Xs
      have hΘsLayer : ∀ (i : Fin (Θs.dim (D0 + 1))),
          Θs.evalAux (D0 + 1) Xs i =
            (∑ q : Fin (Θs.dim D0), Θs.weight D0 i q * Θs.evalAux D0 Xs q) + Θs.bias D0 i := by
        intro i
        show (if D0 < Θs.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            ((∑ q : Fin (Θs.dim D0), Θs.weight D0 i q * Θs.evalAux D0 Xs q) + Θs.bias D0 i) = _
        rw [if_neg hnot]
      have hw_eval : ∀ (p : Fin (Ψ.dim 0)),
          w p = (∑ q : Fin (Θs.dim D0),
              Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) q * Θs.evalAux D0 Xs q) +
              Θs.bias D0 (Fin.cast (hi.trans ho.symm) p) := by
        intro p
        rw [hwdef, hΘsTop]
        simp only []
        rw [hΘsLayer]
        rfl
      set F : Matrix (Fin (Ψ.dim 0)) (Fin (Θs.dim D0)) ℝ :=
        fun p q => Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) q with hFdef
      set bF : Fin (Ψ.dim 0) → ℝ :=
        fun p => Θs.bias D0 (Fin.cast (hi.trans ho.symm) p) with hbFdef
      have fusion : ∀ (r : Fin (Ψ.dim (0 + 1))) (v : Fin (Θs.dim D0) → ℝ),
          (∑ q : Fin (Θs.dim D0), (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 r p * F p q) * v q) +
            (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 r p * bF p) =
            ∑ p : Fin (Ψ.dim 0), Ψ.weight 0 r p * ((F.mulVec v) p + bF p) := by
        intro r v
        show ((Ψ.weight 0 * F).mulVec v) r + ((Ψ.weight 0).mulVec bF) r =
          ((Ψ.weight 0).mulVec (F.mulVec v + bF)) r
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add]
        simp only [Pi.add_apply]
      have weight_cast : ∀ {m m' : ℕ} (h : m = m') (i : Fin (Ψ.dim (m + 1))) (q : Fin (Ψ.dim m)),
          Ψ.weight m i q = Ψ.weight m' (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) h) i) (Fin.cast (congrArg Ψ.dim h) q) := by
        intro m m' h i q
        cases h
        rfl
      have bias_cast : ∀ {m m' : ℕ} (h : m = m') (i : Fin (Ψ.dim (m + 1))),
          Ψ.bias m i = Ψ.bias m' (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) h) i) := by
        intro m m' h i
        cases h
        rfl
      have weight_gt_param : ∀ (t : ℕ) (hj : D0 < D0 + t + 1),
          Θ.weight (D0 + t + 1) = fun (i : Fin (d (D0 + t + 1 + 1))) (q : Fin (d (D0 + t + 1))) =>
            Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) i) (Fin.cast (hPt t) q) := by
        intro t hj
        rw [weight_gt (D0 + t + 1) hj]
        simp only [hwgtdef]
        funext i q
        have hm : (D0 + t + 1) - D0 = t + 1 := by omega
        rw [weight_cast hm]
        have hi : (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) hm) (Fin.cast (hgt1 (D0 + t + 1) hj) i) : Fin (Ψ.dim ((t + 1) + 1)))
            = Fin.cast (hPt (t + 1)) i := Fin.ext rfl
        have hq : (Fin.cast (congrArg Ψ.dim hm) (Fin.cast (hdgt (D0 + t + 1) hj) q) : Fin (Ψ.dim (t + 1)))
            = Fin.cast (hPt t) q := Fin.ext rfl
        rw [hi, hq]
      have bias_gt_param : ∀ (t : ℕ) (hj : D0 < D0 + t + 1),
          Θ.bias (D0 + t + 1) = fun (i : Fin (d (D0 + t + 1 + 1))) =>
            Ψ.bias (t + 1) (Fin.cast (hPt (t + 1)) i) := by
        intro t hj
        rw [bias_gt (D0 + t + 1) hj]
        simp only [hbgtdef]
        funext i
        have hm : (D0 + t + 1) - D0 = t + 1 := by omega
        rw [bias_cast hm]
        have hi : (Fin.cast (congrArg (fun s => Ψ.dim (s + 1)) hm) (Fin.cast (hgt1 (D0 + t + 1) hj) i) : Fin (Ψ.dim ((t + 1) + 1)))
            = Fin.cast (hPt (t + 1)) i := Fin.ext rfl
        rw [hi]
      have hP0 : Θ.evalAux (D0 + 0 + 1) X = fun r => Ψ.evalAux (0 + 1) w (Fin.cast (hPt 0) r) := by
        funext r
        show (if D0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (Θ.dim D0), Θ.weight D0 r q * Θ.evalAux D0 X q) + Θ.bias D0 r) =
            (if 0 < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ p : Fin (Ψ.dim 0), Ψ.weight 0 (Fin.cast (hPt 0) r) p * w p) + Ψ.bias 0 (Fin.cast (hPt 0) r))
        have hcastq : ∀ q' : Fin (Θs.dim D0),
            Fin.cast (hda D0 rfl) (Fin.cast (hdle D0 le_rfl).symm q') = q' := fun q' => Fin.ext rfl
        have hcastq2 : ∀ q' : Fin (Θs.dim D0),
            Fin.cast (hdle D0 le_rfl) (Fin.cast (hdle D0 le_rfl).symm q') = q' := fun q' => Fin.ext rfl
        have hrow : (Fin.cast (hPt 0) r : Fin (Ψ.dim (0 + 1))) = Fin.cast (hd1' D0 rfl) r := Fin.ext rfl
        have hinner : (∑ q : Fin (Θ.dim D0), Θ.weight D0 r q * Θ.evalAux D0 X q) + Θ.bias D0 r =
            (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 (Fin.cast (hPt 0) r) p * w p) + Ψ.bias 0 (Fin.cast (hPt 0) r) := by
          rw [weight_eq D0 rfl, bias_eq D0 rfl, L1 D0 le_rfl]
          simp only [hweqdef, hbeqdef]
          rw [sum_cast (hdle D0 le_rfl) (fun q => (∑ p : Fin (Ψ.dim 0), Ψ.weight 0 (Fin.cast (hd1' D0 rfl) r) p * Θs.weight D0 (Fin.cast (hi.trans ho.symm) p) (Fin.cast (hda D0 rfl) q)) * Θs.evalAux D0 Xs (Fin.cast (hdle D0 le_rfl) q))]
          simp only [hcastq, hcastq2]
          rw [← add_assoc, fusion (Fin.cast (hd1' D0 rfl) r) (Θs.evalAux D0 Xs)]
          simp only [hw_eval, hrow]
          rfl
        have h1 : (D0 < Θ.depth) ↔ (0 < Ψ.depth) := by
          show (D0 < D0 + Ψ.depth) ↔ (0 < Ψ.depth)
          omega
        have hif : (if D0 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
            = (if 0 < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u) := by
          by_cases hΨ : 0 < Ψ.depth
          · rw [if_pos (h1.mpr hΨ), if_pos hΨ]
          · rw [if_neg (fun hc => hΨ (h1.mp hc)), if_neg hΨ]
        rw [hif, hinner]
      have P : ∀ (t : ℕ), Θ.evalAux (D0 + t + 1) X = fun r => Ψ.evalAux (t + 1) w (Fin.cast (hPt t) r) := by
        intro t
        induction t with
        | zero => exact hP0
        | succ t ih =>
          funext r
          show (if D0 + t + 1 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ q : Fin (Θ.dim (D0 + t + 1)), Θ.weight (D0 + t + 1) r q * Θ.evalAux (D0 + t + 1) X q) + Θ.bias (D0 + t + 1) r) =
              (if (t + 1) < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ p : Fin (Ψ.dim (t + 1)), Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) r) p * Ψ.evalAux (t + 1) w p) + Ψ.bias (t + 1) (Fin.cast (hPt (t + 1)) r))
          have hcq : ∀ p : Fin (Ψ.dim (t + 1)), Fin.cast (hPt t) (Fin.cast (hPt t).symm p) = p :=
            fun p => Fin.ext rfl
          have hsum' : (∑ q : Fin (Θ.dim (D0 + t + 1)), Θ.weight (D0 + t + 1) r q * Θ.evalAux (D0 + t + 1) X q) + Θ.bias (D0 + t + 1) r =
              (∑ p : Fin (Ψ.dim (t + 1)), Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) r) p * Ψ.evalAux (t + 1) w p) + Ψ.bias (t + 1) (Fin.cast (hPt (t + 1)) r) := by
            rw [weight_gt_param t (by omega), bias_gt_param t (by omega), ih]
            simp only []
            rw [sum_cast (hPt t) (fun q => Ψ.weight (t + 1) (Fin.cast (hPt (t + 1)) r) (Fin.cast (hPt t) q) * Ψ.evalAux (t + 1) w (Fin.cast (hPt t) q))]
            simp only [hcq]
          have h1 : (D0 + t + 1 < Θ.depth) ↔ ((t + 1) < Ψ.depth) := by
            show (D0 + t + 1 < D0 + Ψ.depth) ↔ ((t + 1) < Ψ.depth)
            omega
          have hif : (if D0 + t + 1 < Θ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              = (if (t + 1) < Ψ.depth then (fun u : ℝ => max u 0) else fun u : ℝ => u) := by
            by_cases hΨ : (t + 1) < Ψ.depth
            · rw [if_pos (h1.mpr hΨ), if_pos hΨ]
            · rw [if_neg (fun hc => hΨ (h1.mp hc)), if_neg hΨ]
          rw [hif, hsum']
      have hlast : (Fin.cast (hPt Ψ.depth) (Fin.cast hout.symm i) : Fin (Ψ.dim (Ψ.depth + 1))) = i := Fin.ext rfl
      show Θ.evalAux (D0 + Ψ.depth + 1) X (Fin.cast hout.symm i) = Ψ.evalAux (Ψ.depth + 1) w i
      rw [P Ψ.depth]
      simp only []
      rw [hlast]
  have native_cross_statopia_math_node_1697061030_a59862ca : ∀ (m : ℕ) (hm : 1 ≤ m) (p q : Fin m → ℕ)
    (A : (j : Fin m) → Matrix (Fin (p j)) (Fin (q j)) ℝ)
    (I : Finset (Fin (∑ j : Fin m, p j))) (J : Finset (Fin (∑ j : Fin m, q j))),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        (fun (r : Fin (∑ j : Fin m, p j)) (c : Fin (∑ j : Fin m, q j)) =>
          if h : ((finSigmaFinEquiv (m := m) (n := p)).symm r).1
              = ((finSigmaFinEquiv (m := m) (n := q)).symm c).1 then
            A (((finSigmaFinEquiv (m := m) (n := p)).symm r).1)
              (((finSigmaFinEquiv (m := m) (n := p)).symm r).2)
              (Fin.cast (congrArg q h.symm)
                (((finSigmaFinEquiv (m := m) (n := q)).symm c).2))
          else 0) I J ≤
      ⨆ j : Fin m,
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
          (Finset.univ.filter (fun t : Fin (p j) =>
            (finSigmaFinEquiv (m := m) (n := p)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
          (Finset.univ.filter (fun t : Fin (q j) =>
            (finSigmaFinEquiv (m := m) (n := q)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)) := by
    intro m hm p q A I J
    set C : ℝ := ⨆ j : Fin m,
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
            (Finset.univ.filter (fun t : Fin (p j) =>
              (finSigmaFinEquiv (m := m) (n := p)
                (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
            (Finset.univ.filter (fun t : Fin (q j) =>
              (finSigmaFinEquiv (m := m) (n := q)
                (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)) with hC
    have hnn : ∀ j : Fin m, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
        (Finset.univ.filter (fun t : Fin (p j) =>
          (finSigmaFinEquiv (m := m) (n := p)
            (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
        (Finset.univ.filter (fun t : Fin (q j) =>
          (finSigmaFinEquiv (m := m) (n := q)
            (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)) := by
      intro j
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      split_ifs with h
      · unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
        exact norm_nonneg _
      · exact le_refl 0
    have hCnn : 0 ≤ C := by
      rw [hC]
      refine le_trans (hnn ⟨0, hm⟩) (le_ciSup
        (f := fun j : Fin m => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
          (Finset.univ.filter (fun t : Fin (p j) =>
            (finSigmaFinEquiv (m := m) (n := p)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (p i))) ∈ I))
          (Finset.univ.filter (fun t : Fin (q j) =>
            (finSigmaFinEquiv (m := m) (n := q)
              (⟨j, t⟩ : Sigma fun i : Fin m => Fin (q i))) ∈ J)))
        (Finite.bddAbove_range _) ⟨0, hm⟩)
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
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
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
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
            ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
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
          unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
          by_cases hP : (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)).Nonempty
          · by_cases hQ : (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)).Nonempty
            · rw [if_pos (show (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I)).Nonempty ∧ (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)).Nonempty from ⟨hP, hQ⟩)]
              let w : EuclideanSpace ℝ ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) := WithLp.toLp 2 xj
              let nrm : ℝ := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : ↥(Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))) (c : ↥(Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J))) => (A j) i.val c.val)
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
          _ ≤ ∑ (j : Fin m), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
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
              have hle : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
                  (Finset.univ.filter (fun t : Fin (p j) => finSigmaFinEquiv (m := m) (n := p) ⟨j, t⟩ ∈ I))
                  (Finset.univ.filter (fun t : Fin (q j) => finSigmaFinEquiv (m := m) (n := q) ⟨j, t⟩ ∈ J)) ≤ C := by
                rw [hC]
                exact le_ciSup (f := fun j' => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j')
                  (Finset.univ.filter (fun t : Fin (p j') => finSigmaFinEquiv (m := m) (n := p) ⟨j', t⟩ ∈ I))
                  (Finset.univ.filter (fun t : Fin (q j') => finSigmaFinEquiv (m := m) (n := q) ⟨j', t⟩ ∈ J)))
                  (Finite.bddAbove_range _) j
              have hsq : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (A j)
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
  have native_cross_statopia_math_node_4100876486_05c1a2da : ∀ (p q : ℕ) (W : Matrix (Fin p) (Fin q) ℝ)
    (I : Finset (Fin p)) (J : Finset (Fin q)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (i : Fin p) (j : Fin q) => if i ∈ I ∧ j ∈ J then W i j else (0 : ℝ)) =
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
    intro p q W I J
    set Pd : Matrix (Fin p) (Fin q) ℝ := fun i j => if i ∈ I ∧ j ∈ J then W i j else (0 : ℝ) with hPd
    set S : Matrix ↥I ↥J ℝ := fun i j => W (i : Fin p) (j : Fin q) with hS
    have hcoe : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
        (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n),
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) x = Matrix.toEuclideanLin A x :=
      fun A x => rfl
    have hop : ∀ {E F : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
        [SeminormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) (x : E),
        ‖f x‖ ≤ ‖f‖ * ‖x‖ := by
      intro E F _ _ _ _ f x
      exact (ContinuousLinearMap.opNorm_le_iff (M := ‖f‖) (norm_nonneg _)).1 le_rfl x
    have hsum_ite : ∀ {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ),
        (∑ x : α, (if x ∈ s then f x else 0)) = ∑ x ∈ s, f x := by
      intro α _ _ s f
      have hfil : Finset.univ.filter (fun x : α => x ∈ s) = s := by
        ext x
        simp
      calc (∑ x : α, (if x ∈ s then f x else 0))
          = ∑ x ∈ Finset.univ.filter (fun x : α => x ∈ s), f x :=
            (Finset.sum_filter (s := Finset.univ) (p := fun x : α => x ∈ s) (f := f)).symm
        _ = ∑ x ∈ s, f x := Finset.sum_congr hfil (fun x _ => rfl)
    have hsum_sub : ∀ {α : Type} [DecidableEq α] (s : Finset α) (f : α → ℝ),
        (∑ x ∈ s, f x) = ∑ x : ↥s, f (x : α) := by
      intro α _ s f
      have h := (Finset.sum_attach (s := s) (f := f)).symm
      rwa [Finset.attach_eq_univ] at h
    have hsum_dep : ∀ {β : Type} [Fintype β] [DecidableEq β] (s : Finset β) (g : ↥s → ℝ),
        (∑ j : β, (if h : j ∈ s then g ⟨j, h⟩ else 0)) = ∑ k : ↥s, g k := by
      intro β _ _ s g
      set f : β → ℝ := fun j => if h : j ∈ s then g ⟨j, h⟩ else 0 with hf
      have h1 : (∑ j : β, f j) = ∑ j ∈ s, f j := by
        calc (∑ j : β, f j) = ∑ j : β, (if j ∈ s then f j else 0) := by
              refine Finset.sum_congr rfl ?_
              intro j _
              by_cases hj : j ∈ s <;> simp [hf, hj]
          _ = ∑ j ∈ s, f j := hsum_ite s f
      have h2 : (∑ j ∈ s, f j) = ∑ k : ↥s, g k := by
        rw [hsum_sub s f]
        refine Finset.sum_congr rfl ?_
        intro k _
        simp only [hf, dif_pos k.property]
      exact h1.trans h2
    have hsub : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J = if I.Nonempty ∧ J.Nonempty then PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm S else 0 := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      rw [← hS]
    have hzero : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
      simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
    by_cases h : I.Nonempty ∧ J.Nonempty
    · rw [hsub, if_pos h]
      obtain ⟨hI, hJ⟩ := h
      haveI : Nonempty ↥I := ⟨⟨hI.choose, hI.choose_spec⟩⟩
      haveI : Nonempty ↥J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
      have core : ∀ v : EuclideanSpace ℝ (Fin q),
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖
            = ‖Matrix.toEuclideanLin S (WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)))‖ := by
        intro v
        set φ : Fin p → ℝ := fun i => ∑ j : ↥J, W i (j : Fin q) * v.ofLp (j : Fin q) with hφ
        set vJ : EuclideanSpace ℝ ↥J := WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)) with hvJ
        have hvJof : vJ.ofLp = fun j : ↥J => v.ofLp (j : Fin q) := WithLp.ofLp_toLp 2 _
        have hmvP : ∀ i : Fin p, Pd.mulVec v.ofLp i = ∑ j : Fin q, Pd i j * v.ofLp j :=
          fun i => rfl
        have hmvS : ∀ i : ↥I, S.mulVec vJ.ofLp i = φ ↑i := by
          intro i
          have h1 : S.mulVec vJ.ofLp i = ∑ j : ↥J, S i j * vJ.ofLp j := rfl
          rw [h1, hvJof, hφ]
        have hPdentry : ∀ i : Fin p, Pd.mulVec v.ofLp i = (if i ∈ I then φ i else 0) := by
          intro i
          by_cases hi : i ∈ I
          · rw [if_pos hi, hmvP i]
            calc (∑ j : Fin q, Pd i j * v.ofLp j)
                = ∑ j : Fin q, (if j ∈ J then W i j * v.ofLp j else 0) := by
                  refine Finset.sum_congr rfl ?_
                  intro j _
                  by_cases hj : j ∈ J <;> simp [hPd, hi, hj]
              _ = ∑ j ∈ J, W i j * v.ofLp j := hsum_ite J (fun j : Fin q => W i j * v.ofLp j)
              _ = φ i := by
                  rw [hφ]
                  exact hsum_sub J (fun j : Fin q => W i j * v.ofLp j)
          · rw [if_neg hi]
            calc Pd.mulVec v.ofLp i = ∑ j : Fin q, Pd i j * v.ofLp j := hmvP i
              _ = ∑ _j : Fin q, (0 : ℝ) := Finset.sum_congr rfl (fun j _ => by simp [hPd, hi])
              _ = 0 := by simp
        rw [EuclideanSpace.norm_eq (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v),
          EuclideanSpace.norm_eq (Matrix.toEuclideanLin S vJ)]
        congr 1
        rw [hcoe Pd v, Matrix.ofLp_toEuclideanLin_apply Pd v, Matrix.ofLp_toEuclideanLin_apply S vJ]
        calc (∑ i : Fin p, ‖Pd.mulVec v.ofLp i‖ ^ 2)
            = ∑ i : Fin p, (if i ∈ I then ‖φ i‖ ^ 2 else 0) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hPdentry i]
              by_cases hi : i ∈ I <;> simp [hi]
          _ = ∑ i ∈ I, ‖φ i‖ ^ 2 := hsum_ite I (fun i : Fin p => ‖φ i‖ ^ 2)
          _ = ∑ i : ↥I, ‖φ ↑i‖ ^ 2 := hsum_sub I (fun i : Fin p => ‖φ i‖ ^ 2)
          _ = ∑ i : ↥I, ‖S.mulVec vJ.ofLp i‖ ^ 2 := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hmvS i]
      refine le_antisymm ?_ ?_
      · show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd)‖ ≤
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)‖
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
        intro v
        set vJ : EuclideanSpace ℝ ↥J := WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)) with hvJ
        have hvJof : vJ.ofLp = fun j : ↥J => v.ofLp (j : Fin q) := WithLp.ofLp_toLp 2 _
        have h3 : ‖Matrix.toEuclideanLin S vJ‖ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm S * ‖vJ‖ := by
          rw [← hcoe S vJ]
          exact hop _ vJ
        have h2 : ‖vJ‖ ≤ ‖v‖ := by
          rw [EuclideanSpace.norm_eq vJ, EuclideanSpace.norm_eq v]
          refine Real.sqrt_le_sqrt ?_
          calc (∑ i : ↥J, ‖vJ.ofLp i‖ ^ 2)
              = ∑ i : ↥J, ‖v.ofLp (i : Fin q)‖ ^ 2 :=
                Finset.sum_congr rfl (fun i _ => by rw [hvJof])
            _ = ∑ i ∈ J, ‖v.ofLp i‖ ^ 2 :=
                (hsum_sub J (fun j : Fin q => ‖v.ofLp j‖ ^ 2)).symm
            _ ≤ ∑ i : Fin q, ‖v.ofLp i‖ ^ 2 :=
                Finset.sum_le_univ_sum_of_nonneg (fun j => by positivity)
        calc ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖
            = ‖Matrix.toEuclideanLin S vJ‖ := by rw [hvJ]; exact core v
          _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm S * ‖vJ‖ := h3
          _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm S * ‖v‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      · show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S)‖ ≤
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd)‖
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
        intro w
        set u : Fin q → ℝ := fun j => if h : j ∈ J then w.ofLp ⟨j, h⟩ else 0 with hu
        set v : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 u with hv
        have hvof : v.ofLp = u := WithLp.ofLp_toLp 2 u
        have hres : WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)) = w := by
          have h1 : (fun j : ↥J => v.ofLp (j : Fin q)) = w.ofLp := by
            funext j
            rw [hvof]
            simp [hu, j.property]
          rw [h1, WithLp.toLp_ofLp]
        have hvnorm : ‖v‖ = ‖w‖ := by
          rw [EuclideanSpace.norm_eq v, EuclideanSpace.norm_eq w]
          congr 1
          rw [hvof]
          refine (Finset.sum_congr rfl ?_).trans (hsum_dep J (fun k : ↥J => ‖w.ofLp k‖ ^ 2))
          intro j _
          by_cases hj : j ∈ J <;> simp [hu, hj]
        have hpd : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖ ≤
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Pd * ‖v‖ := hop _ v
        calc ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin S) w‖
            = ‖Matrix.toEuclideanLin S (WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)))‖ := by
              rw [← hres, hcoe S (WithLp.toLp 2 (fun j : ↥J => v.ofLp (j : Fin q)))]
          _ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Pd) v‖ := (core v).symm
          _ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Pd * ‖v‖ := hpd
          _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Pd * ‖w‖ := by rw [hvnorm]
    · rw [hsub, if_neg h]
      have hPd0 : Pd = 0 := by
        ext i j
        rcases not_and_or.1 h with hI' | hJ'
        · have hi : i ∉ I := fun hi => hI' ⟨i, hi⟩
          simp [hPd, Matrix.zero_apply, hi]
        · have hj : j ∉ J := fun hj => hJ' ⟨j, hj⟩
          simp [hPd, Matrix.zero_apply, hj]
      rw [hPd0]
      exact hzero
  have native_cross_statopia_math_node_2327845208_b64b0884 : ∀ (N d : ℕ) (Theta0 Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
    (al mu : ℕ → ℝ) (halpos : ∀ k : ℕ, k ≤ d → 0 < al k)
    (hmupos : ∀ k : ℕ, k ≤ d → 0 < mu k)
    (phi : ∀ k : ℕ, k ≤ d + 1 → (Fin (Theta.dim k) ≃ Fin (Theta0.dim k) ⊕ Fin N))
    (hwt : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1)
      (i : Fin (Theta.dim (k + 1))) (q : Fin (Theta.dim k)),
      Theta.weight k i q =
        (match phi (k + 1) hk1 i, phi k (Nat.le_trans hk (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al k * Theta0.weight k a c
          | Sum.inr b, Sum.inr g => if b = g then mu k else 0
          | _, _ => 0))
    (j : ℕ) (hj : j ≤ d) (I : Finset (Fin (Theta.dim (j + 1))))
    (J : Finset (Fin (Theta.dim j))),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) I J ≤
      max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j)
        (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
          (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I))
        (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
          (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J))) (mu j) := by
    intro N d Theta0 Theta al mu halpos hmupos phi hwt j hj I J
    set e : Fin (Theta.dim (j + 1)) ≃ (Fin (Theta0.dim (j + 1)) ⊕ Fin N) :=
      phi (j + 1) (Nat.succ_le_succ hj) with he
    set f : Fin (Theta.dim j) ≃ (Fin (Theta0.dim j) ⊕ Fin N) :=
      phi j (Nat.le_trans hj (Nat.le_succ d)) with hf
    set Iin : Finset (Fin (Theta0.dim (j + 1))) :=
      Finset.univ.filter (fun a => e.symm (Sum.inl a) ∈ I) with hIin
    set Jin : Finset (Fin (Theta0.dim j)) :=
      Finset.univ.filter (fun c => f.symm (Sum.inl c) ∈ J) with hJin
    have pad_norm : ∀ (p r : ℕ) (W : Matrix (Fin p) (Fin r) ℝ) (I : Finset (Fin p))
        (J : Finset (Fin r)),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun i q => if i ∈ I ∧ q ∈ J then W i q else (0 : ℝ)) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
      intro p r W I J
      exact native_cross_statopia_math_node_4100876486_05c1a2da p r W I J
    have reindex_norm : ∀ {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq n]
        [Fintype m'] [Fintype n'] [DecidableEq n'] (ee : m' ≃ m) (ff : n' ≃ n)
        (A : Matrix m n ℝ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (A.submatrix ee ff) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
      intro m n m' n' _ _ _ _ _ _ ee ff A
      have h := native_cross_statopia_math_node_3274047771_a3b24dd4 m n m' n' ee.symm ff.symm A
      rw [← h]
      congr 1
    have bd_norm : ∀ {m₁ m₂ n₁ n₂ : Type} [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
        [DecidableEq n₁] [DecidableEq n₂] (A : Matrix m₁ n₁ ℝ) (C : Matrix m₂ n₂ ℝ),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (Matrix.fromBlocks A 0 0 C) ≤ max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) := by
      intro m₁ m₂ n₁ n₂ _ _ _ _ _ _ A C
      have hsum : ∀ {α β : Type} [Fintype α] [Fintype β] (f : α ⊕ β → ℝ),
          ∑ s : α ⊕ β, f s = ∑ a : α, f (Sum.inl a) + ∑ b : β, f (Sum.inr b) := by
        intro α β _ _ f
        exact Fintype.sum_sum_type f
      have hM0 : 0 ≤ max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) :=
        le_trans (norm_nonneg (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)))
          (le_max_left _ _)
      have hsq_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := by
        intro a b ha hb hab
        by_contra hcon
        push_neg at hcon
        have hp : 0 < (a - b) * (a + b) := by
          have h1 : 0 < a - b := by linarith
          have h2 : 0 < a + b := by linarith
          exact mul_pos h1 h2
        have h3 : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
        rw [h3] at hp
        linarith
      have hTA : ∀ y : EuclideanSpace ℝ n₁,
          ‖(Matrix.toEuclideanLin A) y‖ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * ‖y‖ :=
        (ContinuousLinearMap.opNorm_le_iff
          (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A))
          (M := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (norm_nonneg _)).mp le_rfl
      have hTC : ∀ y : EuclideanSpace ℝ n₂,
          ‖(Matrix.toEuclideanLin C) y‖ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C * ‖y‖ :=
        (ContinuousLinearMap.opNorm_le_iff
          (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin C))
          (M := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) (norm_nonneg _)).mp le_rfl
      refine ContinuousLinearMap.opNorm_le_bound _ hM0 (fun x => ?_)
      set y₁ : EuclideanSpace ℝ n₁ := WithLp.toLp 2 (x.ofLp ∘ Sum.inl) with hy₁def
      set y₂ : EuclideanSpace ℝ n₂ := WithLp.toLp 2 (x.ofLp ∘ Sum.inr) with hy₂def
      show ‖(Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 C)) x‖
          ≤ max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) * ‖x‖
      set z : EuclideanSpace ℝ (m₁ ⊕ m₂) :=
        (Matrix.toEuclideanLin (Matrix.fromBlocks A 0 0 C)) x with hz
      have hy₁ : y₁.ofLp = x.ofLp ∘ Sum.inl := by
        rw [hy₁def]
      have hy₂ : y₂.ofLp = x.ofLp ∘ Sum.inr := by
        rw [hy₂def]
      have hval : z.ofLp
          = Sum.elim (A.mulVec (x.ofLp ∘ Sum.inl)) (C.mulVec (x.ofLp ∘ Sum.inr)) := by
        rw [hz, Matrix.ofLp_toEuclideanLin_apply, Matrix.fromBlocks_mulVec]
        simp
      have hsplitL : ‖z‖ ^ 2
          = ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2 + ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2 := by
        conv_lhs => rw [EuclideanSpace.norm_sq_eq]
        rw [hsum (fun s => ‖z.ofLp s‖ ^ 2), hval,
          EuclideanSpace.norm_sq_eq (x := (Matrix.toEuclideanLin A) y₁),
          EuclideanSpace.norm_sq_eq (x := (Matrix.toEuclideanLin C) y₂)]
        simp [Matrix.ofLp_toEuclideanLin_apply, hy₁, hy₂]
      have hx : ‖x‖ ^ 2 = ‖y₁‖ ^ 2 + ‖y₂‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq (x := x), hsum (fun s => ‖x.ofLp s‖ ^ 2),
          EuclideanSpace.norm_sq_eq (x := y₁), EuclideanSpace.norm_sq_eq (x := y₂)]
        have e1 : ∀ a : n₁, ‖y₁.ofLp a‖ ^ 2 = ‖x.ofLp (Sum.inl a)‖ ^ 2 := by
          intro a
          rw [hy₁, Function.comp_apply]
        have e2 : ∀ b : n₂, ‖y₂.ofLp b‖ ^ 2 = ‖x.ofLp (Sum.inr b)‖ ^ 2 := by
          intro b
          rw [hy₂, Function.comp_apply]
        simp only [e1, e2]
      have hb1 : ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2
          ≤ (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * ‖y₁‖ ^ 2 := by
        calc ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2
            ≤ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * ‖y₁‖) ^ 2 := by
              rw [pow_two, pow_two]
              exact mul_le_mul (hTA y₁) (hTA y₁) (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) ^ 2 * ‖y₁‖ ^ 2 := mul_pow _ _ _
          _ ≤ (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * ‖y₁‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hA' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) := le_max_left _ _
              have hmA : (0 : ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := norm_nonneg _
              rw [pow_two, pow_two]
              exact mul_le_mul hA' hA' hmA (le_trans hmA hA')
      have hb2 : ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2
          ≤ (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * ‖y₂‖ ^ 2 := by
        calc ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2
            ≤ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C * ‖y₂‖) ^ 2 := by
              rw [pow_two, pow_two]
              exact mul_le_mul (hTC y₂) (hTC y₂) (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) ^ 2 * ‖y₂‖ ^ 2 := mul_pow _ _ _
          _ ≤ (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * ‖y₂‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hC' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C ≤ max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) := le_max_right _ _
              have hmC : (0 : ℝ) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C := norm_nonneg _
              rw [pow_two, pow_two]
              exact mul_le_mul hC' hC' hmC (le_trans hmC hC')
      have hbound : ‖z‖ ^ 2 ≤ (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) * ‖x‖) ^ 2 := by
        rw [hsplitL]
        calc ‖(Matrix.toEuclideanLin A) y₁‖ ^ 2 + ‖(Matrix.toEuclideanLin C) y₂‖ ^ 2
            ≤ (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * ‖y₁‖ ^ 2
              + (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * ‖y₂‖ ^ 2 := add_le_add hb1 hb2
          _ = (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * (‖y₁‖ ^ 2 + ‖y₂‖ ^ 2) := by ring
          _ = (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C)) ^ 2 * ‖x‖ ^ 2 := by rw [hx]
          _ = (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) * ‖x‖) ^ 2 := by rw [mul_pow]
      exact hsq_le ‖z‖ (max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm C) * ‖x‖) (norm_nonneg _)
        (mul_nonneg hM0 (norm_nonneg x)) hbound
    have matOpNorm_le : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
        (B : Matrix m n ℝ) (y : EuclideanSpace ℝ n),
        ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)) y‖ ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B * ‖y‖ := by
      intro m n _ _ _ B y
      exact (ContinuousLinearMap.opNorm_le_iff
        (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B))
        (M := PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm B) (norm_nonneg _)).mp le_rfl y
    have smul_norm : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (c : ℝ)
        (A : Matrix m n ℝ), 0 ≤ c → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (c • A) ≤ c * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A := by
      intro m n _ _ _ c A hc
      show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (c • A))‖ ≤ c * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hc (norm_nonneg _)) (fun x => ?_)
      have hx : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (c • A))) x
          = c • (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x := by
        simp [map_smul]
      rw [hx, norm_smul, Real.norm_of_nonneg hc]
      calc c * ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) x‖
          ≤ c * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A * ‖x‖) := mul_le_mul_of_nonneg_left (matOpNorm_le A x) hc
        _ = (c * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A) * ‖x‖ := by ring
    set D : Finset (Fin N) := Finset.univ.filter (fun b => e.symm (Sum.inr b) ∈ I) with hDdef
    set E : Finset (Fin N) := Finset.univ.filter (fun g => f.symm (Sum.inr g) ∈ J) with hEdef
    set P : Matrix (Fin (Theta.dim (j + 1))) (Fin (Theta.dim j)) ℝ :=
      (fun i q => if i ∈ I ∧ q ∈ J then Theta.weight j i q else 0) with hPdef
    set Q₁ : Matrix (Fin (Theta0.dim (j + 1))) (Fin (Theta0.dim j)) ℝ :=
      (fun i q => if i ∈ Iin ∧ q ∈ Jin then Theta0.weight j i q else 0) with hQ₁def
    set Q₂ : Matrix (Fin N) (Fin N) ℝ :=
      (fun i q => if i ∈ D ∧ q ∈ E then (if i = q then (1 : ℝ) else 0) else 0) with hQ₂def
    have hblocks : P.submatrix e.symm f.symm = Matrix.fromBlocks (al j • Q₁) 0 0 (mu j • Q₂) := by
      have hIin_mem : ∀ a : Fin (Theta0.dim (j + 1)), a ∈ Iin ↔ e.symm (Sum.inl a) ∈ I := by
        intro a; rw [hIin]; simp
      have hJin_mem : ∀ c : Fin (Theta0.dim j), c ∈ Jin ↔ f.symm (Sum.inl c) ∈ J := by
        intro c; rw [hJin]; simp
      have hD_mem : ∀ b : Fin N, b ∈ D ↔ e.symm (Sum.inr b) ∈ I := by
        intro b; rw [hDdef]; simp
      have hE_mem : ∀ g : Fin N, g ∈ E ↔ f.symm (Sum.inr g) ∈ J := by
        intro g; rw [hEdef]; simp
      ext x y
      rcases x with a | b <;> rcases y with c | g
      · show (if e.symm (Sum.inl a) ∈ I ∧ f.symm (Sum.inl c) ∈ J then
                Theta.weight j (e.symm (Sum.inl a)) (f.symm (Sum.inl c)) else 0)
            = al j * (if a ∈ Iin ∧ c ∈ Jin then Theta0.weight j a c else 0)
        rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inl a)) (f.symm (Sum.inl c))]
        simp only [← he, ← hf, Equiv.apply_symm_apply, (hIin_mem a).symm, (hJin_mem c).symm]
        by_cases h : a ∈ Iin ∧ c ∈ Jin <;> simp [h]
      · show (if e.symm (Sum.inl a) ∈ I ∧ f.symm (Sum.inr g) ∈ J then
                Theta.weight j (e.symm (Sum.inl a)) (f.symm (Sum.inr g)) else 0) = 0
        rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inl a)) (f.symm (Sum.inr g))]
        simp only [← he, ← hf, Equiv.apply_symm_apply]
        by_cases h : e.symm (Sum.inl a) ∈ I ∧ f.symm (Sum.inr g) ∈ J <;> simp [h]
      · show (if e.symm (Sum.inr b) ∈ I ∧ f.symm (Sum.inl c) ∈ J then
                Theta.weight j (e.symm (Sum.inr b)) (f.symm (Sum.inl c)) else 0) = 0
        rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inr b)) (f.symm (Sum.inl c))]
        simp only [← he, ← hf, Equiv.apply_symm_apply]
        by_cases h : e.symm (Sum.inr b) ∈ I ∧ f.symm (Sum.inl c) ∈ J <;> simp [h]
      · show (if e.symm (Sum.inr b) ∈ I ∧ f.symm (Sum.inr g) ∈ J then
                Theta.weight j (e.symm (Sum.inr b)) (f.symm (Sum.inr g)) else 0)
            = mu j * (if b ∈ D ∧ g ∈ E then (if b = g then (1 : ℝ) else 0) else 0)
        rw [hwt j hj (Nat.succ_le_succ hj) (e.symm (Sum.inr b)) (f.symm (Sum.inr g))]
        simp only [← he, ← hf, Equiv.apply_symm_apply, (hD_mem b).symm, (hE_mem g).symm]
        by_cases h : b ∈ D ∧ g ∈ E <;> by_cases h2 : b = g <;> simp [h, h2]
    rw [← pad_norm (Theta.dim (j + 1)) (Theta.dim j) (Theta.weight j) I J, ← hPdef]
    rw [← reindex_norm e.symm f.symm P]
    rw [hblocks]
    refine le_trans (bd_norm (al j • Q₁) (mu j • Q₂)) ?_
    have hA : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (al j • Q₁) ≤ al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j) Iin Jin := by
      have hQ1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Q₁ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j) Iin Jin := by
        rw [hQ₁def, pad_norm (Theta0.dim (j + 1)) (Theta0.dim j) (Theta0.weight j) Iin Jin]
      calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (al j • Q₁) ≤ al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Q₁ := smul_norm (al j) Q₁ (le_of_lt (halpos j hj))
        _ = al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j) Iin Jin := by rw [hQ1]
    have hB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (mu j • Q₂) ≤ mu j := by
      have hQ2n : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Q₂ ≤ 1 := by
        show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q₂)‖ ≤ 1
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
        rw [one_mul]
        have hofLp : ∀ b : Fin N,
            ((LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Q₂)) x).ofLp b
              = if b ∈ D ∧ b ∈ E then x.ofLp b else 0 := by
          intro b
          show ((Matrix.toEuclideanLin Q₂) x).ofLp b = if b ∈ D ∧ b ∈ E then x.ofLp b else 0
          rw [Matrix.ofLp_toEuclideanLin_apply]
          simp only [hQ₂def, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single b]
          · by_cases hb : b ∈ D ∧ b ∈ E <;> simp [hb]
          · intro q _ hq
            rw [if_neg (Ne.symm hq)]
            by_cases h2 : b ∈ D ∧ q ∈ E <;> simp [h2]
          · intro hb
            exact absurd (Finset.mem_univ b) hb
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum (fun b _ => ?_)
        rw [hofLp b]
        split_ifs with hb
        · simp
        · have h0 : (0 : ℝ) ≤ ‖x.ofLp b‖ ^ 2 := by positivity
          simpa using h0
      calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (mu j • Q₂) ≤ mu j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Q₂ := smul_norm (mu j) Q₂ (le_of_lt (hmupos j hj))
        _ ≤ mu j * 1 := mul_le_mul_of_nonneg_left hQ2n (le_of_lt (hmupos j hj))
        _ = mu j := mul_one _
    exact max_le_max hA hB
  have native_cross_statopia_math_node_631614335_88bc5c39 : ∀ (N d : ℕ) (Theta0 Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (al mu : ℕ → ℝ)
    (hd0 : Theta0.depth = d) (hd : Theta.depth = d)
    (halpos : ∀ k : ℕ, k ≤ d → 0 < al k)
    (phi : ∀ k : ℕ, k ≤ d + 1 → (Fin (Theta.dim k) ≃ (Fin (Theta0.dim k) ⊕ Fin N)))
    (hwt : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1)
      (i : Fin (Theta.dim (k + 1))) (q : Fin (Theta.dim k)),
      Theta.weight k i q =
        (match phi (k + 1) hk1 i, phi k (Nat.le_trans hk (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al k * Theta0.weight k a c
          | Sum.inr b, Sum.inr g => if b = g then mu k else 0
          | _, _ => 0))
    (hbs : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1) (i : Fin (Theta.dim (k + 1))),
      Theta.bias k i =
        (match phi (k + 1) hk1 i with
          | Sum.inl a => (∏ t ∈ Finset.range (k + 1), al t) * Theta0.bias k a
          | Sum.inr _ => 0))
    (j : ℕ) (hj : j ≤ d),
    (∀ (I : Finset (Fin (Theta.dim (j + 1)))), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (j + 1) →
      (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
        (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta0 (j + 1)) ∧
    (∀ (J : Finset (Fin (Theta.dim j))), J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta j →
      (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
        (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J)) ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta0 j) := by
    intro N d Theta0 Theta al mu hd0 hd halpos phi hwt hbs j hj
    have admSucc : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (n : ℕ), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Θ (n + 1) =
        (if n = Θ.depth then {I : Finset (Fin (Θ.dim (n + 1))) | I = Finset.univ}
          else {I : Finset (Fin (Θ.dim (n + 1))) |
            ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ n i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ n i')}) :=
      fun Θ n => rfl
    have hcore : ∀ (k : ℕ) (hk : k ≤ d) (hk1 : k + 1 ≤ d + 1) (a a' : Fin (Theta0.dim (k + 1))),
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta0 k a = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta0 k a') →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta k ((phi (k + 1) hk1).symm (Sum.inl a)) =
          -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta k ((phi (k + 1) hk1).symm (Sum.inl a'))) := by
      intro k hk hk1 a a' h
      have h1 : ∀ q : Fin (Theta0.dim k), Theta0.weight k a q = -(Theta0.weight k a' q) := by
        intro q
        have hp := congrFun (congrArg Prod.fst h) q
        simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair] using hp
      have h2 : Theta0.bias k a = -(Theta0.bias k a') := by
        have hp := congrArg Prod.snd h
        simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair] using hp
      apply Prod.ext
      · show (fun q : Fin (Theta.dim k) => Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a)) q)
            = fun q : Fin (Theta.dim k) => -(Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a')) q)
        funext q
        show Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a)) q
            = -(Theta.weight k ((phi (k + 1) hk1).symm (Sum.inl a')) q)
        rw [hwt k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a)) q,
          hwt k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a')) q]
        simp only [Equiv.apply_symm_apply]
        cases hq : phi k (Nat.le_trans hk (Nat.le_succ d)) q with
        | inl c =>
          show al k * Theta0.weight k a c = -(al k * Theta0.weight k a' c)
          rw [h1 c]
          ring
        | inr g =>
          show (0 : ℝ) = -(0 : ℝ)
          ring
      · show Theta.bias k ((phi (k + 1) hk1).symm (Sum.inl a))
            = -(Theta.bias k ((phi (k + 1) hk1).symm (Sum.inl a')))
        rw [hbs k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a)),
          hbs k hk hk1 ((phi (k + 1) hk1).symm (Sum.inl a'))]
        simp only [Equiv.apply_symm_apply]
        show (∏ t ∈ Finset.range (k + 1), al t) * Theta0.bias k a
            = -((∏ t ∈ Finset.range (k + 1), al t) * Theta0.bias k a')
        rw [h2]
        ring
    constructor
    · intro I hI
      rw [admSucc Theta j] at hI
      by_cases hjd : j = d
      · have hdep : j = Theta.depth := hjd.trans hd.symm
        have hdep0 : j = Theta0.depth := hjd.trans hd0.symm
        rw [if_pos hdep] at hI
        have hIuniv : I = Finset.univ := hI
        rw [admSucc Theta0 j, if_pos hdep0]
        rw [hIuniv]
        simp
      · have hdep : j ≠ Theta.depth := by rw [hd]; exact hjd
        have hdep0 : j ≠ Theta0.depth := by rw [hd0]; exact hjd
        rw [if_neg hdep] at hI
        have hIrow : ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta j i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta j i') := hI
        rw [admSucc Theta0 j, if_neg hdep0]
        intro a ha a' ha' hane hpair
        have hi : (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I := (Finset.mem_filter.mp ha).2
        have hi' : (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a') ∈ I := (Finset.mem_filter.mp ha').2
        have hne : (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ≠
            (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a') := by
          intro heq
          have hinl : (Sum.inl a : (Fin (Theta0.dim (j + 1)) ⊕ Fin N)) = (Sum.inl a' : (Fin (Theta0.dim (j + 1)) ⊕ Fin N)) := by
            simpa using congrArg (phi (j + 1) (Nat.succ_le_succ hj)) heq
          exact hane (by cases hinl; rfl)
        exact hIrow _ hi _ hi' hne (hcore j hj (Nat.succ_le_succ hj) a a' hpair)
    · intro J hJ
      cases j with
      | zero =>
        have hAdmT : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 0 = {I : Finset (Fin (Theta.dim 0)) | I = Finset.univ} := rfl
        have hJuniv : J = Finset.univ := by
          have h := hJ
          rw [hAdmT, Set.mem_setOf_eq] at h
          exact h
        have hAdm0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta0 0 = {I : Finset (Fin (Theta0.dim 0)) | I = Finset.univ} := rfl
        rw [hJuniv, hAdm0]
        simp
      | succ k =>
        have hklt : k < d := Nat.lt_of_succ_le hj
        have hkne : k ≠ Theta.depth := by rw [hd]; exact Nat.ne_of_lt hklt
        have hkne0 : k ≠ Theta0.depth := by rw [hd0]; exact Nat.ne_of_lt hklt
        have hkd : k ≤ d := Nat.le_of_lt hklt
        rw [admSucc Theta k, if_neg hkne] at hJ
        have hJrow : ∀ i ∈ J, ∀ i' ∈ J, i ≠ i' → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta k i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta k i') := hJ
        rw [admSucc Theta0 k, if_neg hkne0]
        intro c hc c' hc' hcne hpair
        have hi : (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J := (Finset.mem_filter.mp hc).2
        have hi' : (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c') ∈ J := (Finset.mem_filter.mp hc').2
        have hne : (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ≠
            (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c') := by
          intro heq
          have hinl : (Sum.inl c : (Fin (Theta0.dim (k + 1)) ⊕ Fin N)) = (Sum.inl c' : (Fin (Theta0.dim (k + 1)) ⊕ Fin N)) := by
            simpa using congrArg (phi (k + 1) (Nat.le_trans hj (Nat.le_succ d))) heq
          exact hcne (by cases hinl; rfl)
        exact hJrow _ hi _ hi' hne (hcore k hkd (Nat.le_trans hj (Nat.le_succ d)) c c' hpair)
  have native_cross_statopia_math_node_3582304565_bdfe3085 : ∀ (N d : ℕ) (Theta0 Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (al mu : ℕ → ℝ)
    (hd0 : Theta0.depth = d) (hd : Theta.depth = d)
    (halpos : ∀ j : ℕ, j ≤ d → 0 < al j)
    (hmupos : ∀ j : ℕ, j ≤ d → 0 < mu j)
    (phi : ∀ j : ℕ, j ≤ d + 1 → (Fin (Theta.dim j) ≃ Fin (Theta0.dim j) ⊕ Fin N))
    (hwt : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1)
        (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
      Theta.weight j i q =
        (match phi (j + 1) hj1 i, phi j (Nat.le_trans hj (Nat.le_succ d)) q with
          | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
          | Sum.inr b, Sum.inr g => if b = g then mu j else 0
          | _, _ => 0))
    (hbs : ∀ (j : ℕ) (hj : j ≤ d) (hj1 : j + 1 ≤ d + 1) (i : Fin (Theta.dim (j + 1))),
      Theta.bias j i =
        (match phi (j + 1) hj1 i with
          | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
          | Sum.inr _ => 0)),
    ∀ j : ℕ, j ≤ d → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j) := by
    intro N d Theta0 Theta al mu hd0 hd halpos hmupos phi hwt hbs j hj
    have hM0 : 0 ≤ max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j) :=
      le_trans (le_of_lt (hmupos j hj)) (le_max_right _ _)
    have hmain : ∀ (I : Finset (Fin (Theta.dim (j + 1)))) (J : Finset (Fin (Theta.dim j))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta (j + 1) → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta j →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight j) I J ≤ max (al j * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j) (mu j) := by
      intro I J hI hJ
      have hA := native_cross_statopia_math_node_631614335_88bc5c39 N d Theta0 Theta al mu hd0 hd halpos phi hwt hbs j hj
      have hIin := hA.1 I hI
      have hJin := hA.2 J hJ
      have hC := native_cross_statopia_math_node_2327845208_b64b0884 N d Theta0 Theta al mu halpos hmupos phi hwt j hj I J
      have hbdd : BddAbove {c : ℝ | ∃ (I' : Finset (Fin (Theta0.dim (j + 1)))) (J' : Finset (Fin (Theta0.dim j))),
          I' ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta0 (j + 1) ∧ J' ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta0 j ∧ c = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j) I' J'} := by
        have hfin : (Set.range (fun p : Finset (Fin (Theta0.dim (j + 1))) × Finset (Fin (Theta0.dim j)) =>
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j) p.1 p.2)).Finite := Set.finite_range _
        refine (hfin.subset ?_).bddAbove
        rintro c ⟨I', J', -, -, rfl⟩
        exact ⟨(I', J'), rfl⟩
      have hB : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta0.weight j)
          (Finset.univ.filter (fun a : Fin (Theta0.dim (j + 1)) =>
            (phi (j + 1) (Nat.succ_le_succ hj)).symm (Sum.inl a) ∈ I))
          (Finset.univ.filter (fun c : Fin (Theta0.dim j) =>
            (phi j (Nat.le_trans hj (Nat.le_succ d))).symm (Sum.inl c) ∈ J)) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j :=
        le_csSup hbdd ⟨_, _, hIin, hJin, rfl⟩
      exact le_trans hC (max_le_max (mul_le_mul_of_nonneg_left hB (le_of_lt (halpos j hj))) le_rfl)
    refine Real.sSup_le ?_ hM0
    rintro c ⟨I, J, hI, hJ, rfl⟩
    exact hmain I J hI hJ
  have native_cross_statopia_math_node_650303793_16dfb669 : ∀ (n : ℕ) (hn : 0 < n) (f : ℕ → ℝ)
    (hf : ∀ j ∈ Finset.range n, 0 ≤ f j),
    ∃ al mu : ℕ → ℝ,
      (∀ j ∈ Finset.range n, 0 < al j) ∧
      (∀ j ∈ Finset.range n, 0 < mu j) ∧
      (∏ j ∈ Finset.range n, al j) = 1 ∧
      (∏ j ∈ Finset.range n, mu j) = 1 ∧
      (∀ j ∈ Finset.range n, max (al j * f j) (mu j) ≤ max (1 : ℝ) (f j)) ∧
      (∏ j ∈ Finset.range n, max (al j * f j) (mu j)) ≤
        max (1 : ℝ) (∏ j ∈ Finset.range n, f j) := by
    intro n hn f hf
    classical
    by_cases hP : (∏ j ∈ Finset.range n, f j) = 0
    · obtain ⟨j0, hj0S, hj0f⟩ := Finset.prod_eq_zero_iff.mp hP
      have hpos : ∀ j ∈ Finset.range n, f j ≠ 0 → 0 < f j := by
        intro j hj h
        rcases lt_or_eq_of_le (hf j hj) with h' | h'
        · exact h'
        · exact absurd h'.symm h
      set P' : ℝ := ∏ j ∈ Finset.range n, (if f j = 0 then (1 : ℝ) else f j) with hP'def
      have hP'pos : 0 < P' := by
        rw [hP'def]
        exact Finset.prod_pos (fun j hj => by
          by_cases h : f j = 0
          · simp [h]
          · rw [if_neg h]
            exact hpos j hj h)
      refine ⟨fun j => (if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1),
        fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        apply mul_pos
        · by_cases h : f j = 0
          · simp [h]
          · rw [if_neg h]
            exact inv_pos.mpr (hpos j hj h)
        · by_cases h : j = j0
          · rw [if_pos h]
            exact hP'pos
          · rw [if_neg h]
            exact one_pos
      · intro j hj
        exact one_pos
      · have h1 : (∏ j ∈ Finset.range n, (if f j = 0 then (1 : ℝ) else (f j)⁻¹)) = P'⁻¹ := by
          rw [hP'def, ← Finset.prod_inv_distrib]
          exact Finset.prod_congr rfl (fun j hj => by by_cases h : f j = 0 <;> simp [h])
        have h2 : (∏ j ∈ Finset.range n, (if j = j0 then P' else 1)) = P' := by
          rw [Finset.prod_ite_eq', if_pos hj0S]
        rw [Finset.prod_mul_distrib, h1, h2]
        exact inv_mul_cancel₀ (ne_of_gt hP'pos)
      · simp
      · intro j hj
        have hval : (if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j
            = (if f j = 0 then (0 : ℝ) else 1) := by
          by_cases h : f j = 0
          · simp [h]
          · have hj0 : j ≠ j0 := by
              intro h'
              exact h (by rw [h']; exact hj0f)
            simp [h, hj0]
        rcases lt_or_eq_of_le (hf j hj) with hlt | heq
        · rw [hval, if_neg (ne_of_gt hlt)]
          simp
        · rw [hval, if_pos heq.symm, ← heq]
          simp
      · have hfac : ∀ j ∈ Finset.range n,
            max ((if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j) 1 = 1 := by
          intro j hj
          by_cases h : f j = 0
          · simp [h]
          · have hj0 : j ≠ j0 := by
              intro h'
              exact h (by rw [h']; exact hj0f)
            simp [h, hj0]
        have hprod : (∏ j ∈ Finset.range n,
            max ((if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j) 1) = 1 := by
          calc (∏ j ∈ Finset.range n,
              max ((if f j = 0 then (1 : ℝ) else (f j)⁻¹) * (if j = j0 then P' else 1) * f j) 1)
              = (∏ j ∈ Finset.range n, (1 : ℝ)) := Finset.prod_congr rfl hfac
            _ = 1 := by simp
        rw [hprod, hP]
        simp
    · have hne : ∀ j ∈ Finset.range n, f j ≠ 0 := by
        intro j hj h0
        exact hP (Finset.prod_eq_zero hj h0)
      have hposB : ∀ j ∈ Finset.range n, 0 < f j := by
        intro j hj
        rcases lt_or_eq_of_le (hf j hj) with h' | h'
        · exact h'
        · exact absurd h'.symm (hne j hj)
      have h0S : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
      let P : ℝ := ∏ j ∈ Finset.range n, f j
      set R : ℝ := ∏ j ∈ Finset.range n, (if j = 0 then (1 : ℝ) else max 1 (f j)) with hRdef
      have hPpos : 0 < P := Finset.prod_pos hposB
      have hPne : P ≠ 0 := ne_of_gt hPpos
      have hRpos : 0 < R := by
        rw [hRdef]
        exact Finset.prod_pos (fun j hj => by
          by_cases h : j = 0
          · simp [h]
          · rw [if_neg h]
            exact lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) (f j)))
      have hRne : R ≠ 0 := ne_of_gt hRpos
      have hsplit : ∀ A : ℝ,
          (∏ j ∈ Finset.range n, (if j = 0 then A else max 1 (f j))) = A * R := by
        intro A
        have hpt : ∀ j : ℕ, (if j = 0 then A else max 1 (f j))
            = (if j = 0 then A else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j)) := by
          intro j
          by_cases h : j = 0 <;> simp [h]
        calc (∏ j ∈ Finset.range n, (if j = 0 then A else max 1 (f j)))
            = (∏ j ∈ Finset.range n,
                (if j = 0 then A else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j))) :=
              Finset.prod_congr rfl (fun j _ => hpt j)
          _ = (∏ j ∈ Finset.range n, (if j = 0 then A else (1 : ℝ))) * R := by
              rw [Finset.prod_mul_distrib, ← hRdef]
          _ = A * R := by
              rw [Finset.prod_ite_eq']
              simp [h0S]
      have hgprod : (∏ j ∈ Finset.range n, max 1 (f j)) = max 1 (f 0) * R := by
        rw [← hsplit (max 1 (f 0))]
        exact Finset.prod_congr rfl (fun j hj => by by_cases h : j = 0 <;> simp [h])
      have hPR : P ≤ max 1 (f 0) * R := by
        rw [← hgprod]
        exact Finset.prod_le_prod (fun j hj => hf j hj) (fun j hj => le_max_right (1 : ℝ) (f j))
      have h1R : (1 : ℝ) ≤ max 1 (f 0) * R := by
        rw [← hgprod]
        have h := Finset.prod_le_prod (s := Finset.range n) (f := fun _ : ℕ => (1 : ℝ))
          (g := fun j => max 1 (f j)) (fun j hj => zero_le_one)
          (fun j hj => le_max_left (1 : ℝ) (f j))
        simpa using h
      have hdivle : ∀ a b : ℝ, a ≤ b → a / R ≤ b / R := by
        intro a b hab
        have h : a / R * R = a := by field_simp
        rw [le_div_iff₀ hRpos, h]
        exact hab
      have hmu_pos : ∀ j : ℕ, 0 < (if j = 0 then (1 : ℝ) / R else max 1 (f j)) := by
        intro j
        by_cases h : j = 0
        · rw [if_pos h]
          exact div_pos one_pos hRpos
        · rw [if_neg h]
          exact lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) (f j))
      refine ⟨fun j => (if j = 0 then P / R else max 1 (f j)) / f j,
        fun j => if j = 0 then (1 : ℝ) / R else max 1 (f j), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        apply div_pos
        · by_cases h : j = 0
          · rw [if_pos h]
            exact div_pos hPpos hRpos
          · rw [if_neg h]
            exact lt_of_lt_of_le one_pos (le_max_left (1 : ℝ) (f j))
        · exact hposB j hj
      · intro j hj
        exact hmu_pos j
      · have hnum : (∏ j ∈ Finset.range n, (if j = 0 then P / R else max 1 (f j))) = P := by
          rw [hsplit (P / R)]
          field_simp
        rw [Finset.prod_div_distrib, hnum]
        show P / P = 1
        exact div_self hPne
      · have hpt : ∀ j : ℕ, (if j = 0 then (1 : ℝ) / R else max 1 (f j))
            = (if j = 0 then (1 : ℝ) / R else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j)) := by
          intro j
          by_cases h : j = 0 <;> simp [h]
        calc (∏ j ∈ Finset.range n, (if j = 0 then (1 : ℝ) / R else max 1 (f j)))
            = (∏ j ∈ Finset.range n,
                (if j = 0 then (1 : ℝ) / R else (1 : ℝ)) * (if j = 0 then 1 else max 1 (f j))) :=
              Finset.prod_congr rfl (fun j _ => hpt j)
          _ = (∏ j ∈ Finset.range n, (if j = 0 then (1 : ℝ) / R else (1 : ℝ))) * R := by
              rw [Finset.prod_mul_distrib, ← hRdef]
          _ = (1 : ℝ) / R * R := by
              rw [Finset.prod_ite_eq']
              simp [h0S]
          _ = 1 := by field_simp
      · intro j hj
        have hfj : f j ≠ 0 := hne j hj
        by_cases h : j = 0
        · have hf0 : f 0 ≠ 0 := by rw [← h]; exact hfj
          have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
              (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max (P / R) ((1 : ℝ) / R) := by
            rw [h]
            simp [hf0]
          rw [hval, h]
          apply max_le
          · rw [div_le_iff₀ hRpos]
            exact hPR
          · rw [div_le_iff₀ hRpos]
            exact h1R
        · have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
              (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max 1 (f j) := by
            simp [h, hfj]
          rw [hval]
      · show (∏ j ∈ Finset.range n, max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
            (if j = 0 then (1 : ℝ) / R else max 1 (f j))) ≤ max 1 P
        have hT : (∏ j ∈ Finset.range n, (if j = 0 then max 1 P / R else max 1 (f j)))
            = max 1 P := by
          calc (∏ j ∈ Finset.range n, (if j = 0 then max 1 P / R else max 1 (f j)))
              = (max 1 P / R) * R := hsplit (max 1 P / R)
            _ = max 1 P := by field_simp
        have hle : ∀ j ∈ Finset.range n,
            max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
              (if j = 0 then (1 : ℝ) / R else max 1 (f j))
            ≤ (if j = 0 then max 1 P / R else max 1 (f j)) := by
          intro j hj
          have hfj : f j ≠ 0 := hne j hj
          by_cases h : j = 0
          · have hf0 : f 0 ≠ 0 := by rw [← h]; exact hfj
            have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
                (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max (P / R) ((1 : ℝ) / R) := by
              rw [h]
              simp [hf0]
            have hval2 : (if j = 0 then max 1 P / R else max 1 (f j)) = max 1 P / R := by
              rw [h]
              simp
            rw [hval, hval2]
            apply max_le
            · exact hdivle P (max 1 P) (le_max_right (1 : ℝ) P)
            · exact hdivle 1 (max 1 P) (le_max_left (1 : ℝ) P)
          · have hval : max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
                (if j = 0 then (1 : ℝ) / R else max 1 (f j)) = max 1 (f j) := by
              simp [h, hfj]
            have hval2 : (if j = 0 then max 1 P / R else max 1 (f j)) = max 1 (f j) := by
              simp [h]
            rw [hval, hval2]
        calc (∏ j ∈ Finset.range n, max ((if j = 0 then P / R else max 1 (f j)) / f j * f j)
                (if j = 0 then (1 : ℝ) / R else max 1 (f j)))
            ≤ (∏ j ∈ Finset.range n, (if j = 0 then max 1 P / R else max 1 (f j))) :=
              Finset.prod_le_prod
                (fun j hj => le_trans (le_of_lt (hmu_pos j)) (le_max_right _ _)) hle
          _ = max 1 P := hT
  exact ⟨native_cross_statopia_math_node_3274047771_a3b24dd4,native_cross_statopia_math_node_1654039515_890a311e,native_cross_statopia_math_node_1697061030_a59862ca,native_cross_statopia_math_node_4100876486_05c1a2da,native_cross_statopia_math_node_2327845208_b64b0884,native_cross_statopia_math_node_631614335_88bc5c39,native_cross_statopia_math_node_3582304565_bdfe3085,native_cross_statopia_math_node_650303793_16dfb669⟩
  /- @proof-region region.target-node.session.e16be6cd19dba87a end -/

end

end Statlib.Imported

