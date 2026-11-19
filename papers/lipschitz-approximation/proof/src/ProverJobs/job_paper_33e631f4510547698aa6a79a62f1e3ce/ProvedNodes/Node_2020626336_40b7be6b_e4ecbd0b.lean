import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3574150329_8c7ce408_110ba183
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_97128302_b476d2fe_cb7ece69

namespace PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce



open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNP then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNP))
open _root_.PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported.SSNP

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2020626336_40b7be6b : ∀ (D : ℕ) (p : ℕ → ℕ) (w : ℕ) (Theta : Representation D p)
    (K : Set (Fin (p 0) → ℝ))
    (hw : width D p ≤ w)
    (hC : ∃ C : Fin (p (D + 1)) → ℝ,
      ∀ x ∈ K, ∀ i : Fin (p (D + 1)), 0 ≤ netFun Theta x i + C i),
    ∀ q : ℕ,
      ∃ (pq : ℕ → ℕ) (Thetaq : Representation (D + q) pq)
        (hin : pq 0 = p 0) (hout : pq (D + q + 1) = p (D + 1)),
        width (D + q) pq ≤ w ∧
        (∀ x ∈ K,
          netFun Thetaq (fun i => x (Fin.cast hin i)) =
            fun k => netFun Theta x (Fin.cast hout k)) ∧
        rho Thetaq ≤ rho Theta ∧
        (p (D + 1) = 1 → rho Thetaq = rho Theta) := by
  /- @proof-region region.target-node.session.8430759478d08938 begin -/
  classical
  intro D p w Theta K hw hC q
  obtain ⟨C, hC⟩ := hC
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact ⟨p, Theta, rfl, rfl, hw, by
        intro x hx
        have h1 : (fun i : Fin (p 0) => x (Fin.cast rfl i)) = x := by
          funext i; exact congrArg x (Fin.ext rfl)
        have h2 : (fun k : Fin (p (D + 1)) => netFun Theta x (Fin.cast rfl k)) = netFun Theta x := by
          funext k; exact congrArg (netFun Theta x) (Fin.ext rfl)
        rw [h1, h2], le_refl _, fun _ => rfl⟩
  · set pq : ℕ → ℕ := fun k => p (min k (D + 1)) with hpqdef
    have hpq_le : ∀ k, k ≤ D + 1 → pq k = p k := by
      intro k hk
      simp only [hpqdef]
      rw [min_eq_left hk]
    have hpq_gt : ∀ k, D + 1 ≤ k → pq k = p (D + 1) := by
      intro k hk
      simp only [hpqdef]
      rw [min_eq_right hk]
    have hin : pq 0 = p 0 := hpq_le 0 (Nat.zero_le _)
    have hout : pq (D + q + 1) = p (D + 1) := hpq_gt _ (by omega)
    have hwd : width (D + q) pq ≤ w := by
      refine le_trans ?_ hw
      simp only [width]
      refine Finset.sup_le ?_
      intro k hk
      simp only [hpqdef]
      exact Finset.le_sup (f := p) (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)))
    have castcongr : ∀ {a b : ℕ} (h1 h2 : a = b) (i : Fin a), Fin.cast h1 i = Fin.cast h2 i := by
      intro a b h1 h2 i; exact Fin.ext rfl
    have subcast : ∀ {r n r' n' : ℕ} (A : Matrix (Fin r) (Fin n) ℝ)
        (e1 e1' : Fin r' → Fin r) (e2 e2' : Fin n' → Fin n),
        (∀ i, e1 i = e1' i) → (∀ j, e2 j = e2' j) →
        A.submatrix e1 e2 = A.submatrix e1' e2' := by
      intro r n r' n' A e1 e1' e2 e2' h1 h2
      rw [funext h1, funext h2]
    have hstep : ∀ {r n r' n' : ℕ} (A : Matrix (Fin r) (Fin n) ℝ) (bb : Fin r → ℝ)
        (h1 : r' = r) (h2 : n' = n) (z : Fin n → ℝ),
        affineMap (A.submatrix (Fin.cast h1) (Fin.cast h2)) (fun i => bb (Fin.cast h1 i))
            (fun j => z (Fin.cast h2 j)) = fun i => affineMap A bb z (Fin.cast h1 i) := by
      intro r n r' n' A bb h1 h2 z
      funext i
      simp only [affineMap]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp (finCongr h2)]
      simp only [finCongr_apply]
    have reluVec_comp : ∀ {n n' : ℕ} (z : Fin n → ℝ) (f : Fin n' → Fin n),
        reluVec (fun j => z (f j)) = fun j => reluVec z (f j) := by
      intro n n' z f; rfl
    have reluVec_fix : ∀ {n : ℕ} (z : Fin n → ℝ), (∀ i, 0 ≤ z i) → reluVec z = z := by
      intro n z hz
      funext i
      simp only [reluVec, relu, max_eq_left (hz i)]
    set Wq : (ℓ : Fin (D + q + 1)) → Matrix (Fin (pq (ℓ.val + 1))) (Fin (pq ℓ.val)) ℝ :=
      (fun ℓ => if h1 : ℓ.val < D then
        (Theta.W ⟨ℓ.val, by omega⟩).submatrix (Fin.cast (hpq_le (ℓ.val + 1) (by omega))) (Fin.cast (hpq_le ℓ.val (by omega)))
      else if h2 : ℓ.val = D then
        (Theta.W ⟨D, by omega⟩).submatrix
          (Fin.cast (by rw [hpq_le (ℓ.val + 1) (by omega), h2] : pq (ℓ.val + 1) = p (D + 1)))
          (Fin.cast (by rw [hpq_le ℓ.val (by omega), h2] : pq ℓ.val = p D))
      else
        (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix
          (Fin.cast (hpq_gt (ℓ.val + 1) (by omega))) (Fin.cast (hpq_gt ℓ.val (by omega)))) with hWq
    set bq : (ℓ : Fin (D + q + 1)) → Fin (pq (ℓ.val + 1)) → ℝ :=
      (fun ℓ => if h1 : ℓ.val < D then
        (fun i => Theta.b ⟨ℓ.val, by omega⟩ (Fin.cast (hpq_le (ℓ.val + 1) (by omega)) i))
      else if h2 : ℓ.val = D then
        (fun i => Theta.b ⟨D, by omega⟩ (Fin.cast (by rw [hpq_le (ℓ.val + 1) (by omega), h2] : pq (ℓ.val + 1) = p (D + 1)) i)
          + C (Fin.cast (by rw [hpq_le (ℓ.val + 1) (by omega), h2] : pq (ℓ.val + 1) = p (D + 1)) i))
      else
        (fun i => if ℓ.val = D + q then
          - C (Fin.cast (hpq_gt (ℓ.val + 1) (by omega)) i) else 0)) with hbq
    set Thetaq : Representation (D + q) pq := ⟨Wq, bq⟩ with hThetaq
    have unfoldQ : ∀ (i : Fin (D + q + 1)) (x : Fin (pq 0) → ℝ),
        netFunAux (D + q) pq Thetaq i.succ x =
          (let y : Fin (pq (i.val + 1)) → ℝ := affineMap (Wq i) (bq i) (netFunAux (D + q) pq Thetaq i.castSucc x)
           if i.val + 1 = D + q + 1 then y else reluVec y) := by
      intro i x; rfl
    have Wq_copy : ∀ (ℓ : Fin (D + q + 1)) (h : ℓ.val < D)
        (h1 : pq (ℓ.val + 1) = p (ℓ.val + 1)) (h2 : pq ℓ.val = p ℓ.val),
        Wq ℓ = (Theta.W ⟨ℓ.val, by omega⟩).submatrix (Fin.cast h1) (Fin.cast h2) := by
      intro ℓ h h1 h2
      simp only [hWq]
      rw [dif_pos h]
    have bq_copy : ∀ (ℓ : Fin (D + q + 1)) (h : ℓ.val < D)
        (h1 : pq (ℓ.val + 1) = p (ℓ.val + 1)),
        bq ℓ = fun i => Theta.b ⟨ℓ.val, by omega⟩ (Fin.cast h1 i) := by
      intro ℓ h h1
      simp only [hbq]
      rw [dif_pos h]
    have Wq_prom : ∀ (ℓ : Fin (D + q + 1)) (h : ¬ ℓ.val < D) (h2' : ℓ.val = D)
        (h1 : pq (ℓ.val + 1) = p (D + 1)) (h2 : pq ℓ.val = p D),
        Wq ℓ = (Theta.W ⟨D, by omega⟩).submatrix (Fin.cast h1) (Fin.cast h2) := by
      intro ℓ h h2' h1 h2
      simp only [hWq]
      rw [dif_neg h, dif_pos h2']
    have bq_prom : ∀ (ℓ : Fin (D + q + 1)) (h : ¬ ℓ.val < D) (h2' : ℓ.val = D)
        (h1 : pq (ℓ.val + 1) = p (D + 1)),
        bq ℓ = fun i => Theta.b ⟨D, by omega⟩ (Fin.cast h1 i) + C (Fin.cast h1 i) := by
      intro ℓ h h2' h1
      simp only [hbq]
      rw [dif_neg h, dif_pos h2']
    have Wq_id : ∀ (ℓ : Fin (D + q + 1)) (h : ¬ ℓ.val < D) (h2' : ¬ ℓ.val = D)
        (h1 : pq (ℓ.val + 1) = p (D + 1)) (h2 : pq ℓ.val = p (D + 1)),
        Wq ℓ = (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix (Fin.cast h1) (Fin.cast h2) := by
      intro ℓ h h2' h1 h2
      simp only [hWq]
      rw [dif_neg h, dif_neg h2']
    have bq_id : ∀ (ℓ : Fin (D + q + 1)) (h : ¬ ℓ.val < D) (h2' : ¬ ℓ.val = D)
        (h1 : pq (ℓ.val + 1) = p (D + 1)),
        bq ℓ = fun i => if ℓ.val = D + q then - C (Fin.cast h1 i) else 0 := by
      intro ℓ h h2' h1
      simp only [hbq]
      rw [dif_neg h, dif_neg h2']
    have unfoldT : ∀ (i : Fin (D + 1)) (x : Fin (p 0) → ℝ),
        netFunAux D p Theta i.succ x =
          (let y : Fin (p (i.val + 1)) → ℝ := affineMap (Theta.W i) (Theta.b i) (netFunAux D p Theta i.castSucc x)
           if i.val + 1 = D + 1 then y else reluVec y) := by
      intro i x; rfl
    have fnQ : ∀ (i : Fin (D + q + 1)) (x : Fin (pq 0) → ℝ), i.val + 1 ≠ D + q + 1 →
        netFunAux (D + q) pq Thetaq i.succ x
          = reluVec (affineMap (Wq i) (bq i) (netFunAux (D + q) pq Thetaq i.castSucc x)) := by
      intro i x h
      simp only [unfoldQ i x, if_neg h]
    have fnQ' : ∀ (i : Fin (D + q + 1)) (x : Fin (pq 0) → ℝ), i.val + 1 = D + q + 1 →
        netFunAux (D + q) pq Thetaq i.succ x
          = affineMap (Wq i) (bq i) (netFunAux (D + q) pq Thetaq i.castSucc x) := by
      intro i x h
      simp only [unfoldQ i x, if_pos h]
    have fnT : ∀ (i : Fin (D + 1)) (x : Fin (p 0) → ℝ), i.val + 1 ≠ D + 1 →
        netFunAux D p Theta i.succ x
          = reluVec (affineMap (Theta.W i) (Theta.b i) (netFunAux D p Theta i.castSucc x)) := by
      intro i x h
      simp only [unfoldT i x, if_neg h]
    have fnT' : ∀ (i : Fin (D + 1)) (x : Fin (p 0) → ℝ), i.val + 1 = D + 1 →
        netFunAux D p Theta i.succ x
          = affineMap (Theta.W i) (Theta.b i) (netFunAux D p Theta i.castSucc x) := by
      intro i x h
      simp only [unfoldT i x, if_pos h]
    have hlev : ∀ i : Fin (D + 2), pq i.val = p i.val := fun i => hpq_le i.val (by omega)
    have hcopy : ∀ i : Fin (D + 1), ∀ x : Fin (p 0) → ℝ,
        netFunAux (D + q) pq Thetaq (⟨i.val, by omega⟩ : Fin (D + q + 2)) (fun j => x (Fin.cast hin j))
          = fun k => netFunAux D p Theta (⟨i.val, by omega⟩ : Fin (D + 2)) x
              (Fin.cast (hlev ⟨i.val, by omega⟩) k) := by
      intro i
      refine Fin.induction (motive := fun i => ∀ x : Fin (p 0) → ℝ,
          netFunAux (D + q) pq Thetaq (⟨i.val, by omega⟩ : Fin (D + q + 2)) (fun j => x (Fin.cast hin j))
            = fun k => netFunAux D p Theta (⟨i.val, by omega⟩ : Fin (D + 2)) x
                (Fin.cast (hlev ⟨i.val, by omega⟩) k)) ?_ ?_ i
      · intro x
        show (fun j => x (Fin.cast hin j))
          = fun k => x (Fin.cast (hlev ⟨0, by omega⟩) k)
        funext k
        exact congrArg x (castcongr _ _ k)
      · intro i ih x
        have ih' : netFunAux (D + q) pq Thetaq (⟨i.val, by omega⟩ : Fin (D + q + 2)) (fun j => x (Fin.cast hin j))
            = fun k => netFunAux D p Theta (⟨i.val, by omega⟩ : Fin (D + 2)) x
                (Fin.cast (hlev ⟨i.val, by omega⟩) k) := ih x
        show netFunAux (D + q) pq Thetaq (⟨i.val + 1, by omega⟩ : Fin (D + q + 2)) (fun j => x (Fin.cast hin j))
          = fun k => netFunAux D p Theta (⟨i.val + 1, by omega⟩ : Fin (D + 2)) x
              (Fin.cast (hlev ⟨i.val + 1, by omega⟩) k)
        have h1 : netFunAux (D + q) pq Thetaq (⟨i.val + 1, by omega⟩ : Fin (D + q + 2))
              (fun j => x (Fin.cast hin j))
            = reluVec (affineMap (Wq ⟨i.val, by omega⟩) (bq ⟨i.val, by omega⟩)
                (netFunAux (D + q) pq Thetaq (⟨i.val, by omega⟩ : Fin (D + q + 2))
                  (fun j => x (Fin.cast hin j)))) :=
          fnQ (⟨i.val, by omega⟩ : Fin (D + q + 1)) (fun j => x (Fin.cast hin j)) (by simp; omega)
        have e1 : pq (i.val + 1) = p (i.val + 1) := hlev ⟨i.val + 1, by omega⟩
        have e0 : pq i.val = p i.val := hlev ⟨i.val, by omega⟩
        have hW : Wq ⟨i.val, by omega⟩
            = (Theta.W ⟨i.val, by omega⟩).submatrix (Fin.cast e1) (Fin.cast e0) :=
          Wq_copy ⟨i.val, by omega⟩ (by simpa using i.isLt) e1 e0
        have hB : bq ⟨i.val, by omega⟩ = fun j => Theta.b ⟨i.val, by omega⟩ (Fin.cast e1 j) :=
          bq_copy ⟨i.val, by omega⟩ (by simpa using i.isLt) e1
        have hS : affineMap ((Theta.W ⟨i.val, by omega⟩).submatrix (Fin.cast e1) (Fin.cast e0))
              (fun j => Theta.b ⟨i.val, by omega⟩ (Fin.cast e1 j))
              (fun k => netFunAux D p Theta ⟨i.val, by omega⟩ x (Fin.cast e0 k))
            = fun j => affineMap (Theta.W ⟨i.val, by omega⟩) (Theta.b ⟨i.val, by omega⟩)
                (netFunAux D p Theta ⟨i.val, by omega⟩ x) (Fin.cast e1 j) :=
          hstep (Theta.W ⟨i.val, by omega⟩) (Theta.b ⟨i.val, by omega⟩) e1 e0
            (netFunAux D p Theta ⟨i.val, by omega⟩ x)
        have hT : netFunAux D p Theta (⟨i.val + 1, by omega⟩ : Fin (D + 2)) x
            = reluVec (affineMap (Theta.W ⟨i.val, by omega⟩) (Theta.b ⟨i.val, by omega⟩)
                (netFunAux D p Theta ⟨i.val, by omega⟩ x)) :=
          fnT (⟨i.val, by omega⟩ : Fin (D + 1)) x (by simp; omega)
        rw [h1, ih', hW, hB, hS]
        rw [reluVec_comp (affineMap (Theta.W ⟨i.val, by omega⟩) (Theta.b ⟨i.val, by omega⟩)
              (netFunAux D p Theta ⟨i.val, by omega⟩ x)) (Fin.cast e1)]
        rw [hT]
    have hone : ∀ (y : Fin (p (D + 1)) → ℝ),
        affineMap (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ) (fun _ => (0 : ℝ)) y = y := by
      intro y
      funext j
      simp only [affineMap, Matrix.one_mulVec, add_zero]
    have hfun : ∀ x ∈ K, netFun Thetaq (fun i => x (Fin.cast hin i))
        = fun k => netFun Theta x (Fin.cast hout k) := by
      intro x hx
      have hnet : netFun Theta x
          = affineMap (Theta.W ⟨D, by omega⟩) (Theta.b ⟨D, by omega⟩)
              (netFunAux D p Theta ⟨D, by omega⟩ x) :=
        fnT' (⟨D, by omega⟩ : Fin (D + 1)) x (by simp)
      have e1 : pq (D + 1) = p (D + 1) := hpq_gt (D + 1) (by omega)
      have e0 : pq D = p D := hpq_le D (by omega)
      have hprom : netFunAux (D + q) pq Thetaq (⟨D + 1, by omega⟩ : Fin (D + q + 2))
            (fun j => x (Fin.cast hin j))
          = fun k => (netFun Theta x + C) (Fin.cast e1 k) := by
        have h1 : netFunAux (D + q) pq Thetaq (⟨D + 1, by omega⟩ : Fin (D + q + 2))
              (fun j => x (Fin.cast hin j))
            = reluVec (affineMap (Wq ⟨D, by omega⟩) (bq ⟨D, by omega⟩)
                (netFunAux (D + q) pq Thetaq (⟨D, by omega⟩ : Fin (D + q + 2))
                  (fun j => x (Fin.cast hin j)))) :=
          fnQ (⟨D, by omega⟩ : Fin (D + q + 1)) (fun j => x (Fin.cast hin j)) (by simp; omega)
        have hcd : netFunAux (D + q) pq Thetaq (⟨D, by omega⟩ : Fin (D + q + 2))
              (fun j => x (Fin.cast hin j))
            = fun k => netFunAux D p Theta ⟨D, by omega⟩ x (Fin.cast e0 k) :=
          hcopy (Fin.last D) x
        have hW : Wq ⟨D, by omega⟩
            = (Theta.W ⟨D, by omega⟩).submatrix (Fin.cast e1) (Fin.cast e0) :=
          Wq_prom (⟨D, by omega⟩ : Fin (D + q + 1)) (by simp) rfl e1 e0
        have hB : bq ⟨D, by omega⟩
            = (fun j => Theta.b ⟨D, by omega⟩ j + C j) ∘ (Fin.cast e1) :=
          bq_prom (⟨D, by omega⟩ : Fin (D + q + 1)) (by simp) rfl e1
        have hS : affineMap ((Theta.W ⟨D, by omega⟩).submatrix (Fin.cast e1) (Fin.cast e0))
              ((fun j => Theta.b ⟨D, by omega⟩ j + C j) ∘ (Fin.cast e1))
              (fun k => netFunAux D p Theta ⟨D, by omega⟩ x (Fin.cast e0 k))
            = fun j => affineMap (Theta.W ⟨D, by omega⟩) (fun i => Theta.b ⟨D, by omega⟩ i + C i)
                (netFunAux D p Theta ⟨D, by omega⟩ x) (Fin.cast e1 j) :=
          hstep (Theta.W ⟨D, by omega⟩) (fun j => Theta.b ⟨D, by omega⟩ j + C j) e1 e0
            (netFunAux D p Theta ⟨D, by omega⟩ x)
        have hG : reluVec (affineMap (Theta.W ⟨D, by omega⟩) (fun j => Theta.b ⟨D, by omega⟩ j + C j)
              (netFunAux D p Theta ⟨D, by omega⟩ x)) = (netFun Theta x + C) := by
          have hAG : affineMap (Theta.W ⟨D, by omega⟩) (fun j => Theta.b ⟨D, by omega⟩ j + C j)
                (netFunAux D p Theta ⟨D, by omega⟩ x) = (netFun Theta x + C) := by
            funext j
            rw [hnet]
            simp only [affineMap, Pi.add_apply]
            ring
          rw [hAG]
          exact reluVec_fix _ (fun j => hC x hx j)
        rw [h1, hcd, hW, hB, hS]
        rw [reluVec_comp (affineMap (Theta.W ⟨D, by omega⟩) (fun j => Theta.b ⟨D, by omega⟩ j + C j)
              (netFunAux D p Theta ⟨D, by omega⟩ x)) (Fin.cast e1)]
        rw [hG]
      have hplat : ∀ i : Fin (D + q + 2), ∀ (h1 : D + 1 ≤ i.val) (h2 : i.val ≤ D + q),
          netFunAux (D + q) pq Thetaq i (fun j => x (Fin.cast hin j))
            = fun k => (netFun Theta x + C) (Fin.cast (hpq_gt i.val h1) k) := by
        refine Fin.induction (motive := fun i => ∀ (h1 : D + 1 ≤ i.val) (h2 : i.val ≤ D + q),
            netFunAux (D + q) pq Thetaq i (fun j => x (Fin.cast hin j))
              = fun k => (netFun Theta x + C) (Fin.cast (hpq_gt i.val h1) k)) ?_ ?_
        · intro h1 h2
          exact absurd h1 (by simp)
        · intro i ih h1 h2
          have h1' : D + 1 ≤ i.val + 1 := h1
          have h2' : i.val + 1 ≤ D + q := h2
          by_cases hi : i.val = D
          · have hlt : D < D + q + 1 := by omega
            have hie : i = (⟨D, hlt⟩ : Fin (D + q + 1)) := Fin.ext hi
            subst hie; exact hprom
          · have hge : D + 1 ≤ i.val := by omega
            have hnotlt : ¬ (i.val < D) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_succ D) hge)
            have hne : i.val ≠ D + q := by omega
            have hq1 : i.val + 1 ≠ D + q + 1 := by omega
            have hg1 : pq (i.val + 1) = p (D + 1) := hpq_gt (i.val + 1) (by omega)
            have hg0 : pq i.val = p (D + 1) := hpq_gt i.val hge
            have hstepQ : netFunAux (D + q) pq Thetaq i.succ (fun j => x (Fin.cast hin j))
                = reluVec (affineMap (Wq i) (bq i)
                    (netFunAux (D + q) pq Thetaq i.castSucc (fun j => x (Fin.cast hin j)))) :=
              fnQ i (fun j => x (Fin.cast hin j)) hq1
            have ihn : netFunAux (D + q) pq Thetaq i.castSucc (fun j => x (Fin.cast hin j))
                = fun k => (netFun Theta x + C) (Fin.cast hg0 k) :=
              ih hge (Nat.le_trans (Nat.le_succ i.val) h2')
            have hWi : Wq i
                = (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix (Fin.cast hg1) (Fin.cast hg0) :=
              Wq_id i hnotlt hi hg1 hg0
            have hBi : bq i = fun j => if i.val = D + q then - C (Fin.cast hg1 j) else 0 :=
              bq_id i hnotlt hi hg1
            have hb0 : (fun t : Fin (p (D + 1)) => if i.val = D + q then - C t else (0 : ℝ))
                = fun _ => (0 : ℝ) := by
              funext t
              rw [if_neg hne]
            have hSi : affineMap
                  ((1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix (Fin.cast hg1) (Fin.cast hg0))
                  (fun j => if i.val = D + q then - C (Fin.cast hg1 j) else 0)
                  (fun k => (netFun Theta x + C) (Fin.cast hg0 k))
                = fun j => affineMap (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ)
                    (fun t => if i.val = D + q then - C t else 0) (netFun Theta x + C) (Fin.cast hg1 j) :=
              hstep (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ)
                (fun t => if i.val = D + q then - C t else 0) hg1 hg0 (netFun Theta x + C)
            rw [hstepQ, ihn, hWi, hBi, hSi, hb0, hone]
            rw [reluVec_comp (netFun Theta x + C) (Fin.cast hg1)]
            rw [reluVec_fix (z := netFun Theta x + C) (fun j => hC x hx j)]
            funext k
            exact congrArg (fun t => (netFun Theta x + C) t) (Fin.ext rfl)
      have hread : affineMap (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ)
            (fun j => - C j) (netFun Theta x + C) = netFun Theta x := by
        funext j
        simp only [affineMap, Matrix.one_mulVec, Pi.add_apply, Pi.neg_apply]
        ring
      have hfin : netFunAux (D + q) pq Thetaq (⟨D + q + 1, by omega⟩ : Fin (D + q + 2))
            (fun j => x (Fin.cast hin j)) = fun k => netFun Theta x (Fin.cast hout k) := by
        have hA0 : D + 1 ≤ D + q := by omega
        have hA : D + 1 ≤ (⟨D + q, by omega⟩ : Fin (D + q + 2)).val := hA0
        have hB : (⟨D + q, by omega⟩ : Fin (D + q + 2)).val ≤ D + q := le_refl _
        have hs : netFunAux (D + q) pq Thetaq (⟨D + q, by omega⟩ : Fin (D + q + 2))
              (fun j => x (Fin.cast hin j))
            = fun k => (netFun Theta x + C) (Fin.cast (hpq_gt (D + q) (by omega)) k) :=
          hplat ⟨D + q, by omega⟩ hA hB
        have hcs : (⟨D + q, by omega⟩ : Fin (D + q + 1)).castSucc
            = (⟨D + q, by omega⟩ : Fin (D + q + 2)) := rfl
        have hnotlt : ¬ ((⟨D + q, by omega⟩ : Fin (D + q + 1)).val < D) :=
          Nat.not_lt.mpr (Nat.le_add_right D q)
        have hneD : D + q ≠ D := by omega
        have hne : ¬ ((⟨D + q, by omega⟩ : Fin (D + q + 1)).val = D) := hneD
        have hout' : pq (D + q + 1) = p (D + 1) := hout
        have hg0 : pq (D + q) = p (D + 1) := hpq_gt (D + q) (by omega)
        have hQ : netFunAux (D + q) pq Thetaq (⟨D + q + 1, by omega⟩ : Fin (D + q + 2))
              (fun j => x (Fin.cast hin j))
            = affineMap (Wq ⟨D + q, by omega⟩) (bq ⟨D + q, by omega⟩)
                (netFunAux (D + q) pq Thetaq (⟨D + q, by omega⟩ : Fin (D + q + 2))
                  (fun j => x (Fin.cast hin j))) :=
          fnQ' (⟨D + q, by omega⟩ : Fin (D + q + 1)) (fun j => x (Fin.cast hin j)) (by simp)
        have hWi : Wq ⟨D + q, by omega⟩
            = (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix (Fin.cast hout') (Fin.cast hg0) :=
          Wq_id (⟨D + q, by omega⟩ : Fin (D + q + 1)) hnotlt hne hout' hg0
        have hBi : bq ⟨D + q, by omega⟩ = fun j => - C (Fin.cast hout' j) := by
          have h := bq_id (⟨D + q, by omega⟩ : Fin (D + q + 1)) hnotlt hne hout'
          simpa using h
        have hSi : affineMap
              ((1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix (Fin.cast hout') (Fin.cast hg0))
              (fun j => - C (Fin.cast hout' j))
              (fun k => (netFun Theta x + C) (Fin.cast hg0 k))
            = fun j => affineMap (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ)
                (fun t => - C t) (netFun Theta x + C) (Fin.cast hout' j) :=
          hstep (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ) (fun t => - C t) hout' hg0
            (netFun Theta x + C)
        calc netFunAux (D + q) pq Thetaq (⟨D + q + 1, by omega⟩ : Fin (D + q + 2))
              (fun j => x (Fin.cast hin j))
            = affineMap (Wq ⟨D + q, by omega⟩) (bq ⟨D + q, by omega⟩)
                (netFunAux (D + q) pq Thetaq (⟨D + q, by omega⟩ : Fin (D + q + 2))
                  (fun j => x (Fin.cast hin j))) := hQ
          _ = affineMap
                ((1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix (Fin.cast hout') (Fin.cast hg0))
                (fun j => - C (Fin.cast hout' j))
                (netFunAux (D + q) pq Thetaq (⟨D + q, by omega⟩ : Fin (D + q + 2))
                  (fun j => x (Fin.cast hin j))) := by rw [hWi, hBi]
          _ = affineMap
                ((1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ).submatrix (Fin.cast hout') (Fin.cast hg0))
                (fun j => - C (Fin.cast hout' j))
                (fun k => (netFun Theta x + C) (Fin.cast hg0 k)) := by rw [hs]
          _ = fun j => affineMap (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ)
                (fun t => - C t) (netFun Theta x + C) (Fin.cast hout' j) := hSi
          _ = fun j => netFun Theta x (Fin.cast hout' j) := by rw [hread]
          _ = fun k => netFun Theta x (Fin.cast hout k) := by
                funext k
                exact congrArg (fun t => netFun Theta x t) (Fin.ext rfl)
      exact hfin
    have cast_inj : ∀ {m m' : ℕ} (h : m = m'), Function.Injective (Fin.cast h : Fin m → Fin m') := by
      intro m m' h a b hab
      exact Fin.ext (by simpa using congrArg Fin.val hab)
    have ordEmb_factor : ∀ {m m' : ℕ} (e : Fin m → Fin m') (s : Finset (Fin m))
        (s' : Finset (Fin m')) (he : Function.Injective e) (hm : ∀ x ∈ s, e x ∈ s'),
        ∃ σ : Fin s.card → Fin s'.card, Function.Injective σ ∧
          ∀ i, e (s.orderEmbOfFin rfl i) = s'.orderEmbOfFin rfl (σ i) := by
      intro m m' e s s' he hm
      classical
      set sg : Fin s.card → Fin s'.card :=
        fun i => (s'.orderIsoOfFin rfl).symm
          ⟨e (s.orderEmbOfFin rfl i), hm _ (Finset.orderEmbOfFin_mem s rfl i)⟩ with hsg
      have key : ∀ i, s'.orderEmbOfFin rfl (sg i) = e (s.orderEmbOfFin rfl i) := by
        intro i
        rw [← Finset.coe_orderIsoOfFin_apply, hsg]
        simp
      refine ⟨sg, ?_, fun i => (key i).symm⟩
      intro a b hab
      have h1 := key a
      have h2 := key b
      rw [hab] at h1
      exact (s.orderEmbOfFin rfl).injective (he (h1.symm.trans h2))
    have submat_le : ∀ {R C m n : ℕ} (A : Matrix (Fin R) (Fin C) ℝ)
        (e1 : Fin m → Fin R) (e2 : Fin n → Fin C)
        (he1 : Function.Injective e1) (he2 : Function.Injective e2)
        (s : Finset (Fin m)) (s' : Finset (Fin R)) (hm1 : ∀ x ∈ s, e1 x ∈ s')
        (t : Finset (Fin n)) (t' : Finset (Fin C)) (hm2 : ∀ x ∈ t, e2 x ∈ t'),
        Statlib.HighDim.MatrixAnalysis.opNorm
            (A.submatrix (e1 ∘ s.orderEmbOfFin rfl) (e2 ∘ t.orderEmbOfFin rfl)) ≤
          Statlib.HighDim.MatrixAnalysis.opNorm
            (A.submatrix (s'.orderEmbOfFin rfl) (t'.orderEmbOfFin rfl)) := by
      intro R C m n A e1 e2 he1 he2 s s' hm1 t t' hm2
      obtain ⟨sg, sgi, hsg⟩ := ordEmb_factor e1 s s' he1 hm1
      obtain ⟨tg, tgi, htg⟩ := ordEmb_factor e2 t t' he2 hm2
      have heq : A.submatrix (e1 ∘ s.orderEmbOfFin rfl) (e2 ∘ t.orderEmbOfFin rfl)
          = (A.submatrix (s'.orderEmbOfFin rfl) (t'.orderEmbOfFin rfl)).submatrix sg tg := by
        rw [Matrix.submatrix_submatrix]
        congr 1
        · funext i; exact hsg i
        · funext i; exact htg i
      rw [heq]
      exact (statopia_math_node_2107152695_e125b1dd R C A).2.2.2.1 _ _ _ _ _ _ _ sgi tgi
    have hid_le : ∀ j : Fin (D + q + 1), D + 1 ≤ j.val → ssnp Thetaq j ≤ 1 := by
      intro j hj
      have hss := (statopia_math_node_97128302_b476d2fe (D + q) pq Thetaq j).2.2.2.1
      rw [hss]
      refine Real.sSup_le ?_ (by norm_num)
      rintro v ⟨I, hI, J, hJ, rfl⟩
      have hlt : ¬ (j.val < D) := by omega
      have hne : ¬ (j.val = D) := by omega
      have h1 : pq (j.val + 1) = p (D + 1) := hpq_gt _ (by omega)
      have h2 : pq j.val = p (D + 1) := hpq_gt j.val (by omega)
      rw [show Thetaq.W = Wq from rfl, Wq_id j hlt hne h1 h2, Matrix.submatrix_submatrix]
      exact (statopia_math_node_2107152695_e125b1dd (p (D + 1)) (p (D + 1))
        (1 : Matrix (Fin (p (D + 1))) (Fin (p (D + 1))) ℝ)).2.2.2.2.2.1 _ _ _ _ _
        ((cast_inj h1).comp (I.orderEmbOfFin rfl).injective)
        ((cast_inj h2).comp (J.orderEmbOfFin rfl).injective)
    have iadm_img : ∀ {r R c C : ℕ} (W : Matrix (Fin R) (Fin C) ℝ) (bb : Fin R → ℝ)
        (h1 : r = R) (h2 : c = C) (I : Finset (Fin r)),
        I ∈ Iadmiss (W.submatrix (Fin.cast h1) (Fin.cast h2)) (fun i => bb (Fin.cast h1 i)) →
        I.image (Fin.cast h1) ∈ Iadmiss W bb := by
      intro r R c C W bb h1 h2 I hI
      simp only [Iadmiss, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
      intro i hi j hj hij hcon
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
      refine hI.2 x hx y hy (fun hxy => hij (by rw [hxy])) (Prod.ext ?_ ?_)
      · funext K
        simpa using congrFun (congrArg Prod.fst hcon) (Fin.cast h2 K)
      · simpa using congrArg Prod.snd hcon
    have IfamQ : ∀ (c : ℕ) (hk : c + 1 ≤ D + q + 1),
        Ifam Thetaq (⟨c + 1, by omega⟩ : Fin (D + q + 2))
          = (if h : c = D + q then {Finset.univ}
             else Iadmiss (Wq ⟨c, by omega⟩) (bq ⟨c, by omega⟩)) := by
      intro c hk; rfl
    have IfamT : ∀ (c : ℕ) (hk : c + 1 ≤ D + 1),
        Ifam Theta (⟨c + 1, by omega⟩ : Fin (D + 2))
          = (if h : c = D then {Finset.univ}
             else Iadmiss (Theta.W ⟨c, by omega⟩) (Theta.b ⟨c, by omega⟩)) := by
      intro c hk; rfl
    have IfamQ0 : Ifam Thetaq (⟨0, by omega⟩ : Fin (D + q + 2)) = {Finset.univ} := rfl
    have IfamT0 : Ifam Theta (⟨0, by omega⟩ : Fin (D + 2)) = {Finset.univ} := rfl
    have IfamT_last : Ifam Theta (⟨D + 1, by omega⟩ : Fin (D + 2)) = {Finset.univ} := by
      have h := IfamT D (by omega : D + 1 ≤ D + 1)
      rwa [dif_pos rfl] at h
    have col_move : ∀ (k : ℕ) (hk : k ≤ D) (h0 : pq k = p k) (J : Finset (Fin (pq k))),
        J ∈ Ifam Thetaq (⟨k, by omega⟩ : Fin (D + q + 2)) →
        ∃ J' : Finset (Fin (p k)), J' ∈ Ifam Theta (⟨k, by omega⟩ : Fin (D + 2))
          ∧ ∀ x ∈ J, Fin.cast h0 x ∈ J' := by
      intro k hk h0 J hJ
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0
        refine ⟨Finset.univ, ?_, fun x _ => Finset.mem_univ x⟩
        rw [IfamT0]
        exact Finset.mem_singleton_self _
      · obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
        have hcD : c < D := by omega
        have h1c : pq (c + 1) = p (c + 1) := hpq_le _ (by omega)
        have hJq : J ∈ Iadmiss (Wq ⟨c, by omega⟩) (bq ⟨c, by omega⟩) := by
          have h := IfamQ c (by omega)
          rw [dif_neg (show ¬ (c = D + q) from by omega)] at h
          rw [← h]
          exact hJ
        have h0c : pq c = p c := hpq_le c (by omega)
        have hJimg : J.image (Fin.cast h0)
            ∈ Iadmiss (Theta.W ⟨c, by omega⟩) (Theta.b ⟨c, by omega⟩) := by
          refine iadm_img (Theta.W ⟨c, by omega⟩) (Theta.b ⟨c, by omega⟩) h0 h0c J ?_
          rw [← Wq_copy ⟨c, by omega⟩ hcD h0 h0c, ← bq_copy ⟨c, by omega⟩ hcD h0]
          exact hJq
        refine ⟨J.image (Fin.cast h0), ?_, fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
        have h := IfamT c (by omega)
        rw [dif_neg (show ¬ (c = D) from by omega)] at h
        rw [h]
        exact hJimg
    have hcopy_le : ∀ (j : Fin (D + q + 1)) (hj : j.val < D),
        ssnp Thetaq j ≤ ssnp Theta ⟨j.val, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩ := by
      intro j hj
      have hssQ := (statopia_math_node_97128302_b476d2fe (D + q) pq Thetaq j).2.2.2.1
      have hdep := statopia_math_node_97128302_b476d2fe D p Theta
        ⟨j.val, Nat.lt_succ_of_le (Nat.le_of_lt hj)⟩
      rw [hssQ]
      refine Real.sSup_le ?_ hdep.2.2.2.2
      rintro v ⟨I, hI, J, hJ, rfl⟩
      have hh1 : pq (j.val + 1) = p (j.val + 1) := hpq_le _ (by omega)
      have hh0 : pq j.val = p j.val := hpq_le _ (by omega)
      have hrowEq : Ifam Theta (⟨j.val + 1, by omega⟩ : Fin (D + 2))
          = Iadmiss (Theta.W ⟨j.val, by omega⟩) (Theta.b ⟨j.val, by omega⟩) := by
        have h := IfamT j.val (by omega)
        rw [dif_neg (show ¬ (j.val = D) from by omega)] at h
        exact h
      have hItrI : I.image (Fin.cast hh1)
          ∈ Iadmiss (Theta.W ⟨j.val, by omega⟩) (Theta.b ⟨j.val, by omega⟩) := by
        have hIq : I ∈ Iadmiss (Wq j) (bq j) := by
          have h := IfamQ j.val (by omega)
          rw [dif_neg (show ¬ (j.val = D + q) from by omega)] at h
          rw [← h]
          exact hI
        refine iadm_img (Theta.W ⟨j.val, by omega⟩) (Theta.b ⟨j.val, by omega⟩) hh1 hh0 I ?_
        rw [← Wq_copy j hj hh1 hh0, ← bq_copy j hj hh1]
        exact hIq
      have hItr : I.image (Fin.cast hh1) ∈ Ifam Theta (⟨j.val + 1, by omega⟩ : Fin (D + 2)) := by
        rw [hrowEq]
        exact hItrI
      obtain ⟨J', hJ', hm2⟩ := col_move j.val (by omega) hh0 J (by simpa using hJ)
      have hmono := submat_le (Theta.W ⟨j.val, by omega⟩) (Fin.cast hh1) (Fin.cast hh0)
        (cast_inj hh1) (cast_inj hh0) I (I.image (Fin.cast hh1))
        (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩) J J' hm2
      have heq : (Thetaq.W j).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)
          = (Theta.W ⟨j.val, by omega⟩).submatrix (Fin.cast hh1 ∘ I.orderEmbOfFin rfl)
              (Fin.cast hh0 ∘ J.orderEmbOfFin rfl) := by
        rw [show Thetaq.W = Wq from rfl, Wq_copy j hj hh1 hh0, Matrix.submatrix_submatrix]
      rw [heq]
      refine le_trans hmono ?_
      rw [hdep.2.2.2.1]
      exact le_csSup hdep.2.1 ⟨_, hItr, J', hJ', rfl⟩
    have hprom_le : ssnp Thetaq (⟨D, by omega⟩ : Fin (D + q + 1))
        ≤ ssnp Theta (⟨D, by omega⟩ : Fin (D + 1)) := by
      have hssQ := (statopia_math_node_97128302_b476d2fe (D + q) pq Thetaq
        (⟨D, by omega⟩ : Fin (D + q + 1))).2.2.2.1
      have hdep := statopia_math_node_97128302_b476d2fe D p Theta (⟨D, by omega⟩ : Fin (D + 1))
      rw [hssQ]
      refine Real.sSup_le ?_ hdep.2.2.2.2
      rintro v ⟨I, hI, J, hJ, rfl⟩
      have h1 : pq (D + 1) = p (D + 1) := hpq_gt (D + 1) (by omega)
      have h0 : pq D = p D := hpq_le D (by omega)
      obtain ⟨J', hJ', hm2⟩ := col_move D (le_refl D) h0 J (by simpa using hJ)
      have hmono := submat_le (Theta.W ⟨D, by omega⟩) (Fin.cast h1) (Fin.cast h0)
        (cast_inj h1) (cast_inj h0) I (Finset.univ : Finset (Fin (p (D + 1))))
        (fun x _ => Finset.mem_univ _) J J' hm2
      have heq : (Thetaq.W ⟨D, by omega⟩).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin rfl)
          = (Theta.W ⟨D, by omega⟩).submatrix (Fin.cast h1 ∘ I.orderEmbOfFin rfl)
              (Fin.cast h0 ∘ J.orderEmbOfFin rfl) := by
        rw [show Thetaq.W = Wq from rfl, Wq_prom ⟨D, by omega⟩ (by simp) rfl h1 h0,
          Matrix.submatrix_submatrix]
      rw [heq]
      refine le_trans hmono ?_
      rw [hdep.2.2.2.1]
      refine le_csSup hdep.2.1 ⟨_, ?_, J', hJ', rfl⟩
      show Finset.univ ∈ Ifam Theta (⟨D + 1, by omega⟩ : Fin (D + 2))
      rw [IfamT_last]
      exact Finset.mem_singleton_self _
    set F : Fin (D + q + 1) → Fin (D + 1) :=
      fun j => ⟨min j.val D, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hF
    have hfactor : ∀ j : Fin (D + q + 1),
        ssnp Thetaq j ≤ (if h : j.val ≤ D then ssnp Theta (F j) else 1) := by
      intro j
      by_cases hle : j.val ≤ D
      · rw [dif_pos hle]
        rcases lt_or_eq_of_le hle with hlt | heq
        · refine le_of_le_of_eq (hcopy_le j hlt) ?_
          exact congrArg (ssnp Theta) (Fin.ext (min_eq_left (le_of_lt hlt)).symm)
        · have hAj : ssnp Thetaq j = ssnp Thetaq (⟨D, by omega⟩ : Fin (D + q + 1)) :=
            congrArg (ssnp Thetaq) (Fin.ext heq)
          rw [hAj]
          refine le_of_le_of_eq hprom_le ?_
          exact congrArg (ssnp Theta) (Fin.ext (min_eq_right (le_of_eq heq.symm)).symm)
      · rw [dif_neg hle]
        exact hid_le j (by omega)
    have hlen : (∏ j : Fin (D + q + 1), ssnp Thetaq j)
        ≤ ∏ j : Fin (D + q + 1), (if h : j.val ≤ D then ssnp Theta (F j) else 1) := by
      refine Finset.prod_le_prod (s := Finset.univ) ?_ ?_
      · intro j _
        exact (statopia_math_node_97128302_b476d2fe (D + q) pq Thetaq j).2.2.2.2
      · intro j _
        exact hfactor j
    have hsplit1 : (∏ j : Fin (D + q + 1), (if h : j.val ≤ D then ssnp Theta (F j) else 1))
        = ∏ j ∈ (Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D)),
            (if h : j.val ≤ D then ssnp Theta (F j) else 1) := by
      symm
      refine Finset.prod_subset (fun x _ => Finset.mem_univ x) ?_
      intro x _ hx
      rw [dif_neg (by
        intro h
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))]
    have hsplit2 : (∏ j ∈ (Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D)),
          (if h : j.val ≤ D then ssnp Theta (F j) else 1))
        = ∏ j ∈ (Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D)),
            ssnp Theta (F j) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      rw [dif_pos (Finset.mem_filter.mp hj).2]
    have hsplit3 : (∏ i : Fin (D + 1), ssnp Theta i)
        = ∏ j ∈ (Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D)),
            ssnp Theta (F j) := by
      refine Finset.prod_bij (s := Finset.univ)
        (t := Finset.univ.filter (fun j : Fin (D + q + 1) => j.val ≤ D))
        (f := fun i : Fin (D + 1) => ssnp Theta i)
        (g := fun j : Fin (D + q + 1) => ssnp Theta (F j))
        (fun i _ => (⟨i.val, by omega⟩ : Fin (D + q + 1))) ?_ ?_ ?_ ?_
      · intro i _
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa using Nat.lt_succ_iff.mp i.isLt⟩
      · intro a _ b _ hab
        exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro b hb
        have hb' : b.val ≤ D := (Finset.mem_filter.mp hb).2
        exact ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro i _
        exact congrArg (ssnp Theta) (Fin.ext (min_eq_left (Nat.lt_succ_iff.mp i.isLt)).symm)
    have hrho : rho Thetaq ≤ rho Theta := by
      simp only [rho]
      refine le_trans hlen ?_
      rw [hsplit1, hsplit2]
      exact le_of_eq hsplit3.symm
    refine ⟨pq, Thetaq, hin, hout, hwd, hfun, hrho, ?_⟩
    intro hp1
    exact statopia_math_node_3574150329_8c7ce408 D q hq p hp1 Theta C


  /- @proof-region region.target-node.session.8430759478d08938 end -/

end Statlib.Imported

