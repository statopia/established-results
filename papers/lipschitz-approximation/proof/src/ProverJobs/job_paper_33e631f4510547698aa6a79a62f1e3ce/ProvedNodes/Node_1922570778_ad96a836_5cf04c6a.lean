import Lean
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Vocabulary
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.Base
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_1686142488_06135b24_5df2c846
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_2107152695_e125b1dd_5d101689
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3091622321_e0e86d06_fb442c72
import ProverJobs.job_paper_33e631f4510547698aa6a79a62f1e3ce.ProvedNodes.Node_3640043157_bc389f08_06163cd7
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
theorem statopia_math_node_1922570778_ad96a836 : ∀ (D1 D2 : ℕ) (p1 p2 : ℕ → ℕ) (w1 w2 : ℕ)
    (Theta1 : Representation D1 p1) (Theta2 : Representation D2 p2)
    (hw1 : width D1 p1 ≤ w1) (hw2 : width D2 p2 ≤ w2)
    (hcomp : p1 (D1 + 1) = p2 0),
    ∃ (p : ℕ → ℕ) (Theta : Representation (D1 + D2) p)
      (hin : p 0 = p1 0) (hout : p (D1 + D2 + 1) = p2 (D2 + 1)),
      width (D1 + D2) p ≤ max w1 w2 ∧
        (∀ x : Fin (p 0) → ℝ,
          netFun Theta x =
            fun k => netFun Theta2
              (fun j => netFun Theta1 (fun i => x (Fin.cast hin.symm i))
                (Fin.cast hcomp.symm j))
              (Fin.cast hout k)) ∧
          rho Theta ≤ rho Theta2 * rho Theta1 := by
  /- @proof-region region.target-node.session.56c1eef2364c3286 begin -/
  classical
  intro D1 D2 p1 p2 w1 w2 Theta1 Theta2 hw1 hw2 hcomp
  let p : ℕ → ℕ := fun k => if k ≤ D1 then p1 k else p2 (k - D1)
  have hp0 : p 0 = p1 0 := by simp [p]
  have hpD : p (D1 + D2 + 1) = p2 (D2 + 1) := by
    have h1 : ¬ (D1 + D2 + 1 ≤ D1) := by omega
    have h2 : D1 + D2 + 1 - D1 = D2 + 1 := by omega
    simp [p, h1, h2]
  have hwidth : width (D1 + D2) p ≤ max w1 w2 := by
    unfold width
    apply Finset.sup_le
    intro k hk
    simp only [Finset.mem_range] at hk
    by_cases h : k ≤ D1
    · have hpk : p k = p1 k := by simp [p, h]
      rw [hpk]
      calc p1 k ≤ width D1 p1 := by
              unfold width
              exact Finset.le_sup (f := p1) (by simp only [Finset.mem_range]; omega)
        _ ≤ w1 := hw1
        _ ≤ max w1 w2 := le_max_left _ _
    · have hpk : p k = p2 (k - D1) := by simp [p, h]
      rw [hpk]
      calc p2 (k - D1) ≤ width D2 p2 := by
              unfold width
              exact Finset.le_sup (f := p2) (by simp only [Finset.mem_range]; omega)
        _ ≤ w2 := hw2
        _ ≤ max w1 w2 := le_max_right _ _
  have hp_le : ∀ k : ℕ, k ≤ D1 → p k = p1 k := fun k h => by simp [p, h]
  have hp_gt : ∀ k : ℕ, ¬ k ≤ D1 → p k = p2 (k - D1) := fun k h => by simp [p, h]
  have hbase : ∀ (D : ℕ) (q : ℕ → ℕ) (Θ : Representation D q),
      netFunAux D q Θ (0 : Fin (D + 2)) = fun x => x := by
    intro D q Θ
    simp only [netFunAux, Fin.induction_zero]
  have hstep : ∀ (D : ℕ) (q : ℕ → ℕ) (Θ : Representation D q) (i : Fin (D + 1)),
      netFunAux D q Θ i.succ = fun x =>
        (let y : Fin (q (i.val + 1)) → ℝ := affineMap (Θ.W i) (Θ.b i) (netFunAux D q Θ i.castSucc x)
         if i.val + 1 = D + 1 then y else reluVec y) := by
    intro D q Θ i
    simp only [netFunAux, Fin.induction_succ]
  have hstep_relu : ∀ (D : ℕ) (q : ℕ → ℕ) (Θ : Representation D q) (i : Fin (D + 1)),
      i.val + 1 ≠ D + 1 →
      netFunAux D q Θ i.succ = fun x =>
        reluVec (affineMap (Θ.W i) (Θ.b i) (netFunAux D q Θ i.castSucc x)) := by
    intro D q Θ i h
    simp only [hstep, if_neg h]
  have hstep_last : ∀ (D : ℕ) (q : ℕ → ℕ) (Θ : Representation D q) (i : Fin (D + 1)),
      i.val + 1 = D + 1 →
      netFunAux D q Θ i.succ = fun x =>
        affineMap (Θ.W i) (Θ.b i) (netFunAux D q Θ i.castSucc x) := by
    intro D q Θ i h
    simp only [hstep, if_pos h]
  let hcastEquiv : ∀ {a b : ℕ} (h : a = b), Fin a ≃ Fin b := fun h =>
    { toFun := Fin.cast h
      invFun := Fin.cast h.symm
      left_inv := fun i => Fin.ext rfl
      right_inv := fun i => Fin.ext rfl }
  have hcastEquiv_coe : ∀ {a b : ℕ} (h : a = b) (i : Fin a),
      hcastEquiv h i = Fin.cast h i := fun h i => rfl
  have haff : ∀ {r t r' t' : ℕ} (W : Matrix (Fin r) (Fin t) ℝ) (b : Fin r → ℝ)
      (e : Fin r' → Fin r) (f : Fin t' ≃ Fin t) (v : Fin t' → ℝ) (v' : Fin t → ℝ),
      (∀ j, v j = v' (f j)) →
      affineMap (W.submatrix e (⇑f)) (fun i => b (e i)) v
        = fun i' => affineMap W b v' (e i') := by
    intro r t r' t' W b e f v v' hv
    have hveq : v ∘ ⇑(f.symm) = v' := by
      funext j
      rw [Function.comp_apply, hv (f.symm j), Equiv.apply_symm_apply]
    funext i
    simp only [affineMap, Matrix.submatrix_mulVec_equiv, hveq, Function.comp_apply]
  have hrelu : ∀ {t t' : ℕ} (h : t' = t) (g : Fin t → ℝ),
      reluVec (fun j => g (Fin.cast h j)) = fun i => reluVec g (Fin.cast h i) :=
    fun h g => rfl
  let T : Matrix (Fin (p2 (0 + 1))) (Fin (p1 (D1 + 1))) ℝ :=
    (Theta2.W ⟨0, by omega⟩).submatrix id (Fin.cast hcomp)
  let Wm : (ℓ : Fin (D1 + D2 + 1)) → Matrix (Fin (p (ℓ.val + 1))) (Fin (p ℓ.val)) ℝ :=
    fun ℓ =>
      if hA : ℓ.val < D1 then
        (Theta1.W ⟨ℓ.val, by omega⟩).submatrix
          (Fin.cast (hp_le (ℓ.val + 1) (by omega))) (Fin.cast (hp_le ℓ.val (by omega)))
      else if hB : ℓ.val = D1 then
        (T * Theta1.W ⟨D1, by omega⟩).submatrix
          (Fin.cast (by
            rw [hp_gt (ℓ.val + 1) (by omega)]
            congr 1
            omega))
          (Fin.cast (by
            rw [hB]
            exact hp_le D1 (by omega)))
      else
        (Theta2.W ⟨ℓ.val - (D1 + 1) + 1, by omega⟩).submatrix
          (Fin.cast (by
            rw [hp_gt (ℓ.val + 1) (by omega)]
            congr 1
            show ℓ.val + 1 - D1 = ℓ.val - (D1 + 1) + 1 + 1
            omega))
          (Fin.cast (by
            rw [hp_gt ℓ.val (by omega)]
            congr 1
            show ℓ.val - D1 = ℓ.val - (D1 + 1) + 1
            omega))
  let bm : (ℓ : Fin (D1 + D2 + 1)) → Fin (p (ℓ.val + 1)) → ℝ :=
    fun ℓ =>
      if hA : ℓ.val < D1 then
        fun i => Theta1.b ⟨ℓ.val, by omega⟩ (Fin.cast (hp_le (ℓ.val + 1) (by omega)) i)
      else if hB : ℓ.val = D1 then
        fun i => (T.mulVec (Theta1.b ⟨D1, by omega⟩) + Theta2.b ⟨0, by omega⟩)
          (Fin.cast (by
            rw [hp_gt (ℓ.val + 1) (by omega)]
            congr 1
            omega) i)
      else
        fun i => Theta2.b ⟨ℓ.val - (D1 + 1) + 1, by omega⟩
          (Fin.cast (by
            rw [hp_gt (ℓ.val + 1) (by omega)]
            congr 1
            show ℓ.val + 1 - D1 = ℓ.val - (D1 + 1) + 1 + 1
            omega) i)
  let Theta : Representation (D1 + D2) p := { W := Wm, b := bm }
  have hWlow : ∀ (ℓ : Fin (D1 + D2 + 1)) (h : ℓ.val < D1),
      Wm ℓ = (Theta1.W ⟨ℓ.val, by omega⟩).submatrix
        (Fin.cast (hp_le (ℓ.val + 1) (by omega))) (Fin.cast (hp_le ℓ.val (by omega))) := by
    intro ℓ h
    simp only [Wm]
    rw [dif_pos h]
  have hblow : ∀ (ℓ : Fin (D1 + D2 + 1)) (h : ℓ.val < D1),
      bm ℓ = fun i => Theta1.b ⟨ℓ.val, by omega⟩
        (Fin.cast (hp_le (ℓ.val + 1) (by omega)) i) := by
    intro ℓ h
    simp only [bm]
    rw [dif_pos h]
  have hWmid : ∀ (ℓ : Fin (D1 + D2 + 1)) (h : ℓ.val = D1),
      Wm ℓ = (T * Theta1.W ⟨D1, by omega⟩).submatrix
        (Fin.cast (by
          rw [hp_gt (ℓ.val + 1) (by omega)]
          congr 1
          omega))
        (Fin.cast (by
          rw [h]
          exact hp_le D1 (by omega))) := by
    intro ℓ h
    simp only [Wm]
    simp only [Wm, dif_neg (show ¬ (ℓ.val < D1) by omega)]
    rw [dif_pos h]
  have hBmid : ∀ (ℓ : Fin (D1 + D2 + 1)) (h : ℓ.val = D1),
      bm ℓ = fun i => (T.mulVec (Theta1.b ⟨D1, by omega⟩) + Theta2.b ⟨0, by omega⟩)
        (Fin.cast (by
          rw [hp_gt (ℓ.val + 1) (by omega)]
          congr 1
          omega) i) := by
    intro ℓ h
    simp only [bm, dif_neg (show ¬ (ℓ.val < D1) by omega)]
    rw [dif_pos h]
  have hWhigh : ∀ (ℓ : Fin (D1 + D2 + 1)) (h1 : ¬ ℓ.val < D1) (h2 : ¬ ℓ.val = D1),
      Wm ℓ = (Theta2.W ⟨ℓ.val - (D1 + 1) + 1, by omega⟩).submatrix
        (Fin.cast (by
          rw [hp_gt (ℓ.val + 1) (by omega)]
          congr 1
          show ℓ.val + 1 - D1 = ℓ.val - (D1 + 1) + 1 + 1
          omega))
        (Fin.cast (by
          rw [hp_gt ℓ.val (by omega)]
          congr 1
          show ℓ.val - D1 = ℓ.val - (D1 + 1) + 1
          omega)) := by
    intro ℓ h1 h2
    simp only [Wm, dif_neg h1]
    rw [dif_neg h2]
  have hBhigh : ∀ (ℓ : Fin (D1 + D2 + 1)) (h1 : ¬ ℓ.val < D1) (h2 : ¬ ℓ.val = D1),
      bm ℓ = fun i => Theta2.b ⟨ℓ.val - (D1 + 1) + 1, by omega⟩
        (Fin.cast (by
          rw [hp_gt (ℓ.val + 1) (by omega)]
          congr 1
          show ℓ.val + 1 - D1 = ℓ.val - (D1 + 1) + 1 + 1
          omega) i) := by
    intro ℓ h1 h2
    simp only [bm, dif_neg h1]
    rw [dif_neg h2]
  have hWm_eq : ∀ ℓ : Fin (D1 + D2 + 1), Theta.W ℓ = Wm ℓ := fun ℓ => rfl
  have hbm_eq : ∀ ℓ : Fin (D1 + D2 + 1), Theta.b ℓ = bm ℓ := fun ℓ => rfl
  refine ⟨p, Theta, hp0, hpD, hwidth, ?_, ?_⟩
  · intro x
    set xin : Fin (p1 0) → ℝ := fun i => x (Fin.cast hp0.symm i) with hxin
    have hP1 : ∀ (n : ℕ) (hn : n ≤ D1),
        netFunAux (D1 + D2) p Theta (⟨n, by omega⟩ : Fin (D1 + D2 + 2)) x
          = fun i => netFunAux D1 p1 Theta1 (⟨n, by omega⟩ : Fin (D1 + 2)) xin
              (Fin.cast (hp_le n hn) i) := by
      intro n
      induction n with
      | zero =>
        intro hn
        have hL : netFunAux (D1 + D2) p Theta (⟨0, by omega⟩ : Fin (D1 + D2 + 2)) = fun y => y := by
          simpa using hbase (D1 + D2) p Theta
        have hR : netFunAux D1 p1 Theta1 (⟨0, by omega⟩ : Fin (D1 + 2)) = fun y => y := by
          simpa using hbase D1 p1 Theta1
        rw [hL, hR]
        funext i
        simp only [hxin]
        have hidx : (Fin.cast hp0.symm (Fin.cast (hp_le 0 hn) i) : Fin (p 0)) = i := Fin.ext rfl
        rw [hidx]
      | succ m ih =>
        intro hn
        have hm1 : m < D1 := by omega
        have hm : m ≤ D1 := by omega
        have ihm := ih hm
        have ihm' : netFunAux (D1 + D2) p Theta ((⟨m, by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x
            = fun i => netFunAux D1 p1 Theta1 ((⟨m, by omega⟩ : Fin (D1 + 1)).castSucc) xin
                (Fin.cast (hp_le m hm) i) := ihm
        have hfun : (⇑(hcastEquiv (hp_le m hm)) : Fin (p m) → Fin (p1 m))
            = Fin.cast (hp_le m hm) := funext fun i => hcastEquiv_coe (hp_le m hm) i
        show netFunAux (D1 + D2) p Theta ((⟨m, by omega⟩ : Fin (D1 + D2 + 1)).succ) x
          = fun i => netFunAux D1 p1 Theta1 ((⟨m, by omega⟩ : Fin (D1 + 1)).succ) xin
              (Fin.cast (hp_le (m + 1) hn) i)
        rw [hstep_relu (D := D1 + D2) (q := p) (Θ := Theta) (i := ⟨m, by omega⟩) (by
          show m + 1 ≠ D1 + D2 + 1
          omega)]
        rw [hstep_relu (D := D1) (q := p1) (Θ := Theta1) (i := ⟨m, by omega⟩) (by
          show m + 1 ≠ D1 + 1
          omega)]
        simp only []
        rw [ihm', hWm_eq, hbm_eq]
        rw [hWlow ⟨m, by omega⟩ hm1, hblow ⟨m, by omega⟩ hm1]
        rw [← hfun]
        rw [haff (W := Theta1.W ⟨m, by omega⟩) (b := Theta1.b ⟨m, by omega⟩)
          (e := Fin.cast (hp_le (m + 1) (by omega)))
          (f := hcastEquiv (hp_le m hm))
          (v := fun i => netFunAux D1 p1 Theta1 ((⟨m, by omega⟩ : Fin (D1 + 1)).castSucc) xin
            ((hcastEquiv (hp_le m hm)) i))
          (v' := netFunAux D1 p1 Theta1 ((⟨m, by omega⟩ : Fin (D1 + 1)).castSucc) xin)
          (by intro j; rfl)]
        rw [hrelu]
    have hWcast : ∀ {D : ℕ} {q : ℕ → ℕ} (Θ : Representation D q) (u v : Fin (D + 1)),
        u = v → ∀ (e1 : q (u.val + 1) = q (v.val + 1)) (e2 : q u.val = q v.val),
        Θ.W u = (Θ.W v).submatrix (Fin.cast e1) (Fin.cast e2) := by
      intro D q Θ u v huv e1 e2
      cases huv
      ext i j
      rfl
    have hbcast : ∀ {D : ℕ} {q : ℕ → ℕ} (Θ : Representation D q) (u v : Fin (D + 1)),
        u = v → ∀ (e1 : q (u.val + 1) = q (v.val + 1)),
        Θ.b u = fun i => Θ.b v (Fin.cast e1 i) := by
      intro D q Θ u v huv e1
      cases huv
      funext i
      rfl
    let Y1 : Fin (p1 (D1 + 1)) → ℝ := netFun Theta1 xin
    let Y2in : Fin (p2 0) → ℝ := fun j => Y1 ((hcastEquiv hcomp).symm j)
    have hmul_aff : ∀ {r q n : ℕ} (A : Matrix (Fin r) (Fin q) ℝ) (B : Matrix (Fin q) (Fin n) ℝ)
        (c : Fin r → ℝ) (d : Fin q → ℝ) (y : Fin n → ℝ),
        affineMap (A * B) (A.mulVec d + c) y = affineMap A c (affineMap B d y) := by
      intro r q n A B c d y
      funext i
      show (A * B).mulVec y i + (A.mulVec d + c) i = A.mulVec (B.mulVec y + d) i + c i
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_add]
      simp only [Pi.add_apply]
      ring
    have hpc : ∀ i : ℕ, p (D1 + 1 + i) = p2 (i + 1) := by
      intro i
      rw [hp_gt (D1 + 1 + i) (by omega)]
      congr 1
      omega
    let Z1 : Fin (p1 D1) → ℝ :=
      netFunAux D1 p1 Theta1 ((⟨D1, by omega⟩ : Fin (D1 + 1)).castSucc) xin
    have hP1D : netFunAux (D1 + D2) p Theta ((⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x
        = fun i => Z1 (Fin.cast (hp_le D1 (by omega)) i) := hP1 D1 (by omega)
    have hY1 : Y1 = affineMap (Theta1.W ⟨D1, by omega⟩) (Theta1.b ⟨D1, by omega⟩) Z1 := by
      have h := hstep_last (D := D1) (q := p1) (Θ := Theta1) (i := ⟨D1, by omega⟩) (by
        show D1 + 1 = D1 + 1
        omega)
      have h2 := congrFun h xin
      show netFunAux D1 p1 Theta1 ((⟨D1, by omega⟩ : Fin (D1 + 1)).succ) xin
        = affineMap (Theta1.W ⟨D1, by omega⟩) (Theta1.b ⟨D1, by omega⟩) Z1
      rw [h2]
    have hb0 : netFunAux D2 p2 Theta2 ((⟨0, by omega⟩ : Fin (D2 + 1)).castSucc) Y2in = Y2in := by
      have h0 : netFunAux D2 p2 Theta2 (0 : Fin (D2 + 2)) Y2in = Y2in := by
        rw [hbase]
      exact h0
    have hy2 : ∀ j, Y1 j = Y2in ((hcastEquiv hcomp) j) := by
      intro j
      show Y1 j = Y1 ((hcastEquiv hcomp).symm ((hcastEquiv hcomp) j))
      rw [Equiv.symm_apply_apply]
    have hT : affineMap T (Theta2.b ⟨0, by omega⟩) Y1
        = affineMap (Theta2.W ⟨0, by omega⟩) (Theta2.b ⟨0, by omega⟩) Y2in := by
      show affineMap ((Theta2.W ⟨0, by omega⟩).submatrix id ⇑(hcastEquiv hcomp))
          (fun i => Theta2.b ⟨0, by omega⟩ (id i)) Y1
        = fun i' => affineMap (Theta2.W ⟨0, by omega⟩) (Theta2.b ⟨0, by omega⟩) Y2in (id i')
      exact haff (W := Theta2.W ⟨0, by omega⟩) (b := Theta2.b ⟨0, by omega⟩) (e := id)
        (f := hcastEquiv hcomp) (v := Y1) (v' := Y2in) hy2
    have hkey2 : affineMap
          ((T * Theta1.W ⟨D1, by omega⟩).submatrix (Fin.cast (hpc 0))
            ⇑(hcastEquiv (hp_le D1 (by omega))))
          (fun i => (T.mulVec (Theta1.b ⟨D1, by omega⟩) + Theta2.b ⟨0, by omega⟩)
            (Fin.cast (hpc 0) i))
          (fun j => Z1 ((hcastEquiv (hp_le D1 (by omega))) j))
        = fun i => affineMap (Theta2.W ⟨0, by omega⟩) (Theta2.b ⟨0, by omega⟩) Y2in
            (Fin.cast (hpc 0) i) := by
      rw [haff (W := T * Theta1.W ⟨D1, by omega⟩)
        (b := T.mulVec (Theta1.b ⟨D1, by omega⟩) + Theta2.b ⟨0, by omega⟩)
        (e := Fin.cast (hpc 0))
        (f := hcastEquiv (hp_le D1 (by omega)))
        (v := fun j => Z1 ((hcastEquiv (hp_le D1 (by omega))) j))
        (v' := Z1)
        (by intro j; rfl)]
      funext i
      rw [hmul_aff, ← hY1, hT]
    have hpk : ∀ k : ℕ, 1 ≤ k → p (D1 + k) = p2 k := by
      intro k hk
      rw [hp_gt (D1 + k) (by omega)]
      congr 1
      omega
    have hP2 : ∀ (i : ℕ) (hi : i ≤ D2),
        netFunAux (D1 + D2) p Theta (⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 2)) x
          = fun j => netFunAux D2 p2 Theta2 (⟨i + 1, by omega⟩ : Fin (D2 + 2)) Y2in
              (Fin.cast (hpk (i + 1) (by omega)) j) := by
      intro i
      induction i with
      | zero =>
        intro _
        have hcore0 : affineMap (Theta.W ⟨D1, by omega⟩) (Theta.b ⟨D1, by omega⟩)
              (netFunAux (D1 + D2) p Theta ((⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x)
            = fun k => affineMap (Theta2.W (⟨0, by omega⟩ : Fin (D2 + 1)))
                (Theta2.b ⟨0, by omega⟩) Y2in (Fin.cast (hpc 0) k) := by
          rw [hWm_eq, hbm_eq, hWmid ⟨D1, by omega⟩ rfl, hBmid ⟨D1, by omega⟩ rfl, hP1D]
          exact hkey2
        by_cases hD2 : D2 = 0
        · have hS1 : netFunAux (D1 + D2) p Theta (⟨D1 + (0 + 1), by omega⟩ : Fin (D1 + D2 + 2)) x
              = affineMap (Theta.W ⟨D1, by omega⟩) (Theta.b ⟨D1, by omega⟩)
                  (netFunAux (D1 + D2) p Theta ((⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x) := by
            have h := congrFun (hstep_last (D := D1 + D2) (q := p) (Θ := Theta)
              (i := ⟨D1, by omega⟩) (by
                show D1 + 1 = D1 + D2 + 1
                omega)) x
            exact h
          have hS2 : netFunAux D2 p2 Theta2 (⟨0 + 1, by omega⟩ : Fin (D2 + 2)) Y2in
              = affineMap (Theta2.W (⟨0, by omega⟩ : Fin (D2 + 1))) (Theta2.b ⟨0, by omega⟩) Y2in := by
            have h2 := congrFun (hstep_last (D := D2) (q := p2) (Θ := Theta2)
              (i := ⟨0, by omega⟩) (by
                show 0 + 1 = D2 + 1
                omega)) Y2in
            simpa [hb0] using h2
          rw [hS1, hS2, hcore0]
        · have hS1 : netFunAux (D1 + D2) p Theta (⟨D1 + (0 + 1), by omega⟩ : Fin (D1 + D2 + 2)) x
              = reluVec (affineMap (Theta.W ⟨D1, by omega⟩) (Theta.b ⟨D1, by omega⟩)
                  (netFunAux (D1 + D2) p Theta ((⟨D1, by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x)) := by
            have h := congrFun (hstep_relu (D := D1 + D2) (q := p) (Θ := Theta)
              (i := ⟨D1, by omega⟩) (by
                show D1 + 1 ≠ D1 + D2 + 1
                omega)) x
            exact h
          have hS2 : netFunAux D2 p2 Theta2 (⟨0 + 1, by omega⟩ : Fin (D2 + 2)) Y2in
              = reluVec (affineMap (Theta2.W (⟨0, by omega⟩ : Fin (D2 + 1)))
                  (Theta2.b ⟨0, by omega⟩) Y2in) := by
            have h2 := congrFun (hstep_relu (D := D2) (q := p2) (Θ := Theta2)
              (i := ⟨0, by omega⟩) (by
                show 0 + 1 ≠ D2 + 1
                omega)) Y2in
            simpa [hb0] using h2
          rw [hS1, hS2, hcore0, hrelu]
      | succ i ih =>
        intro hi
        have hi' : i ≤ D2 := by omega
        have ih' := ih hi'
        have hcolH : ∀ (ℓ : Fin (D1 + D2 + 1)), ¬ ℓ.val < D1 → ¬ ℓ.val = D1 →
            p ℓ.val = p2 (ℓ.val - (D1 + 1) + 1) := by
          intro ℓ h1 h2
          rw [hp_gt ℓ.val (by omega)]
          congr 1
          show ℓ.val - D1 = ℓ.val - (D1 + 1) + 1
          omega
        have hrowH : ∀ (ℓ : Fin (D1 + D2 + 1)), ¬ ℓ.val < D1 → ¬ ℓ.val = D1 →
            p (ℓ.val + 1) = p2 (ℓ.val - (D1 + 1) + 1 + 1) := by
          intro ℓ h1 h2
          rw [hp_gt (ℓ.val + 1) (by omega)]
          congr 1
          show ℓ.val + 1 - D1 = ℓ.val - (D1 + 1) + 1 + 1
          omega
        have hWhigh' : ∀ (ℓ : Fin (D1 + D2 + 1)) (h1 : ¬ ℓ.val < D1) (h2 : ¬ ℓ.val = D1),
            Wm ℓ = (Theta2.W ⟨ℓ.val - (D1 + 1) + 1, by omega⟩).submatrix
              (Fin.cast (hrowH ℓ h1 h2)) (Fin.cast (hcolH ℓ h1 h2)) :=
          fun ℓ h1 h2 => hWhigh ℓ h1 h2
        have hBhigh' : ∀ (ℓ : Fin (D1 + D2 + 1)) (h1 : ¬ ℓ.val < D1) (h2 : ¬ ℓ.val = D1),
            bm ℓ = fun i => Theta2.b ⟨ℓ.val - (D1 + 1) + 1, by omega⟩
              (Fin.cast (hrowH ℓ h1 h2) i) :=
          fun ℓ h1 h2 => hBhigh ℓ h1 h2
        have hWhigh2 : ∀ (j : ℕ) (hj : j + 1 ≤ D2),
            Wm (⟨D1 + (j + 1), by omega⟩ : Fin (D1 + D2 + 1))
              = (Theta2.W (⟨j + 1, by omega⟩ : Fin (D2 + 1))).submatrix
                  (Fin.cast (hpk (j + 1 + 1) (by omega))) (Fin.cast (hpk (j + 1) (by omega))) := by
          intro j hj
          rw [hWhigh' ⟨D1 + (j + 1), by omega⟩
              (by show ¬ D1 + (j + 1) < D1; omega)
              (by show ¬ D1 + (j + 1) = D1; omega),
            hWcast Theta2 ⟨(D1 + (j + 1)) - (D1 + 1) + 1, by omega⟩ ⟨j + 1, by omega⟩
              (by apply Fin.ext
                  show (D1 + (j + 1)) - (D1 + 1) + 1 = j + 1
                  omega)
              (by congr 1
                  show (D1 + (j + 1)) - (D1 + 1) + 1 + 1 = (j + 1) + 1
                  omega)
              (by congr 1
                  show (D1 + (j + 1)) - (D1 + 1) + 1 = j + 1
                  omega)]
          rw [Matrix.submatrix_submatrix]
          rfl
        have hBhigh2 : ∀ (j : ℕ) (hj : j + 1 ≤ D2),
            bm (⟨D1 + (j + 1), by omega⟩ : Fin (D1 + D2 + 1))
              = fun t => Theta2.b (⟨j + 1, by omega⟩ : Fin (D2 + 1))
                  (Fin.cast (hpk (j + 1 + 1) (by omega)) t) := by
          intro j hj
          rw [hBhigh' ⟨D1 + (j + 1), by omega⟩
              (by show ¬ D1 + (j + 1) < D1; omega)
              (by show ¬ D1 + (j + 1) = D1; omega),
            hbcast Theta2 ⟨(D1 + (j + 1)) - (D1 + 1) + 1, by omega⟩ ⟨j + 1, by omega⟩
              (by apply Fin.ext
                  show (D1 + (j + 1)) - (D1 + 1) + 1 = j + 1
                  omega)
              (by congr 1
                  show (D1 + (j + 1)) - (D1 + 1) + 1 + 1 = (j + 1) + 1
                  omega)]
          rfl
        have ih'' : netFunAux (D1 + D2) p Theta
              ((⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x
            = fun j => netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).castSucc) Y2in
                (Fin.cast (hpk (i + 1) (by omega)) j) := ih'
        have hfuncoe : (⇑(hcastEquiv (hpk (i + 1) (by omega))) :
              Fin (p (D1 + (i + 1))) → Fin (p2 (i + 1)))
            = Fin.cast (hpk (i + 1) (by omega)) :=
          funext fun j => hcastEquiv_coe (hpk (i + 1) (by omega)) j
        have hcore : affineMap (Theta.W ⟨D1 + (i + 1), by omega⟩) (Theta.b ⟨D1 + (i + 1), by omega⟩)
              (netFunAux (D1 + D2) p Theta ((⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x)
            = fun k => affineMap (Theta2.W (⟨i + 1, by omega⟩ : Fin (D2 + 1)))
                (Theta2.b ⟨i + 1, by omega⟩)
                (netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).castSucc) Y2in)
                (Fin.cast (hpk (i + 1 + 1) (by omega)) k) := by
          rw [ih'', hWm_eq, hbm_eq, hWhigh2 i hi, hBhigh2 i hi, ← hfuncoe]
          rw [haff (W := Theta2.W (⟨i + 1, by omega⟩ : Fin (D2 + 1)))
            (b := Theta2.b ⟨i + 1, by omega⟩)
            (e := Fin.cast (hpk (i + 1 + 1) (by omega)))
            (f := hcastEquiv (hpk (i + 1) (by omega)))
            (v := fun j => netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).castSucc) Y2in
              ((hcastEquiv (hpk (i + 1) (by omega))) j))
            (v' := netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).castSucc) Y2in)
            (by intro j; rfl)]
        show netFunAux (D1 + D2) p Theta ((⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 1)).succ) x
          = fun j => netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).succ) Y2in
              (Fin.cast (hpk (i + 1 + 1) (by omega)) j)
        by_cases hDj : i + 1 = D2
        · have hS1 : netFunAux (D1 + D2) p Theta ((⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 1)).succ) x
              = affineMap (Theta.W ⟨D1 + (i + 1), by omega⟩) (Theta.b ⟨D1 + (i + 1), by omega⟩)
                  (netFunAux (D1 + D2) p Theta ((⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x) :=
            congrFun (hstep_last (D := D1 + D2) (q := p) (Θ := Theta)
              (i := ⟨D1 + (i + 1), by omega⟩) (by
                show (D1 + (i + 1)) + 1 = D1 + D2 + 1
                omega)) x
          have hS2 : netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).succ) Y2in
              = affineMap (Theta2.W (⟨i + 1, by omega⟩ : Fin (D2 + 1))) (Theta2.b ⟨i + 1, by omega⟩)
                  (netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).castSucc) Y2in) :=
            congrFun (hstep_last (D := D2) (q := p2) (Θ := Theta2)
              (i := ⟨i + 1, by omega⟩) (by
                show (i + 1) + 1 = D2 + 1
                omega)) Y2in
          rw [hS1, hS2, hcore]
        · have hS1 : netFunAux (D1 + D2) p Theta ((⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 1)).succ) x
              = reluVec (affineMap (Theta.W ⟨D1 + (i + 1), by omega⟩) (Theta.b ⟨D1 + (i + 1), by omega⟩)
                  (netFunAux (D1 + D2) p Theta ((⟨D1 + (i + 1), by omega⟩ : Fin (D1 + D2 + 1)).castSucc) x)) :=
            congrFun (hstep_relu (D := D1 + D2) (q := p) (Θ := Theta)
              (i := ⟨D1 + (i + 1), by omega⟩) (by
                show (D1 + (i + 1)) + 1 ≠ D1 + D2 + 1
                omega)) x
          have hS2 : netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).succ) Y2in
              = reluVec (affineMap (Theta2.W (⟨i + 1, by omega⟩ : Fin (D2 + 1))) (Theta2.b ⟨i + 1, by omega⟩)
                  (netFunAux D2 p2 Theta2 ((⟨i + 1, by omega⟩ : Fin (D2 + 1)).castSucc) Y2in)) :=
            congrFun (hstep_relu (D := D2) (q := p2) (Θ := Theta2)
              (i := ⟨i + 1, by omega⟩) (by
                show (i + 1) + 1 ≠ D2 + 1
                omega)) Y2in
          rw [hS1, hS2, hcore]
          funext j
          rfl
    show netFunAux (D1 + D2) p Theta (⟨D1 + (D2 + 1), by omega⟩ : Fin (D1 + D2 + 2)) x
      = fun k => netFunAux D2 p2 Theta2 (⟨D2 + 1, by omega⟩ : Fin (D2 + 2)) Y2in (Fin.cast hpD k)
    exact hP2 D2 (le_refl D2)
  · exact statopia_math_node_3640043157_bc389f08 D1 D2 p1 p2 Theta1 Theta2 hcomp p Theta
      hp_le hp_gt
      (fun l hl => by rw [hWm_eq l]; exact hWlow l hl)
      (fun l hl => by rw [hbm_eq l]; exact hblow l hl)
      (fun l hl => by rw [hWm_eq l]; exact hWmid l hl)
      (fun l hl => by rw [hbm_eq l]; exact hBmid l hl)
      (fun l h1 h2 => by rw [hWm_eq l]; exact hWhigh l h1 h2)
      (fun l h1 h2 => by rw [hbm_eq l]; exact hBhigh l h1 h2)
  /- @proof-region region.target-node.session.56c1eef2364c3286 end -/

end Statlib.Imported

