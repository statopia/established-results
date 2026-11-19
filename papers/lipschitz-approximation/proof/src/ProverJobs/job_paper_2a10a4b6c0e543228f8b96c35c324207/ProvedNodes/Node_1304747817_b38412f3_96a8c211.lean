import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_170812743_d2fc8c78_80be1b5f
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported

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
theorem statopia_math_node_1304747817_b38412f3 : ∀ (l : ℕ) (a : Fin (2 ^ l)),
    ∃ (D : ℕ) (p : ℕ → ℕ) (Theta : SSNP.Representation D p)
      (h0 : p 0 = 1) (hout : p (D + 1) = 1),
      D = l + 2 ∧
      (∀ m : ℕ, m ≤ D + 1 → p m ≤ 3) ∧
      SSNP.width D p ≤ 3 ∧
      (∀ j : Fin (D + 1), SSNP.ssnp Theta j ≤ 2) ∧
      SSNP.rho Theta ≤ 2 ^ (D + 1) ∧
      SSNP.rho Theta ≤ 2 ^ (l + 3) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        SSNP.netFun Theta (fun _ : Fin (p 0) => t) (Fin.cast hout.symm 0) =
          max (1 - |(2 : ℝ) ^ (l + 1) * t - ((2 : ℝ) * ((a : ℕ) : ℝ) + 1)|) 0) := by
  /- @proof-region region.target-node.session.8044ee7f45a99c7e begin -/
  intro l a
  let D : ℕ := l + 2
  let p : ℕ → ℕ := fun m => if m = l + 2 then 3 else 1
  let Theta : SSNP.Representation D p :=
    ⟨fun j i k =>
       if (j : ℕ) = l + 2 then
         (if (k : ℕ) = 0 then 1 else if (k : ℕ) = 1 then -(Real.sqrt 2) else 1)
       else if (j : ℕ) = l + 1 then
         (if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then Real.sqrt 2 else 1)
       else (if (k : ℕ) = 0 then 2 else 0),
     fun j i =>
       if (j : ℕ) = l + 1 then
         (if (i : ℕ) = 0 then -(2 * ((a : ℕ) : ℝ))
          else if (i : ℕ) = 1 then -(Real.sqrt 2 * (2 * ((a : ℕ) : ℝ) + 1))
          else -((2 * ((a : ℕ) : ℝ)) + 2))
       else 0⟩
  have h0 : p 0 = 1 := by
    simp only [p]
    rw [if_neg (by omega)]
  have hout : p (D + 1) = 1 := by
    simp only [p, D]
    rw [if_neg (by omega)]
  have hp3 : ∀ m : ℕ, m ≤ D + 1 → p m ≤ 3 := by
    intro m _
    simp only [p]
    split_ifs <;> norm_num
  have hwidth : SSNP.width D p ≤ 3 := by
    show (Finset.range (D + 2)).sup p ≤ 3
    exact Finset.sup_le (fun m hm => hp3 m (by
      rw [Finset.mem_range] at hm
      omega))
  have hssnp_nn : ∀ j : Fin (D + 1), 0 ≤ SSNP.ssnp Theta j := by
    intro j
    unfold SSNP.ssnp
    refine Real.sSup_nonneg ?_
    rintro v ⟨I, hI, J, hJ, rfl⟩
    exact norm_nonneg _
  have hinj_ode : ∀ {k m : ℕ} (e : Fin k ↪o Fin m), Function.Injective ⇑e := by
    intro k m e a b hab
    exact le_antisymm ((e.le_iff_le).1 (le_of_eq hab)) ((e.le_iff_le).1 (le_of_eq hab.symm))
  have hsub : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ),
      (∑ i : Fin m, ∑ k : Fin n, (A i k) ^ 2) ≤ 4 →
      ∀ (m' n' : ℕ) (f : Fin m' → Fin m) (g : Fin n' → Fin n),
        Function.Injective f → Function.Injective g →
        Statlib.HighDim.MatrixAnalysis.opNorm (A.submatrix f g) ≤ 2 := by
    intro m n A hA m' n' f g hf hg
    exact statopia_math_node_170812743_d2fc8c78 m n m' n' A hA f g hf hg
  have sum_cast : ∀ {m n:ℕ} (h:m=n) (f:Fin m→ℝ),
      (∑ i,f i) = ∑ i:Fin n,f (Fin.cast h.symm i) := by
    intro m n h f
    subst h
    rfl
  have hFrob : ∀ j : Fin (D + 1),
      (∑ i : Fin (p ((j : ℕ) + 1)), ∑ k : Fin (p (j : ℕ)), ((Theta.W j) i k) ^ 2) ≤ 4 := by
    intro j
    by_cases hj : (j:ℕ)=l+2
    · have hr : p ((j:ℕ)+1)=1 := by simp [p,hj]
      have hc : p (j:ℕ)=3 := by simp [p,hj]
      rw [sum_cast hr]
      simp_rw [sum_cast hc]
      norm_num [Theta,hj,Fin.sum_univ_succ]
    · by_cases hj1 : (j:ℕ)=l+1
      · have hr : p ((j:ℕ)+1)=3 := by simp [p,hj1]
        have hc : p (j:ℕ)=1 := by simp [p,hj1]
        rw [sum_cast hr]
        simp_rw [sum_cast hc]
        norm_num [Theta,hj,hj1,Fin.sum_univ_succ]
      · have hjout : (j:ℕ)+1 ≠ l+2 := by omega
        norm_num [Theta,p,D,hj,hj1,hjout,Fin.sum_univ_succ]
  have hssnp_goal : ∀ j : Fin (D + 1), SSNP.ssnp Theta j ≤ 2 := by
    intro j
    unfold SSNP.ssnp
    refine Real.sSup_le ?_ (by norm_num)
    rintro v ⟨I, hI, J, hJ, rfl⟩
    exact hsub _ _ (Theta.W j) (hFrob j) _ _ _ _ (hinj_ode _) (hinj_ode _)
  have hrho1 : SSNP.rho Theta ≤ 2 ^ (D + 1) := by
    show (∏ j : Fin (D + 1), SSNP.ssnp Theta j) ≤ 2 ^ (D + 1)
    have h2 : (∏ _j : Fin (D + 1), (2 : ℝ)) = 2 ^ (D + 1) := by simp
    rw [← h2]
    exact Finset.prod_le_prod (fun i _ => hssnp_nn i) (fun i _ => hssnp_goal i)
  have hrho2 : SSNP.rho Theta ≤ 2 ^ (l + 3) := by
    have hD : D + 1 = l + 3 := by simp [D]
    rwa [hD] at hrho1
  refine ⟨D, p, Theta, h0, hout, ?_⟩
  refine ⟨rfl, hp3, hwidth, hssnp_goal, hrho1, hrho2, ?_⟩
  intro t ht ht1
  have hstep : ∀ (n : ℕ) (hn : n < D+1) (u : Fin (p 0) → ℝ) (i : Fin (p (n+1))),
      SSNP.netFunAux D p Theta ⟨n+1,by omega⟩ u i =
        if n+1=D+1 then
          SSNP.affineMap (Theta.W ⟨n,hn⟩) (Theta.b ⟨n,hn⟩)
            (SSNP.netFunAux D p Theta ⟨n,by omega⟩ u) i
        else max (SSNP.affineMap (Theta.W ⟨n,hn⟩) (Theta.b ⟨n,hn⟩)
            (SSNP.netFunAux D p Theta ⟨n,by omega⟩ u) i) 0 := by
    intro n hn u i
    change ((if n+1=D+1 then
      SSNP.affineMap (Theta.W ⟨n,hn⟩) (Theta.b ⟨n,hn⟩) (SSNP.netFunAux D p Theta ⟨n,by omega⟩ u)
      else SSNP.reluVec (SSNP.affineMap (Theta.W ⟨n,hn⟩) (Theta.b ⟨n,hn⟩) (SSNP.netFunAux D p Theta ⟨n,by omega⟩ u))) i) = _
    split_ifs <;> rfl
  have hscale : ∀ (n : ℕ) (hn : n ≤ l+1) (i : Fin (p n)),
      SSNP.netFunAux D p Theta ⟨n,by dsimp [D]; omega⟩ (fun _=>t) i = (2:ℝ)^n*t := by
    intro n
    induction n with
    | zero => intro hn i; simp [SSNP.netFunAux]
    | succ n ih =>
      intro hn i
      rw [hstep n (by dsimp [D]; omega)]
      rw [if_neg (by dsimp [D]; omega)]
      have hn0 : n ≠ l+2 := by omega
      have hn1 : n ≠ l+1 := by omega
      have hp : p n=1 := by simp [p,hn0]
      have hm : SSNP.affineMap (Theta.W ⟨n,by dsimp [D]; omega⟩)
          (Theta.b ⟨n,by dsimp [D]; omega⟩)
          (SSNP.netFunAux D p Theta ⟨n,by dsimp [D]; omega⟩ (fun _=>t)) i =
          2*((2:ℝ)^n*t) := by
        unfold SSNP.affineMap Matrix.mulVec dotProduct
        change (∑ k : Fin (p n), (Theta.W ⟨n,by dsimp [D]; omega⟩) i k *
          SSNP.netFunAux D p Theta ⟨n,by dsimp [D]; omega⟩ (fun _=>t) k) + (Theta.b ⟨n,by dsimp [D]; omega⟩) i = _
        simp_rw [ih (by omega)]
        simp only [Theta,Fin.val_mk,if_neg hn0,if_neg hn1]
        simp [p,hn0,Fin.sum_univ_succ]
      rw [hm,max_eq_left (by positivity),pow_succ]
      ring
  have hhinge : ∀ i : Fin (p (l+2)),
      SSNP.netFunAux D p Theta ⟨l+2,by dsimp [D]; omega⟩ (fun _=>t) i =
        if (i:ℕ)=0 then max ((2:ℝ)^(l+1)*t - 2*(a:ℝ)) 0
        else if (i:ℕ)=1 then max (Real.sqrt 2*((2:ℝ)^(l+1)*t-(2*(a:ℝ)+1))) 0
        else max ((2:ℝ)^(l+1)*t-(2*(a:ℝ)+2)) 0 := by
    intro i
    rw [hstep (l+1) (by dsimp [D]; omega)]
    rw [if_neg (by dsimp [D]; omega)]
    have he : SSNP.affineMap (Theta.W ⟨l+1,by dsimp [D]; omega⟩)
        (Theta.b ⟨l+1,by dsimp [D]; omega⟩)
        (SSNP.netFunAux D p Theta ⟨l+1,by dsimp [D]; omega⟩ (fun _=>t)) i =
        if (i:ℕ)=0 then (2:ℝ)^(l+1)*t-2*(a:ℝ)
        else if (i:ℕ)=1 then Real.sqrt 2*((2:ℝ)^(l+1)*t-(2*(a:ℝ)+1))
        else (2:ℝ)^(l+1)*t-(2*(a:ℝ)+2) := by
      unfold SSNP.affineMap Matrix.mulVec dotProduct
      change (∑ k:Fin (p (l+1)), (Theta.W ⟨l+1,by dsimp [D]; omega⟩) i k *
        SSNP.netFunAux D p Theta ⟨l+1,by dsimp [D]; omega⟩ (fun _=>t) k) +
        (Theta.b ⟨l+1,by dsimp [D]; omega⟩) i = _
      simp_rw [hscale (l+1) le_rfl]
      by_cases hi0 : (i:ℕ)=0
      · simp [Theta,p,D,hi0,Fin.sum_univ_succ] <;> ring
      · by_cases hi1 : (i:ℕ)=1
        · simp [Theta,p,D,hi0,hi1,Fin.sum_univ_succ] <;> ring
        · simp [Theta,p,D,hi0,hi1,Fin.sum_univ_succ] <;> ring
    rw [he]
    split_ifs <;> rfl
  have tent_identity : ∀ z:ℝ,
      max (z+1) 0 - 2*max z 0 + max (z-1) 0 = max (1-|z|) 0 := by
    intro z
    by_cases hz : 0≤z
    · rw [abs_of_nonneg hz]
      simp only [max_def]
      split_ifs <;> linarith
    · rw [abs_of_nonpos (le_of_not_ge hz)]
      simp only [max_def]
      split_ifs <;> linarith
  have hmulrelu : ∀ c z:ℝ, 0≤c → max (c*z) 0 = c*max z 0 := by
    intro c z hc
    by_cases hz : 0≤z
    · rw [max_eq_left hz,max_eq_left (mul_nonneg hc hz)]
    · have hz' : z≤0 := le_of_not_ge hz
      rw [max_eq_right hz',max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hz'),mul_zero]
  change SSNP.netFunAux D p Theta ⟨l+3,by dsimp [D]; omega⟩ (fun _=>t) (Fin.cast hout.symm 0) = _
  rw [hstep (l+2) (by dsimp [D]; omega),if_pos (by dsimp [D])]
  unfold SSNP.affineMap Matrix.mulVec dotProduct
  change (∑ k:Fin (p (l+2)), (Theta.W ⟨l+2,by dsimp [D]; omega⟩) _ k *
    SSNP.netFunAux D p Theta ⟨l+2,by dsimp [D]; omega⟩ (fun _=>t) k) +
    (Theta.b ⟨l+2,by dsimp [D]; omega⟩) _ = _
  simp_rw [hhinge]
  rw [sum_cast (show p (l+2)=3 by simp [p])]
  norm_num [Theta,p,D,Fin.sum_univ_succ]
  rw [hmulrelu (Real.sqrt 2) _ (Real.sqrt_nonneg _)]
  have hs : (Real.sqrt 2)^2=(2:ℝ) := Real.sq_sqrt (by norm_num)
  have hid := tent_identity ((2:ℝ)^(l+1)*t-(2*(a:ℝ)+1))
  convert hid using 1 <;> ring_nf <;> rw [hs] <;> ring
  /- @proof-region region.target-node.session.8044ee7f45a99c7e end -/

end

end Statlib.Imported

