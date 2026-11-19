import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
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
theorem statopia_math_node_2366673762_7970a1e7 : ∀ (l : ℕ) (a : Fin (2 ^ l)),
    ∃ (D : ℕ) (p : ℕ → ℕ) (Theta : SSNP.Representation D p)
      (h0 : p 0 = 1) (hout : p (D + 1) = 1),
      D = l + 2 ∧
      (∀ m : ℕ, m ≤ D + 1 → p m ≤ 3) ∧
      SSNP.width D p ≤ 3 ∧
      (∀ j : Fin (D + 1), SSNP.ssnp Theta j ≤ 3) ∧
      SSNP.rho Theta ≤ 3 ^ (D + 1) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        SSNP.netFun Theta (fun _ : Fin (p 0) => t) (Fin.cast hout.symm 0) =
          max (1 - |(2 : ℝ) ^ (l + 1) * t - ((2 : ℝ) * ((a : ℕ) : ℝ) + 1)|) 0 := by
  /- @proof-region region.target-node.session.06ea59c77f426d6e begin -/
  classical
  intro l a
  let c : ℝ := ((a : ℕ) : ℝ)
  let p : ℕ → ℕ := fun m => if m = l + 2 then 3 else 1
  let Theta : SSNP.Representation (l + 2) p :=
    { W := fun (j : Fin (l + 2 + 1)) =>
        if (j : ℕ) + 1 = l + 2 then
          Matrix.of (fun (_ : Fin (p ((j : ℕ) + 1))) (_ : Fin (p (j : ℕ))) => (3 / 2 : ℝ))
        else if (j : ℕ) = l + 2 then
          Matrix.of (fun (_ : Fin (p ((j : ℕ) + 1))) (i : Fin (p (j : ℕ))) =>
                       if (i : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ))
        else
          Matrix.of (fun (_ : Fin (p ((j : ℕ) + 1))) (_ : Fin (p (j : ℕ))) => (2 : ℝ))
      b := fun (j : Fin (l + 2 + 1)) =>
        if (j : ℕ) + 1 = l + 2 then
          (fun (i : Fin (p ((j : ℕ) + 1))) => -(3 * c + (3 / 2) * ((i : ℕ) : ℝ)))
        else 0 }
  have h0m : p 0 = 1 := by
    dsimp only [p]
    simp only [if_neg (by omega : ¬ ((0 : ℕ) = l + 2))]
  have houtm : p (l + 2 + 1) = 1 := by
    dsimp only [p]
    simp only [if_neg (by omega : ¬ (l + 2 + 1 = l + 2))]
  have opNorm_le_three : ∀ (m n : ℕ) (E : Matrix (Fin m) (Fin n) ℝ) (D : ℝ),
      (∀ (i : Fin m) (i' : Fin n), E i i' ^ 2 ≤ D) → (m : ℝ) * ((n : ℝ) * D) ≤ 9 →
      HighDim.MatrixAnalysis.opNorm E ≤ 3 := by
    intro m n E D hE hb
    unfold HighDim.MatrixAnalysis.opNorm
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => ?_)
    have hcol : (∑ j : Fin n, x.ofLp j ^ 2) = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    have hmv : ∀ i : Fin m, (E.mulVec x.ofLp i) ^ 2 ≤ ((n : ℝ) * D) * ‖x‖ ^ 2 := by
      intro i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun j => E i j) (fun j => x.ofLp j)
      have h1 : E.mulVec x.ofLp i = ∑ j : Fin n, E i j * x.ofLp j := by
        simp only [Matrix.mulVec, dotProduct]
      have hrow : (∑ j : Fin n, E i j ^ 2) ≤ (n : ℝ) * D := by
        have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
          (f := fun j => E i j ^ 2) (g := fun _ => D) (fun j _ => hE i j)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
        exact h
      rw [h1]
      calc (∑ j : Fin n, E i j * x.ofLp j) ^ 2
          ≤ (∑ j : Fin n, E i j ^ 2) * (∑ j : Fin n, x.ofLp j ^ 2) := hcs
        _ = (∑ j : Fin n, E i j ^ 2) * ‖x‖ ^ 2 := by rw [hcol]
        _ ≤ ((n : ℝ) * D) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hrow (by positivity)
    have hsq : ‖(Matrix.toEuclideanLin E) x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hstep : (∑ i : Fin m, ‖((Matrix.toEuclideanLin E) x).ofLp i‖ ^ 2)
          ≤ ∑ _i : Fin m, (((n : ℝ) * D) * ‖x‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, sq_abs, Matrix.ofLp_toEuclideanLin_apply]
        exact hmv i
      refine le_trans hstep ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (m : ℝ) * (((n : ℝ) * D) * ‖x‖ ^ 2) = ((m : ℝ) * ((n : ℝ) * D)) * ‖x‖ ^ 2 := by ring
        _ ≤ 9 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hb (by positivity)
        _ = (3 * ‖x‖) ^ 2 := by ring
    have hfin := abs_le_of_sq_le_sq hsq (by positivity : (0 : ℝ) ≤ 3 * ‖x‖)
    rw [abs_of_nonneg (norm_nonneg _)] at hfin
    exact hfin
  have hssnp : ∀ j : Fin (l + 2 + 1), SSNP.ssnp Theta j ≤ 3 := by
    intro j
    unfold SSNP.ssnp
    apply Real.sSup_le
    · rintro v ⟨I, hI, J, hJ, rfl⟩
      have hIle : I.card ≤ p (↑(Fin.succ j)) := by
        have h := Finset.card_le_card (Finset.subset_univ I)
        rwa [Finset.card_univ, Fintype.card_fin] at h
      have hJle : J.card ≤ p (↑(Fin.castSucc j)) := by
        have h := Finset.card_le_card (Finset.subset_univ J)
        rwa [Finset.card_univ, Fintype.card_fin] at h
      by_cases hmid : (j : ℕ) + 1 = l + 2
      · have hpS : p (↑(Fin.succ j)) = 3 := by
          show p ((j : ℕ) + 1) = 3
          dsimp only [p]
          simp only [if_pos hmid]
        have hpC : p (↑(Fin.castSucc j)) = 1 := by
          show p (j : ℕ) = 1
          dsimp only [p]
          simp only [if_neg (by omega : ¬ ((j : ℕ) = l + 2))]
        have hI3 : I.card ≤ 3 := hIle.trans (le_of_eq hpS)
        have hJ1 : J.card ≤ 1 := hJle.trans (le_of_eq hpC)
        have hW : Theta.W j
            = Matrix.of (fun (_ : Fin (p ((j : ℕ) + 1))) (_ : Fin (p (j : ℕ))) => (3 / 2 : ℝ)) := by
          dsimp only [Theta]
          rw [if_pos hmid]
        refine opNorm_le_three I.card J.card _ (9 / 4) ?_ ?_
        · intro i i'
          rw [hW]
          show (3 / 2 : ℝ) ^ 2 ≤ 9 / 4
          norm_num
        · have h1 : (I.card : ℝ) ≤ 3 := by exact_mod_cast hI3
          have h2 : (J.card : ℝ) ≤ 1 := by exact_mod_cast hJ1
          have h3 : (0 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Nat.zero_le I.card
          have h4 : (0 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast Nat.zero_le J.card
          nlinarith
      · by_cases hread : (j : ℕ) = l + 2
        · have hpS : p (↑(Fin.succ j)) = 1 := by
            show p ((j : ℕ) + 1) = 1
            dsimp only [p]
            simp only [if_neg (by omega : ¬ ((j : ℕ) + 1 = l + 2))]
          have hpC : p (↑(Fin.castSucc j)) = 3 := by
            show p (j : ℕ) = 3
            dsimp only [p]
            simp only [if_pos hread]
          have hI1 : I.card ≤ 1 := hIle.trans (le_of_eq hpS)
          have hJ3 : J.card ≤ 3 := hJle.trans (le_of_eq hpC)
          have hW : Theta.W j
              = Matrix.of (fun (_ : Fin (p ((j : ℕ) + 1))) (i' : Fin (p (j : ℕ))) =>
                  if (i' : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ)) := by
            dsimp only [Theta]
            rw [if_neg (by omega : ¬ ((j : ℕ) + 1 = l + 2)), if_pos hread]
          refine opNorm_le_three I.card J.card _ (16 / 9) ?_ ?_
          · intro i i'
            rw [hW]
            show (if (((J.orderEmbOfFin _) i' : Fin (p (j : ℕ))) : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ)) ^ 2 ≤ 16 / 9
            split_ifs with hc
            · norm_num
            · norm_num
          · have h1 : (I.card : ℝ) ≤ 1 := by exact_mod_cast hI1
            have h2 : (J.card : ℝ) ≤ 3 := by exact_mod_cast hJ3
            have h3 : (0 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Nat.zero_le I.card
            have h4 : (0 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast Nat.zero_le J.card
            nlinarith
        · have hpS : p (↑(Fin.succ j)) = 1 := by
            show p ((j : ℕ) + 1) = 1
            dsimp only [p]
            simp only [if_neg (by omega : ¬ ((j : ℕ) + 1 = l + 2))]
          have hpC : p (↑(Fin.castSucc j)) = 1 := by
            show p (j : ℕ) = 1
            dsimp only [p]
            simp only [if_neg (by omega : ¬ ((j : ℕ) = l + 2))]
          have hI1 : I.card ≤ 1 := hIle.trans (le_of_eq hpS)
          have hJ1 : J.card ≤ 1 := hJle.trans (le_of_eq hpC)
          have hW : Theta.W j
              = Matrix.of (fun (_ : Fin (p ((j : ℕ) + 1))) (_ : Fin (p (j : ℕ))) => (2 : ℝ)) := by
            dsimp only [Theta]
            rw [if_neg (by omega : ¬ ((j : ℕ) + 1 = l + 2)),
              if_neg (by omega : ¬ ((j : ℕ) = l + 2))]
          refine opNorm_le_three I.card J.card _ 4 ?_ ?_
          · intro i i'
            rw [hW]
            show (2 : ℝ) ^ 2 ≤ 4
            norm_num
          · have h1 : (I.card : ℝ) ≤ 1 := by exact_mod_cast hI1
            have h2 : (J.card : ℝ) ≤ 1 := by exact_mod_cast hJ1
            have h3 : (0 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast Nat.zero_le I.card
            have h4 : (0 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast Nat.zero_le J.card
            nlinarith
    · norm_num
  refine ⟨l + 2, p, Theta, h0m, houtm, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _
    dsimp only [p]
    split_ifs <;> omega
  · unfold SSNP.width
    apply Finset.sup_le
    intro m _
    dsimp only [p]
    split_ifs <;> omega
  · exact hssnp
  · have hnn : ∀ j : Fin (l + 2 + 1), 0 ≤ SSNP.ssnp Theta j := by
      intro j
      unfold SSNP.ssnp
      apply Real.sSup_nonneg
      rintro v ⟨I, hI, J, hJ, rfl⟩
      exact HighDim.MatrixAnalysis.opNorm_nonneg _
    unfold SSNP.rho
    refine le_trans (Finset.prod_le_prod (fun j _ => hnn j) (fun j _ => hssnp j)) (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro t ht0 ht1
    have hzero : ∀ (x : Fin (p 0) → ℝ),
        SSNP.netFunAux (l + 2) p Theta (0 : Fin (l + 2 + 2)) x = x := fun x => rfl
    have hstep : ∀ (i : Fin (l + 2 + 1)) (x : Fin (p 0) → ℝ),
        SSNP.netFunAux (l + 2) p Theta (Fin.succ i) x
          = (let y := SSNP.affineMap (Theta.W i) (Theta.b i)
                    (SSNP.netFunAux (l + 2) p Theta (Fin.castSucc i) x)
             if (i : ℕ) + 1 = (l + 2) + 1 then y else SSNP.reluVec y) :=
      fun i x => rfl
    have hnf : ∀ (k : Fin (p (l + 2 + 1))),
        SSNP.netFun Theta (fun _ : Fin (p 0) => t) k
          = SSNP.netFunAux (l + 2) p Theta (Fin.last (l + 2 + 1)) (fun _ : Fin (p 0) => t) k :=
      fun k => rfl
    have hscale : ∀ s : ℝ, max ((3 / 2) * s) 0 = (3 / 2) * SSNP.relu s := by
      intro s
      show max ((3 / 2) * s) 0 = (3 / 2) * max s 0
      by_cases h : s ≤ 0
      · rw [max_eq_right h, max_eq_right (by linarith : (3 / 2) * s ≤ 0)]
        ring
      · have hs : (0 : ℝ) < s := not_le.mp h
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ s),
          max_eq_left (by linarith : (0 : ℝ) ≤ (3 / 2) * s)]
    have hkey : ∀ (i : Fin (l + 2 + 2)),
        SSNP.netFunAux (l + 2) p Theta i (fun _ : Fin (p 0) => t) =
          (if (i : ℕ) ≤ l + 1 then (fun _ : Fin (p (i : ℕ)) => (2 : ℝ) ^ (i : ℕ) * t)
           else if (i : ℕ) = l + 2 then
             (fun k : Fin (p (i : ℕ)) =>
               (3 / 2) * SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c - ((k : ℕ) : ℝ)))
           else
             (fun _ : Fin (p (i : ℕ)) =>
               SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c)
                 - 2 * SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c - 1)
                 + SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c - 2))) := by
      intro i
      induction i using Fin.induction with
      | zero =>
        rw [hzero]
        funext k
        simp
      | succ i ih =>
        rw [hstep i (fun _ : Fin (p 0) => t)]
        dsimp only
        rw [ih]
        rcases Nat.lt_or_ge (i : ℕ) (l + 1) with hA | hA
        · have hpi : p (i : ℕ) = 1 := by
            dsimp only [p]
            simp only [if_neg (by omega : ¬ ((i : ℕ) = l + 2))]
          have hps : p ((i : ℕ) + 1) = 1 := by
            dsimp only [p]
            simp only [if_neg (by omega : ¬ ((i : ℕ) + 1 = l + 2))]
          have hpout : p (↑(Fin.succ i)) = 1 := hps
          have hile : (↑(i.castSucc) : ℕ) ≤ l + 1 := by
            show (i : ℕ) ≤ l + 1
            omega
          have hc1 : ¬ ((i : ℕ) + 1 = (l + 2) + 1) := by omega
          have hile2 : (↑(Fin.succ i) : ℕ) ≤ l + 1 := by
            show (i : ℕ) + 1 ≤ l + 1
            omega
          have hW : Theta.W i
              = Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (_ : Fin (p (i : ℕ))) => (2 : ℝ)) := by
            dsimp only [Theta]
            rw [if_neg (by omega : ¬ ((i : ℕ) + 1 = l + 2)),
              if_neg (by omega : ¬ ((i : ℕ) = l + 2))]
          have hb : Theta.b i = 0 := by
            dsimp only [Theta]
            rw [if_neg (by omega : ¬ ((i : ℕ) + 1 = l + 2))]
          simp only [if_pos hile, if_neg hc1, if_pos hile2]
          rw [hW, hb]
          ext r
          have haff : SSNP.affineMap (Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (_ : Fin (p (i : ℕ))) => (2 : ℝ)))
              (0 : Fin (p ((i : ℕ) + 1)) → ℝ)
              (fun _ : Fin (p (↑(Fin.castSucc i))) => (2 : ℝ) ^ ((↑(Fin.castSucc i)) : ℕ) * t) r
              = 2 * ((2 : ℝ) ^ (i : ℕ) * t) := by
            simp only [SSNP.affineMap, Matrix.mulVec, dotProduct]
            rw [hpi]
            rw [Fin.sum_univ_one]
            show 2 * (2 ^ (i : ℕ) * t) + 0 = 2 * (2 ^ (i : ℕ) * t)
            ring
          simp only [SSNP.reluVec, SSNP.relu]
          rw [haff]
          rw [max_eq_left (by positivity : (0:ℝ) ≤ 2 * ((2 : ℝ) ^ (i : ℕ) * t))]
          rw [show ((Fin.succ i : Fin (l + 2 + 1 + 1)) : ℕ) = (i : ℕ) + 1 from rfl, pow_succ]
          ring
        · rcases Nat.lt_or_ge (i : ℕ) (l + 2) with hB | hB
          · have hi : (i : ℕ) + 1 = l + 2 := by omega
            have hi2 : ((↑(Fin.castSucc i)) : ℕ) = l + 1 := by
              show (i : ℕ) = l + 1
              omega
            have hpi : p (i : ℕ) = 1 := by
              dsimp only [p]
              simp only [if_neg (by omega : ¬ ((i : ℕ) = l + 2))]
            have hile : (↑(i.castSucc) : ℕ) ≤ l + 1 := by
              show (i : ℕ) ≤ l + 1
              omega
            have hc1 : ¬ ((i : ℕ) + 1 = (l + 2) + 1) := by omega
            have hle2 : ¬ ((↑(Fin.succ i) : ℕ) ≤ l + 1) := by
              show ¬ ((i : ℕ) + 1 ≤ l + 1)
              omega
            have heq2 : ((↑(Fin.succ i) : ℕ) = l + 2) := by
              show (i : ℕ) + 1 = l + 2
              omega
            have hW : Theta.W i
                = Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (_ : Fin (p (i : ℕ))) => (3 / 2 : ℝ)) := by
              dsimp only [Theta]
              rw [if_pos hi]
            have hb : Theta.b i
                = (fun (i' : Fin (p ((i : ℕ) + 1))) => -(3 * c + (3 / 2) * ((i' : ℕ) : ℝ))) := by
              dsimp only [Theta]
              rw [if_pos hi]
            simp only [if_neg hc1, if_pos hile, if_neg hle2, if_pos heq2]
            rw [hW, hb]
            ext r
            have haff : SSNP.affineMap (Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (_ : Fin (p (i : ℕ))) => (3 / 2 : ℝ)))
                (fun (i' : Fin (p ((i : ℕ) + 1))) => -(3 * c + (3 / 2) * ((i' : ℕ) : ℝ)))
                (fun _ : Fin (p (↑(Fin.castSucc i))) => (2 : ℝ) ^ ((↑(Fin.castSucc i)) : ℕ) * t) r
                = (3 / 2) * ((2 : ℝ) ^ ((↑(Fin.castSucc i)) : ℕ) * t - (2 * c + ((r : ℕ) : ℝ))) := by
              simp only [SSNP.affineMap, Matrix.mulVec, dotProduct, Matrix.of, Equiv.refl_apply]
              rw [hpi]
              rw [Fin.sum_univ_one]
              show (3 / 2) * ((2 : ℝ) ^ ((↑(Fin.castSucc i)) : ℕ) * t) + -(3 * c + (3 / 2) * ((r : ℕ) : ℝ))
                  = (3 / 2) * ((2 : ℝ) ^ ((↑(Fin.castSucc i)) : ℕ) * t - (2 * c + ((r : ℕ) : ℝ)))
              ring
            simp only [SSNP.reluVec, SSNP.relu]
            rw [haff]
            rw [hscale]
            rw [hi2]
            rw [sub_sub]
            simp only [SSNP.relu]
          · have hi3 : (i : ℕ) = l + 2 := by omega
            have hpi3 : p (i : ℕ) = 3 := by
              dsimp only [p]
              simp only [if_pos hi3]
            have hileC : ¬ ((↑(i.castSucc) : ℕ) ≤ l + 1) := by
              show ¬ ((i : ℕ) ≤ l + 1)
              omega
            have heqC : ((↑(i.castSucc) : ℕ) = l + 2) := by
              show (i : ℕ) = l + 2
              omega
            have hc1C : ((i : ℕ) + 1 = (l + 2) + 1) := by omega
            have hle3 : ¬ ((↑(Fin.succ i) : ℕ) ≤ l + 1) := by
              show ¬ ((i : ℕ) + 1 ≤ l + 1)
              omega
            have hne3 : ¬ ((↑(Fin.succ i) : ℕ) = l + 2) := by
              show ¬ ((i : ℕ) + 1 = l + 2)
              omega
            have hW : Theta.W i
                = Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (i' : Fin (p (i : ℕ))) =>
                    if (i' : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ)) := by
              dsimp only [Theta]
              rw [if_neg (by omega : ¬ ((i : ℕ) + 1 = l + 2)), if_pos hi3]
            have hb : Theta.b i = 0 := by
              dsimp only [Theta]
              rw [if_neg (by omega : ¬ ((i : ℕ) + 1 = l + 2))]
            simp only [if_neg hileC, if_pos heqC, if_pos hc1C, if_neg hle3, if_neg hne3]
            rw [hW, hb]
            ext r
            have haff : SSNP.affineMap (Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (i' : Fin (p (i : ℕ))) =>
                    if (i' : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ))) (0 : Fin (p ((i : ℕ) + 1)) → ℝ)
                (fun k : Fin (p (i : ℕ)) =>
                  (3 / 2) * SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c - ((k : ℕ) : ℝ))) r
                = SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c)
                  - 2 * SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c - 1)
                  + SSNP.relu ((2 : ℝ) ^ (l + 1) * t - 2 * c - 2) := by
              simp only [SSNP.affineMap, Matrix.mulVec, dotProduct]
              rw [hpi3]
              rw [Fin.sum_univ_three]
              have e0 : (Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (i' : Fin 3) =>
                  if (i' : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ))) r (0 : Fin 3) = 2 / 3 := by
                show (if ((0 : Fin 3) : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ)) = 2 / 3
                rw [if_neg (by decide : ¬ (((0 : Fin 3) : ℕ) = 1))]
              have e1 : (Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (i' : Fin 3) =>
                  if (i' : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ))) r (1 : Fin 3) = -4 / 3 := by
                show (if ((1 : Fin 3) : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ)) = -4 / 3
                rw [if_pos (by decide : (((1 : Fin 3) : ℕ) = 1))]
              have e2 : (Matrix.of (fun (_ : Fin (p ((i : ℕ) + 1))) (i' : Fin 3) =>
                  if (i' : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ))) r (2 : Fin 3) = 2 / 3 := by
                show (if ((2 : Fin 3) : ℕ) = 1 then (-4 / 3 : ℝ) else (2 / 3 : ℝ)) = 2 / 3
                rw [if_neg (by decide : ¬ (((2 : Fin 3) : ℕ) = 1))]
              rw [e0, e1, e2]
              have h0' : ((0 : Fin 3) : ℕ) = 0 := by decide
              have h1' : ((1 : Fin 3) : ℕ) = 1 := by decide
              have h2' : ((2 : Fin 3) : ℕ) = 2 := by decide
              rw [h0', h1', h2']
              norm_num
              ring
            exact haff
    have tent : ∀ w : ℝ,
        SSNP.relu w - 2 * SSNP.relu (w - 1) + SSNP.relu (w - 2) = max (1 - |w - 1|) 0 := by
      intro w
      show max w 0 - 2 * max (w - 1) 0 + max (w - 2) 0 = max (1 - |w - 1|) 0
      by_cases h : w ≤ 0
      · rw [max_eq_right h, max_eq_right (by linarith : w - 1 ≤ 0),
          max_eq_right (by linarith : w - 2 ≤ 0), abs_of_nonpos (by linarith : w - 1 ≤ 0)]
        rw [max_eq_right (by linarith : 1 - -(w - 1) ≤ 0)]
        ring
      · have hw : (0:ℝ) < w := not_le.mp h
        by_cases h1 : w ≤ 1
        · rw [max_eq_left (by linarith : (0:ℝ) ≤ w),
            max_eq_right (by linarith : w - 1 ≤ 0),
            max_eq_right (by linarith : w - 2 ≤ 0),
            abs_of_nonpos (by linarith : w - 1 ≤ 0)]
          rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - -(w - 1))]
          ring
        · have h1' : (1:ℝ) < w := not_le.mp h1
          by_cases h2 : w ≤ 2
          · rw [max_eq_left (by linarith : (0:ℝ) ≤ w),
              max_eq_left (by linarith : (0:ℝ) ≤ w - 1),
              max_eq_right (by linarith : w - 2 ≤ 0),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ w - 1)]
            rw [max_eq_left (by linarith : (0:ℝ) ≤ 1 - (w - 1))]
            ring
          · have h2' : (2:ℝ) < w := not_le.mp h2
            rw [max_eq_left (by linarith : (0:ℝ) ≤ w),
              max_eq_left (by linarith : (0:ℝ) ≤ w - 1),
              max_eq_left (by linarith : (0:ℝ) ≤ w - 2),
              abs_of_nonneg (by linarith : (0:ℝ) ≤ w - 1)]
            rw [max_eq_right (by linarith : 1 - (w - 1) ≤ 0)]
            ring
    rw [hnf (Fin.cast houtm.symm 0)]
    rw [hkey (Fin.last (l + 2 + 1))]
    have hv : ((Fin.last (l + 2 + 1) : Fin (l + 2 + 2)) : ℕ) = l + 2 + 1 := rfl
    split_ifs with h1 h2
    · exact absurd h1 (by omega)
    · exact absurd h2 (by omega)
    · show SSNP.relu ((2:ℝ)^(l+1) * t - 2 * c) - 2 * SSNP.relu ((2:ℝ)^(l+1) * t - 2 * c - 1)
          + SSNP.relu ((2:ℝ)^(l+1) * t - 2 * c - 2)
        = max (1 - |(2:ℝ)^(l+1) * t - ((2:ℝ) * ((a:ℕ):ℝ) + 1)|) 0
      rw [show (2:ℝ) * ((a:ℕ):ℝ) = 2 * c from rfl]
      rw [tent]
      rw [← sub_sub]
  /- @proof-region region.target-node.session.06ea59c77f426d6e end -/

end

end Statlib.Imported

