import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3005873811_bebbd99f_e2c1ba52
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_683387567_1fe00c5a_3147126c
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_892742872_b900c550_bab1ad2e
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207







open scoped BigOperators
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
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
theorem statopia_math_node_1886062556_e49e6636 : ∀ (d B W : ℕ) (hd : 1 ≤ d) (hW : W=B+d)
    (G : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinG : G.dim 0 = d) (houtG : G.dim (G.depth+1) = 1)
    (hwidthG : ∀ j, j ≤ G.depth+1 → G.dim j ≤ B)
    (alpha : ℝ) (halpha : 0 < alpha)
    (er : Fin B ≃ Fin d ⊕ Fin (B-d))
    (eo : Fin B ≃ Fin 1 ⊕ Fin (B-1))
    (ep : Fin W ≃ Fin B ⊕ Fin (W-B))
    (hTail : W-B=d),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = d) (hout : T.dim (T.depth+1) = W),
      T.depth = G.depth ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.sqrt ((W:ℝ)*(d:ℝ))*
        max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G / alpha)*Real.sqrt (B:ℝ)) ∧
      ∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (T.eval (fun j => x (Fin.cast hin j))
          (Fin.cast hout.symm (ep.symm (Sum.inl (eo.symm (Sum.inl 0))))) =
          G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)/alpha) ∧
        (∀ j : Fin d,T.eval (fun q => x (Fin.cast hin q))
          (Fin.cast hout.symm (ep.symm (Sum.inr (Fin.cast hTail.symm j))))=x j) := by
  /- @proof-region region.target-node.session.c2f4547036ee0ee5 begin -/
  have zero_matOpNorm_entries : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C := statopia_math_node_892742872_b900c550.2.1
  have zero_arbitrary_passive_lift : ∀ (r S B W : ℕ) (hBW : B ≤ W)
    (T0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin0 : T0.dim 0 = r)
    (hout0 : T0.dim (T0.depth+1) = S)
    (hw0 : ∀ j, j ≤ T0.depth+1 → T0.dim j ≤ B)
    (er : Fin B ≃ Fin r ⊕ Fin (B-r))
    (eo : Fin B ≃ Fin S ⊕ Fin (B-S))
    (ep : Fin W ≃ Fin B ⊕ Fin (W-B)),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = W) (hout : T.dim (T.depth+1) = W),
      T.depth = T0.depth ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T0 * Real.sqrt ((B:ℝ)*(S:ℝ))) ∧
      ∀ (x : Fin W → ℝ),
        (∀ a : Fin r, 0 ≤ x (ep.symm (Sum.inl (er.symm (Sum.inl a))))) →
        (∀ t : Fin (W-B), 0 ≤ x (ep.symm (Sum.inr t))) →
        ∀ i : Fin W,
          T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          match ep i with
          | Sum.inr t => x (ep.symm (Sum.inr t))
          | Sum.inl b => match eo b with
            | Sum.inr _ => 0
            | Sum.inl a => T0.eval
                (fun j => x (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast hin0 j))))))
                (Fin.cast hout0.symm a) := statopia_math_node_3005873811_bebbd99f
  have zero_affine_ssnn : ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℝ) (b : Fin n → ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = m) (hout : T.dim (T.depth+1) = n),
      T.depth = 0 ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max m n) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ∧
      ∀ (x : Fin m → ℝ) (i : Fin n),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          (∑ j, A i j*x j)+b i := statopia_math_node_683387567_1fe00c5a
  have native_cross_statopia_math_node_4042412331_12f7e441 : (∀ (Theta1 Theta2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (h12 : Theta1.dim (Theta1.depth + 1) = Theta2.dim 0),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta1.depth + Theta2.depth)
          (hin : Theta.dim 0 = Theta1.dim 0)
          (hmid : Theta.dim (Theta1.depth + 1) = Theta2.dim 1)
          (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
          (∀ j : ℕ, j ≤ Theta1.depth → Theta.dim j = Theta1.dim j) ∧
          (∀ t : ℕ, t ≤ Theta2.depth →
            Theta.dim (Theta1.depth + 1 + t) = Theta2.dim (t + 1)) ∧
          (∀ j : ℕ, j ≤ Theta.depth + 1 →
            Theta.dim j ≤ max ((Finset.range (Theta1.depth + 2)).sup Theta1.dim)
              ((Finset.range (Theta2.depth + 2)).sup Theta2.dim)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta2 ∧
          (∀ (x : Fin (Theta1.dim 0) → ℝ) (i : Fin (Theta2.dim (Theta2.depth + 1))),
            Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                (Fin.cast hout.symm i) =
              Theta2.eval (fun q : Fin (Theta2.dim 0) =>
                Theta1.eval x (Fin.cast h12.symm q)) i)) ∧
      (∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN)
          (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
          (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
          (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
        ∃ (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Theta.depth = Theta0.depth)
          (hin : Theta.dim 0 = W)
          (hout : Theta.dim (Theta.depth + 1) = W),
          (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
          (∀ j : ℕ,
            Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
          (∀ j : ℕ, j ≤ Theta0.depth →
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta j ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta0 j)) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta ≤ max (1 : ℝ) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta0) ∧
          (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
            ∀ i : Fin W,
              Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
                  (Fin.cast hout.symm i) =
                (match e i with
                  | Sum.inl a =>
                    Theta0.eval
                      (fun i' : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i'))))
                      (Fin.cast hout0.symm a)
                  | Sum.inr t => x (e.symm (Sum.inr t))))) := by
    exact statopia_math_node_50643542_73101b92.1
  have native_cross_statopia_math_node_4216339630_c544ce9f : ∀ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (q : ℕ)
    (M : Matrix (Fin q) (Fin (Θ.dim (Θ.depth + 1))) ℝ) (b : Fin q → ℝ),
    ∃ (Θ' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hd : Θ'.depth = Θ.depth) (hin : Θ'.dim 0 = Θ.dim 0)
      (hmid : ∀ j : ℕ, 1 ≤ j → j ≤ Θ.depth → Θ'.dim j = Θ.dim j)
      (hout : Θ'.dim (Θ'.depth + 1) = q),
      Θ'.dim (Θ.depth + 1) = q ∧
        (∀ (x : Fin (Θ.dim 0) → ℝ) (i : Fin q),
          Θ'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm i) =
            (∑ j : Fin (Θ.dim (Θ.depth + 1)), M i j * Θ.eval x j) + b i) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ' ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm M := by
    exact statopia_math_node_50643542_73101b92.2.2.2.2.2.2.1
  have zero_carry_signed_scalar : ∀ (d B W : ℕ) (hd : 1 ≤ d) (hW : W=B+d)
    (G : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinG : G.dim 0 = d) (houtG : G.dim (G.depth+1) = 1)
    (hwidthG : ∀ j, j ≤ G.depth+1 → G.dim j ≤ B)
    (alpha : ℝ) (halpha : 0 < alpha)
    (er : Fin B ≃ Fin d ⊕ Fin (B-d))
    (eo : Fin B ≃ Fin 1 ⊕ Fin (B-1))
    (ep : Fin W ≃ Fin B ⊕ Fin (W-B))
    (hTail : W-B=d),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = d) (hout : T.dim (T.depth+1) = W),
      T.depth = G.depth ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.sqrt ((W:ℝ)*(d:ℝ))*
        max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G / alpha)*Real.sqrt (B:ℝ)) ∧
      ∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (T.eval (fun j => x (Fin.cast hin j))
          (Fin.cast hout.symm (ep.symm (Sum.inl (eo.symm (Sum.inl 0))))) =
          G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)/alpha) ∧
        (∀ j : Fin d,T.eval (fun q => x (Fin.cast hin q))
          (Fin.cast hout.symm (ep.symm (Sum.inr (Fin.cast hTail.symm j))))=x j) := by
    intro d B W hd hW G hinG houtG hwidthG alpha halpha er eo ep hTail
    classical
    have hBd : d ≤ B := by simpa [hinG] using hwidthG 0 (by omega)
    have hB1 : 1 ≤ B := hd.trans hBd
    let R : Matrix (Fin 1) (Fin (G.dim (G.depth+1))) ℝ := fun _ _ => 1/alpha
    obtain ⟨Q,hQd,hQin,hQmid,hQout,hQlast,hQeval,hQrho⟩ :=
      native_cross_statopia_math_node_4216339630_c544ce9f G 1 R (fun _ => 0)
    have hRnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm R ≤ 1/alpha := by
      have hh := zero_matOpNorm_entries 1 (G.dim (G.depth+1)) R (1/alpha)
        (by positivity) (fun _ _ => by simp [R,abs_of_pos halpha])
      simpa only [houtG,Nat.cast_one,one_mul,Real.sqrt_one] using hh
    have hGnonneg : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    have hQnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Q ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G / alpha := by
      simpa only [mul_one_div] using hQrho.trans (mul_le_mul_of_nonneg_left hRnorm hGnonneg)
    have hQwidth : ∀ j, j ≤ Q.depth+1 → Q.dim j ≤ B := by
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with heq|hlt
      · rw [heq,hQout]
        exact hB1
      · rcases Nat.eq_zero_or_pos j with rfl|hjp
        · rw [hQin]
          exact hwidthG 0 (by omega)
        · rw [hQmid j hjp (by omega)]
          exact hwidthG j (by omega)
    obtain ⟨L,hLin,hLout,hLd,hLw,hLrho,hLeval⟩ :=
      zero_arbitrary_passive_lift d 1 B W (by omega) Q (hQin.trans hinG)
        hQout hQwidth er eo ep
    let src : Fin W → Option (Fin d) := fun j => match ep j with
      | Sum.inl b => match er b with | Sum.inl a => some a | Sum.inr _ => none
      | Sum.inr t => some (Fin.cast hTail t)
    let E : Matrix (Fin W) (Fin d) ℝ := fun i j => if src i = some j then 1 else 0
    obtain ⟨P,hPin,hPout,hPd,hPw,hPrho,hPeval⟩ := zero_affine_ssnn d W E (fun _ => 0)
    have hEnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm E ≤ Real.sqrt ((W:ℝ)*(d:ℝ)) := by
      have hh := zero_matOpNorm_entries W d E 1 (by norm_num)
        (fun i j => by dsimp only [E]; split_ifs <;> norm_num)
      simpa only [mul_one] using hh
    obtain ⟨T,hTd,hTin,hTmid,hTout,hTdim1,hTdim2,hTw,hTrho,hTeval⟩ :=
      (native_cross_statopia_math_node_4042412331_12f7e441).1 P L (hPout.trans hLin.symm)
    have hin : T.dim 0 = d := hTin.trans hPin
    have hout : T.dim (T.depth+1) = W := hTout.trans hLout
    have hLnonneg : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct L := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    have hPwidth : (Finset.range (P.depth+2)).sup P.dim ≤ W := by
      apply Finset.sup_le
      intro j hj
      exact (hPw j (by have := Finset.mem_range.mp hj; omega)).trans (max_le (by omega) le_rfl)
    have hLwidth : (Finset.range (L.depth+2)).sup L.dim ≤ W := by
      apply Finset.sup_le
      intro j hj
      exact hLw j (by have := Finset.mem_range.mp hj; omega)
    refine ⟨T,hin,hout,?_,?_,?_,?_⟩
    · rw [hTd,hPd,zero_add,hLd,hQd]
    · intro j hj
      exact (hTw j hj).trans (max_le hPwidth hLwidth)
    · have hh : max 1 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Q * Real.sqrt ((B:ℝ)*(1:ℝ))) ≤
          max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ)) := by
        simp only [mul_one]
        exact max_le_max_left 1 (mul_le_mul_of_nonneg_right hQnorm (Real.sqrt_nonneg _))
      exact hTrho.trans (mul_le_mul (hPrho.trans hEnorm) (hLrho.trans (by simpa only [Nat.cast_one] using hh))
        hLnonneg (Real.sqrt_nonneg _))
    · intro x hx
      let xx : Fin W → ℝ := fun i => match src i with | none => 0 | some j => x j
      have hEmbed : ∀ j : Fin (P.dim (P.depth+1)),
          P.eval (fun i => x (Fin.cast hPin i)) j = xx (Fin.cast hPout j) := by
        intro j
        have he := hPeval x (Fin.cast hPout j)
        change P.eval (fun i => x (Fin.cast hPin i)) j = _ at he
        rw [he]
        dsimp only [E,xx]
        simp only [add_zero]
        cases hs : src (Fin.cast hPout j) with
        | none => simp [hs]
        | some a => simp [hs]
      have hxxa : ∀ a : Fin d, xx (ep.symm (Sum.inl (er.symm (Sum.inl a))))=x a := by
        intro a
        simp [xx,src]
      have hxxt : ∀ t : Fin (W-B),xx (ep.symm (Sum.inr t))=x (Fin.cast hTail t) := by
        intro t
        simp [xx,src]
      have hLift := hLeval xx (fun a => by rw [hxxa]; exact (hx a).1)
        (fun t => by rw [hxxt]; exact (hx _).1)
      have hQformula : Q.eval (fun j => x (Fin.cast (hQin.trans hinG) j))
          (Fin.cast hQout.symm 0) = G.eval (fun j => x (Fin.cast hinG j))
          (Fin.cast houtG.symm 0)/alpha := by
        have he := hQeval (fun j => x (Fin.cast hinG j)) 0
        change Q.eval (fun j => x (Fin.cast (hQin.trans hinG) j)) (Fin.cast hQout.symm 0) = _ at he
        rw [he]
        have hs : ∀ f : Fin (G.dim (G.depth+1)) → ℝ,
            (∑ j,f j) = f (Fin.cast houtG.symm 0) := by
          intro f
          have heq := (Fin.castOrderIso houtG).toEquiv.symm.sum_comp f
          simpa only [Fin.sum_univ_one] using heq.symm
        rw [hs]
        simp only [R,add_zero]
        ring
      have hFinal : ∀ i : Fin W,
          T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
            L.eval (fun j => xx (Fin.cast hLin j)) (Fin.cast hLout.symm i) := by
        intro i
        have he := hTeval (fun j => x (Fin.cast hPin j)) (Fin.cast hLout.symm i)
        simpa only [hEmbed] using he
      constructor
      · rw [hFinal,hLift]
        simp only [Equiv.apply_symm_apply]
        change Q.eval (fun j => xx (ep.symm (Sum.inl (er.symm (Sum.inl (Fin.cast (hQin.trans hinG) j)))))) (Fin.cast hQout.symm 0) = _
        simp only [hxxa]
        exact hQformula
      · intro j
        rw [hFinal,hLift]
        simp only [Equiv.apply_symm_apply,hxxt,Fin.cast_trans,Fin.cast_eq_self]
  exact zero_carry_signed_scalar
  /- @proof-region region.target-node.session.c2f4547036ee0ee5 end -/

end

end Statlib.Imported

