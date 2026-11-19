import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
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
theorem statopia_math_node_1722089645_39f9c5b0 : ∀ (d r B : ℕ) (S : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS : S.dim 0=r)
    (hwidthS : ∀ j,j≤S.depth+1 → S.dim j≤B) (idx : Fin r → Fin d),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=S.dim (S.depth+1)),
      T.depth=S.depth ∧
      (∀ j,j≤T.depth+1 → T.dim j≤ max d B) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤Real.sqrt ((r:ℝ)*(d:ℝ))*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S ∧
      ∀ (x : Fin d → ℝ) (i : Fin (S.dim (S.depth+1))),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i)=
          S.eval (fun j => x (idx (Fin.cast hinS j))) i := by
  /- @proof-region region.target-node.session.47c6b87d9d3e855f begin -/
  have zero_matOpNorm_entries : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C := statopia_math_node_892742872_b900c550.2.1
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
  have zero_project_ssnn : ∀ (d r B : ℕ) (S : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS : S.dim 0=r)
    (hwidthS : ∀ j,j≤S.depth+1 → S.dim j≤B) (idx : Fin r → Fin d),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=S.dim (S.depth+1)),
      T.depth=S.depth ∧
      (∀ j,j≤T.depth+1 → T.dim j≤ max d B) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤Real.sqrt ((r:ℝ)*(d:ℝ))*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S ∧
      ∀ (x : Fin d → ℝ) (i : Fin (S.dim (S.depth+1))),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i)=
          S.eval (fun j => x (idx (Fin.cast hinS j))) i := by
    intro d r B S hinS hwidthS idx
    classical
    let Pmat : Matrix (Fin r) (Fin d) ℝ := fun i j => if j=idx i then 1 else 0
    obtain ⟨P,hPin,hPout,hPd,hPw,hPrho,hPeval⟩ := zero_affine_ssnn d r Pmat (fun _ => 0)
    have hPnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Pmat≤Real.sqrt ((r:ℝ)*(d:ℝ)) := by
      have hh := zero_matOpNorm_entries r d Pmat 1 (by norm_num)
        (fun i j => by dsimp only [Pmat];split_ifs <;> norm_num)
      simpa only [mul_one] using hh
    obtain ⟨T,hTd,hTin,hTmid,hTout,hTdim1,hTdim2,hTw,hTrho,hTeval⟩ :=
      (native_cross_statopia_math_node_4042412331_12f7e441).1 P S (hPout.trans hinS.symm)
    have hin : T.dim 0=d := hTin.trans hPin
    have hrB : r≤B := by simpa [hinS] using hwidthS 0 (by omega)
    have hPwidth : (Finset.range (P.depth+2)).sup P.dim≤ max d B := by
      apply Finset.sup_le
      intro j hj
      exact (hPw j (by have := Finset.mem_range.mp hj;omega)).trans
        (max_le (le_max_left ..) (hrB.trans (le_max_right ..)))
    have hSwidth : (Finset.range (S.depth+2)).sup S.dim≤ max d B := by
      apply Finset.sup_le
      intro j hj
      exact (hwidthS j (by have := Finset.mem_range.mp hj;omega)).trans (le_max_right ..)
    have hSrho0 : 0≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    refine ⟨T,hin,hTout,by rw [hTd,hPd,zero_add],?_,?_,?_⟩
    · intro j hj
      exact (hTw j hj).trans (max_le hPwidth hSwidth)
    · exact hTrho.trans (mul_le_mul_of_nonneg_right (hPrho.trans hPnorm) hSrho0)
    · intro x i
      have hPformula : ∀ j : Fin (P.dim (P.depth+1)),
          P.eval (fun i => x (Fin.cast hPin i)) j=x (idx (Fin.cast hPout j)) := by
        intro j
        have he := hPeval x (Fin.cast hPout j)
        change P.eval (fun i => x (Fin.cast hPin i)) j=_ at he
        rw [he]
        simp [Pmat]
      have he := hTeval (fun j => x (Fin.cast hPin j)) i
      simpa only [hPformula] using he
  exact zero_project_ssnn
  /- @proof-region region.target-node.session.47c6b87d9d3e855f end -/

end

end Statlib.Imported

