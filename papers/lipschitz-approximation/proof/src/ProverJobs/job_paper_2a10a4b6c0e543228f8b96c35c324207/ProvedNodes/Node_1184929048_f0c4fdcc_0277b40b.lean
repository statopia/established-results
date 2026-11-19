import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2134118304_2d8237d7_a599245a
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3410121644_048b54c9_43b0787c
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
theorem statopia_math_node_1184929048_f0c4fdcc : ∀ (l M : ℕ) (hM : 1 ≤ M) (c : Fin (2^l) → ℝ) (A C : ℝ)
    (hA : 0 < A) (hC : 1 ≤ C) (hc : ∀ a, |c a| ≤ A)
    (hSq : A^2 ≤ C^2 * (((2:ℝ)^l)⁻¹)^3),
    let ell : Fin 2 → ℕ := ![l,0]
    let G : ℝ :=
      (Real.rpow 2 ((2:ℝ)-1/2)*max 1 (2*C)*Real.exp (((2:ℝ)-1)/2+(3*2+1)*C^2/2))*
        (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = 1) (hout : T.dim (T.depth+1) = 1),
      T.depth = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan 2 ell + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd 2 M ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ 80) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.sqrt 2 * G ∧
      ∀ x : Fin 1 → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube 1 →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
          ∑ a : Fin (2^l), ((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x 0)| ≤
          9*(2:ℝ)^2*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)-1)*A*(2:ℝ)^(-(2*(M:ℤ))) := by
  /- @proof-region region.target-node.session.d72f773b5379b9be begin -/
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
  have zero_generic_scalar_scanner : ∀ (d : ℕ) (hd : 2 ≤ d) (ell : Fin d → ℕ)
    (c : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A C : ℝ)
    (hC : 1 ≤ C) (hc : ∀ a, |c a| ≤ A)
    (hSq : ∀ q : Fin d, A^2 ≤ C^2 * (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^2 * ∏ k : Fin d, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)
    (D : ℕ) (hD : 1 ≤ D) (hA : 0 < A),
    let F : (Fin d → ℝ) → ℝ := fun x =>
      ∑ a : ((k : Fin d) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
        (((2:ℝ)^d / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * c a) * ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k);
    let G : ℝ :=
      (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * C) *
          Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * C ^ 2 / 2)) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md d)
    ∃ (Theta' : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : Theta'.dim 0 = d)
      (hout : Theta'.dim (Theta'.depth + 1) = 1),
      Theta'.depth = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan d ell + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md d * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd d D ∧
        (∀ j : ℕ, j ≤ Theta'.depth + 1 → Theta'.dim j ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Wd d) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Theta' ≤ G ∧
        0 < G ∧
        (∀ x : Fin d → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
          |Theta'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm 0) -
              F x| ≤
            9 * (2 : ℝ) ^ d * ((2.1 : ℝ) ^ (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md d) - 1) * A *
              (2 : ℝ) ^ (-(2 * (D : ℤ)))) ∧
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.InSSNNClass d (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DlD d ell D) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Wd d) G
          (fun x => Theta'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm 0)) := statopia_math_node_3410121644_048b54c9
  have zero_phantom_tensor_identity : ∀ (l : ℕ) (c : Fin (2^l) → ℝ) (x : ℝ),
    let ell : Fin 2 → ℕ := ![l,0]
    (∑ a : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^2 / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * c (a 0)) *
        ∏ k : Fin 2, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (![x,1/2] k)) =
    ∑ a : Fin (2^l), ((2:ℝ) / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0) * c a * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x := statopia_math_node_2134118304_2d8237d7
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
  have zero_phantom_scalar_scanner : ∀ (l M : ℕ) (hM : 1 ≤ M) (c : Fin (2^l) → ℝ) (A C : ℝ)
    (hA : 0 < A) (hC : 1 ≤ C) (hc : ∀ a, |c a| ≤ A)
    (hSq : A^2 ≤ C^2 * (((2:ℝ)^l)⁻¹)^3),
    let ell : Fin 2 → ℕ := ![l,0]
    let G : ℝ :=
      (Real.rpow 2 ((2:ℝ)-1/2)*max 1 (2*C)*Real.exp (((2:ℝ)-1)/2+(3*2+1)*C^2/2))*
        (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = 1) (hout : T.dim (T.depth+1) = 1),
      T.depth = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan 2 ell + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd 2 M ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ 80) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ Real.sqrt 2 * G ∧
      ∀ x : Fin 1 → ℝ, x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube 1 →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
          ∑ a : Fin (2^l), ((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x 0)| ≤
          9*(2:ℝ)^2*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)-1)*A*(2:ℝ)^(-(2*(M:ℤ))) := by
    intro l M hM c A C hA hC hc hSq
    classical
    dsimp only
    let ell : Fin 2 → ℕ := ![l,0]
    let cc : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ := fun a => c (a 0)
    have ht : 0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0 := by unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK; positivity
    have ht1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0 ≤ 1 := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK
      simpa using inv_le_one_of_one_le₀ (show (1:ℝ) ≤ ((2:ℕ)^l:ℝ) from by exact_mod_cast Nat.one_le_two_pow (n:=l))
    have hBudget : ∀ q : Fin 2, A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^2*∏ k : Fin 2,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k := by
      intro q
      have h0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0 = ((2:ℝ)^l)⁻¹ := by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,ell]
      have h1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 1 = 1 := by norm_num [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,ell]
      fin_cases q
      · change A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)^2*(∏ k : Fin 2,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)
        rw [Fin.prod_univ_two,h0,h1]
        convert hSq using 1 <;> ring
      · change A^2 ≤ C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 1)^2*(∏ k : Fin 2,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)
        rw [Fin.prod_univ_two,h1,one_pow,mul_one,h0]
        have ht2 : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)^2 ≤ 1 := by nlinarith
        have ht3 : (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)^3 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0 := by nlinarith [mul_le_mul_of_nonneg_left ht2 ht.le]
        apply hSq.trans
        rw [← h0]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ht3 (sq_nonneg C)
    obtain ⟨S,hSin,hSout,hSd,hSw,hSrho,hGpos,hSerr,hSclass⟩ :=
      zero_generic_scalar_scanner 2 (by norm_num) ell cc A C hC (fun a => hc _) hBudget M hM hA
    let E : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => if i=0 then 1 else 0
    let b : Fin 2 → ℝ := fun i => if i=0 then 0 else 1/2
    obtain ⟨P,hPin,hPout,hPd,hPw,hPrho,hPeval⟩ := zero_affine_ssnn 1 2 E b
    have hEnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm E ≤ Real.sqrt 2 := by
      have hh := zero_matOpNorm_entries 2 1 E 1 (by norm_num)
        (fun i j => by dsimp only [E]; split_ifs <;> norm_num)
      simpa using hh
    have hW80 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Wd 2 = 80 := by norm_num [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Wd]
    have hPwidth : (Finset.range (P.depth+2)).sup P.dim ≤ 80 := by
      apply Finset.sup_le
      intro j hj
      exact (hPw j (by have := Finset.mem_range.mp hj; omega)).trans (by norm_num)
    have hSwidth : (Finset.range (S.depth+2)).sup S.dim ≤ 80 := by
      apply Finset.sup_le
      intro j hj
      rw [← hW80]
      exact hSw j (by have := Finset.mem_range.mp hj; omega)
    obtain ⟨T,hTd,hTin,hTmid,hTout,hTdim1,hTdim2,hTw,hTrho,hTeval⟩ :=
      (native_cross_statopia_math_node_4042412331_12f7e441).1 P S (hPout.trans hSin.symm)
    have hin : T.dim 0 = 1 := hTin.trans hPin
    have hout : T.dim (T.depth+1) = 1 := hTout.trans hSout
    have hSnonneg : 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    refine ⟨T,hin,hout,?_,?_,?_,?_⟩
    · rw [hTd,hPd,zero_add,hSd]
    · intro j hj
      exact (hTw j hj).trans (max_le hPwidth hSwidth)
    · exact hTrho.trans (mul_le_mul (hPrho.trans hEnorm) hSrho hSnonneg (Real.sqrt_nonneg _))
    · intro x hx
      let xx : Fin 2 → ℝ := ![x 0,1/2]
      have hxx : xx ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube 2 := by
        intro i
        fin_cases i
        · exact hx 0
        · norm_num [xx]
      have hPformula : ∀ j : Fin (P.dim (P.depth+1)),
          P.eval (fun i => x (Fin.cast hPin i)) j = xx (Fin.cast hPout j) := by
        intro j
        have he := hPeval x (Fin.cast hPout j)
        change P.eval (fun i => x (Fin.cast hPin i)) j = _ at he
        rw [he]
        generalize hz : Fin.cast hPout j = z
        fin_cases z <;> simp [E,b,xx]
      have hTformula : T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) =
          S.eval (fun j => xx (Fin.cast hSin j)) (Fin.cast hSout.symm 0) := by
        have he := hTeval (fun j => x (Fin.cast hPin j)) (Fin.cast hSout.symm 0)
        simpa only [hPformula] using he
      have he := hSerr xx hxx
      have hphantom := zero_phantom_tensor_identity l c (x 0)
      have hF : (fun z : Fin 2 → ℝ =>
        ∑ a : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
          (((2:ℝ)^2 / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * cc a) * ∏ k : Fin 2,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (z k)) xx =
        ∑ a : Fin (2^l), ((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x 0) := hphantom
      rw [hF] at he
      rw [hTformula]
      exact he
  exact zero_phantom_scalar_scanner
  /- @proof-region region.target-node.session.d72f773b5379b9be end -/

end

end Statlib.Imported

