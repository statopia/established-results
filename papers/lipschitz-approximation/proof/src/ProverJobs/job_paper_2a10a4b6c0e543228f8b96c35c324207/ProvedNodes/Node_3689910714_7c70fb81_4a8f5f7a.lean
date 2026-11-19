import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1886062556_e49e6636_f5886588
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_272859662_52043813_df9823a0
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_457446837_d72a8099_d046406b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_50643542_73101b92_06704531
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
theorem statopia_math_node_3689910714_7c70fb81 : ∀ (d B W M : ℕ) (hd : 2 ≤ d) (hW : W=B+d) (hM : 1 ≤ M)
    (G : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinG : G.dim 0 = d) (houtG : G.dim (G.depth+1) = 1)
    (hwidthG : ∀ j,j ≤ G.depth+1 → G.dim j ≤ B)
    (alpha : ℝ) (halpha : 0 < alpha)
    (hGbound : ∀ x : Fin d → ℝ,x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)| ≤ alpha)
    (A : Finset (Fin d)) (eps : Fin d → Fin 2)
    (er : Fin B ≃ Fin d ⊕ Fin (B-d))
    (eo : Fin B ≃ Fin 1 ⊕ Fin (B-1))
    (ep : Fin W ≃ Fin B ⊕ Fin (W-B)) (hTail : W-B=d),
    let Hc := Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Nc := Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Pc := (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = d) (hout : T.dim (T.depth+1) = 1),
      T.depth = G.depth+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M ∧
      (∀ j,j ≤ T.depth+1 → T.dim j ≤ max W (2*(10*(d+1)))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤
        (Real.sqrt ((W:ℝ)*(d:ℝ))*max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ)))*
          Hc*Nc*Pc*(Real.sqrt 2*alpha) ∧
      ∀ x : Fin d → ℝ,x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
          G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)*
            ∏ j : Fin d, (if j ∈ A then 1 else if eps j=0 then 1-x j else x j)| ≤
        (2*alpha)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
  /- @proof-region region.target-node.session.4e71a694435943b1 begin -/
  have zero_matOpNorm_entries : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm A ≤ Real.sqrt ((m:ℝ)*(n:ℝ))*C := statopia_math_node_892742872_b900c550.2.1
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
          (Fin.cast hout.symm (ep.symm (Sum.inr (Fin.cast hTail.symm j))))=x j) := statopia_math_node_1886062556_e49e6636
  have zero_relu_affine_ssnn : ∀ (m n : ℕ) (A : Matrix (Fin n) (Fin m) ℝ)
    (b : Fin n → ℝ) (C : ℝ) (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = m) (hout : T.dim (T.depth+1) = n),
      T.depth = 1 ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max m n) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤
        (Real.sqrt ((n:ℝ)*(m:ℝ))*C)*Real.sqrt ((n:ℝ)*(n:ℝ)) ∧
      ∀ (x : Fin m → ℝ) (i : Fin n),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i) =
          max ((∑ j, A i j*x j)+b i) 0 := statopia_math_node_457446837_d72a8099
  have zero_generic_product_readout : ∀ (n k m B M : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hM : 1 ≤ M)
    (S : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS : S.dim 0 = n)
    (hwidthS : ∀ j, j ≤ S.depth+1 → S.dim j ≤ B)
    (Nmat : Matrix (Fin (m*k)) (Fin (S.dim (S.depth+1))) ℝ)
    (bias : Fin (m*k) → ℝ) (a : Fin m → ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = n) (hout : T.dim (T.depth+1) = 1),
      T.depth = S.depth + PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd k M ∧
      (∀ j, j ≤ T.depth+1 → T.dim j ≤ max B (m*(10*k))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat *
        (6 * Real.sqrt (2 * Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k) *
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin m) => a j) ∧
      ∀ (x : Fin n → ℝ),
        let z : Fin (m*k) → ℝ := fun t =>
          (∑ q, Nmat t q * S.eval (fun j => x (Fin.cast hinS j)) q) + bias t
        (∀ t, z t ∈ Set.Icc (0:ℝ) 1) →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
            ∑ cop : Fin m, a cop * ∏ j : Fin k, z (finProdFinEquiv (cop,j))| ≤
          (∑ cop : Fin m, |a cop|) *
            (9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md k)-1)*(2:ℝ)^(-(2*(M:ℤ)))) := statopia_math_node_272859662_52043813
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
  have zero_scalar_endpoint_product : ∀ (d B W M : ℕ) (hd : 2 ≤ d) (hW : W=B+d) (hM : 1 ≤ M)
    (G : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinG : G.dim 0 = d) (houtG : G.dim (G.depth+1) = 1)
    (hwidthG : ∀ j,j ≤ G.depth+1 → G.dim j ≤ B)
    (alpha : ℝ) (halpha : 0 < alpha)
    (hGbound : ∀ x : Fin d → ℝ,x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)| ≤ alpha)
    (A : Finset (Fin d)) (eps : Fin d → Fin 2)
    (er : Fin B ≃ Fin d ⊕ Fin (B-d))
    (eo : Fin B ≃ Fin 1 ⊕ Fin (B-1))
    (ep : Fin W ≃ Fin B ⊕ Fin (W-B)) (hTail : W-B=d),
    let Hc := Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Nc := Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Pc := (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0 = d) (hout : T.dim (T.depth+1) = 1),
      T.depth = G.depth+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M ∧
      (∀ j,j ≤ T.depth+1 → T.dim j ≤ max W (2*(10*(d+1)))) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤
        (Real.sqrt ((W:ℝ)*(d:ℝ))*max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ)))*
          Hc*Nc*Pc*(Real.sqrt 2*alpha) ∧
      ∀ x : Fin d → ℝ,x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
          G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)*
            ∏ j : Fin d, (if j ∈ A then 1 else if eps j=0 then 1-x j else x j)| ≤
        (2*alpha)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1)*(2:ℝ)^(-(2*(M:ℤ)))) := by
    intro d B W M hd hW hM G hinG houtG hwidthG alpha halpha hGbound A eps er eo ep hTail
    classical
    dsimp only
    have hBd : d ≤ B := by simpa [hinG] using hwidthG 0 (by omega)
    have h2dW : 2+d ≤ W := by omega
    obtain ⟨C,hCin,hCout,hCd,hCw,hCrho,hCeval⟩ :=
      zero_carry_signed_scalar d B W (by omega) hW G hinG houtG hwidthG alpha halpha er eo ep hTail
    let ev : Fin (2+d) ≃ Fin 2 ⊕ Fin d := finSumFinEquiv.symm
    let old : Fin W := ep.symm (Sum.inl (eo.symm (Sum.inl 0)))
    let inp : Fin d → Fin W := fun j => ep.symm (Sum.inr (Fin.cast hTail.symm j))
    let H : Matrix (Fin (2+d)) (Fin W) ℝ := fun i q => match ev i with
      | Sum.inl sig => if q=old then (if sig=0 then 1 else -1) else 0
      | Sum.inr j => if q=inp j then 1 else 0
    have hHentry : ∀ i q,|H i q| ≤ 1 := by
      intro i q
      dsimp only [H]
      cases hh : ev i with
      | inl sig => simp only [hh]; split_ifs <;> norm_num
      | inr j => simp only [hh]; split_ifs <;> norm_num
    obtain ⟨R0,hR0in,hR0out,hR0d,hR0w,hR0rho,hR0eval⟩ :=
      zero_relu_affine_ssnn W (2+d) H (fun _ => 0) 1 (by norm_num) hHentry
    obtain ⟨R,hRd,hRin,hRmid,hRout,hRdim1,hRdim2,hRw,hRrho,hReval⟩ :=
      (native_cross_statopia_math_node_4042412331_12f7e441).1 C R0 (hCout.trans hR0in.symm)
    have hinR : R.dim 0 = d := hRin.trans hCin
    have houtR : R.dim (R.depth+1) = 2+d := hRout.trans hR0out
    have hdR : R.depth = G.depth+1 := by rw [hRd,hCd,hR0d]
    have hCwidth : (Finset.range (C.depth+2)).sup C.dim ≤ W := by
      apply Finset.sup_le
      intro j hj
      exact hCw j (by have := Finset.mem_range.mp hj; omega)
    have hR0width : (Finset.range (R0.depth+2)).sup R0.dim ≤ W := by
      apply Finset.sup_le
      intro j hj
      exact (hR0w j (by have := Finset.mem_range.mp hj; omega)).trans (max_le le_rfl h2dW)
    have hRwidth : ∀ j,j ≤ R.depth+1 → R.dim j ≤ W := by
      intro j hj
      exact (hRw j hj).trans (max_le hCwidth hR0width)
    have hrhoNonneg : ∀ X : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct X := by
      intro X
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    have hRrhobound : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct R ≤
        (Real.sqrt ((W:ℝ)*(d:ℝ))*max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ)))*
          (Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))) := by
      have hh : 0 ≤ Real.sqrt ((W:ℝ)*(d:ℝ))*max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ)) :=
        mul_nonneg (Real.sqrt_nonneg _) (le_trans zero_le_one (le_max_left ..))
      simpa only [mul_one] using hRrho.trans (mul_le_mul hCrho hR0rho (hrhoNonneg R0) hh)
    have hRevalSig : ∀ x : Fin d → ℝ,x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ sig : Fin 2,
        R.eval (fun j => x (Fin.cast hinR j))
          (Fin.cast houtR.symm (ev.symm (Sum.inl sig))) =
          max ((if sig=0 then 1 else -1)*
            (G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)/alpha)) 0 := by
      intro x hx sig
      have he := hReval (fun j => x (Fin.cast hCin j))
        (Fin.cast hR0out.symm (ev.symm (Sum.inl sig)))
      have hrelu := hR0eval (fun j => C.eval (fun j => x (Fin.cast hCin j)) (Fin.cast hCout.symm j))
        (ev.symm (Sum.inl sig))
      change R.eval (fun j => x (Fin.cast hinR j)) (Fin.cast houtR.symm (ev.symm (Sum.inl sig))) =
        R0.eval (fun q => C.eval (fun j => x (Fin.cast hCin j))
          (Fin.cast hCout.symm (Fin.cast hR0in q))) (Fin.cast hR0out.symm (ev.symm (Sum.inl sig))) at he
      rw [hrelu] at he
      rw [he]
      simp only [H,Equiv.apply_symm_apply,add_zero]
      rw [Finset.sum_eq_single old]
      · simp only [ite_true]
        rw [(hCeval x hx).1]
      · intro q _ hq
        simp [hq]
      · simp
    have hRevalX : ∀ x : Fin d → ℝ,x ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d → ∀ j : Fin d,
        R.eval (fun q => x (Fin.cast hinR q))
          (Fin.cast houtR.symm (ev.symm (Sum.inr j)))=x j := by
      intro x hx j
      have he := hReval (fun j => x (Fin.cast hCin j))
        (Fin.cast hR0out.symm (ev.symm (Sum.inr j)))
      have hrelu := hR0eval (fun j => C.eval (fun j => x (Fin.cast hCin j)) (Fin.cast hCout.symm j))
        (ev.symm (Sum.inr j))
      change R.eval (fun q => x (Fin.cast hinR q)) (Fin.cast houtR.symm (ev.symm (Sum.inr j))) =
        R0.eval (fun q => C.eval (fun q => x (Fin.cast hCin q))
          (Fin.cast hCout.symm (Fin.cast hR0in q))) (Fin.cast hR0out.symm (ev.symm (Sum.inr j))) at he
      rw [hrelu] at he
      rw [he]
      simp only [H,Equiv.apply_symm_apply,add_zero]
      rw [Finset.sum_eq_single (inp j)]
      · simp only [ite_true,one_mul]
        rw [(hCeval x hx).2 j,max_eq_left (hx j).1]
      · intro q _ hq
        simp [hq]
      · simp
    let col : Fin 2 → Fin (d+1) → Option (Fin (2+d)) := fun cop slot =>
      Fin.cases (some (ev.symm (Sum.inl cop)))
        (fun j => if j∈A then none else some (ev.symm (Sum.inr j))) slot
    let val : Fin 2 → Fin (d+1) → ℝ := fun cop slot =>
      Fin.cases 1 (fun j => if j∈A then 0 else if eps j=0 then -1 else 1) slot
    let bs : Fin 2 → Fin (d+1) → ℝ := fun cop slot =>
      Fin.cases 0 (fun j => if j∈A then 1 else if eps j=0 then 1 else 0) slot
    let Nmat : Matrix (Fin (2*(d+1))) (Fin (R.dim (R.depth+1))) ℝ := fun t q =>
      let pair := finProdFinEquiv.symm t
      if col pair.1 pair.2 = some (Fin.cast houtR q) then val pair.1 pair.2 else 0
    let bmat : Fin (2*(d+1)) → ℝ := fun t =>
      let pair := finProdFinEquiv.symm t
      bs pair.1 pair.2
    let aa : Fin 2 → ℝ := fun cop => if cop=0 then alpha else -alpha
    have hNentry : ∀ t q,|Nmat t q| ≤ 1 := by
      intro t q
      dsimp only [Nmat]
      split_ifs
      · dsimp only [val]
        refine Fin.cases ?_ (fun j => ?_) (finProdFinEquiv.symm t).2
        · norm_num
        · simp only [Fin.cases_succ]
          split_ifs <;> norm_num
      · norm_num
    have hNnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm Nmat ≤ Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ)) := by
      have hh := zero_matOpNorm_entries (2*(d+1)) (R.dim (R.depth+1)) Nmat 1 (by norm_num) hNentry
      simpa only [houtR,mul_one] using hh
    have hAnorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm (fun (_:Fin 1) (j:Fin 2) => aa j) ≤ Real.sqrt 2*alpha := by
      have hh := zero_matOpNorm_entries 1 2 (fun (_:Fin 1) (j:Fin 2) => aa j) alpha halpha.le
        (fun _ j => by dsimp only [aa]; split_ifs <;> simp [abs_of_pos halpha])
      simpa only [Nat.cast_one,Nat.cast_ofNat,one_mul] using hh
    obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTerr⟩ :=
      zero_generic_product_readout d (d+1) 2 W M (by omega) (by norm_num) hM R hinR hRwidth Nmat bmat aa
    refine ⟨T,hin,hout,?_,hTw,?_,?_⟩
    · rw [hTd,hdR]
    · have hp : 0 ≤ (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)) := by positivity
      have hNb : 0 ≤ Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ)) := Real.sqrt_nonneg _
      have hRb : 0 ≤ (Real.sqrt ((W:ℝ)*(d:ℝ))*max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ)))*
          (Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))) := by
        positivity
      exact hTrho.trans (mul_le_mul (mul_le_mul_of_nonneg_right
        (mul_le_mul hRrhobound hNnorm (norm_nonneg _) hRb) hp)
        hAnorm (norm_nonneg _) (mul_nonneg (mul_nonneg hRb hNb) hp))
    · intro x hx
      let z : Fin (2*(d+1)) → ℝ := fun t =>
        (∑ q,Nmat t q*R.eval (fun j => x (Fin.cast hinR j)) q)+bmat t
      have hZ : ∀ cop : Fin 2,∀ slot : Fin (d+1),
          z (finProdFinEquiv (cop,slot)) =
            Fin.cases (max ((if cop=0 then 1 else -1)*
              (G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)/alpha)) 0)
              (fun j => if j∈A then 1 else if eps j=0 then 1-x j else x j) slot := by
        intro cop slot
        dsimp only [z,Nmat,bmat]
        simp only [Equiv.symm_apply_apply]
        refine Fin.cases ?_ (fun j => ?_) slot
        · dsimp only [col,val,bs,Fin.cases_zero]
          have hs : (∑ q, (if some (ev.symm (Sum.inl cop)) = some (Fin.cast houtR q) then (1:ℝ) else 0)*
              R.eval (fun j => x (Fin.cast hinR j)) q) =
              R.eval (fun j => x (Fin.cast hinR j)) (Fin.cast houtR.symm (ev.symm (Sum.inl cop))) := by
            rw [Finset.sum_eq_single (Fin.cast houtR.symm (ev.symm (Sum.inl cop)))]
            · simp
            · intro q _ hq
              have hn : ev.symm (Sum.inl cop) ≠ Fin.cast houtR q := by
                intro hh
                apply hq
                exact Fin.ext (congrArg Fin.val hh).symm
              simp [hn]
            · simp
          rw [hs,add_zero,hRevalSig x hx cop]
        · dsimp only [col,val,bs,Fin.cases_succ]
          by_cases hj : j∈A
          · simp [hj]
          · simp only [hj,ite_false]
            have hs : (∑ q,(if some (ev.symm (Sum.inr j)) = some (Fin.cast houtR q) then
                (if eps j=0 then (-1:ℝ) else 1) else 0)*
                  R.eval (fun j => x (Fin.cast hinR j)) q) =
                (if eps j=0 then (-1:ℝ) else 1)*x j := by
              rw [Finset.sum_eq_single (Fin.cast houtR.symm (ev.symm (Sum.inr j)))]
              · simp only [Fin.cast_cast,Fin.cast_eq_self,ite_true]
                rw [hRevalX x hx j]
              · intro q _ hq
                have hn : ev.symm (Sum.inr j) ≠ Fin.cast houtR q := by
                  intro hh
                  apply hq
                  exact Fin.ext (congrArg Fin.val hh).symm
                simp [hn]
              · simp
            rw [hs]
            split_ifs <;> ring
      have hZrange : ∀ t,z t ∈ Set.Icc (0:ℝ) 1 := by
        intro t
        let cop := (finProdFinEquiv.symm t).1
        let slot := (finProdFinEquiv.symm t).2
        have ht : finProdFinEquiv (cop,slot)=t := finProdFinEquiv.apply_symm_apply t
        rw [← ht,hZ]
        refine Fin.cases ?_ (fun j => ?_) slot
        · have hu : |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)/alpha| ≤ 1 := by
            rw [abs_div,abs_of_pos halpha]
            exact (div_le_one halpha).2 (hGbound x hx)
          refine ⟨le_max_right ..,max_le ?_ (by norm_num)⟩
          split_ifs <;> nlinarith [(abs_le.mp hu).1,(abs_le.mp hu).2]
        · simp only [Fin.cases_succ]
          by_cases hj:j∈A
          · simp [hj]
          · simp only [hj,ite_false]
            split_ifs <;> constructor <;> linarith [(hx j).1,(hx j).2]
      have he := hTerr x hZrange
      have hprod : (∑ cop : Fin 2,aa cop*∏ slot : Fin (d+1),z (finProdFinEquiv (cop,slot))) =
          G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)*
            ∏ j : Fin d,(if j∈A then 1 else if eps j=0 then 1-x j else x j) := by
        simp_rw [hZ]
        simp only [Fin.prod_univ_succ,Fin.cases_zero,Fin.cases_succ,Fin.sum_univ_two,aa]
        simp only [ite_true,show ¬((1:Fin 2)=0) by decide,ite_false,one_mul,neg_one_mul]
        have hmax : ∀ u : ℝ,max u 0-max (-u) 0=u := by
          intro u
          by_cases hu:0≤u
          · rw [max_eq_left hu,max_eq_right (by linarith)];ring
          · rw [max_eq_right (by linarith),max_eq_left (by linarith)];ring
        have hg := hmax (G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)/alpha)
        have hcancel : alpha*(G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)/alpha) =
            G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0) := by field_simp
        linear_combination (alpha*(∏ j : Fin d,(if j∈A then 1 else if eps j=0 then 1-x j else x j)))*hg +
          (∏ j : Fin d,(if j∈A then 1 else if eps j=0 then 1-x j else x j))*hcancel
      have hsumA : (∑ cop : Fin 2,|aa cop|)=2*alpha := by
        simp [Fin.sum_univ_two,aa,abs_of_pos halpha]
        ring
      change |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0) -
        (∑ cop : Fin 2,aa cop*∏ slot : Fin (d+1),z (finProdFinEquiv (cop,slot)))| ≤ _ at he
      rw [hprod,hsumA] at he
      exact he
  exact zero_scalar_endpoint_product
  /- @proof-region region.target-node.session.4e71a694435943b1 end -/

end

end Statlib.Imported

