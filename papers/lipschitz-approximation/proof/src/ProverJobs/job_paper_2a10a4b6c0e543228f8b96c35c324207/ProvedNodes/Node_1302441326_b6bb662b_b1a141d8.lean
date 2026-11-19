import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3377776551_72f637f8_2546ee54
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3689910714_7c70fb81_4a8f5f7a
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
theorem statopia_math_node_1302441326_b6bb662b : ∀ (d M : ℕ) (hd : 2≤d) (hM : 1≤M)
    (E Ecap K R : ℝ) (hE : 0<E) (hEcap : E≤Ecap) (hK : 0≤K) (hR : 0≤R)
    (G : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinG : G.dim 0=d) (houtG : G.dim (G.depth+1)=1)
    (hwidthG : ∀ j,j≤G.depth+1 → G.dim j≤10*d*2^d) (hRhoG : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G≤R)
    (F : (Fin d → ℝ) → ℝ)
    (hGammaBound : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)|≤E*(1+K))
    (hGammaError : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)-F x|≤K*E*(2:ℝ)^(-(2*(M:ℤ))))
    (A : Finset (Fin d)) (eps : Fin d → Fin 2),
    let B := 10*d*2^d
    let W := B+d
    let Hc := Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Nc := Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Pc := (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))
    let GC := (Real.sqrt ((W:ℝ)*(d:ℝ))*Hc*Nc*Pc*Real.sqrt 2)*
      max 1 (Real.sqrt (B:ℝ))*max (Ecap*(1+K)) R
    let EC := K+2*(1+K)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1))
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
      T.depth=G.depth+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M ∧
      (∀ j,j≤T.depth+1 → T.dim j≤W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤GC ∧
      ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-
          F x*∏ j : Fin d,if j∈A then 1 else if eps j=0 then 1-x j else x j|≤
            EC*E*(2:ℝ)^(-(2*(M:ℤ))) := by
  /- @proof-region region.target-node.session.7fdd6c183d6aad17 begin -/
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
        (2*alpha)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1)*(2:ℝ)^(-(2*(M:ℤ)))) := statopia_math_node_3689910714_7c70fb81
  have zero_scalar_norm_cancel : ∀ (K G alpha t : ℝ)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (ha : 0 < alpha) (ht : 0 ≤ t),
    K*max 1 ((G/alpha)*t)*alpha ≤ K*max 1 t*max alpha G := statopia_math_node_3377776551_72f637f8.2.2.2.2
  have zero_uniform_endpoint_component : ∀ (d M : ℕ) (hd : 2≤d) (hM : 1≤M)
    (E Ecap K R : ℝ) (hE : 0<E) (hEcap : E≤Ecap) (hK : 0≤K) (hR : 0≤R)
    (G : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinG : G.dim 0=d) (houtG : G.dim (G.depth+1)=1)
    (hwidthG : ∀ j,j≤G.depth+1 → G.dim j≤10*d*2^d) (hRhoG : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G≤R)
    (F : (Fin d → ℝ) → ℝ)
    (hGammaBound : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)|≤E*(1+K))
    (hGammaError : ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
      |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)-F x|≤K*E*(2:ℝ)^(-(2*(M:ℤ))))
    (A : Finset (Fin d)) (eps : Fin d → Fin 2),
    let B := 10*d*2^d
    let W := B+d
    let Hc := Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Nc := Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Pc := (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))
    let GC := (Real.sqrt ((W:ℝ)*(d:ℝ))*Hc*Nc*Pc*Real.sqrt 2)*
      max 1 (Real.sqrt (B:ℝ))*max (Ecap*(1+K)) R
    let EC := K+2*(1+K)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1))
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
      T.depth=G.depth+1+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd (d+1) M ∧
      (∀ j,j≤T.depth+1 → T.dim j≤W) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤GC ∧
      ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-
          F x*∏ j : Fin d,if j∈A then 1 else if eps j=0 then 1-x j else x j|≤
            EC*E*(2:ℝ)^(-(2*(M:ℤ))) := by
    intro d M hd hM E Ecap K R hE hEcap hK hR G hinG houtG hwidthG hRhoG F hGammaBound hGammaError A eps
    classical
    dsimp only
    let B := 10*d*2^d
    let W := B+d
    let Hc := Real.sqrt (((2+d:ℕ):ℝ)*(W:ℝ))*Real.sqrt (((2+d:ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Nc := Real.sqrt (((2*(d+1):ℕ):ℝ)*((2+d:ℕ):ℝ))
    let Pc := (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))
    let alpha := E*(1+K)
    have hAlpha : 0<alpha := mul_pos hE (by linarith)
    have hBd : d≤B := by
      have hp : 1≤2^d := Nat.one_le_two_pow
      dsimp only [B]
      nlinarith [Nat.mul_le_mul_left d hp]
    have hB1 : 1≤B := (show 1≤d by omega).trans hBd
    let er : Fin B ≃ Fin d ⊕ Fin (B-d) :=
      (finCongr (Nat.add_sub_of_le hBd).symm).trans finSumFinEquiv.symm
    let eo : Fin B ≃ Fin 1 ⊕ Fin (B-1) :=
      (finCongr (Nat.add_sub_of_le hB1).symm).trans finSumFinEquiv.symm
    let ep : Fin W ≃ Fin B ⊕ Fin (W-B) :=
      (finCongr (Nat.add_sub_of_le (show B≤W by dsimp only [W];omega)).symm).trans finSumFinEquiv.symm
    obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTerr⟩ := zero_scalar_endpoint_product d B W M hd rfl hM
      G hinG houtG hwidthG alpha hAlpha hGammaBound A eps er eo ep (by dsimp only [W];omega)
    have hmaxW : max W (2*(10*(d+1)))=W := by
      have hp : 4≤2^d := by simpa using Nat.pow_le_pow_right (by norm_num : 1≤(2:ℕ)) hd
      have hmul := Nat.mul_le_mul_left d hp
      dsimp only [B,W]
      apply max_eq_left
      nlinarith
    have hGnonneg : 0≤PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G := by
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct
      exact Finset.prod_nonneg (fun j _ => by
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor
        apply Real.sSup_nonneg
        rintro y ⟨I,J,hI,hJ,rfl⟩
        unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
        split_ifs
        · exact norm_nonneg _
        · exact le_rfl)
    let Qc := Real.sqrt ((W:ℝ)*(d:ℝ))*Hc*Nc*Pc*Real.sqrt 2
    have hQc : 0≤Qc := by dsimp [Qc,Hc,Nc,Pc];positivity
    have hACap : alpha≤Ecap*(1+K) := mul_le_mul_of_nonneg_right hEcap (by linarith)
    refine ⟨T,hin,hout,hTd,?_,?_,?_⟩
    · intro j hj
      simpa only [hmaxW] using hTw j hj
    · calc
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T ≤
            (Real.sqrt ((W:ℝ)*(d:ℝ))*max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ)))*
              Hc*Nc*Pc*(Real.sqrt 2*alpha) := hTrho
        _ = Qc*max 1 ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G/alpha)*Real.sqrt (B:ℝ))*alpha := by dsimp only [Qc];ring
        _ ≤ Qc*max 1 (Real.sqrt (B:ℝ))*max alpha (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G) :=
          zero_scalar_norm_cancel Qc (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct G) alpha (Real.sqrt (B:ℝ))
            hQc hGnonneg hAlpha (Real.sqrt_nonneg _)
        _ ≤ Qc*max 1 (Real.sqrt (B:ℝ))*max (Ecap*(1+K)) R :=
          mul_le_mul_of_nonneg_left (max_le_max hACap hRhoG)
            (mul_nonneg hQc (le_trans zero_le_one (le_max_left ..)))
    · intro x hx
      let P : ℝ := ∏ j : Fin d,if j∈A then 1 else if eps j=0 then 1-x j else x j
      have hPentry : ∀ j : Fin d,(if j∈A then (1:ℝ) else if eps j=0 then 1-x j else x j)∈Set.Icc (0:ℝ) 1 := by
        intro j
        split_ifs <;> constructor <;> linarith [(hx j).1,(hx j).2]
      have hP0 : 0≤P := Finset.prod_nonneg (fun j _ => (hPentry j).1)
      have hP1 : P≤1 := Finset.prod_le_one (fun j _ => (hPentry j).1) (fun j _ => (hPentry j).2)
      have he0 : 0≤(2:ℝ)^(-(2*(M:ℤ))) := zpow_nonneg (by norm_num) _
      have hDiff : |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)*P-F x*P|≤
          K*E*(2:ℝ)^(-(2*(M:ℤ))) := by
        rw [← sub_mul,abs_mul,abs_of_nonneg hP0]
        have hh := mul_le_mul (hGammaError x hx) hP1 hP0 (mul_nonneg (mul_nonneg hK hE.le) he0)
        simpa only [mul_one] using hh
      have ht := hTerr x hx
      have htri := abs_sub_le
        (T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0))
        (G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)*P) (F x*P)
      calc
        _ ≤ |T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-
              G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)*P|+
            |G.eval (fun j => x (Fin.cast hinG j)) (Fin.cast houtG.symm 0)*P-F x*P| := htri
        _ ≤ (2*alpha)*(9*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md (d+1))-1)*(2:ℝ)^(-(2*(M:ℤ))))+
            K*E*(2:ℝ)^(-(2*(M:ℤ))) := add_le_add ht hDiff
        _ = _ := by dsimp only [alpha];ring
  exact zero_uniform_endpoint_component
  /- @proof-region region.target-node.session.7fdd6c183d6aad17 end -/

end

end Statlib.Imported

