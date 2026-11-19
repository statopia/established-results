import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1184929048_f0c4fdcc_0277b40b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1384054289_76350ddc_ccd98df4
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1722089645_39f9c5b0_8993734f
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2134118304_2d8237d7_a599245a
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
theorem statopia_math_node_2940310969_0452addf : ∀ (d l M : ℕ) (hd : 2≤d) (hM : 1≤M) (idx : Fin d)
    (c : Fin (2^l) → ℝ) (A C : ℝ) (hA : 0<A) (hC : 1≤C) (hc : ∀ a,|c a|≤A)
    (hSq : A^2≤C^2*(((2:ℝ)^l)⁻¹)^3),
    let ell : Fin 2 → ℕ := ![l,0]
    let g := (Real.rpow 2 ((2:ℝ)-1/2)*max 1 (2*C)*Real.exp (((2:ℝ)-1)/2+(3*2+1)*C^2/2))*
        (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)
    let ee := 9*(2:ℝ)^2*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)-1)
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan 2 ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd 2 M ∧
      (∀ j,j≤T.depth+1 → T.dim j≤10*d*2^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤Real.sqrt (d:ℝ)*(Real.sqrt 2*g) ∧
      ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-
          ∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x idx)|≤
            ee*A*(2:ℝ)^(-(2*(M:ℤ)))) ∧
        (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤A*(1+ee)) := by
  /- @proof-region region.target-node.session.6aabd1577710f195 begin -/
  have zero_phantom_tensor_identity : ∀ (l : ℕ) (c : Fin (2^l) → ℝ) (x : ℝ),
    let ell : Fin 2 → ℕ := ![l,0]
    (∑ a : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^2 / ∏ k, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) * c (a 0)) *
        ∏ k : Fin 2, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (![x,1/2] k)) =
    ∑ a : Fin (2^l), ((2:ℝ) / PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0) * c a * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x := statopia_math_node_2134118304_2d8237d7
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
          9*(2:ℝ)^2*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)-1)*A*(2:ℝ)^(-(2*(M:ℤ))) := statopia_math_node_1184929048_f0c4fdcc
  have zero_generic_tensor_bound : ∀ (r : ℕ) (hr : 1 ≤ r) (ell : Fin r → ℕ)
    (c : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a, |c a| ≤ A) (x : Fin r → ℝ),
    |∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^r / ∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k)| ≤ A := statopia_math_node_1384054289_76350ddc
  have zero_project_ssnn : ∀ (d r B : ℕ) (S : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hinS : S.dim 0=r)
    (hwidthS : ∀ j,j≤S.depth+1 → S.dim j≤B) (idx : Fin r → Fin d),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=S.dim (S.depth+1)),
      T.depth=S.depth ∧
      (∀ j,j≤T.depth+1 → T.dim j≤ max d B) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤Real.sqrt ((r:ℝ)*(d:ℝ))*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct S ∧
      ∀ (x : Fin d → ℝ) (i : Fin (S.dim (S.depth+1))),
        T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm i)=
          S.eval (fun j => x (idx (Fin.cast hinS j))) i := statopia_math_node_1722089645_39f9c5b0
  have zero_projected_phantom_scanner : ∀ (d l M : ℕ) (hd : 2≤d) (hM : 1≤M) (idx : Fin d)
    (c : Fin (2^l) → ℝ) (A C : ℝ) (hA : 0<A) (hC : 1≤C) (hc : ∀ a,|c a|≤A)
    (hSq : A^2≤C^2*(((2:ℝ)^l)⁻¹)^3),
    let ell : Fin 2 → ℕ := ![l,0]
    let g := (Real.rpow 2 ((2:ℝ)-1/2)*max 1 (2*C)*Real.exp (((2:ℝ)-1)/2+(3*2+1)*C^2/2))*
        (6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)
    let ee := 9*(2:ℝ)^2*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)-1)
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan 2 ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd 2 M ∧
      (∀ j,j≤T.depth+1 → T.dim j≤10*d*2^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤Real.sqrt (d:ℝ)*(Real.sqrt 2*g) ∧
      ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-
          ∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x idx)|≤
            ee*A*(2:ℝ)^(-(2*(M:ℤ)))) ∧
        (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤A*(1+ee)) := by
    intro d l M hd hM idx c A C hA hC hc hSq
    classical
    dsimp only
    let ell : Fin 2 → ℕ := ![l,0]
    obtain ⟨S,hSin,hSout,hSd,hSw,hSrho,hSerr⟩ := zero_phantom_scalar_scanner l M hM c A C hA hC hc hSq
    obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTeval⟩ := zero_project_ssnn d 1 80 S hSin hSw (fun _ => idx)
    have hP4 : 4≤2^d := by simpa using Nat.pow_le_pow_right (by norm_num : 1≤(2:ℕ)) hd
    have hDB : d≤10*d*2^d := by nlinarith
    have h80 : 80≤10*d*2^d := by nlinarith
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
    refine ⟨T,hin,hout.trans hSout,hTd.trans hSd,?_,?_,?_⟩
    · intro j hj
      exact (hTw j hj).trans (max_le hDB h80)
    · simpa only [Nat.cast_one,one_mul] using
        hTrho.trans (mul_le_mul_of_nonneg_left hSrho (Real.sqrt_nonneg _))
    · intro x hx
      let xx : Fin 1 → ℝ := fun _ => x idx
      have hxx : xx∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube 1 := fun _ => hx idx
      have hTformula := hTeval x (Fin.cast hSout.symm 0)
      change T.eval (fun j => x (Fin.cast hin j))
        (Fin.cast (hout.trans hSout).symm 0)=S.eval (fun j => xx (Fin.cast hSin j)) (Fin.cast hSout.symm 0) at hTformula
      rw [hTformula]
      have he := hSerr xx hxx
      refine ⟨he,?_⟩
      let cc : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ := fun a => c (a 0)
      have hF := zero_generic_tensor_bound 2 (by norm_num) ell cc A hA.le (fun a => hc _) (![x idx,1/2])
      have hp : (∑ a : ((k : Fin 2) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
          (((2:ℝ)^2/∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*cc a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (![x idx,1/2] k)) =
          ∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x idx) :=
        zero_phantom_tensor_identity l c (x idx)
      rw [hp] at hF
      have heps : (2:ℝ)^(-(2*(M:ℤ)))≤1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      have hErr0 : 0≤9*(2:ℝ)^2*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2)-1) := by
        have hh : (1:ℝ)≤(2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2) := one_le_pow₀ (by norm_num)
        exact mul_nonneg (by positivity) (by linarith)
      have he' := he.trans (by simpa using mul_le_mul_of_nonneg_left heps (mul_nonneg hErr0 hA.le))
      have htri := abs_add_le
        (S.eval (fun j => xx (Fin.cast hSin j)) (Fin.cast hSout.symm 0)-
          (∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x idx)))
        (∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a (x idx))
      rw [sub_add_cancel] at htri
      nlinarith
  exact zero_projected_phantom_scanner
  /- @proof-region region.target-node.session.6aabd1577710f195 end -/

end

end Statlib.Imported

