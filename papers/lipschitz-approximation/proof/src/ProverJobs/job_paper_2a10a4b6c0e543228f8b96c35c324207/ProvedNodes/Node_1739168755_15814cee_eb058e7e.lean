import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1883598904_09a8430f_587eae49
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1887520820_38ec9236_87768cdb
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2903396504_42933b2c_a32a194a
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2940310969_0452addf_f925e348
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3377776551_72f637f8_2546ee54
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
theorem statopia_math_node_1739168755_15814cee : ∀ (d r : ℕ) (hd : 2≤d) (hrd : r≤d) (C : ℝ) (hC : 1≤C),
    ∃ cc gg : ℝ,1≤cc ∧ 1≤gg ∧
      ∀ (ell : Fin r → ℕ) (idx : Fin r → Fin d)
        (coef : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (E : ℝ) (hE : 0<E)
        (hc : ∀ a,|coef a|≤E)
        (hOne : r=1 → ∀ q : Fin r,E^2≤C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^3)
        (hMany : 2≤r → ∀ q : Fin r,E^2≤C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^2*∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)
        (M : ℕ) (hM : 1≤M),
        let F : (Fin d → ℝ) → ℝ := fun x => ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
          coef a*∏ k : Fin r,max (1-|(2:ℝ)^(ell k+1)*x (idx k)-((2:ℝ)*((a k).val:ℝ)+1)|) 0
        ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
          (T.depth:ℝ)≤cc*(1+(M:ℝ)+(∏ k : Fin r,(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k:ℝ))) ∧
          (∀ j,j≤T.depth+1 → T.dim j≤10*d*2^d) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤gg ∧
          ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
            (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-F x|≤cc*E*(2:ℝ)^(-(2*(M:ℤ)))) ∧
            (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤E*(1+cc)) := by
  /- @proof-region region.target-node.session.3f44599afa2e62bc begin -/
  have zero_scanner_total_depth_bound : ∀ (r M : ℕ) (ell : Fin r → ℕ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd r M ≤
      (2*r+6+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*(1+(Int.ceil (Real.logb 2 (90*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r)-1)))).toNat))*
        (1+M+∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) := statopia_math_node_3377776551_72f637f8.2.1
  have zero_projected_scalar_scanner : ∀ (d r M : ℕ) (hr : 2≤r) (hrd : r≤d) (hM : 1≤M)
    (ell : Fin r → ℕ) (idx : Fin r → Fin d)
    (c : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A C : ℝ)
    (hA : 0<A) (hC : 1≤C) (hc : ∀ a,|c a|≤A)
    (hSq : ∀ q : Fin r,A^2≤C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^2*∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k),
    let F : (Fin d → ℝ) → ℝ := fun x =>
      ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
        (((2:ℝ)^r/∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x (idx k))
    let g := (Real.rpow 2 ((r:ℝ)-1/2)*max 1 (2*C)*
      Real.exp (((r:ℝ)-1)/2+(3*(r:ℝ)+1)*C^2/2))*(6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r)
    let e := 9*(2:ℝ)^r*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r)-1)
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
      T.depth=PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd r M ∧
      (∀ j,j≤T.depth+1 → T.dim j≤10*d*2^d) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤Real.sqrt ((r:ℝ)*(d:ℝ))*g ∧
      ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
        (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-F x|≤e*A*(2:ℝ)^(-(2*(M:ℤ)))) ∧
        (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤A*(1+e)) := statopia_math_node_1887520820_38ec9236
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
        (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤A*(1+ee)) := statopia_math_node_2940310969_0452addf
  have zero_constant_ssnn : ∀ (d : ℕ) (hd : 1≤d) (v : ℝ),
    ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
      T.depth=0 ∧ (∀ j,j≤T.depth+1 → T.dim j≤d) ∧ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T=0 ∧
      ∀ x : Fin d → ℝ,T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)=v := statopia_math_node_1883598904_09a8430f
  have zero_generic_tensor_unit_identity : ∀ (r : ℕ) (hr : 1≤r) (ell : Fin r → ℕ)
    (c : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin r → ℝ),
    (∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^r/∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k)) =
    ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c a*∏ k : Fin r,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 := statopia_math_node_2903396504_42933b2c.1
  have zero_phantom_unit_identity : ∀ (l : ℕ) (c : Fin (2^l) → ℝ) (x : ℝ),
    let ell : Fin 2 → ℕ := ![l,0]
    (∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x) =
    ∑ a : Fin (2^l),c a*max (1-|(2:ℝ)^(l+1)*x-((2:ℝ)*(a.val:ℝ)+1)|) 0 := statopia_math_node_2903396504_42933b2c.2.1
  have zero_one_axis_unit_identity : ∀ (ell : Fin 1 → ℕ)
    (c : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin 1 → ℝ),
    let E : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) ≃ Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0) := Equiv.piUnique _
    (∑ b : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c b*∏ k : Fin 1,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((b k).val:ℝ)+1)|) 0) =
    ∑ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0),c (E.symm a)*
      max (1-|(2:ℝ)^(ell 0+1)*x 0-((2:ℝ)*(a.val:ℝ)+1)|) 0 := statopia_math_node_2903396504_42933b2c.2.2.1
  have zero_zero_axis_unit_identity : ∀ (ell : Fin 0 → ℕ)
    (c : ((k : Fin 0) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin 0 → ℝ),
    (∑ b : ((k : Fin 0) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c b*∏ k : Fin 0,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((b k).val:ℝ)+1)|) 0) =
      c (fun k => Fin.elim0 k) := statopia_math_node_2903396504_42933b2c.2.2.2
  have zero_axis_profiles_fixed : ∀ (d r : ℕ) (hd : 2≤d) (hrd : r≤d) (C : ℝ) (hC : 1≤C),
    ∃ cc gg : ℝ,1≤cc ∧ 1≤gg ∧
      ∀ (ell : Fin r → ℕ) (idx : Fin r → Fin d)
        (coef : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (E : ℝ) (hE : 0<E)
        (hc : ∀ a,|coef a|≤E)
        (hOne : r=1 → ∀ q : Fin r,E^2≤C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^3)
        (hMany : 2≤r → ∀ q : Fin r,E^2≤C^2*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell q)^2*∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)
        (M : ℕ) (hM : 1≤M),
        let F : (Fin d → ℝ) → ℝ := fun x => ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
          coef a*∏ k : Fin r,max (1-|(2:ℝ)^(ell k+1)*x (idx k)-((2:ℝ)*((a k).val:ℝ)+1)|) 0
        ∃ (T : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hin : T.dim 0=d) (hout : T.dim (T.depth+1)=1),
          (T.depth:ℝ)≤cc*(1+(M:ℝ)+(∏ k : Fin r,(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k:ℝ))) ∧
          (∀ j,j≤T.depth+1 → T.dim j≤10*d*2^d) ∧
          PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤gg ∧
          ∀ x : Fin d → ℝ,x∈PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.unitCube d →
            (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)-F x|≤cc*E*(2:ℝ)^(-(2*(M:ℤ)))) ∧
            (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤E*(1+cc)) := by
    intro d r hd hrd C hC
    classical
    let gc : ℕ → ℝ := fun n => (Real.rpow 2 ((n:ℝ)-1/2)*max 1 (2*C)*
      Real.exp (((n:ℝ)-1)/2+(3*(n:ℝ)+1)*C^2/2))*(6*Real.sqrt (2*Real.exp 1))^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md n)
    let ec : ℕ → ℝ := fun n => 9*(2:ℝ)^n*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md n)-1)
    let dc : ℕ → ℕ := fun n => 2*n+6+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md n*(1+(Int.ceil (Real.logb 2 (90*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md n)-1)))).toNat)
    have hGpos : ∀ n : ℕ,0≤gc n := by intro n;dsimp [gc];positivity
    have hEC : ∀ n : ℕ,0≤ec n := by
      intro n
      have hh : (1:ℝ)≤(2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md n) := one_le_pow₀ (by norm_num)
      exact mul_nonneg (by positivity) (by linarith)
    by_cases hr0 : r=0
    · subst r
      refine ⟨1,1,le_rfl,le_rfl,?_⟩
      intro ell idx coef E hE hc hOne hMany M hM
      dsimp only
      obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTeval⟩ := zero_constant_ssnn d (by omega) (coef (fun k => Fin.elim0 k))
      refine ⟨T,hin,hout,?_,?_,?_,?_⟩
      · rw [hTd]
        norm_num
        positivity
      · intro j hj
        have hp : 1≤2^d := Nat.one_le_two_pow
        exact (hTw j hj).trans (by nlinarith [Nat.mul_le_mul_left d hp])
      · rw [hTrho]
        norm_num
      · intro x hx
        rw [hTeval]
        have hp := zero_zero_axis_unit_identity ell coef (fun k => x (idx k))
        rw [hp]
        constructor
        · simp only [sub_self,abs_zero]
          positivity
        · have hh := hc (fun k => Fin.elim0 k)
          nlinarith
    · by_cases hr1 : r=1
      · subst r
        let cc : ℝ := 1+ec 2+(dc 2:ℝ)
        let gg : ℝ := ((d:ℝ)+1)*max 1 (gc 2)
        have hcc1 : 1≤cc := by dsimp only [cc];have := hEC 2;have hn : (0:ℝ)≤(dc 2:ℝ) := Nat.cast_nonneg _;linarith
        have hgg1 : 1≤gg := by
          dsimp only [gg]
          have hm := mul_le_mul (show (1:ℝ)≤(d:ℝ)+1 by have hn : (0:ℝ)≤(d:ℝ) := Nat.cast_nonneg _; linarith) (le_max_left 1 (gc 2))
            (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤(d:ℝ)+1)
          simpa using hm
        refine ⟨cc,gg,hcc1,hgg1,?_⟩
        intro ell idx coef E hE hc hOne hMany M hM
        dsimp only
        let eq1 : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) ≃ Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0) := Equiv.piUnique _
        let c1 : Fin (2^ell 0) → ℝ := fun a => coef (eq1.symm a)
        have hBudget : E^2≤C^2*(((2:ℝ)^(ell 0))⁻¹)^3 := by
          simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,Nat.cast_pow,Nat.cast_ofNat] using hOne rfl 0
        obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTerr⟩ := zero_projected_phantom_scanner d (ell 0) M hd hM
          (idx 0) c1 E C hE hC (fun a => hc _) hBudget
        have hroot : Real.sqrt (d:ℝ)*Real.sqrt 2≤(d:ℝ)+1 := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
          apply (Real.sqrt_le_iff).2
          constructor
          · positivity
          · nlinarith [sq_nonneg (d:ℝ)]
        have hNorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤gg := by
          calc
            PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤Real.sqrt (d:ℝ)*(Real.sqrt 2*gc 2) := hTrho
            _ = (Real.sqrt (d:ℝ)*Real.sqrt 2)*gc 2 := by ring
            _ ≤ ((d:ℝ)+1)*max 1 (gc 2) := mul_le_mul hroot (le_max_right 1 (gc 2)) (hGpos 2) (by positivity)
        have hdc : (dc 2:ℝ)≤cc := by dsimp only [cc];have := hEC 2;linarith
        have hec : ec 2≤cc := by dsimp only [cc];have hn : (0:ℝ)≤(dc 2:ℝ) := Nat.cast_nonneg _;linarith
        refine ⟨T,hin,hout,?_,hTw,hNorm,?_⟩
        · have hdepth := zero_scanner_total_depth_bound 2 M (![ell 0,0])
          rw [hTd]
          have hp : (∏ k : Fin 2,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK (![ell 0,0]) k)=(∏ k : Fin 1,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) := by simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK,Fin.prod_univ_two]
          rw [hp] at hdepth
          have hh : ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan 2 (![ell 0,0])+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md 2*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd 2 M:ℕ):ℝ)≤
              (dc 2:ℝ)*(1+(M:ℝ)+(∏ k : Fin 1,(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k:ℝ))) := by
            exact_mod_cast hdepth
          exact hh.trans (mul_le_mul_of_nonneg_right hdc (by positivity))
        · intro x hx
          have hp := zero_one_axis_unit_identity ell coef (fun k => x (idx k))
          have hunit := zero_phantom_unit_identity (ell 0) c1 (x (idx 0))
          have hF : (∑ a : Fin (2^ell 0),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh (![ell 0,0]) 0)*c1 a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent (![ell 0,0]) 0 a (x (idx 0))) =
              ∑ a : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),coef a*
                ∏ k : Fin 1,max (1-|(2:ℝ)^(ell k+1)*x (idx k)-((2:ℝ)*((a k).val:ℝ)+1)|) 0 := by
            exact hunit.trans hp.symm
          obtain ⟨he,hb⟩ := hTerr x hx
          rw [hF] at he
          constructor
          · exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hec hE.le) (by positivity))
          · exact hb.trans (mul_le_mul_of_nonneg_left (show 1+ec 2≤1+cc by linarith) hE.le)
      · have hr : 2≤r := by omega
        let cc : ℝ := 1+ec r+(dc r:ℝ)
        let gg : ℝ := ((d:ℝ)+1)*max 1 (gc r)
        have hcc1 : 1≤cc := by dsimp only [cc];have := hEC r;have hn : (0:ℝ)≤(dc r:ℝ) := Nat.cast_nonneg _;linarith
        have hgg1 : 1≤gg := by
          dsimp only [gg]
          have hm := mul_le_mul (show (1:ℝ)≤(d:ℝ)+1 by have hn : (0:ℝ)≤(d:ℝ) := Nat.cast_nonneg _; linarith) (le_max_left 1 (gc r))
            (by norm_num : (0:ℝ)≤1) (by positivity : (0:ℝ)≤(d:ℝ)+1)
          simpa using hm
        refine ⟨cc,gg,hcc1,hgg1,?_⟩
        intro ell idx coef E hE hc hOne hMany M hM
        dsimp only
        obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTerr⟩ := zero_projected_scalar_scanner d r M hr hrd hM ell idx
          coef E C hE hC hc (hMany hr)
        have hroot : Real.sqrt ((r:ℝ)*(d:ℝ))≤(d:ℝ)+1 := by
          apply (Real.sqrt_le_iff).2
          constructor
          · positivity
          · have hrR : (r:ℝ)≤d := by exact_mod_cast hrd
            nlinarith [mul_le_mul_of_nonneg_right hrR (Nat.cast_nonneg d)]
        have hNorm : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct T≤gg :=
          hTrho.trans (mul_le_mul hroot (le_max_right 1 (gc r)) (hGpos r) (by positivity))
        have hdc : (dc r:ℝ)≤cc := by dsimp only [cc];have := hEC r;linarith
        have hec : ec r≤cc := by dsimp only [cc];have hn : (0:ℝ)≤(dc r:ℝ) := Nat.cast_nonneg _;linarith
        refine ⟨T,hin,hout,?_,hTw,hNorm,?_⟩
        · rw [hTd]
          have hh : ((PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd r M:ℕ):ℝ)≤
              (dc r:ℝ)*(1+(M:ℝ)+(∏ k : Fin r,(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k:ℝ))) := by
            exact_mod_cast zero_scanner_total_depth_bound r M ell
          exact hh.trans (mul_le_mul_of_nonneg_right hdc (by positivity))
        · intro x hx
          have hp := zero_generic_tensor_unit_identity r (by omega) ell coef (fun k => x (idx k))
          obtain ⟨he,hb⟩ := hTerr x hx
          dsimp only at he
          rw [hp] at he
          constructor
          · exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hec hE.le) (by positivity))
          · exact hb.trans (mul_le_mul_of_nonneg_left (show 1+ec r≤1+cc by linarith) hE.le)
  exact zero_axis_profiles_fixed
  /- @proof-region region.target-node.session.3f44599afa2e62bc end -/

end

end Statlib.Imported

