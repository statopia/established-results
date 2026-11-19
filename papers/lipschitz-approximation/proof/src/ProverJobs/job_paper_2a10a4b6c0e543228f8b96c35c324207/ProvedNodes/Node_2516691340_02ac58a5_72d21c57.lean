import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1739168755_15814cee_eb058e7e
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
theorem statopia_math_node_2516691340_02ac58a5 : ∀ (d : ℕ) (hd : 2≤d) (C : ℝ) (hC : 1≤C),
    ∃ cc gg : ℝ,1≤cc ∧ 1≤gg ∧
      ∀ (r : ℕ) (hrd : r≤d) (ell : Fin r → ℕ) (idx : Fin r → Fin d)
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
  /- @proof-region region.target-node.session.47ea59e55f0aec95 begin -/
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
            (|T.eval (fun j => x (Fin.cast hin j)) (Fin.cast hout.symm 0)|≤E*(1+cc)) := statopia_math_node_1739168755_15814cee
  have zero_axis_profiles_uniform : ∀ (d : ℕ) (hd : 2≤d) (C : ℝ) (hC : 1≤C),
    ∃ cc gg : ℝ,1≤cc ∧ 1≤gg ∧
      ∀ (r : ℕ) (hrd : r≤d) (ell : Fin r → ℕ) (idx : Fin r → Fin d)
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
    intro d hd C hC
    classical
    have each := fun i : Fin (d+1) => zero_axis_profiles_fixed d i.val hd (by omega) C hC
    choose cs gs hcs hgs hall using each
    let cc : ℝ := 1+∑ i : Fin (d+1),cs i
    let gg : ℝ := 1+∑ i : Fin (d+1),gs i
    have hc0 : ∀ i,0≤cs i := fun i => le_trans zero_le_one (hcs i)
    have hg0 : ∀ i,0≤gs i := fun i => le_trans zero_le_one (hgs i)
    have hcc : 1≤cc := by dsimp only [cc];have := Finset.sum_nonneg (fun i (_:i∈Finset.univ) => hc0 i);linarith
    have hgg : 1≤gg := by dsimp only [gg];have := Finset.sum_nonneg (fun i (_:i∈Finset.univ) => hg0 i);linarith
    have hcscc : ∀ i : Fin (d+1),cs i≤cc := by
      intro i
      have hh := Finset.single_le_sum (fun j (_:j∈Finset.univ) => hc0 j) (Finset.mem_univ i)
      dsimp only [cc]
      linarith
    have hgsgg : ∀ i : Fin (d+1),gs i≤gg := by
      intro i
      have hh := Finset.single_le_sum (fun j (_:j∈Finset.univ) => hg0 j) (Finset.mem_univ i)
      dsimp only [gg]
      linarith
    refine ⟨cc,gg,hcc,hgg,?_⟩
    intro r hrd ell idx coef E hE hc hOne hMany M hM
    dsimp only
    let i : Fin (d+1) := ⟨r,by omega⟩
    obtain ⟨T,hin,hout,hTd,hTw,hTrho,hTerr⟩ := hall i ell idx coef E hE hc hOne hMany M hM
    refine ⟨T,hin,hout,?_,hTw,hTrho.trans (hgsgg i),?_⟩
    · exact hTd.trans (mul_le_mul_of_nonneg_right (hcscc i) (by positivity))
    · intro x hx
      obtain ⟨he,hb⟩ := hTerr x hx
      constructor
      · exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hcscc i) hE.le) (by positivity))
      · exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [hcscc i]) hE.le)
  exact zero_axis_profiles_uniform
  /- @proof-region region.target-node.session.47ea59e55f0aec95 end -/

end

end Statlib.Imported

