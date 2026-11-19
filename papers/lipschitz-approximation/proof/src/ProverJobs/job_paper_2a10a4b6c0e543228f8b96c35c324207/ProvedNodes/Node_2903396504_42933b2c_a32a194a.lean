import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2132801766_f29b3077_7b2d1257
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




open scoped BigOperators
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
theorem statopia_math_node_2903396504_42933b2c : (∀ (r : ℕ) (hr : 1≤r) (ell : Fin r → ℕ)
    (c : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin r → ℝ),
    (∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^r/∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k)) =
    ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c a*∏ k : Fin r,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0) ∧
(∀ (l : ℕ) (c : Fin (2^l) → ℝ) (x : ℝ),
    let ell : Fin 2 → ℕ := ![l,0]
    (∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x) =
    ∑ a : Fin (2^l),c a*max (1-|(2:ℝ)^(l+1)*x-((2:ℝ)*(a.val:ℝ)+1)|) 0) ∧
(∀ (ell : Fin 1 → ℕ)
    (c : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin 1 → ℝ),
    let E : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) ≃ Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0) := Equiv.piUnique _
    (∑ b : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c b*∏ k : Fin 1,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((b k).val:ℝ)+1)|) 0) =
    ∑ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0),c (E.symm a)*
      max (1-|(2:ℝ)^(ell 0+1)*x 0-((2:ℝ)*(a.val:ℝ)+1)|) 0) ∧
(∀ (ell : Fin 0 → ℕ)
    (c : ((k : Fin 0) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin 0 → ℝ),
    (∑ b : ((k : Fin 0) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c b*∏ k : Fin 0,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((b k).val:ℝ)+1)|) 0) =
      c (fun k => Fin.elim0 k)) := by
  /- @proof-region region.target-node.session.579d2281ccf8f1f4 begin -/
  have zero_cross_normalized_tent : ∀ (r : ℕ) (hr : 1≤r) (ell : Fin r → ℕ)
    (k : Fin r) (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) (x : ℝ),
    (2/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k a x =
      max (1-|(2:ℝ)^(ell k+1)*x-((2:ℝ)*(a.val:ℝ)+1)|) 0 := statopia_math_node_2132801766_f29b3077.2
  have zero_generic_tensor_unit_identity : ∀ (r : ℕ) (hr : 1≤r) (ell : Fin r → ℕ)
    (c : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin r → ℝ),
    (∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^r/∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k)) =
    ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c a*∏ k : Fin r,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((a k).val:ℝ)+1)|) 0 := by
    intro r hr ell c x
    apply Finset.sum_congr rfl
    intro a _
    have hscale : (∏ k : Fin r,(2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)=(2:ℝ)^r/∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k := by
      rw [Finset.prod_div_distrib]
      simp
    simp_rw [← zero_cross_normalized_tent r hr ell]
    rw [Finset.prod_mul_distrib,hscale]
    ring
  have zero_phantom_unit_identity : ∀ (l : ℕ) (c : Fin (2^l) → ℝ) (x : ℝ),
    let ell : Fin 2 → ℕ := ![l,0]
    (∑ a : Fin (2^l),((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell 0 a x) =
    ∑ a : Fin (2^l),c a*max (1-|(2:ℝ)^(l+1)*x-((2:ℝ)*(a.val:ℝ)+1)|) 0 := by
    intro l c x
    dsimp only
    apply Finset.sum_congr rfl
    intro a _
    have he := zero_cross_normalized_tent 2 (by norm_num) (![l,0]) 0 a x
    change (2/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh (![l,0]) 0)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent (![l,0]) 0 a x = _ at he
    change ((2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh (![l,0]) 0)*c a*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent (![l,0]) 0 a x = _
    rw [mul_right_comm,he]
    simp only [Matrix.cons_val_zero]
    ring
  have zero_one_axis_unit_identity : ∀ (ell : Fin 1 → ℕ)
    (c : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin 1 → ℝ),
    let E : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) ≃ Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0) := Equiv.piUnique _
    (∑ b : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c b*∏ k : Fin 1,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((b k).val:ℝ)+1)|) 0) =
    ∑ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0),c (E.symm a)*
      max (1-|(2:ℝ)^(ell 0+1)*x 0-((2:ℝ)*(a.val:ℝ)+1)|) 0 := by
    intro ell c x
    classical
    dsimp only
    let E : ((k : Fin 1) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) ≃ Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell 0) := Equiv.piUnique _
    have hh := E.symm.sum_comp (fun b => c b*∏ k : Fin 1,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((b k).val:ℝ)+1)|) 0)
    rw [← hh]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.prod_univ_one]
    have hh : (E.symm a) 0=a := E.apply_symm_apply a
    rw [hh]
  have zero_zero_axis_unit_identity : ∀ (ell : Fin 0 → ℕ)
    (c : ((k : Fin 0) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (x : Fin 0 → ℝ),
    (∑ b : ((k : Fin 0) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c b*∏ k : Fin 0,
      max (1-|(2:ℝ)^(ell k+1)*x k-((2:ℝ)*((b k).val:ℝ)+1)|) 0) =
      c (fun k => Fin.elim0 k) := by
    intro ell c x
    classical
    letI : Unique ((k : Fin 0) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) := inferInstance
    simp
    congr 1
  exact ⟨zero_generic_tensor_unit_identity,zero_phantom_unit_identity,zero_one_axis_unit_identity,zero_zero_axis_unit_identity⟩
  /- @proof-region region.target-node.session.579d2281ccf8f1f4 end -/

end

end Statlib.Imported

