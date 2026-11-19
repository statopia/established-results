import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_1697526779_66a5f775_786fe9ac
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
theorem statopia_math_node_1384054289_76350ddc : ∀ (r : ℕ) (hr : 1 ≤ r) (ell : Fin r → ℕ)
    (c : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a, |c a| ≤ A) (x : Fin r → ℝ),
    |∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^r / ∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k)| ≤ A := by
  /- @proof-region region.target-node.session.b00e595932dcd5e1 begin -/
  have native_cross_statopia_math_node_4105825865_994503f7 : ∀ (d : ℕ) (hd : 1 ≤ d) (ℓ : Fin d → ℕ) (k : Fin d) (a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k)),
    
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
        - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0
        = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|) ∧
    
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x
        = max 0 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - |x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero|)) ∧
    (∀ x : ℝ, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg ≤ x → x ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
              - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0) ∧
    (∀ x : ℝ, x ∉ Set.Icc (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x = 0) ∧
    (∀ x : ℝ, x ∉ Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos) →
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2 - max (x - PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) 0
            - max (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero - x) 0 ≤ 0) ∧
    
    (∀ x : ℝ, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) ∧
    (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero) = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k / 2) ∧
    ({x : ℝ | PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x > 0}
        = Set.Ioo (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.neg) (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ℓ k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.pos)) ∧
    
    Continuous (fun x : ℝ => PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k a x) ∧
    
    (∀ x : ℝ, ∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b x > 0 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ℓ k b' x > 0 → b = b') ∧
    (∀ b b' : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ℓ k), b ≠ b' → (b : ℕ) % 2 = (b' : ℕ) % 2 →
        Disjoint (Set.Ioo (((b : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))
          (Set.Ioo (((b' : ℕ) : ℝ) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k) ((((b' : ℕ) : ℝ) + 1) * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ℓ k))) := by
    exact statopia_math_node_1697526779_66a5f775.2.2.2.2.1
  have zero_generic_tensor_bound : ∀ (r : ℕ) (hr : 1 ≤ r) (ell : Fin r → ℕ)
    (c : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hc : ∀ a, |c a| ≤ A) (x : Fin r → ℝ),
    |∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
      (((2:ℝ)^r / ∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k)| ≤ A := by
    intro r hr ell c A hA hc x
    classical
    let V : (k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) → ℝ := fun k a =>
      (2/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k a (x k)
    have hmesh : ∀ k,0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k := by intro k;unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK;positivity
    have ht : ∀ k a,0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k a (x k) := by
      intro k a
      exact (native_cross_statopia_math_node_4105825865_994503f7 r hr ell k a).2.2.2.2.2.1 _
    have hV : ∀ k a,0 ≤ V k a ∧ V k a ≤ 1 := by
      intro k a
      obtain ⟨-,hshape,-,-,-,hnonneg,-,-,-,-,-⟩ :=
        native_cross_statopia_math_node_4105825865_994503f7 r hr ell k a
      have htent : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k a (x k) ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k/2 := by
        rw [hshape]
        exact max_le (by linarith [hmesh k]) (by linarith [abs_nonneg (x k-PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.nodeCoord ell k a PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign.zero)])
      refine ⟨mul_nonneg (div_nonneg (by norm_num) (hmesh k).le) (ht k a),?_⟩
      dsimp only [V]
      calc
        (2/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k a (x k) ≤ (2/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k/2) :=
          mul_le_mul_of_nonneg_left htent (div_nonneg (by norm_num) (hmesh k).le)
        _ = 1 := by field_simp [(hmesh k).ne']
    have hsumV : ∀ k : Fin r,(∑ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k),V k a) ≤ 1 := by
      intro k
      by_cases hp : ∃ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k),0 < PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k a (x k)
      · obtain ⟨a,ha⟩ := hp
        have huniq := (native_cross_statopia_math_node_4105825865_994503f7 r hr ell k a).2.2.2.2.2.2.2.2.2.1
        rw [Finset.sum_eq_single a]
        · exact (hV k a).2
        · intro b _ hba
          have hb : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k b (x k)=0 := by
            apply le_antisymm _ (ht k b)
            by_contra hb
            exact hba (huniq _ b a (lt_of_not_ge hb) ha)
          simp [V,hb]
        · simp
      · have hz : ∀ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k),PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k a (x k)=0 := by
          intro a
          exact le_antisymm (not_lt.mp (fun hh => hp ⟨a,hh⟩)) (ht k a)
        simp [V,hz]
    have hscale : (∏ k : Fin r,(2:ℝ)/PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k) = (2:ℝ)^r / ∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k := by
      rw [Finset.prod_div_distrib]
      simp
    have hF : ∀ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),
        (((2:ℝ)^r / ∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.mesh ell k)*c a)*∏ k,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.tent ell k (a k) (x k) =
          c a*∏ k,V k (a k) := by
      intro a
      dsimp only [V]
      rw [Finset.prod_mul_distrib,hscale]
      ring
    simp_rw [hF]
    calc
      |∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),c a*∏ k,V k (a k)| ≤
          ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),|c a*∏ k,V k (a k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : ((k : Fin r) → Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)),A*∏ k,V k (a k) := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul,abs_of_nonneg (Finset.prod_nonneg (fun k _ => (hV k _).1))]
        exact mul_le_mul_of_nonneg_right (hc a) (Finset.prod_nonneg (fun k _ => (hV k _).1))
      _ = A*(∏ k : Fin r,∑ a : Fin (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k),V k a) := by
        rw [← Finset.mul_sum,Fintype.prod_sum]
      _ ≤ A*1 := mul_le_mul_of_nonneg_left
        (Finset.prod_le_one (fun k _ => Finset.sum_nonneg (fun a _ => (hV k a).1)) (fun k _ => hsumV k)) hA
      _ = A := mul_one A
  exact zero_generic_tensor_bound
  /- @proof-region region.target-node.session.b00e595932dcd5e1 end -/

end

end Statlib.Imported

