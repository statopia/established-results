import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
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
theorem statopia_math_node_3881909473_03823d77 : (∀ (d : ℕ) (K : Fin d → ℕ) (h : Fin d → ℝ)
    (hKpos : ∀ k, 0 < K k) (hhpos : ∀ k, 0 < h k)
    (hKh : ∀ k, (K k : ℝ) * h k=1)
    (c : ((k:Fin d) → Fin (K k)) → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hc : ∀ a, |c a| ≤ A)
    (hSq : ∀ q:Fin d, A^2 ≤ C^2 * (h q)^2 * ∏ k:Fin d, h k),
    (∀ q:Fin d, (∑ a, (c a)^2/(h q)^2) ≤ C^2) ∧
    (∀ q:Fin d, 0 < q.val →
      (∏ k ∈ (Finset.univ : Finset (Fin d)).filter (fun k => 0 < k.val), (K k : ℝ)) *
        A^2/(h q)^2 ≤ C^2)) ∧
(∀ (d : ℕ) (h : Fin d → ℝ)
    (hh : ∀ k, 0 < h k) (hle : ∀ k, h k ≤ 1) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hSq : ∀ q:Fin d, A^2 ≤ C^2 * (h q)^2 * ∏ k:Fin d, h k),
    ∀ q:Fin d, A / ((h q)^(3/2:ℝ)/2) ≤ 2*C) := by
  /- @proof-region region.target-node.session.73765f7b96450305 begin -/
  have zero_generic_scanner_quadratic_budget : ∀ (d : ℕ) (K : Fin d → ℕ) (h : Fin d → ℝ)
    (hKpos : ∀ k, 0 < K k) (hhpos : ∀ k, 0 < h k)
    (hKh : ∀ k, (K k : ℝ) * h k=1)
    (c : ((k:Fin d) → Fin (K k)) → ℝ) (A C : ℝ)
    (hA : 0 ≤ A) (hc : ∀ a, |c a| ≤ A)
    (hSq : ∀ q:Fin d, A^2 ≤ C^2 * (h q)^2 * ∏ k:Fin d, h k),
    (∀ q:Fin d, (∑ a, (c a)^2/(h q)^2) ≤ C^2) ∧
    (∀ q:Fin d, 0 < q.val →
      (∏ k ∈ (Finset.univ : Finset (Fin d)).filter (fun k => 0 < k.val), (K k : ℝ)) *
        A^2/(h q)^2 ≤ C^2) := by
    intro d K h hKpos hhpos hKh c A C hA hc hSq
    classical
    let N : ℝ := ∏ k:Fin d, (K k : ℝ)
    have hN : 0 ≤ N := Finset.prod_nonneg (fun k _ => Nat.cast_nonneg _)
    have hprod : N * (∏ k:Fin d, h k)=1 := by
      dsimp only [N]
      rw [← Finset.prod_mul_distrib]
      simp_rw [hKh]
      simp
    have hAll : ∀ q:Fin d, N*A^2/(h q)^2 ≤ C^2 := by
      intro q
      apply (div_le_iff₀ (sq_pos_of_pos (hhpos q))).2
      calc
        N*A^2 ≤ N*(C^2*(h q)^2*(∏ k:Fin d,h k)) := mul_le_mul_of_nonneg_left (hSq q) hN
        _ = C^2*(h q)^2 := by
          calc
            _ = (C^2*(h q)^2)*(N*(∏ k:Fin d,h k)) := by ring
            _ = _ := by rw [hprod,mul_one]
    constructor
    · intro q
      have hcs : ∀ a, (c a)^2 ≤ A^2 := by
        intro a
        nlinarith [hc a,abs_nonneg (c a),sq_abs (c a)]
      calc
        (∑ a,(c a)^2/(h q)^2) ≤ ∑ a,A^2/(h q)^2 :=
          Finset.sum_le_sum (fun a _ => div_le_div_of_nonneg_right (hcs a) (sq_nonneg _))
        _ = N*A^2/(h q)^2 := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi,Fintype.card_fin]
          push_cast
          dsimp only [N]
          ring
        _ ≤ C^2 := hAll q
    · intro q hq
      let T := (Finset.univ : Finset (Fin d)).filter (fun k => 0 < k.val)
      have hTail : (∏ k ∈ T,(K k : ℝ)) ≤ N := by
        have hn : (∏ k ∈ T,K k) ≤ ∏ k:Fin d,K k :=
          Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _)
            (fun k _ _ => Nat.succ_le_of_lt (hKpos k))
        dsimp only [N]
        exact_mod_cast hn
      exact le_trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hTail (sq_nonneg A)) (sq_nonneg _)) (hAll q)
  have zero_generic_scanner_normalization_ratio : ∀ (d : ℕ) (h : Fin d → ℝ)
    (hh : ∀ k, 0 < h k) (hle : ∀ k, h k ≤ 1) (A C : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hSq : ∀ q:Fin d, A^2 ≤ C^2 * (h q)^2 * ∏ k:Fin d, h k),
    ∀ q:Fin d, A / ((h q)^(3/2:ℝ)/2) ≤ 2*C := by
    intro d h hh hle A C hA hC hSq
    classical
    intro q
    have hProd : (∏ k:Fin d,h k) ≤ h q := by
      rw [← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ q)]
      calc
        h q * (∏ k ∈ Finset.univ.erase q,h k) ≤ h q * 1 :=
          mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun k _=>(hh k).le) (fun k _=>hle k)) (hh q).le
        _ = h q := by ring
    have hss : A^2 ≤ C^2*(h q)^3 := le_trans (hSq q) (by
      have hh' := mul_le_mul_of_nonneg_left hProd (mul_nonneg (sq_nonneg C) (sq_nonneg (h q)))
      convert hh' using 1 <;> ring)
    have hpow : ((h q)^(3/2:ℝ))^2 = (h q)^3 := by
      calc
        _ = ((h q)^(3/2:ℝ))^(2:ℝ) := (Real.rpow_natCast _ 2).symm
        _ = (h q)^((3/2:ℝ)*2) := (Real.rpow_mul (hh q).le _ _).symm
        _ = (h q)^(3:ℝ) := by congr 1; norm_num
        _ = (h q)^3 := Real.rpow_natCast _ 3
    have hp : 0 < (h q)^(3/2:ℝ) := Real.rpow_pos_of_pos (hh q) _
    have ha : A ≤ C*(h q)^(3/2:ℝ) := by
      rw [← hpow,← mul_pow] at hss
      exact (sq_le_sq₀ hA (mul_nonneg hC hp.le)).mp hss
    apply (div_le_iff₀ (div_pos hp (by norm_num))).2
    calc
      A ≤ C*(h q)^(3/2:ℝ) := ha
      _ = (2*C)*((h q)^(3/2:ℝ)/2) := by ring
  exact ⟨zero_generic_scanner_quadratic_budget,zero_generic_scanner_normalization_ratio⟩
  /- @proof-region region.target-node.session.73765f7b96450305 end -/

end

end Statlib.Imported

