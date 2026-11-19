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
theorem statopia_math_node_3377776551_72f637f8 : (∀ (r : ℕ) (ell : Fin r → ℕ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell ≤ (2*r+6)*(∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) ∧
(∀ (r M : ℕ) (ell : Fin r → ℕ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd r M ≤
      (2*r+6+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*(1+(Int.ceil (Real.logb 2 (90*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r)-1)))).toNat))*
        (1+M+∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)) ∧
(∀ (d r : ℕ) (hd : 2 ≤ d) (hrd : r ≤ d),
    max (10*r*2^r+d) (2*(10*(d+1)))+2^d+2*d+2 ≤ 12*d*2^d) ∧
(∀ (d : ℕ) (hd : 2 ≤ d),
    10*d*2^d+2^d+3*d+2+(d+2) ≤ 12*d*2^d) ∧
(∀ (K G alpha t : ℝ)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (ha : 0 < alpha) (ht : 0 ≤ t),
    K*max 1 ((G/alpha)*t)*alpha ≤ K*max 1 t*max alpha G) := by
  /- @proof-region region.target-node.session.19a6e3cd9b8e0db8 begin -/
  have zero_scanner_depth_bound : ∀ (r : ℕ) (ell : Fin r → ℕ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell ≤ (2*r+6)*(∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) := by
    intro r ell
    classical
    let P := ∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k
    have hk1 : ∀ k : Fin r,1 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k := fun k => Nat.one_le_two_pow
    have hterm : ∀ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k ≤ P := by
      intro k
      exact Finset.single_le_prod' (fun j _ => hk1 j) (Finset.mem_univ k)
    have hsum : (∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) ≤ r*P := by
      calc
        (∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) ≤ ∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,P :=
          Finset.sum_le_sum (fun k _ => hterm k)
        _ = (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r).card*P := by simp
        _ ≤ r*P := Nat.mul_le_mul_right P (by simpa using (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r).card_le_univ)
    have hprod : (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) ≤ P :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.subset_univ _) (fun k _ _ => hk1 k)
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan
    have hsub := Nat.sub_le (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) (∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k))
    change 2*(∑ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)+2*P+4*((∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)-(∏ k ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.coordTail r,min 2 (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k))) ≤ (2*r+6)*P
    nlinarith
  have zero_scanner_total_depth_bound : ∀ (r M : ℕ) (ell : Fin r → ℕ),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dd r M ≤
      (2*r+6+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*(1+(Int.ceil (Real.logb 2 (90*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r)-1)))).toNat))*
        (1+M+∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k) := by
    intro r M ell
    have hs := zero_scanner_depth_bound r ell
    let off := (Int.ceil (Real.logb 2 (90*((2.1:ℝ)^(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r)-1)))).toNat
    let q := 2*r+6+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*(1+off)
    have hqA : 2*r+6≤q := by dsimp only [q];omega
    have hqM : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r≤q := by dsimp only [q];nlinarith [Nat.zero_le (PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*off)]
    have hqO : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*off≤q := by dsimp only [q];nlinarith
    change PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*(M+off)≤q*(1+M+∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)
    calc
      _ = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.Dscan r ell+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*M+PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.md r*off := by ring
      _ ≤ q*(∏ k : Fin r,PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.levK ell k)+q*M+q :=
        Nat.add_le_add (Nat.add_le_add (hs.trans (Nat.mul_le_mul_right _ hqA))
          (Nat.mul_le_mul_right _ hqM)) hqO
      _ = _ := by ring
  have zero_scanner_assembly_width : ∀ (d r : ℕ) (hd : 2 ≤ d) (hrd : r ≤ d),
    max (10*r*2^r+d) (2*(10*(d+1)))+2^d+2*d+2 ≤ 12*d*2^d := by
    intro d r hd hrd
    have hpow : 2^r ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hrd
    have hrpow : r*2^r ≤ d*2^d := Nat.mul_le_mul hrd hpow
    have hP4 : 4 ≤ 2^d := by simpa using Nat.pow_le_pow_right (by norm_num : 1≤(2:ℕ)) hd
    have hDP4 : 4*d ≤ d*2^d := by nlinarith [Nat.mul_le_mul_left d hP4]
    have hPD : 2^d ≤ d*2^d := by nlinarith [Nat.mul_le_mul_right (2^d) (show 1≤d by omega)]
    have hProd : 2*(10*(d+1)) ≤ 10*d*2^d := by nlinarith
    have hh : max (10*r*2^r+d) (2*(10*(d+1))) ≤ 10*d*2^d+d := max_le (by nlinarith) (by nlinarith)
    nlinarith
  have zero_scanner_narrow_width : ∀ (d : ℕ) (hd : 2 ≤ d),
    10*d*2^d+2^d+3*d+2+(d+2) ≤ 12*d*2^d := by
    intro d hd
    have hP4 : 4 ≤ 2^d := by simpa using Nat.pow_le_pow_right (by norm_num : 1≤(2:ℕ)) hd
    have hadd : (2*d-1)+1=2*d := by omega
    have hmul := Nat.mul_le_mul_left (2*d-1) hP4
    have heq := congrArg (fun q : ℕ => q*2^d) hadd
    nlinarith
  have zero_scalar_norm_cancel : ∀ (K G alpha t : ℝ)
    (hK : 0 ≤ K) (hG : 0 ≤ G) (ha : 0 < alpha) (ht : 0 ≤ t),
    K*max 1 ((G/alpha)*t)*alpha ≤ K*max 1 t*max alpha G := by
    intro K G alpha t hK hG ha ht
    have heq : max 1 ((G/alpha)*t)*alpha = max alpha (G*t) := by
      rw [max_mul_of_nonneg _ _ ha.le,one_mul]
      congr 1
      field_simp
    rw [mul_assoc,heq]
    rw [mul_assoc K (max 1 t) (max alpha G)]
    apply mul_le_mul_of_nonneg_left _ hK
    apply max_le
    · calc
        alpha ≤ max alpha G := le_max_left ..
        _ ≤ max 1 t*max alpha G := by
          have hm : 0 ≤ max alpha G := ha.le.trans (le_max_left ..)
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 t) hm
    · exact mul_le_mul (le_max_right alpha G) (le_max_right 1 t) ht
        (le_trans ha.le (le_max_left alpha G)) |>.trans_eq (mul_comm _ _)
  exact ⟨zero_scanner_depth_bound,zero_scanner_total_depth_bound,zero_scanner_assembly_width,zero_scanner_narrow_width,zero_scalar_norm_cancel⟩
  /- @proof-region region.target-node.session.19a6e3cd9b8e0db8 end -/

end

end Statlib.Imported

