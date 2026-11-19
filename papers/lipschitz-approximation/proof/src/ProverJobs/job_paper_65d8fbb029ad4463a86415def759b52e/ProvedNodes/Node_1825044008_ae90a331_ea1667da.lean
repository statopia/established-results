import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_1825044008_ae90a331 : (∀ (a : Type) [Fintype a] (b : Type) [Fintype b] (X : Matrix a b ℝ),
        0 ≤ opNorm X) ∧
      (∀ (m : Type) [Fintype m] (n : Type) [Fintype n]
          (m' : Type) [Fintype m'] (n' : Type) [Fintype n']
          (M : Matrix m n ℝ) (M' : Matrix m' n' ℝ) (ri : m → m') (cj : n → n'),
          Function.Injective ri → Function.Injective cj →
          (∀ (i : m) (j : n), M' (ri i) (cj j) = M i j) →
          (∀ (i' : m') (j' : n'), i' ∉ Set.range ri → M' i' j' = 0) →
          (∀ (i' : m') (j' : n'), j' ∉ Set.range cj → M' i' j' = 0) →
          opNorm M' ≤ opNorm M) := by
  /- @proof-region region.target-node.session.4947c4c8bcb36b6c begin -/
  constructor
  · intro a b _ _ X
    unfold opNorm
    apply Real.sSup_nonneg
    rintro r ⟨v, _, rfl⟩
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · intro m _ n _ m' _ n' _ M M' ri cj hri hcj hMJ hrow hcol
    classical
    have habs : ∀ (v : n → ℝ) (j : n), |v j| ≤ l2norm v := by
      intro v j
      have hterm : v j ^ 2 ≤ ∑ k : n, v k ^ 2 :=
        Finset.single_le_sum (f := fun k => v k ^ 2) (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j)
      have hsq : (l2norm v) ^ 2 = ∑ k : n, v k ^ 2 := by
        show Real.sqrt (∑ k : n, v k ^ 2) ^ 2 = ∑ k : n, v k ^ 2
        rw [Real.sq_sqrt']
        exact max_eq_left (Finset.sum_nonneg (fun k _ => sq_nonneg (v k)))
      have hle : |v j| ≤ |l2norm v| := sq_le_sq.mp (by rw [hsq]; exact hterm)
      have hnn : (0:ℝ) ≤ l2norm v := Real.sqrt_nonneg _
      rw [abs_of_nonneg hnn] at hle
      exact hle
    have hpos_of_ne : ∀ (v : n → ℝ), v ≠ 0 → 0 < l2norm v := by
      intro v hv
      obtain ⟨j0, hj0⟩ : ∃ j, v j ≠ 0 := by
        by_contra h
        push_neg at h
        exact hv (funext h)
      exact lt_of_lt_of_le (abs_pos.mpr hj0) (habs v j0)
    have hBdd : BddAbove {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M.mulVec v) / l2norm v} := by
      refine ⟨Real.sqrt (∑ i : m, (∑ j : n, |M i j|) ^ 2), ?_⟩
      rintro r ⟨v, hv, rfl⟩
      have hvpos : 0 < l2norm v := hpos_of_ne v hv
      have hrow_i : ∀ i : m, |(M.mulVec v) i| ≤ (∑ j : n, |M i j|) * l2norm v := by
        intro i
        have h1 : |(M.mulVec v) i| ≤ ∑ j : n, |M i j| * |v j| := by
          show |∑ j : n, M i j * v j| ≤ ∑ j : n, |M i j| * |v j|
          calc |∑ j : n, M i j * v j| ≤ ∑ j : n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : n, |M i j| * |v j| := by simp only [abs_mul]
        have h2 : ∑ j : n, |M i j| * |v j| ≤ ∑ j : n, |M i j| * l2norm v :=
          Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (habs v j) (abs_nonneg _))
        have h3 : ∑ j : n, |M i j| * l2norm v = (∑ j : n, |M i j|) * l2norm v :=
          (Finset.sum_mul _ _ _).symm
        linarith
      have hsqle : ∑ i : m, ((M.mulVec v) i) ^ 2
          ≤ (∑ i : m, (∑ j : n, |M i j|) ^ 2) * (l2norm v) ^ 2 := by
        calc ∑ i : m, ((M.mulVec v) i) ^ 2
            ≤ ∑ i : m, ((∑ j : n, |M i j|) * l2norm v) ^ 2 := by
              apply Finset.sum_le_sum
              intro i _
              have hcl : (0:ℝ) ≤ (∑ j : n, |M i j|) * l2norm v :=
                mul_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg _)) (Real.sqrt_nonneg _)
              rw [sq_le_sq, abs_of_nonneg hcl]
              exact hrow_i i
          _ = (∑ i : m, (∑ j : n, |M i j|) ^ 2) * (l2norm v) ^ 2 := by
              have h : ∀ i : m, ((∑ j : n, |M i j|) * l2norm v) ^ 2
                  = (∑ j : n, |M i j|) ^ 2 * (l2norm v) ^ 2 := by
                intro i
                ring
              simp only [h]
              rw [Finset.sum_mul]
      have hkey : l2norm (M.mulVec v)
          ≤ Real.sqrt (∑ i : m, (∑ j : n, |M i j|) ^ 2) * l2norm v := by
        calc l2norm (M.mulVec v) = Real.sqrt (∑ i : m, ((M.mulVec v) i) ^ 2) := rfl
          _ ≤ Real.sqrt ((∑ i : m, (∑ j : n, |M i j|) ^ 2) * (l2norm v) ^ 2) :=
              Real.sqrt_le_sqrt hsqle
          _ = Real.sqrt (∑ i : m, (∑ j : n, |M i j|) ^ 2) * l2norm v := by
              have hnn : (0:ℝ) ≤ l2norm v := Real.sqrt_nonneg _
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hnn]
      rw [div_le_iff₀ hvpos]
      exact hkey
    have hnonneg : 0 ≤ sSup {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M.mulVec v) / l2norm v} := by
      apply Real.sSup_nonneg
      rintro r ⟨v, _, rfl⟩
      exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    unfold opNorm
    refine Real.sSup_le ?_ hnonneg
    rintro r ⟨w, hw, rfl⟩
    let w' : n → ℝ := fun j => w (cj j)
    have hmem_img_ri : ∀ x : m', x ∈ Finset.univ.image ri ↔ x ∈ Set.range ri := by
      intro x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    have hmem_img_cj : ∀ x : n', x ∈ Finset.univ.image cj ↔ x ∈ Set.range cj := by
      intro x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    have hmul : ∀ i : m, (M'.mulVec w) (ri i) = (M.mulVec w') i := by
      intro i
      have hsub : ∑ j' ∈ Finset.univ.image cj, M' (ri i) j' * w j'
          = ∑ j' : n', M' (ri i) j' * w j' :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by
          rw [hcol (ri i) x (fun hxr => hx ((hmem_img_cj x).mpr hxr))]
          exact zero_mul _)
      have himg : ∑ j' ∈ Finset.univ.image cj, M' (ri i) j' * w j'
          = ∑ j : n, M' (ri i) (cj j) * w (cj j) :=
        Finset.sum_image (fun x _ y _ h => hcj h)
      rw [show (M'.mulVec w) (ri i) = ∑ j' : n', M' (ri i) j' * w j' from rfl, ← hsub, himg]
      show ∑ j : n, M' (ri i) (cj j) * w (cj j) = ∑ j : n, M i j * w' j
      apply Finset.sum_congr rfl
      intro j _
      have h2 : w (cj j) = w' j := rfl
      rw [hMJ i j, h2]
    have hA : l2norm (M'.mulVec w) = l2norm (M.mulVec w') := by
      have hzero : ∀ i' : m', i' ∉ Finset.univ.image ri → ((M'.mulVec w) i') ^ 2 = 0 := by
        intro i' hi'
        have hri' : i' ∉ Set.range ri := fun h => hi' ((hmem_img_ri i').mpr h)
        have hz : (M'.mulVec w) i' = 0 := by
          show ∑ j' : n', M' i' j' * w j' = 0
          apply Finset.sum_eq_zero
          intro j' _
          by_cases hj' : j' ∈ Set.range cj
          · obtain ⟨j, rfl⟩ := hj'
            rw [hrow i' (cj j) hri']
            exact zero_mul _
          · rw [hcol i' j' hj']
            exact zero_mul _
        rw [hz]
        ring
      have hstep1 : ∑ i' ∈ Finset.univ.image ri, ((M'.mulVec w) i') ^ 2
          = ∑ i' : m', ((M'.mulVec w) i') ^ 2 :=
        Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => hzero x hx)
      have hstep2 : ∑ i' ∈ Finset.univ.image ri, ((M'.mulVec w) i') ^ 2
          = ∑ i : m, ((M'.mulVec w) (ri i)) ^ 2 :=
        Finset.sum_image (fun x _ y _ h => hri h)
      have hcongr : ∑ i : m, ((M'.mulVec w) (ri i)) ^ 2 = ∑ i : m, ((M.mulVec w') i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hmul i]
      show Real.sqrt (∑ i' : m', ((M'.mulVec w) i') ^ 2)
          = Real.sqrt (∑ i : m, ((M.mulVec w') i) ^ 2)
      rw [← hstep1, hstep2, hcongr]
    have hB : l2norm w' ≤ l2norm w := by
      have h1 : ∑ j' ∈ Finset.univ.image cj, (w j') ^ 2 = ∑ j : n, (w (cj j)) ^ 2 :=
        Finset.sum_image (fun x _ y _ h => hcj h)
      have h2 : ∑ j' ∈ Finset.univ.image cj, (w j') ^ 2 ≤ ∑ j' : n', (w j') ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ => sq_nonneg (w x))
      calc l2norm w' = Real.sqrt (∑ j : n, (w (cj j)) ^ 2) := rfl
        _ = Real.sqrt (∑ j' ∈ Finset.univ.image cj, (w j') ^ 2) := by rw [h1]
        _ ≤ Real.sqrt (∑ j' : n', (w j') ^ 2) := Real.sqrt_le_sqrt h2
        _ = l2norm w := rfl
    by_cases h0 : l2norm w' = 0
    · have hw' : w' = 0 := by
        funext j
        have h1 : |w' j| ≤ 0 := by rw [← h0]; exact habs w' j
        exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
      have hz : l2norm (M'.mulVec w) / l2norm w = 0 := by
        rw [hA, hw', Matrix.mulVec_zero]
        simp [l2norm]
      rw [hz]
      exact hnonneg
    · have hpos : 0 < l2norm w' := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hwpos : 0 < l2norm w := lt_of_lt_of_le hpos hB
      have hmem : l2norm (M.mulVec w') / l2norm w'
          ∈ {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M.mulVec v) / l2norm v} := by
        refine ⟨w', ?_, rfl⟩
        intro h
        rw [h] at h0
        exact h0 (by simp [l2norm])
      have hle1 : l2norm (M.mulVec w') / l2norm w'
          ≤ sSup {r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = l2norm (M.mulVec v) / l2norm v} :=
        le_csSup hBdd hmem
      have hle2 : l2norm (M'.mulVec w) / l2norm w ≤ l2norm (M.mulVec w') / l2norm w' := by
        rw [hA]
        have hinv : 1 / l2norm w ≤ 1 / l2norm w' := by
          rw [one_div, one_div, inv_le_inv₀ hwpos hpos]
          exact hB
        calc l2norm (M.mulVec w') / l2norm w = l2norm (M.mulVec w') * (1 / l2norm w) := by
              ring
          _ ≤ l2norm (M.mulVec w') * (1 / l2norm w') :=
              mul_le_mul_of_nonneg_left hinv (Real.sqrt_nonneg _)
          _ = l2norm (M.mulVec w') / l2norm w' := by
              ring
      exact le_trans hle2 hle1

  /- @proof-region region.target-node.session.4947c4c8bcb36b6c end -/

end Statlib.Imported
end

