import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem nonnegative_cube_padding_13e2bf46 : ∀ (n q : ℕ) (hn : 0 < n) (hnq : n ≤ q) (hq : 1 < q),
    ∃ V : VectorReLUNet n q 1,
      V.p 1 = q ∧ (∀ k : Fin 3, V.p k.val ≤ q) ∧ V.ssnp ≤ 1 ∧
        ∀ (x : Fin n → ℝ), (∀ j : Fin n, 0 ≤ x j) →
          ∀ i : Fin q, V.eval x i = (if hi : i.val < n then x ⟨i.val, hi⟩ else 1) := by
  /- @proof-region region.target-node.session.2ead676347f85e15 begin -/
  intro n q hn hnq hq
  have hqpos : 0 < q := by omega
  let p : ℕ → ℕ := fun k => if k = 0 then n else q
  let V : VectorReLUNet n q 1 := {
    p := p
    inputWidth := rfl
    outputWidth := rfl
    positiveWidth := by
      intro k
      change 0 < (if k.val = 0 then n else q)
      split <;> assumption
    weight := fun _ i j => if i.val = j.val then 1 else 0
    bias := fun k i => if k.val = 0 then (if n ≤ i.val then 1 else 0) else 0 }
  classical
  have mul_delta (a b : ℕ) (t : ℝ) :
      (if a = b then (1 : ℝ) else 0) * t = (if b = a then t else 0) := by
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm, one_mul]
    · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
  have sum_hit {α : Type} [Fintype α] (f : α → ℕ) (hf : Function.Injective f)
      (z : α → ℝ) (a : α) :
      (∑ j, if f j = f a then z j else 0) = z a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      exact if_neg (fun h => hb (hf h))
    · simp
  have sum_miss {α : Type} [Fintype α] (f : α → ℕ) (z : α → ℝ) (a : ℕ)
      (ha : ¬ ∃ j, f j = a) : (∑ j, if f j = a then z j else 0) = 0 := by
    have h : ∀ j, f j ≠ a := fun j hj => ha ⟨j, hj⟩
    simp [h]
  have sub_nonneg (k : Fin 2) (I : Finset (Fin (V.p (k.val + 1))))
      (J : Finset (Fin (V.p k.val))) : 0 ≤ V.submatrixNorm k I J := by
    unfold VectorReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have sub_le (k : Fin 2) (I : Finset (Fin (V.p (k.val + 1))))
      (J : Finset (Fin (V.p k.val))) : V.submatrixNorm k I J ≤ 1 := by
    unfold VectorReLUNet.submatrixNorm
    split
    · norm_num
    · let A := {i : Fin (V.p (k.val + 1)) // i ∈ I}
      let B := {j : Fin (V.p k.val) // j ∈ J}
      let M : Matrix A B ℝ := (V.weight k).submatrix Subtype.val Subtype.val
      let r : A → ℕ := fun i => i.val.val
      let c : B → ℕ := fun j => j.val.val
      have hr : Function.Injective r := fun _ _ h => Subtype.ext (Fin.ext h)
      have hc : Function.Injective c := fun _ _ h => Subtype.ext (Fin.ext h)
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ≤ 1
      apply (ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2
      intro x
      change ‖(Matrix.toEuclideanLin M) x‖ ≤ 1 * ‖x‖
      rw [one_mul, Matrix.toEuclideanLin_apply]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hrow (i : A) : ‖(M.mulVec x.ofLp) i‖ ^ 2 =
          ∑ j : B, if c j = r i then ‖x.ofLp j‖ ^ 2 else 0 := by
        change ‖∑ j : B, (if r i = c j then (1 : ℝ) else 0) * x.ofLp j‖ ^ 2 = _
        simp only [mul_delta]
        by_cases h : ∃ j : B, c j = r i
        · obtain ⟨j, hj⟩ := h
          rw [← hj, sum_hit c hc, sum_hit c hc]
        · rw [sum_miss c x.ofLp (r i) h,
            sum_miss c (fun j => ‖x.ofLp j‖ ^ 2) (r i) h]
          simp
      simp only [hrow]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      have hswap (i : A) : (c j = r i) ↔ (r i = c j) := eq_comm
      simp only [hswap]
      by_cases h : ∃ i : A, r i = c j
      · obtain ⟨i, hi⟩ := h
        rw [← hi, sum_hit r hr]
      · rw [sum_miss r (fun _ => ‖x.ofLp j‖ ^ 2) (c j) h]
        positivity
  have hidden_single : V.admissible 1 ({⟨0, hqpos⟩} : Finset (Fin (V.p 1))) := by
    change ∀ i j : Fin q, i ∈ ({⟨0, hqpos⟩} : Finset (Fin q)) →
      j ∈ ({⟨0, hqpos⟩} : Finset (Fin q)) → i ≠ j → _
    intro i j hi hj hij
    simp at hi hj
    exact (hij (hi.trans hj.symm)).elim
  have layer_bounds (k : Fin 2) : 0 ≤ V.layerSSNP k ∧ V.layerSSNP k ≤ 1 := by
    let S : Set ℝ := { a | ∃ I J, V.admissible (k.val + 1) I ∧
      V.admissible k.val J ∧ a = V.submatrixNorm k I J }
    change 0 ≤ sSup S ∧ sSup S ≤ 1
    have hub : ∀ a ∈ S, a ≤ 1 := by
      rintro a ⟨I, J, _, _, rfl⟩
      exact sub_le k I J
    have hne : S.Nonempty := by
      fin_cases k
      · exact ⟨_, _, Finset.univ, hidden_single, rfl, rfl⟩
      · exact ⟨_, Finset.univ, _, rfl, hidden_single, rfl⟩
    obtain ⟨a, ha⟩ := hne
    refine ⟨le_trans ?_ (le_csSup ⟨1, hub⟩ ha), csSup_le ⟨a, ha⟩ hub⟩
    obtain ⟨I, J, _, _, rfl⟩ := ha
    exact sub_nonneg k I J
  refine ⟨V, rfl, ?_, ?_, ?_⟩
  · intro k
    change (if k.val = 0 then n else q) ≤ q
    split
    · exact hnq
    · exact le_rfl
  · unfold VectorReLUNet.ssnp
    calc
      _ ≤ (∏ _ : Fin 2, (1 : ℝ)) :=
        Finset.prod_le_prod (fun k _ => (layer_bounds k).1) (fun k _ => (layer_bounds k).2)
      _ = 1 := by simp
  · intro x hx i
    have h0 (j : Fin q) : V.affine (0 : Fin 2) x j =
        (if hj : j.val < n then x ⟨j.val, hj⟩ else 1) := by
      change (∑ a : Fin n, (if j.val = a.val then (1 : ℝ) else 0) * x a) +
        (if n ≤ j.val then 1 else 0) = _
      simp only [mul_delta]
      by_cases hj : j.val < n
      · have hh := sum_hit (fun a : Fin n => a.val) (fun _ _ h => Fin.ext h) x ⟨j.val, hj⟩
        rw [if_neg (show ¬ n ≤ j.val by omega), add_zero, dif_pos hj]
        exact hh
      · have hm := sum_miss (fun a : Fin n => a.val) x j.val (by
          rintro ⟨a, ha⟩
          exact hj (ha ▸ a.isLt))
        simp [hm, hj, show n ≤ j.val by omega]
    have h1 (z : Fin q → ℝ) (j : Fin q) : V.affine (1 : Fin 2) z j = z j := by
      change (∑ a : Fin q, (if j.val = a.val then (1 : ℝ) else 0) * z a) + 0 = _
      simp only [mul_delta, add_zero]
      exact sum_hit (fun a : Fin q => a.val) (fun _ _ h => Fin.ext h) z j
    change V.affine (1 : Fin 2) (fun j : Fin q => max (V.affine (0 : Fin 2) x j) 0) i = _
    rw [h1, h0]
    split
    · exact max_eq_left (hx _)
    · norm_num
  /- @proof-region region.target-node.session.2ead676347f85e15 end -/

end Statlib.Imported
