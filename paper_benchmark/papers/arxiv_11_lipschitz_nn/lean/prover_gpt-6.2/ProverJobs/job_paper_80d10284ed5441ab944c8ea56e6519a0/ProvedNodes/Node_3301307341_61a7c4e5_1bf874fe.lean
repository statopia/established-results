import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Vocabulary
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem three_branch_layer_norm_bounds_61a7c4e5 : ∀ {R S : Type*} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (W : Matrix R S ℝ) (C : ℝ) (hC : 0 ≤ C)
    (I : Fin 3 → Finset R) (J : Fin 3 → Finset S)
    (hbranch : ∀ (b : Fin 3) (v : S → ℝ),
      (∀ j : S, j ∉ J b → v j = 0) →
      (∑ i ∈ I b, (∑ j : S, W i j * v j) ^ 2) ≤
        C ^ 2 * (∑ j : S, (v j) ^ 2)),
    (∀ u : Fin 3 → S → ℝ,
      (∀ (b : Fin 3) (j : S), j ∉ J b → u b j = 0) →
      (∑ b : Fin 3, ∑ i ∈ I b, (∑ j : S, W i j * u b j) ^ 2) ≤
        C ^ 2 * (∑ b : Fin 3, ∑ j : S, (u b j) ^ 2)) ∧
    (∀ s : S, (∀ j : S, j = s) → (∀ b : Fin 3, J b = Finset.univ) →
      ∀ x : Fin 2 → ℝ,
        (∑ b : Fin 3, ∑ i ∈ I b,
          (W i s * (![ (x 0 + x 1) / 2, x 0 / 2, x 1 / 2] : Fin 3 → ℝ) b) ^ 2) ≤
            ((Real.sqrt 3 / 2) * C) ^ 2 * (∑ j : Fin 2, (x j) ^ 2)) ∧
    (∀ r : R, (∀ i : R, i = r) → (∀ b : Fin 3, I b = Finset.univ) →
      ∀ u : Fin 3 → S → ℝ,
        (∀ (b : Fin 3) (j : S), j ∉ J b → u b j = 0) →
        (∑ b : Fin 3, (![2, -2, -2] : Fin 3 → ℝ) b *
          (∑ j : S, W r j * u b j)) ^ 2 ≤
            (2 * Real.sqrt 3 * C) ^ 2 * (∑ b : Fin 3, ∑ j : S, (u b j) ^ 2)) := by
  /- @proof-region region.target-node.session.cf5710639fe79828 begin -/
  classical
  intro R S _ _ _ _ W C hC I J hbranch
  have hsum (u : Fin 3 → S → ℝ) (hu : ∀ b j, j ∉ J b → u b j = 0) :
      (∑ b : Fin 3, ∑ i ∈ I b, (∑ j : S, W i j * u b j) ^ 2) ≤
        C ^ 2 * (∑ b : Fin 3, ∑ j : S, (u b j) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => hbranch b (u b) (hu b)
  have hsqrt : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  refine ⟨hsum, ?_, ?_⟩
  · intro s hs hJ x
    let a : Fin 3 → ℝ := ![(x 0 + x 1) / 2, x 0 / 2, x 1 / 2]
    have hsingle : ({s} : Finset S) = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro j
      rw [hs j]
      simp
    have ha : (∑ b : Fin 3, (a b) ^ 2) ≤ (3 / 4 : ℝ) * ∑ j : Fin 2, (x j) ^ 2 := by
      simp [a, Fin.sum_univ_three, Fin.sum_univ_two]
      nlinarith [sq_nonneg (x 0 - x 1)]
    have h := hsum (fun b _ => a b) (by
      intro b j hj
      exact (hj (hJ b ▸ Finset.mem_univ j)).elim)
    simp only [← hsingle, Finset.sum_singleton] at h
    have hconst : C ^ 2 * (3 / 4 : ℝ) = (Real.sqrt 3 / 2 * C) ^ 2 := by
      calc
        _ = (Real.sqrt 3) ^ 2 * C ^ 2 / 4 := by rw [hsqrt]; ring
        _ = _ := by ring
    change (∑ b : Fin 3, ∑ i ∈ I b, (W i s * a b) ^ 2) ≤ _
    calc
      _ ≤ C ^ 2 * ∑ b : Fin 3, (a b) ^ 2 := h
      _ ≤ C ^ 2 * ((3 / 4 : ℝ) * ∑ j : Fin 2, (x j) ^ 2) :=
        mul_le_mul_of_nonneg_left ha (sq_nonneg C)
      _ = _ := by rw [← hconst]; ring
  · intro r hr hI u hu
    let y (b : Fin 3) : ℝ := ∑ j : S, W r j * u b j
    have hsingle : ({r} : Finset R) = Finset.univ := by
      apply Finset.eq_univ_iff_forall.mpr
      intro i
      rw [hr i]
      simp
    have hy : (∑ b : Fin 3, (y b) ^ 2) ≤ C ^ 2 * ∑ b : Fin 3, ∑ j : S, (u b j) ^ 2 := by
      simpa only [hI, ← hsingle, Finset.sum_singleton, y] using hsum u hu
    have hmerge : (∑ b : Fin 3, (![2, -2, -2] : Fin 3 → ℝ) b * y b) ^ 2 ≤
        12 * ∑ b : Fin 3, (y b) ^ 2 := by
      simp [Fin.sum_univ_three]
      nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0 + y 2), sq_nonneg (y 1 - y 2)]
    have hconst : (12 : ℝ) * C ^ 2 = (2 * Real.sqrt 3 * C) ^ 2 := by
      calc
        _ = 4 * (Real.sqrt 3) ^ 2 * C ^ 2 := by rw [hsqrt]; ring
        _ = _ := by ring
    change (∑ b : Fin 3, (![2, -2, -2] : Fin 3 → ℝ) b * y b) ^ 2 ≤ _
    calc
      _ ≤ 12 * ∑ b : Fin 3, (y b) ^ 2 := hmerge
      _ ≤ 12 * (C ^ 2 * ∑ b : Fin 3, ∑ j : S, (u b j) ^ 2) :=
        mul_le_mul_of_nonneg_left hy (by norm_num)
      _ = _ := by rw [← hconst]; ring
  /- @proof-region region.target-node.session.cf5710639fe79828 end -/

end Statlib.Imported
