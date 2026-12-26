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
theorem split_tent_selected_layer_norms_c057850f : ∀ (m n : ℕ) (hm : m ≤ 3) (hn : n ≤ 3)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (M : Matrix (Fin m) (Fin n) ℝ),
    let split := fun (k : ℕ) (S : Finset (Fin k)) =>
      ¬ ∃ i j : Fin k, i ∈ S ∧ j ∈ S ∧ i.val = 0 ∧ j.val = 1
    let mu : ℝ :=
      if I = ∅ ∨ J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (M.submatrix (fun i : {i : Fin m // i ∈ I} => i.val)
            (fun j : {j : Fin n // j ∈ J} => j.val)))‖
    (n = 1 → split m I →
      (∀ (i : Fin m) (j : Fin n), M i j = (if i.val = 1 then -1 else 1)) →
      mu ≤ Real.sqrt 2) ∧
    (∀ a : ℝ, 0 ≤ a → split m I → split n J →
      (∀ (i : Fin m) (j : Fin n), M i j =
        (if j.val < 2 then
          if i.val = 0 then -1 else if i.val = 1 then 1 else a
        else if i.val = 2 then 1 else 0)) →
      mu ≤ Real.exp (a / 2)) ∧
    (∀ a : ℝ, 0 ≤ a → m = 1 → split n J →
      (∀ (i : Fin m) (j : Fin n), M i j = (if j.val = 2 then 1 else a)) →
      mu ≤ Real.exp (a ^ (2 : ℕ) / 2)) := by
  /- @proof-region region.target-node.session.011822be2c741781 begin -/
  classical
  intro m n hm hn I J M split mu
  have hpart : ∀ (k : ℕ) (S : Finset (Fin k)) (f : {i : Fin k // i ∈ S} → ℝ),
      (∑ i, f i) = (∑ i with i.val.val < 2, f i) + (∑ i with ¬ i.val.val < 2, f i) := by
    intro k S f
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val.val < 2 <;> simp [hi]
  have hpieces : ∀ (k : ℕ) (hk : k ≤ 3) (S : Finset (Fin k)), split k S →
      ((Finset.univ.filter fun i : {i : Fin k // i ∈ S} => i.val.val < 2) = ∅ ∨
        ∃ i, i.val.val < 2 ∧ (Finset.univ.filter fun j : {j : Fin k // j ∈ S} => j.val.val < 2) = {i}) ∧
      ((Finset.univ.filter fun i : {i : Fin k // i ∈ S} => ¬ i.val.val < 2) = ∅ ∨
        ∃ i, ¬ i.val.val < 2 ∧ (Finset.univ.filter fun j : {j : Fin k // j ∈ S} => ¬ j.val.val < 2) = {i}) := by
    intro k hk S hs
    have hsingle (p : {i : Fin k // i ∈ S} → Prop) [DecidablePred p]
        (hp : ∀ i j, p i → p j → i = j) :
        (Finset.univ.filter p) = ∅ ∨ ∃ i, p i ∧ Finset.univ.filter p = {i} := by
      by_cases he : ∃ i, p i
      · obtain ⟨i, hi⟩ := he
        right
        refine ⟨i, hi, ?_⟩
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hj => hp j i hj hi, fun h => h.symm ▸ hi⟩
      · left
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun j hj => he ⟨j, (Finset.mem_filter.mp hj).2⟩
    constructor
    · apply hsingle
      intro i j hi hj
      apply Subtype.ext
      apply Fin.ext
      change i.val.val = j.val.val
      by_contra hne
      change i.val.val < 2 at hi
      change j.val.val < 2 at hj
      rcases (show (i.val.val = 0 ∧ j.val.val = 1) ∨ (j.val.val = 0 ∧ i.val.val = 1) by omega) with h | h
      · exact hs ⟨i.val, j.val, i.property, j.property, h.1, h.2⟩
      · exact hs ⟨j.val, i.val, j.property, i.property, h.1, h.2⟩
    · apply hsingle
      intro i j hi hj
      apply Subtype.ext
      apply Fin.ext
      change i.val.val = j.val.val
      change ¬ i.val.val < 2 at hi
      change ¬ j.val.val < 2 at hj
      have hi' := i.val.isLt
      have hj' := j.val.isLt
      omega
  let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (M.submatrix (fun i : {i : Fin m // i ∈ I} => i.val)
      (fun j : {j : Fin n // j ∈ J} => j.val)))
  have hnorm : ∀ (k : ℕ) (S : Finset (Fin k)) (z : EuclideanSpace ℝ {i : Fin k // i ∈ S}),
      ‖z‖ ^ 2 = ∑ i, (z.ofLp i) ^ 2 := by
    intros
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hT (z : EuclideanSpace ℝ {j : Fin n // j ∈ J}) (i : {i : Fin m // i ∈ I}) :
      (T z).ofLp i = ∑ j : {j : Fin n // j ∈ J}, M i.val j.val * z.ofLp j := by
    change ((Matrix.toEuclideanLin (M.submatrix Subtype.val Subtype.val)) z).ofLp i = _
    rw [Matrix.piLp_ofLp_toEuclideanLin, Matrix.toLin'_apply]
    rfl
  have hcontrol (C : ℝ) (hC : 0 ≤ C)
      (h : ∀ z : EuclideanSpace ℝ {j : Fin n // j ∈ J},
        (∑ i : {i : Fin m // i ∈ I}, ((T z).ofLp i) ^ 2) ≤ C ^ 2 * ‖z‖ ^ 2) : mu ≤ C := by
    change (if I = ∅ ∨ J = ∅ then 0 else ‖T‖) ≤ C
    split_ifs
    · exact hC
    · apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
      intro z hz
      have hh := h z
      rw [← hnorm, hz] at hh
      nlinarith [norm_nonneg (T z)]
  have hbound (k : ℕ) (hk : k ≤ 3) (S : Finset (Fin k)) (hs : split k S)
      (f : {i : Fin k // i ∈ S} → ℝ) (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
      (hlo : ∀ i, i.val.val < 2 → f i ≤ A) (hhi : ∀ i, ¬ i.val.val < 2 → f i ≤ B) :
      (∑ i, f i) ≤ A + B := by
    rw [hpart k S f]
    obtain ⟨hl, hh⟩ := hpieces k hk S hs
    apply add_le_add
    · rcases hl with h | ⟨i, hi, h⟩
      · rwa [h, Finset.sum_empty]
      · rw [h, Finset.sum_singleton]
        exact hlo i hi
    · rcases hh with h | ⟨i, hi, h⟩
      · rwa [h, Finset.sum_empty]
      · rw [h, Finset.sum_singleton]
        exact hhi i hi
  have hcoords (hs : split n J) (z : EuclideanSpace ℝ {j : Fin n // j ∈ J}) :
      ∃ x y : ℝ, ‖z‖ ^ 2 = x ^ 2 + y ^ 2 ∧
        (∀ c d : ℝ, (∑ j : {j : Fin n // j ∈ J},
          (if j.val.val < 2 then c else d) * z.ofLp j) = c * x + d * y) ∧
        (n = 1 → y = 0) := by
    let x := ∑ j : {j : Fin n // j ∈ J} with j.val.val < 2, z.ofLp j
    let y := ∑ j : {j : Fin n // j ∈ J} with ¬ j.val.val < 2, z.ofLp j
    refine ⟨x, y, ?_, ?_, ?_⟩
    · rw [hnorm, hpart]
      obtain ⟨hl, hh⟩ := hpieces n hn J hs
      dsimp only [x, y]
      rcases hl with hl | ⟨i, hi, hl⟩ <;> rcases hh with hh | ⟨j, hj, hh⟩ <;>
        rw [hl, hh] <;> simp only [Finset.sum_empty, Finset.sum_singleton] <;> ring
    · intro c d
      rw [hpart]
      obtain ⟨hl, hh⟩ := hpieces n hn J hs
      dsimp only [x, y]
      rcases hl with hl | ⟨i, hi, hl⟩ <;> rcases hh with hh | ⟨j, hj, hh⟩ <;>
        rw [hl, hh] <;> simp only [Finset.sum_empty, Finset.sum_singleton, mul_zero] <;> simp [*]
    · intro h
      obtain ⟨_, hh⟩ := hpieces n hn J hs
      rcases hh with hh | ⟨j, hj, hh⟩
      · dsimp only [y]
        rw [hh, Finset.sum_empty]
      · have := j.val.isLt
        omega
  have hdim (k : ℕ) (S : Finset (Fin k)) (h : k = 1) : split k S := by
    rintro ⟨i, j, _, _, _, hj⟩
    have := j.isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro hn1 hs hM
    apply hcontrol (Real.sqrt 2) (Real.sqrt_nonneg _)
    intro z
    obtain ⟨x, y, hz, hw, hy⟩ := hcoords (hdim n J hn1) z
    have hy0 := hy hn1
    have hrow (i : {i : Fin m // i ∈ I}) : ((T z).ofLp i) ^ 2 = x ^ 2 := by
      let c : ℝ := if i.val.val = 1 then -1 else 1
      have hval : (T z).ofLp i = c * x + c * y := by
        rw [hT, ← hw c c]
        apply Finset.sum_congr rfl
        intro j _
        rw [hM]
        simp [c]
      rw [hval, hy0]
      by_cases hi : i.val.val = 1 <;> simp [c, hi]
    calc
      _ ≤ x ^ 2 + x ^ 2 := hbound m hm I hs _ _ _ (sq_nonneg x) (sq_nonneg x)
        (fun i _ => (hrow i).le) (fun i _ => (hrow i).le)
      _ = (Real.sqrt 2) ^ 2 * ‖z‖ ^ 2 := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hz, hy0]
        ring
  · intro a ha hsI hsJ hM
    apply hcontrol (Real.exp (a / 2)) (Real.exp_nonneg _)
    intro z
    obtain ⟨x, y, hz, hw, _⟩ := hcoords hsJ z
    have hlo (i : {i : Fin m // i ∈ I}) (hi : i.val.val < 2) : ((T z).ofLp i) ^ 2 ≤ x ^ 2 := by
      let c : ℝ := if i.val.val = 0 then -1 else 1
      have hval : (T z).ofLp i = c * x + 0 * y := by
        rw [hT, ← hw c 0]
        apply Finset.sum_congr rfl
        intro j _
        rw [hM]
        by_cases hi0 : i.val.val = 0
        · simp [c, hi0]
        · have hi1 : i.val.val = 1 := by omega
          simp [c, hi1]
      rw [hval]
      by_cases hi0 : i.val.val = 0 <;> simp [c, hi0]
    have hhi (i : {i : Fin m // i ∈ I}) (hi : ¬ i.val.val < 2) :
        ((T z).ofLp i) ^ 2 ≤ (a * x + y) ^ 2 := by
      have hib := i.val.isLt
      have hi2 : i.val.val = 2 := by omega
      have hval : (T z).ofLp i = a * x + 1 * y := by
        rw [hT, ← hw a 1]
        apply Finset.sum_congr rfl
        intro j _
        simp [hM, hi2]
      rw [hval, one_mul]
    calc
      _ ≤ x ^ 2 + (a * x + y) ^ 2 := hbound m hm I hsI _ _ _ (sq_nonneg x) (sq_nonneg _) hlo hhi
      _ ≤ Real.exp (a / 2) ^ 2 * ‖z‖ ^ 2 := by
        rw [hz]
        let s := Real.sqrt (1 + (a / 2) ^ 2)
        let r := s + a / 2
        have hs0 : 0 ≤ s := Real.sqrt_nonneg _
        have hs2 : s ^ 2 = 1 + (a / 2) ^ 2 := Real.sq_sqrt (by positivity)
        have hrpos : 0 < r := by
          have hspos : 0 < s := by nlinarith [sq_nonneg (a / 2)]
          dsimp [r]
          linarith
        have hrEq : r ^ 2 - a * r - 1 = 0 := by
          dsimp [r]
          linear_combination hs2
        have hId : r * (r ^ 2 * (x ^ 2 + y ^ 2) - x ^ 2 - (a * x + y) ^ 2) =
            a * (x - r * y) ^ 2 := by
          linear_combination ((r + a) * x ^ 2 + r * y ^ 2) * hrEq
        have hquad : x ^ 2 + (a * x + y) ^ 2 ≤ r ^ 2 * (x ^ 2 + y ^ 2) := by
          have hp := (mul_nonneg_iff_of_pos_left hrpos).mp (hId.symm ▸ mul_nonneg ha (sq_nonneg (x - r * y)))
          linarith
        have hsle : s ≤ 1 + (a / 2) ^ 2 / 2 := by
          by_contra! hb
          have hp := mul_pos (show 0 < s - (1 + (a / 2) ^ 2 / 2) by linarith)
            (show 0 < s + (1 + (a / 2) ^ 2 / 2) by positivity)
          nlinarith [sq_nonneg ((a / 2) ^ 2)]
        have hex : 1 + a / 2 + (a / 2) ^ 2 / 2 ≤ Real.exp (a / 2) := by
          have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ a / 2 by positivity) 3
          norm_num [Finset.sum_range_succ, Nat.factorial_succ] at hsum
          linarith
        have hre : r ≤ Real.exp (a / 2) := by
          dsimp [r]
          linarith
        have hrsq : r ^ 2 ≤ Real.exp (a / 2) ^ 2 := by
          simpa only [pow_two] using mul_self_le_mul_self hrpos.le hre
        exact hquad.trans (mul_le_mul_of_nonneg_right hrsq (by positivity))
  · intro a ha hm1 hs hM
    apply hcontrol (Real.exp (a ^ 2 / 2)) (Real.exp_nonneg _)
    intro z
    obtain ⟨x, y, hz, hw, _⟩ := hcoords hs z
    have hrow (i : {i : Fin m // i ∈ I}) : (T z).ofLp i = a * x + y := by
      rw [hT, ← one_mul y, ← hw a 1]
      apply Finset.sum_congr rfl
      intro j _
      rw [hM]
      by_cases hj : j.val.val < 2
      · have hj2 : j.val.val ≠ 2 := by omega
        simp [hj, hj2]
      · have hjb := j.val.isLt
        have hj2 : j.val.val = 2 := by omega
        simp [hj2]
    calc
      _ ≤ (a * x + y) ^ 2 + 0 := hbound m hm I (hdim m I hm1) _ _ _ (sq_nonneg _) le_rfl
        (fun i _ => (congrArg (fun t : ℝ => t ^ 2) (hrow i)).le)
        (by
          intro i hi
          have hib := i.val.isLt
          omega)
      _ ≤ (1 + a ^ 2) * ‖z‖ ^ 2 := by
        rw [hz]
        nlinarith [sq_nonneg (x - a * y)]
      _ ≤ Real.exp (a ^ 2 / 2) ^ 2 * ‖z‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [pow_two (Real.exp (a ^ 2 / 2)), ← Real.exp_add]
        have hh : a ^ 2 / 2 + a ^ 2 / 2 = a ^ 2 := by ring
        rw [hh]
        simpa only [add_comm] using Real.add_one_le_exp (a ^ 2)
  /- @proof-region region.target-node.session.011822be2c741781 end -/

end Statlib.Imported
