import TaylorGrid
import Network

open scoped BigOperators

namespace LipschitzApproximation

def clipPositive (t : ℝ) : ℝ := relu t - relu (t - 1)

def clipSide (neg : Bool) (t : ℝ) : ℝ :=
  if neg then clipPositive (-t) else clipPositive t

theorem clipPositive_range (t : ℝ) : clipPositive t ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h0 : t ≤ 0
  · have h1 : t - 1 ≤ 0 := by linarith
    simp [clipPositive, relu, max_eq_right h0, max_eq_right h1]
  · by_cases h1 : t ≤ 1
    · have h0' : 0 ≤ t := (lt_of_not_ge h0).le
      simpa [clipPositive, relu, max_eq_left h0', max_eq_right (sub_nonpos.mpr h1)]
        using (show t ∈ Set.Icc (0 : ℝ) 1 from ⟨h0', h1⟩)
    · have h1' : 1 ≤ t := (lt_of_not_ge h1).le
      simp [clipPositive, relu, max_eq_left (zero_le_one.trans h1'),
        max_eq_left (sub_nonneg.mpr h1')]

theorem clipSide_range (neg : Bool) (t : ℝ) : clipSide neg t ∈ Set.Icc (0 : ℝ) 1 := by
  cases neg
  · exact clipPositive_range t
  · exact clipPositive_range (-t)

theorem clipSide_disjoint (t : ℝ) : clipSide false t = 0 ∨ clipSide true t = 0 := by
  rcases le_total t 0 with ht | ht
  · left
    simp [clipSide, clipPositive, relu, max_eq_right ht,
      max_eq_right (show t - 1 ≤ 0 by linarith)]
  · right
    simp [clipSide, clipPositive, relu, max_eq_right (neg_nonpos.mpr ht),
      max_eq_right (show -t - 1 ≤ 0 by linarith)]

def localFactor (p : ℕ) (ε : Bool) (t : ℝ) : ℝ :=
  if p = 0 then (if ε then 0 else 1) else
    (if ε then (-1 : ℝ) ^ p else 1) * (clipSide ε t) ^ p

theorem hat_mul_pow_signed (p : ℕ) (t : ℝ) :
    hat t * t ^ p = ∑ ε : Bool, hat t * localFactor p ε t := by
  by_cases h : 0 < hat t
  · have ht := abs_lt.mp ((hat_pos_iff t).mp h)
    cases p with
    | zero => simp [localFactor]
    | succ p =>
      rw [Fintype.sum_bool]
      rcases le_total 0 t with h0 | h0
      · have hp : clipSide false t = t := by
          simp [clipSide, clipPositive, relu, max_eq_left h0,
            max_eq_right (sub_nonpos.mpr ht.2.le)]
        have hm : clipSide true t = 0 := by
          simp [clipSide, clipPositive, relu, max_eq_right (neg_nonpos.mpr h0),
            max_eq_right (show -t - 1 ≤ 0 by linarith)]
        simp [localFactor, hp, hm]
      · have hp : clipSide false t = 0 := by
          simp [clipSide, clipPositive, relu, max_eq_right h0,
            max_eq_right (show t - 1 ≤ 0 by linarith)]
        have hm : clipSide true t = -t := by
          simp [clipSide, clipPositive, relu, max_eq_left (neg_nonneg.mpr h0),
            max_eq_right (show -t - 1 ≤ 0 by linarith [ht.1])]
        simp [localFactor, hp, hm, ← mul_pow]
  · have hzero := le_antisymm (le_of_not_gt h) (hat_nonneg t)
    simp [hzero]

def normalizedCoordinate {d K : ℕ} (τ : Node d K) (x : Point d) (i : Fin d) : ℝ :=
  (K : ℝ) * x i - (τ i).val

theorem localPatch_factorization {d K : ℕ} (hK : 0 < K)
    (τ : Node d K) (x : Point d) (α : MultiIndex d) :
    gridWeight τ x * monomial α (x - gridPoint τ) =
      (1 / (K : ℝ)) ^ order α *
        ∑ ε : Fin d → Bool, ∏ i,
          hat (normalizedCoordinate τ x i) * localFactor (α i) (ε i) (normalizedCoordinate τ x i) := by
  classical
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have he (i : Fin d) : (x - gridPoint τ) i = (1 / (K : ℝ)) * normalizedCoordinate τ x i := by
    change x i - ((τ i).val : ℝ) / K = _
    rw [normalizedCoordinate]
    field_simp [hK'.ne']
  have hm : monomial α (x - gridPoint τ) =
      (1 / (K : ℝ)) ^ order α * ∏ i, (normalizedCoordinate τ x i) ^ α i := by
    simp only [monomial, he, mul_pow, Finset.prod_mul_distrib, order, Finset.prod_pow_eq_pow_sum]
  rw [hm, ← mul_assoc, mul_comm (gridWeight τ x), mul_assoc]
  congr 1
  change (∏ i, hat (normalizedCoordinate τ x i)) *
    (∏ i, (normalizedCoordinate τ x i) ^ α i) = _
  rw [← Finset.prod_mul_distrib]
  simp_rw [hat_mul_pow_signed]
  rw [Fintype.prod_sum]

end LipschitzApproximation
