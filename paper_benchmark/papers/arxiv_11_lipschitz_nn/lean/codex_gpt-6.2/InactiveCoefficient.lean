import CubeRestriction
import PartialHolder

open scoped BigOperators

namespace LipschitzApproximation

theorem HolderOnCube.radius_mono {d : ℕ} {s B C : ℝ} {f : Point d → ℝ}
    (hf : HolderOnCube s B f) (hBC : B ≤ C) : HolderOnCube s C f := by
  refine ⟨hf.1, fun α hα x hx => (hf.2.1 α hα x hx).trans hBC, ?_⟩
  intro α hα x hx y hy
  exact (hf.2.2 α hα x hx y hy).trans (mul_le_mul_of_nonneg_right hBC (by positivity))

theorem HolderOnCube.sum {d : ℕ} {ι : Type*} {s : ℝ} {T : Finset ι}
    {f : ι → Point d → ℝ} {B : ι → ℝ}
    (hf : ∀ i ∈ T, HolderOnCube s (B i) (f i)) :
    HolderOnCube s (∑ i ∈ T, B i) (fun x => ∑ i ∈ T, f i x) := by
  have he (α : MultiIndex d) (hα : order α ≤ degree s) (x : Point d) (hx : x ∈ cube d) :
      partialWithin α (fun x => ∑ i ∈ T, f i x) x = ∑ i ∈ T, partialWithin α (f i) x := by
    let E := evaluateDirections (coordinateAxis ∘ coordinateOfSlot α)
    change E (iteratedFDerivWithin ℝ (order α) (fun y => ∑ i ∈ T, f i y) (cube d) x) = _
    have hreg (i : ι) (hi : i ∈ T) : ContDiffWithinAt ℝ (order α : ℕ) (f i) (cube d) x :=
      ((hf i hi).1 x hx).of_le (by exact_mod_cast hα)
    rw [iteratedFDerivWithin_sum_apply (uniqueDiffOn_cube d) hx hreg, map_sum]
    rfl
  refine ⟨ContDiffOn.sum (fun i hi => (hf i hi).1), ?_, ?_⟩
  · intro α hα x hx
    rw [he α hα x hx]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i hi => (hf i hi).2.1 α hα x hx)
  · intro α hα x hx y hy
    rw [he α hα.le x hx, he α hα.le y hy, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => (hf i hi).2.2 α hα x hx y hy

noncomputable def inactiveCoefficient {d n q : ℕ} (e : Fin n ↪ Fin d)
    (a : (Fin q → Fin 2) → Point d) (sgn : (Fin q → Fin 2) → ℝ)
    (α : MultiIndex d) (f : Point d → ℝ) (z : Point n) : ℝ :=
  ∑ ν : Fin q → Fin 2, (sgn ν / (multiFactorial α : ℝ)) *
    partialWithin α f (frozenCoordinates e (a ν) z)

theorem inactiveCoefficient_holder {d n q : ℕ} {s : ℝ}
    (e : Fin n ↪ Fin d) {a : (Fin q → Fin 2) → Point d}
    (ha : ∀ ν, a ν ∈ cube d) {sgn : (Fin q → Fin 2) → ℝ} (hsgn : ∀ ν, |sgn ν| ≤ 1)
    {α : MultiIndex d} (hα : order α ≤ degree s) {f : Point d → ℝ}
    (hf : HolderOnCube s 1 f) :
    HolderOnCube (s-order α) ((2:ℝ)^q) (inactiveCoefficient e a sgn α f) := by
  have hmf : (1:ℝ) ≤ multiFactorial α := by
    exact_mod_cast (show 0 < multiFactorial α from Finset.prod_pos fun _ _ => Nat.factorial_pos _)
  have hpiece (ν : Fin q → Fin 2) : HolderOnCube (s-order α) 1
      (fun z => (sgn ν / (multiFactorial α : ℝ)) * partialWithin α f (frozenCoordinates e (a ν) z)) := by
    have hs := ((hf.partial α hα).freeze e (ha ν)).smul (sgn ν / (multiFactorial α : ℝ))
    apply hs.radius_mono
    rw [mul_one, abs_div, abs_of_pos (zero_lt_one.trans_le hmf)]
    exact (div_le_one₀ (zero_lt_one.trans_le hmf)).mpr ((hsgn ν).trans hmf)
  simpa [inactiveCoefficient, Finset.sum_const, Fintype.card_pi, nsmul_eq_mul] using
    HolderOnCube.sum (T := Finset.univ) (B := fun _ : Fin q → Fin 2 => 1) (fun ν _ => hpiece ν)

theorem inactiveCoefficient_mixed_bound {d n q : ℕ} {s : ℝ}
    (e : Fin n ↪ Fin d) {a : (Fin q → Fin 2) → Point d}
    (ha : ∀ ν, a ν ∈ cube d) {sgn : (Fin q → Fin 2) → ℝ} (hsgn : ∀ ν, |sgn ν| ≤ 1)
    {α : MultiIndex d} (hα : order α ≤ degree s) {f : Point d → ℝ}
    (hf : HolderOnCube s 1 f) (hs : 0 < s-order α)
    {h β : Fin n → ℝ} (hh : ∀ i, 0 < h i)
    (hβ : ∀ i, β i ∈ Set.Icc (0:ℝ) 2) (hβs : ∑ i, β i < s-order α)
    {z : Point n} (hz : z ∈ differenceRectangle h (List.ofFn fun i : Fin n => i)) :
    |mixedDifference h (inactiveCoefficient e a sgn α f) (List.ofFn fun i : Fin n => i) z| ≤
      (2:ℝ)^(q+n) * ∏ i, (h i)^(β i) := by
  have h := mixedDifference_holder hs (by positivity) (inactiveCoefficient_holder e ha hsgn hα hf)
    hh hβ hβs hz
  simpa [pow_add, mul_comm] using h

end LipschitzApproximation
