import LocalPatch
import Monomial
import MaxMin

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

theorem spectral_le_of_entries {p q : ℕ} (W : Matrix (Fin q) (Fin p) ℝ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ i j, |W i j| ≤ b) :
    (spectral W : ℝ) ≤ Real.sqrt ((p : ℝ) * q) * b := by
  apply spectral_le_of_sq _ (by positivity)
  intro x
  have hrow (i : Fin q) :
      (W *ᵥ x) i ^ 2 ≤ ((p : ℝ) * b ^ 2) * ∑ j, x j ^ 2 := by
    have hw : ∑ j, W i j ^ 2 ≤ (p : ℝ) * b ^ 2 := by
      calc
        _ ≤ ∑ _ : Fin p, b ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rw [← sq_abs (W i j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (h i j) _
        _ = _ := by simp
    exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (W i) x).trans
      (mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun j _ => sq_nonneg _))
  calc
    _ ≤ ∑ _ : Fin q, ((p : ℝ) * b ^ 2) * ∑ j, x j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      simp
      ring

abbrev PackIndex (d m : ℕ) := Fin (d * m)

abbrev packIndex {d m : ℕ} (i : Fin d) (j : Fin m) : PackIndex d m :=
  finProdFinEquiv (i, j)

private def patchInput {d K : ℕ} (τ : Node d K) : Affine d (d * 4) where
  weight := fun i j =>
    let v := finProdFinEquiv.symm i
    if j = v.1 then (![K, -(K : ℝ), K, -(K : ℝ)] : Vec 4) v.2 else 0
  bias := fun i =>
    let v := finProdFinEquiv.symm i
    let z := ((τ v.1).val : ℝ)
    ![-z, z, -z - 1, z - 1] v.2

private def clipMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  !![-1, -1, 0, 0; 1, 0, -1, 0; 0, 1, 0, -1]

private def patchClip (d : ℕ) : Affine (d * 4) (d * 3) where
  weight := fun i j =>
    let v := finProdFinEquiv.symm i
    let w := finProdFinEquiv.symm j
    if v.1 = w.1 then clipMatrix v.2 w.2 else 0
  bias := fun i => ![(1 : ℝ), 0, 0] (finProdFinEquiv.symm i).2

def patchPrep {d K : ℕ} (τ : Node d K) : Network d (d * 3) :=
  .hidden (patchInput τ) (.hidden (patchClip d) (.identity (d * 3)))

def normalizedSignals (t : ℝ) : Vec 3 :=
  ![hat t, clipSide false t, clipSide true t]

private theorem patchInput_eval {d K : ℕ} (τ : Node d K) (x : Point d) (i : Fin d) :
    (fun j : Fin 4 => (patchInput τ).eval x.ofLp (packIndex i j)) =
      ![normalizedCoordinate τ x i, -normalizedCoordinate τ x i,
        normalizedCoordinate τ x i - 1, -normalizedCoordinate τ x i - 1] := by
  funext j
  simp only [patchInput, Affine.eval, Pi.add_apply, Matrix.mulVec, dotProduct, packIndex,
    Equiv.symm_apply_apply]
  fin_cases j <;> simp [ite_mul, normalizedCoordinate] <;> ring

private theorem patchClip_eval {d : ℕ} (t : Vec d) (i : Fin d)
    (v : Vec (d * 4))
    (hv : ∀ j : Fin 4, v (packIndex i j) =
      ![relu (t i), relu (-(t i)), relu (t i - 1), relu (-t i - 1)] j) :
    (fun j : Fin 3 => relu ((patchClip d).eval v (packIndex i j))) =
      normalizedSignals (t i) := by
  have he (ℓ : Fin 3) : (patchClip d).eval v (packIndex i ℓ) =
      (clipMatrix *ᵥ (fun j => v (packIndex i j))) ℓ + ![(1 : ℝ), 0, 0] ℓ := by
    simp only [patchClip, Affine.eval, Pi.add_apply, Matrix.mulVec, dotProduct,
      Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp finProdFinEquiv]
    simp [Fintype.sum_prod_type, ite_mul, Finset.sum_ite_eq]
  have hrelu : ∀ j : Fin 3, relu (normalizedSignals (t i) j) = normalizedSignals (t i) j := by
    intro j
    apply relu_of_nonneg
    fin_cases j
    · exact hat_nonneg _
    · exact (clipSide_range false _).1
    · exact (clipSide_range true _).1
  funext j
  rw [he, show (fun j => v (packIndex i j)) = _ from funext hv]
  fin_cases j
  · simp [clipMatrix, Matrix.mulVec, dotProduct, sum_fin_four, normalizedSignals]
    rw [show -relu (t i) + -relu (-(t i)) + 1 = 1 - (relu (t i) + relu (-(t i))) by ring,
      relu_add_relu_neg]
    rfl
  · simpa [clipMatrix, Matrix.mulVec, dotProduct, sum_fin_four, normalizedSignals,
      clipSide, clipPositive, sub_eq_add_neg] using hrelu 1
  · simpa [clipMatrix, Matrix.mulVec, dotProduct, sum_fin_four, normalizedSignals,
      clipSide, clipPositive, sub_eq_add_neg] using hrelu 2

theorem patchPrep_eval {d K : ℕ} (τ : Node d K) (x : Point d)
    (i : Fin d) (j : Fin 3) :
    (patchPrep τ).eval x.ofLp (packIndex i j) = normalizedSignals (normalizedCoordinate τ x i) j := by
  change ((Network.identity (d * 3)).eval
    (fun k => relu ((patchClip d).eval (fun l => relu ((patchInput τ).eval x.ofLp l)) k)))
    (packIndex i j) = _
  rw [show ∀ y : Vec (d * 3), (Network.identity (d * 3)).eval y = y from
    fun y => by simp [Network.identity, Network.eval, Affine.eval]]
  apply congrFun (patchClip_eval (normalizedCoordinate τ x) i _ (fun k => ?_)) j
  rw [show (patchInput τ).eval x.ofLp (packIndex i k) = _ from congrFun (patchInput_eval τ x i) k]
  fin_cases k <;> rfl

theorem patchPrep_depth {d K : ℕ} (τ : Node d K) : (patchPrep τ).depth = 2 := rfl

theorem patchPrep_width {d K : ℕ} (τ : Node d K) : (patchPrep τ).width ≤ 4 * d := by
  simp [patchPrep, Network.identity, Network.width]
  omega

theorem patchPrep_ssnp {d K : ℕ} (τ : Node d K) :
    ((patchPrep τ).ssnp : ℝ) ≤
      (Real.sqrt ((d : ℝ) * (d * 4)) * Real.sqrt (((d * 4 : ℕ) : ℝ) * (d * 3))) * K := by
  have hinput : (spectral (patchInput τ).weight : ℝ) ≤ Real.sqrt ((d : ℝ) * (d * 4)) * K := by
    have he (i : Fin (d*4)) (j : Fin d) : |(patchInput τ).weight i j| ≤ (K : ℝ) := by
      obtain ⟨⟨v, w⟩, rfl⟩ := finProdFinEquiv.surjective i
      simp only [patchInput, Equiv.symm_apply_apply]
      by_cases h : j = v <;> fin_cases w <;> simp [h]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      spectral_le_of_entries (patchInput τ).weight (Nat.cast_nonneg K) he
  have hclip : (spectral (patchClip d).weight : ℝ) ≤ Real.sqrt (((d*4 : ℕ) : ℝ) * (d*3)) := by
    have h := spectral_le_of_entries (patchClip d).weight zero_le_one (b := 1) (fun i j => ?_)
    · simpa using h
    · obtain ⟨⟨v, w⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨v', w'⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [patchClip, Equiv.symm_apply_apply]
      by_cases h : v = v' <;> fin_cases w <;> fin_cases w' <;> norm_num [clipMatrix, h]
  simp only [patchPrep, Network.identity, Network.ssnp, Network.splitProductFrom, NNReal.coe_mul]
  refine (mul_le_mul
    ((NNReal.coe_le_coe.mpr (splitFactor_le_spectral _ _ _)).trans hinput)
    (mul_le_mul ((NNReal.coe_le_coe.mpr (splitFactor_le_spectral _ _ _)).trans hclip)
      (NNReal.coe_le_coe.mpr ((splitFactor_le_spectral _ _ _).trans (spectral_one_le _)))
      (by positivity) (Real.sqrt_nonneg _))
    (by positivity) (by positivity)).trans ?_
  simp only [NNReal.coe_one, mul_one]
  ring_nf
  exact le_rfl

end LipschitzApproximation
