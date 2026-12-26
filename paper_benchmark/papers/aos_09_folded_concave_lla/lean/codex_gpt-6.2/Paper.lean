import Mathlib

/-!
# Strong Oracle Optimality of Folded Concave Penalized Estimation

Theorem 1 of Fan, Xue and Zou, following Supplement §5.1.
-/

open Set
open scoped BigOperators

namespace FoldedConcaveLLA

noncomputable section

abbrev Coefficients (p : ℕ) := Fin p → ℝ

variable {p : ℕ}

/-- The true support, denoted by `A` in the paper. -/
def active (truth : Coefficients p) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun j => truth j ≠ 0)

/-- The indices in the complement of the true support. -/
def inactive (truth : Coefficients p) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter (fun j => truth j = 0)

@[simp] theorem mem_active {truth : Coefficients p} {j : Fin p} :
    j ∈ active truth ↔ truth j ≠ 0 := by
  classical
  simp [active]

@[simp] theorem mem_inactive {truth : Coefficients p} {j : Fin p} :
    j ∈ inactive truth ↔ truth j = 0 := by
  classical
  simp [inactive]

/-- Feasible vectors in the oracle problem (2). -/
def oracleDomain (truth : Coefficients p) : Set (Coefficients p) :=
  {β | ∀ j ∈ inactive truth, β j = 0}

/-- The support-restricted loss has the stated unique oracle minimizer. -/
structure IsOracle (loss : Coefficients p → ℝ) (truth oracle : Coefficients p) : Prop where
  feasible : oracle ∈ oracleDomain truth
  minimizes : IsMinOn loss (oracleDomain truth) oracle
  unique : ∀ β ∈ oracleDomain truth, loss β = loss oracle → β = oracle

/-- The partial derivative along the `j`th canonical coordinate vector. -/
def partialDeriv (loss : Coefficients p → ℝ) (β : Coefficients p) (j : Fin p) : ℝ :=
  fderiv ℝ loss β (Pi.single j 1)

/-- The penalty derivative on positive arguments and its right derivative at zero. -/
def penaltySlope (penalty : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then derivWithin penalty (Ici 0) 0 else deriv penalty t

/-- Conditions (i)–(iv) on the folded concave penalty. -/
structure FoldedConcavePenalty (penalty : ℝ → ℝ) (lam a a₁ a₂ : ℝ) : Prop where
  a₁_pos : 0 < a₁
  a₂_pos : 0 < a₂
  a₂_lt_a : a₂ < a
  increasing : MonotoneOn penalty (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) penalty
  differentiable_pos : ∀ t > 0, DifferentiableAt ℝ penalty t
  differentiable_right_zero : DifferentiableWithinAt ℝ penalty (Ici 0) 0
  slope_zero_lower : a₁ * lam ≤ penaltySlope penalty 0
  slope_small_lower : ∀ t ∈ Ioc 0 (a₂ * lam), a₁ * lam ≤ penaltySlope penalty t
  slope_large_zero : ∀ t ≥ 0, a * lam ≤ t → penaltySlope penalty t = 0

/-- (A0) as a lower bound on every active coordinate magnitude. -/
def MinimumSignal (truth : Coefficients p) (lam a : ℝ) : Prop :=
  ∀ j ∈ active truth, (a + 1) * lam < |truth j|

/-- The intersection `E₁` in Theorem 1. Finite products carry the maximum norm. -/
def OneStepEvent (loss : Coefficients p → ℝ) (truth initial oracle : Coefficients p)
    (lam a₁ a₂ : ℝ) : Prop :=
  ‖initial - truth‖ ≤ min 1 a₂ * lam ∧
    ‖fun j : ↥(inactive truth) => partialDeriv loss oracle j‖ < a₁ * lam

/-- The initial weights in Algorithm 1. -/
def llaWeights (penalty : ℝ → ℝ) (initial : Coefficients p) (j : Fin p) : ℝ :=
  penaltySlope penalty |initial j|

/-- The weighted ℓ₁ objective for one LLA step. -/
def llaObjective (loss : Coefficients p → ℝ) (penalty : ℝ → ℝ)
    (initial β : Coefficients p) : ℝ :=
  loss β + ∑ j, llaWeights penalty initial j * |β j|

/-- Algorithm 1, step (2.a), applied with weights from `initial`. -/
def IsLLAStep (loss : Coefficients p → ℝ) (penalty : ℝ → ℝ)
    (initial next : Coefficients p) : Prop :=
  IsMinOn (llaObjective loss penalty initial) univ next

/-- The weighted objective restricted to inactive penalty terms in (9). -/
def inactiveObjective (loss : Coefficients p → ℝ) (truth : Coefficients p)
    (weights : Fin p → ℝ) (β : Coefficients p) : ℝ :=
  loss β + ∑ j ∈ inactive truth, weights j * |β j|

private theorem abs_coordinate_error_le_norm (initial truth : Coefficients p) (j : Fin p) :
    |initial j - truth j| ≤ ‖initial - truth‖ := by
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (initial - truth) j

/-- The initialization inequality makes active weights zero and inactive weights large. -/
theorem initial_weight_bounds {penalty : ℝ → ℝ} {lam a a₁ a₂ : ℝ}
    {truth initial : Coefficients p}
    (hPenalty : FoldedConcavePenalty penalty lam a a₁ a₂)
    (hSignal : MinimumSignal truth lam a)
    (hInit : ‖initial - truth‖ ≤ min 1 a₂ * lam) :
    (∀ j ∈ active truth, llaWeights penalty initial j = 0) ∧
    (∀ j ∈ inactive truth, a₁ * lam ≤ llaWeights penalty initial j) := by
  have ha₀ : 0 < min 1 a₂ := lt_min (by norm_num) hPenalty.a₂_pos
  have hLam : 0 ≤ lam :=
    nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hInit) ha₀
  have hInit₁ : ‖initial - truth‖ ≤ lam := by
    calc
      ‖initial - truth‖ ≤ min 1 a₂ * lam := hInit
      _ ≤ 1 * lam := mul_le_mul_of_nonneg_right (min_le_left _ _) hLam
      _ = lam := one_mul _
  constructor
  · intro j hj
    have hTriangle : |truth j| ≤ |initial j| + |initial j - truth j| := by
      simpa only [sub_zero, abs_sub_comm (truth j) (initial j), add_comm] using
        abs_sub_le (truth j) (initial j) 0
    have hError := (abs_coordinate_error_le_norm initial truth j).trans hInit₁
    have hLarge : a * lam < |initial j| := by
      have hSignalj := hSignal j hj
      linarith [add_mul a 1 lam]
    exact hPenalty.slope_large_zero _ (abs_nonneg _) hLarge.le
  · intro j hj
    have hSmall : |initial j| ≤ a₂ * lam := by
      have hCoord := abs_coordinate_error_le_norm initial truth j
      rw [mem_inactive.mp hj, sub_zero] at hCoord
      exact (hCoord.trans hInit).trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hLam)
    unfold llaWeights
    by_cases hz : |initial j| = 0
    · rw [hz]
      exact hPenalty.slope_zero_lower
    · exact hPenalty.slope_small_lower _ ⟨(abs_nonneg _).lt_of_ne' hz, hSmall⟩

/-- Equation (9), since every penalty summand on `A` vanishes. -/
theorem llaObjective_eq_inactive {loss : Coefficients p → ℝ} {penalty : ℝ → ℝ}
    {truth initial : Coefficients p}
    (hActive : ∀ j ∈ active truth, llaWeights penalty initial j = 0)
    (β : Coefficients p) :
    llaObjective loss penalty initial β =
      inactiveObjective loss truth (llaWeights penalty initial) β := by
  classical
  unfold llaObjective inactiveObjective
  congr 1
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  have hja : j ∈ active truth := mem_active.mpr (fun hz => hj (mem_inactive.mpr hz))
  rw [hActive j hja, zero_mul]

private theorem loss_hasDerivAt_along {loss : Coefficients p → ℝ} {β : Coefficients p}
    (hDiff : DifferentiableAt ℝ loss β) (v : Coefficients p) :
    HasDerivAt (fun t : ℝ => loss (β + t • v)) (fderiv ℝ loss β v) 0 := by
  have hLine : HasDerivAt (fun t : ℝ => β + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add β
  exact hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)

/-- Equation (3) follows from minimizing along each feasible coordinate line. -/
theorem partial_eq_zero_on_active {loss : Coefficients p → ℝ}
    {truth oracle : Coefficients p} (hOracle : IsOracle loss truth oracle)
    (hDiff : DifferentiableAt ℝ loss oracle) {j : Fin p} (hj : j ∈ active truth) :
    partialDeriv loss oracle j = 0 := by
  classical
  have hLine (t : ℝ) : oracle + t • (Pi.single j 1 : Coefficients p) ∈ oracleDomain truth := by
    intro k hk
    have hkj : k ≠ j := fun heq => (mem_active.mp hj) (heq ▸ mem_inactive.mp hk)
    simp [hkj, hOracle.feasible k hk]
  have hMin : IsMinOn (fun t : ℝ => loss (oracle + t • (Pi.single j 1 : Coefficients p)))
      univ 0 := by
    intro t _
    simpa using hOracle.minimizes (hLine t)
  exact (hMin.isLocalMin (by simp)).hasDerivAt_eq_zero
    (loss_hasDerivAt_along hDiff (Pi.single j 1))

private theorem fderiv_apply_eq_sum_partial {loss : Coefficients p → ℝ}
    (β v : Coefficients p) :
    fderiv ℝ loss β v = ∑ j, partialDeriv loss β j * v j := by
  classical
  have hExpand : (∑ j : Fin p, v j • (Pi.single j 1 : Coefficients p)) = v := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_lhs => rw [← hExpand]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, partialDeriv, mul_comm]

/-- The supporting-hyperplane inequality for a differentiable convex loss. -/
theorem loss_tangent_le {loss : Coefficients p → ℝ}
    (hConvex : ConvexOn ℝ univ loss) {x : Coefficients p}
    (hDiff : DifferentiableAt ℝ loss x) (β : Coefficients p) :
    loss x + ∑ j, partialDeriv loss x j * (β j - x j) ≤ loss β := by
  let line : ℝ →ᵃ[ℝ] Coefficients p := AffineMap.lineMap x β
  have hConvexLine : ConvexOn ℝ univ (loss ∘ line) := by
    simpa only [preimage_univ] using hConvex.comp_affineMap line
  have hDeriv : HasDerivAt (loss ∘ line) (fderiv ℝ loss x (β - x)) 0 := by
    simpa only [Function.comp_def, line, AffineMap.lineMap_apply_module', add_comm] using
      loss_hasDerivAt_along hDiff (β - x)
  have hSlope := hConvexLine.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hDeriv
  have hBound : fderiv ℝ loss x (β - x) ≤ loss β - loss x := by
    simpa [slope_def_field, line] using hSlope
  change loss x + (∑ j, partialDeriv loss x j * (β - x) j) ≤ loss β
  rw [← fderiv_apply_eq_sum_partial x (β - x)]
  linarith

/-- Equation (10) uses oracle stationarity to leave only inactive gradient terms. -/
theorem oracle_tangent_le_inactive {loss : Coefficients p → ℝ}
    {truth oracle : Coefficients p} (hOracle : IsOracle loss truth oracle)
    (hConvex : ConvexOn ℝ univ loss) (hDiff : DifferentiableAt ℝ loss oracle)
    (β : Coefficients p) :
    loss oracle + ∑ j ∈ inactive truth, partialDeriv loss oracle j * (β j - oracle j) ≤ loss β := by
  classical
  have hSum : ∑ j ∈ inactive truth, partialDeriv loss oracle j * (β j - oracle j) =
      ∑ j, partialDeriv loss oracle j * (β j - oracle j) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hja : j ∈ active truth := mem_active.mpr (fun hz => hj (mem_inactive.mpr hz))
    rw [partial_eq_zero_on_active hOracle hDiff hja, zero_mul]
  rw [hSum]
  exact loss_tangent_le hConvex hDiff β

private theorem inactiveObjective_eq_loss {loss : Coefficients p → ℝ}
    {truth β : Coefficients p} {weights : Fin p → ℝ} (hβ : β ∈ oracleDomain truth) :
    inactiveObjective loss truth weights β = loss β := by
  unfold inactiveObjective
  rw [Finset.sum_eq_zero (fun j hj => by rw [hβ j hj, abs_zero, mul_zero]), add_zero]

private theorem sign_mul_abs (x : ℝ) : Real.sign x * |x| = x := by
  obtain hx | rfl | hx := lt_trichotomy x 0
  · simp [Real.sign_of_neg hx, abs_of_neg hx]
  · simp
  · simp [Real.sign_of_pos hx, abs_of_pos hx]

/-- The first objective-gap inequality following (10), with the gradient sign from (10). -/
theorem inactiveObjective_gap_ge {loss : Coefficients p → ℝ}
    {truth oracle : Coefficients p} {weights : Fin p → ℝ}
    (hOracle : IsOracle loss truth oracle) (hConvex : ConvexOn ℝ univ loss)
    (hDiff : DifferentiableAt ℝ loss oracle) (β : Coefficients p) :
    (∑ j ∈ inactive truth, (weights j + partialDeriv loss oracle j * Real.sign (β j)) * |β j|) ≤
      inactiveObjective loss truth weights β - inactiveObjective loss truth weights oracle := by
  rw [inactiveObjective_eq_loss hOracle.feasible, inactiveObjective]
  have hTangent := oracle_tangent_le_inactive hOracle hConvex hDiff β
  calc
    _ = (∑ j ∈ inactive truth, weights j * |β j|) +
          ∑ j ∈ inactive truth, partialDeriv loss oracle j * (β j - oracle j) := by
        simp only [add_mul, mul_assoc, sign_mul_abs, Finset.sum_add_distrib]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [hOracle.feasible j hj, sub_zero]
    _ ≤ _ := by linarith

private theorem score_coefficient_pos {q g : ℝ} (hScore : |g| < q) (x : ℝ) :
    0 < q + g * Real.sign x := by
  obtain h | h | h := Real.sign_apply_eq x
  · rw [h, mul_neg_one]
    linarith [le_abs_self g]
  · rw [h, mul_zero, add_zero]
    exact (abs_nonneg _).trans_lt hScore
  · rw [h, mul_one]
    linarith [neg_abs_le g]

/-- The lower bound with `a₁ * lam` is nonnegative and strict off the oracle domain. -/
theorem inactiveObjective_separation {loss : Coefficients p → ℝ}
    {truth oracle : Coefficients p} {weights : Fin p → ℝ} {q : ℝ}
    (hOracle : IsOracle loss truth oracle) (hConvex : ConvexOn ℝ univ loss)
    (hDiff : DifferentiableAt ℝ loss oracle)
    (hWeight : ∀ j ∈ inactive truth, q ≤ weights j)
    (hScore : ∀ j ∈ inactive truth, |partialDeriv loss oracle j| < q)
    (β : Coefficients p) :
    inactiveObjective loss truth weights oracle ≤ inactiveObjective loss truth weights β ∧
      (β ∉ oracleDomain truth →
        inactiveObjective loss truth weights oracle < inactiveObjective loss truth weights β) := by
  let term (j : Fin p) := (q + partialDeriv loss oracle j * Real.sign (β j)) * |β j|
  have hTerm (j : Fin p) (hj : j ∈ inactive truth) : 0 < q + partialDeriv loss oracle j *
      Real.sign (β j) := score_coefficient_pos (hScore j hj) (β j)
  have hNonneg (j : Fin p) (hj : j ∈ inactive truth) : 0 ≤ term j :=
    mul_nonneg (hTerm j hj).le (abs_nonneg _)
  have hBound : (∑ j ∈ inactive truth, term j) ≤
      inactiveObjective loss truth weights β - inactiveObjective loss truth weights oracle := by
    apply le_trans _ (inactiveObjective_gap_ge hOracle hConvex hDiff β)
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (add_le_add_left (hWeight j hj) _) (abs_nonneg _)
  constructor
  · have hNonnegSum := Finset.sum_nonneg hNonneg
    linarith
  · intro hOff
    have hWitness : ∃ j ∈ inactive truth, β j ≠ 0 := by
      simpa only [oracleDomain, mem_setOf_eq, not_forall, exists_prop] using hOff
    obtain ⟨j, hj, hz⟩ := hWitness
    have hStrictSum : 0 < ∑ k ∈ inactive truth, term k :=
      (Finset.sum_pos_iff_of_nonneg hNonneg).mpr ⟨j, hj, mul_pos (hTerm j hj) (abs_pos.mpr hz)⟩
    linarith

/-- Theorem 1. On `E₁`, the oracle is the unique solution of the first LLA subproblem. -/
theorem theorem_1 {loss : Coefficients p → ℝ} {penalty : ℝ → ℝ}
    {truth initial oracle : Coefficients p} {lam a a₁ a₂ : ℝ}
    (hConvex : ConvexOn ℝ univ loss) (hDiff : Differentiable ℝ loss)
    (hOracle : IsOracle loss truth oracle)
    (hPenalty : FoldedConcavePenalty penalty lam a a₁ a₂)
    (hSignal : MinimumSignal truth lam a)
    (hEvent : OneStepEvent loss truth initial oracle lam a₁ a₂) :
    ∀ next, IsLLAStep loss penalty initial next ↔ next = oracle := by
  obtain ⟨hInit, hGradient⟩ := hEvent
  obtain ⟨hActive, hInactive⟩ := initial_weight_bounds hPenalty hSignal hInit
  have hScore (j : Fin p) (hj : j ∈ inactive truth) : |partialDeriv loss oracle j| < a₁ * lam := by
    have hCoord := norm_le_pi_norm
      (fun k : ↥(inactive truth) => partialDeriv loss oracle k) ⟨j, hj⟩
    exact (Real.norm_eq_abs _ ▸ hCoord).trans_lt hGradient
  have hGap (β : Coefficients p) :=
    inactiveObjective_separation hOracle hConvex (hDiff oracle) hInactive hScore β
  intro next
  constructor
  · intro hNext
    have hLe : inactiveObjective loss truth (llaWeights penalty initial) next ≤
        inactiveObjective loss truth (llaWeights penalty initial) oracle := by
      simpa only [llaObjective_eq_inactive hActive] using hNext (mem_univ oracle)
    have hFeasible : next ∈ oracleDomain truth := by
      by_contra hOff
      exact (not_lt_of_ge hLe) ((hGap next).2 hOff)
    have hEq := le_antisymm hLe (hGap next).1
    rw [inactiveObjective_eq_loss hFeasible, inactiveObjective_eq_loss hOracle.feasible] at hEq
    exact hOracle.unique next hFeasible hEq
  · rintro rfl β _
    simpa only [llaObjective_eq_inactive hActive] using (hGap β).1

end

end FoldedConcaveLLA

#print axioms FoldedConcaveLLA.theorem_1
