import IntermediateIdentity

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Branch expansion of the active-coordinate theta factor -/

/-- One factor in the product expansion of the active-coordinate theta term. -/
abbrev ThetaSlot {d : ℕ} (α : MultiIndex d) :=
  Fin (alphaQ α) ⊕ Sigma (fun i : Fin (alphaQ α) => Fin (alphaActiveOrder α i - 1))

/-- All order-two-and-higher coordinates are expanded into two Boolean branches. -/
abbrev ThetaBranch {d : ℕ} (α : MultiIndex d) := Fin (alphaQ α) → Bool

lemma card_thetaBranch {d : ℕ} (α : MultiIndex d) :
    Fintype.card (ThetaBranch α) = 2 ^ alphaQ α := by
  change Fintype.card (Fin (alphaQ α) → Bool) = 2 ^ alphaQ α
  rw [Fintype.card_fun]
  simp [Fintype.card_bool]

noncomputable def thetaScalarCoord {d : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) (i : Fin (alphaQ α)) (b : Bool) : ℝ :=
  if 2 ≤ alphaActiveOrder α i then
    (1 / 2 : ℝ) *
      (if b then (-1 : ℝ) ^ (alphaActiveOrder α i +
          (if η i then (1 : ℕ) else 0)) else 1)
  else if b then 0 else 1

noncomputable def thetaScalar {d : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) (τ : ThetaBranch α) : ℝ :=
  ∏ i : Fin (alphaQ α), thetaScalarCoord α η i (τ i)

noncomputable def thetaSlotFactor {d : ℕ} (K : ℕ) (α : MultiIndex d)
    (xA : Fin (alphaQ α) → ℝ) (τ : ThetaBranch α) : ThetaSlot α → ℝ
  | Sum.inl i => interpR K (xA i)
  | Sum.inr p =>
      if τ p.1 then interpHat K false (xA p.1) else interpHat K true (xA p.1)

noncomputable def thetaProduct {d : ℕ} (K : ℕ) (α : MultiIndex d)
    (xA : Fin (alphaQ α) → ℝ) (τ : ThetaBranch α) : ℝ :=
  ∏ s : ThetaSlot α, thetaSlotFactor K α xA τ s

lemma theta_scalar_coord_abs_le_one {d : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) (i : Fin (alphaQ α)) (b : Bool) :
    |thetaScalarCoord α η i b| ≤ 1 := by
  by_cases h2 : 2 ≤ alphaActiveOrder α i
  · unfold thetaScalarCoord
    rw [if_pos h2]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsign : |(-1 : ℝ) ^ (alphaActiveOrder α i +
        (if η i then (1 : ℕ) else 0))| = 1 := by
      rw [abs_pow]
      norm_num
    by_cases hb : b
    · simp [hb, hsign]
      norm_num
    · simp [hb]
      norm_num
  · unfold thetaScalarCoord
    rw [if_neg h2]
    cases b <;> norm_num

lemma theta_scalar_abs_le_one {d : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) (τ : ThetaBranch α) :
    |thetaScalar α η τ| ≤ 1 := by
  unfold thetaScalar
  rw [Finset.abs_prod]
  calc
    (∏ i : Fin (alphaQ α), |thetaScalarCoord α η i (τ i)|)
        ≤ ∏ _i : Fin (alphaQ α), (1 : ℝ) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro i _
            exact abs_nonneg _
          · intro i _
            exact theta_scalar_coord_abs_le_one α η i (τ i)
    _ = 1 := by simp

lemma theta_scalar_coord_abs_sum {d : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) (i : Fin (alphaQ α)) :
    (∑ b : Bool, |thetaScalarCoord α η i b|) = 1 := by
  have hsign : ∀ n : ℕ, |(-1 : ℝ) ^ n| = 1 := by
    intro n
    rw [abs_pow]
    norm_num
  rw [Fintype.sum_bool]
  unfold thetaScalarCoord
  by_cases h2 : 2 ≤ alphaActiveOrder α i
  · simp [h2, hsign]
    norm_num
  · simp [h2]

lemma theta_scalar_abs_sum {d : ℕ} (α : MultiIndex d)
    (η : Fin (alphaQ α) → Bool) :
    (∑ τ : ThetaBranch α, |thetaScalar α η τ|) = 1 := by
  calc
    (∑ τ : ThetaBranch α, |thetaScalar α η τ|)
        = ∑ τ : ThetaBranch α,
            ∏ i : Fin (alphaQ α), |thetaScalarCoord α η i (τ i)| := by
          refine Finset.sum_congr rfl ?_
          intro τ _
          simp [thetaScalar, Finset.abs_prod]
    _ = ∏ i : Fin (alphaQ α),
          ∑ b : Bool, |thetaScalarCoord α η i b| := by
          rw [Fintype.prod_sum]
    _ = 1 := by
          have hprod : (∏ i : Fin (alphaQ α),
              ∑ b : Bool, |thetaScalarCoord α η i b|) =
              ∏ _i : Fin (alphaQ α), (1 : ℝ) :=
            Finset.prod_congr rfl (fun i _ => theta_scalar_coord_abs_sum α η i)
          rw [hprod]
          simp

lemma thetaProduct_eq_prod_interpR_mul_pow {d : ℕ} (K : ℕ) (α : MultiIndex d)
    (xA : Fin (alphaQ α) → ℝ) (τ : ThetaBranch α) :
    thetaProduct K α xA τ =
      ∏ i : Fin (alphaQ α),
        interpR K (xA i) *
          (if 2 ≤ alphaActiveOrder α i then
            (if τ i then interpHat K false (xA i) else interpHat K true (xA i)) ^
              (alphaActiveOrder α i - 1)
          else 1) := by
  unfold thetaProduct thetaSlotFactor
  rw [Fintype.prod_sum_type, Fintype.prod_sigma]
  calc
    (∏ i : Fin (alphaQ α), interpR K (xA i)) *
        (∏ i : Fin (alphaQ α), ∏ _m : Fin (alphaActiveOrder α i - 1),
          if τ i then interpHat K false (xA i) else interpHat K true (xA i))
        = ∏ i : Fin (alphaQ α),
            interpR K (xA i) *
              (∏ _m : Fin (alphaActiveOrder α i - 1),
                if τ i then interpHat K false (xA i) else interpHat K true (xA i)) := by
          rw [Finset.prod_mul_distrib]
    _ = ∏ i : Fin (alphaQ α),
          interpR K (xA i) *
            (if 2 ≤ alphaActiveOrder α i then
              (if τ i then interpHat K false (xA i) else interpHat K true (xA i)) ^
                (alphaActiveOrder α i - 1)
            else 1) := by
          refine Finset.prod_congr rfl ?_
          intro i _
          have hpos : 1 ≤ alphaActiveOrder α i := alphaActiveEquiv_is_active α i
          by_cases h2 : 2 ≤ alphaActiveOrder α i
          · rw [if_pos h2]
            simp [Finset.prod_const]
          · have ha1 : alphaActiveOrder α i = 1 := by omega
            rw [if_neg h2]
            simp [ha1]

lemma theta_coord_expansion {d K : ℕ} {α : MultiIndex d}
    {η : Fin (alphaQ α) → Bool} (hη : alphaEtaValid α η)
    (xA : Fin (alphaQ α) → ℝ) (i : Fin (alphaQ α)) :
    let H0 := interpHat K false (xA i)
    let H1 := interpHat K true (xA i)
    interpR K (xA i) *
        interpBracket (alphaActiveOrder α i)
          (if η i then (1 : ℕ) else 0) H0 H1 =
      ∑ b : Bool,
        thetaScalarCoord α η i b *
          (interpR K (xA i) *
            (if 2 ≤ alphaActiveOrder α i then
              (if b then H0 else H1) ^ (alphaActiveOrder α i - 1)
            else 1)) := by
  classical
  dsimp only
  by_cases h2 : 2 ≤ alphaActiveOrder α i
  · have hpos : 1 ≤ alphaActiveOrder α i := alphaActiveEquiv_is_active α i
    rw [Fintype.sum_bool]
    simp only [thetaScalarCoord, h2, if_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold interpBracket
    ring
  · have ha1 : alphaActiveOrder α i = 1 := by
      have hpos : 1 ≤ alphaActiveOrder α i := alphaActiveEquiv_is_active α i
      omega
    have hηi : η i = true := hη i ha1
    rw [Fintype.sum_bool]
    simp [thetaScalarCoord, h2, ha1, hηi, interpBracket]

lemma interpTheta_eq_sum_thetaBranches {d K : ℕ} {α : MultiIndex d}
    {η : Fin (alphaQ α) → Bool} (hη : alphaEtaValid α η)
    (xA : Fin (alphaQ α) → ℝ) :
    interpTheta K α η xA =
      ∑ τ : ThetaBranch α, thetaScalar α η τ * thetaProduct K α xA τ := by
  classical
  calc
    interpTheta K α η xA
        = ∏ i : Fin (alphaQ α),
            ∑ b : Bool,
              thetaScalarCoord α η i b *
                (interpR K (xA i) *
                  (if 2 ≤ alphaActiveOrder α i then
                    (if b then interpHat K false (xA i) else interpHat K true (xA i)) ^
                      (alphaActiveOrder α i - 1)
                  else 1)) := by
          unfold interpTheta
          refine Finset.prod_congr rfl ?_
          intro i _
          exact theta_coord_expansion (K := K) hη xA i
    _ = ∑ τ : ThetaBranch α,
          ∏ i : Fin (alphaQ α),
            thetaScalarCoord α η i (τ i) *
              (interpR K (xA i) *
                (if 2 ≤ alphaActiveOrder α i then
                  (if τ i then interpHat K false (xA i) else interpHat K true (xA i)) ^
                    (alphaActiveOrder α i - 1)
                else 1)) := by
          rw [Fintype.prod_sum]
    _ = ∑ τ : ThetaBranch α, thetaScalar α η τ * thetaProduct K α xA τ := by
          refine Finset.sum_congr rfl ?_
          intro τ _
          rw [Finset.prod_mul_distrib, thetaProduct_eq_prod_interpR_mul_pow]
          rfl

lemma thetaSlotFactor_nonneg {d K : ℕ} {α : MultiIndex d}
    (xA : Fin (alphaQ α) → ℝ) (τ : ThetaBranch α) (s : ThetaSlot α) :
    0 ≤ thetaSlotFactor K α xA τ s := by
  rcases s with i | p
  · exact interpR_nonneg K (xA i)
  · simp only [thetaSlotFactor]
    split_ifs
    · exact interpHat_nonneg K false (xA p.1)
    · exact interpHat_nonneg K true (xA p.1)

lemma thetaSlotFactor_le_one {d K : ℕ} (hK : 0 < K) {α : MultiIndex d}
    {xA : Fin (alphaQ α) → ℝ} (hx0 : ∀ i, 0 ≤ xA i) (hx1 : ∀ i, xA i ≤ 1)
    (τ : ThetaBranch α) (s : ThetaSlot α) :
    thetaSlotFactor K α xA τ s ≤ 1 := by
  rcases s with i | p
  · exact interpR_le_one K hK (hx0 i) (hx1 i)
  · simp only [thetaSlotFactor]
    split_ifs
    · exact interpHat_le_one K hK (hx0 p.1) (hx1 p.1) false
    · exact interpHat_le_one K hK (hx0 p.1) (hx1 p.1) true

lemma thetaProduct_nonneg {d K : ℕ} {α : MultiIndex d}
    (xA : Fin (alphaQ α) → ℝ) (τ : ThetaBranch α) :
    0 ≤ thetaProduct K α xA τ := by
  unfold thetaProduct
  exact Finset.prod_nonneg (fun s _ => thetaSlotFactor_nonneg xA τ s)

lemma thetaProduct_le_one {d K : ℕ} (hK : 0 < K) {α : MultiIndex d}
    {xA : Fin (alphaQ α) → ℝ} (hx0 : ∀ i, 0 ≤ xA i) (hx1 : ∀ i, xA i ≤ 1)
    (τ : ThetaBranch α) :
    thetaProduct K α xA τ ≤ 1 := by
  unfold thetaProduct
  calc
    (∏ s : ThetaSlot α, thetaSlotFactor K α xA τ s)
        ≤ ∏ _s : ThetaSlot α, (1 : ℝ) := by
          refine Finset.prod_le_prod ?_ ?_
          · intro s _
            exact thetaSlotFactor_nonneg xA τ s
          · intro s _
            exact thetaSlotFactor_le_one hK hx0 hx1 τ s
    _ = 1 := by simp

lemma thetaProduct_abs {d K : ℕ} {α : MultiIndex d}
    (xA : Fin (alphaQ α) → ℝ) (τ : ThetaBranch α) :
    |thetaProduct K α xA τ| = thetaProduct K α xA τ :=
  abs_of_nonneg (thetaProduct_nonneg xA τ)

end LipschitzNN
