import Mathlib

open scoped BigOperators InnerProductSpace Gradient
open Set Filter

noncomputable section

variable {ι : Type*} [Fintype ι]

abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι

def supp (β : Vec ι) : Finset ι :=
  Finset.univ.filter fun j => β j ≠ 0

def ac (β : Vec ι) : Finset ι :=
  Finset.univ.filter fun j => β j = 0

def feasible (βstar β : Vec ι) : Prop :=
  ∀ j, βstar j = 0 → β j = 0

structure IsOracle (loss : Vec ι → ℝ) (βstar βoracle : Vec ι) : Prop where
  feasible_oracle : feasible βstar βoracle
  min_on : IsMinOn loss {β | feasible βstar β} βoracle
  unique_eq : ∀ β, feasible βstar β → loss β = loss βoracle → β = βoracle
  gradient_zero_support : ∀ j, βstar j ≠ 0 → (gradient loss βoracle) j = 0

structure FoldedConcavePenalty (lam a1 a2 a : ℝ) where
  lam_pos : 0 < lam
  a1_pos : 0 < a1
  a2_pos : 0 < a2
  a2_lt_a : a2 < a
  P : ℝ → ℝ
  P' : ℝ → ℝ
  increasing_nonneg : MonotoneOn P (Ici 0)
  concave_nonneg : ConcaveOn ℝ (Ici 0) P
  rightDeriv_zero : HasDerivWithinAt P (P' 0) (Ici 0) 0
  deriv_pos : ∀ t, 0 < t → HasDerivAt P (P' t) t
  zero_ge : a1 * lam ≤ P' 0
  small_ge : ∀ t, 0 < t → t ≤ a2 * lam → a1 * lam ≤ P' t
  large_zero : ∀ t, a * lam ≤ t → P' t = 0

def llaObjective (loss : Vec ι → ℝ) (P' : ℝ → ℝ) (βinit β : Vec ι) : ℝ :=
  loss β + ∑ j, P' (|βinit j|) * |β j|

def IsLLAUpdate (loss : Vec ι → ℝ) (P' : ℝ → ℝ) (βinit βout : Vec ι) : Prop :=
  IsMinOn (llaObjective loss P' βinit) univ βout

def a0 (a2 : ℝ) : ℝ := min (1 : ℝ) a2

def eventE1 (loss : Vec ι → ℝ) (βstar βinit βoracle : Vec ι)
    (lam a1 a2 : ℝ) : Prop :=
  (∀ j, |βinit j - βstar j| ≤ a0 a2 * lam) ∧
  (∀ j, βstar j = 0 → |(gradient loss βoracle) j| < a1 * lam)

lemma inner_vec_eq_sum (x y : Vec ι) :
    inner ℝ x y = ∑ j, x j * y j := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

theorem convex_first_order {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F]
    (f : F → ℝ) (hf : ConvexOn ℝ univ f) {x : F} (hx : DifferentiableAt ℝ f x)
    (y : F) : f x + inner ℝ (gradient f x) (y - x) ≤ f y := by
  let γ : ℝ → F := fun t => x + t • (y - x)
  have hγ : HasDerivAt γ (y - x) (0 : ℝ) := by
    simpa [γ] using (hasDerivAt_id (x := (0 : ℝ))).smul_const (y - x) |>.const_add x
  have hcomp : HasDerivAt (f ∘ γ) (inner ℝ (gradient f x) (y - x)) (0 : ℝ) := by
    have hfx : HasFDerivAt f (InnerProductSpace.toDual ℝ F (gradient f x)) x :=
      (hx.hasGradientAt).hasFDerivAt
    have h := hfx.comp_hasDerivAt_of_eq (f := γ) (x := (0 : ℝ)) hγ (by simp [γ])
    simpa [Function.comp_def, γ, InnerProductSpace.toDual_apply_apply] using h
  have hconv : ConvexOn ℝ univ (f ∘ γ) := by
    have hlin : ConvexOn ℝ univ (f ∘ AffineMap.lineMap x y) :=
      hf.comp_affineMap (AffineMap.lineMap x y)
    convert hlin using 1
    funext t
    simp [γ, AffineMap.lineMap_apply_module', add_comm]
  have hslope := hconv.le_slope_of_hasDerivAt (by simp) (by simp)
    (by norm_num : (0 : ℝ) < 1) hcomp
  have hslope' : inner ℝ (gradient f x) (y - x) ≤ f y - f x := by
    simpa [slope, γ] using hslope
  linarith

omit [Fintype ι] in
lemma penalty_weight_ge_on_complement
    {lam a1 a2 a : ℝ} (hpen : FoldedConcavePenalty lam a1 a2 a)
    (hlam : 0 ≤ lam)
    {βstar βinit : Vec ι} {j : ι}
    (hj : βstar j = 0)
    (hinit : |βinit j - βstar j| ≤ min (1 : ℝ) a2 * lam) :
    a1 * lam ≤ hpen.P' |βinit j| := by
  rw [hj, sub_zero] at hinit
  have hhi : |βinit j| ≤ a2 * lam := by
    calc
      |βinit j| ≤ min (1 : ℝ) a2 * lam := hinit
      _ ≤ a2 * lam := by
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) hlam
  by_cases hzero : |βinit j| = 0
  · rw [hzero]
    exact hpen.zero_ge
  · have hpos : 0 < |βinit j| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hzero)
    exact hpen.small_ge _ hpos hhi

omit [Fintype ι] in
lemma penalty_weight_zero_on_support
    {lam a1 a2 a : ℝ} (hpen : FoldedConcavePenalty lam a1 a2 a)
    {βstar βinit : Vec ι} {j : ι}
    (hA0 : (a + 1) * lam < |βstar j|)
    (hinit : |βinit j - βstar j| ≤ min (1 : ℝ) a2 * lam) :
    hpen.P' |βinit j| = 0 := by
  have hdiff_abs : |βstar j| - |βinit j| ≤ |βinit j - βstar j| := by
    have h := abs_sub_abs_le_abs_sub (βstar j) (βinit j)
    rw [abs_sub_comm] at h
    exact h
  have hmin1 : min (1 : ℝ) a2 ≤ 1 := min_le_left _ _
  have hmin_scaled : min (1 : ℝ) a2 * lam ≤ lam := by
    simpa using mul_le_mul_of_nonneg_right hmin1 hpen.lam_pos.le
  have hgt : a * lam < |βinit j| := by
    have h1 : |βstar j| - |βinit j| ≤ min (1 : ℝ) a2 * lam := hdiff_abs.trans hinit
    have h2 : |βinit j| > (a + 1) * lam - min (1 : ℝ) a2 * lam := by linarith
    have h3 : a * lam ≤ (a + 1) * lam - min (1 : ℝ) a2 * lam := by
      have hmul : (a + 1) * lam = a * lam + lam := by ring
      linarith
    exact lt_of_le_of_lt h3 h2
  exact hpen.large_zero _ (le_of_lt hgt)

lemma lla_objective_lower_bound
    {lam a1 a2 a : ℝ} (hpen : FoldedConcavePenalty lam a1 a2 a)
    {loss : Vec ι → ℝ} {βstar βoracle βinit β : Vec ι}
    (hloss_convex : ConvexOn ℝ univ loss)
    (hloss_diff : DifferentiableAt ℝ loss βoracle)
    (horacle : IsOracle loss βstar βoracle)
    (hA0 : ∀ j, βstar j ≠ 0 → (a + 1) * lam < |βstar j|)
    (hinit : ∀ j, |βinit j - βstar j| ≤ min (1 : ℝ) a2 * lam)
    (hgrad : ∀ j, βstar j = 0 → |(gradient loss βoracle) j| < a1 * lam) :
    llaObjective loss hpen.P' βinit βoracle ≤ llaObjective loss hpen.P' βinit β := by
  let g : Vec ι := gradient loss βoracle
  have hfo := convex_first_order loss hloss_convex hloss_diff β
  rw [inner_vec_eq_sum] at hfo
  have hfo' : loss βoracle + ∑ j, g j * (β j - βoracle j) ≤ loss β := by
    simpa [g] using hfo
  have hgradient_nonneg :
      0 ≤ loss β - loss βoracle - ∑ j, g j * (β j - βoracle j) := by
    linarith
  have hterm_nonneg : ∀ j, 0 ≤ g j * (β j - βoracle j)
      + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j| := by
    intro j
    by_cases hj : βstar j = 0
    · have horb0 : βoracle j = 0 := horacle.feasible_oracle j hj
      have hw : a1 * lam ≤ hpen.P' |βinit j| :=
        penalty_weight_ge_on_complement hpen hpen.lam_pos.le hj (hinit j)
      have hgj : |g j| < a1 * lam := hgrad j hj
      have hgjw : |g j| < hpen.P' |βinit j| := lt_of_lt_of_le hgj hw
      have hprod_nonneg : 0 ≤ g j * (β j - 0)
          + hpen.P' |βinit j| * |β j| := by
        have hneg : -(|g j| * |β j|) ≤ g j * β j := by
          have h := neg_abs_le (g j * β j)
          rwa [abs_mul] at h
        have hle : |g j| * |β j| ≤ hpen.P' |βinit j| * |β j| :=
          mul_le_mul_of_nonneg_right hgjw.le (abs_nonneg _)
        linarith
      simpa [horb0] using hprod_nonneg
    · have hw0 : hpen.P' |βinit j| = 0 :=
        penalty_weight_zero_on_support hpen (hA0 j hj) (hinit j)
      have hg0 : g j = 0 := horacle.gradient_zero_support j hj
      simp [hw0, hg0]
  have hsum_nonneg :
      0 ≤ ∑ j, (g j * (β j - βoracle j)
        + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j|) :=
    Finset.sum_nonneg fun j _ => hterm_nonneg j
  have hdecomp :
      llaObjective loss hpen.P' βinit β - llaObjective loss hpen.P' βinit βoracle
        = (loss β - loss βoracle - ∑ j, g j * (β j - βoracle j))
          + ∑ j, (g j * (β j - βoracle j)
            + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j|) := by
    simp only [llaObjective, g]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  linarith

lemma lla_objective_eq_forces_oracle
    {lam a1 a2 a : ℝ} (hpen : FoldedConcavePenalty lam a1 a2 a)
    {loss : Vec ι → ℝ} {βstar βoracle βinit β : Vec ι}
    (hloss_convex : ConvexOn ℝ univ loss)
    (hloss_diff : DifferentiableAt ℝ loss βoracle)
    (horacle : IsOracle loss βstar βoracle)
    (hA0 : ∀ j, βstar j ≠ 0 → (a + 1) * lam < |βstar j|)
    (hinit : ∀ j, |βinit j - βstar j| ≤ min (1 : ℝ) a2 * lam)
    (hgrad : ∀ j, βstar j = 0 → |(gradient loss βoracle) j| < a1 * lam)
    (hβ : llaObjective loss hpen.P' βinit β ≤ llaObjective loss hpen.P' βinit βoracle) :
    β = βoracle := by
  have hle := lla_objective_lower_bound (β := β) hpen
    hloss_convex hloss_diff horacle hA0 hinit hgrad
  have hEq : llaObjective loss hpen.P' βinit β = llaObjective loss hpen.P' βinit βoracle :=
    le_antisymm hβ (by simpa using hle)
  let g : Vec ι := gradient loss βoracle
  have hfo := convex_first_order loss hloss_convex hloss_diff β
  rw [inner_vec_eq_sum] at hfo
  have hfo' : loss βoracle + ∑ j, g j * (β j - βoracle j) ≤ loss β := by
    simpa [g] using hfo
  have hgradient_nonneg :
      0 ≤ loss β - loss βoracle - ∑ j, g j * (β j - βoracle j) := by
    linarith
  have hterm_nonneg : ∀ j, 0 ≤ g j * (β j - βoracle j)
      + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j| := by
    intro j
    by_cases hj : βstar j = 0
    · have horb0 : βoracle j = 0 := horacle.feasible_oracle j hj
      have hw : a1 * lam ≤ hpen.P' |βinit j| :=
        penalty_weight_ge_on_complement hpen hpen.lam_pos.le hj (hinit j)
      have hgjw : |g j| < hpen.P' |βinit j| :=
        lt_of_lt_of_le (hgrad j hj) hw
      have hneg : -(|g j| * |β j|) ≤ g j * β j := by
        have h := neg_abs_le (g j * β j)
        rwa [abs_mul] at h
      have hle_prod : |g j| * |β j| ≤ hpen.P' |βinit j| * |β j| :=
        mul_le_mul_of_nonneg_right hgjw.le (abs_nonneg _)
      have hprod_nonneg : 0 ≤ g j * (β j - 0)
          + hpen.P' |βinit j| * |β j| := by
        linarith
      simpa [horb0] using hprod_nonneg
    · have hw0 : hpen.P' |βinit j| = 0 :=
        penalty_weight_zero_on_support hpen (hA0 j hj) (hinit j)
      have hg0 : g j = 0 := horacle.gradient_zero_support j hj
      simp [hw0, hg0]
  have hsum_nonneg :
      0 ≤ ∑ j, (g j * (β j - βoracle j)
        + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j|) :=
    Finset.sum_nonneg fun j _ => hterm_nonneg j
  have hdecomp :
      llaObjective loss hpen.P' βinit β - llaObjective loss hpen.P' βinit βoracle
        = (loss β - loss βoracle - ∑ j, g j * (β j - βoracle j))
          + ∑ j, (g j * (β j - βoracle j)
            + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j|) := by
    simp only [llaObjective, g]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hparts_zero :
      (loss β - loss βoracle - ∑ j, g j * (β j - βoracle j))
        + ∑ j, (g j * (β j - βoracle j)
          + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j|) = 0 := by
    rw [← hdecomp, hEq, sub_self]
  have hsum_zero :
      ∑ j, (g j * (β j - βoracle j)
        + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j|) = 0 := by
    linarith
  have hterm_zero : ∀ j, g j * (β j - βoracle j)
      + hpen.P' |βinit j| * |β j| - hpen.P' |βinit j| * |βoracle j| = 0 := by
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nonneg i).1 hsum_zero j
      (Finset.mem_univ j)
  have hfeas : feasible βstar β := by
    intro j hj
    by_contra hne
    have horb0 : βoracle j = 0 := horacle.feasible_oracle j hj
    have hw : a1 * lam ≤ hpen.P' |βinit j| :=
      penalty_weight_ge_on_complement hpen hpen.lam_pos.le hj (hinit j)
    have hgjw : |g j| < hpen.P' |βinit j| :=
      lt_of_lt_of_le (hgrad j hj) hw
    have hneg : -(|g j| * |β j|) ≤ g j * β j := by
      have h := neg_abs_le (g j * β j)
      rwa [abs_mul] at h
    have hpos_wg : 0 < hpen.P' |βinit j| - |g j| := sub_pos.mpr hgjw
    have hpos_abs : 0 < |β j| := abs_pos.mpr hne
    have hprod_pos : 0 < (hpen.P' |βinit j| - |g j|) * |β j| :=
      mul_pos hpos_wg hpos_abs
    have hlow : (hpen.P' |βinit j| - |g j|) * |β j|
        ≤ g j * β j + hpen.P' |βinit j| * |β j| := by
      linarith
    have h0 := hterm_zero j
    rw [horb0, sub_zero, abs_zero, mul_zero, sub_zero] at h0
    linarith
  have hpen_sum_zero : ∀ γ, feasible βstar γ →
      ∑ j, hpen.P' |βinit j| * |γ j| = 0 := by
    intro γ hγ
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : βstar j = 0
    · rw [hγ j hj, abs_zero, mul_zero]
    · rw [penalty_weight_zero_on_support hpen (hA0 j hj) (hinit j), zero_mul]
  have hloss_eq : loss β = loss βoracle := by
    have hpenβ := hpen_sum_zero β hfeas
    have hpenoracle := hpen_sum_zero βoracle horacle.feasible_oracle
    simpa [llaObjective, hpenβ, hpenoracle] using hEq
  exact horacle.unique_eq β hfeas hloss_eq

theorem theorem1_lla_one_step_oracle
    {lam a1 a2 a : ℝ} (hpen : FoldedConcavePenalty lam a1 a2 a)
    {loss : Vec ι → ℝ} {βstar βoracle βinit : Vec ι}
    (hloss_convex : ConvexOn ℝ univ loss)
    (hloss_diff : Differentiable ℝ loss)
    (horacle : IsOracle loss βstar βoracle)
    (hA0 : ∀ j, βstar j ≠ 0 → (a + 1) * lam < |βstar j|)
    (hE1 : eventE1 loss βstar βinit βoracle lam a1 a2) :
    IsLLAUpdate loss hpen.P' βinit βoracle ∧
      (∀ β1, IsLLAUpdate loss hpen.P' βinit β1 → β1 = βoracle) := by
  have hmin : IsMinOn (llaObjective loss hpen.P' βinit) univ βoracle := by
    rw [isMinOn_iff]
    intro β _
    exact lla_objective_lower_bound hpen hloss_convex (hloss_diff βoracle)
      horacle hA0 hE1.1 hE1.2
  refine ⟨hmin, ?_⟩
  intro β1 hstep
  have hupdate :
      llaObjective loss hpen.P' βinit β1 ≤ llaObjective loss hpen.P' βinit βoracle :=
    (isMinOn_iff.mp hstep) βoracle (by simp)
  exact lla_objective_eq_forces_oracle hpen hloss_convex (hloss_diff βoracle)
    horacle hA0 hE1.1 hE1.2 hupdate

#print axioms theorem1_lla_one_step_oracle
