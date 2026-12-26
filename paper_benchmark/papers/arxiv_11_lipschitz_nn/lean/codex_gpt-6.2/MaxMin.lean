import Parallel

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private noncomputable def invRootTwo : ℝ := (Real.sqrt 2)⁻¹

private theorem invRootTwo_nonneg : 0 ≤ invRootTwo := by unfold invRootTwo; positivity

private theorem invRootTwo_sq : invRootTwo ^ 2 = 1 / 2 := by
  rw [invRootTwo, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private def signedChoice (b : Bool) : ℝ := if b then 1 else -1

private theorem signedChoice_sq (b : Bool) : signedChoice b ^ 2 = 1 := by
  cases b <;> norm_num [signedChoice]

private noncomputable def maxMinHidden : Affine 2 4 :=
  let a := invRootTwo
  ⟨!![a, a; -a, -a; a, -a; -a, a], 0⟩

private noncomputable def maxMinRead (b : Bool) : Affine 4 1 :=
  let a := invRootTwo
  let r := signedChoice b
  ⟨!![a, -a, r*a, r*a], 0⟩

noncomputable def maxMinNetwork (maximum : Bool) : Network 2 1 :=
  .hidden maxMinHidden (.output (maxMinRead maximum))

private theorem maxMin_pairs (I : Finset (Fin 4)) (hI : maxMinHidden.admissible I) :
    (¬ (0 ∈ I ∧ 1 ∈ I)) ∧ (¬ (2 ∈ I ∧ 3 ∈ I)) := by
  constructor
  · rintro ⟨h0, h1⟩
    apply hI 0 h0 1 h1 (by decide)
    constructor
    · intro k
      fin_cases k <;> simp [maxMinHidden]
    · simp [maxMinHidden]
  · rintro ⟨h2, h3⟩
    apply hI 2 h2 3 h3 (by decide)
    constructor
    · intro k
      fin_cases k <;> simp [maxMinHidden]
    · simp [maxMinHidden]

@[simp] theorem vec_four_two {α : Type*} (a b c d : α) : ![a, b, c, d] (2 : Fin 4) = c := rfl

@[simp] theorem vec_four_three {α : Type*} (a b c d : α) : ![a, b, c, d] (3 : Fin 4) = d := rfl

theorem sum_fin_four {R : Type*} [AddCommMonoid R] (f : Fin 4 → R) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_three]
  change f 0 + (f 1 + f 2 + f 3) = _
  ac_rfl

private theorem maxMinHidden_factor :
    splitFactor maxMinHidden.weight maxMinHidden.selections (fullSelection 2) ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_one]
  apply splitFactor_le_of_sq _ _ _ zero_le_one
  intro I hI J hJ x
  obtain ⟨hA, hB⟩ := maxMin_pairs I (Affine.mem_selections.mp hI)
  have hJu : J = Finset.univ := by simpa [fullSelection] using hJ
  subst J
  rw [masked_mulVec, sum_fin_four, Fin.sum_univ_two]
  have he : (invRootTwo * (x 0 + x 1)) ^ 2 + (invRootTwo * (x 0 - x 1)) ^ 2 =
      x 0 ^ 2 + x 1 ^ 2 := by
    rw [mul_pow, mul_pow, invRootTwo_sq]
    ring
  rw [← he, one_pow, one_mul]
  by_cases h0 : (0 : Fin 4) ∈ I <;> by_cases h1 : (1 : Fin 4) ∈ I <;>
    by_cases h2 : (2 : Fin 4) ∈ I <;> by_cases h3 : (3 : Fin 4) ∈ I
  all_goals
    first
    | exact (hA ⟨h0, h1⟩).elim
    | exact (hB ⟨h2, h3⟩).elim
    | norm_num [maskVec, maxMinHidden, h0, h1, h2, h3, dotProduct, Fin.sum_univ_two]; nlinarith [sq_nonneg (invRootTwo * (x 0 + x 1)),
          sq_nonneg (invRootTwo * (x 0 - x 1))]

private theorem maxMinRead_factor (b : Bool) :
    splitFactor (maxMinRead b).weight (fullSelection 1) maxMinHidden.selections ≤ 1 := by
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_one]
  apply splitFactor_le_of_sq _ _ _ zero_le_one
  intro I hI J hJ x
  obtain ⟨hA, hB⟩ := maxMin_pairs J (Affine.mem_selections.mp hJ)
  have hIu : I = Finset.univ := by simpa [fullSelection] using hI
  subst I
  let w : Vec 4 := masked (maxMinRead b).weight Finset.univ J 0
  rw [Fin.sum_univ_one, one_pow, one_mul]
  change (∑ j, w j * x j) ^ 2 ≤ ∑ j, x j ^ 2
  have hw : ∑ j, w j ^ 2 ≤ 1 := by
    simp only [sum_fin_four, w]
    by_cases h0 : (0 : Fin 4) ∈ J <;> by_cases h1 : (1 : Fin 4) ∈ J <;>
      by_cases h2 : (2 : Fin 4) ∈ J <;> by_cases h3 : (3 : Fin 4) ∈ J
    all_goals
      first
      | exact (hA ⟨h0, h1⟩).elim
      | exact (hB ⟨h2, h3⟩).elim
      | norm_num [masked, maxMinRead, h0, h1, h2, h3,
          mul_pow, invRootTwo_sq, signedChoice_sq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w x).trans
    (by simpa using mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun j _ => sq_nonneg (x j)))

theorem maxMinNetwork_eval (b : Bool) (u v : ℝ) :
    (maxMinNetwork b).scalar ![u, v] = if b then max u v else min u v := by
  let a := invRootTwo
  have h : (fun i => relu (maxMinHidden.eval ![u, v] i)) =
      (![relu (a * (u+v)), relu (-(a * (u+v))),
        relu (a * (u-v)), relu (-(a * (u-v)))] : Vec 4) := by
    funext i
    fin_cases i <;>
      simp [maxMinHidden, Affine.eval, a] <;>
      congr 1 <;> ring
  simp only [maxMinNetwork, Network.scalar, Network.eval]
  rw [h]
  have hre : (maxMinRead b).eval
        ![relu (a * (u+v)), relu (-(a * (u+v))),
          relu (a * (u-v)), relu (-(a * (u-v)))] 0 =
      a * ((relu (a * (u+v)) - relu (-(a * (u+v)))) +
        signedChoice b * (relu (a * (u-v)) + relu (-(a * (u-v))))) := by
    simp [maxMinRead, Affine.eval, a]
    ring
  rw [hre, relu_sub_relu_neg, relu_add_relu_neg, abs_mul, abs_of_nonneg invRootTwo_nonneg]
  have he : a * (a * (u + v) + signedChoice b * (invRootTwo * |u - v|)) =
      (u + v + signedChoice b * |u - v|) / 2 := by
    dsimp [a]
    linear_combination ((u + v) + signedChoice b * |u - v|) * invRootTwo_sq
  rw [he]
  cases b <;> simp only [signedChoice, Bool.false_eq_true, if_false, if_true] <;>
    rcases le_total u v with huv | hvu
  all_goals
    first
    | rw [abs_of_nonpos (sub_nonpos.mpr huv), min_eq_left huv]; ring
    | rw [abs_of_nonpos (sub_nonpos.mpr huv), max_eq_right huv]; ring
    | rw [abs_of_nonneg (sub_nonneg.mpr hvu), min_eq_right hvu]; ring
    | rw [abs_of_nonneg (sub_nonneg.mpr hvu), max_eq_left hvu]; ring

theorem maxMinNetwork_factors (b : Bool) :
    List.Forall₂ (· ≤ ·) ((maxMinNetwork b).factorsFrom (fullSelection 2)) [1, 1] :=
  .cons maxMinHidden_factor (.cons (maxMinRead_factor b) .nil)

theorem maxMinNetwork_ssnp (b : Bool) : (maxMinNetwork b).ssnp ≤ 1 := by
  rw [Network.ssnp, ← Network.prod_factorsFrom]
  simpa using Network.listProd_mono (maxMinNetwork_factors b)

def identityLayer (d : ℕ) : Network d d :=
  .hidden ⟨1, 0⟩ (.identity d)

theorem identityLayer_eval {d : ℕ} (x : Vec d) (hx : ∀ i, 0 ≤ x i) :
    (identityLayer d).eval x = x := by
  simp only [identityLayer, Network.identity, Network.eval, Affine.eval,
    Matrix.one_mulVec, add_zero]
  funext i
  exact relu_of_nonneg (hx i)

theorem identityLayer_factors (d : ℕ) :
    List.Forall₂ (· ≤ ·) ((identityLayer d).factorsFrom (fullSelection d)) [1, 1] := by
  apply List.Forall₂.cons ((splitFactor_le_spectral _ _ _).trans (spectral_one_le _))
  exact .cons ((splitFactor_le_spectral _ _ _).trans (spectral_one_le _)) .nil

noncomputable def maxMinCarry (b : Bool) (d : ℕ) : Network (2 + d) (1 + d) :=
  (maxMinNetwork b).parallel (identityLayer d) rfl

theorem maxMinCarry_eval (b : Bool) (d : ℕ) (u v : ℝ) (x : Vec d)
    (hx : ∀ i, 0 ≤ x i) :
    (maxMinCarry b d).eval (Fin.append ![u, v] x) =
      Fin.append ![if b then max u v else min u v] x := by
  have hx1 : firstVec (Fin.append ![u, v] x) = (![u, v] : Vec 2) := by
    funext i
    exact Fin.append_left _ _ i
  have hx2 : secondVec (Fin.append ![u, v] x) = x := by
    funext i
    exact Fin.append_right _ _ i
  rw [maxMinCarry, Network.eval_parallel, hx1, hx2, identityLayer_eval x hx]
  apply congrArg (fun a => Fin.append a x)
  funext i
  fin_cases i
  exact maxMinNetwork_eval b u v

theorem maxMinCarry_ssnp (b : Bool) (d : ℕ) : (maxMinCarry b d).ssnp ≤ 1 := by
  simpa [maxMinCarry] using Network.ssnp_parallel_le_of (maxMinNetwork b)
    (identityLayer d) rfl [1, 1] (maxMinNetwork_factors b) (identityLayer_factors d)

theorem maxMinCarry_width_le (b : Bool) (d : ℕ) : (maxMinCarry b d).width ≤ 4 + d := by
  have h := Network.width_parallel_le (maxMinNetwork b) (identityLayer d) rfl
  simpa [maxMinCarry, maxMinNetwork, identityLayer, Network.identity, Network.width] using h

end LipschitzApproximation
