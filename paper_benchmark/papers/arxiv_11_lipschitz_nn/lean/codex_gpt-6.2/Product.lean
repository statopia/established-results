import Parallel
import Square

open scoped BigOperators Matrix NNReal
open WithLp

namespace LipschitzApproximation

noncomputable def multiplyApprox (n : ℕ) (x y : ℝ) : ℝ :=
  2 * squareApprox n ((x + y) / 2) -
    2 * squareApprox n (x / 2) - 2 * squareApprox n (y / 2)

@[simp] theorem squareApprox_at_zero (n : ℕ) : squareApprox n 0 = 0 := by
  have hs (i : ℕ) : saw 0 i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [saw, ih, min_eq_left (mesh_pos i).le]
  simp [squareApprox, hs]

@[simp] theorem multiplyApprox_zero_left (n : ℕ) (x : ℝ) :
    multiplyApprox n 0 x = 0 := by simp [multiplyApprox]

@[simp] theorem multiplyApprox_zero_right (n : ℕ) (x : ℝ) :
    multiplyApprox n x 0 = 0 := by simp [multiplyApprox]

theorem multiplyApprox_bounds (n : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ multiplyApprox n x y ∧ multiplyApprox n x y ≤ x * y ∧
      x * y - multiplyApprox n x y ≤ mesh n ^ 2 := by
  let a := mesh n
  let u := x / (2 * a)
  let v := y / (2 * a)
  let r := Int.fract u
  let s := Int.fract v
  have ha : 0 < a := mesh_pos _
  have hx' : x / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxy : (x + y) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hu : x / 2 / a = u := by dsimp [u]; ring
  have hv : y / 2 / a = v := by dsimp [v]; ring
  have huv : (x + y) / 2 / a = u + v := by dsimp [u, v]; ring
  have hQ (z : ℝ) (hz : z ∈ Set.Icc (0 : ℝ) 1) :
      squareApprox n z = z ^ 2 + a ^ 2 * Int.fract (z / a) * (1 - Int.fract (z / a)) := by
    linear_combination squareApprox_residue n hz
  have hr0 : 0 ≤ r := Int.fract_nonneg _
  have hs0 : 0 ≤ s := Int.fract_nonneg _
  have hr1 : r < 1 := Int.fract_lt_one _
  have hs1 : s < 1 := Int.fract_lt_one _
  have hur : r ≤ u := by
    have hf : (0 : ℤ) ≤ ⌊u⌋ := Int.floor_nonneg.mpr (div_nonneg hx.1 (by positivity))
    have hf' : (0 : ℝ) ≤ (⌊u⌋ : ℤ) := by exact_mod_cast hf
    change u - (⌊u⌋ : ℤ) ≤ u
    linarith
  have hvs : s ≤ v := by
    have hf : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr (div_nonneg hy.1 (by positivity))
    have hf' : (0 : ℝ) ≤ (⌊v⌋ : ℤ) := by exact_mod_cast hf
    change v - (⌊v⌋ : ℤ) ≤ v
    linarith
  have hprod : (2 * a) ^ 2 * (r * s) ≤ x * y := by
    calc
      _ ≤ (2 * a) ^ 2 * (u * v) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hur hvs hs0 (hr0.trans hur)) (sq_nonneg _)
      _ = _ := by dsimp [u, v]; field_simp [ha.ne']
  have herr : x * y - multiplyApprox n x y =
      4 * a ^ 2 * (if r + s < 1 then r * s else (1 - r) * (1 - s)) := by
    rw [multiplyApprox, hQ _ hxy, hQ _ hx', hQ _ hy', hu, hv, huv, fract_add_eq]
    by_cases h : r + s < 1 <;> simp [h, r, s] <;> ring
  by_cases h : r + s < 1
  · rw [if_pos h] at herr
    have hsmall : 4 * r * s ≤ 1 := by
      have hsq := mul_nonneg (show 0 ≤ 1 - (r + s) by linarith)
        (show 0 ≤ 1 + (r + s) by linarith)
      nlinarith [sq_nonneg (r - s)]
    have hsmall' := mul_le_mul_of_nonneg_right hsmall (sq_nonneg a)
    have hnon : 0 ≤ 4 * a ^ 2 * (r * s) := by positivity
    constructor
    · nlinarith
    · exact ⟨by linarith, by change _ ≤ a ^ 2; nlinarith⟩
  · rw [if_neg h] at herr
    have hsmall : 4 * (1 - r) * (1 - s) ≤ 1 := by
      have hsq := mul_nonneg (show 0 ≤ 1 - ((1 - r) + (1 - s)) by linarith)
        (show 0 ≤ 1 + ((1 - r) + (1 - s)) by linarith)
      nlinarith [sq_nonneg ((1 - r) - (1 - s))]
    have hsmall' := mul_le_mul_of_nonneg_right hsmall (sq_nonneg a)
    have hnon : 0 ≤ 4 * a ^ 2 * ((1 - r) * (1 - s)) :=
      mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr hs1.le))
    have hp := mul_le_mul_of_nonneg_left (show (1 - r) * (1 - s) ≤ r * s by nlinarith)
      (show 0 ≤ 4 * a ^ 2 by positivity)
    constructor
    · nlinarith
    · exact ⟨by linarith, by change _ ≤ a ^ 2; nlinarith⟩

noncomputable def squarePair (m : ℕ) : Network 2 2 :=
  (squareNetwork m).parallel (squareNetwork m) rfl

noncomputable def squareTriple (m : ℕ) : Network 3 3 :=
  (squarePair m).parallel (squareNetwork m) (Network.depth_parallel _ _ _)

noncomputable def multiplyPrep : Affine 2 3 :=
  ⟨!![1/2, 1/2; 1/2, 0; 0, 1/2], 0⟩

def multiplyRead : Affine 3 1 :=
  ⟨!![2, -2, -2], 0⟩

noncomputable def multiplyNetwork (m : ℕ) : Network 2 1 :=
  (Network.output multiplyRead).comp ((squareTriple m).comp (.output multiplyPrep))

private theorem squareTriple_eval (m : ℕ) {x y z : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    (squareTriple m).eval ![x, y, z] =
      ![squareApprox (m + 1) x, squareApprox (m + 1) y, squareApprox (m + 1) z] := by
  have hs (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (squareNetwork m).eval ![t] = ![squareApprox (m + 1) t] := by
    funext i
    fin_cases i
    exact squareNetwork_eval _ ht
  unfold squareTriple squarePair
  rw [Network.eval_parallel, Network.eval_parallel]
  have he₁ : firstVec (p := 1) (q := 1) (firstVec (p := 2) (q := 1) ![x, y, z]) = (![x] : Vec 1) := by
    funext i
    fin_cases i
    rfl
  have he₂ : secondVec (p := 1) (q := 1) (firstVec (p := 2) (q := 1) ![x, y, z]) = (![y] : Vec 1) := by
    funext i
    fin_cases i
    rfl
  have he₃ : secondVec (p := 2) (q := 1) ![x, y, z] = (![z] : Vec 1) := by
    funext i
    fin_cases i
    rfl
  rw [he₁, he₂, he₃, hs x hx, hs y hy, hs z hz]
  funext i
  fin_cases i <;> rfl

theorem multiplyNetwork_eval (m : ℕ) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (multiplyNetwork m).scalar ![x, y] = multiplyApprox (m + 1) x y := by
  have hprep : multiplyPrep.eval ![x, y] = ![(x + y) / 2, x / 2, y / 2] := by
    funext i
    fin_cases i <;> simp [multiplyPrep, Affine.eval] <;> ring
  have hx' : x / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxy : (x + y) / 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  simp only [multiplyNetwork, Network.scalar, Network.eval_comp, Network.eval]
  rw [hprep, squareTriple_eval _ hxy hx' hy']
  simp [multiplyRead, multiplyApprox, Affine.eval]
  ring

theorem multiplyNetwork_depth (m : ℕ) : (multiplyNetwork m).depth = m + 1 := by
  simp [multiplyNetwork, squareTriple, squarePair, Network.depth, squareNetwork_depth]

theorem multiplyNetwork_width (m : ℕ) : (multiplyNetwork m).width ≤ 9 := by
  have hs := squareNetwork_width m
  have hp := Network.width_parallel_le (squareNetwork m) (squareNetwork m) rfl
  have ht := Network.width_parallel_le (squarePair m) (squareNetwork m)
    (Network.depth_parallel _ _ _)
  change (squareTriple m).width ≤ _ at ht
  change (squarePair m).width ≤ _ at hp
  have hc := (squareTriple m).width_comp_le (.output multiplyPrep)
  change ((squareTriple m).comp (.output multiplyPrep)).width ≤ max _ 3 at hc
  have hf := (Network.output multiplyRead).width_comp_le
    ((squareTriple m).comp (.output multiplyPrep))
  change (multiplyNetwork m).width ≤ max 3 _ at hf
  omega

private theorem squareTriple_ssnp (m : ℕ) :
    (squareTriple m).ssnp ≤ (squareNetwork m).ssnp := by
  let N := squareNetwork m
  let bs := N.factorsFrom (fullSelection 1)
  have hN : List.Forall₂ (· ≤ ·) bs bs := Network.listFactor_le_refl _
  have hp : List.Forall₂ (· ≤ ·) ((squarePair m).factorsFrom (fullSelection 2)) bs :=
    Network.factorsFrom_parallel N N rfl _ _ _ (fullSelection_restrict _ _) _ hN hN
  calc
    _ ≤ bs.prod := Network.ssnp_parallel_le_of (squarePair m) N
      (Network.depth_parallel _ _ _) bs hp hN
    _ = _ := Network.prod_factorsFrom _ _

private theorem multiplyPrep_norm : (spectral multiplyPrep.weight : ℝ) ≤ Real.sqrt 3 / 2 := by
  apply spectral_le_of_sq _ (by positivity)
  intro x
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp [multiplyPrep, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0 - x 1)]

private theorem multiplyRead_norm : (spectral multiplyRead.weight : ℝ) ≤ 2 * Real.sqrt 3 := by
  apply spectral_le_of_sq _ (by positivity)
  intro x
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  simp [multiplyRead, dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 1 - x 2)]

theorem multiplyNetwork_ssnp (m : ℕ) :
    ((multiplyNetwork m).ssnp : ℝ) ≤ 3 * Real.sqrt (2 * Real.exp 1) := by
  have hp : ((Network.output multiplyPrep).ssnp : ℝ) ≤ Real.sqrt 3 / 2 :=
    (show (splitFactor _ _ _ : ℝ) ≤ (spectral multiplyPrep.weight : ℝ) from
      splitFactor_le_spectral _ _ _).trans multiplyPrep_norm
  have hr : ((Network.output multiplyRead).ssnp : ℝ) ≤ 2 * Real.sqrt 3 :=
    (show (splitFactor _ _ _ : ℝ) ≤ (spectral multiplyRead.weight : ℝ) from
      splitFactor_le_spectral _ _ _).trans multiplyRead_norm
  have hst : ((squareTriple m).ssnp : ℝ) ≤ Real.sqrt (2 * Real.exp 1) :=
    (show ((squareTriple m).ssnp : ℝ) ≤ ((squareNetwork m).ssnp : ℝ) from
      squareTriple_ssnp m).trans (squareNetwork_ssnp m)
  have hinner : (((squareTriple m).comp (.output multiplyPrep)).ssnp : ℝ) ≤
      Real.sqrt (2 * Real.exp 1) * (Real.sqrt 3 / 2) := by
    have h := NNReal.coe_le_coe.mpr ((squareTriple m).ssnp_comp_le (.output multiplyPrep))
    push_cast at h
    exact h.trans (mul_le_mul hst hp (by positivity) (by positivity))
  unfold multiplyNetwork
  have h := NNReal.coe_le_coe.mpr ((Network.output multiplyRead).ssnp_comp_le
    ((squareTriple m).comp (.output multiplyPrep)))
  push_cast at h
  refine h.trans ((mul_le_mul hr hinner (by positivity) (by positivity)).trans ?_)
  have he : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  calc
    _ = (Real.sqrt 3 * Real.sqrt 3) * Real.sqrt (2 * Real.exp 1) := by ring
    _ = _ := by rw [he]
  exact le_rfl

end LipschitzApproximation
