import GridScan
import Interpolation
import CenteredDifference
import Serial
import Rates

open scoped BigOperators Matrix NNReal
open Set

namespace LipschitzApproximation

private def scalarMultiplyAffine (c : ℝ) : Affine 1 1 := ⟨!![c], 0⟩

noncomputable def Network.multiplyOutput (N : Network 1 1) (c : ℝ) : Network 1 1 :=
  (Network.output (scalarMultiplyAffine c)).comp N

theorem Network.multiplyOutput_eval (N : Network 1 1) (c x : ℝ) :
    (N.multiplyOutput c).scalar ![x] = c * N.scalar ![x] := by
  simp [Network.multiplyOutput, Network.scalar, Network.eval_comp, Network.eval,
    Affine.eval, scalarMultiplyAffine, Matrix.vecHead]

theorem Network.multiplyOutput_depth (N : Network 1 1) (c : ℝ) :
    (N.multiplyOutput c).depth = N.depth := by
  simp [Network.multiplyOutput, Network.depth]

theorem Network.multiplyOutput_width (N : Network 1 1) (c : ℝ) :
    (N.multiplyOutput c).width ≤ max 1 N.width := Network.width_comp_le _ _

theorem Network.multiplyOutput_ssnp (N : Network 1 1) (c : ℝ) :
    ((N.multiplyOutput c).ssnp : ℝ) ≤ |c| * (N.ssnp : ℝ) := by
  have h : (spectral (scalarMultiplyAffine c).weight : ℝ) ≤ |c| := by
    apply spectral_le_of_sq _ (abs_nonneg _)
    intro x
    simp [scalarMultiplyAffine, dotProduct, mul_pow]
  exact (Network.ssnp_comp_le_real _ _).trans
    (mul_le_mul_of_nonneg_right ((NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans h)
      (by positivity))

noncomputable def levelMesh (j : ℕ) : ℝ := 1 / (2 : ℝ)^j

private theorem levelMesh_pos (j : ℕ) : 0 < levelMesh j := by unfold levelMesh; positivity

private theorem levelMesh_le_one (j : ℕ) : levelMesh j ≤ 1 := by
  unfold levelMesh
  simpa using one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))

noncomputable def levelScale (κ : ℝ) (j : ℕ) : ℝ := ((j : ℝ)+1) * (levelMesh j)^κ

private theorem levelScale_pos (κ : ℝ) (j : ℕ) : 0 < levelScale κ j :=
  mul_pos (by positivity) (Real.rpow_pos_of_pos (levelMesh_pos _) _)

noncomputable def detailSlope (f : ℝ → ℝ) (j : ℕ) (i : Fin (2^j)) : ℝ :=
  2 * midpointDefect f (((i.val : ℝ)+1/2)*levelMesh j) (levelMesh j) / levelMesh j

noncomputable def scaledSlope (κ : ℝ) (f : ℝ → ℝ) (j : ℕ) (i : Fin (2^j)) : ℝ :=
  detailSlope f j i / levelScale κ j

noncomputable def signedSlope (neg : Bool) (z : ℝ) : ℝ≥0 :=
  Real.toNNReal (if neg then -z else z)

theorem signedSlope_difference (z : ℝ) :
    (signedSlope false z : ℝ) - (signedSlope true z : ℝ) = z := by
  change relu z - relu (-z) = z
  exact relu_sub_relu_neg _

private theorem signedSlope_abs_le (neg : Bool) (z : ℝ) :
    (signedSlope neg z : ℝ) ≤ |z| := by
  cases neg
  · exact max_le (le_abs_self _) (abs_nonneg _)
  · exact max_le (neg_le_abs _) (abs_nonneg _)

noncomputable def dyadicBranch (κ : ℝ) (f : ℝ → ℝ) (j : ℕ) (neg : Bool) : Network 1 1 :=
  (gridScan (levelMesh j) (fun i => signedSlope neg (scaledSlope κ f j i))).multiplyOutput
    (if neg then -levelScale κ j else levelScale κ j)

theorem dyadicBranch_depth (κ : ℝ) (f : ℝ → ℝ) (j : ℕ) (neg : Bool) :
    (dyadicBranch κ f j neg).depth = 2 * 2^j := by
  simp [dyadicBranch, Network.multiplyOutput_depth, gridScan_depth]

theorem dyadicBranch_width (κ : ℝ) (f : ℝ → ℝ) (j : ℕ) (neg : Bool) :
    (dyadicBranch κ f j neg).width ≤ 5 :=
  (Network.multiplyOutput_width _ _).trans (max_le (by decide) (gridScan_width _ _))

private theorem dyadicBranch_value (κ : ℝ) (f : ℝ → ℝ) (j : ℕ) (neg : Bool)
    {x : ℝ} (hx : 0 ≤ x) :
    (dyadicBranch κ f j neg).scalar ![x] =
      (if neg then -levelScale κ j else levelScale κ j) *
        ∑ i : Fin (2^j),
          (signedSlope neg (scaledSlope κ f j i) : ℝ) *
            tent (((i.val : ℝ)+1/2)*levelMesh j) (levelMesh j) x := by
  rw [dyadicBranch, Network.multiplyOutput_eval, gridScan_eval _ (levelMesh_pos _).le _ hx]

private theorem dyadicTent_weight {j : ℕ} (i : Fin (2^j)) (x : ℝ) :
    (2 / levelMesh j) * tent (((i.val : ℝ)+1/2)*levelMesh j) (levelMesh j) x =
      hat (((2*2^j : ℕ) : ℝ)*x - ((2*i.val+1 : ℕ) : ℝ)) := by
  let h := levelMesh j
  let t := ((i.val : ℝ)+1/2)*h
  have hh : 0 < h := levelMesh_pos _
  have harg : ((2*2^j : ℕ) : ℝ)*x - ((2*i.val+1 : ℕ) : ℝ) = (2/h)*(x-t) := by
    dsimp [h, t, levelMesh]
    push_cast
    field_simp
  change (2/h) * tent t h x = _
  rw [harg, tent, tentCandidate_eq, hat, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/h)]
  let B : ℝ≥0 := ⟨2/h, by positivity⟩
  have he : (2/h)*(h/2-|x-t|) = 1 - (2/h)*|x-t| := by field_simp
  change (B : ℝ) * relu _ = _
  rw [← relu_smul, show (↑B : ℝ) = 2/h from rfl, he]
  rfl

theorem dyadicBranches_refinement (κ : ℝ) (f : ℝ → ℝ) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (dyadicBranch κ f j false).scalar ![x] + (dyadicBranch κ f j true).scalar ![x] =
      linearBlend (2^(j+1)) f x - linearBlend (2^j) f x := by
  rw [dyadicBranch_value κ f j false hx.1, dyadicBranch_value κ f j true hx.1, pow_succ',
    linearBlend_refinement (by positivity : 0 < (2 : ℕ)^j) f hx]
  simp only [Bool.false_eq_true, if_false, if_true]
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, signedSlope_difference]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let h := levelMesh j
  have hpos : 0 < h := levelMesh_pos _
  have hscale : (levelScale κ j) * scaledSlope κ f j i = detailSlope f j i := by
    rw [scaledSlope]
    field_simp [(levelScale_pos κ j).ne']
  rw [← mul_assoc, hscale]
  have hm : detailSlope f j i = midpointDefect f (((i.val : ℝ)+1/2)*h) h * (2/h) := by
    simp [detailSlope, h, div_eq_mul_inv]
    ring
  rw [hm, mul_assoc, dyadicTent_weight]
  congr 1
  dsimp [midpointDefect, h, levelMesh]
  have hc : ((i.val : ℝ)+1/2)*(1/(2 : ℝ)^j) =
      (((2*i.val+1 : ℕ) : ℝ))/(2*(2^j : ℕ)) := by
    push_cast
    field_simp
  have hleft : ((i.val : ℝ)+1/2)*(1/(2 : ℝ)^j) - (1/(2 : ℝ)^j)/2 =
      (i.val : ℝ)/(2^j : ℕ) := by push_cast; ring
  have hright : ((i.val : ℝ)+1/2)*(1/(2 : ℝ)^j) + (1/(2 : ℝ)^j)/2 =
      ((i.val+1 : ℕ) : ℝ)/(2^j : ℕ) := by push_cast; ring
  rw [hleft, hright, hc]
  case e_a => push_cast; rfl

theorem dyadicBranch_ssnp (κ : ℝ) (f : ℝ → ℝ) (j : ℕ) (neg : Bool) :
    ((dyadicBranch κ f j neg).ssnp : ℝ) ≤
      levelScale κ j * Real.exp ((∑ i : Fin (2^j), (scaledSlope κ f j i)^2)/2) := by
  unfold dyadicBranch
  refine (Network.multiplyOutput_ssnp _ _).trans ?_
  have ha : |(if neg then -levelScale κ j else levelScale κ j)| = levelScale κ j := by
    cases neg <;> simp [abs_of_nonneg (levelScale_pos _ _).le]
  rw [ha]
  apply mul_le_mul_of_nonneg_left _ (levelScale_pos _ _).le
  apply (gridScan_ssnp _ _).trans
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Finset.sum_le_sum
  intro i _
  rw [← sq_abs (scaledSlope κ f j i)]
  exact pow_le_pow_left₀ (by positivity) (signedSlope_abs_le _ _) _

theorem detailSlope_holder {f g : ℝ → ℝ} {B β : ℝ}
    (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hg : ContinuousOn g (Icc 0 1))
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ B * |u-v|^β)
    (j : ℕ) (i : Fin (2^j)) :
    |detailSlope f j i| ≤ (B/2) * (levelMesh j)^β := by
  let h := levelMesh j
  let t := ((i.val : ℝ)+1/2)*h
  have hh : 0 < h := levelMesh_pos _
  have hL : 0 ≤ t-h/2 := by
    dsimp [t]
    have hn : 0 ≤ (i.val : ℝ)*h := by positivity
    linarith
  have hR : t+h/2 ≤ 1 := by
    have hi : (i.val : ℝ)+1 ≤ (2 : ℝ)^j := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    have hmul : (2 : ℝ)^j * h = 1 := by
      dsimp [h, levelMesh]
      field_simp
    have hr := (mul_le_mul_of_nonneg_right hi hh.le).trans_eq hmul
    dsimp [t]
    linarith
  have hbound := midpointDefect_holder hh.le hL hR hB hβ hf hg hH
  change |2 * midpointDefect f t h / h| ≤ (B/2)*h^β
  rw [abs_div, abs_mul, abs_of_nonneg hh.le, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ ≤ 2 * (B * h ^ (1+β) / 4) / h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num)) hh.le
    _ = _ := by
      rw [Real.rpow_add hh, Real.rpow_one]
      field_simp
      ring

theorem scaledSlope_energy {f g : ℝ → ℝ} {B β κ : ℝ}
    (hB : 0 ≤ B) (hβ : 0 ≤ β) (hκ : 1/2 ≤ β-κ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hg : ContinuousOn g (Icc 0 1))
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ B * |u-v|^β)
    (j : ℕ) :
    (∑ i : Fin (2^j), (scaledSlope κ f j i)^2) ≤ (B/2)^2 := by
  let h := levelMesh j
  have hh : 0 < h := levelMesh_pos _
  have hn : 0 < h^κ := Real.rpow_pos_of_pos hh _
  have hscale : h^κ ≤ levelScale κ j := by
    exact le_mul_of_one_le_left hn.le (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hslot (i : Fin (2^j)) : |scaledSlope κ f j i| ≤ (B/2)*Real.sqrt h := by
    rw [scaledSlope, abs_div, abs_of_nonneg (levelScale_pos _ _).le]
    calc
      _ ≤ |detailSlope f j i| / (h^κ) :=
        div_le_div_of_nonneg_left (abs_nonneg _) hn hscale
      _ ≤ ((B/2)*h^β)/(h^κ) :=
        div_le_div_of_nonneg_right (detailSlope_holder hB hβ hf hg hH j i) hn.le
      _ = (B/2)*h^(β-κ) := by rw [mul_div_assoc, ← Real.rpow_sub hh]
      _ ≤ _ := by
        rw [Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hh (levelMesh_le_one j) hκ) (by positivity)
  calc
    _ ≤ ∑ _ : Fin (2^j), ((B/2)*Real.sqrt h)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hslot i) _
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow, Real.sq_sqrt hh.le]
      dsimp [h, levelMesh]
      push_cast
      field_simp

theorem dyadicBranch_holder_ssnp {f g : ℝ → ℝ} {B β κ : ℝ}
    (hB : 0 ≤ B) (hβ : 0 ≤ β) (hκ : 1/2 ≤ β-κ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hg : ContinuousOn g (Icc 0 1))
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ B * |u-v|^β)
    (j : ℕ) (neg : Bool) :
    ((dyadicBranch κ f j neg).ssnp : ℝ) ≤ levelScale κ j * Real.exp (B^2/8) := by
  have he := scaledSlope_energy hB hβ hκ hf hg hH j
  apply (dyadicBranch_ssnp κ f j neg).trans
  apply mul_le_mul_of_nonneg_left _ (levelScale_pos _ _).le
  apply Real.exp_le_exp.mpr
  linarith

private theorem levelScale_summable {κ : ℝ} (hk : 0 < κ) :
    Summable (levelScale κ) := by
  let c := κ * Real.log 2
  have hc : 0 < c := mul_pos hk (Real.log_pos (by norm_num))
  have he (j : ℕ) : (levelMesh j)^κ = Real.exp (-c * (j : ℝ)) := by
    rw [Real.rpow_def_of_pos (levelMesh_pos _), levelMesh, Real.log_div (by norm_num) (by positivity),
      Real.log_one, Real.log_pow]
    congr 1
    dsimp [c]
    ring
  have h0 := Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc)
  have h1 := Real.summable_pow_mul_exp_neg_nat_mul 1 hc
  have h : Summable (fun j : ℕ => ((j : ℝ)+1) * Real.exp (-c * (j : ℝ))) := by
    simpa [add_mul, mul_comm, add_comm] using h1.add h0
  apply h.congr
  intro j
  exact (congrArg (fun z : ℝ => ((j : ℝ)+1)*z) (he j)).symm

private def coarseAffine (f : ℝ → ℝ) : Affine 1 1 :=
  ⟨!![f 1-f 0], ![f 0]⟩

private def coarse (f : ℝ → ℝ) : Network 1 1 :=
  (Network.output (coarseAffine f)).appendLayer (fun _ => |f 0|+|f 1|)

private theorem coarse_eval (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (coarse f).scalar ![x] = linearBlend 1 f x := by
  have h (i : Fin 1) : 0 ≤ (coarseAffine f).eval ![x] i + (|f 0| + |f 1|) := by
    fin_cases i
    simp [coarseAffine, Affine.eval]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ f 0 + |f 0| by linarith [neg_le_abs (f 0)]),
      mul_nonneg hx.1 (show 0 ≤ f 1 + |f 1| by linarith [neg_le_abs (f 1)]),
      mul_nonneg (sub_nonneg.mpr hx.2) (abs_nonneg (f 1)),
      mul_nonneg hx.1 (abs_nonneg (f 0))]
  unfold coarse Network.scalar
  rw [Network.eval_appendLayer _ _ _ h]
  change (coarseAffine f).eval ![x] 0 = _
  have hp : 0 ≤ x := hx.1
  have hn : x-1 ≤ 0 := sub_nonpos.mpr hx.2
  have hhat : hat x = 1-x := by
    rw [hat_of_abs_le_one (by simpa [abs_of_nonneg hp] using hx.2), abs_of_nonneg hp]
  have hhat' : hat (x-1) = x := by
    rw [hat_of_abs_le_one (by rw [abs_of_nonpos hn]; linarith), abs_of_nonpos hn]
    ring
  simp [coarseAffine, Affine.eval, linearBlend, Fin.sum_univ_two, hhat, hhat']
  ring

private theorem coarse_ssnp (f : ℝ → ℝ) :
    ((coarse f).ssnp : ℝ) ≤ |f 1-f 0| := by
  have h : (spectral (coarseAffine f).weight : ℝ) ≤ |f 1-f 0| := by
    apply spectral_le_of_sq _ (abs_nonneg _)
    intro x
    simp [coarseAffine, dotProduct, mul_pow]
  exact (NNReal.coe_le_coe.mpr (Network.splitProductFrom_appendLayer_le _ _ _)).trans
    ((NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans h)

private theorem dyadicBranch_abs_bound {f g : ℝ → ℝ} {B β κ : ℝ}
    (hB : 0 ≤ B) (hβ : 0 ≤ β) (hκ : 1/2 ≤ β-κ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hg : ContinuousOn g (Icc 0 1))
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ B * |u-v|^β)
    (j : ℕ) (neg : Bool) {x : ℝ} (hx : 0 ≤ x) :
    |(dyadicBranch κ f j neg).scalar ![x]| ≤ levelScale κ j * (B/4) := by
  have hi (i : Fin (2^j)) : |scaledSlope κ f j i| ≤ B/2 := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [sq_abs]
    exact (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans
      (scaledSlope_energy hB hβ hκ hf hg hH j)
  rw [dyadicBranch_value κ f j neg hx, abs_mul]
  have hpos : 0 ≤ ∑ i : Fin (2^j),
      (signedSlope neg (scaledSlope κ f j i) : ℝ) *
        tent (((i.val : ℝ)+1/2)*levelMesh j) (levelMesh j) x :=
    Finset.sum_nonneg fun i _ => mul_nonneg (NNReal.coe_nonneg _) (tent_nonneg _ _ _)
  rw [abs_of_nonneg hpos, show |(if neg then -levelScale κ j else levelScale κ j)| =
      levelScale κ j by cases neg <;> simp [abs_of_nonneg (levelScale_pos _ _).le]]
  apply mul_le_mul_of_nonneg_left _ (levelScale_pos _ _).le
  calc
    _ ≤ ∑ _ : Fin (2^j), (B/2)*(levelMesh j/2) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul ((signedSlope_abs_le _ _).trans (hi i))
        (tent_le_half (levelMesh_pos _).le _ _) (tent_nonneg _ _ _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [levelMesh, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
      ring

theorem univariate_zeroth_ssnn {f g : ℝ → ℝ} {A B β : ℝ}
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hβ : 1/2 < β)
    (hAf : ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ A)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (g t) (Icc 0 1) t)
    (hg : ContinuousOn g (Icc 0 1))
    (hH : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, |g u - g v| ≤ B * |u-v|^β) :
    ∃ Γ : ℝ, 1 ≤ Γ ∧ ∀ J : ℕ, ∃ N : Network 1 1,
      N.depth ≤ 6 * 2^J ∧ N.width ≤ 7 ∧
      (N.ssnp : ℝ) ≤ Γ ∧ ∀ x ∈ Icc (0 : ℝ) 1, N.scalar ![x] = linearBlend (2^J) f x := by
  let κ := (β - 1/2)/2
  have hκ : 0 < κ := by dsimp [κ]; linarith
  have hκβ : 1/2 ≤ β-κ := by dsimp [κ]; linarith
  have hβ0 : 0 ≤ β := by linarith
  have hsumm := levelScale_summable hκ
  let C := ∑' j, levelScale κ j
  have hC : 0 ≤ C := tsum_nonneg (fun j => (levelScale_pos κ j).le)
  let E := Real.exp (B^2/8)
  let Γ := Real.exp (2*A+2*E*C)
  refine ⟨Γ, Real.one_le_exp_iff.mpr (by positivity), ?_⟩
  intro J
  let enum := (Finset.range J ×ˢ (Finset.univ : Finset Bool)).toList
  let N0 := coarse f
  let As := N0 :: enum.map (fun i => dyadicBranch κ f i.1 i.2)
  let M0 := A+(J+1)*(B/4)
  have hM0 : 0 ≤ M0 := by dsimp [M0]; positivity
  have hA (N : Network 1 1) (hN : N ∈ As) :
      0 < N.depth ∧ N.width ≤ 5 ∧ 0 ≤ M0 := by
    rcases List.mem_cons.mp hN with rfl | hN
    · exact ⟨Nat.zero_lt_one, by exact (show 1 ≤ 5 by decide), hM0⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hN
      rw [dyadicBranch_depth]
      exact ⟨by positivity, dyadicBranch_width _ _ _ _, hM0⟩
  have hM (N : Network 1 1) (hN : N ∈ As) (v : Vec 1)
      (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) : |N.scalar v| ≤ M0 := by
    let x := v 0
    have hx : x ∈ Icc (0 : ℝ) 1 := hv _
    have hv' : v = ![x] := by
      funext i
      fin_cases i
      rfl
    rw [hv']
    rcases List.mem_cons.mp hN with rfl | hN
    · rw [coarse_eval f hx]
      have ha : (∑ j : Fin 2, hat (x-j.val)) = 1 := by
        simpa using hat_sum_eq_one (K := 1) (by decide) hx.1 (by simpa using hx.2)
      calc
        _ ≤ ∑ j : Fin 2, hat (x-j.val) * A := by
          apply (Finset.abs_sum_le_sum_abs _ _).trans
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (hat_nonneg _), mul_comm]
          simp only [Nat.cast_one, one_mul, div_one]
          apply mul_le_mul_of_nonneg_left _ (hat_nonneg _)
          fin_cases j
          · simpa using hAf 0 (by norm_num)
          · simpa using hAf 1 (by norm_num)
        _ = A := by rw [← Finset.sum_mul, ha, one_mul]
        _ ≤ M0 := by
          change A ≤ A + (J+1)*(B/4)
          exact le_add_of_nonneg_right (by positivity)
    · obtain ⟨⟨j, neg⟩, hj, rfl⟩ := List.mem_map.mp hN
      have hj' : j < J := by simpa [enum] using hj
      have hmesh : (levelMesh j)^κ ≤ 1 :=
        Real.rpow_le_one (levelMesh_pos _).le (levelMesh_le_one _) hκ.le
      have hscale : levelScale κ j ≤ (J : ℝ)+1 := by
        exact (mul_le_of_le_one_right (by positivity) hmesh).trans
          (add_le_add (by exact_mod_cast hj'.le : (j : ℝ) ≤ J) le_rfl)
      exact (dyadicBranch_abs_bound hB0 hβ0 hκβ hf hg hH j neg hx.1).trans
        ((mul_le_mul_of_nonneg_right hscale (by positivity)).trans
          (le_add_of_nonneg_left hA0))
  obtain ⟨N, hNd, hNw, hNs, hNe⟩ := serialSum As (fun _ => M0) hA hM
  have hc₀ : N0.depth = 1 := rfl
  have hcount (Z : ℕ) : ∑ j ∈ Finset.range Z, (2 : ℕ)^j = 2^Z-1 := by
    induction Z with
    | zero => decide
    | succ Z ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have hpow : 0 < (2 : ℕ)^Z := by positivity
      omega
  refine ⟨N, ?_, hNw, ?_, ?_⟩
  · rw [hNd]
    simp only [As, List.map_cons, List.sum_cons, hc₀, List.map_map, Function.comp_def, enum,
      Finset.sum_map_toList, Finset.sum_product, dyadicBranch_depth, Fintype.sum_bool]
    have hsum : ∑ j ∈ Finset.range J, (2*2^j+1 + (2*2^j+1)) =
        4*(2^J-1)+2*J := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcount,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id]
      ring
    rw [hsum]
    have hj : J+1 ≤ (2 : ℕ)^J := dyadic_linear_bound J
    omega
  · apply hNs.trans
    apply Real.exp_le_exp.mpr
    simp only [As, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, enum,
      Finset.sum_map_toList, Finset.sum_product, Fintype.sum_bool]
    have hc : (N0.ssnp : ℝ) ≤ 2*A := by
      refine (coarse_ssnp f).trans ((abs_sub _ _).trans ?_)
      have h0 := hAf 0 (by norm_num)
      have h1 := hAf 1 (by norm_num)
      linarith
    have hd :
        (∑ j ∈ Finset.range J,
          (((dyadicBranch κ f j false).ssnp : ℝ) + ((dyadicBranch κ f j true).ssnp : ℝ))) ≤
        2*E*C := by
      calc
        _ ≤ ∑ j ∈ Finset.range J, (2*E)*levelScale κ j := by
          apply Finset.sum_le_sum
          intro j _
          have h0 := dyadicBranch_holder_ssnp hB0 hβ0 hκβ hf hg hH j false
          have h1 := dyadicBranch_holder_ssnp hB0 hβ0 hκβ hf hg hH j true
          dsimp [E]
          linarith
        _ = (2*E)*∑ j ∈ Finset.range J, levelScale κ j := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (hsumm.sum_le_tsum _ (fun j _ => (levelScale_pos _ _).le)) (by positivity)
    simpa only [add_comm ((dyadicBranch κ f _ false).ssnp : ℝ)] using add_le_add hc hd
  · intro x hx
    rw [hNe ![x] (fun i => by fin_cases i; exact hx)]
    simp only [As, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, enum,
      Finset.sum_map_toList, Finset.sum_product, Fintype.sum_bool]
    rw [coarse_eval f hx]
    have hh :
        (∑ j ∈ Finset.range J,
          ((dyadicBranch κ f j true).scalar ![x] + (dyadicBranch κ f j false).scalar ![x])) =
        ∑ j ∈ Finset.range J, (linearBlend (2^(j+1)) f x-linearBlend (2^j) f x) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [add_comm]
      exact dyadicBranches_refinement κ f j hx
    rw [hh]
    have he (Z : ℕ) : ∑ j ∈ Finset.range Z,
        (linearBlend (2^(j+1)) f x-linearBlend (2^j) f x) =
        linearBlend (2^Z) f x-linearBlend 1 f x := by
      induction Z with
      | zero => simp
      | succ Z ih => rw [Finset.sum_range_succ, ih]; ring
    rw [he]
    ring

end LipschitzApproximation
