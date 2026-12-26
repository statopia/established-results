import GridScan
import Interpolation

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private noncomputable def nodalCoefficient (h : ℝ) : ℝ≥0 := ⟨Real.sqrt h, Real.sqrt_nonneg _⟩

noncomputable def nodalScan (h : ℝ) (K : ℕ) (odd : Bool) : Network 1 1 :=
  (gridScan (2*h) (fun _ : Fin (if odd then K else K+1) => nodalCoefficient h)).comp
    (Network.shift ![if odd then 0 else h])

theorem nodalScan_depth (h : ℝ) (K : ℕ) (odd : Bool) :
    (nodalScan h K odd).depth = 2 * (if odd then K else K+1) := by
  simp [nodalScan, Network.shift, Network.depth, gridScan_depth]

theorem nodalScan_width (h : ℝ) (K : ℕ) (odd : Bool) :
    (nodalScan h K odd).width ≤ 5 :=
  (Network.width_comp_le _ _).trans (max_le (gridScan_width _ _)
    (by norm_num [Network.shift, Network.width]))

theorem nodalScan_ssnp {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (odd : Bool) :
    ((nodalScan h K odd).ssnp : ℝ) ≤
      Real.exp (((if odd then K else K+1 : ℕ) : ℝ) * h / 2) := by
  have hshift : ((Network.shift ![if odd then 0 else h]).ssnp : ℝ) ≤ 1 := by
    let A : Affine 1 1 := ⟨1, ![if odd then 0 else h]⟩
    exact NNReal.coe_le_coe.mpr ((Network.ssnp_output_le A).trans (spectral_one_le 1))
  have hgrid := gridScan_ssnp (2*h) (fun _ : Fin (if odd then K else K+1) => nodalCoefficient h)
  unfold nodalScan
  apply (Network.ssnp_comp_le_real _ _).trans
  refine ((mul_le_mul hgrid hshift (by positivity) (Real.exp_nonneg _)).trans_eq ?_)
  simp [nodalCoefficient, Real.sq_sqrt hh, nsmul_eq_mul]

private theorem nodal_tent_eq {h : ℝ} (hh : 0 < h) (x y : ℝ) :
    tent y (2*h) x = h * hat ((x-y)/h) := by
  unfold tent relu hat
  rw [tentCandidate_eq, abs_div, abs_of_pos hh, mul_max_of_nonneg _ _ hh.le, mul_zero,
    show 2*h/2 = h by ring, mul_sub, mul_one,
    show h * (|x-y|/h) = |x-y| by rw [← mul_div_assoc, mul_div_cancel_left₀ _ hh.ne']]

theorem nodalScan_eval {h : ℝ} (hh : 0 < h) (K : ℕ) (odd : Bool) {x : ℝ} (hx : 0 ≤ x) :
    (nodalScan h K odd).scalar ![x] =
      (Real.sqrt h * h) * ∑ m : Fin (if odd then K else K+1),
        hat (x/h - (2*(m.val : ℝ) + if odd then 1 else 0)) := by
  have hshift : (Network.shift ![if odd then 0 else h]).eval ![x] =
      ![x + if odd then 0 else h] := by
    rw [Network.eval_shift]
    ext i
    fin_cases i
    rfl
  have hpos : 0 ≤ x + (if odd then 0 else h) := by cases odd <;> simp [hx, hh.le, add_nonneg]
  change ((gridScan (2*h) (fun _ : Fin (if odd then K else K+1) => nodalCoefficient h)).comp
    (Network.shift ![if odd then 0 else h])).eval ![x] 0 = _
  rw [Network.eval_comp, hshift, ← Network.scalar,
    gridScan_eval _ (by positivity : 0 ≤ 2*h) _ hpos, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (2*h) = 2*h by rfl, nodal_tent_eq hh]
  have he : (x + (if odd then 0 else h) - ((m.val : ℝ) + 1/2) * (2*h)) / h =
      x/h - (2*(m.val : ℝ) + if odd then 1 else 0) := by
    cases odd <;> simp only [Bool.false_eq_true, if_false, if_true] <;> field_simp <;> ring
  rw [he]
  simp [nodalCoefficient, mul_assoc]

private noncomputable def cellParityCoefficient (h : ℝ) {K : ℕ} (r : Fin 2) (i : Fin K) : ℝ≥0 :=
  if i.val % 2 = r.val then nodalCoefficient h else 0

noncomputable def cellParityScan (h : ℝ) (K : ℕ) (r : Fin 2) : Network 1 1 :=
  gridScan h (cellParityCoefficient (K := K) h r)

theorem cellParityScan_size (h : ℝ) (K : ℕ) (r : Fin 2) :
    (cellParityScan h K r).depth = 2*K ∧ (cellParityScan h K r).width ≤ 5 :=
  ⟨gridScan_depth _ _, gridScan_width _ _⟩

theorem cellParityScan_ssnp {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (r : Fin 2) :
    ((cellParityScan h K r).ssnp : ℝ) ≤ Real.exp ((K : ℝ) * h / 2) := by
  refine (gridScan_ssnp _ _).trans (Real.exp_le_exp.mpr ?_)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    ∑ i : Fin K, (cellParityCoefficient h r i : ℝ)^2 ≤ ∑ _ : Fin K, h := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i.val % 2 = r.val
      · simp [cellParityCoefficient, nodalCoefficient, hi, Real.sq_sqrt hh]
      · simp [cellParityCoefficient, hi, hh]
    _ = _ := by simp [nsmul_eq_mul]

theorem cellParityScan_eval {h : ℝ} (hh : 0 ≤ h) (K : ℕ) (r : Fin 2) {x : ℝ} (hx : 0 ≤ x) :
    (cellParityScan h K r).scalar ![x] =
      Real.sqrt h * ∑ i ∈ Finset.univ.filter (fun i : Fin K => i.val % 2 = r.val),
        tent (((i.val : ℝ)+1/2)*h) h x := by
  rw [cellParityScan, gridScan_eval _ hh _ hx, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases he : i.val % 2 = r.val <;> simp [cellParityCoefficient, nodalCoefficient, he]

theorem cellParityScan_on_cell {h : ℝ} (hh : 0 ≤ h) {K : ℕ} (k : Fin K)
    (r : Fin 2) {x : ℝ} (hx : x ∈ Set.Icc ((k.val : ℝ)*h) (((k.val : ℝ)+1)*h)) :
    (cellParityScan h K r).scalar ![x] =
      if k.val % 2 = r.val then Real.sqrt h * tent (((k.val : ℝ)+1/2)*h) h x else 0 := by
  have hx0 : 0 ≤ x := (mul_nonneg (Nat.cast_nonneg _) hh).trans hx.1
  have hzero (i : Fin K) (hi : i ≠ k) : tent (((i.val : ℝ)+1/2)*h) h x = 0 := by
    apply le_antisymm _ (tent_nonneg _ _ _)
    apply le_of_not_gt
    intro hpos
    have hr := (tent_pos_iff.mp hpos)
    have hv : i.val ≠ k.val := fun h => hi (Fin.ext h)
    have he := hv.lt_or_gt
    rcases he with hlt | hlt
    · have h' : (i.val : ℝ) + 1 ≤ k.val := by exact_mod_cast hlt
      have hu := mul_le_mul_of_nonneg_right h' hh
      nlinarith only [hr.2, hu, hx.1]
    · have h' : (k.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hlt
      have hu := mul_le_mul_of_nonneg_right h' hh
      nlinarith only [hr.1, hu, hx.2]
  rw [cellParityScan_eval hh K r hx0, Finset.sum_filter]
  rw [Finset.sum_eq_single k (fun i _ hi => by simp only [hzero i hi, ite_self]) (by simp)]
  by_cases he : k.val % 2 = r.val <;> simp [he]

end LipschitzApproximation
