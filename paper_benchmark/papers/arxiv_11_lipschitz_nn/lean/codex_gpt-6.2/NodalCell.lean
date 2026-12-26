import NodalScan
import CrossDetailBranch
import SharedInput
import MaxMin

open Set
open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

theorem nodalHat_on_cell {k j : ℕ} {u : ℝ} (hu : u ∈ Icc (k:ℝ) ((k:ℝ)+1)) :
    hat (u - j) = if j = k then 1-(u-k) else if j = k+1 then u-k else 0 := by
  by_cases hl : j = k
  · subst j
    rw [if_pos rfl, hat_of_abs_le_one, abs_of_nonneg (sub_nonneg.mpr hu.1)]
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    linarith [hu.2]
  by_cases hr : j = k+1
  · subst j
    simp only [Nat.succ_ne_self, if_false, if_true, Nat.cast_add, Nat.cast_one]
    have he : u - ((k:ℝ)+1) ≤ 0 := sub_nonpos.mpr hu.2
    rw [hat_of_abs_le_one, abs_of_nonpos he]
    · ring
    · rw [abs_of_nonpos he]
      linarith [hu.1]
  rw [if_neg hl, if_neg hr]
  apply hat_zero_of_abs_ge_one
  rcases (show j+1 ≤ k ∨ k+2 ≤ j by omega) with h | h
  · have h' : (j:ℝ)+1 ≤ k := by exact_mod_cast h
    exact (show 1 ≤ u-(j:ℝ) by linarith [hu.1]).trans (le_abs_self _)
  · have h' : (k:ℝ)+2 ≤ j := by exact_mod_cast h
    exact (show 1 ≤ -(u-(j:ℝ)) by linarith [hu.2]).trans (neg_le_abs _)

noncomputable def nodalCellValue (K : ℕ) (odd : Bool) (x : ℝ) : ℝ :=
  ∑ m : Fin (if odd then K else K+1),
    hat (x*(K:ℝ) - (2*(m.val : ℝ) + if odd then 1 else 0))

theorem nodalCellValue_on_cell {K : ℕ} (hK : 0 < K) (odd : Bool) (k : Fin K) {x : ℝ}
    (hx : x ∈ Icc ((k.val : ℝ)*(1/K)) (((k.val : ℝ)+1)*(1/K))) :
    let t := x*(K:ℝ)-(k.val:ℝ)
    nodalCellValue K odd x = if k.val % 2 = (if odd then 1 else 0) then 1-t else t := by
  let u := x*(K:ℝ)
  let b : ℕ := if odd then 1 else 0
  let v := if k.val % 2 = b then k.val else k.val+1
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have hu : u ∈ Icc (k.val:ℝ) ((k.val:ℝ)+1) := by
    simp only [← div_eq_mul_one_div] at hx
    exact ⟨(div_le_iff₀ hK').mp hx.1, (le_div_iff₀ hK').mp hx.2⟩
  have hb : b ≤ 1 := by cases odd <;> decide
  have hv : v % 2 = b := by
    dsimp only [v]
    split
    · assumption
    · rw [Nat.add_mod]
      omega
  have hvK : v ≤ K := by dsimp only [v]; split <;> have := k.isLt <;> omega
  have hm : v/2 < (if odd then K else K+1) := by
    have hkv := k.isLt
    cases odd <;> simp only [Bool.false_eq_true, if_false, if_true, b] at hv ⊢ <;> omega
  let m : Fin (if odd then K else K+1) := ⟨v/2,hm⟩
  classical
  have hj (j : Fin (if odd then K else K+1)) :
      (2*(j.val : ℝ) + if odd then 1 else 0) = ((2*j.val+b : ℕ) : ℝ) := by
    push_cast
    cases odd <;> simp [b]
  have hv' : 2*m.val+b = v := by dsimp [m]; omega
  unfold nodalCellValue
  rw [Finset.sum_eq_single m]
  · rw [hj, hv', nodalHat_on_cell hu]
    by_cases hp : k.val % 2 = b
    · simp [v, hp, u, b]
    · simp [v, hp, u, b]
  · intro j _ hjm
    rw [hj, nodalHat_on_cell hu]
    have he₀ : (2*j.val+b)%2 = b := by omega
    have hne : 2*j.val+b ≠ v := by
      intro he
      apply hjm
      apply Fin.ext
      omega
    have hl : 2*j.val+b ≠ k.val := by
      intro he
      apply hne
      have hEq : k.val % 2 = b := by rwa [he] at he₀
      simp [v, hEq, he]
    have hr : 2*j.val+b ≠ k.val+1 := by
      intro he
      apply hne
      have hEq : k.val % 2 ≠ b := by omega
      simp [v, hEq, he]
    simp [hl,hr]
  · simp

theorem nodalCellValue_range {K : ℕ} (hK : 0 < K) (odd : Bool) {x : ℝ} (hx : x ∈ Icc 0 1) :
    nodalCellValue K odd x ∈ Icc 0 1 := by
  obtain ⟨k,hk⟩ := uniformCell_exists hK hx
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  simp only [← div_eq_mul_one_div] at hk
  have h₁ := (div_le_iff₀ hK').mp hk.1
  have h₂ := (le_div_iff₀ hK').mp hk.2
  rw [nodalCellValue_on_cell hK odd k (by simpa only [← div_eq_mul_one_div] using hk)]
  by_cases hp : k.val % 2 = (if odd then 1 else 0)
  · rw [if_pos hp]
    exact ⟨by linarith, by linarith⟩
  · rw [if_neg hp]
    exact ⟨by linarith, by linarith⟩

theorem nodalScan_eval_dyadic {K : ℕ} (hK : 0 < K) (odd : Bool) {x : ℝ} (hx : 0 ≤ x) :
    let h : ℝ := 1/K
    (nodalScan h K odd).scalar ![x] = (Real.sqrt h * h) * nodalCellValue K odd x := by
  let h : ℝ := 1/K
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  change (nodalScan h K odd).scalar ![x] = _
  rw [nodalScan_eval (show 0 < h from one_div_pos.mpr hK') K odd hx, nodalCellValue]
  rw [show x/h = x*(K:ℝ) by simp [h, div_eq_mul_inv]]


theorem nodalScan_ssnp_dyadic {K : ℕ} (hK : 0 < K) (odd : Bool) :
    ((nodalScan (1/K) K odd).ssnp : ℝ) ≤ Real.exp 1 := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  refine (nodalScan_ssnp (show (0:ℝ) ≤ 1/K by positivity) K odd).trans (Real.exp_le_exp.mpr ?_)
  have hKn : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K from hK)
  cases odd
  · simp only [Bool.false_eq_true, if_false, Nat.cast_add, Nat.cast_one, ← div_eq_mul_one_div]
    refine (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr ?_
    apply (div_le_iff₀ hK').mpr
    linarith
  · norm_num [hK'.ne']

noncomputable def nodalMax (K : ℕ) : ℝ → ℝ :=
  fun x => max (nodalCellValue K false x) (nodalCellValue K true x)

theorem nodalMax_range {K : ℕ} (hK : 0 < K) {x : ℝ} (hx : x ∈ Icc 0 1) :
    nodalMax K x ∈ Icc 0 1 := by
  have h₀ := nodalCellValue_range hK false hx
  have h₁ := nodalCellValue_range hK true hx
  exact ⟨h₀.1.trans (le_max_left _ _), max_le h₀.2 h₁.2⟩

theorem nodalMax_network {K : ℕ} (hK : 0 < K) :
    ∃ N : Network 1 1, N.depth = 2*(K+1)+1 ∧ N.width ≤ 10 ∧
      (N.ssnp : ℝ) ≤ Real.sqrt 2 * Real.exp 1 ∧
      ∀ x ∈ Icc (0:ℝ) 1, N.scalar ![x] =
        (Real.sqrt (1/K) * (1/K)) * nodalMax K x := by
  let h : ℝ := 1/K
  let Y₀ := nodalScan h K false
  let Y₁ := nodalScan h K true
  let G : ℝ≥0 := ⟨Real.exp 1, Real.exp_nonneg _⟩
  have h₀ : Y₀.depth ≤ 2*(K+1) := by rw [nodalScan_depth]; simp
  have h₁ : Y₁.depth ≤ 2*(K+1) := by rw [nodalScan_depth]; simp
  obtain ⟨P,hPd,hPw,hPg,hPe⟩ := sharedInputParallel Y₀ Y₁ G h₀ h₁
    (NNReal.coe_le_coe.mp (nodalScan_ssnp_dyadic hK false))
    (NNReal.coe_le_coe.mp (nodalScan_ssnp_dyadic hK true)) 0 0
  let N := (maxMinNetwork true).comp P
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · simp [N, Network.depth, hPd, maxMinNetwork, add_comm]
  · exact (Network.width_comp_le _ _).trans (max_le (by decide)
      (hPw.trans (Nat.add_le_add (nodalScan_width h K false) (nodalScan_width h K true))))
  · exact (Network.ssnp_comp_le_real _ _).trans (by
      simpa [G] using mul_le_mul (NNReal.coe_le_coe.mpr (maxMinNetwork_ssnp true)) hPg
        (NNReal.coe_nonneg _) zero_le_one)
  · intro x hx
    have hYe₀ : Y₀.scalar ![x] = (Real.sqrt h * h) * nodalCellValue K false x :=
      nodalScan_eval_dyadic hK false hx.1
    have hYe₁ : Y₁.scalar ![x] = (Real.sqrt h * h) * nodalCellValue K true x :=
      nodalScan_eval_dyadic hK true hx.1
    have hhh : 0 ≤ Real.sqrt h * h := by dsimp [h]; positivity
    have he := hPe ![x]
      (fun i => by fin_cases i; change 0 ≤ Y₀.scalar ![x] + 0; rw [add_zero,hYe₀]
                   exact mul_nonneg hhh (nodalCellValue_range hK false hx).1)
      (fun i => by fin_cases i; change 0 ≤ Y₁.scalar ![x] + 0; rw [add_zero,hYe₁]
                   exact mul_nonneg hhh (nodalCellValue_range hK true hx).1)
    unfold N Network.scalar at ⊢
    rw [Network.eval_comp, he]
    have hvec : Fin.append (Y₀.eval ![x]) (Y₁.eval ![x]) =
        ![Y₀.scalar ![x], Y₁.scalar ![x]] := by ext j; fin_cases j <;> rfl
    rw [hvec, ← Network.scalar, maxMinNetwork_eval, if_pos rfl, hYe₀, hYe₁, ← mul_max_of_nonneg _ _ hhh]
    rfl

end LipschitzApproximation
