import LowOrderProduct
import LowOrderTensor

open Set
open scoped NNReal Matrix

namespace LipschitzApproximation

inductive LowOrderSignal (d : ℕ)
  | nodalMax (i : Fin d)
  | nodalParity (i : Fin d) (odd : Bool)
  | endpoint (i : Fin d) (side : Fin 2)

noncomputable def LowOrderSignal.value {d : ℕ} (K : ℕ) (s : LowOrderSignal d) (x : Vec d) : ℝ :=
  match s with
  | .nodalMax i => LipschitzApproximation.nodalMax K (x i)
  | .nodalParity i b => nodalCellValue K b (x i)
  | .endpoint i j => zeroLevelWeight (x i) j

theorem LowOrderSignal.value_range {d K : ℕ} (hK : 0 < K) (s : LowOrderSignal d)
    {x : Vec d} (hx : ∀ i, x i ∈ Icc 0 1) : s.value K x ∈ Icc 0 1 := by
  cases s with
  | nodalMax i => exact nodalMax_range hK (hx i)
  | nodalParity i b => exact nodalCellValue_range hK b (hx i)
  | endpoint i j =>
    fin_cases j
    · exact ⟨sub_nonneg.mpr (hx i).2, sub_le_self _ (hx i).1⟩
    · exact hx i

private noncomputable def pickCoordinate {d : ℕ} (i : Fin d) : Affine d 1 :=
  ⟨fun _ j => if i = j then 1 else 0, 0⟩

private theorem pickCoordinate_eval {d : ℕ} (i : Fin d) (x : Vec d) :
    (pickCoordinate i).eval x = ![x i] := by
  ext j
  fin_cases j
  simp [pickCoordinate, Affine.eval, Matrix.mulVec, dotProduct]

private theorem pickCoordinate_norm {d : ℕ} (i : Fin d) :
    (spectral (pickCoordinate i).weight : ℝ) ≤ 1 := by
  apply spectral_le_of_sq _ zero_le_one
  intro x
  simp only [pickCoordinate, Matrix.mulVec, dotProduct, ite_mul, one_mul, zero_mul, Fin.sum_univ_one,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, one_pow, one_mul]
  exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem scalar_signal_lift {d : ℕ} (i : Fin d) (A : Network 1 1) {K : ℕ}
    {g : ℝ → ℝ} {t F B : ℝ}
    (ht : 0 < t) (hB : 0 < B) (hBF : B ≤ F*t)
    (hAd : A.depth ≤ 2*(K+1)+1) (hAw : A.width ≤ 10)
    (hA : (A.ssnp : ℝ) ≤ Real.sqrt 2 * Real.exp 1)
    (he : ∀ x ∈ Icc (0:ℝ) 1, A.scalar ![x] = t*g x) :
    ∃ N : Network d 1, N.depth ≤ 2*(K+1)+1 ∧ N.width ≤ max 10 d ∧
      (N.ssnp : ℝ) ≤ (F * Real.sqrt 2 * Real.exp 1)/B ∧
      ∀ x : Vec d, (∀ j, x j ∈ Icc 0 1) → N.scalar x = g (x i) := by
  let P := Network.output (pickCoordinate i)
  let V := A.comp P
  let c : ℝ≥0 := ⟨t⁻¹, inv_nonneg.mpr ht.le⟩
  let N := scaleNetwork c V
  have hw : 1 ≤ max 10 d := (by decide : 1 ≤ 10).trans (le_max_left _ _)
  have hVw : V.width ≤ max 10 d := (Network.width_comp_le _ _).trans (max_le
    (hAw.trans (le_max_left _ _)) (max_le (le_max_right _ _) hw))
  have hVg : (V.ssnp : ℝ) ≤ Real.sqrt 2 * Real.exp 1 := by
    have hP : (P.ssnp : ℝ) ≤ 1 :=
      (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (pickCoordinate_norm i)
    exact (Network.ssnp_comp_le_real _ _).trans
      (by simpa only [mul_one] using mul_le_mul hA hP (NNReal.coe_nonneg _) (by positivity))
  have hN := scaleNetwork_ssnn ⟨rfl, hVw, hVg⟩ hw c
  refine ⟨N, hN.1.le.trans ?_, hN.2.1, hN.2.2.trans ?_, ?_⟩
  · simpa [V,P,Network.depth] using hAd
  · change t⁻¹ * (Real.sqrt 2*Real.exp 1) ≤ _
    apply (le_div_iff₀ hB).mpr
    have hf := (div_le_iff₀ ht).mpr hBF
    have he' := mul_le_mul_of_nonneg_right hf (show 0 ≤ Real.sqrt 2*Real.exp 1 by positivity)
    convert he' using 1 <;> ring
  · intro x hx
    rw [scaleNetwork_eval]
    have hv : V.scalar x = A.scalar ![x i] := by
      unfold V Network.scalar
      rw [Network.eval_comp]
      exact congrArg (fun z => A.eval z 0) (pickCoordinate_eval i x)
    rw [hv, he _ (hx i)]
    change t⁻¹ * (t*g (x i)) = _
    rw [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

theorem LowOrderSignal.network {d K : ℕ} (hK : 0 < K) {F B : ℝ}
    (hB : 0 < B) (hBF : B ≤ F) (hBt : B ≤ F*(Real.sqrt (1/(K:ℝ))*(1/K)))
    (s : LowOrderSignal d) :
    ∃ N : Network d 1,
      N.depth ≤ 2*(K+1)+1 ∧ N.width ≤ max 10 d ∧
      (N.ssnp : ℝ) ≤ (F * Real.sqrt 2 * Real.exp 1)/B ∧
      ∀ x : Vec d, (∀ j, x j ∈ Icc 0 1) → N.scalar x = s.value K x := by
  have hK' : (0:ℝ) < K := by exact_mod_cast hK
  have ht : 0 < Real.sqrt (1/(K:ℝ)) * (1/K) :=
    mul_pos (Real.sqrt_pos.2 (one_div_pos.mpr hK')) (one_div_pos.mpr hK')
  have hG : 1 ≤ Real.sqrt 2 * Real.exp 1 := by
    have h₁ := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)
    have h₂ := Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  cases s with
  | nodalMax i =>
    obtain ⟨A,hAd,hAw,hAg,hAe⟩ := nodalMax_network hK
    exact scalar_signal_lift i A ht hB hBt hAd.le hAw hAg hAe
  | nodalParity i b =>
    refine scalar_signal_lift (K := K) (g := nodalCellValue K b) i (nodalScan (1/K) K b) ht hB hBt ?_ ?_ ?_ ?_
    · rw [nodalScan_depth]
      cases b <;> simp <;> omega
    · exact (nodalScan_width _ _ _).trans (by decide)
    · exact (nodalScan_ssnp_dyadic hK b).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)) (Real.exp_nonneg _))
    · intro x hx
      exact nodalScan_eval_dyadic hK b hx.1
  | endpoint i j =>
    let A : Affine 1 1 := ⟨!![if j = 0 then -1 else 1], ![if j = 0 then 1 else 0]⟩
    have hAg₀ : (spectral A.weight : ℝ) ≤ 1 := by
      apply spectral_le_of_sq _ zero_le_one
      intro x
      fin_cases j <;> simp [A, Matrix.mulVec, dotProduct]
    exact scalar_signal_lift (K := K) (g := fun x => zeroLevelWeight x j) i (.output A) (by norm_num : 0 < (1:ℝ)) hB (by simpa using hBF)
      (by simp [Network.depth]) (by simp [Network.width])
      (((NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans hAg₀).trans hG)
      (by intro x hx; fin_cases j <;> simp [Network.scalar, Network.eval, A, Affine.eval,
        Matrix.mulVec, dotProduct, zeroLevelWeight, add_comm, sub_eq_add_neg])

end LipschitzApproximation
