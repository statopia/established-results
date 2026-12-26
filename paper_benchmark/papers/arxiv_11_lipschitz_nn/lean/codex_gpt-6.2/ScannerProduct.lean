import PatchProduct
import SharedInput

open scoped BigOperators Matrix NNReal

namespace LipschitzApproximation

private def normalizer {p : ℕ} (w : Vec p) : Affine p p := ⟨Matrix.diagonal w, 0⟩

private theorem normalizer_eval {p : ℕ} (w x : Vec p) :
    (normalizer w).eval x = fun i => w i * x i := by
  funext i
  simp [normalizer, Affine.eval, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]

private theorem normalizer_norm {p : ℕ} (w : Vec p) {R : ℝ}
    (hR : 0 ≤ R) (hw : ∀ i, |w i| ≤ R) :
    (spectral (normalizer w).weight : ℝ) ≤ R := by
  apply spectral_le_of_sq _ hR
  intro x
  have he := normalizer_eval w x
  simp only [Affine.eval, normalizer, add_zero] at he
  simp only [normalizer, he, mul_pow, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (by rw [← sq_abs (w i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hw i) _) (sq_nonneg _))

private def scalarGain (b : ℝ) : Affine 1 1 := ⟨!![b], 0⟩

private theorem scalarGain_norm (b : ℝ) : (spectral (scalarGain b).weight : ℝ) ≤ |b| := by
  apply spectral_le_of_sq _ (abs_nonneg _)
  intro x
  simp [scalarGain, dotProduct, mul_pow]

theorem scaledScannerProduct {d p : ℕ} (A : Network d p) (v : Vec p) {R : ℝ}
    (hR : 0 ≤ R) (hv : ∀ i, |v i| ≤ R) (b : ℝ) (m : ℕ) :
    let k := Nat.clog 2 p
    ∃ N : Network d 1,
      N.depth = A.depth + k*(m+1) ∧ N.width ≤ max A.width (9*leafCount k) ∧
      (N.ssnp : ℝ) ≤ |b| * ((3*Real.sqrt (2*Real.exp 1))^k) *
        (Real.sqrt p * R * (A.ssnp : ℝ)) ∧
      ∀ x : Vec d, (∀ i, v i * A.eval x i ∈ Set.Icc (0:ℝ) 1) →
        |N.scalar x - b * ∏ i, v i * A.eval x i| ≤ |b| * (2^k-1 : ℝ) * mesh (m+1)^2 ∧
        |N.scalar x| ≤ |b| ∧ ((∃ i, v i * A.eval x i = 0) → N.scalar x = 0) := by
  let k := Nat.clog 2 p
  let t := leafCount k - p
  have hleaf : 0 < leafCount k := by rw [leafCount_eq]; positivity
  have hl : p ≤ leafCount k := by rw [leafCount_eq]; exact Nat.le_pow_clog (by decide) _
  have hn : p+t = leafCount k := Nat.add_sub_of_le hl
  let T := productTreeAt m k (p+t) hn
  let U := Network.output (selectAndPad (id : Fin p → Fin p) t)
  let V := Network.output (normalizer v)
  let N := (Network.output (scalarGain b)).comp (T.comp (U.comp (V.comp A)))
  obtain ⟨_, ht, hT⟩ := productTreeAt_properties m k _ hn
  have hTw : T.width ≤ 9 * leafCount k := by
    have haux (q : ℕ) (he : q = leafCount k) :
        (productTreeAt m k q he).width ≤ 9 * leafCount k := by
      subst q
      exact productTree_width _ _
    exact haux _ hn
  have hU : (U.ssnp : ℝ) ≤ Real.sqrt p :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (selectAndPad_norm id t)
  have hV : (V.ssnp : ℝ) ≤ R :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (normalizer_norm v hR hv)
  have hM : ((U.comp (V.comp A)).ssnp : ℝ) ≤ Real.sqrt p * R * A.ssnp := by
    apply (Network.ssnp_comp_le_real _ _).trans
    exact (mul_le_mul hU ((Network.ssnp_comp_le_real _ _).trans
      (mul_le_mul hV le_rfl (by positivity) hR)) (by positivity) (Real.sqrt_nonneg _)).trans_eq
        (mul_assoc _ _ _).symm
  have hR' : ((Network.output (scalarGain b)).ssnp : ℝ) ≤ |b| :=
    (NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans (scalarGain_norm _)
  refine ⟨N, ?_, ?_, ?_, ?_⟩
  · simp [N, U, V, T, ht, Network.depth, add_comm, k]
  · apply (Network.width_comp_le _ _).trans
    apply max_le (by change 1 ≤ max A.width (9*leafCount k); omega)
    apply (Network.width_comp_le _ _).trans
    apply max_le (hTw.trans (le_max_right _ _))
    apply (Network.width_comp_le _ _).trans
    apply max_le
    · change max p (p+t) ≤ _
      rw [hn]
      omega
    · apply (Network.width_comp_le _ _).trans
      apply max_le _ (le_max_left _ _)
      change max p p ≤ _
      omega
  · refine (Network.ssnp_comp_le_real _ _).trans ((mul_le_mul hR' ((Network.ssnp_comp_le_real _ _).trans
        (mul_le_mul hT hM (by positivity) (by positivity))) (by positivity) (abs_nonneg _)).trans_eq ?_)
    ring
  · intro x hx
    let z : Vec (p+t) := Fin.append (fun i => v i * A.eval x i) (fun _ => 1)
    have hz (i : Fin (p+t)) : z i ∈ Set.Icc 0 1 := by
      refine Fin.addCases (m := p) (n := t) ?_ ?_ i
      · intro j
        simpa only [z, Fin.append_left] using hx j
      · intro j
        simp [z]
    have he : N.scalar x = b * T.scalar z := by
      unfold N Network.scalar
      rw [Network.eval_comp, Network.eval_comp, Network.eval_comp, Network.eval_comp]
      change (scalarGain b).eval (T.eval ((selectAndPad id t).eval ((normalizer v).eval (A.eval x)))) 0 = _
      rw [normalizer_eval, selectAndPad_eval]
      simp [scalarGain, Affine.eval, z, Matrix.vecHead]
    have hprod : (∏ i, z i) = ∏ i, v i * A.eval x i := by
      simp only [z, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Finset.prod_const_one, mul_one]
    have htErr := productTreeAt_error m k _ hn z hz
    rw [hprod] at htErr
    rw [he]
    refine ⟨?_, ?_, ?_⟩
    · rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left htErr (abs_nonneg _)
    · rw [abs_mul]
      have hrange (q : ℕ) (he : q = leafCount k) (y : Vec q)
          (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) :
          (productTreeAt m k q he).scalar y ∈ Set.Icc (0:ℝ) 1 := by
        subst q
        exact productTree_range y hy
      obtain ⟨hlt, hrt⟩ := hrange _ hn z hz
      rw [abs_of_nonneg hlt]
      exact mul_le_of_le_one_right (abs_nonneg _) hrt
    · intro h
      obtain ⟨i, hi⟩ := h
      have hz0 : ∃ j, z j = 0 := ⟨Fin.castAdd t i, by simpa only [z, Fin.append_left] using hi⟩
      have hzero (q : ℕ) (hh : q = leafCount k) (y : Vec q)
          (hy : ∀ i, y i ∈ Set.Icc (0:ℝ) 1) (h0 : ∃ i, y i = 0) :
          (productTreeAt m k q hh).scalar y = 0 := by
        subst q
        exact productTree_zero y hy h0
      rw [hzero _ hn z hz hz0, mul_zero]

end LipschitzApproximation
