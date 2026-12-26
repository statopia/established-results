import ScannerProduct

open Set
open scoped BigOperators NNReal Matrix

namespace LipschitzApproximation

private noncomputable def normalizedSignedRead (M : ℝ) : Affine 1 1 :=
  ⟨!![(2*M)⁻¹], ![1/2]⟩

noncomputable def normalizedSignedNetwork {d : ℕ} (A : Network d 1) (M : ℝ) : Network d 1 :=
  (Network.output (normalizedSignedRead M)).comp A

theorem normalizedSigned_eval {d : ℕ} (A : Network d 1) (M : ℝ) (x : Vec d) :
    (normalizedSignedNetwork A M).scalar x = (2*M)⁻¹ * A.scalar x + 1/2 := by
  simp [normalizedSignedNetwork, Network.scalar, Network.eval, Affine.eval, normalizedSignedRead,
    Matrix.vecHead]

theorem normalizedSigned_ssnp {d : ℕ} (A : Network d 1) {M : ℝ} (hM : 0 < M) :
    ((normalizedSignedNetwork A M).ssnp : ℝ) ≤ (2*M)⁻¹ * A.ssnp := by
  have he : (spectral (normalizedSignedRead M).weight : ℝ) ≤ (2*M)⁻¹ := by
    apply spectral_le_of_sq _ (by positivity)
    intro x
    simp [normalizedSignedRead, dotProduct, mul_pow]
  exact (Network.ssnp_comp_le_real _ _).trans
    (mul_le_mul_of_nonneg_right ((NNReal.coe_le_coe.mpr (Network.ssnp_output_le _)).trans he)
      (by positivity))

theorem normalizedSigned_range {d : ℕ} (A : Network d 1) {M : ℝ} (hM : 0 < M)
    {x : Vec d} (hx : |A.scalar x| ≤ M) :
    (normalizedSignedNetwork A M).scalar x ∈ Icc 0 1 := by
  rw [normalizedSigned_eval]
  have hM₂ : (0:ℝ) < 2*M := by positivity
  rw [inv_mul_eq_div]
  exact ⟨by linarith [(le_div_iff₀ hM₂).mpr (show -(1/2:ℝ)*(2*M) ≤ A.scalar x by
        linarith [(abs_le.mp hx).1])],
    by linarith [(div_le_iff₀ hM₂).mpr (show A.scalar x ≤ (1/2:ℝ)*(2*M) by
        linarith [(abs_le.mp hx).2])]⟩

noncomputable def productBudget (k : ℕ) : ℝ :=
  (3*Real.sqrt (2*Real.exp 1))^k

theorem boundaryProduct {d p : ℕ} (A : Network d 1) (B : Network d p)
    {M : ℝ} (hM : 0 < M) (G : ℝ≥0)
    (hGA : ((normalizedSignedNetwork A M).ssnp : ℝ) ≤ G) (hGB : B.ssnp ≤ G)
    (m : ℕ) (hA : ∀ x : Vec d, (∀ i, x i ∈ Icc (0:ℝ) 1) → |A.scalar x| ≤ M)
    (hB : ∀ x : Vec d, (∀ i, x i ∈ Icc (0:ℝ) 1) → ∀ i, B.eval x i ∈ Icc (0:ℝ) 1) :
    let L := max A.depth B.depth
    let k₁ := Nat.clog 2 (1+p)
    let k₀ := Nat.clog 2 p
    let W₁ := max (max A.width 1 + B.width) (9*leafCount k₁)
    let W₀ := max B.width (9*leafCount k₀)
    ∃ N : Network d 1,
      N.depth = max (L+k₁*(m+1)) (B.depth+k₀*(m+1)) ∧ N.width ≤ max 2 (W₁+W₀) ∧
      (N.ssnp : ℝ) ≤ 2 * (2*M * productBudget k₁ * (Real.sqrt (1+p) * Real.sqrt 2 * G) +
        M * productBudget k₀ * (Real.sqrt p * G)) ∧
      ∀ x : Vec d, (∀ i, x i ∈ Icc (0:ℝ) 1) →
        |N.scalar x - A.scalar x * ∏ i, B.eval x i| ≤
          (2*M * (2^k₁-1 : ℝ) + M*(2^k₀-1 : ℝ)) * mesh (m+1)^2 ∧
        |N.scalar x| ≤ 3*M := by
  let L := max A.depth B.depth
  let k₁ := Nat.clog 2 (1+p)
  let k₀ := Nat.clog 2 p
  let A' := normalizedSignedNetwork A M
  have hLA : A'.depth ≤ L := by simp [A', L, normalizedSignedNetwork, Network.depth]
  have hWA : A'.width ≤ max A.width 1 :=
    ((Network.width_comp_le _ A).trans_eq (by exact max_comm _ _))
  obtain ⟨P, hPL, hPW, hPG, hPE⟩ := sharedInputParallel A' B G hLA (le_max_right _ _)
    (NNReal.coe_le_coe.mp hGA) hGB 0 0
  obtain ⟨U, hUL, hUW, hUG, hUE⟩ := scaledScannerProduct P 1 zero_le_one (fun i => by simp)
    (2*M) m
  obtain ⟨V, hVL, hVW, hVG, hVE⟩ := scaledScannerProduct B 1 zero_le_one (fun i => by simp)
    M m
  let C₁ := 2*M * productBudget k₁ * (Real.sqrt (1+p) * Real.sqrt 2 * G)
  let C₀ := M * productBudget k₀ * (Real.sqrt p * G)
  have hC₁ : (U.ssnp : ℝ) ≤ C₁ := by
    rw [abs_of_pos (by positivity : 0 < 2*M)] at hUG
    refine hUG.trans ?_
    unfold C₁ productBudget k₁
    simp only [mul_one, Nat.cast_add, Nat.cast_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hPG (Real.sqrt_nonneg _)
  have hC₀ : (V.ssnp : ℝ) ≤ C₀ := by
    rw [abs_of_pos hM] at hVG
    refine hVG.trans ?_
    unfold C₀ productBudget k₀
    simp only [mul_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hGB)
      (Real.sqrt_nonneg _)) (by positivity)
  let H : ℝ≥0 := ⟨C₁+C₀, add_nonneg ((by positivity : 0 ≤ (U.ssnp : ℝ)).trans hC₁)
    ((by positivity : 0 ≤ (V.ssnp : ℝ)).trans hC₀)⟩
  obtain ⟨N, hNL, hNW, hNG, hNE⟩ := sharedInputDifference U V H (le_max_left _ _) (le_max_right _ _)
    (NNReal.coe_le_coe.mp (hC₁.trans (le_add_of_nonneg_right ((by positivity : 0 ≤ (V.ssnp : ℝ)).trans hC₀))))
    (NNReal.coe_le_coe.mp (hC₀.trans (le_add_of_nonneg_left ((by positivity : 0 ≤ (U.ssnp : ℝ)).trans hC₁))))
    (2*M) M
  refine ⟨N, ?_, ?_, hNG, ?_⟩
  · rw [hNL, hUL, hVL, hPL]
  · exact hNW.trans (max_le_max_left _ (Nat.add_le_add
      (hUW.trans (max_le_max_right _ (hPW.trans (Nat.add_le_add_right hWA _)))) hVW))
  · intro x hx
    have hPA := normalizedSigned_range A hM (hA x hx)
    have hP := hPE x (fun i => by fin_cases i; simpa only [Pi.zero_apply, add_zero] using hPA.1)
      (fun i => by simpa only [Pi.zero_apply, add_zero] using (hB x hx i).1)
    have hPP (i : Fin (1+p)) : (1 : Vec (1+p)) i * P.eval x i ∈ Icc (0:ℝ) 1 := by
      rw [hP, Pi.one_apply, one_mul]
      refine Fin.addCases (m := 1) (n := p) ?_ ?_ i
      · intro j
        fin_cases j
        exact hPA
      · intro j
        simpa only [Fin.append_right] using hB x hx j
    obtain ⟨hUe, hUb, _⟩ := hUE x hPP
    obtain ⟨hVe, hVb, _⟩ := hVE x (fun i => by simpa only [Pi.one_apply, one_mul] using hB x hx i)
    rw [abs_of_pos (by positivity : 0 < 2*M)] at hUe hUb
    rw [abs_of_pos hM] at hVe hVb
    simp only [Pi.one_apply, one_mul, hP, Fin.prod_univ_add, Fin.prod_univ_one,
      Fin.append_left, Fin.append_right] at hUe hVe
    have h := hNE x (by linarith [(abs_le.mp hUb).1]) (by linarith [(abs_le.mp hVb).1])
    have heq :
        2*M * (A'.eval x 0 * ∏ i, B.eval x i) - M * ∏ i, B.eval x i =
          A.scalar x * ∏ i, B.eval x i := by
      change 2*M * (A'.scalar x * _) - M * _ = _
      rw [normalizedSigned_eval]
      field_simp [hM.ne']
      ring
    rw [h, ← heq]
    refine ⟨?_, (abs_sub _ _).trans ((add_le_add hUb hVb).trans_eq (by ring))⟩
    rw [show U.scalar x - V.scalar x -
        (2*M * (A'.eval x 0 * ∏ i, B.eval x i) - M * ∏ i, B.eval x i) =
      (U.scalar x - 2*M * (A'.eval x 0 * ∏ i, B.eval x i)) -
      (V.scalar x - M * ∏ i, B.eval x i) by ring]
    exact (abs_sub _ _).trans ((add_le_add hUe hVe).trans_eq (by ring))

end LipschitzApproximation
