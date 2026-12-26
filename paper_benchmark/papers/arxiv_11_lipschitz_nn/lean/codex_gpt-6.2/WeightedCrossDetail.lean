import TensorDetailNetwork

open Set WithLp
open scoped BigOperators NNReal Matrix

namespace LipschitzApproximation

noncomputable def arrayCellDetail {n K₁ : ℕ} (K : Fin n → ℕ)
    (coeff : (Fin n → ℕ) → Fin K₁ → ℝ) (x : ℝ) (z : Vec n) : ℝ :=
  ∑ a : ∀ i, Fin (K i),
    (∑ j, coeff (fun i => (a i).val) j * cellHat (1/K₁) j.val x) *
      ∏ i, cellHat (1/(K i : ℝ)) (a i).val (z i)

theorem arrayCellDetail_on_cell {n K₁ : ℕ} (K : Fin n → ℕ)
    (coeff : (Fin n → ℕ) → Fin K₁ → ℝ) (a : ∀ i, Fin (K i)) (x : ℝ) (z : Vec n)
    (ha : inOuterCell (fun i => 1/(K i : ℝ)) (fun i => (a i).val) z) :
    arrayCellDetail K coeff x z =
      (∑ j, coeff (fun i => (a i).val) j * cellHat (1/K₁) j.val x) *
      ∏ i, cellHat (1/(K i : ℝ)) (a i).val (z i) := by
  classical
  unfold arrayCellDetail
  apply Finset.sum_eq_single a
  · intro b _ hb
    obtain ⟨i,hi⟩ : ∃ i, (b i).val ≠ (a i).val := by
      by_contra! hn
      exact hb (funext fun i => Fin.ext (hn i))
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (cellHat_off_cell (by positivity) hi (ha i)), mul_zero]
  · simp

theorem weightedCrossDetail {n : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    ∃ (C W : ℕ) (G E : ℝ), 0 ≤ G ∧ 0 ≤ E ∧
      ∀ {K₁ : ℕ} (K : Fin n → ℕ) (hK₁ : 0 < K₁) (hK : ∀ i, 0 < K i)
        {B : ℝ}, 0 < B → B ≤ F →
        (∀ i : Fin (n+1),
          (K₁ : ℝ) * (∏ j, (K j : ℝ)) * (B / crossMesh K₁ K i)^2 ≤ F^2) →
        (∀ i : Fin n, B ≤ F * (Real.sqrt (1/(K i : ℝ)) * (1/(K i : ℝ)))) →
        ∀ (coeff : (Fin n → ℕ) → Fin K₁ → ℝ), (∀ a j, |coeff a j| ≤ B) →
        ∀ m : ℕ, ∃ N : Network (1+n) 1,
          0 < N.depth ∧ N.depth ≤ C * (K₁ * (∏ j, K j) + (m+1)) ∧
          N.width ≤ W ∧ (N.ssnp : ℝ) ≤ G ∧
          ∀ (x : ℝ) (z : Vec n), x ∈ Icc 0 1 → (∀ i, z i ∈ Icc 0 1) →
            |N.scalar (Fin.append ![x] z) - arrayCellDetail K coeff x z| ≤ E*B*mesh (m+1)^2 ∧
            |N.scalar (Fin.append ![x] z)| ≤ 2*B := by
  let k := Nat.clog 2 (n+1)
  let W := max (4+2*n) (5+n)
  let W' := (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k)
  let E₀ := max (((n:ℝ)+2)*(F^2)) ((n:ℝ)/2)
  let Γ := (3*Real.sqrt (2*Real.exp 1))^k *
    (Real.sqrt (n+1) * ((Real.sqrt 2)^(n+1) * Real.exp E₀))
  let G := 2*Real.exp ((2:ℝ)^n * (Γ*(1+(n:ℝ)*(2*F))))
  let E := 2*(2^k-1 : ℝ)
  have hE : 0 ≤ E := by
    have he : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    dsimp only [E]
    linarith
  refine ⟨2^n*(5+2*n+k), max 2 (2*W'), G, E, by positivity, hE, ?_⟩
  intro K₁ K hK₁ hK B hB _ hEnergy hGeom coeff hcoeff m
  let δ : ℝ := 1/K₁
  let h (i : Fin n) := 1/(K i : ℝ)
  let R : ℝ := B⁻¹ + ∑ i, 2 / (Real.sqrt (h i) * h i)
  let c (a : Fin n → ℕ) (j : Fin K₁) := 2/δ * coeff a j
  have hh (i : Fin n) : 0 < h i := one_div_pos.mpr (by exact_mod_cast hK i)
  have hδ : 0 < δ := one_div_pos.mpr (by exact_mod_cast hK₁)
  have hpos (i : Fin n) : 0 ≤ 2 / (Real.sqrt (h i) * h i) :=
    div_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (hh i).le)
  have hR : 0 ≤ R := add_nonneg (inv_nonneg.mpr hB.le) (Finset.sum_nonneg fun i _ => hpos i)
  have hv (i : Fin (n+1)) : |cellSignalNormalization h B i| ≤ R := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change |B⁻¹| ≤ R
      rw [abs_of_nonneg (inv_nonneg.mpr hB.le)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hpos i)
    · change |2/(Real.sqrt (h j)*h j)| ≤ R
      rw [abs_of_nonneg (hpos j)]
      exact (Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ j)).trans
        (le_add_of_nonneg_left (inv_nonneg.mpr hB.le))
  have hc (a : Fin n → ℕ) (j : Fin K₁) : |c a j| * (δ/2) ≤ B := by
    dsimp only [c]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2/δ)]
    rw [show 2/δ * |coeff a j| * (δ/2) = |coeff a j| by field_simp [hδ.ne']]
    exact hcoeff a j
  have hRbudget : B * R ≤ 1 + (n:ℝ)*(2*F) := by
    dsimp only [R]
    rw [mul_add, mul_inv_cancel₀ hB.ne', Finset.mul_sum]
    apply add_le_add_right
    calc
      _ ≤ ∑ _ : Fin n, 2*F := by
        apply Finset.sum_le_sum
        intro j _
        have hp := mul_pos (Real.sqrt_pos.2 (hh j)) (hh j)
        rw [← mul_div_assoc]
        exact (div_le_iff₀ hp).mpr (by nlinarith [hGeom j])
      _ = _ := by simp [nsmul_eq_mul]
  obtain ⟨N, hNd, hNw, hNG, hNe⟩ := signedCrossDetail K hK hK₁ δ B hδ hB c hc m hR hv
    (hEnergy 0) (fun j => hEnergy j.succ)
  refine ⟨N, ?_, ?_, hNw, ?_, ?_⟩
  · rw [hNd]
    positivity
  · rw [hNd, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hL : 1 ≤ K₁ * ∏ j, K j := Nat.mul_pos hK₁ (Finset.prod_pos fun j _ => hK j)
    have hmain : (4+2*n)*(K₁*∏ j,K j) + k*(m+1)+1 ≤
        (4+2*n)*(K₁*∏ j,K j+(m+1)) + k*(K₁*∏ j,K j+(m+1)) + (K₁*∏ j,K j+(m+1)) := by
      exact Nat.add_le_add (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
        (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) (hL.trans (Nat.le_add_right _ _))
    exact hmain.trans_eq (by ring)
  · refine hNG.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hRbudget (by positivity : 0 ≤ Γ))
    apply le_of_eq
    dsimp [Γ, E₀, k]
    ring
  · intro x z hx hz
    obtain ⟨a, ha'⟩ := uniformOuterCell_exists K hK hz
    rw [arrayCellDetail_on_cell K coeff a x z ha']
    have hsum :
        (∑ j : Fin K₁, c (fun i => (a i).val) j * tent (((j.val : ℝ)+1/2)*δ) δ x) =
          ∑ j : Fin K₁, coeff (fun i => (a i).val) j * cellHat δ j.val x := by
      apply Finset.sum_congr rfl
      intro j _
      unfold c cellHat
      ring
    obtain ⟨he, hb⟩ := hNe a x z hx hz ha'
    rw [hsum] at he
    exact ⟨he.trans_eq (by dsimp [E,k]; ring), hb⟩


noncomputable def weightedEnvelope {n : ℕ} (K₁ : ℕ) (K : Fin n → ℕ) (F : ℝ) : ℝ :=
  F * (1/(K₁:ℝ)) / Real.sqrt ((K₁:ℝ) * ∏ i, (K i : ℝ))

theorem weightedEnvelope_bounds {n K₁ : ℕ} {K : Fin n → ℕ} {F : ℝ}
    (hK₁ : 0 < K₁) (hK : ∀ i, 0 < K i) (hKmin : ∀ i, K i ≤ K₁) (hF : 0 < F) :
    let B := weightedEnvelope K₁ K F
    0 < B ∧ B ≤ F ∧
    (∀ i : Fin (n+1), (K₁:ℝ) * (∏ j, (K j : ℝ)) *
      (B/crossMesh K₁ K i)^2 ≤ F^2) ∧
    (∀ i : Fin (n+1), B ≤ F * (Real.sqrt (crossMesh K₁ K i) * crossMesh K₁ K i)) := by
  let δ : ℝ := 1/K₁
  let Q : ℝ := ∏ i, (K i : ℝ)
  let P : ℝ := (K₁:ℝ) * Q
  let B := weightedEnvelope K₁ K F
  have hK' : (1:ℝ) ≤ K₁ := by exact_mod_cast hK₁
  have hQ : 1 ≤ Q := by
    have he := Finset.prod_le_prod (s := Finset.univ) (f := fun _ : Fin n => (1:ℝ))
      (g := fun j => (K j : ℝ)) (fun _ _ => zero_le_one) (fun j _ => by change (1:ℝ) ≤ K j; exact_mod_cast (show 1 ≤ K j from hK j))
    simpa [Q] using he
  have hP : 1 ≤ P := by nlinarith [mul_nonneg (sub_nonneg.mpr hK') (sub_nonneg.mpr hQ)]
  have hδ : 0 < δ := one_div_pos.mpr (zero_lt_one.trans_le hK')
  have hδ' : δ ≤ 1 := (div_le_one (zero_lt_one.trans_le hK')).mpr hK'
  have hδQ : P * δ = Q := by dsimp [P,δ]; field_simp
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 (zero_lt_one.trans_le hP)
  have hmesh (i : Fin (n+1)) : δ ≤ crossMesh K₁ K i := by
    refine Fin.cases le_rfl (fun j => ?_) i
    have hKj : (0:ℝ) < K j := by exact_mod_cast hK j
    exact one_div_le_one_div_of_le hKj (by exact_mod_cast hKmin j)
  have hB : 0 < B := div_pos (mul_pos hF hδ) hsP
  have hdiv : B/δ = F/(Real.sqrt P) := by
    change F*δ/Real.sqrt P/δ = _
    field_simp [hδ.ne', hsP.ne']
  have hE : P*(B/δ)^2 = F^2 := by
    rw [hdiv, div_pow, Real.sq_sqrt (zero_lt_one.trans_le hP).le]
    field_simp [(zero_lt_one.trans_le hP).ne']
  have hB₁ : B ≤ F := by
    change F*δ/Real.sqrt P ≤ F
    apply (div_le_iff₀ hsP).mpr
    have h₁ : 1 ≤ Real.sqrt P := by simpa using Real.sqrt_le_sqrt hP
    have h₁' := mul_le_mul_of_nonneg_left h₁ hF.le
    rw [mul_one] at h₁'
    exact (mul_le_of_le_one_right hF.le hδ').trans h₁'
  have hBδ : B ≤ F * (Real.sqrt δ * δ) := by
    have hPd : 1 ≤ P * δ := by rw [hδQ]; exact hQ
    have hS : 1 ≤ Real.sqrt P * Real.sqrt δ := by
      rw [← Real.sqrt_mul (zero_lt_one.trans_le hP).le]
      simpa using Real.sqrt_le_sqrt hPd
    apply (div_le_iff₀ hsP).mpr
    change F*δ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hS (mul_nonneg hF.le hδ.le)]
  refine ⟨hB, hB₁, ?_, ?_⟩
  · intro i
    rw [← hE]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hB.le (hδ.le.trans (hmesh i)))
      (div_le_div_of_nonneg_left hB.le hδ (hmesh i)) 2) (zero_lt_one.trans_le hP).le
  · intro i
    exact hBδ.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (Real.sqrt_le_sqrt (hmesh i)) (hmesh i) hδ.le (Real.sqrt_nonneg _)) hF.le)

end LipschitzApproximation
