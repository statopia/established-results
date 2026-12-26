import CrossDetailRates

open scoped BigOperators NNReal Matrix

namespace LipschitzApproximation

noncomputable def coefficientPart (negative : Bool) (a : ℝ) : ℝ≥0 :=
  ⟨relu (if negative then -a else a), le_max_right _ _⟩

@[simp] theorem coefficientPart_sub (a : ℝ) :
    (coefficientPart false a : ℝ) - (coefficientPart true a : ℝ) = a :=
  relu_sub_relu_neg a

theorem coefficientPart_le_abs (negative : Bool) (a : ℝ) :
    (coefficientPart negative a : ℝ) ≤ |a| := by
  cases negative
  · exact max_le (le_abs_self _) (abs_nonneg _)
  · exact max_le (neg_le_abs _) (abs_nonneg _)

theorem signedCrossDetail {n K₁ : ℕ} (K : Fin n → ℕ) (hK : ∀ i, 0 < K i)
    (hK₁ : 0 < K₁) (δ B : ℝ) (hδ : 0 < δ) (hB : 0 < B)
    (c : (Fin n → ℕ) → Fin K₁ → ℝ) (hc : ∀ a i, |c a i| * (δ/2) ≤ B)
    (m : ℕ) {R M : ℝ} (hR : 0 ≤ R)
    (hRv : ∀ j, |cellSignalNormalization (fun i => 1/(K i : ℝ)) B j| ≤ R)
    (hfirst : (K₁ : ℝ) * (∏ i, (K i : ℝ)) * (B/δ)^2 ≤ M)
    (hcoords : ∀ j, (K₁ : ℝ) * (∏ i, (K i : ℝ)) * (B/(1/(K j : ℝ)))^2 ≤ M) :
    let h (i : Fin n) := 1/(K i : ℝ)
    let W := max (4+2*n) (5+n)
    let k := Nat.clog 2 (n+1)
    let D := 2^n * ((4+2*n) * (K₁ * ∏ i, K i) + k*(m+1) + 1)
    let W' := (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k)
    let E := max (((n : ℝ)+2)*M) ((n:ℝ)/2)
    let G := B * (3*Real.sqrt (2*Real.exp 1))^k *
      (Real.sqrt (n+1) * R * ((Real.sqrt 2)^(n+1) * Real.exp E))
    ∃ N : Network (1+n) 1,
      N.depth = D ∧ N.width ≤ max 2 (2*W') ∧
      (N.ssnp : ℝ) ≤ 2 * Real.exp ((2:ℝ)^n * G) ∧
      ∀ (a : ∀ i, Fin (K i)) (x : ℝ) (z : Vec n), x ∈ Set.Icc 0 1 →
        (∀ i, z i ∈ Set.Icc 0 1) → inOuterCell h (fun i => (a i).val) z →
        |N.scalar (Fin.append ![x] z) -
          (∑ j, c (fun i => (a i).val) j * tent (((j.val : ℝ)+1/2)*δ) δ x) *
            ∏ i, cellHat (h i) (a i).val (z i)| ≤ 2*B * (2^k-1 : ℝ) * mesh (m+1)^2 ∧
        |N.scalar (Fin.append ![x] z)| ≤ 2*B := by
  let h (i : Fin n) := 1/(K i : ℝ)
  let as := outerRows K
  let W := max (4+2*n) (5+n)
  let k := Nat.clog 2 (n+1)
  let W' := (1+(1+n)) + max ((1+n)+(n+1)*W) (9*leafCount k)
  let E := max (((n : ℝ)+2)*M) ((n:ℝ)/2)
  let G := B * (3*Real.sqrt (2*Real.exp 1))^k *
    (Real.sqrt (n+1) * R * ((Real.sqrt 2)^(n+1) * Real.exp E))
  let G' : ℝ≥0 := ⟨Real.exp ((2:ℝ)^n * G), Real.exp_nonneg _⟩
  let D := 2^n * ((4+2*n) * (K₁ * ∏ i, K i) + k*(m+1) + 1)
  let p (s : Bool) (a : Fin n → ℕ) (i : Fin K₁) := coefficientPart s (c a i)
  have hp (s : Bool) (a : Fin n → ℕ) (i : Fin K₁) : (p s a i : ℝ) * (δ/2) ≤ B :=
    (mul_le_mul_of_nonneg_right (coefficientPart_le_abs s _) (by positivity)).trans (hc a i)
  choose A hA using fun s => crossDetailArray K hK δ B hδ.le hB (p s) (hp s) m hR hRv
  have hdepth (s : Bool) : (A s).depth ≤ D := by
    rw [(hA s).1]
    simp only [scannerRow_length]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_right (crossDetail_scan_depth K hK₁ hK) _) _)
  have hbudget (s : Bool) : (A s).ssnp ≤ G' := by
    apply NNReal.coe_le_coe.mp
    refine (hA s).2.2.1.trans (Real.exp_le_exp.mpr ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    apply max_le
    · exact (crossDetail_scan_energy K hK₁ hK hδ (p s) (hp s) hfirst hcoords).trans
        (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      have he (i : Fin n) : (K i : ℝ) * h i / 2 = 1/2 := by
        have hn : (K i : ℝ) ≠ 0 := by exact_mod_cast (hK i).ne'
        unfold h
        rw [mul_one_div_cancel hn]
      change (∑ i, (K i : ℝ) * h i / 2) ≤ (n : ℝ)/2
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith
  obtain ⟨N, hNd, hNw, hNg, hNe⟩ := sharedInputDifference (A false) (A true) G'
    (hdepth false) (hdepth true) (hbudget false) (hbudget true) B B
  refine ⟨N, hNd, hNw.trans (max_le_max_left _ (by
    rw [two_mul]
    exact Nat.add_le_add (hA false).2.1 (hA true).2.1)), hNg, ?_⟩
  intro a x z hx hz hcell
  let t := Fin.append ![x] z
  let pₓ (s : Bool) := (∑ j, (p s (fun i => (a i).val) j : ℝ) *
    tent (((j.val : ℝ)+1/2)*δ) δ x) * ∏ i, cellHat (h i) (a i).val (z i)
  let e : ℝ := B * (2^k-1) * mesh (m+1)^2
  have ha (s : Bool) : |(A s).scalar t - pₓ s| ≤ e ∧ |(A s).scalar t| ≤ B :=
    (hA s).2.2.2 a x z hx hz hcell
  have hpos (s : Bool) : 0 ≤ (A s).scalar t + B := by linarith [(abs_le.mp (ha s).2).1]
  have ht := hNe t (hpos false) (hpos true)
  have he : pₓ false - pₓ true =
      (∑ j, c (fun i => (a i).val) j * tent (((j.val : ℝ)+1/2)*δ) δ x) *
        ∏ i, cellHat (h i) (a i).val (z i) := by
    dsimp only [pₓ, p]
    rw [← sub_mul, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [← sub_mul, coefficientPart_sub]
  change |N.scalar t - _| ≤ _ ∧ |N.scalar t| ≤ _
  rw [ht, ← he, show (A false).scalar t - (A true).scalar t - (pₓ false - pₓ true) =
    ((A false).scalar t - pₓ false) - ((A true).scalar t - pₓ true) by ring]
  refine ⟨(abs_sub _ _).trans ((add_le_add (ha false).1 (ha true).1).trans_eq ?_),
    (abs_sub _ _).trans ((add_le_add (ha false).2 (ha true).2).trans_eq (two_mul _).symm)⟩
  unfold e k
  ring

end LipschitzApproximation
