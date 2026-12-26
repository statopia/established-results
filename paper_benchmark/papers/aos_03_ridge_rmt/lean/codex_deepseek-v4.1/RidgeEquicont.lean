import RidgeAnalytic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Matrix Uniformity
open Matrix

namespace RidgeRMT

section TraceBounds

lemma trace_eq_sum_eigenvalues {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosSemidef) :
    S.trace = ∑ i, hS.1.eigenvalues i := by
  classical
  let U : Matrix (Fin p) (Fin p) ℝ := (hS.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)
  let d : Fin p → ℝ := hS.1.eigenvalues
  have hUstar : star (hS.1.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) = Uᵀ := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, U]
  have hU1 : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hU2 : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hS.1.eigenvectorUnitary
    simpa [U, hUstar] using h
  have hSrep : S = U * diagonal d * Uᵀ := by
    have := hS.1.spectral_theorem
    simpa [U, d, Unitary.conjStarAlgAut_apply, hUstar] using this
  have hcyc : (U * diagonal d * Uᵀ).trace = (diagonal d).trace := by
    calc
      (U * diagonal d * Uᵀ).trace = ((U * diagonal d) * Uᵀ).trace := rfl
      _ = (Uᵀ * (U * diagonal d)).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * U) * diagonal d).trace := by rw [← Matrix.mul_assoc]
      _ = (diagonal d).trace := by rw [hU2, Matrix.one_mul]
  have htrace : S.trace = (diagonal d).trace := by rw [hSrep, hcyc]
  have hdiag : (diagonal d).trace = ∑ i, d i := by simp [Matrix.trace, Matrix.diagonal]
  exact htrace.trans hdiag

lemma trace_le_of_eigenvalue_le {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosSemidef)
    {C : ℝ} (hC : ∀ i, hS.1.eigenvalues i ≤ C) :
    S.trace ≤ (p : ℝ) * C := by
  rw [trace_eq_sum_eigenvalues S hS]
  calc
    (∑ i, hS.1.eigenvalues i) ≤ ∑ _i : Fin p, C :=
      Finset.sum_le_sum (fun i _ => hC i)
    _ = (p : ℝ) * C := by simp

lemma trace_div_le_of_eigenvalue_le {p : ℕ} (hp : 0 < p)
    (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosSemidef)
    {C : ℝ} (hC : ∀ i, hS.1.eigenvalues i ≤ C) :
    (p : ℝ)⁻¹ * S.trace ≤ C := by
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have htr := trace_le_of_eigenvalue_le S hS hC
  have hpos : 0 < (p : ℝ)⁻¹ := inv_pos.mpr hp0
  calc
    (p : ℝ)⁻¹ * S.trace ≤ (p : ℝ)⁻¹ * ((p : ℝ) * C) :=
      mul_le_mul_of_nonneg_left htr hpos.le
    _ = C := by field_simp [hp0.ne']

lemma trace_div_nonneg {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosSemidef) :
    0 ≤ (p : ℝ)⁻¹ * S.trace := by
  have htr : 0 ≤ S.trace := hS.trace_nonneg
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) htr

end TraceBounds

section ResolventBounds

lemma ridgeK2_uniform_bound {p n : ℕ} (hp : 0 < p) (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {C lam : ℝ} (hC : ∀ i, hS0.1.eigenvalues i ≤ C)
    (hlam : 0 < lam) :
    ridgeK2 S0 X lam ≤ C * (lam⁻¹) ^ 2 := by
  have hb := ridgeK2_le_bound S0 hS0 X hlam
  have htr : (p : ℝ)⁻¹ * S0.trace ≤ C := trace_div_le_of_eigenvalue_le hp S0 hS0 hC
  have hsq : 0 ≤ (lam⁻¹) ^ 2 := sq_nonneg _
  calc
    ridgeK2 S0 X lam ≤ ((p : ℝ)⁻¹ * S0.trace) * (lam⁻¹) ^ 2 := hb
    _ ≤ C * (lam⁻¹) ^ 2 := mul_le_mul_of_nonneg_right htr hsq

lemma ridgeK3_uniform_bound {p n : ℕ} (hp : 0 < p) (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {C lam : ℝ} (hC : ∀ i, hS0.1.eigenvalues i ≤ C)
    (hlam : 0 < lam) :
    ridgeK3 S0 X lam ≤ C * (lam⁻¹) ^ 3 := by
  have hb := ridgeK3_le_bound S0 hS0 X hlam
  have htr : (p : ℝ)⁻¹ * S0.trace ≤ C := trace_div_le_of_eigenvalue_le hp S0 hS0 hC
  have hcube : 0 ≤ (lam⁻¹) ^ 3 := by positivity
  calc
    ridgeK3 S0 X lam ≤ ((p : ℝ)⁻¹ * S0.trace) * (lam⁻¹) ^ 3 := hb
    _ ≤ C * (lam⁻¹) ^ 3 := mul_le_mul_of_nonneg_right htr hcube

lemma deriv_ridgeK_eq {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (fun t => ridgeK S0 X t) lam = -ridgeK2 S0 X lam :=
  (hasDerivAt_ridgeK S0 X hlam).deriv

lemma deriv_ridgeK2_eq {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (fun t => ridgeK2 S0 X t) lam = -(2 * ridgeK3 S0 X lam) :=
  (hasDerivAt_ridgeK2 S0 X hlam).deriv

lemma deriv_deriv_ridgeK_eq {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (deriv (fun t => ridgeK S0 X t)) lam = 2 * ridgeK3 S0 X lam := by
  have hEv : (fun t => deriv (fun s => ridgeK S0 X s) t) =ᶠ[𝓝 lam]
      (fun t => -ridgeK2 S0 X t) := by
    have hpos : ∀ᶠ t : ℝ in 𝓝 lam, 0 < t := isOpen_Ioi.mem_nhds hlam
    filter_upwards [hpos] with t ht
    exact deriv_ridgeK_eq S0 X ht
  rw [hEv.deriv_eq]
  have hneg : HasDerivAt (fun t => -ridgeK2 S0 X t) (2 * ridgeK3 S0 X lam) lam := by
    have h := (hasDerivAt_ridgeK2 S0 X hlam).neg
    simpa [neg_neg, mul_comm] using h
  exact hneg.deriv

lemma ridgeK_lipschitz_on_Icc {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {δ M : ℝ} (hδ : 0 < δ) {x y : ℝ}
    (hx : x ∈ Set.Icc δ M) (hy : y ∈ Set.Icc δ M) :
    |ridgeK S0 X y - ridgeK S0 X x| ≤
      ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2) * |y - x| := by
  have hconv : Convex ℝ (Set.Icc δ M) := convex_Icc δ M
  have hdiff : ∀ t ∈ Set.Icc δ M, DifferentiableAt ℝ (fun t => ridgeK S0 X t) t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
    exact (hasDerivAt_ridgeK S0 X ht0).differentiableAt
  have hbound : ∀ t ∈ Set.Icc δ M, ‖deriv (fun t => ridgeK S0 X t) t‖ ≤
      (p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hδ ht.1
    rw [deriv_ridgeK_eq S0 X ht0, Real.norm_eq_abs, abs_neg, abs_of_nonneg (ridgeK2_nonneg S0 hS0 X ht0)]
    have hle := ridgeK2_le_bound S0 hS0 X ht0
    have hbasen : 0 ≤ (p : ℝ)⁻¹ * S0.trace := by
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) hS0.trace_nonneg
    have htinv : t⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ht.1
    have htsq : (t⁻¹) ^ 2 ≤ (δ⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.mpr ht0.le) htinv 2
    calc
      ridgeK2 S0 X t ≤ ((p : ℝ)⁻¹ * S0.trace) * (t⁻¹) ^ 2 := hle
      _ ≤ ((p : ℝ)⁻¹ * S0.trace) * (δ⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left htsq hbasen
  have h := hconv.norm_image_sub_le_of_norm_deriv_le hdiff hbound hx hy
  simpa [Real.norm_eq_abs] using h

lemma deriv_ridgeRiskDesign_eq {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α2 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    deriv (fun t => ridgeRiskDesign S0 X α2 t) lam =
      2 * (α2 * lam - (p : ℝ) / (n : ℝ)) * ridgeK2 S0 X lam -
        2 * lam * (lam * α2 - (p : ℝ) / (n : ℝ)) * ridgeK3 S0 X lam :=
  (hasDerivAt_ridgeRiskDesign S0 X α2 hlam).deriv

lemma abs_deriv_ridgeRiskDesign_le_interval {p n : ℕ} (hp : 0 < p)
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) (α2 : ℝ) {δ M : ℝ} (hδ : 0 < δ)
    {lam : ℝ} (hlamδ : δ ≤ lam) (hlamM : lam ≤ M) :
    |deriv (fun t => ridgeRiskDesign S0 X α2 t) lam| ≤
      2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) * ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2) +
        2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) *
          ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 3) := by
  have hlam : 0 < lam := lt_of_lt_of_le hδ hlamδ
  have hM : 0 ≤ M := le_trans hlam.le hlamM
  rw [deriv_ridgeRiskDesign_eq S0 X α2 hlam]
  have hbase := abs_deriv_ridgeRiskDesign_le (p := p) (n := n) hp
    S0 hS0 X α2 hlam
  have hbasen : 0 ≤ (p : ℝ)⁻¹ * S0.trace := by
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) hS0.trace_nonneg
  have htr_nonneg : 0 ≤ S0.trace := hS0.trace_nonneg
  have hB2n : 0 ≤ (p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2 := by positivity
  have hB3n : 0 ≤ (p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 3 := by positivity
  have hc1 : |α2 * lam - (p : ℝ) / (n : ℝ)| ≤ |α2| * M + |(p : ℝ) / (n : ℝ)| := by
    calc
      |α2 * lam - (p : ℝ) / (n : ℝ)| ≤ |α2 * lam| + |(p : ℝ) / (n : ℝ)| := abs_sub _ _
      _ = |α2| * |lam| + |(p : ℝ) / (n : ℝ)| := by rw [abs_mul]
      _ = |α2| * lam + |(p : ℝ) / (n : ℝ)| := by rw [abs_of_pos hlam]
      _ ≤ |α2| * M + |(p : ℝ) / (n : ℝ)| := by
        have := mul_le_mul_of_nonneg_left hlamM (abs_nonneg α2)
        linarith
  have hc2 : |lam * α2 - (p : ℝ) / (n : ℝ)| ≤ M * |α2| + |(p : ℝ) / (n : ℝ)| := by
    calc
      |lam * α2 - (p : ℝ) / (n : ℝ)| ≤ |lam * α2| + |(p : ℝ) / (n : ℝ)| := abs_sub _ _
      _ = |lam| * |α2| + |(p : ℝ) / (n : ℝ)| := by rw [abs_mul]
      _ = lam * |α2| + |(p : ℝ) / (n : ℝ)| := by rw [abs_of_pos hlam]
      _ ≤ M * |α2| + |(p : ℝ) / (n : ℝ)| := by
        have := mul_le_mul_of_nonneg_right hlamM (abs_nonneg α2)
        linarith
  have htsq : (lam⁻¹) ^ 2 ≤ (δ⁻¹) ^ 2 := by
    have hlam_inv : lam⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hlamδ
    exact pow_le_pow_left₀ (inv_nonneg.mpr hlam.le) hlam_inv 2
  have htcb : (lam⁻¹) ^ 3 ≤ (δ⁻¹) ^ 3 := by
    have hlam_inv : lam⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hlamδ
    exact pow_le_pow_left₀ (inv_nonneg.mpr hlam.le) hlam_inv 3
  have h1 : 2 * |α2 * lam - (p : ℝ) / (n : ℝ)| *
      ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2) ≤
      2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) *
        ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2) := by
    have hcoef : 0 ≤ 2 * |α2 * lam - (p : ℝ) / (n : ℝ)| := by positivity
    have hbase2 : (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2 ≤
        (p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2 := by
      have := mul_le_mul_of_nonneg_left htsq hbasen
      simpa [mul_assoc] using this
    have hterm : 2 * |α2 * lam - (p : ℝ) / (n : ℝ)| *
        ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2) ≤
        2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) *
          ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2) := by
      have h2a : 2 * |α2 * lam - (p : ℝ) / (n : ℝ)| *
          ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2) ≤
          2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) *
            ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2) := by
        exact mul_le_mul_of_nonneg_right (by linarith [hc1]) (by positivity)
      have h2b : 2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) *
          ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2) ≤
          2 * (|α2| * M + |(p : ℝ) / (n : ℝ)|) *
            ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hbase2 (by positivity)
      exact le_trans h2a h2b
    exact hterm
  have h2 : 2 * lam * |lam * α2 - (p : ℝ) / (n : ℝ)| *
      ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3) ≤
      2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) *
        ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 3) := by
    have hbase3 : (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3 ≤
        (p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 3 := by
      have := mul_le_mul_of_nonneg_left htcb hbasen
      simpa [mul_assoc] using this
    have hcoef2 : 2 * lam * |lam * α2 - (p : ℝ) / (n : ℝ)| ≤
        2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) := by
      have hlam0 : 0 ≤ lam := hlam.le
      have hcoef_nonneg : 0 ≤ 2 * lam := by positivity
      calc
        2 * lam * |lam * α2 - (p : ℝ) / (n : ℝ)|
            ≤ 2 * lam * (M * |α2| + |(p : ℝ) / (n : ℝ)|) :=
              mul_le_mul_of_nonneg_left hc2 hcoef_nonneg
        _ ≤ 2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) := by
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc
      2 * lam * |lam * α2 - (p : ℝ) / (n : ℝ)| *
          ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3)
          ≤ 2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) *
            ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3) :=
            mul_le_mul_of_nonneg_right hcoef2 (by positivity)
      _ ≤ 2 * M * (M * |α2| + |(p : ℝ) / (n : ℝ)|) *
            ((p : ℝ)⁻¹ * S0.trace * (δ⁻¹) ^ 3) :=
            mul_le_mul_of_nonneg_left hbase3 (by positivity)
  exact le_trans hbase (add_le_add h1 h2)

end ResolventBounds

section DerivativeLimits

lemma abs_slope_sub_deriv_le {f : ℝ → ℝ} {δ M L a b : ℝ}
    (ha : a ∈ Set.Ioo δ M) (hb : b ∈ Set.Ioo δ M) (hab : b ≠ a)
    (hdiff : ∀ t ∈ Set.Ioo δ M, DifferentiableAt ℝ f t)
    (hfdiff : ∀ t ∈ Set.Ioo δ M, DifferentiableAt ℝ (deriv f) t)
    (hbdd : ∀ t ∈ Set.Ioo δ M, ‖deriv (deriv f) t‖ ≤ L) :
    |slope f a b - deriv f a| ≤ L * |b - a| := by
  have hL : 0 ≤ L := by
    have h := hbdd a ha
    exact le_trans (norm_nonneg _) h
  have hdiffOn : DifferentiableOn ℝ f (Set.Ioo δ M) :=
    fun t ht => (hdiff t ht).differentiableWithinAt
  have hcont : ContinuousOn f (Set.Ioo δ M) := hdiffOn.continuousOn
  have hfder : ∀ t ∈ Set.Ioo δ M, HasDerivAt f (deriv f t) t :=
    fun t ht => (hdiff t ht).hasDerivAt
  -- MVT on the appropriate interval
  rcases lt_or_gt_of_ne hab.symm with hlt | hgt
  · have hsubset : Set.Icc a b ⊆ Set.Ioo δ M := by
      intro x hx
      exact ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (a := a) (b := b) f (deriv f) hlt
      (hcont.mono hsubset)
      (fun x hx => hfder x (hsubset (Set.Ioo_subset_Icc_self hx)))
    have hcM : c ∈ Set.Ioo δ M := hsubset (Set.Ioo_subset_Icc_self hc)
    have hsl : slope f a b = deriv f c := by
      have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
      rw [hcd]
      rw [div_eq_inv_mul]
      simp [slope]
    have hconv := (convex_Ioo δ M).norm_image_sub_le_of_norm_deriv_le hfdiff hbdd
      (Set.mem_Ioo.mpr ha) hcM
    rw [hsl]
    have hca : |c - a| ≤ |b - a| := by
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr hlt)]
      linarith [hc.2]
    calc
      |deriv f c - deriv f a| = ‖deriv f c - deriv f a‖ := by rw [Real.norm_eq_abs]
      _ ≤ L * ‖c - a‖ := hconv
      _ = L * |c - a| := by rw [Real.norm_eq_abs]
      _ ≤ L * |b - a| := mul_le_mul_of_nonneg_left hca hL
  · have hsubset : Set.Icc b a ⊆ Set.Ioo δ M := by
      intro x hx
      exact ⟨lt_of_lt_of_le hb.1 hx.1, lt_of_le_of_lt hx.2 ha.2⟩
    obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope (a := b) (b := a) f (deriv f) hgt
      (hcont.mono hsubset)
      (fun x hx => hfder x (hsubset (Set.Ioo_subset_Icc_self hx)))
    have hcM : c ∈ Set.Ioo δ M := hsubset (Set.Ioo_subset_Icc_self hc)
    have hsl : slope f a b = deriv f c := by
      have hne : a - b ≠ 0 := ne_of_gt (sub_pos.mpr hgt)
      have hne' : b - a ≠ 0 := by
        intro h
        apply hne
        linarith
      rw [hcd]
      simp only [slope, smul_eq_mul, vsub_eq_sub, div_eq_inv_mul]
      field_simp [hne, hne']
      ring
    have hconv := (convex_Ioo δ M).norm_image_sub_le_of_norm_deriv_le hfdiff hbdd
      (Set.mem_Ioo.mpr ha) hcM
    rw [hsl]
    have hca : |c - a| ≤ |b - a| := by
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr hgt)]
      linarith [hc.1]
    calc
      |deriv f c - deriv f a| = ‖deriv f c - deriv f a‖ := by rw [Real.norm_eq_abs]
      _ ≤ L * ‖c - a‖ := hconv
      _ = L * |c - a| := by rw [Real.norm_eq_abs]
      _ ≤ L * |b - a| := mul_le_mul_of_nonneg_left hca hL

lemma tendsto_slope_of_tendsto {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a b : ℝ}
    (ha : Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (hb : Tendsto (fun n => f n b) atTop (𝓝 (g b))) :
    Tendsto (fun n => slope (f n) a b) atTop (𝓝 (slope g a b)) := by
  have hsub : Tendsto (fun n => f n b - f n a) atTop (𝓝 (g b - g a)) := hb.sub ha
  have hdiv := hsub.div_const (b - a)
  have hfn : (fun n => slope (f n) a b) = fun n => (f n b - f n a) / (b - a) := by
    funext n
    simp [slope, div_eq_inv_mul]
  have hgn : slope g a b = (g b - g a) / (b - a) := by
    simp [slope, div_eq_inv_mul]
  rw [hfn, hgn]
  exact hdiv

lemma tendsto_deriv_of_tendsto_along {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {δ M L lam : ℝ} (hlam_mem : lam ∈ Set.Ioo δ M) (hL : 0 ≤ L)
    (hdiff : ∀ n t, t ∈ Set.Ioo δ M → DifferentiableAt ℝ (f n) t)
    (hfdiff : ∀ n t, t ∈ Set.Ioo δ M → DifferentiableAt ℝ (deriv (f n)) t)
    (hbdd : ∀ n t, t ∈ Set.Ioo δ M → ‖deriv (deriv (f n)) t‖ ≤ L)
    {u : ℕ → ℝ} (hu_mem : ∀ m, u m ∈ Set.Ioo δ M) (hu_tend : Tendsto u atTop (𝓝 lam))
    (hu_ne : ∀ m, u m ≠ lam)
    (hconv_lam : Tendsto (fun n => f n lam) atTop (𝓝 (g lam)))
    (hconv_u : ∀ m, Tendsto (fun n => f n (u m)) atTop (𝓝 (g (u m))))
    (hg : DifferentiableAt ℝ g lam) :
    Tendsto (fun n => deriv (f n) lam) atTop (𝓝 (deriv g lam)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hslope_g : Tendsto (fun m => slope g lam (u m)) atTop (𝓝 (deriv g lam)) := by
    have hu_within : Tendsto u atTop (𝓝[≠] lam) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hu_tend, Eventually.of_forall hu_ne⟩
    exact (hg.hasDerivAt).tendsto_slope.comp hu_within
  have hdist_u : Tendsto (fun m => |u m - lam|) atTop (𝓝 0) := by
    have h : Tendsto (fun m => u m - lam) atTop (𝓝 0) := by
      simpa using hu_tend.sub_const lam
    simpa using h.abs
  have hclose_slope := Metric.tendsto_atTop.mp hslope_g (ε / 3) hε3
  have hclose_u := Metric.tendsto_atTop.mp hdist_u (ε / (3 * (L + 1)))
    (by positivity)
  rcases hclose_slope with ⟨N1, hN1⟩
  rcases hclose_u with ⟨N2, hN2⟩
  let m := max N1 N2
  have hdist_g : dist (slope g lam (u m)) (deriv g lam) < ε / 3 :=
    hN1 m (le_max_left _ _)
  have hdist_g' : |slope g lam (u m) - deriv g lam| < ε / 3 := by
    simpa [Real.dist_eq] using hdist_g
  have hdist_um : |u m - lam| < ε / (3 * (L + 1)) := by
    have h := hN2 m (le_max_right N1 N2)
    simpa [Real.dist_eq, abs_of_nonneg (abs_nonneg (u m - lam))] using h
  have hLum : L * |u m - lam| < ε / 3 := by
    have h1 : L * |u m - lam| ≤ (L + 1) * |u m - lam| := by
      nlinarith [abs_nonneg (u m - lam)]
    have h2 : (L + 1) * |u m - lam| < (L + 1) * (ε / (3 * (L + 1))) :=
      mul_lt_mul_of_pos_left hdist_um (by linarith)
    have h3 : (L + 1) * (ε / (3 * (L + 1))) = ε / 3 := by
      field_simp
    linarith
  have hsec_app : Tendsto (fun n => slope (f n) lam (u m)) atTop
      (𝓝 (slope g lam (u m))) :=
    tendsto_slope_of_tendsto hconv_lam (hconv_u m)
  have hsec_close := Metric.tendsto_atTop.mp hsec_app (ε / 3) hε3
  rcases hsec_close with ⟨N3, hN3⟩
  refine ⟨N3, fun n hn => ?_⟩
  have hsec_n : |slope (f n) lam (u m) - slope g lam (u m)| < ε / 3 := by
    have h := hN3 n hn
    simpa [Real.dist_eq] using h
  have hbound_sec : |slope (f n) lam (u m) - deriv (f n) lam| ≤ L * |u m - lam| :=
    abs_slope_sub_deriv_le hlam_mem (hu_mem m) (hu_ne m) (hdiff n) (hfdiff n) (hbdd n)
  have hbound_sec' : |deriv (f n) lam - slope (f n) lam (u m)| ≤ L * |u m - lam| := by
    simpa [abs_sub_comm] using hbound_sec
  have htri : |deriv (f n) lam - deriv g lam| ≤
      |deriv (f n) lam - slope (f n) lam (u m)| +
        |slope (f n) lam (u m) - slope g lam (u m)| +
          |slope g lam (u m) - deriv g lam| := by
    calc
      |deriv (f n) lam - deriv g lam|
          = |(deriv (f n) lam - slope (f n) lam (u m)) +
              (slope (f n) lam (u m) - slope g lam (u m)) +
                (slope g lam (u m) - deriv g lam)| := by ring_nf
      _ ≤ |(deriv (f n) lam - slope (f n) lam (u m)) +
              (slope (f n) lam (u m) - slope g lam (u m))| +
            |slope g lam (u m) - deriv g lam| := abs_add_le _ _
      _ ≤ |deriv (f n) lam - slope (f n) lam (u m)| +
            |slope (f n) lam (u m) - slope g lam (u m)| +
              |slope g lam (u m) - deriv g lam| := by
            linarith [abs_add_le (deriv (f n) lam - slope (f n) lam (u m))
              (slope (f n) lam (u m) - slope g lam (u m))]
  have hlt : |deriv (f n) lam - deriv g lam| < ε := by
    linarith [hbound_sec', hsec_n, hdist_g', hLum]
  simpa [Real.dist_eq] using hlt

end DerivativeLimits

section Equicontinuity

lemma equicontinuousOn_of_lipschitzOn {ι : Type*} {F : ι → ℝ → ℝ} {I : Set ℝ} {L : ℝ}
    (hL : 0 ≤ L)
    (hlip : ∀ i x y, x ∈ I → y ∈ I → |F i x - F i y| ≤ L * |x - y|) :
    EquicontinuousOn F I := by
  intro x₀ hx₀
  rw [EquicontinuousWithinAt]
  intro U hU
  rcases Metric.mem_uniformity_dist.mp hU with ⟨ε, hε, hεU⟩
  let δ : ℝ := ε / (L + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hball : Set.Ioo (x₀ - δ) (x₀ + δ) ∈ 𝓝 x₀ :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hwithin : ∀ᶠ x in 𝓝[I] x₀, x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) :=
    nhdsWithin_le_nhds hball
  have hI : ∀ᶠ x in 𝓝[I] x₀, x ∈ I := self_mem_nhdsWithin
  filter_upwards [hwithin, hI] with x hx hxI
  intro i
  have hxdist : |x - x₀| < δ := by
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  have hbound : |F i x - F i x₀| ≤ L * |x - x₀| := hlip i x x₀ hxI hx₀
  have hlt : L * |x - x₀| < ε := by
    have hle : L * |x - x₀| ≤ L * δ := mul_le_mul_of_nonneg_left hxdist.le hL
    have hδlt : L * δ < ε := by
      dsimp [δ]
      have hratio : L / (L + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      calc
        L * (ε / (L + 1)) = (L / (L + 1)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right hratio hε
        _ = ε := one_mul ε
    exact lt_of_le_of_lt hle hδlt
  have habs : |F i x₀ - F i x| < ε := by
    rw [abs_sub_comm]
    exact lt_of_le_of_lt hbound hlt
  exact hεU (by simpa [Real.dist_eq] using habs)

lemma equicontinuousOn_tendsto_sub {F : ℕ → ℝ → ℝ} {I : Set ℝ}
    (hequi : EquicontinuousOn F I) {u : ℕ → ℝ} {y : ℝ}
    (hy : y ∈ I) (hu_mem : ∀ n, u n ∈ I) (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => F n (u n) - F n y) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hU : {p : ℝ × ℝ | dist p.1 p.2 < ε} ∈ 𝓤 ℝ := Metric.dist_mem_uniformity hε
  have hev : ∀ᶠ x in 𝓝[I] y, ∀ n, (F n y, F n x) ∈
      {p : ℝ × ℝ | dist p.1 p.2 < ε} := hequi y hy _ hU
  have hu_within : Tendsto u atTop (𝓝[I] y) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
      (Eventually.of_forall hu_mem)
  have hpre := hu_within.eventually hev
  rw [Filter.eventually_atTop] at hpre
  rcases hpre with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hdist : |F n y - F n (u n)| < ε := by
    have := (hN n hn) n
    simpa [Real.dist_eq] using this
  simpa [Real.dist_eq, abs_sub_comm] using hdist

lemma limit_of_minimizers_is_minimizer {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ}
    {y : ℝ} {u : ℕ → ℝ}
    (_hcont : ContinuousOn f I)
    (hequi : EquicontinuousOn F I)
    (hconv : ∀ x ∈ I, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hy : y ∈ I) (hu_mem : ∀ n, u n ∈ I) (hu : Tendsto u atTop (𝓝 y))
    (hmin : ∀ n x, x ∈ I → F n (u n) ≤ F n x) :
    ∀ x ∈ I, f y ≤ f x := by
  intro x hx
  have hsub := equicontinuousOn_tendsto_sub hequi hy hu_mem hu
  have hylim : Tendsto (fun n => F n y) atTop (𝓝 (f y)) := hconv y hy
  have hseqi : Tendsto (fun n => F n (u n)) atTop (𝓝 (f y)) := by
    have := hsub.add hylim
    simpa [sub_add_cancel] using this
  have hxlim : Tendsto (fun n => F n x) atTop (𝓝 (f x)) := hconv x hx
  exact le_of_tendsto_of_tendsto hseqi hxlim (Eventually.of_forall (fun n => hmin n x hx))

end Equicontinuity

end RidgeRMT
