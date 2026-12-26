import RidgeMeasurable
import probe_bound
import probe_conddist

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace RidgeRMT

lemma bilinVec_ridgeStack_eq {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (x w : Fin p → ℝ) (eps : Fin n → ℝ) :
    bilinVec (ridgeStack X lam) x (Sum.elim w eps) =
      x ⬝ᵥ (ridgeA X lam *ᵥ w + ridgeB X lam *ᵥ eps) := by
  simp only [bilinVec, dotProduct, Matrix.mulVec, RidgeRMT.ridgeA, RidgeRMT.ridgeB,
    RidgeRMT.ridgeStack, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  simp only [Fintype.sum_sum_type, Finset.mul_sum, Finset.sum_add_distrib]
  rfl

lemma integrable_sqNorm_mul_sqNorm {Ω ι κ : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] [Fintype κ]
    (x : Ω → ι → ℝ) (z : Ω → κ → ℝ)
    (hx : Measurable x) (hz : Measurable z) (hxz : x ⟂ᵢ[μ] z)
    (hx2 : ∀ i, Integrable (fun ω => (x ω i) ^ 2) μ)
    (hz2 : ∀ j, Integrable (fun ω => (z ω j) ^ 2) μ) :
    Integrable (fun ω => (∑ i, (x ω i) ^ 2) * (∑ j, (z ω j) ^ 2)) μ := by
  classical
  let fx : (ι → ℝ) → ℝ := fun v => ∑ i, (v i) ^ 2
  let fz : (κ → ℝ) → ℝ := fun v => ∑ j, (v j) ^ 2
  have hfx : Measurable fx := by
    dsimp [fx]
    fun_prop
  have hfz : Measurable fz := by
    dsimp [fz]
    fun_prop
  have hfx_int : Integrable (fun ω => fx (x ω)) μ := by
    have h := integrable_finset_sum (s := (Finset.univ : Finset ι))
      (fun i _ => by simpa using hx2 i)
    simpa [fx, Function.comp_def] using h
  have hfz_int : Integrable (fun ω => fz (z ω)) μ := by
    have h := integrable_finset_sum (s := (Finset.univ : Finset κ))
      (fun j _ => by simpa using hz2 j)
    simpa [fz, Function.comp_def] using h
  have hind : (fun ω => fx (x ω)) ⟂ᵢ[μ] (fun ω => fz (z ω)) :=
    hxz.comp hfx hfz
  have hprod := hind.integrable_mul hfx_int hfz_int
  simpa [fx, fz, Function.comp_def] using hprod

structure RidgeAuxLaws {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ) (α2 : ℝ)
    (U : Ω → RidgeAux p n) : Prop where
  measurable_w : Measurable (fun ω => (U ω).1)
  measurable_eps : Measurable (fun ω => (U ω).2.1)
  measurable_x : Measurable (fun ω => (U ω).2.2.1)
  measurable_eps0 : Measurable (fun ω => (U ω).2.2.2)
  indep_w_eps : (fun ω => (U ω).1) ⟂ᵢ[μ] (fun ω => (U ω).2.1)
  indep_we_x : (fun ω => ((U ω).1, (U ω).2.1)) ⟂ᵢ[μ] (fun ω => (U ω).2.2.1)
  indep_wex_eps0 :
    (fun ω => (((U ω).1, (U ω).2.1), (U ω).2.2.1)) ⟂ᵢ[μ] (fun ω => (U ω).2.2.2)
  mean_w : ∀ i, ∫ ω, (U ω).1 i ∂μ = 0
  mean_eps : ∀ j, ∫ ω, (U ω).2.1 j ∂μ = 0
  mean_eps0 : ∫ ω, (U ω).2.2.2 ∂μ = 0
  cov_w_int : ∀ i k, Integrable (fun ω => (U ω).1 i * (U ω).1 k) μ
  cov_eps_int : ∀ j l, Integrable (fun ω => (U ω).2.1 j * (U ω).2.1 l) μ
  cov_x_int : ∀ i k, Integrable (fun ω => (U ω).2.2.1 i * (U ω).2.2.1 k) μ
  eps0_sq_int : Integrable (fun ω => (U ω).2.2.2 * (U ω).2.2.2) μ
  cov_w : ∀ i k, ∫ ω, (U ω).1 i * (U ω).1 k ∂μ =
    if i = k then α2 / (p : ℝ) else 0
  cov_eps : ∀ j l, ∫ ω, (U ω).2.1 j * (U ω).2.1 l ∂μ =
    if j = l then 1 else 0
  cov_x : ∀ i k, ∫ ω, (U ω).2.2.1 i * (U ω).2.2.1 k ∂μ = S0 i k
  eps0_sq : ∫ ω, (U ω).2.2.2 * (U ω).2.2.2 ∂μ = 1

lemma measurable_of_ridgeAuxLaws {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} {S0 : Matrix (Fin p) (Fin p) ℝ} {α2 : ℝ}
    {U : Ω → RidgeAux p n} (h : RidgeAuxLaws μ S0 α2 U) : Measurable U := by
  exact h.measurable_w.prodMk (h.measurable_eps.prodMk
    (h.measurable_x.prodMk h.measurable_eps0))

lemma integrable_ridgeErrorSq_design {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p n : ℕ} (hn : 0 < n) {lam : ℝ}
    (hlam : 0 < lam) (D : Ω → Fin n → Fin p → ℝ) (U : Ω → RidgeAux p n)
    (hD : Measurable D)
    (hw : Measurable (fun ω => (U ω).1))
    (heps : Measurable (fun ω => (U ω).2.1))
    (hx : Measurable (fun ω => (U ω).2.2.1))
    (heps0 : Measurable (fun ω => (U ω).2.2.2))
    (hx_we : (fun ω => (U ω).2.2.1) ⟂ᵢ[μ]
      (fun ω => ((U ω).1, (U ω).2.1)))
    (hw2 : ∀ i, Integrable (fun ω => ((U ω).1 i) ^ 2) μ)
    (heps2 : ∀ j, Integrable (fun ω => ((U ω).2.1 j) ^ 2) μ)
    (hx2 : ∀ i, Integrable (fun ω => ((U ω).2.2.1 i) ^ 2) μ)
    (heps02 : Integrable (fun ω => ((U ω).2.2.2) ^ 2) μ) :
    Integrable (fun ω => ridgeErrorSqOfAux (p := p) (n := n) lam (D ω, U ω)) μ := by
  classical
  let w : Ω → Fin p → ℝ := fun ω => (U ω).1
  let eps : Ω → Fin n → ℝ := fun ω => (U ω).2.1
  let x : Ω → Fin p → ℝ := fun ω => (U ω).2.2.1
  let eps0 : Ω → ℝ := fun ω => (U ω).2.2.2
  let z : Ω → Fin p ⊕ Fin n → ℝ := fun ω => Sum.elim (w ω) (eps ω)
  let sx : Ω → ℝ := fun ω => ∑ i, (x ω i) ^ 2
  let sz : Ω → ℝ := fun ω => ∑ q, (z ω q) ^ 2
  let L : Ω → ℝ := fun ω =>
    (x ω) ⬝ᵥ (ridgeA (Matrix.of (D ω)) lam *ᵥ w ω +
      ridgeB (Matrix.of (D ω)) lam *ᵥ eps ω)
  let c : ℝ := lam * (n : ℝ)
  have hc : 0 < c := mul_pos hlam (Nat.cast_pos.mpr hn)
  have hU : Measurable U := hw.prodMk (heps.prodMk (hx.prodMk heps0))
  have hpair : Measurable (fun ω => (D ω, U ω)) := hD.prodMk hU
  have hphi : Measurable (fun u : (Fin p → ℝ) × (Fin n → ℝ) =>
      Sum.elim u.1 u.2) := by
    refine measurable_pi_iff.mpr ?_
    intro q
    rcases q with i | j
    · simpa using (measurable_pi_apply i).comp measurable_fst
    · simpa using (measurable_pi_apply j).comp measurable_snd
  have hx_z : x ⟂ᵢ[μ] z := by
    have h := hx_we.comp measurable_id hphi
    simpa [x, z, w, eps, hphi, Function.comp_def] using h
  have hz_meas : Measurable z := by
    refine measurable_pi_iff.mpr ?_
    intro q
    rcases q with i | j
    · simpa [z, w] using (measurable_pi_apply i).comp hw
    · simpa [z, eps] using (measurable_pi_apply j).comp heps
  have hz2 : ∀ q, Integrable (fun ω => (z ω q) ^ 2) μ := by
    intro q
    rcases q with i | j
    · simpa [z, w] using hw2 i
    · simpa [z, eps] using heps2 j
  have hprod_int : Integrable (fun ω => sx ω * sz ω) μ := by
    simpa [sx, sz] using
      (integrable_sqNorm_mul_sqNorm (μ := μ) x z hx hz_meas hx_z hx2 hz2)
  have hL_bound : ∀ ω, (L ω) ^ 2 ≤
      (2 + 2 * c⁻¹) * (sx ω * sz ω) := by
    intro ω
    have hb := ridgeStack_quadratic_bound (Matrix.of (D ω)) hlam hn
      (x ω) (w ω) (eps ω)
    let sw : ℝ := ∑ i, (w ω i) ^ 2
    let se : ℝ := ∑ j, (eps ω j) ^ 2
    have hsz_eq : sz ω = sw + se := by
      simp [sz, z, Fintype.sum_sum_type, sw, se]
    have hsx_nonneg : 0 ≤ sx ω := Finset.sum_nonneg (fun i _ => sq_nonneg (x ω i))
    have hsw_nonneg : 0 ≤ sw := Finset.sum_nonneg (fun i _ => sq_nonneg (w ω i))
    have hse_nonneg : 0 ≤ se := Finset.sum_nonneg (fun j _ => sq_nonneg (eps ω j))
    have hcinv_nonneg : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
    have hL_eq : L ω = x ω ⬝ᵥ
        (ridgeA (Matrix.of (D ω)) lam *ᵥ w ω +
          ridgeB (Matrix.of (D ω)) lam *ᵥ eps ω) := rfl
    rw [hL_eq]
    have h1 : 2 * sx ω * sw ≤ 2 * sx ω * sz ω := by
      have hsw_le : sw ≤ sz ω := by linarith
      exact mul_le_mul_of_nonneg_left hsw_le (by positivity)
    have h2 : 2 * c⁻¹ * sx ω * se ≤ 2 * c⁻¹ * sx ω * sz ω := by
      have hse_le : se ≤ sz ω := by linarith
      exact mul_le_mul_of_nonneg_left hse_le (by positivity)
    calc
      (x ω ⬝ᵥ (ridgeA (Matrix.of (D ω)) lam *ᵥ w ω +
          ridgeB (Matrix.of (D ω)) lam *ᵥ eps ω)) ^ 2
          ≤ 2 * sx ω * sw + 2 * c⁻¹ * sx ω * se := by
            simpa [sx, sw, se, c, mul_assoc] using hb
      _ ≤ 2 * sx ω * sz ω + 2 * c⁻¹ * sx ω * sz ω := add_le_add h1 h2
      _ = (2 + 2 * c⁻¹) * (sx ω * sz ω) := by ring
  have hbound_int : Integrable (fun ω =>
      2 * (eps0 ω) ^ 2 + (4 + 4 * c⁻¹) * (sx ω * sz ω)) μ := by
    have heps02_int : Integrable (fun ω => 2 * (eps0 ω) ^ 2) μ := by
      simpa [pow_two] using heps02.const_mul 2
    have hprod_scaled : Integrable (fun ω => (4 + 4 * c⁻¹) * (sx ω * sz ω)) μ :=
      hprod_int.const_mul (4 + 4 * c⁻¹)
    exact heps02_int.add hprod_scaled
  have hf_meas : AEStronglyMeasurable
      (fun ω => ridgeErrorSqOfAux (p := p) (n := n) lam (D ω, U ω)) μ :=
    (stronglyMeasurable_ridgeErrorSqOfAux (p := p) (n := n) hn hlam).comp_measurable hpair |>.aestronglyMeasurable
  refine Integrable.mono' hbound_int hf_meas ?_
  filter_upwards with ω
  have htest_eq : ridgeErrorSqOfAux (p := p) (n := n) lam (D ω, U ω) =
      (eps0 ω - L ω) ^ 2 := by
    unfold ridgeErrorSqOfAux
    rw [ridgeTestError_eq_sub_bilin (Matrix.of (D ω)) hlam hn (w ω) (eps ω) (x ω) (eps0 ω)]
    have hbil := bilinVec_ridgeStack_eq (Matrix.of (D ω)) lam (x ω) (w ω) (eps ω)
    simpa [L, x, w, eps, eps0, z] using congrArg (fun t => (eps0 ω - t) ^ 2) hbil
  rw [htest_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hsq : (eps0 ω - L ω) ^ 2 ≤
      2 * (eps0 ω) ^ 2 + 2 * (L ω) ^ 2 := by
    nlinarith [sq_nonneg (eps0 ω + L ω)]
  nlinarith [hsq, hL_bound ω]

lemma condExp_ridgeRisk_eq_design {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    {α2 lam : ℝ} (hlam : 0 < lam)
    (D : Ω → Fin n → Fin p → ℝ) (U : Ω → RidgeAux p n)
    (hD : Measurable D) (hIndep : D ⟂ᵢ[μ] U)
    (haux : RidgeAuxLaws μ S0 α2 U) :
    μ[fun ω => ridgeErrorSqOfAux (p := p) (n := n) lam (D ω, U ω) |
        MeasurableSpace.comap D inferInstance] =ᵐ[μ]
      fun ω => ridgeRiskDesign S0 (Matrix.of (D ω)) α2 lam := by
  have hU : Measurable U := measurable_of_ridgeAuxLaws haux
  have hx_we : (fun ω => (U ω).2.2.1) ⟂ᵢ[μ]
      (fun ω => ((U ω).1, (U ω).2.1)) := haux.indep_we_x.symm
  have hint : Integrable (fun ω =>
      ridgeErrorSqOfAux (p := p) (n := n) lam (D ω, U ω)) μ :=
    integrable_ridgeErrorSq_design hn hlam D U hD haux.measurable_w haux.measurable_eps
      haux.measurable_x haux.measurable_eps0 hx_we
      (fun i => by simpa [pow_two] using haux.cov_w_int i i)
      (fun j => by simpa [pow_two] using haux.cov_eps_int j j)
      (fun i => by simpa [pow_two] using haux.cov_x_int i i)
      (by simpa [pow_two] using haux.eps0_sq_int)
  have hcond := ProbeCond.condExp_comp_indep_eq_integral D U hD hU hIndep
    (stronglyMeasurable_ridgeErrorSqOfAux (p := p) (n := n) hn hlam) hint
  filter_upwards [hcond] with ω hω
  rw [hω]
  exact ridgeRiskDesign_eq_integral (p := p) (n := n) hp hn (Matrix.of (D ω)) S0 hS0 hlam
    (fun η => (U η).1) (fun η => (U η).2.1) (fun η => (U η).2.2.1) (fun η => (U η).2.2.2)
    haux.measurable_w haux.measurable_eps haux.measurable_x haux.measurable_eps0
    haux.indep_w_eps haux.indep_we_x haux.indep_wex_eps0
    haux.mean_w haux.mean_eps haux.mean_eps0 haux.cov_w_int haux.cov_eps_int
    haux.cov_x_int haux.eps0_sq_int haux.cov_w haux.cov_eps haux.cov_x haux.eps0_sq

end RidgeRMT
