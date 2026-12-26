import probe_resolvent
import probe_psd
import probe_bilin
import probe_prob
import probe_conddist
import probe_risk

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace RidgeRMT

section RiskDefinitions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def ridgeK {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : ℝ :=
  (p : ℝ)⁻¹ * (S0 * sampleResolvent X lam).trace

noncomputable def ridgeK2 {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : ℝ :=
  (p : ℝ)⁻¹ * (S0 * (sampleResolvent X lam * sampleResolvent X lam)).trace

noncomputable def ridgeRiskDesign {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α2 : ℝ) (lam : ℝ) : ℝ :=
  let γp : ℝ := (p : ℝ) / (n : ℝ)
  1 + γp * ridgeK S0 X lam + lam * (lam * α2 - γp) * ridgeK2 S0 X lam

lemma sampleCovariance_posSemidef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    (sampleCovariance X).PosSemidef := by
  have hS : (Xᵀ * X).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self X
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  unfold sampleCovariance
  exact hS.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

lemma ridgeRiskDesign_eq_integral {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (S0 : Matrix (Fin p) (Fin p) ℝ)
    (hS0 : S0.PosSemidef) {lam α2 : ℝ} (hlam : 0 < lam)
    (w : Ω → Fin p → ℝ) (eps : Ω → Fin n → ℝ)
    (x : Ω → Fin p → ℝ) (eps0 : Ω → ℝ)
    (hw : Measurable w) (heps : Measurable eps)
    (hx : Measurable x) (heps0 : Measurable eps0)
    (hWeps : w ⟂ᵢ[μ] eps)
    (hWE_x : (fun ω => (w ω, eps ω)) ⟂ᵢ[μ] x)
    (hWEX_eps0 : (fun ω => ((w ω, eps ω), x ω)) ⟂ᵢ[μ] eps0)
    (hw_mean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (heps_mean : ∀ j, ∫ ω, eps ω j ∂μ = 0)
    (heps0_mean : ∫ ω, eps0 ω ∂μ = 0)
    (hw_cov_int : ∀ i k, Integrable (fun ω => w ω i * w ω k) μ)
    (heps_cov_int : ∀ j l, Integrable (fun ω => eps ω j * eps ω l) μ)
    (hx_cov_int : ∀ i k, Integrable (fun ω => x ω i * x ω k) μ)
    (heps0_sq_int : Integrable (fun ω => eps0 ω * eps0 ω) μ)
    (hw_cov : ∀ i k, ∫ ω, w ω i * w ω k ∂μ =
      if i = k then α2 / (p : ℝ) else 0)
    (heps_cov : ∀ j l, ∫ ω, eps ω j * eps ω l ∂μ =
      if j = l then 1 else 0)
    (hx_cov : ∀ i k, ∫ ω, x ω i * x ω k ∂μ = S0 i k)
    (heps0_sq : ∫ ω, eps0 ω * eps0 ω ∂μ = 1) :
    ∫ ω, (ridgeTestError X lam (w ω) (eps ω) (x ω) (eps0 ω)) ^ 2 ∂μ =
      ridgeRiskDesign S0 X α2 lam := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [integral_ridgeTestError_sq (μ := μ) hp hn X S0 hS0 hlam w eps x eps0
    hw heps hx heps0 hWeps hWE_x hWEX_eps0 hw_mean heps_mean heps0_mean
    hw_cov_int heps_cov_int hx_cov_int heps0_sq_int hw_cov heps_cov hx_cov heps0_sq]
  unfold ridgeRiskDesign ridgeK ridgeK2
  field_simp [hp0, hn0]

lemma integrable_ridgeTestError_sq {p n : ℕ} (hp : 0 < p) (hn : 0 < n)
    (X : Matrix (Fin n) (Fin p) ℝ) (S0 : Matrix (Fin p) (Fin p) ℝ)
    (hS0 : S0.PosSemidef) {lam α2 : ℝ} (hlam : 0 < lam)
    (w : Ω → Fin p → ℝ) (eps : Ω → Fin n → ℝ)
    (x : Ω → Fin p → ℝ) (eps0 : Ω → ℝ)
    (hw : Measurable w) (heps : Measurable eps)
    (hx : Measurable x) (heps0 : Measurable eps0)
    (hWeps : w ⟂ᵢ[μ] eps)
    (hWE_x : (fun ω => (w ω, eps ω)) ⟂ᵢ[μ] x)
    (hWEX_eps0 : (fun ω => ((w ω, eps ω), x ω)) ⟂ᵢ[μ] eps0)
    (hw_mean : ∀ i, ∫ ω, w ω i ∂μ = 0)
    (heps_mean : ∀ j, ∫ ω, eps ω j ∂μ = 0)
    (hw_cov_int : ∀ i k, Integrable (fun ω => w ω i * w ω k) μ)
    (heps_cov_int : ∀ j l, Integrable (fun ω => eps ω j * eps ω l) μ)
    (hx_cov_int : ∀ i k, Integrable (fun ω => x ω i * x ω k) μ)
    (heps0_sq_int : Integrable (fun ω => eps0 ω * eps0 ω) μ) :
    Integrable (fun ω =>
      (ridgeTestError X lam (w ω) (eps ω) (x ω) (eps0 ω)) ^ 2) μ := by
  classical
  let z : Ω → Fin p ⊕ Fin n → ℝ := fun ω => Sum.elim (w ω) (eps ω)
  let B : Matrix (Fin p) (Fin p ⊕ Fin n) ℝ := ridgeStack X lam
  let L : Ω → ℝ := fun ω => bilinVec B (x ω) (z ω)
  have hz_meas : Measurable z := by
    rw [measurable_pi_iff]
    intro q
    rcases q with i | j
    · simpa [z] using (measurable_pi_apply i).comp hw
    · simpa [z] using (measurable_pi_apply j).comp heps
  have hx_z : x ⟂ᵢ[μ] z := by
    let phi : (Fin p → ℝ) × (Fin n → ℝ) → (Fin p ⊕ Fin n → ℝ) :=
      fun u => Sum.elim u.1 u.2
    have hphi : Measurable phi := by
      rw [measurable_pi_iff]
      intro q
      rcases q with i | j
      · simpa [phi] using (measurable_pi_apply i).comp measurable_fst
      · simpa [phi] using (measurable_pi_apply j).comp measurable_snd
    have h := hWE_x.symm.comp measurable_id hphi
    simpa [z, phi, Function.comp_def] using h
  have hw_int : ∀ i, Integrable (fun ω => w ω i) μ := by
    intro i
    apply integrable_of_integrable_sq
    · exact ((measurable_pi_apply i).comp hw).aestronglyMeasurable
    · simpa using hw_cov_int i i
  have heps_int : ∀ j, Integrable (fun ω => eps ω j) μ := by
    intro j
    apply integrable_of_integrable_sq
    · exact ((measurable_pi_apply j).comp heps).aestronglyMeasurable
    · simpa using heps_cov_int j j
  have hcross_int : ∀ i j, Integrable (fun ω => w ω i * eps ω j) μ := by
    intro i j
    have hcomp : (fun ω => w ω i) ⟂ᵢ[μ] (fun ω => eps ω j) :=
      hWeps.comp (measurable_pi_apply i) (measurable_pi_apply j)
    exact hcomp.integrable_mul (hw_int i) (heps_int j)
  have hz_cov_int : ∀ q r,
      Integrable (fun ω => z ω q * z ω r) μ := by
    intro q r
    rcases q with i | j <;> rcases r with k | m
    · simpa [z] using hw_cov_int i k
    · simpa [z] using hcross_int i m
    · simp only [z, Sum.elim_inr, Sum.elim_inl]
      have hcomp : (fun ω => eps ω j) ⟂ᵢ[μ] (fun ω => w ω k) :=
        hWeps.symm.comp (measurable_pi_apply j) (measurable_pi_apply k)
      exact hcomp.integrable_mul (heps_int j) (hw_int k)
    · simpa [z] using heps_cov_int j m
  have hL2_int : Integrable (fun ω => (L ω) ^ 2) μ := by
    simpa [L, B] using
      (integrable_bilin_sq (μ := μ) B x z hx hz_meas hx_z hx_cov_int hz_cov_int)
  have hL_meas : Measurable L := by
    dsimp [L, bilinVec]
    fun_prop
  have hL_int : Integrable L μ :=
    integrable_of_integrable_sq hL_meas.aestronglyMeasurable
      (by simpa [pow_two] using hL2_int)
  have heps0_L_indep : eps0 ⟂ᵢ[μ] L := by
    let zfun : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin p → ℝ) →
        (Fin p ⊕ Fin n → ℝ) :=
      fun u => Sum.elim u.1.1 u.1.2
    have hzfun : Measurable zfun := by
      rw [measurable_pi_iff]
      intro q
      rcases q with i | j
      · simpa [zfun] using
          (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
      · simpa [zfun] using
          (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
    have hBilin : Measurable (fun v : (Fin p → ℝ) × (Fin p ⊕ Fin n → ℝ) =>
        bilinVec B v.1 v.2) := by
      dsimp [bilinVec]
      fun_prop
    have hpair : Measurable (fun u : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin p → ℝ) =>
        (u.2, zfun u)) := Measurable.prodMk measurable_snd hzfun
    let psi : ((Fin p → ℝ) × (Fin n → ℝ)) × (Fin p → ℝ) → ℝ :=
      fun u => bilinVec B u.2 (zfun u)
    have hpsi : Measurable psi := by
      have := hBilin.comp hpair
      simpa [psi, Function.comp_def] using this
    have h := hWEX_eps0.symm.comp measurable_id hpsi
    simpa [L, z, zfun, psi, Function.comp_def] using h
  have hcross_int2 : Integrable (fun ω => eps0 ω * L ω) μ :=
    heps0_L_indep.integrable_mul (by
      apply integrable_of_integrable_sq
      · exact heps0.aestronglyMeasurable
      · simpa using heps0_sq_int) hL_int
  have hsq : (fun ω => (ridgeTestError X lam (w ω) (eps ω) (x ω) (eps0 ω)) ^ 2) =
      fun ω => ((L ω) ^ 2 + (eps0 ω) ^ 2) - 2 * (eps0 ω * L ω) := by
    funext ω
    rw [ridgeTestError_eq_sub_bilin X hlam hn]
    simp only [L, z, B]
    ring
  rw [hsq]
  have heps0_sq_int' : Integrable (fun ω => (eps0 ω) ^ 2) μ := by
    simpa [pow_two] using heps0_sq_int
  exact (hL2_int.add heps0_sq_int').sub (hcross_int2.const_mul 2)

end RiskDefinitions

end RidgeRMT
