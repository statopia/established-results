import RidgeFinite
import probe_resolvent
import probe_psd

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix
open Matrix

namespace RidgeRMT

noncomputable def ridgeK3 {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) : ℝ :=
  (p : ℝ)⁻¹ * (S0 * (sampleResolvent X lam) ^ 3).trace

lemma sampleResolvent_posDef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : (sampleResolvent X lam).PosDef := by
  have hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have hI : (lam • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hlam
  have hD : (sampleCovariance X + lam • (1 : Matrix (Fin p) (Fin p) ℝ)).PosDef :=
    Matrix.PosDef.posSemidef_add hC hI
  simpa [sampleResolvent] using hD.inv

lemma sampleResolvent_posSemidef {p n : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    {lam : ℝ} (hlam : 0 < lam) : (sampleResolvent X lam).PosSemidef :=
  (sampleResolvent_posDef X hlam).posSemidef

lemma hasDerivAt_ridgeK {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t => ridgeK S0 X t) (-(ridgeK2 S0 X lam)) lam := by
  have hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have h := hasDerivAt_trace_resolvent_real S0 (sampleCovariance X) hC hlam
  have hscaled := h.const_mul (p : ℝ)⁻¹
  simpa [ridgeK, ridgeK2, sampleResolvent, mul_neg, neg_mul, pow_two] using hscaled

lemma hasDerivAt_ridgeK2 {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t => ridgeK2 S0 X t) (-(2 * ridgeK3 S0 X lam)) lam := by
  have hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have h := hasDerivAt_trace_resolvent_sq_real S0 (sampleCovariance X) hC hlam
  have hscaled := h.const_mul (p : ℝ)⁻¹
  convert hscaled using 1
  · funext t
    simp [ridgeK2, sampleResolvent, pow_two]
  · simp [ridgeK3, sampleResolvent, pow_succ, Matrix.mul_assoc]
    ring

lemma hasDerivAt_ridgeRiskDesign {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (α2 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t => ridgeRiskDesign S0 X α2 t)
      (2 * (α2 * lam - (p : ℝ) / (n : ℝ)) * ridgeK2 S0 X lam -
        2 * lam * (lam * α2 - (p : ℝ) / (n : ℝ)) * ridgeK3 S0 X lam) lam := by
  let γp : ℝ := (p : ℝ) / (n : ℝ)
  let g : ℝ → ℝ := fun t => t * (t * α2 - γp)
  have hK1 := hasDerivAt_ridgeK S0 X hlam
  have hK2 := hasDerivAt_ridgeK2 S0 X hlam
  have hlin : HasDerivAt (fun t : ℝ => t * α2 - γp) α2 lam := by
    have h1 : HasDerivAt (fun t : ℝ => t * α2) α2 lam := by
      simpa using (hasDerivAt_id lam).mul_const α2
    simpa using h1.sub_const γp
  have hg : HasDerivAt g (2 * α2 * lam - γp) lam := by
    have hprod := (hasDerivAt_id lam).mul hlin
    have hfun : (id * fun t : ℝ => t * α2 - γp) = g := by
      funext t
      simp [g]
    rw [hfun] at hprod
    have hval : 1 * (lam * α2 - γp) + id lam * α2 = 2 * α2 * lam - γp := by
      simp
      ring
    rw [hval] at hprod
    exact hprod
  have hterm1 : HasDerivAt (fun t => γp * ridgeK S0 X t)
      (γp * (-(ridgeK2 S0 X lam))) lam := hK1.const_mul γp
  have hterm2 : HasDerivAt (fun t => g t * ridgeK2 S0 X t)
      ((2 * α2 * lam - γp) * ridgeK2 S0 X lam +
        g lam * (-(2 * ridgeK3 S0 X lam))) lam := hg.mul hK2
  have hrd := (hterm1.add hterm2).const_add 1
  have hfun : (fun x => 1 + ((fun t => γp * ridgeK S0 X t) +
      fun t => g t * ridgeK2 S0 X t) x) = (fun t => ridgeRiskDesign S0 X α2 t) := by
    funext t
    simp [ridgeRiskDesign, g, γp, add_assoc]
  rw [hfun] at hrd
  have hval : γp * (-(ridgeK2 S0 X lam)) +
      ((2 * α2 * lam - γp) * ridgeK2 S0 X lam + g lam * (-(2 * ridgeK3 S0 X lam))) =
      2 * (α2 * lam - (p : ℝ) / (n : ℝ)) * ridgeK2 S0 X lam -
        2 * lam * (lam * α2 - (p : ℝ) / (n : ℝ)) * ridgeK3 S0 X lam := by
    dsimp [g, γp]
    ring
  rw [hval] at hrd
  exact hrd

lemma ridgeK2_nonneg {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ ridgeK2 S0 X lam := by
  have hR := sampleResolvent_posSemidef X hlam
  have hR2 : ((sampleResolvent X lam) ^ 2).PosSemidef := hR.pow 2
  have htr : 0 ≤ (S0 * (sampleResolvent X lam * sampleResolvent X lam)).trace := by
    simpa [pow_two] using trace_mul_nonneg_test hS0 hR2
  unfold ridgeK2
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) htr

lemma ridgeK3_nonneg {p n : ℕ} (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ ridgeK3 S0 X lam := by
  have hR := sampleResolvent_posSemidef X hlam
  have hR3 : ((sampleResolvent X lam) ^ 3).PosSemidef := hR.pow 3
  have htr : 0 ≤ (S0 * (sampleResolvent X lam) ^ 3).trace :=
    trace_mul_nonneg_test hS0 hR3
  unfold ridgeK3
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p)) htr

lemma ridgeK2_le_bound {p n : ℕ}
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ridgeK2 S0 X lam ≤ (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2 := by
  have hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have h := trace_mul_resolvent_pow_le S0 (sampleCovariance X) hS0 hC hlam 2
  unfold ridgeK2
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  calc
    (p : ℝ)⁻¹ * (S0 * (sampleResolvent X lam * sampleResolvent X lam)).trace
        ≤ (p : ℝ)⁻¹ * (S0.trace * (lam⁻¹) ^ 2) := by
          exact mul_le_mul_of_nonneg_left (by simpa [sampleResolvent, pow_two] using h) hp0
    _ = (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2 := by ring

lemma ridgeK3_le_bound {p n : ℕ}
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ridgeK3 S0 X lam ≤ (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3 := by
  have hC : (sampleCovariance X).PosSemidef := sampleCovariance_posSemidef X
  have h := trace_mul_resolvent_pow_le S0 (sampleCovariance X) hS0 hC hlam 3
  unfold ridgeK3
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
  calc
    (p : ℝ)⁻¹ * (S0 * sampleResolvent X lam ^ 3).trace
        ≤ (p : ℝ)⁻¹ * (S0.trace * (lam⁻¹) ^ 3) := by
          exact mul_le_mul_of_nonneg_left (by simpa [sampleResolvent] using h) hp0
    _ = (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3 := by ring

lemma abs_deriv_ridgeRiskDesign_le {p n : ℕ} (hp : 0 < p)
    (S0 : Matrix (Fin p) (Fin p) ℝ) (hS0 : S0.PosSemidef)
    (X : Matrix (Fin n) (Fin p) ℝ) (α2 : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    |2 * (α2 * lam - (p : ℝ) / (n : ℝ)) * ridgeK2 S0 X lam -
        2 * lam * (lam * α2 - (p : ℝ) / (n : ℝ)) * ridgeK3 S0 X lam| ≤
      2 * |α2 * lam - (p : ℝ) / (n : ℝ)| * ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2) +
        2 * lam * |lam * α2 - (p : ℝ) / (n : ℝ)| *
          ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3) := by
  let γp : ℝ := (p : ℝ) / (n : ℝ)
  let B2 : ℝ := (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2
  let B3 : ℝ := (p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3
  have hK2n := ridgeK2_nonneg S0 hS0 X hlam
  have hK3n := ridgeK3_nonneg S0 hS0 X hlam
  have hK2b := ridgeK2_le_bound S0 hS0 X hlam
  have hK3b := ridgeK3_le_bound S0 hS0 X hlam
  have hB2n : 0 ≤ B2 := by
    have htr : 0 ≤ S0.trace := hS0.trace_nonneg
    have hinv : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    have hsq : 0 ≤ (lam⁻¹) ^ 2 := sq_nonneg _
    positivity
  have hB3n : 0 ≤ B3 := by
    have htr : 0 ≤ S0.trace := hS0.trace_nonneg
    have hinv : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p)
    have hcube : 0 ≤ (lam⁻¹) ^ 3 := by positivity
    positivity
  have h1 : |2 * (α2 * lam - γp) * ridgeK2 S0 X lam| ≤
      2 * |α2 * lam - γp| * B2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hfrac : |ridgeK2 S0 X lam| ≤ B2 := by
      rw [abs_of_nonneg hK2n]
      simpa [B2, γp] using hK2b
    have hcoef_nonneg : 0 ≤ 2 * |α2 * lam - γp| := by positivity
    exact mul_le_mul_of_nonneg_left hfrac hcoef_nonneg
  have h2 : |2 * lam * (lam * α2 - γp) * ridgeK3 S0 X lam| ≤
      2 * lam * |lam * α2 - γp| * B3 := by
    rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hlam.le]
    have hfrac : |ridgeK3 S0 X lam| ≤ B3 := by
      rw [abs_of_nonneg hK3n]
      simpa [B3, γp] using hK3b
    have hcoef_nonneg : 0 ≤ 2 * lam * |lam * α2 - γp| := by positivity
    exact mul_le_mul_of_nonneg_left hfrac hcoef_nonneg
  have htri := abs_sub
    (2 * (α2 * lam - γp) * ridgeK2 S0 X lam)
    (2 * lam * (lam * α2 - γp) * ridgeK3 S0 X lam)
  calc
    |2 * (α2 * lam - (p : ℝ) / (n : ℝ)) * ridgeK2 S0 X lam -
        2 * lam * (lam * α2 - (p : ℝ) / (n : ℝ)) * ridgeK3 S0 X lam|
        ≤ |2 * (α2 * lam - γp) * ridgeK2 S0 X lam| +
          |2 * lam * (lam * α2 - γp) * ridgeK3 S0 X lam| := by simpa [γp] using htri
    _ ≤ 2 * |α2 * lam - γp| * B2 + 2 * lam * |lam * α2 - γp| * B3 :=
          add_le_add h1 h2
    _ = 2 * |α2 * lam - γp| * ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 2) +
          2 * lam * |lam * α2 - γp| * ((p : ℝ)⁻¹ * S0.trace * (lam⁻¹) ^ 3) := by
          rfl

noncomputable def kappa (γ : ℝ) (v : ℝ → ℝ) (lam : ℝ) : ℝ :=
  γ⁻¹ * ((lam * v lam)⁻¹ - 1)

lemma hasDerivAt_kappa {γ : ℝ} {v : ℝ → ℝ} {v' lam : ℝ}
    (hγ : γ ≠ 0) (hlam : lam ≠ 0) (hv : v lam ≠ 0)
    (hderiv : HasDerivAt v (-v') lam) :
    HasDerivAt (kappa γ v) ((lam * v' - v lam) / (γ * (lam * v lam) ^ 2)) lam := by
  have hprod : HasDerivAt (fun t => t * v t) (1 * v lam + lam * (-v')) lam :=
    (hasDerivAt_id lam).mul hderiv
  have hprod' : HasDerivAt (fun t => t * v t) (v lam - lam * v') lam := by
    convert hprod using 1
    ring
  have hne : (fun t => t * v t) lam ≠ 0 := by
    simpa [mul_comm] using mul_ne_zero hlam hv
  have hinv := hprod'.inv hne
  have hsub := hinv.sub_const 1
  have hmul := hsub.const_mul γ⁻¹
  have hfun : (fun y => γ⁻¹ * ((fun t => t * v t)⁻¹ y - 1)) = kappa γ v := by
    funext t
    simp [kappa]
  rw [hfun] at hmul
  have hval : γ⁻¹ * (-(v lam - lam * v') / (lam * v lam) ^ 2) =
      (lam * v' - v lam) / (γ * (lam * v lam) ^ 2) := by
    field_simp [hγ, hlam, hv]
    ring
  rw [hval] at hmul
  exact hmul

lemma neg_kappa_deriv_value {γ v v' lam : ℝ} (hγ : γ ≠ 0) (hlam : lam ≠ 0) (hv : v ≠ 0) :
    -((lam * v' - v) / (γ * (lam * v) ^ 2)) = (v - lam * v') / (γ * (lam * v) ^ 2) := by
  field_simp [hγ, hlam, hv]
  ring

noncomputable def Rlambda (γ α2 v v' lam : ℝ) : ℝ :=
  (1 / (lam * v)) * (1 + (lam * α2 / γ - 1) * (1 - lam * v' / v))

lemma Rlambda_eq_kappa_route {γ α2 v v' lam : ℝ}
    (hγ : γ ≠ 0) (hlam : lam ≠ 0) (hv : v ≠ 0) :
    Rlambda γ α2 v v' lam =
      1 + γ * (γ⁻¹ * ((lam * v)⁻¹ - 1)) +
        (lam * α2 - γ) * lam * ((v - lam * v') / (γ * (lam * v) ^ 2)) := by
  unfold Rlambda
  field_simp [hγ, hlam, hv]
  ring

lemma one_add_gamma_kappa_eq {γ v lam : ℝ}
    (hγ : γ ≠ 0) (hlam : lam ≠ 0) (hv : v ≠ 0) :
    1 + γ * (γ⁻¹ * ((lam * v)⁻¹ - 1)) = 1 / (lam * v) := by
  field_simp [hγ, hlam, hv]
  ring

end RidgeRMT
