import Analytic

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
namespace SGD

variable {A E : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ν : Measure A} [IsProbabilityMeasure ν]

def moment (ν : Measure A) (p : ℝ) (f : A → E) : ℝ :=
  ∫ z, ‖f z‖^p ∂ν

def lp (ν : Measure A) (p : ℝ) (f : A → E) : ℝ :=
  (moment ν p f)^(1/p)

def inLp (ν : Measure A) (p : ℝ) (f : A → E) : Prop :=
  MemLp f (ENNReal.ofReal p) ν

theorem moment_nonneg (p : ℝ) (f : A → E) : 0 ≤ moment ν p f :=
  integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) p

theorem lp_nonneg (p : ℝ) (f : A → E) : 0 ≤ lp ν p f :=
  Real.rpow_nonneg (moment_nonneg p f) _

theorem lp_pow {p : ℝ} (hp : 0 < p) (f : A → E) : (lp ν p f)^p = moment ν p f := by
  unfold lp
  rw [one_div, Real.rpow_inv_rpow (moment_nonneg p f) hp.ne']

theorem inLp_integrable_moment {p : ℝ} (hp : 0 < p) {f : A → E} (hf : inLp ν p f) :
    Integrable (fun z => ‖f z‖^p) ν := by
  simpa [ENNReal.toReal_ofReal hp.le] using hf.integrable_norm_rpow
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top

theorem inLp_integrable {p : ℝ} (hp : 1 ≤ p) {f : A → E} (hf : inLp ν p f) :
    Integrable f ν :=
  hf.integrable (by exact ENNReal.one_le_ofReal.mpr hp)

theorem lp_eq_eLpNorm {p : ℝ} (hp : 0 < p) {f : A → E}
    (hf : inLp ν p f) : lp ν p f = (eLpNorm f (ENNReal.ofReal p) ν).toReal := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le, ← ENNReal.toReal_rpow]
  unfold lp moment
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg _) p)
    (inLp_integrable_moment hp hf).aestronglyMeasurable]
  simp_rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

theorem lp_const {p : ℝ} (hp : 0 < p) (x : E) :
    lp ν p (fun _ => x) = ‖x‖ := by
  simp [lp, moment, one_div, Real.rpow_rpow_inv (norm_nonneg x) hp.ne']

theorem lp_smul {p : ℝ} (hp : 0 < p) {f : A → E} (hf : inLp ν p f) (c : ℝ) :
    lp ν p (fun z => c • f z) = |c| * lp ν p f := by
  change lp ν p (c • f) = _
  rw [lp_eq_eLpNorm hp (hf.const_smul c), lp_eq_eLpNorm hp hf]
  change (eLpNorm (c • f) (ENNReal.ofReal p) ν).toReal = _
  rw [eLpNorm_const_smul, ENNReal.toReal_mul]
  simp

theorem lp_add {p : ℝ} (hp : 1 ≤ p) {f g : A → E} (hf : inLp ν p f) (hg : inLp ν p g) :
    lp ν p (fun z => f z + g z) ≤ lp ν p f + lp ν p g := by
  have hp0 : 0 < p := by linarith
  change lp ν p (f + g) ≤ _
  rw [lp_eq_eLpNorm hp0 (hf.add hg), lp_eq_eLpNorm hp0 hf, lp_eq_eLpNorm hp0 hg,
    ← ENNReal.toReal_add hf.2.ne hg.2.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hg.2.ne⟩)
    (eLpNorm_add_le hf.1 hg.1 (ENNReal.one_le_ofReal.mpr hp))

theorem lp_norm {p : ℝ} (hp : 0 < p) (f : A → E) :
    lp ν p (fun z => ‖f z‖) = lp ν p f := by
  simp [lp, moment, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]

theorem lp_exponent_mono {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : A → E}
    (hf : inLp ν q f) : lp ν p f ≤ lp ν q f := by
  have hle : ENNReal.ofReal p ≤ ENNReal.ofReal q := ENNReal.ofReal_le_ofReal hpq
  rw [lp_eq_eLpNorm hp (hf.mono_exponent hle), lp_eq_eLpNorm (hp.trans_le hpq) hf]
  exact ENNReal.toReal_mono hf.2.ne (eLpNorm_le_eLpNorm_of_exponent_le hle hf.1)

theorem mean_norm_le_lp [CompleteSpace E] {p : ℝ} (hp : 1 ≤ p) {f : A → E}
    (hf : inLp ν p f) : ‖∫ z, f z ∂ν‖ ≤ lp ν p f := by
  calc
    _ ≤ ∫ z, ‖f z‖ ∂ν := norm_integral_le_integral_norm _
    _ = lp ν 1 f := by simp [lp, moment]
    _ ≤ _ := lp_exponent_mono zero_lt_one hp hf

theorem lp_le_iff_moment_le {p b : ℝ} (hp : 0 < p) (hb : 0 ≤ b) (f : A → E) :
    lp ν p f ≤ b ↔ moment ν p f ≤ b^p := by
  rw [← lp_pow hp f]
  exact (Real.rpow_le_rpow_iff (lp_nonneg _ _) hb hp).symm

end SGD
