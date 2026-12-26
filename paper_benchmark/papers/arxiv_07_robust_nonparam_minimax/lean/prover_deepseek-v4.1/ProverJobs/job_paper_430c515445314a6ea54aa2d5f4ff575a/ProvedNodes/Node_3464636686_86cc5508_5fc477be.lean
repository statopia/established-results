import Lean
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Vocabulary
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Base

namespace PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib

open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a.Statlib
noncomputable section

set_option autoImplicit false in
theorem normalized_loss_diff_variance_86cc5508 : ∀ (L : ℝ) (hL : 0 < L)
    (sigma : ℝ) (hsigma : 0 < sigma)
    (c : ℝ) (hc : (3 : ℝ) ≤ c / 2 - 1)
    (p : ℕ) (chi : Set (Fin p → ℝ))
    (μ : Measure (Covariate p chi)) (hmu : IsProbabilityMeasure μ)
    (F : Set (Func p chi))
    (hF : ∀ v ∈ F, Measurable v ∧ MemLp v 2 μ)
    (hBern : BernsteinMoment μ L F)
    (fstar : Func p chi) (hfstar : fstar ∈ F)
    (PxiX : Measure (ℝ × Covariate p chi))
    (hnoise : IsAdmissibleNoiseLaw μ sigma PxiX)
    (f : Func p chi) (hf : f ∈ F)
    (g : Func p chi) (hg : g ∈ F)
    (delta : ℝ) (hdelta : 0 < delta)
    (hg_dist : l2Dist μ g fstar ≤ delta)
    (hfg_dist : (c / 2 - 1) * delta ≤ l2Dist μ f g),
    let ν : Measure (Covariate p chi × ℝ) := cleanObservationLaw fstar PxiX
    let W : Covariate p chi × ℝ → ℝ := normalizedLossDiff μ f g
    let mW : ℝ := ∫ obs, W obs ∂ν
    0 < l2Dist μ f g ∧
    MemLp W 2 ν ∧
    Integrable W ν ∧
    mW = expectedNormalizedLossDiff μ fstar f g PxiX ∧
    (∫ obs, (W obs - mW) ^ 2 ∂ν) ≤ 4 * (L + sigma ^ 2) ∧
    Real.sqrt (∫ obs, (W obs - mW) ^ 2 ∂ν) ≤
      2 * Real.sqrt (L + sigma ^ 2) := by
  /- @proof-region region.target-node.session.338e5ec964712f3d begin -/
  intro L hL sigma hsigma c hc p chi μ hmu F hF hBern fstar hfstar PxiX hnoise
    f hf g hg delta hdelta hg_dist hfg_dist
  dsimp only
  have hfactor_pos : 0 < c / 2 - 1 := lt_of_lt_of_le (by norm_num) hc
  have hprod_pos : 0 < (c / 2 - 1) * delta := mul_pos hfactor_pos hdelta
  have hr_pos : 0 < l2Dist μ f g := lt_of_lt_of_le hprod_pos hfg_dist
  let r : ℝ := l2Dist μ f g
  let h : Func p chi := fun x => f x - g x
  let a : Func p chi := fun x => f x - fstar x
  let b : Func p chi := fun x => g x - fstar x
  let u : Func p chi := fun x => a x + b x
  let A : Func p chi := fun x => h x / r * u x
  have hr_eq : r = l2Dist μ f g := rfl
  have hf_meas : Measurable f := (hF f hf).1
  have hg_meas : Measurable g := (hF g hg).1
  have hfstar_meas : Measurable fstar := (hF fstar hfstar).1
  have hf_memLp : MemLp f 2 μ := (hF f hf).2
  have hg_memLp : MemLp g 2 μ := (hF g hg).2
  have hfstar_memLp : MemLp fstar 2 μ := (hF fstar hfstar).2
  have hh_memLp : MemLp h 2 μ := by
    dsimp [h]
    exact hf_memLp.sub hg_memLp
  have ha_memLp : MemLp a 2 μ := by
    dsimp [a]
    exact hf_memLp.sub hfstar_memLp
  have hb_memLp : MemLp b 2 μ := by
    dsimp [b]
    exact hg_memLp.sub hfstar_memLp
  have hu_memLp : MemLp u 2 μ := by
    dsimp [u]
    exact ha_memLp.add hb_memLp
  have hh_meas : Measurable h := by
    dsimp [h]
    exact hf_meas.sub hg_meas
  have ha_meas : Measurable a := by
    dsimp [a]
    exact hf_meas.sub hfstar_meas
  have hb_meas : Measurable b := by
    dsimp [b]
    exact hg_meas.sub hfstar_meas
  have hu_meas : Measurable u := by
    dsimp [u]
    exact ha_meas.add hb_meas
  have hbern4 : ∀ {v w : Func p chi}, v ∈ F → w ∈ F →
      ∫⁻ x, ENNReal.ofReal (|v x - w x| ^ 4) ∂μ ≤
        ENNReal.ofReal L *
          ∫⁻ x, ENNReal.ofReal ((v x - w x) ^ 2) ∂μ := by
    intro v w hv hw
    have hb := hBern 2 (by norm_num) v hv w hw
    simpa using hb
  have hnorm2_eq (d : Func p chi) (x : Covariate p chi) :
      ‖d x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((d x) ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    norm_num [Real.rpow_two, sq_abs]
  have hnorm4_eq (d : Func p chi) (x : Covariate p chi) :
      ‖d x‖ₑ ^ (4 : ℝ) = ENNReal.ofReal (|d x| ^ 4) := by
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    norm_num [Real.rpow_natCast]
  have hbern4_enorm : ∀ {v w : Func p chi}, v ∈ F → w ∈ F →
      ∫⁻ x, ‖v x - w x‖ₑ ^ (4 : ℝ) ∂μ ≤
        ENNReal.ofReal L * ∫⁻ x, ‖v x - w x‖ₑ ^ (2 : ℝ) ∂μ := by
    intro v w hv hw
    have hb := hbern4 hv hw
    have hfun4 : (fun x => ‖v x - w x‖ₑ ^ (4 : ℝ)) =
        fun x => ENNReal.ofReal (|v x - w x| ^ 4) := by
      funext x
      exact hnorm4_eq (fun y => v y - w y) x
    have hfun2 : (fun x => ‖v x - w x‖ₑ ^ (2 : ℝ)) =
        fun x => ENNReal.ofReal ((v x - w x) ^ 2) := by
      funext x
      exact hnorm2_eq (fun y => v y - w y) x
    rwa [hfun4, hfun2]
  have hbern4_eLpNorm' : ∀ {v w : Func p chi}, v ∈ F → w ∈ F →
      (eLpNorm' (v - w) (4 : ℝ) μ) ^ (4 : ℝ) ≤
        ENNReal.ofReal L * (eLpNorm' (v - w) (2 : ℝ) μ) ^ (2 : ℝ) := by
    intro v w hv hw
    have hb := hbern4_enorm hv hw
    have h4 := lintegral_rpow_enorm_eq_rpow_eLpNorm'
      (μ := μ) (f := fun x => v x - w x) (q := 4) (by norm_num)
    have h2 := lintegral_rpow_enorm_eq_rpow_eLpNorm'
      (μ := μ) (f := fun x => v x - w x) (q := 2) (by norm_num)
    rwa [h4, h2] at hb

  let I2 : Func p chi → ENNReal := fun d =>
    ∫⁻ x, ENNReal.ofReal ((d x) ^ 2) ∂μ
  let I4 : Func p chi → ENNReal := fun d =>
    ∫⁻ x, ENNReal.ofReal (|d x| ^ 4) ∂μ
  have hI2_lt_top : ∀ {d : Func p chi}, MemLp d 2 μ → I2 d < ⊤ := by
    intro d hd
    have hnormfin : ∫⁻ x, ‖d x‖ₑ ^ (2 : ℝ) ∂μ < ⊤ :=
      lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (μ := μ) (f := d) (p := (2 : ENNReal)) (by norm_num) (by norm_num)
        hd.eLpNorm_lt_top
    have heq : (∫⁻ x, ENNReal.ofReal ((d x) ^ 2) ∂μ) =
        ∫⁻ x, ‖d x‖ₑ ^ (2 : ℝ) ∂μ := by
      apply lintegral_congr
      intro x
      exact (hnorm2_eq d x).symm
    dsimp [I2]
    rwa [heq]
  have hI2h_toReal : (I2 h).toReal = r ^ 2 := by
    dsimp [I2, r, l2Dist, h]
    rw [Real.sq_sqrt]
    exact ENNReal.toReal_nonneg
  have hI2b_toReal : (I2 b).toReal = (l2Dist μ g fstar) ^ 2 := by
    dsimp [I2, b, l2Dist]
    rw [Real.sq_sqrt]
    exact ENNReal.toReal_nonneg
  have hI2h_lt_top : I2 h < ⊤ := hI2_lt_top hh_memLp
  have hI2h_eq : I2 h = ENNReal.ofReal (r ^ 2) := by
    rw [← ENNReal.ofReal_toReal hI2h_lt_top.ne, hI2h_toReal]
  have hdelta_le : delta ≤ r / 3 := by
    have h3delta : 3 * delta ≤ r := by
      calc 3 * delta ≤ (c / 2 - 1) * delta := mul_le_mul_of_nonneg_right hc hdelta.le
      _ ≤ r := hfg_dist
    nlinarith
  have hb_sq_le : (l2Dist μ g fstar) ^ 2 ≤ delta ^ 2 :=
    pow_le_pow_left₀ (by dsimp [l2Dist]; exact Real.sqrt_nonneg _) hg_dist 2
  have hI2b_toReal_le : (I2 b).toReal ≤ r ^ 2 / 9 := by
    rw [hI2b_toReal]
    calc (l2Dist μ g fstar) ^ 2 ≤ delta ^ 2 := hb_sq_le
    _ ≤ (r / 3) ^ 2 := pow_le_pow_left₀ hdelta.le hdelta_le 2
    _ = r ^ 2 / 9 := by ring
  have hI2b_lt_top : I2 b < ⊤ := hI2_lt_top hb_memLp
  have hI2b_le : I2 b ≤ ENNReal.ofReal (r ^ 2 / 9) := by
    rw [← ENNReal.ofReal_toReal hI2b_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal hI2b_toReal_le
  have ha_point (x : Covariate p chi) :
      (a x) ^ 2 ≤ (4 / 3 : ℝ) * (h x) ^ 2 + 4 * (b x) ^ 2 := by
    have hx : a x = h x + b x := by
      dsimp [a, h, b]
      ring
    rw [hx]
    nlinarith [sq_nonneg (h x - 3 * b x)]
  have hpw_a (x : Covariate p chi) :
      ENNReal.ofReal ((a x) ^ 2) ≤
        ENNReal.ofReal (4 / 3 : ℝ) * ENNReal.ofReal ((h x) ^ 2) +
        ENNReal.ofReal 4 * ENNReal.ofReal ((b x) ^ 2) := by
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 / 3 : ℝ)),
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)),
      ← ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_nonneg (by norm_num) (sq_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (ha_point x)
  have hmeas_h2 : Measurable (fun x => ENNReal.ofReal ((h x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by simpa [pow_two] using hh_meas.mul hh_meas)
  have hmeas_b2 : Measurable (fun x => ENNReal.ofReal ((b x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by simpa [pow_two] using hb_meas.mul hb_meas)
  have hI2a_le_sum : I2 a ≤
      ENNReal.ofReal (4 / 3 : ℝ) * I2 h + ENNReal.ofReal 4 * I2 b := by
    dsimp [I2]
    calc ∫⁻ x, ENNReal.ofReal ((a x) ^ 2) ∂μ
        ≤ ∫⁻ x, (ENNReal.ofReal (4 / 3 : ℝ) * ENNReal.ofReal ((h x) ^ 2) +
            ENNReal.ofReal 4 * ENNReal.ofReal ((b x) ^ 2)) ∂μ :=
          lintegral_mono hpw_a
      _ = ENNReal.ofReal (4 / 3 : ℝ) * ∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ∂μ +
            ENNReal.ofReal 4 * ∫⁻ x, ENNReal.ofReal ((b x) ^ 2) ∂μ := by
          rw [lintegral_add_left (hmeas_h2.const_mul _)]
          rw [lintegral_const_mul _ hmeas_h2, lintegral_const_mul _ hmeas_b2]
  have hI2a_le : I2 a ≤ ENNReal.ofReal (16 / 9 * r ^ 2) := by
    calc I2 a ≤ ENNReal.ofReal (4 / 3 : ℝ) * I2 h + ENNReal.ofReal 4 * I2 b := hI2a_le_sum
      _ ≤ ENNReal.ofReal (4 / 3 : ℝ) * ENNReal.ofReal (r ^ 2) +
            ENNReal.ofReal 4 * ENNReal.ofReal (r ^ 2 / 9) := by
          rw [hI2h_eq]
          exact add_le_add (le_refl _) (mul_le_mul_left' hI2b_le _)
      _ = ENNReal.ofReal ((4 / 3 : ℝ) * r ^ 2) +
            ENNReal.ofReal (4 * (r ^ 2 / 9)) := by
          rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 / 3 : ℝ)),
            ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
      _ = ENNReal.ofReal (16 / 9 * r ^ 2) := by
          rw [← ENNReal.ofReal_add
            (mul_nonneg (by norm_num) (sq_nonneg r))
            (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg r) (by norm_num)))]
          congr 1
          ring
  have hI4h_le : I4 h ≤ ENNReal.ofReal (L * r ^ 2) := by
    have hb := hbern4 (v := f) (w := g) hf hg
    calc I4 h ≤ ENNReal.ofReal L * I2 h := by simpa [I4, I2, h] using hb
      _ = ENNReal.ofReal L * ENNReal.ofReal (r ^ 2) := by rw [hI2h_eq]
      _ = ENNReal.ofReal (L * r ^ 2) := by rw [ENNReal.ofReal_mul hL.le]
  have hI4a_le : I4 a ≤ ENNReal.ofReal (L * (16 / 9 * r ^ 2)) := by
    have hb := hbern4 (v := f) (w := fstar) hf hfstar
    calc I4 a ≤ ENNReal.ofReal L * I2 a := by simpa [I4, I2, a] using hb
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal (16 / 9 * r ^ 2) :=
          mul_le_mul_left' hI2a_le _
      _ = ENNReal.ofReal (L * (16 / 9 * r ^ 2)) := by rw [ENNReal.ofReal_mul hL.le]
  have hI4b_le : I4 b ≤ ENNReal.ofReal (L * (r ^ 2 / 9)) := by
    have hb := hbern4 (v := g) (w := fstar) hg hfstar
    calc I4 b ≤ ENNReal.ofReal L * I2 b := by simpa [I4, I2, b] using hb
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal (r ^ 2 / 9) :=
          mul_le_mul_left' hI2b_le _
      _ = ENNReal.ofReal (L * (r ^ 2 / 9)) := by rw [ENNReal.ofReal_mul hL.le]
  have hu_point (x : Covariate p chi) :
      |u x| ^ 4 ≤ 8 * (|a x| ^ 4 + |b x| ^ 4) := by
    have h_abs : |u x| ≤ |a x| + |b x| := by
      dsimp [u]
      exact abs_add_le (a x) (b x)
    have hX : 0 ≤ |a x| := abs_nonneg _
    have hY : 0 ≤ |b x| := abs_nonneg _
    have h1 : |u x| ^ 4 ≤ (|a x| + |b x|) ^ 4 :=
      pow_le_pow_left₀ (abs_nonneg _) h_abs 4
    have h2 : (|a x| + |b x|) ^ 4 ≤ 8 * (|a x| ^ 4 + |b x| ^ 4) := by
      set X := |a x|
      set Y := |b x|
      have hfac : 8 * (X ^ 4 + Y ^ 4) - (X + Y) ^ 4 =
          (X - Y) ^ 2 * (7 * X ^ 2 + 10 * X * Y + 7 * Y ^ 2) := by ring
      have hquad : 0 ≤ 7 * X ^ 2 + 10 * X * Y + 7 * Y ^ 2 := by positivity
      have hnonneg : 0 ≤ (X - Y) ^ 2 * (7 * X ^ 2 + 10 * X * Y + 7 * Y ^ 2) :=
        mul_nonneg (sq_nonneg _) hquad
      nlinarith
    exact le_trans h1 h2
  have hpw_u (x : Covariate p chi) :
      ENNReal.ofReal (|u x| ^ 4) ≤
        ENNReal.ofReal 8 *
          (ENNReal.ofReal (|a x| ^ 4) + ENNReal.ofReal (|b x| ^ 4)) := by
    rw [← ENNReal.ofReal_add (pow_nonneg (abs_nonneg _) 4)
        (pow_nonneg (abs_nonneg _) 4)]
    rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ))]
    exact ENNReal.ofReal_le_ofReal (hu_point x)
  have hmeas_a4 : Measurable (fun x => ENNReal.ofReal (|a x| ^ 4)) := by
    have hsq : Measurable (fun x => |a x| * |a x|) := ha_meas.abs.mul ha_meas.abs
    have hfour : Measurable (fun x => (|a x| * |a x|) * (|a x| * |a x|)) := hsq.mul hsq
    refine ENNReal.measurable_ofReal.comp ?_
    convert hfour using 1
    funext x
    ring
  have hmeas_b4 : Measurable (fun x => ENNReal.ofReal (|b x| ^ 4)) := by
    have hsq : Measurable (fun x => |b x| * |b x|) := hb_meas.abs.mul hb_meas.abs
    have hfour : Measurable (fun x => (|b x| * |b x|) * (|b x| * |b x|)) := hsq.mul hsq
    refine ENNReal.measurable_ofReal.comp ?_
    convert hfour using 1
    funext x
    ring
  have hI4u_le_sum : I4 u ≤ ENNReal.ofReal 8 * (I4 a + I4 b) := by
    dsimp [I4]
    calc ∫⁻ x, ENNReal.ofReal (|u x| ^ 4) ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal 8 *
            (ENNReal.ofReal (|a x| ^ 4) + ENNReal.ofReal (|b x| ^ 4)) ∂μ :=
          lintegral_mono hpw_u
      _ = ENNReal.ofReal 8 *
            (∫⁻ x, ENNReal.ofReal (|a x| ^ 4) ∂μ +
             ∫⁻ x, ENNReal.ofReal (|b x| ^ 4) ∂μ) := by
          rw [lintegral_const_mul _ (hmeas_a4.add hmeas_b4)]
          rw [lintegral_add_left hmeas_a4]
  have hI4u_le : I4 u ≤ ENNReal.ofReal (16 * L * r ^ 2) := by
    calc I4 u ≤ ENNReal.ofReal 8 * (I4 a + I4 b) := hI4u_le_sum
      _ ≤ ENNReal.ofReal 8 *
            (ENNReal.ofReal (L * (16 / 9 * r ^ 2)) +
             ENNReal.ofReal (L * (r ^ 2 / 9))) := by
          exact mul_le_mul_left' (add_le_add hI4a_le hI4b_le) _
      _ = ENNReal.ofReal (8 * (L * (16 / 9 * r ^ 2) + L * (r ^ 2 / 9))) := by
          rw [← ENNReal.ofReal_add
            (mul_nonneg hL.le (mul_nonneg (by norm_num) (sq_nonneg r)))
            (mul_nonneg hL.le (div_nonneg (sq_nonneg r) (by norm_num)))]
          rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ))]
      _ ≤ ENNReal.ofReal (16 * L * r ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg r, hL]
  have hmeas_u2 : Measurable (fun x => ENNReal.ofReal ((u x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by simpa [pow_two] using hu_meas.mul hu_meas)
  let J : ENNReal := ∫⁻ x, ENNReal.ofReal ((h x) ^ 2) * ENNReal.ofReal ((u x) ^ 2) ∂μ
  have hfpow_eq (x : Covariate p chi) :
      ENNReal.ofReal ((h x) ^ 2) ^ (2 : ℝ) = ENNReal.ofReal (|h x| ^ 4) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show |h x| ^ 4 = (|h x| ^ 2) ^ 2 by ring, sq_abs]
  have hgpow_eq (x : Covariate p chi) :
      ENNReal.ofReal ((u x) ^ 2) ^ (2 : ℝ) = ENNReal.ofReal (|u x| ^ 4) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show |u x| ^ 4 = (|u x| ^ 2) ^ 2 by ring, sq_abs]
  have hholder : J ≤ (I4 h) ^ (1 / 2 : ℝ) * (I4 u) ^ (1 / 2 : ℝ) := by
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ := μ)
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      (f := fun x => ENNReal.ofReal ((h x) ^ 2))
      (g := fun x => ENNReal.ofReal ((u x) ^ 2))
      hmeas_h2.aemeasurable hmeas_u2.aemeasurable
    have hfI : (∫⁻ x, ENNReal.ofReal ((h x) ^ 2) ^ (2 : ℝ) ∂μ) = I4 h := by
      dsimp [I4]
      apply lintegral_congr
      intro x
      exact hfpow_eq x
    have hgI : (∫⁻ x, ENNReal.ofReal ((u x) ^ 2) ^ (2 : ℝ) ∂μ) = I4 u := by
      dsimp [I4]
      apply lintegral_congr
      intro x
      exact hgpow_eq x
    rw [hfI, hgI] at hh
    simpa [J] using hh
  have hsqrt_h_le : (I4 h) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal (L * r ^ 2)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hI4h_le (by norm_num)
  have hsqrt_u_le : (I4 u) ^ (1 / 2 : ℝ) ≤
      (ENNReal.ofReal (16 * L * r ^ 2)) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow hI4u_le (by norm_num)
  have hx_nonneg : 0 ≤ L * r ^ 2 := mul_nonneg hL.le (sq_nonneg r)
  have hsqrt_prod : Real.sqrt (L * r ^ 2) * Real.sqrt (16 * L * r ^ 2) = 4 * (L * r ^ 2) := by
    have h16 : 16 * L * r ^ 2 = (16 : ℝ) * (L * r ^ 2) := by ring
    rw [h16, Real.sqrt_mul (x := (16 : ℝ)) (by norm_num) (L * r ^ 2)]
    norm_num
    have hmul := Real.mul_self_sqrt hx_nonneg
    nlinarith
  have hhalf_eq : ∀ {z : ℝ}, 0 ≤ z →
      ENNReal.ofReal z ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt z) := by
    intro z hz
    rw [ENNReal.ofReal_rpow_of_nonneg hz (by norm_num)]
    congr 1
    rw [Real.sqrt_eq_rpow]
  have hprod_eq :
      (ENNReal.ofReal (L * r ^ 2)) ^ (1 / 2 : ℝ) *
        (ENNReal.ofReal (16 * L * r ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (4 * L * r ^ 2) := by
    rw [hhalf_eq hx_nonneg, hhalf_eq (by positivity : 0 ≤ 16 * L * r ^ 2)]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    calc Real.sqrt (L * r ^ 2) * Real.sqrt (16 * L * r ^ 2)
        = 4 * (L * r ^ 2) := hsqrt_prod
      _ = 4 * L * r ^ 2 := by ring
  have hJ_le : J ≤ ENNReal.ofReal (4 * L * r ^ 2) := by
    calc J ≤ (I4 h) ^ (1 / 2 : ℝ) * (I4 u) ^ (1 / 2 : ℝ) := hholder
      _ ≤ (ENNReal.ofReal (L * r ^ 2)) ^ (1 / 2 : ℝ) *
            (I4 u) ^ (1 / 2 : ℝ) := mul_le_mul_right' hsqrt_h_le _
      _ ≤ (ENNReal.ofReal (L * r ^ 2)) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal (16 * L * r ^ 2)) ^ (1 / 2 : ℝ) :=
          mul_le_mul_left' hsqrt_u_le _
      _ = ENNReal.ofReal (4 * L * r ^ 2) := hprod_eq
  have hpw_A (x : Covariate p chi) :
      ENNReal.ofReal ((A x) ^ 2) =
        ENNReal.ofReal (1 / r ^ 2) *
          (ENNReal.ofReal ((h x) ^ 2) * ENNReal.ofReal ((u x) ^ 2)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg (h x)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / r ^ 2)]
    congr 1
    dsimp [A]
    field_simp [ne_of_gt hr_pos]
  have hI2A_le : I2 A ≤ ENNReal.ofReal (4 * L) := by
    dsimp [I2]
    calc ∫⁻ x, ENNReal.ofReal ((A x) ^ 2) ∂μ
        = ∫⁻ x, ENNReal.ofReal (1 / r ^ 2) *
            (ENNReal.ofReal ((h x) ^ 2) * ENNReal.ofReal ((u x) ^ 2)) ∂μ := by
          apply lintegral_congr
          intro x
          exact hpw_A x
      _ = ENNReal.ofReal (1 / r ^ 2) * J := by
          dsimp [J]
          rw [lintegral_const_mul _ (hmeas_h2.mul hmeas_u2)]
      _ ≤ ENNReal.ofReal (1 / r ^ 2) * ENNReal.ofReal (4 * L * r ^ 2) :=
          mul_le_mul_left' hJ_le _
      _ = ENNReal.ofReal ((1 / r ^ 2) * (4 * L * r ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / r ^ 2)]
      _ = ENNReal.ofReal (4 * L) := by
          congr 1
          have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr_pos)
          rw [one_div]
          calc (r ^ 2)⁻¹ * (4 * L * r ^ 2) = ((r ^ 2)⁻¹ * r ^ 2) * (4 * L) := by ring
            _ = 4 * L := by rw [inv_mul_cancel₀ hr2_ne, one_mul]
  haveI : IsProbabilityMeasure PxiX := hnoise.1
  haveI : IsProbabilityMeasure μ := hmu
  have hmap_snd : PxiX.map Prod.snd = μ := hnoise.2.1
  have hxi_int : Integrable (fun z : ℝ × Covariate p chi => z.1) PxiX := hnoise.2.2.1
  have hxi2_int : Integrable (fun z : ℝ × Covariate p chi => (z.1) ^ 2) PxiX :=
    hnoise.2.2.2.1
  have hcond : ∀ B : Set (Covariate p chi), MeasurableSet B →
      (∫ z in (Prod.snd : ℝ × Covariate p chi → Covariate p chi) ⁻¹' B, z.1 ∂PxiX) = 0 ∧
      (∫ z in (Prod.snd : ℝ × Covariate p chi → Covariate p chi) ⁻¹' B, (z.1) ^ 2 ∂PxiX)
        ≤ sigma ^ 2 * μ.real B := hnoise.2.2.2.2
  let xiPos : ℝ × Covariate p chi → ENNReal := fun z => ENNReal.ofReal (max z.1 0)
  let xiNeg : ℝ × Covariate p chi → ENNReal := fun z => ENNReal.ofReal (max (-z.1) 0)
  let xiSq : ℝ × Covariate p chi → ENNReal := fun z => ENNReal.ofReal ((z.1) ^ 2)
  have hxiPos_meas : Measurable xiPos := by
    dsimp [xiPos]
    exact ENNReal.measurable_ofReal.comp (measurable_fst.max measurable_const)
  have hxiNeg_meas : Measurable xiNeg := by
    dsimp [xiNeg]
    exact ENNReal.measurable_ofReal.comp (measurable_fst.neg.max measurable_const)
  have hxiSq_meas : Measurable xiSq := by
    dsimp [xiSq]
    exact ENNReal.measurable_ofReal.comp
      (by simpa [pow_two] using measurable_fst.mul measurable_fst)
  let rhoPos : Measure (Covariate p chi) := (PxiX.withDensity xiPos).map Prod.snd
  let rhoNeg : Measure (Covariate p chi) := (PxiX.withDensity xiNeg).map Prod.snd
  let rhoSq : Measure (Covariate p chi) := (PxiX.withDensity xiSq).map Prod.snd
  let rhoNoise : Measure (Covariate p chi) :=
    (PxiX.withDensity xiSq).map Prod.snd
  have hrhoPos_apply (B : Set (Covariate p chi)) (hB : MeasurableSet B) :
      rhoPos B =
        ∫⁻ z in (Prod.snd : ℝ × Covariate p chi → Covariate p chi) ⁻¹' B, xiPos z ∂PxiX := by
    dsimp [rhoPos]
    rw [Measure.map_apply measurable_snd hB]
    rw [withDensity_apply xiPos (measurable_snd hB)]
  have hrhoNeg_apply (B : Set (Covariate p chi)) (hB : MeasurableSet B) :
      rhoNeg B =
        ∫⁻ z in (Prod.snd : ℝ × Covariate p chi → Covariate p chi) ⁻¹' B, xiNeg z ∂PxiX := by
    dsimp [rhoNeg]
    rw [Measure.map_apply measurable_snd hB]
    rw [withDensity_apply xiNeg (measurable_snd hB)]
  have hrhoSq_apply (B : Set (Covariate p chi)) (hB : MeasurableSet B) :
      rhoSq B =
        ∫⁻ z in (Prod.snd : ℝ × Covariate p chi → Covariate p chi) ⁻¹' B, xiSq z ∂PxiX := by
    dsimp [rhoSq]
    rw [Measure.map_apply measurable_snd hB]
    rw [withDensity_apply xiSq (measurable_snd hB)]
  have hmax_sub (z : ℝ × Covariate p chi) :
      max z.1 0 - max (-z.1) 0 = z.1 := by
    by_cases h : 0 ≤ z.1
    · have hneg : -z.1 ≤ 0 := by linarith
      rw [max_eq_left h, max_eq_right hneg]
      ring
    · have hle : z.1 ≤ 0 := le_of_not_ge h
      have hneg : 0 ≤ -z.1 := by linarith
      rw [max_eq_right hle, max_eq_left hneg]
      ring
  have hrhoPos_eq_rhoNeg : rhoPos = rhoNeg := by
    apply Measure.ext
    intro B hB
    set pre : Set (ℝ × Covariate p chi) :=
      (Prod.snd : ℝ × Covariate p chi → Covariate p chi) ⁻¹' B
    have hpre_meas : MeasurableSet pre := measurable_snd hB
    have hp_on : IntegrableOn (fun z => max z.1 0) pre PxiX :=
      hxi_int.pos_part.integrableOn
    have hn_on : IntegrableOn (fun z => max (-z.1) 0) pre PxiX :=
      hxi_int.neg_part.integrableOn
    have hsub := integral_sub (μ := PxiX.restrict pre)
      (f := fun z => max z.1 0) (g := fun z => max (-z.1) 0) hp_on hn_on
    have hsub' : (∫ z in pre, z.1 ∂PxiX) =
        (∫ z in pre, max z.1 0 ∂PxiX) -
          (∫ z in pre, max (-z.1) 0 ∂PxiX) := by
      simpa [hmax_sub] using hsub
    have hcond1 : (∫ z in pre, z.1 ∂PxiX) = 0 := (hcond B hB).1
    have hp_eq_n : (∫ z in pre, max z.1 0 ∂PxiX) =
        ∫ z in pre, max (-z.1) 0 ∂PxiX := by
      linarith
    have hpos_aesm : AEStronglyMeasurable (fun z => max z.1 0) (PxiX.restrict pre) :=
      (measurable_fst.max measurable_const).aestronglyMeasurable
    have hneg_aesm : AEStronglyMeasurable (fun z => max (-z.1) 0) (PxiX.restrict pre) :=
      (measurable_fst.neg.max measurable_const).aestronglyMeasurable
    have hpos_nonneg : 0 ≤ᶠ[ae (PxiX.restrict pre)] (fun z => max z.1 0) :=
      Filter.Eventually.of_forall (fun z => le_max_right _ _)
    have hneg_nonneg : 0 ≤ᶠ[ae (PxiX.restrict pre)] (fun z => max (-z.1) 0) :=
      Filter.Eventually.of_forall (fun z => le_max_right _ _)
    have hpos_int_eq := integral_eq_lintegral_of_nonneg_ae
      (μ := PxiX.restrict pre) (f := fun z => max z.1 0) hpos_nonneg hpos_aesm
    have hneg_int_eq := integral_eq_lintegral_of_nonneg_ae
      (μ := PxiX.restrict pre) (f := fun z => max (-z.1) 0) hneg_nonneg hneg_aesm
    have hpos_fin : (∫⁻ z in pre, xiPos z ∂PxiX) < ⊤ := by
      have hfin := hp_on.lintegral_lt_top
      have heq : (∫⁻ z in pre, xiPos z ∂PxiX) =
          ∫⁻ z in pre, ENNReal.ofReal z.1 ∂PxiX := by
        apply lintegral_congr
        intro z
        dsimp [xiPos]
        rw [ENNReal.ofReal_max]
        simp
      rw [heq]
      simpa using hfin
    have hneg_fin : (∫⁻ z in pre, xiNeg z ∂PxiX) < ⊤ := by
      have hfin := hn_on.lintegral_lt_top
      have heq : (∫⁻ z in pre, xiNeg z ∂PxiX) =
          ∫⁻ z in pre, ENNReal.ofReal (-z.1) ∂PxiX := by
        apply lintegral_congr
        intro z
        dsimp [xiNeg]
        rw [ENNReal.ofReal_max]
        simp
      rw [heq]
      simpa using hfin
    have hpos_eq : rhoPos B = ENNReal.ofReal (∫ z in pre, max z.1 0 ∂PxiX) := by
      rw [hrhoPos_apply B hB]
      rw [← ENNReal.ofReal_toReal hpos_fin.ne]
      have hrint : (∫⁻ z in pre, xiPos z ∂PxiX).toReal =
          ∫ z in pre, max z.1 0 ∂PxiX := by
        simpa [xiPos] using hpos_int_eq.symm
      rw [hrint]
    have hneg_eq : rhoNeg B = ENNReal.ofReal (∫ z in pre, max (-z.1) 0 ∂PxiX) := by
      rw [hrhoNeg_apply B hB]
      rw [← ENNReal.ofReal_toReal hneg_fin.ne]
      have hrint : (∫⁻ z in pre, xiNeg z ∂PxiX).toReal =
          ∫ z in pre, max (-z.1) 0 ∂PxiX := by
        simpa [xiNeg] using hneg_int_eq.symm
      rw [hrint]
    rw [hpos_eq, hneg_eq, hp_eq_n]
  let rhoTheta : Measure (Covariate p chi) :=
    μ.withDensity (fun _ : Covariate p chi => ENNReal.ofReal (sigma ^ 2))
  have hrhoSq_le : rhoSq ≤ rhoTheta := by
    apply Measure.le_iff.mpr
    intro B hB
    set pre : Set (ℝ × Covariate p chi) :=
      (Prod.snd : ℝ × Covariate p chi → Covariate p chi) ⁻¹' B
    have hsq_on : IntegrableOn (fun z : ℝ × Covariate p chi => (z.1) ^ 2) pre PxiX :=
      hxi2_int.integrableOn
    have hsq_nonneg : 0 ≤ᶠ[ae (PxiX.restrict pre)]
        (fun z : ℝ × Covariate p chi => (z.1) ^ 2) :=
      Filter.Eventually.of_forall (fun z => sq_nonneg z.1)
    have hsq_aesm : AEStronglyMeasurable (fun z : ℝ × Covariate p chi => (z.1) ^ 2)
        (PxiX.restrict pre) := by
      simpa [pow_two] using (measurable_fst.mul measurable_fst).aestronglyMeasurable
    have hsq_int_eq := integral_eq_lintegral_of_nonneg_ae
      (μ := PxiX.restrict pre) (f := fun z => (z.1) ^ 2) hsq_nonneg hsq_aesm
    have hsq_fin : (∫⁻ z in pre, xiSq z ∂PxiX) < ⊤ := by
      simpa [xiSq] using hsq_on.lintegral_lt_top
    have hrhoSq_eq : rhoSq B =
        ENNReal.ofReal (∫ z in pre, (z.1) ^ 2 ∂PxiX) := by
      rw [hrhoSq_apply B hB]
      rw [← ENNReal.ofReal_toReal hsq_fin.ne]
      have hrint : (∫⁻ z in pre, xiSq z ∂PxiX).toReal =
          ∫ z in pre, (z.1) ^ 2 ∂PxiX := by
        simpa [xiSq] using hsq_int_eq.symm
      rw [hrint]
    have htheta_apply : rhoTheta B =
        ENNReal.ofReal (sigma ^ 2) * μ B := by
      dsimp [rhoTheta]
      rw [withDensity_apply (fun _ : Covariate p chi => ENNReal.ofReal (sigma ^ 2)) hB]
      rw [lintegral_const]
      simp [Measure.restrict_apply_univ]
    have hμB_fin : μ B ≠ ⊤ := measure_ne_top μ B
    have htheta_eq : rhoTheta B =
        ENNReal.ofReal (sigma ^ 2 * μ.real B) := by
      rw [htheta_apply]
      change ENNReal.ofReal (sigma ^ 2) * μ B =
        ENNReal.ofReal (sigma ^ 2 * (μ B).toReal)
      rw [ENNReal.ofReal_mul (sq_nonneg sigma)]
      rw [ENNReal.ofReal_toReal hμB_fin]
    have hIle : (∫ z in pre, (z.1) ^ 2 ∂PxiX) ≤ sigma ^ 2 * μ.real B :=
      (hcond B hB).2
    rw [hrhoSq_eq, htheta_eq]
    exact ENNReal.ofReal_le_ofReal hIle
  have hpos_neg_lintegral : ∀ {g : Covariate p chi → ENNReal}, Measurable g →
      ∫⁻ z, xiPos z * g (z.2) ∂PxiX =
        ∫⁻ z, xiNeg z * g (z.2) ∂PxiX := by
    intro g hg
    have hpos_map : (∫⁻ x, g x ∂rhoPos) =
        ∫⁻ z, xiPos z * g (z.2) ∂PxiX := by
      dsimp [rhoPos]
      rw [lintegral_map hg measurable_snd]
      have hw := lintegral_withDensity_eq_lintegral_mul PxiX hxiPos_meas
        (g := fun z : ℝ × Covariate p chi => g z.2) (hg.comp measurable_snd)
      simpa using hw
    have hneg_map : (∫⁻ x, g x ∂rhoNeg) =
        ∫⁻ z, xiNeg z * g (z.2) ∂PxiX := by
      dsimp [rhoNeg]
      rw [lintegral_map hg measurable_snd]
      have hw := lintegral_withDensity_eq_lintegral_mul PxiX hxiNeg_meas
        (g := fun z : ℝ × Covariate p chi => g z.2) (hg.comp measurable_snd)
      simpa using hw
    calc ∫⁻ z, xiPos z * g (z.2) ∂PxiX = ∫⁻ x, g x ∂rhoPos := hpos_map.symm
      _ = ∫⁻ x, g x ∂rhoNeg := by rw [hrhoPos_eq_rhoNeg]
      _ = ∫⁻ z, xiNeg z * g (z.2) ∂PxiX := hneg_map
  have hSq_lintegral_le : ∀ {g : Covariate p chi → ENNReal}, Measurable g →
      ∫⁻ z, xiSq z * g (z.2) ∂PxiX ≤
        ENNReal.ofReal (sigma ^ 2) * ∫⁻ x, g x ∂μ := by
    intro g hg
    have hsq_map : (∫⁻ x, g x ∂rhoSq) =
        ∫⁻ z, xiSq z * g (z.2) ∂PxiX := by
      dsimp [rhoSq]
      rw [lintegral_map hg measurable_snd]
      have hw := lintegral_withDensity_eq_lintegral_mul PxiX hxiSq_meas
        (g := fun z : ℝ × Covariate p chi => g z.2) (hg.comp measurable_snd)
      simpa using hw
    have htheta_map : (∫⁻ x, g x ∂rhoTheta) =
        ENNReal.ofReal (sigma ^ 2) * ∫⁻ x, g x ∂μ := by
      dsimp [rhoTheta]
      have hw := lintegral_withDensity_eq_lintegral_mul μ
        (measurable_const : Measurable fun _ : Covariate p chi => ENNReal.ofReal (sigma ^ 2))
        (g := g) hg
      rw [hw]
      change (∫⁻ x, ENNReal.ofReal (sigma ^ 2) * g x ∂μ) =
        ENNReal.ofReal (sigma ^ 2) * ∫⁻ x, g x ∂μ
      rw [lintegral_const_mul _ hg]
    calc ∫⁻ z, xiSq z * g (z.2) ∂PxiX = ∫⁻ x, g x ∂rhoSq := hsq_map.symm
      _ ≤ ∫⁻ x, g x ∂rhoTheta := lintegral_mono' hrhoSq_le (le_refl g)
      _ = ENNReal.ofReal (sigma ^ 2) * ∫⁻ x, g x ∂μ := htheta_map
  let pfun : ℝ × Covariate p chi → ℝ := fun z => max z.1 0
  let nfun : ℝ × Covariate p chi → ℝ := fun z => max (-z.1) 0
  have hpfun_meas : Measurable pfun := by
    dsimp [pfun]
    exact measurable_fst.max measurable_const
  have hnfun_meas : Measurable nfun := by
    dsimp [nfun]
    exact measurable_fst.neg.max measurable_const
  have hpfun_nonneg (z : ℝ × Covariate p chi) : 0 ≤ pfun z := le_max_right _ _
  have hnfun_nonneg (z : ℝ × Covariate p chi) : 0 ≤ nfun z := le_max_right _ _
  have hpfun_le_abs (z : ℝ × Covariate p chi) : pfun z ≤ |z.1| :=
    max_le (le_abs_self z.1) (abs_nonneg z.1)
  have hnfun_le_abs (z : ℝ × Covariate p chi) : nfun z ≤ |z.1| :=
    max_le (neg_le_abs z.1) (abs_nonneg z.1)
  have hzero_cond : ∀ (ψ : Covariate p chi → ℝ), Measurable ψ →
      Integrable (fun z : ℝ × Covariate p chi => ψ z.2 * z.1) PxiX →
      ∫ z, ψ z.2 * z.1 ∂PxiX = 0 := by
    intro ψ hψ hInt
    have habs_int : Integrable (fun z : ℝ × Covariate p chi => |ψ z.2| * |z.1|) PxiX := by
      simpa [abs_mul] using hInt.abs
    have hmono_p : ∀ (φ : Covariate p chi → ℝ), Measurable φ →
        (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ |ψ x|) →
        Integrable (fun z : ℝ × Covariate p chi => φ z.2 * pfun z) PxiX := by
      intro φ hφ hφ_nonneg hφ_le
      refine Integrable.mono (f := fun z : ℝ × Covariate p chi => φ z.2 * pfun z)
        (g := fun z : ℝ × Covariate p chi => |ψ z.2| * |z.1|) habs_int ?_ ?_
      · exact ((hφ.comp measurable_snd).mul hpfun_meas).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro z
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg (hφ_nonneg _) (hpfun_nonneg z)),
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul (hφ_le _) (hpfun_le_abs z) (hpfun_nonneg z) (abs_nonneg _)
    have hmono_n : ∀ (φ : Covariate p chi → ℝ), Measurable φ →
        (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ |ψ x|) →
        Integrable (fun z : ℝ × Covariate p chi => φ z.2 * nfun z) PxiX := by
      intro φ hφ hφ_nonneg hφ_le
      refine Integrable.mono (f := fun z : ℝ × Covariate p chi => φ z.2 * nfun z)
        (g := fun z : ℝ × Covariate p chi => |ψ z.2| * |z.1|) habs_int ?_ ?_
      · exact ((hφ.comp measurable_snd).mul hnfun_meas).aestronglyMeasurable
      · apply Filter.Eventually.of_forall
        intro z
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rw [abs_of_nonneg (mul_nonneg (hφ_nonneg _) (hnfun_nonneg z)),
          abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul (hφ_le _) (hnfun_le_abs z) (hnfun_nonneg z) (abs_nonneg _)
    have hphi_eq : ∀ (φ : Covariate p chi → ℝ), Measurable φ →
        (∀ x, 0 ≤ φ x) →
        ∫ z, φ z.2 * pfun z ∂PxiX = ∫ z, φ z.2 * nfun z ∂PxiX := by
      intro φ hφ hφ_nonneg
      have hgmeas : Measurable (fun x => ENNReal.ofReal (φ x)) :=
        ENNReal.measurable_ofReal.comp hφ
      have hlin := hpos_neg_lintegral hgmeas
      have hconv_p : (fun z : ℝ × Covariate p chi => ENNReal.ofReal (φ z.2 * pfun z)) =
          fun z => xiPos z * ENNReal.ofReal (φ z.2) := by
        funext z
        dsimp [xiPos, pfun]
        rw [ENNReal.ofReal_mul (hφ_nonneg _), mul_comm]
      have hconv_n : (fun z : ℝ × Covariate p chi => ENNReal.ofReal (φ z.2 * nfun z)) =
          fun z => xiNeg z * ENNReal.ofReal (φ z.2) := by
        funext z
        dsimp [xiNeg, nfun]
        rw [ENNReal.ofReal_mul (hφ_nonneg _), mul_comm]
      have hpint := integral_eq_lintegral_of_nonneg_ae
        (μ := PxiX) (f := fun z : ℝ × Covariate p chi => φ z.2 * pfun z)
        (Filter.Eventually.of_forall (fun z => mul_nonneg (hφ_nonneg _) (hpfun_nonneg z)))
        ((hφ.comp measurable_snd).mul hpfun_meas).aestronglyMeasurable
      have hnint := integral_eq_lintegral_of_nonneg_ae
        (μ := PxiX) (f := fun z : ℝ × Covariate p chi => φ z.2 * nfun z)
        (Filter.Eventually.of_forall (fun z => mul_nonneg (hφ_nonneg _) (hnfun_nonneg z)))
        ((hφ.comp measurable_snd).mul hnfun_meas).aestronglyMeasurable
      have hlin_toReal :
          (∫⁻ z, ENNReal.ofReal (φ z.2 * pfun z) ∂PxiX).toReal =
            (∫⁻ z, ENNReal.ofReal (φ z.2 * nfun z) ∂PxiX).toReal := by
        rw [hconv_p, hconv_n]
        rw [hlin]
      rw [hpint, hnint]
      exact hlin_toReal
    let ψp : Covariate p chi → ℝ := fun x => max (ψ x) 0
    let ψn : Covariate p chi → ℝ := fun x => max (-ψ x) 0
    have hψp_meas : Measurable ψp := by
      dsimp [ψp]
      exact hψ.max measurable_const
    have hψn_meas : Measurable ψn := by
      dsimp [ψn]
      exact hψ.neg.max measurable_const
    have hψp_nonneg (x : Covariate p chi) : 0 ≤ ψp x := le_max_right _ _
    have hψn_nonneg (x : Covariate p chi) : 0 ≤ ψn x := le_max_right _ _
    have hψp_le (x : Covariate p chi) : ψp x ≤ |ψ x| :=
      max_le (le_abs_self _) (abs_nonneg _)
    have hψn_le (x : Covariate p chi) : ψn x ≤ |ψ x| :=
      max_le (neg_le_abs _) (abs_nonneg _)
    have hψ_eq : ∀ x : Covariate p chi, ψ x = ψp x - ψn x := by
      intro x
      dsimp [ψp, ψn]
      by_cases h : 0 ≤ ψ x
      · have hn : -ψ x ≤ 0 := by linarith
        rw [max_eq_left h, max_eq_right hn]
        ring
      · have hle : ψ x ≤ 0 := le_of_not_ge h
        have hn : 0 ≤ -ψ x := by linarith
        rw [max_eq_right hle, max_eq_left hn]
        ring
    have hψpp_int : Integrable (fun z : ℝ × Covariate p chi => ψp z.2 * pfun z) PxiX :=
      hmono_p ψp hψp_meas hψp_nonneg hψp_le
    have hψnp_int : Integrable (fun z : ℝ × Covariate p chi => ψn z.2 * pfun z) PxiX :=
      hmono_p ψn hψn_meas hψn_nonneg hψn_le
    have hψpn_int : Integrable (fun z : ℝ × Covariate p chi => ψp z.2 * nfun z) PxiX :=
      hmono_n ψp hψp_meas hψp_nonneg hψp_le
    have hψnn_int : Integrable (fun z : ℝ × Covariate p chi => ψn z.2 * nfun z) PxiX :=
      hmono_n ψn hψn_meas hψn_nonneg hψn_le
    have hψp_pn := hphi_eq ψp hψp_meas hψp_nonneg
    have hψn_pn := hphi_eq ψn hψn_meas hψn_nonneg
    have hψ_p_eq : (∫ z, ψ z.2 * pfun z ∂PxiX) =
        (∫ z, ψp z.2 * pfun z ∂PxiX) - ∫ z, ψn z.2 * pfun z ∂PxiX := by
      have := integral_sub (μ := PxiX)
        (f := fun z : ℝ × Covariate p chi => ψp z.2 * pfun z)
        (g := fun z : ℝ × Covariate p chi => ψn z.2 * pfun z) hψpp_int hψnp_int
      have hfun : (fun z : ℝ × Covariate p chi => ψ z.2 * pfun z) =
          fun z => ψp z.2 * pfun z - ψn z.2 * pfun z := by
        funext z
        rw [← sub_mul, hψ_eq z.2]
      rw [hfun, this]
    have hψ_n_eq : (∫ z, ψ z.2 * nfun z ∂PxiX) =
        (∫ z, ψp z.2 * nfun z ∂PxiX) - ∫ z, ψn z.2 * nfun z ∂PxiX := by
      have := integral_sub (μ := PxiX)
        (f := fun z : ℝ × Covariate p chi => ψp z.2 * nfun z)
        (g := fun z : ℝ × Covariate p chi => ψn z.2 * nfun z) hψpn_int hψnn_int
      have hfun : (fun z : ℝ × Covariate p chi => ψ z.2 * nfun z) =
          fun z => ψp z.2 * nfun z - ψn z.2 * nfun z := by
        funext z
        rw [← sub_mul, hψ_eq z.2]
      rw [hfun, this]
    have hψ_pn : (∫ z, ψ z.2 * pfun z ∂PxiX) = ∫ z, ψ z.2 * nfun z ∂PxiX := by
      rw [hψ_p_eq, hψ_n_eq, hψp_pn, hψn_pn]
    have hψp_int : Integrable (fun z : ℝ × Covariate p chi => ψ z.2 * pfun z) PxiX := by
      have hsub := hψpp_int.sub hψnp_int
      have hfun : ((fun z : ℝ × Covariate p chi => ψp z.2 * pfun z) -
          fun z => ψn z.2 * pfun z) = fun z => ψ z.2 * pfun z := by
        funext z
        simp only [Pi.sub_apply]
        rw [← sub_mul, hψ_eq z.2]
      rwa [hfun] at hsub
    have hψn_int : Integrable (fun z : ℝ × Covariate p chi => ψ z.2 * nfun z) PxiX := by
      have hsub := hψpn_int.sub hψnn_int
      have hfun : ((fun z : ℝ × Covariate p chi => ψp z.2 * nfun z) -
          fun z => ψn z.2 * nfun z) = fun z => ψ z.2 * nfun z := by
        funext z
        simp only [Pi.sub_apply]
        rw [← sub_mul, hψ_eq z.2]
      rwa [hfun] at hsub
    have hp_sub_n : ∀ z : ℝ × Covariate p chi, pfun z - nfun z = z.1 := by
      intro z
      dsimp [pfun, nfun]
      exact hmax_sub z
    have hξeq : (fun z : ℝ × Covariate p chi => ψ z.2 * z.1) =
        fun z => ψ z.2 * pfun z - ψ z.2 * nfun z := by
      funext z
      rw [← mul_sub, hp_sub_n z]
    have hsub_int := integral_sub (μ := PxiX)
      (f := fun z : ℝ × Covariate p chi => ψ z.2 * pfun z)
      (g := fun z : ℝ × Covariate p chi => ψ z.2 * nfun z) hψp_int hψn_int
    rw [hξeq, hsub_int, hψ_pn, sub_self]
  let Wz : ℝ × Covariate p chi → ℝ := fun z =>
    normalizedLossDiff μ f g (z.2, fstar z.2 + z.1)
  let Nz : ℝ × Covariate p chi → ℝ := fun z => -2 * (h z.2 / r) * z.1
  have hWz_decomp (z : ℝ × Covariate p chi) : Wz z = A z.2 + Nz z := by
    dsimp [Wz, Nz, A, h, u, a, b, normalizedLossDiff, r]
    field_simp [ne_of_gt hr_pos]
    ring
  have hA_meas : Measurable A := by
    dsimp [A]
    exact (hh_meas.div measurable_const).mul hu_meas
  have hA2_meas : Measurable (fun x : Covariate p chi => ENNReal.ofReal ((A x) ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by simpa [pow_two] using hA_meas.mul hA_meas)
  have hA_snd_lintegral : (∫⁻ z, ENNReal.ofReal ((A z.2) ^ 2) ∂PxiX) = I2 A := by
    dsimp [I2]
    rw [← hmap_snd]
    exact (lintegral_map (μ := PxiX)
      (g := (Prod.snd : ℝ × Covariate p chi → Covariate p chi))
      (f := fun x : Covariate p chi => ENNReal.ofReal ((A x) ^ 2))
      hA2_meas measurable_snd).symm
  have hA_snd_le : (∫⁻ z, ENNReal.ofReal ((A z.2) ^ 2) ∂PxiX) ≤
      ENNReal.ofReal (4 * L) := by
    rw [hA_snd_lintegral]
    exact hI2A_le
  have hA_snd_fin : (∫⁻ z, ENNReal.ofReal ((A z.2) ^ 2) ∂PxiX) < ⊤ :=
    lt_of_le_of_lt hA_snd_le ENNReal.ofReal_lt_top
  have hAcomp_memLp : MemLp (fun z : ℝ × Covariate p chi => A z.2) 2 PxiX := by
    have hlin_norm : (∫⁻ z, ‖A z.2‖ₑ ^ (2 : ℝ) ∂PxiX) < ⊤ := by
      have hEq : (fun z : ℝ × Covariate p chi => ‖A z.2‖ₑ ^ (2 : ℝ)) =
          fun z => ENNReal.ofReal ((A z.2) ^ 2) := by
        funext z
        exact hnorm2_eq A z.2
      rw [hEq]
      exact hA_snd_fin
    have hELp : eLpNorm (fun z : ℝ × Covariate p chi => A z.2) (2 : ENNReal) PxiX < ⊤ := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        (p := (2 : ENNReal)) (by norm_num) (by norm_num)]
      simpa using hlin_norm
    exact ⟨(hA_meas.comp measurable_snd).aestronglyMeasurable, hELp⟩
  have hAcomp_integrable : Integrable (fun z : ℝ × Covariate p chi => A z.2) PxiX :=
    hAcomp_memLp.integrable (by norm_num)
  let NG : Covariate p chi → ENNReal := fun x => ENNReal.ofReal ((2 * (h x / r)) ^ 2)
  have hNG_meas : Measurable NG := by
    dsimp [NG]
    have hbase : Measurable (fun x : Covariate p chi => 2 * (h x / r)) :=
      measurable_const.mul (hh_meas.div measurable_const)
    exact ENNReal.measurable_ofReal.comp (by simpa [pow_two] using hbase.mul hbase)
  have hNz_sq_point (z : ℝ × Covariate p chi) :
      ENNReal.ofReal ((Nz z) ^ 2) = xiSq z * NG z.2 := by
    dsimp [Nz, xiSq, NG]
    rw [← ENNReal.ofReal_mul (sq_nonneg z.1)]
    congr 1
    ring
  have hI2_hr : (∫⁻ x, ENNReal.ofReal ((h x / r) ^ 2) ∂μ) = 1 := by
    have hscale (x : Covariate p chi) :
        ENNReal.ofReal ((h x / r) ^ 2) =
          ENNReal.ofReal (1 / r ^ 2) * ENNReal.ofReal ((h x) ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / r ^ 2)]
      congr 1
      field_simp [ne_of_gt hr_pos]
    calc ∫⁻ x, ENNReal.ofReal ((h x / r) ^ 2) ∂μ
        = ∫⁻ x, ENNReal.ofReal (1 / r ^ 2) * ENNReal.ofReal ((h x) ^ 2) ∂μ := by
          apply lintegral_congr
          intro x
          exact hscale x
      _ = ENNReal.ofReal (1 / r ^ 2) * I2 h := by
          rw [lintegral_const_mul _ hmeas_h2]
      _ = ENNReal.ofReal (1 / r ^ 2) * ENNReal.ofReal (r ^ 2) := by rw [hI2h_eq]
      _ = ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / r ^ 2)]
          congr 1
          have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr_pos)
          rw [one_div]
          exact inv_mul_cancel₀ hr2_ne
      _ = 1 := by simp
  have hNG_lintegral : (∫⁻ x, NG x ∂μ) = ENNReal.ofReal 4 := by
    have hpoint (x : Covariate p chi) :
        NG x = ENNReal.ofReal 4 * ENNReal.ofReal ((h x / r) ^ 2) := by
      dsimp [NG]
      rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
      congr 1
      ring
    calc ∫⁻ x, NG x ∂μ
        = ∫⁻ x, ENNReal.ofReal 4 * ENNReal.ofReal ((h x / r) ^ 2) ∂μ := by
          apply lintegral_congr
          intro x
          exact hpoint x
      _ = ENNReal.ofReal 4 * ∫⁻ x, ENNReal.ofReal ((h x / r) ^ 2) ∂μ := by
          have hmeas_hr2 : Measurable (fun x : Covariate p chi =>
              ENNReal.ofReal ((h x / r) ^ 2)) := by
            have hhr : Measurable (fun x : Covariate p chi => h x / r) :=
              hh_meas.div measurable_const
            exact ENNReal.measurable_ofReal.comp (by simpa [pow_two] using hhr.mul hhr)
          rw [lintegral_const_mul _ hmeas_hr2]
      _ = ENNReal.ofReal 4 := by rw [hI2_hr, mul_one]
  have hNz_sq_lintegral_le : (∫⁻ z, ENNReal.ofReal ((Nz z) ^ 2) ∂PxiX) ≤
      ENNReal.ofReal (4 * sigma ^ 2) := by
    have hpoint_eq : (fun z : ℝ × Covariate p chi => ENNReal.ofReal ((Nz z) ^ 2)) =
        fun z => xiSq z * NG z.2 := by
      funext z
      exact hNz_sq_point z
    rw [hpoint_eq]
    calc ∫⁻ z, xiSq z * NG z.2 ∂PxiX
        ≤ ENNReal.ofReal (sigma ^ 2) * ∫⁻ x, NG x ∂μ := hSq_lintegral_le hNG_meas
      _ = ENNReal.ofReal (sigma ^ 2) * ENNReal.ofReal 4 := by rw [hNG_lintegral]
      _ = ENNReal.ofReal (4 * sigma ^ 2) := by
          rw [← ENNReal.ofReal_mul (sq_nonneg sigma)]
          congr 1
          ring
  have hNz_meas : Measurable Nz := by
    dsimp [Nz]
    have hcoef : Measurable (fun z : ℝ × Covariate p chi => -2 * (h z.2 / r)) :=
      measurable_const.mul ((hh_meas.div measurable_const).comp measurable_snd)
    exact hcoef.mul measurable_fst
  have hN_snd_fin : (∫⁻ z, ENNReal.ofReal ((Nz z) ^ 2) ∂PxiX) < ⊤ :=
    lt_of_le_of_lt hNz_sq_lintegral_le ENNReal.ofReal_lt_top
  have hN_memLp : MemLp Nz 2 PxiX := by
    have hlin_norm : (∫⁻ z, ‖Nz z‖ₑ ^ (2 : ℝ) ∂PxiX) < ⊤ := by
      have hNz_norm_eq (z : ℝ × Covariate p chi) :
          ‖Nz z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((Nz z) ^ 2) := by
        rw [Real.enorm_eq_ofReal_abs]
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        norm_num [Real.rpow_two, sq_abs]
      have hEq : (fun z : ℝ × Covariate p chi => ‖Nz z‖ₑ ^ (2 : ℝ)) =
          fun z => ENNReal.ofReal ((Nz z) ^ 2) := by
        funext z
        exact hNz_norm_eq z
      rw [hEq]
      exact hN_snd_fin
    have hELp : eLpNorm Nz (2 : ENNReal) PxiX < ⊤ := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        (p := (2 : ENNReal)) (by norm_num) (by norm_num)]
      simpa using hlin_norm
    exact ⟨hNz_meas.aestronglyMeasurable, hELp⟩
  have hN_integrable : Integrable Nz PxiX :=
    hN_memLp.integrable (by norm_num)
  have hpsi1_meas : Measurable (fun x : Covariate p chi => -2 * (h x / r)) :=
    measurable_const.mul (hh_meas.div measurable_const)
  have hENz_zero : (∫ z, Nz z ∂PxiX) = 0 := by
    have hz := hzero_cond (fun x : Covariate p chi => -2 * (h x / r)) hpsi1_meas (by
      simpa [Nz] using hN_integrable)
    simpa [Nz] using hz
  let psi2 : Covariate p chi → ℝ := fun x => (-2 * (h x / r)) * A x
  have hpsi2_meas : Measurable psi2 := by
    dsimp [psi2]
    exact hpsi1_meas.mul hA_meas
  have hA_mul_N_int : Integrable (fun z : ℝ × Covariate p chi => A z.2 * Nz z) PxiX := by
    have hprod := MemLp.integrable_mul hAcomp_memLp hN_memLp
    simpa [Pi.mul_apply] using hprod
  have hpsi2_int : Integrable (fun z : ℝ × Covariate p chi => psi2 z.2 * z.1) PxiX := by
    have hfun : (fun z : ℝ × Covariate p chi => A z.2 * Nz z) =
        fun z => psi2 z.2 * z.1 := by
      funext z
      dsimp [psi2, Nz]
      ring
    rw [← hfun]
    exact hA_mul_N_int
  have hEAN_zero : (∫ z, A z.2 * Nz z ∂PxiX) = 0 := by
    have hz := hzero_cond psi2 hpsi2_meas hpsi2_int
    have hfun : (fun z : ℝ × Covariate p chi => A z.2 * Nz z) =
        fun z => psi2 z.2 * z.1 := by
      funext z
      dsimp [psi2, Nz]
      ring
    rw [hfun]
    exact hz
  have hWz_fun : Wz = (fun z : ℝ × Covariate p chi => A z.2) + Nz := by
    funext z
    exact hWz_decomp z
  have hWz_memLp : MemLp Wz 2 PxiX := by
    rw [hWz_fun]
    exact hAcomp_memLp.add hN_memLp
  have hWz_integrable : Integrable Wz PxiX :=
    hWz_memLp.integrable (by norm_num)
  let φ : ℝ × Covariate p chi → Covariate p chi × ℝ := fun z =>
    (z.2, fstar z.2 + z.1)
  have hφ_meas : Measurable φ := by
    dsimp [φ]
    exact Measurable.prodMk measurable_snd
      ((hfstar_meas.comp measurable_snd).add measurable_fst)
  haveI hν_prob : IsProbabilityMeasure (cleanObservationLaw fstar PxiX) := by
    dsimp [cleanObservationLaw]
    exact Measure.isProbabilityMeasure_map hφ_meas.aemeasurable
  let Wfun : Covariate p chi × ℝ → ℝ := normalizedLossDiff μ f g
  have hW_meas : Measurable Wfun := by
    have hf_obs : Measurable (fun obs : Covariate p chi × ℝ => f obs.1) :=
      hf_meas.comp measurable_fst
    have hg_obs : Measurable (fun obs : Covariate p chi × ℝ => g obs.1) :=
      hg_meas.comp measurable_fst
    have h1 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - f obs.1) :=
      measurable_snd.sub hf_obs
    have h2 : Measurable (fun obs : Covariate p chi × ℝ => obs.2 - g obs.1) :=
      measurable_snd.sub hg_obs
    have hWalt : Measurable (fun obs : Covariate p chi × ℝ =>
        ((obs.2 - f obs.1) * (obs.2 - f obs.1) -
          (obs.2 - g obs.1) * (obs.2 - g obs.1)) / l2Dist μ f g) :=
      ((h1.mul h1).sub (h2.mul h2)).div
        (measurable_const : Measurable fun _ : Covariate p chi × ℝ => l2Dist μ f g)
    have hfun : (fun obs : Covariate p chi × ℝ =>
        ((obs.2 - f obs.1) * (obs.2 - f obs.1) -
          (obs.2 - g obs.1) * (obs.2 - g obs.1)) / l2Dist μ f g) = Wfun := by
      funext obs
      simp [Wfun, normalizedLossDiff, pow_two]
    rwa [hfun] at hWalt
  have hW2_meas : Measurable (fun obs : Covariate p chi × ℝ =>
      ENNReal.ofReal ((Wfun obs) ^ 2)) := by
    exact ENNReal.measurable_ofReal.comp (by simpa [pow_two] using hW_meas.mul hW_meas)
  have hW_norm2_eq (obs : Covariate p chi × ℝ) :
      ‖Wfun obs‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((Wfun obs) ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    norm_num [Real.rpow_two, sq_abs]
  have hWz_norm2_eq (z : ℝ × Covariate p chi) :
      ‖Wz z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((Wz z) ^ 2) := by
    rw [Real.enorm_eq_ofReal_abs]
    rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    norm_num [Real.rpow_two, sq_abs]
  have hWz_sq_fin_P : (∫⁻ z, ENNReal.ofReal ((Wz z) ^ 2) ∂PxiX) < ⊤ := by
    have hlin := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (μ := PxiX) (f := Wz) (p := (2 : ENNReal)) (by norm_num) (by norm_num)
      hWz_memLp.eLpNorm_lt_top
    have hEq : (∫⁻ z, ENNReal.ofReal ((Wz z) ^ 2) ∂PxiX) =
        ∫⁻ z, ‖Wz z‖ₑ ^ (2 : ℝ) ∂PxiX := by
      apply lintegral_congr
      intro z
      exact (hWz_norm2_eq z).symm
    rwa [hEq]
  have hW_sq_lintegral_transport :
      (∫⁻ obs, ENNReal.ofReal ((Wfun obs) ^ 2) ∂cleanObservationLaw fstar PxiX) =
        ∫⁻ z, ENNReal.ofReal ((Wz z) ^ 2) ∂PxiX := by
    dsimp [cleanObservationLaw, φ, Wfun, Wz]
    rw [lintegral_map hW2_meas hφ_meas]
  have hW_sq_fin_ν :
      (∫⁻ obs, ENNReal.ofReal ((Wfun obs) ^ 2) ∂cleanObservationLaw fstar PxiX) < ⊤ := by
    rw [hW_sq_lintegral_transport]
    exact hWz_sq_fin_P
  have hW_memLp_ν : MemLp Wfun 2 (cleanObservationLaw fstar PxiX) := by
    have hlin_norm : (∫⁻ obs, ‖Wfun obs‖ₑ ^ (2 : ℝ)
        ∂cleanObservationLaw fstar PxiX) < ⊤ := by
      have hEq : (fun obs : Covariate p chi × ℝ => ‖Wfun obs‖ₑ ^ (2 : ℝ)) =
          fun obs => ENNReal.ofReal ((Wfun obs) ^ 2) := by
        funext obs
        exact hW_norm2_eq obs
      rw [hEq]
      exact hW_sq_fin_ν
    have hELp : eLpNorm Wfun (2 : ENNReal) (cleanObservationLaw fstar PxiX) < ⊤ := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
        (p := (2 : ENNReal)) (by norm_num) (by norm_num)]
      simpa using hlin_norm
    exact ⟨hW_meas.aestronglyMeasurable, hELp⟩
  have hW_integrable_ν : Integrable Wfun (cleanObservationLaw fstar PxiX) :=
    hW_memLp_ν.integrable (by norm_num)
  have hW_integral_transport :
      (∫ obs, Wfun obs ∂cleanObservationLaw fstar PxiX) =
        ∫ z, Wz z ∂PxiX := by
    dsimp [cleanObservationLaw, φ, Wfun, Wz]
    exact integral_map hφ_meas.aemeasurable hW_meas.aestronglyMeasurable
  let EA : ℝ := ∫ z, A z.2 ∂PxiX
  have hmean_eq_EA :
      (∫ obs, normalizedLossDiff μ f g obs ∂cleanObservationLaw fstar PxiX) = EA := by
    change (∫ obs, Wfun obs ∂cleanObservationLaw fstar PxiX) = EA
    rw [hW_integral_transport]
    rw [hWz_fun]
    change (∫ z, (A z.2 + Nz z) ∂PxiX) = EA
    rw [integral_add hAcomp_integrable hN_integrable]
    rw [hENz_zero]
    simp [EA]
  have hvar_map (m : ℝ) :
      (∫ obs, (normalizedLossDiff μ f g obs - m) ^ 2
        ∂cleanObservationLaw fstar PxiX) =
        ∫ z, (Wz z - m) ^ 2 ∂PxiX := by
    have hm_meas : Measurable (fun obs : Covariate p chi × ℝ =>
        (normalizedLossDiff μ f g obs - m) ^ 2) := by
      have hsub : Measurable (fun obs : Covariate p chi × ℝ =>
          normalizedLossDiff μ f g obs - m) := hW_meas.sub measurable_const
      simpa [pow_two] using hsub.mul hsub
    dsimp [cleanObservationLaw, φ, Wfun, Wz]
    exact integral_map hφ_meas.aemeasurable hm_meas.aestronglyMeasurable
  have hAcomp_meas : Measurable (fun z : ℝ × Covariate p chi => A z.2) :=
    hA_meas.comp measurable_snd
  have hA_sq_meas : Measurable (fun z : ℝ × Covariate p chi => (A z.2) ^ 2) := by
    simpa [pow_two] using hAcomp_meas.mul hAcomp_meas
  have hA_sq_int : Integrable (fun z : ℝ × Covariate p chi => (A z.2) ^ 2) PxiX :=
    (memLp_two_iff_integrable_sq hAcomp_meas.aestronglyMeasurable).mp hAcomp_memLp
  have hNz_sq_meas : Measurable (fun z : ℝ × Covariate p chi => (Nz z) ^ 2) := by
    simpa [pow_two] using hNz_meas.mul hNz_meas
  have hNz_sq_int : Integrable (fun z : ℝ × Covariate p chi => (Nz z) ^ 2) PxiX :=
    (memLp_two_iff_integrable_sq hNz_meas.aestronglyMeasurable).mp hN_memLp
  have hA_sq_real_le : (∫ z, (A z.2) ^ 2 ∂PxiX) ≤ 4 * L := by
    have hnonneg : 0 ≤ᶠ[ae PxiX] (fun z : ℝ × Covariate p chi => (A z.2) ^ 2) :=
      Filter.Eventually.of_forall (fun z => sq_nonneg (A z.2))
    rw [integral_eq_lintegral_of_nonneg_ae (μ := PxiX)
      (f := fun z : ℝ × Covariate p chi => (A z.2) ^ 2) hnonneg
      hA_sq_meas.aestronglyMeasurable]
    have hto := (ENNReal.toReal_le_toReal hA_snd_fin.ne ENNReal.ofReal_lt_top.ne).mpr hA_snd_le
    have hLreal : (ENNReal.ofReal L).toReal = L := ENNReal.toReal_ofReal hL.le
    simpa [hLreal] using hto
  have hNz_sq_real_le : (∫ z, (Nz z) ^ 2 ∂PxiX) ≤ 4 * sigma ^ 2 := by
    have hnonneg : 0 ≤ᶠ[ae PxiX] (fun z : ℝ × Covariate p chi => (Nz z) ^ 2) :=
      Filter.Eventually.of_forall (fun z => sq_nonneg (Nz z))
    rw [integral_eq_lintegral_of_nonneg_ae (μ := PxiX)
      (f := fun z : ℝ × Covariate p chi => (Nz z) ^ 2) hnonneg
      hNz_sq_meas.aestronglyMeasurable]
    have hto := (ENNReal.toReal_le_toReal hN_snd_fin.ne ENNReal.ofReal_lt_top.ne).mpr
      hNz_sq_lintegral_le
    have hsreal : (ENNReal.ofReal (sigma ^ 2)).toReal = sigma ^ 2 :=
      ENNReal.toReal_ofReal (sq_nonneg sigma)
    simpa [hsreal] using hto
  have h2EA_A_int : Integrable (fun z : ℝ × Covariate p chi => 2 * EA * A z.2) PxiX := by
    simpa [mul_assoc] using hAcomp_integrable.const_mul (2 * EA)
  have hconst_sq_int : Integrable (fun _ : ℝ × Covariate p chi => EA ^ 2) PxiX :=
    integrable_const (EA ^ 2)
  have hA2_sub_int : Integrable (fun z : ℝ × Covariate p chi =>
      (A z.2) ^ 2 - 2 * EA * A z.2) PxiX :=
    hA_sq_int.sub h2EA_A_int
  have hshiftA_expand : (fun z : ℝ × Covariate p chi => (A z.2 - EA) ^ 2) =
      fun z => ((A z.2) ^ 2 - 2 * EA * A z.2) + EA ^ 2 := by
    funext z
    ring
  have hshiftA_int : Integrable (fun z : ℝ × Covariate p chi => (A z.2 - EA) ^ 2) PxiX := by
    have hsum := hA2_sub_int.add hconst_sq_int
    have hfun : ((fun z : ℝ × Covariate p chi => (A z.2) ^ 2 - 2 * EA * A z.2) +
        fun _ : ℝ × Covariate p chi => EA ^ 2) =
        fun z => (A z.2 - EA) ^ 2 := by
      funext z
      simp only [Pi.add_apply]
      ring
    rwa [hfun] at hsum
  have hshiftA_eq : (∫ z, (A z.2 - EA) ^ 2 ∂PxiX) =
      (∫ z, (A z.2) ^ 2 ∂PxiX) - EA ^ 2 := by
    rw [hshiftA_expand]
    rw [integral_add hA2_sub_int hconst_sq_int]
    rw [integral_sub hA_sq_int h2EA_A_int]
    have hcint : (∫ _ : ℝ × Covariate p chi, EA ^ 2 ∂PxiX) = EA ^ 2 := by simp
    rw [hcint]
    rw [integral_const_mul]
    have hEAint : (∫ z, A z.2 ∂PxiX) = EA := rfl
    rw [hEAint]
    ring
  have hshiftA_le : (∫ z, (A z.2 - EA) ^ 2 ∂PxiX) ≤ ∫ z, (A z.2) ^ 2 ∂PxiX := by
    rw [hshiftA_eq]
    nlinarith [sq_nonneg EA]
  have hEA_N_int : Integrable (fun z : ℝ × Covariate p chi => EA * Nz z) PxiX :=
    hN_integrable.const_mul EA
  have hcross_shift_zero :
      (∫ z, (A z.2 - EA) * Nz z ∂PxiX) = 0 := by
    have hfun : (fun z : ℝ × Covariate p chi => (A z.2 - EA) * Nz z) =
        fun z => A z.2 * Nz z - EA * Nz z := by
      funext z
      ring
    rw [hfun, integral_sub hA_mul_N_int hEA_N_int]
    have hcint : (∫ z, EA * Nz z ∂PxiX) = EA * ∫ z, Nz z ∂PxiX := by
      rw [integral_const_mul]
    rw [hcint, hEAN_zero, hENz_zero]
    ring
  have hcross_shift_int :
      Integrable (fun z : ℝ × Covariate p chi => (A z.2 - EA) * Nz z) PxiX := by
    have hsub := hA_mul_N_int.sub hEA_N_int
    have hfun : ((fun z : ℝ × Covariate p chi => A z.2 * Nz z) -
        fun z => EA * Nz z) = fun z => (A z.2 - EA) * Nz z := by
      funext z
      simp only [Pi.sub_apply]
      ring
    rwa [hfun] at hsub
  have hcross2_int :
      Integrable (fun z : ℝ × Covariate p chi => 2 * ((A z.2 - EA) * Nz z)) PxiX := by
    simpa [mul_assoc] using hcross_shift_int.const_mul 2
  have hWshift_expand : (fun z : ℝ × Covariate p chi => (Wz z - EA) ^ 2) =
      fun z => ((A z.2 - EA) ^ 2 + 2 * ((A z.2 - EA) * Nz z)) + (Nz z) ^ 2 := by
    funext z
    rw [hWz_decomp z]
    ring
  have hshift_first_int :
      Integrable (fun z : ℝ × Covariate p chi =>
        (A z.2 - EA) ^ 2 + 2 * ((A z.2 - EA) * Nz z)) PxiX :=
    hshiftA_int.add hcross2_int
  have hWshift_integral :
      (∫ z, (Wz z - EA) ^ 2 ∂PxiX) =
        (∫ z, (A z.2 - EA) ^ 2 ∂PxiX) + 0 + ∫ z, (Nz z) ^ 2 ∂PxiX := by
    rw [hWshift_expand]
    rw [integral_add hshift_first_int hNz_sq_int]
    rw [integral_add hshiftA_int hcross2_int]
    have hcross2_zero :
        (∫ z, 2 * ((A z.2 - EA) * Nz z) ∂PxiX) = 0 := by
      rw [integral_const_mul, hcross_shift_zero, mul_zero]
    rw [hcross2_zero]
  have hvarP_le : (∫ z, (Wz z - EA) ^ 2 ∂PxiX) ≤ 4 * (L + sigma ^ 2) := by
    rw [hWshift_integral]
    nlinarith [hshiftA_le, hA_sq_real_le, hNz_sq_real_le]
  have hmw_eq : ∫ obs, normalizedLossDiff μ f g obs ∂cleanObservationLaw fstar PxiX =
      expectedNormalizedLossDiff μ fstar f g PxiX := rfl
  refine ⟨hr_pos, hW_memLp_ν, hW_integrable_ν, hmw_eq, ?_, ?_⟩
  · rw [hvar_map]
    rw [hmean_eq_EA]
    exact hvarP_le
  · have hvar_bound :
        (∫ obs, (normalizedLossDiff μ f g obs -
          ∫ obs, normalizedLossDiff μ f g obs ∂cleanObservationLaw fstar PxiX) ^ 2
          ∂cleanObservationLaw fstar PxiX) ≤ 4 * (L + sigma ^ 2) := by
      rw [hvar_map]
      rw [hmean_eq_EA]
      exact hvarP_le
    have hsqrt_le := Real.sqrt_le_sqrt hvar_bound
    have hsqrt_four : Real.sqrt (4 * (L + sigma ^ 2)) =
        2 * Real.sqrt (L + sigma ^ 2) := by
      rw [show 4 * (L + sigma ^ 2) = (4 : ℝ) * (L + sigma ^ 2) by ring,
        Real.sqrt_mul (x := (4 : ℝ)) (by norm_num) (L + sigma ^ 2)]
      norm_num
    simpa [hsqrt_four] using hsqrt_le
  /- @proof-region region.target-node.session.338e5ec964712f3d end -/

end

end Statlib.Imported

