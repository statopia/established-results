import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem gaussian_partition_failure_arbitrarily_small_14dbea3f : ∀ (L eps : ℝ) (hL_pos : 0 < L) (hL_le : L ≤ 1) (heps : 0 < eps)
    (delta : ℝ≥0∞) (hdelta : 0 < delta),
    ∃ m : ℕ, 1 ≤ m ∧
      (ProbabilityTheory.gaussianReal 0 1
        (Set.Iic (Real.sqrt (2 * Real.log (Real.exp 1 / (L / (m : ℝ)))) - eps))) ^ m < delta := by
  /- @proof-region region.target-node.session.fa8fa0e884c2c0c9 begin -/
  intro L eps hL_pos hL_le heps delta hdelta
  let γ := gaussianReal 0 1
  let p (m : ℕ) := Real.sqrt (2 * Real.log (Real.exp 1 / (L / (m : ℝ))))
  let a := eps / 2
  let c := (Real.sqrt (2 * Real.pi))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have htail (z : ℝ) (hz : eps ≤ z) :
      a * (c * Real.exp (-(z - a)^2 / 2)) ≤ γ.real (Set.Ioi (z - eps)) := by
    let s := Set.Ioc (z - eps) (z - a)
    let d := c * Real.exp (-(z - a)^2 / 2)
    have hsv : volume s = ENNReal.ofReal a := by
      dsimp [s]
      rw [Real.volume_Ioc]
      congr 1
      dsimp [a]
      ring
    have hs : MeasurableSet s := measurableSet_Ioc
    have hconst : IntegrableOn (fun _ : ℝ => d) s volume :=
      integrableOn_const (by rw [hsv]; simp) (by simp)
    have hpoint (x : ℝ) (hx : x ∈ s) : d ≤ gaussianPDFReal 0 1 x := by
      have hx' : z - eps < x ∧ x ≤ z - a := hx
      have hx0 : 0 ≤ x := by linarith [hx'.1]
      have hsq : x ^ 2 ≤ (z - a) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx'.2) (show 0 ≤ z - a + x by linarith [hx'.2])]
      rw [gaussianPDFReal_def]
      simp only [NNReal.coe_one, mul_one, sub_zero]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
    calc
      a * (c * Real.exp (-(z - a)^2 / 2)) = ∫ x in s, d := by
        rw [setIntegral_const]
        change a * d = (volume s).toReal * d
        rw [hsv, ENNReal.toReal_ofReal ha.le]
      _ ≤ ∫ x in s, gaussianPDFReal 0 1 x :=
        setIntegral_mono_on hconst (integrable_gaussianPDFReal 0 1).integrableOn hs hpoint
      _ = γ.real s := by
        change (∫ x in s, gaussianPDFReal 0 1 x) = (gaussianReal 0 1 s).toReal
        rw [gaussianReal_apply 0 (by norm_num : (1 : ℝ≥0) ≠ 0), gaussianPDF_def]
        exact integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall (gaussianPDFReal_nonneg 0 1))
          ((integrable_gaussianPDFReal 0 1).integrableOn :
            IntegrableOn (gaussianPDFReal 0 1) s volume).aestronglyMeasurable
      _ ≤ γ.real (Set.Ioi (z - eps)) := measureReal_mono (fun _ hx => hx.1)
  change ∃ m : ℕ, 1 ≤ m ∧ (γ (Set.Iic (p m - eps))) ^ m < delta
  have hfin (s : Set ℝ) : γ s ≠ ⊤ := measure_ne_top _ _
  by_cases hd : delta = ⊤
  · exact ⟨1, le_rfl, hd ▸ lt_top_iff_ne_top.mpr (ENNReal.pow_ne_top (hfin _))⟩
  have hdpos : 0 < delta.toReal := ENNReal.toReal_pos (ne_of_gt hdelta) hd
  let K := a * c * L * Real.exp (-1 - a ^ 2 / 2)
  have hK : 0 < K := by dsimp [K]; positivity
  let T := 1 + |Real.log delta.toReal|
  have hT : 0 < T := by dsimp [T]; positivity
  let R := eps + 1 + T / (K * a)
  have hR : eps < R := by
    dsimp only [R]
    linarith [div_pos hT (mul_pos hK ha)]
  obtain ⟨m, hm⟩ := exists_nat_gt (Real.exp (R ^ 2 / 2))
  have hm0 : 0 < (m : ℝ) := (Real.exp_pos _).trans hm
  have hm1 : 1 ≤ m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm0
  let b := Real.exp 1 / (L / (m : ℝ))
  have hb : 0 < b := by dsimp [b]; positivity
  have hbLog : Real.log b = 1 + Real.log (m : ℝ) - Real.log L := by
    dsimp only [b]
    rw [Real.log_div (Real.exp_pos _).ne' (div_pos hL_pos hm0).ne', Real.log_exp,
      Real.log_div hL_pos.ne' hm0.ne']
    ring
  have hmLog : R ^ 2 / 2 ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos _) hm.le
    rwa [Real.log_exp] at h
  have hlogL : Real.log L ≤ 0 := Real.log_nonpos hL_pos.le hL_le
  have hbLog0 : 0 ≤ 2 * Real.log b := by linarith [sq_nonneg R]
  have hpSq : p m ^ 2 = 2 * Real.log b := Real.sq_sqrt hbLog0
  have hp0 : 0 ≤ p m := Real.sqrt_nonneg _
  have hRp : R ≤ p m := by
    by_contra! h
    have hpos : 0 < R := heps.trans hR
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < R + p m by linarith)]
  let u := p m - eps
  let q := γ.real (Set.Ioi u)
  have hq : a * (c * Real.exp (-(p m - a)^2 / 2)) ≤ q :=
    htail (p m) (hR.le.trans hRp)
  have harg : -(p m - a)^2 / 2 = (-Real.log b) + (a * p m - a^2 / 2) := by
    nlinarith only [hpSq]
  have hfactor : (m : ℝ) * (a * (c * Real.exp (-(p m - a)^2 / 2))) =
      K * Real.exp (a * p m) := by
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log hb]
    have hmb : (m : ℝ) * b⁻¹ = L * (Real.exp 1)⁻¹ := by
      dsimp only [b]
      field_simp
    calc
      _ = a * c * ((m : ℝ) * b⁻¹) * Real.exp (a * p m - a^2 / 2) := by ring
      _ = K * Real.exp (a * p m) := by
        rw [hmb, ← Real.exp_neg, Real.exp_sub]
        dsimp only [K]
        rw [Real.exp_sub]
        ring
  have hqLower : K * Real.exp (a * p m) ≤ (m : ℝ) * q :=
    hfactor ▸ mul_le_mul_of_nonneg_left hq hm0.le
  have hTR : T / (K * a) ≤ p m := by
    dsimp only [R] at hRp
    linarith
  have hTp : T ≤ p m * (K * a) := (div_le_iff₀ (mul_pos hK ha)).mp hTR
  have hTq : T ≤ (m : ℝ) * q := by
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a * p m)) hK.le
    calc
      T ≤ p m * (K * a) := hTp
      _ ≤ K * Real.exp (a * p m) := by nlinarith only [hh, hK]
      _ ≤ (m : ℝ) * q := hqLower
  have hreal : (γ.real (Set.Iic u)) ^ m < delta.toReal := by
    have hcomp : q = 1 - γ.real (Set.Iic u) := by
      dsimp only [q]
      rw [← Set.compl_Iic]
      exact probReal_compl_eq_one_sub measurableSet_Iic
    have hbase : γ.real (Set.Iic u) ≤ Real.exp (-q) := by
      linarith [Real.add_one_le_exp (-q)]
    calc
      _ ≤ (Real.exp (-q)) ^ m := pow_le_pow_left₀ measureReal_nonneg hbase _
      _ = Real.exp (-((m : ℝ) * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ < delta.toReal := by
        rw [← Real.exp_log hdpos]
        apply Real.exp_lt_exp.mpr
        have h : -Real.log delta.toReal ≤ |Real.log delta.toReal| := neg_le_abs _
        dsimp only [T] at hTq
        linarith
  refine ⟨m, hm1, (ENNReal.toReal_lt_toReal (ENNReal.pow_ne_top (hfin _)) hd).mp ?_⟩
  rwa [ENNReal.toReal_pow]
  /- @proof-region region.target-node.session.fa8fa0e884c2c0c9 end -/

end Statlib.Imported

