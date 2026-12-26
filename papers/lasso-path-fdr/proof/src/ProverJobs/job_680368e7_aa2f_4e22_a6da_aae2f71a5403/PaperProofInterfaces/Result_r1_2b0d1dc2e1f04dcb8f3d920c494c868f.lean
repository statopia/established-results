import Lean
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Vocabulary
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.ProvedNodes
import ProverJobs.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e.Base

namespace PaperProofTasks.job_paper_f0bae735adf84e0d8c6b1da2d6fa035e

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open ProbabilityTheory
open scoped NNReal
noncomputable section

theorem paper_f0bae735adf84e0d8c6b1da2d6fa035e (delta eps : ℝ)
    (hDelta : 0 < delta) (hEpsPos : 0 < eps) (hEpsLt : eps < 1)
    (sigma : ℝ≥0) (hSigma : 0 < sigma) :
    StrictMonoOn (lassoQStar delta eps) (Set.Ioo 0 (lassoUStar delta eps))
:= by
  /- @proof-region region.root.44c41ec12180 begin -/
  obtain ⟨tau, hAnti, hTau⟩ := boundary_power_branch_df111cfb delta eps hDelta hEpsPos hEpsLt
  let P (t : ℝ) := lassoPhi (-t)
  let B (t : ℝ) := 1 - 2 * P t
  let H (t : ℝ) := (1 + t ^ 2) * P t - t * lassoPhiDensity t
  let D (t : ℝ) := (1 + t ^ 2) * B t + 2 * t * lassoPhiDensity t
  let f1 (t : ℝ) := B t / (P t * D t)
  let f2 (t : ℝ) := B t * H t / (P t * D t)
  have hScalar : StrictMonoOn f1 (Set.Ioi 0) ∧ StrictAntiOn f2 (Set.Ioi 0) :=
    boundary_scalar_monotonicities_88efc4de
  let μ := gaussianReal 0 1
  have hμPos (s : Set ℝ) (hs : 0 < MeasureTheory.volume s) : 0 < μ s := by
    have hv : (1 : ℝ≥0) ≠ 0 := by norm_num
    change 0 < gaussianReal 0 1 s
    rw [gaussianReal_apply 0 hv]
    apply (MeasureTheory.lintegral_pos_iff_support (measurable_gaussianPDF 0 1)).2
    rwa [support_gaussianPDF hv, MeasureTheory.Measure.restrict_apply_univ]
  have hμInterval (a b : ℝ) (hab : a < b) : 0 < μ (Set.Ioo a b) := by
    apply hμPos
    rw [Real.volume_Ioo]
    have hDiff : 0 < b - a := by linarith only [hab]
    positivity
  have hPval (t : ℝ) : P t = (μ (Set.Iic (-t))).toReal := by
    exact cdf_eq_real μ (-t)
  have hP (t : ℝ) : 0 < P t := by
    rw [hPval]
    apply ENNReal.toReal_pos _ (MeasureTheory.measure_lt_top μ _).ne
    have hSub : Set.Ioo (-t - 1) (-t) ⊆ Set.Iic (-t) := fun _ hx => hx.2.le
    exact ((hμInterval (-t - 1) (-t) (by linarith)).trans_le
      (MeasureTheory.measure_mono hSub)).ne'
  have hB (t : ℝ) (ht : 0 < t) : 0 < B t := by
    let A := Set.Iic (-t)
    let R := Set.Ici t
    let M := Set.Ioo (-t) t
    have hSymm : μ R = μ A := by
      have hMap : MeasureTheory.Measure.map (fun x : ℝ => -x) μ = μ := by
        simpa [μ] using (gaussianReal_map_neg (μ := 0) (v := 1))
      have hPre : (fun x : ℝ => -x) ⁻¹' A = R := by
        ext x
        change (-x ≤ -t) ↔ t ≤ x
        exact neg_le_neg_iff
      calc
        μ R = (MeasureTheory.Measure.map (fun x : ℝ => -x) μ) A := by
          rw [MeasureTheory.Measure.map_apply MeasurableNeg.measurable_neg (by
            change MeasurableSet (Set.Iic (-t)); measurability), hPre]
        _ = μ A := by rw [hMap]
    have hDisj : Disjoint A R := by
      apply Set.disjoint_left.2
      intro x hx hy
      change x ≤ -t at hx
      change t ≤ x at hy
      linarith only [ht, hx, hy]
    have hDisjM : Disjoint (A ∪ R) M := by
      apply Set.disjoint_left.2
      intro x hx hm
      change -t < x ∧ x < t at hm
      rcases hx with hx | hx
      · change x ≤ -t at hx
        exact (not_lt_of_ge hx) hm.1
      · change t ≤ x at hx
        exact (not_lt_of_ge hx) hm.2
    have hUpper : μ ((A ∪ R) ∪ M) ≤ 1 := by
      calc
        μ ((A ∪ R) ∪ M) ≤ μ Set.univ := MeasureTheory.measure_mono (by simp)
        _ = 1 := MeasureTheory.IsProbabilityMeasure.measure_univ
    have hUpperReal := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hUpper
    rw [MeasureTheory.measure_union hDisjM measurableSet_Ioo,
        ENNReal.toReal_add (MeasureTheory.measure_lt_top μ _).ne (MeasureTheory.measure_lt_top μ _).ne,
        MeasureTheory.measure_union hDisj measurableSet_Ici,
        ENNReal.toReal_add (MeasureTheory.measure_lt_top μ _).ne (MeasureTheory.measure_lt_top μ _).ne,
        hSymm, ENNReal.toReal_one] at hUpperReal
    have hMiddle : 0 < (μ M).toReal :=
      ENNReal.toReal_pos (hμInterval (-t) t (by linarith only [ht])).ne'
        (MeasureTheory.measure_lt_top μ _).ne
    change 0 < 1 - 2 * P t
    rw [hPval]
    change 0 < 1 - 2 * (μ A).toReal
    linarith only [hUpperReal, hMiddle]
  have hD (t : ℝ) (ht : 0 < t) : 0 < D t := by
    have hDensity : 0 < lassoPhiDensity t := gaussianPDFReal_pos 0 1 t (by norm_num)
    dsimp [D]
    have hBt := hB t ht
    positivity
  have hRatio (u : ℝ) (hu : u ∈ Set.Ioo 0 (lassoUStar delta eps)) :
      u / P (tau u) = 2 + (delta / eps) * f1 (tau u) - (2 / eps) * f2 (tau u) := by
    obtain ⟨ht, hRoot, _⟩ := hTau u hu
    let t := tau u
    change u / P t = 2 + (delta / eps) * f1 t - (2 / eps) * f2 t
    have hb := (hB t ht).ne'
    have hd := (hD t ht).ne'
    have hp := (hP t).ne'
    have he := hEpsPos.ne'
    have hCross : (lassoRisk eps t - delta) * B t = (1 - u) * (eps * D t) :=
      (div_eq_div_iff (mul_ne_zero he hd) hb).mp hRoot.2
    have hRisk : lassoRisk eps t = 2 * H t + eps * D t := by
      dsimp [lassoRisk, H, D, B, P]
      ring
    rw [hRisk] at hCross
    have hu' : u = 2 * P t + B t * (delta - 2 * H t) / (eps * D t) := by
      have hBval : B t = 1 - 2 * P t := rfl
      have hSub : u - 2 * P t = B t * (delta - 2 * H t) / (eps * D t) := by
        apply (eq_div_iff (mul_ne_zero he hd)).2
        nlinarith only [hCross, congrArg (fun x : ℝ => x * (eps * D t)) hBval]
      linarith only [hSub]
    conv_lhs => rw [hu']
    dsimp [f1, f2]
    field_simp [hp, he, hd]
    <;> ring
  let C := 2 * (1 - eps)
  have hC : 0 < C := by dsimp [C]; linarith
  have hQ (u : ℝ) (hu : u ∈ Set.Ioo 0 (lassoUStar delta eps)) :
      lassoQStar delta eps u = C / (C + eps * (u / P (tau u))) := by
    obtain ⟨_, _, hFinite⟩ := hTau u hu
    have hNotTop : (tau u : EReal) ≠ ⊤ := by simp
    unfold lassoQStar
    simp only [hFinite, hNotTop, if_false, EReal.toReal_coe]
    change C * P (tau u) / (C * P (tau u) + eps * u) = _
    have hpu := hP (tau u)
    have huPos : 0 < u := hu.1
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    field_simp [hpu.ne']
    <;> ring
  intro u hu v hv huv
  have htu : tau u ∈ Set.Ioi 0 := (hTau u hu).1
  have htv : tau v ∈ Set.Ioi 0 := (hTau v hv).1
  have htOrder := hAnti hu hv huv
  have h1 := hScalar.1 htv htu htOrder
  have h2 := hScalar.2 htv htu htOrder
  have hOrder : v / P (tau v) < u / P (tau u) := by
    rw [hRatio u hu, hRatio v hv]
    have h1' := mul_lt_mul_of_pos_left h1 (div_pos hDelta hEpsPos)
    have h2' := mul_lt_mul_of_pos_left h2 (div_pos (by norm_num : (0 : ℝ) < 2) hEpsPos)
    linarith
  rw [hQ u hu, hQ v hv]
  have hvPos : 0 < v := hv.1
  have hpv := hP (tau v)
  exact div_lt_div_of_pos_left hC (by positivity)
    (add_lt_add_right (mul_lt_mul_of_pos_left hOrder hEpsPos) C)
  /- @proof-region region.root.44c41ec12180 end -/

end

end Statlib.Imported

