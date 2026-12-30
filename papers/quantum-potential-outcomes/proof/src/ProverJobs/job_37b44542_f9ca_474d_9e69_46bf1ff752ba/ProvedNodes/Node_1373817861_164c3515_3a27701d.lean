import Lean
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Vocabulary
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Base

namespace PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ATETrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ATETrial))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.ATETrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem ate_gaussian_wald_coverage_164c3515 : ∀ {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (H W : (k : ℕ) → Ω k → ℝ) (D : ℕ → ℝ)
    (hH : ∀ k : ℕ, Measurable (H k))
    (hW : ∀ k : ℕ, Measurable (W k))
    (hWpos : Tendsto (fun k : ℕ => (P k).toMeasure.real {ω : Ω k | 0 < W k ω})
      atTop (𝓝 (1 : ℝ)))
    (q : NNReal) (hqpos : 0 < q) (hqle : q ≤ 1)
    (hNormal : ateNormalLimit P (fun k ω => (H k ω - D k) / Real.sqrt (W k ω)) q),
    ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
      let z := sInf {x : ℝ | 1 - alpha / 2 ≤ ateGaussianCDF 1 x}
      let coverage := fun k : ℕ => (P k).toMeasure.real {ω : Ω k |
        D k ∈ Icc (H k ω - z * Real.sqrt (W k ω)) (H k ω + z * Real.sqrt (W k ω))}
      let coverageLimit := 2 * ateGaussianCDF 1 (z / Real.sqrt (q : ℝ)) - 1
      Tendsto coverage atTop (𝓝 coverageLimit) ∧
        1 - alpha ≤ coverageLimit ∧ (q = 1 → coverageLimit = 1 - alpha) := by
  /- @proof-region region.target-node.session.7450465859315aa4 begin -/
  intro Ω m P H W D hH hW hWpos q hqpos hqle hNormal alpha ha0 ha1
  dsimp only
  let z : ℝ := sInf {x : ℝ | 1 - alpha / 2 ≤ ateGaussianCDF 1 x}
  let T (k : ℕ) (ω : Ω k) : ℝ := (H k ω - D k) / Real.sqrt (W k ω)
  have hT (k : ℕ) : Measurable (T k) := by fun_prop
  have hcont (v : NNReal) (hv : v ≠ 0) : Continuous (ateGaussianCDF v) := by
    simpa only [cdf_eq_real, ateGaussianCDF] using
      Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms
        (gaussianReal 0 v) inferInstance (noAtoms_gaussianReal hv)
  have htop : Tendsto (ateGaussianCDF 1) atTop (𝓝 1) := by
    have he : (fun x : ℝ => (cdf (gaussianReal 0 1) x : ℝ)) = ateGaussianCDF 1 := by
      funext x
      exact cdf_eq_real _ _
    have ht : Tendsto (fun x : ℝ => (cdf (gaussianReal 0 1) x : ℝ)) atTop (𝓝 1) :=
      tendsto_cdf_atTop _
    rwa [he] at ht
  have hmono : Monotone (ateGaussianCDF 1) := by
    intro x y hxy
    unfold ateGaussianCDF
    exact measureReal_mono (fun t ht => le_trans ht hxy) (measure_ne_top _ _)
  have hsymm (x : ℝ) : ateGaussianCDF 1 (-x) = 1 - ateGaussianCDF 1 x := by
    letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal (by norm_num)
    have hm : Measure.map (fun t : ℝ => -t) (gaussianReal 0 1) = gaussianReal 0 1 := by
      simpa only [neg_zero] using (gaussianReal_map_neg (μ := 0) (v := 1))
    have hp : (fun t : ℝ => -t) ⁻¹' Iio (-x) = (Iic x)ᶜ := by
      ext t
      change (-t < -x) ↔ ¬ t ≤ x
      simp [not_le]
    have he : (gaussianReal 0 1).real (Iio (-x)) = (gaussianReal 0 1).real (Iic x)ᶜ := by
      simp only [measureReal_def]
      have hmap := Measure.map_apply (μ := gaussianReal 0 1) (f := fun t : ℝ => -t)
        (by fun_prop) (measurableSet_Iio (a := -x))
      rw [hm, hp] at hmap
      rw [hmap]
    have hc := measureReal_add_measureReal_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := x))
    have he' := measureReal_congr (μ := gaussianReal 0 1) (Iio_ae_eq_Iic (a := -x))
    change (gaussianReal 0 1).real (Iic (-x)) = 1 - (gaussianReal 0 1).real (Iic x)
    rw [← he', he]
    simpa using (show (gaussianReal 0 1).real (Iic x)ᶜ =
        (gaussianReal 0 1).real univ - (gaussianReal 0 1).real (Iic x) by linarith)
  have hz : ateGaussianCDF 1 z = 1 - alpha / 2 := by
    let S : Set ℝ := {x | 1 - alpha / 2 ≤ ateGaussianCDF 1 x}
    have hclosed : IsClosed S := isClosed_le continuous_const (hcont 1 (by norm_num))
    have hne : S.Nonempty := by
      obtain ⟨x, hx⟩ := (htop.eventually_const_lt (show 1 - alpha / 2 < 1 by linarith)).exists
      exact ⟨x, hx.le⟩
    have hb : BddBelow S := by
      refine ⟨0, ?_⟩
      intro x hx
      change 1 - alpha / 2 ≤ ateGaussianCDF 1 x at hx
      by_contra! hneg
      have hzero := hsymm 0
      rw [neg_zero] at hzero
      linarith [hmono hneg.le]
    have hmem : z ∈ S := hclosed.csInf_mem hne hb
    change 1 - alpha / 2 ≤ ateGaussianCDF 1 z at hmem
    apply le_antisymm _ hmem
    by_contra! hstrict
    have hn := (hcont 1 (by norm_num)).continuousAt.tendsto.eventually_const_lt hstrict
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    have hh : z - ε / 2 ∈ Metric.ball z ε := by
      change dist (z - ε / 2) z < ε
      rw [Real.dist_eq, show z - ε / 2 - z = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]
      linarith
    have hx : z - ε / 2 ∈ S := by
      change 1 - alpha / 2 ≤ ateGaussianCDF 1 (z - ε / 2)
      exact (show 1 - alpha / 2 < ateGaussianCDF 1 (z - ε / 2) from hball hh).le
    have hh' : z ≤ z - ε / 2 := csInf_le hb hx
    linarith
  have hzpos : 0 < z := by
    have hzero := hsymm 0
    rw [neg_zero] at hzero
    by_contra! hn
    have h := hmono hn
    linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hqRle : (q : ℝ) ≤ 1 := by exact_mod_cast hqle
  have hspos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.2 hqR
  have hsle : Real.sqrt (q : ℝ) ≤ 1 := by
    nlinarith [Real.sq_sqrt hqR.le]
  have hscale (x : ℝ) : ateGaussianCDF q x = ateGaussianCDF 1 (x / Real.sqrt (q : ℝ)) := by
    let s := Real.sqrt (q : ℝ)
    have hvar : (⟨s ^ 2, sq_nonneg s⟩ : NNReal) = q := by
      ext
      exact Real.sq_sqrt hqR.le
    have hm : Measure.map (fun t : ℝ => t * s) (gaussianReal 0 1) = gaussianReal 0 q := by
      simpa only [mul_zero, mul_one, hvar] using
        (gaussianReal_map_mul_const (μ := 0) (v := 1) s)
    have hp : (fun t : ℝ => t * s) ⁻¹' Iic x = Iic (x / s) := by
      ext t
      exact (le_div_iff₀ hspos).symm
    have hmap := Measure.map_apply (μ := gaussianReal 0 1) (f := fun t : ℝ => t * s)
      (by fun_prop) (measurableSet_Iic (a := x))
    rw [hm, hp] at hmap
    exact congrArg ENNReal.toReal hmap
  change Tendsto (fun k => (P k).toMeasure.real {ω : Ω k |
      D k ∈ Icc (H k ω - z * Real.sqrt (W k ω)) (H k ω + z * Real.sqrt (W k ω))})
      atTop (𝓝 (2 * ateGaussianCDF 1 (z / Real.sqrt (q : ℝ)) - 1)) ∧
    1 - alpha ≤ 2 * ateGaussianCDF 1 (z / Real.sqrt (q : ℝ)) - 1 ∧
      (q = 1 → 2 * ateGaussianCDF 1 (z / Real.sqrt (q : ℝ)) - 1 = 1 - alpha)
  refine ⟨?_, ?_, ?_⟩
  · have hlt (x : ℝ) : Tendsto (fun k => (P k).toMeasure.real {ω | T k ω < x})
        atTop (𝓝 (ateGaussianCDF q x)) := by
      refine Metric.tendsto_nhds.mpr ?_
      intro ε hε
      have hc : Tendsto (ateGaussianCDF q) (𝓝 x) (𝓝 (ateGaussianCDF q x)) :=
        (hcont q hqpos.ne').continuousAt
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.eventually_const_lt
        (show ateGaussianCDF q x - ε < ateGaussianCDF q x by linarith))
      let y := x - δ / 2
      have hy : y < x := by dsimp [y]; linarith
      have hyd : y ∈ Metric.ball x δ := by
        change dist y x < δ
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy)]
        dsimp [y]
        linarith
      have hycdf : ateGaussianCDF q x - ε < ateGaussianCDF q y := hball hyd
      have hl := (hNormal y).eventually_const_lt hycdf
      have hu := (hNormal x).eventually_lt_const
        (show ateGaussianCDF q x < ateGaussianCDF q x + ε by linarith)
      filter_upwards [hl, hu] with k hk₁ hk₂
      change ateGaussianCDF q x - ε < (P k).toMeasure.real {ω | T k ω ≤ y} at hk₁
      change (P k).toMeasure.real {ω | T k ω ≤ x} < ateGaussianCDF q x + ε at hk₂
      have hb₁ : (P k).toMeasure.real {ω | T k ω ≤ y} ≤ (P k).toMeasure.real {ω | T k ω < x} :=
        measureReal_mono (fun _ ht => lt_of_le_of_lt ht hy) (measure_ne_top _ _)
      have hb₂ : (P k).toMeasure.real {ω | T k ω < x} ≤ (P k).toMeasure.real {ω | T k ω ≤ x} :=
        measureReal_mono (fun ω ht => show T k ω ≤ x from le_of_lt ht) (measure_ne_top _ _)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    let A (k : ℕ) : Set (Ω k) := {ω |
      D k ∈ Icc (H k ω - z * Real.sqrt (W k ω)) (H k ω + z * Real.sqrt (W k ω))}
    let B (k : ℕ) : Set (Ω k) := {ω | T k ω ∈ Icc (-z) z}
    let G (k : ℕ) : Set (Ω k) := {ω | 0 < W k ω}
    have hB (k : ℕ) : (P k).toMeasure.real (B k) =
        (P k).toMeasure.real {ω | T k ω ≤ z} - (P k).toMeasure.real {ω | T k ω < -z} := by
      have he : B k = {ω | T k ω ≤ z} \ {ω | T k ω < -z} := by
        ext ω
        change (-z ≤ T k ω ∧ T k ω ≤ z) ↔ (T k ω ≤ z ∧ ¬ T k ω < -z)
        simp only [not_lt, and_comm]
      rw [he]
      exact measureReal_diff (fun ω h => le_of_lt (lt_trans h (by linarith : -z < z)))
        (measurableSet_Iio.preimage (hT k)) (measure_ne_top _ _)
    have hcentral : Tendsto (fun k => (P k).toMeasure.real (B k)) atTop
        (𝓝 (2 * ateGaussianCDF 1 (z / Real.sqrt (q : ℝ)) - 1)) := by
      have he : ateGaussianCDF q z - ateGaussianCDF q (-z) =
          2 * ateGaussianCDF 1 (z / Real.sqrt (q : ℝ)) - 1 := by
        rw [hscale, hscale, neg_div, hsymm]
        ring
      rw [← he]
      simpa only [hB] using (hNormal z).sub (hlt (-z))
    have hbad : Tendsto (fun k => (P k).toMeasure.real (G k)ᶜ) atTop (𝓝 0) := by
      have he (k : ℕ) : (P k).toMeasure.real (G k)ᶜ = 1 - (P k).toMeasure.real (G k) := by
        have hmG : MeasurableSet (G k) := measurableSet_Ioi.preimage (hW k)
        rw [measureReal_compl hmG]
        simp
      simpa only [he, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hWpos
    have hclose (k : ℕ) : dist ((P k).toMeasure.real (A k)) ((P k).toMeasure.real (B k)) ≤
        (P k).toMeasure.real (G k)ᶜ := by
      have hmA : MeasurableSet (A k) := by
        change MeasurableSet ({ω | H k ω - z * Real.sqrt (W k ω) ≤ D k} ∩
          {ω | D k ≤ H k ω + z * Real.sqrt (W k ω)})
        exact (measurableSet_le (by fun_prop) (by fun_prop)).inter
          (measurableSet_le (by fun_prop) (by fun_prop))
      have hmB : MeasurableSet (B k) := measurableSet_Icc.preimage (hT k)
      have hsub : symmDiff (A k) (B k) ⊆ (G k)ᶜ := by
        intro ω hω hgood
        have hpos := Real.sqrt_pos.2 (show 0 < W k ω from hgood)
        have he : ω ∈ A k ↔ ω ∈ B k := by
          change (_ ≤ D k ∧ D k ≤ _) ↔ -z ≤ (_ / _) ∧ (_ / _) ≤ z
          rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
          simp only [neg_mul]
          constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
        rw [Set.mem_symmDiff] at hω
        rcases hω with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · exact hb (he.mp ha)
        · exact ha (he.mpr hb)
      rw [Real.dist_eq]
      exact (abs_measureReal_sub_le_measureReal_symmDiff hmA.nullMeasurableSet
        hmB.nullMeasurableSet).trans (measureReal_mono hsub (measure_ne_top _ _))
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hε' : 0 < ε / 2 := by positivity
    filter_upwards [hbad.eventually_lt_const hε', Metric.tendsto_nhds.mp hcentral _ hε']
      with k hk₁ hk₂
    exact lt_of_le_of_lt (dist_triangle _ ((P k).toMeasure.real (B k)) _)
      (by linarith [hclose k])
  · have hzle : z ≤ z / Real.sqrt (q : ℝ) := by
      apply (le_div_iff₀ hspos).2
      nlinarith
    linarith [hmono hzle]
  · intro hq
    simp [hq, hz]
    <;> ring
  /- @proof-region region.target-node.session.7450465859315aa4 end -/

end

end Statlib.Imported

