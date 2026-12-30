import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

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
theorem gaussian_wald_coverage_ee403bc3 : ∀ {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (P : (k : ℕ) → ProbabilityMeasure (Ω k))
    (U R : (k : ℕ) → Ω k → ℝ)
    (hU : ∀ k : ℕ, Measurable (U k))
    (hR : ∀ k : ℕ, Measurable (R k))
    (hR_nonneg : ∀ k : ℕ, ∀ᵐ ω ∂((P k).toMeasure), 0 ≤ R k ω)
    (hR_zero : Tendsto (fun k : ℕ => (P k).toMeasure.real {ω : Ω k | R k ω = 0})
      atTop (𝓝 0))
    (r : ℝ) (hr_pos : 0 < r) (hr_le_one : r ≤ 1)
    (hCDF : cltNormalLimit P (fun k ω => U k ω / R k ω) (Real.toNNReal r)),
    ∀ alpha : ℝ, 0 < alpha → alpha < 1 →
      let z := sInf {x : ℝ | 1 - alpha / 2 ≤ cltGaussianCDF 1 x}
      let coverage := fun k : ℕ => (P k).toMeasure.real
        {ω : Ω k | -z * R k ω ≤ U k ω ∧ U k ω ≤ z * R k ω}
      let coverageLimit := 2 * cltGaussianCDF 1 (z / Real.sqrt r) - 1
      Tendsto coverage atTop (𝓝 coverageLimit) ∧ 1 - alpha ≤ coverageLimit := by
  /- @proof-region region.target-node.session.373f83afe998a1fb begin -/
  intro Ω hΩ P U R hU hR hR_nonneg hR_zero r hr_pos hr_le_one hCDF alpha ha ha1
  intro z coverage coverageLimit
  have hr0 : Real.toNNReal r ≠ 0 := by
    intro h
    have h' : (Real.toNNReal r : ℝ) = 0 := by rw [h]; simp
    rw [show (Real.toNNReal r : ℝ) = r by simp [hr_pos.le]] at h'
    exact hr_pos.ne' h'
  have hs : 0 < Real.sqrt r := by positivity
  have hstd : ∀ x, cdf (gaussianReal 0 1) x = cltGaussianCDF 1 x :=
    fun x => cdf_eq_real _ x
  have hcdf : ∀ v : NNReal, ∀ x, cdf (gaussianReal 0 v) x = cltGaussianCDF v x :=
    fun v x => cdf_eq_real _ x
  have hcont : ∀ v : NNReal, v ≠ 0 → Continuous (cltGaussianCDF v) := by
    intro v hv
    rw [← funext (hcdf v)]
    exact Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms _ inferInstance
      (noAtoms_gaussianReal hv)
  have hmono : StrictMono (cltGaussianCDF 1) := by
    intro a b hab
    have hsupport : Function.support (gaussianPDF 0 1) = univ := by
      ext x
      simp
    have hpos : 0 < (gaussianReal 0 1) (Ioc a b) := by
      rw [gaussianReal_apply 0 one_ne_zero, setLIntegral_pos_iff (measurable_gaussianPDF 0 1),
        hsupport, univ_inter, Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have hd : Iic b \ Iic a = Ioc a b := by
      ext x
      simp [and_comm]
    have hdiff := measureReal_diff (μ := gaussianReal 0 1)
      (show Iic a ⊆ Iic b from fun x hx => le_trans hx hab.le) measurableSet_Iic
    rw [hd] at hdiff
    have hp : 0 < (gaussianReal 0 1).real (Ioc a b) :=
      ENNReal.toReal_pos hpos.ne' (by finiteness)
    change (gaussianReal 0 1).real (Iic a) < (gaussianReal 0 1).real (Iic b)
    linarith
  have hsym : ∀ x : ℝ, cltGaussianCDF 1 (-x) = 1 - cltGaussianCDF 1 x := by
    intro x
    letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
    have hmap : Measure.map (fun y : ℝ => -y) (gaussianReal 0 1) = gaussianReal 0 1 := by
      rw [gaussianReal_map_neg, neg_zero]
    have hp : (fun y : ℝ => -y) ⁻¹' Iic (-x) = Ici x := by
      ext y
      simp
    have hm : Measurable (fun y : ℝ => -y) := measurable_id.neg
    have h := Measure.map_apply (μ := gaussianReal 0 1) hm (measurableSet_Iic (a := -x))
    rw [hmap, hp] at h
    change (gaussianReal 0 1).real (Iic (-x)) = 1 - (gaussianReal 0 1).real (Iic x)
    have heq : (gaussianReal 0 1).real (Ici x) = (gaussianReal 0 1).real (Ioi x) := by
      apply measureReal_congr
      have hn : ∀ᵐ y ∂gaussianReal 0 1, y ≠ x := by
        rw [ae_iff]
        simp
      filter_upwards [hn] with y hy
      exact propext ⟨fun h => lt_of_le_of_ne h (Ne.symm hy), le_of_lt⟩
    have hc := measureReal_compl (μ := gaussianReal 0 1) (measurableSet_Iic (a := x))
    rw [show (Iic x)ᶜ = Ioi x by ext y; simp] at hc
    change ((gaussianReal 0 1) (Iic (-x))).toReal = _
    rw [h]
    change (gaussianReal 0 1).real (Ici x) = _
    rw [heq, hc]
    simp
  have hscale : ∀ x : ℝ, cltGaussianCDF (Real.toNNReal r) x =
      cltGaussianCDF 1 (x / Real.sqrt r) := by
    intro x
    have hmap : Measure.map (fun y : ℝ => Real.sqrt r * y) (gaussianReal 0 1) =
        gaussianReal 0 (Real.toNNReal r) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      congr 1
      apply Subtype.ext
      change (Real.sqrt r) ^ 2 = (Real.toNNReal r : ℝ)
      simp [Real.sq_sqrt hr_pos.le, hr_pos.le]
    have hp : (fun y : ℝ => Real.sqrt r * y) ⁻¹' Iic x = Iic (x / Real.sqrt r) := by
      ext y
      change Real.sqrt r * y ≤ x ↔ y ≤ x / Real.sqrt r
      rw [le_div_iff₀ hs, mul_comm]
    have hm : Measurable (fun y : ℝ => Real.sqrt r * y) := measurable_const.mul measurable_id
    unfold cltGaussianCDF Measure.real
    rw [← hmap, Measure.map_apply hm measurableSet_Iic, hp]
  have ht : Tendsto (cltGaussianCDF 1) atTop (𝓝 1) := by
    rw [← funext hstd]
    exact tendsto_cdf_atTop _
  have hhalf : cltGaussianCDF 1 0 = 1 / 2 := by
    have h := hsym 0
    rw [neg_zero] at h
    linarith
  obtain ⟨b, hb⟩ := (ht.eventually (eventually_gt_nhds (show 1 - alpha / 2 < 1 by linarith))).exists
  have hbpos : 0 < b := by
    by_contra! hn
    have hh := hmono.monotone hn
    rw [hhalf] at hh
    linarith
  have htarget : 1 - alpha / 2 ∈ Ioo (cltGaussianCDF 1 0) (cltGaussianCDF 1 b) := by
    rw [hhalf]
    exact ⟨by linarith, hb⟩
  obtain ⟨q, hq, hqeq⟩ := intermediate_value_Ioo hbpos.le (hcont 1 one_ne_zero).continuousOn htarget
  have hzq : z = q := by
    change sInf {x : ℝ | 1 - alpha / 2 ≤ cltGaussianCDF 1 x} = q
    rw [show {x : ℝ | 1 - alpha / 2 ≤ cltGaussianCDF 1 x} = Ici q by
      ext x
      change 1 - alpha / 2 ≤ cltGaussianCDF 1 x ↔ q ≤ x
      rw [← hqeq]
      exact hmono.le_iff_le, csInf_Ici]
  have hz : 0 < z := hzq ▸ hq.1
  have hzCDF : cltGaussianCDF 1 z = 1 - alpha / 2 := hzq.symm ▸ hqeq
  refine ⟨?_, ?_⟩
  · let X (k : ℕ) (ω : Ω k) := U k ω / R k ω
    let B (k : ℕ) := {ω : Ω k | -z ≤ X k ω ∧ X k ω ≤ z}
    let F (x : ℝ) := cltGaussianCDF (Real.toNNReal r) x
    have hX (k : ℕ) : Measurable (X k) := (hU k).div (hR k)
    have hlt (x : ℝ) : Tendsto (fun k => (P k).toMeasure.real {ω | X k ω < x}) atTop (𝓝 (F x)) := by
      rw [tendsto_order]
      constructor
      · intro a ha'
        have hnear : ∀ᶠ y in 𝓝 x, a < F y :=
          (hcont _ hr0).continuousAt.eventually (eventually_gt_nhds ha')
        obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhds_iff.mp hnear
        let y := x - δ / 2
        have hy : y < x := by dsimp [y]; linarith
        have hym : y ∈ Metric.ball x δ := by
          change dist y x < δ
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hy)]
          dsimp [y]
          linarith
        have hay : a < F y := hδ' hym
        filter_upwards [(hCDF y).eventually (eventually_gt_nhds hay)] with k hk
        exact lt_of_lt_of_le hk (measureReal_mono (fun ω hω => lt_of_le_of_lt hω hy))
      · intro b hb'
        filter_upwards [(hCDF x).eventually (eventually_lt_nhds hb')] with k hk
        have hsub : {ω : Ω k | X k ω < x} ⊆ {ω : Ω k | X k ω ≤ x} :=
          fun ω hω => show X k ω ≤ x from le_of_lt (show X k ω < x from hω)
        exact lt_of_le_of_lt (measureReal_mono (μ := (P k).toMeasure) hsub) hk
    have hB : Tendsto (fun k => (P k).toMeasure.real (B k)) atTop (𝓝 coverageLimit) := by
      have heq (k : ℕ) : (P k).toMeasure.real (B k) =
          (P k).toMeasure.real {ω | X k ω ≤ z} - (P k).toMeasure.real {ω | X k ω < -z} := by
        have hd : {ω : Ω k | X k ω ≤ z} \ {ω : Ω k | X k ω < -z} = B k := by
          ext ω
          simp [B, and_comm]
        rw [← hd]
        have hsub : {ω : Ω k | X k ω < -z} ⊆ {ω : Ω k | X k ω ≤ z} := by
          intro ω hω
          change X k ω < -z at hω
          change X k ω ≤ z
          linarith
        exact measureReal_diff (μ := (P k).toMeasure) hsub (measurableSet_lt (hX k) measurable_const)
      have hlim : F z - F (-z) = coverageLimit := by
        dsimp [F, coverageLimit]
        rw [hscale, hscale, neg_div, hsym]
        ring
      rw [← hlim]
      exact ((hCDF z).sub (hlt (-z))).congr' (Eventually.of_forall fun k => (heq k).symm)
    have hbound (k : ℕ) : coverage k ≤ (P k).toMeasure.real (B k) +
        (P k).toMeasure.real {ω | R k ω = 0} ∧
        (P k).toMeasure.real (B k) ≤ coverage k + (P k).toMeasure.real {ω | R k ω = 0} := by
      let A := {ω : Ω k | -z * R k ω ≤ U k ω ∧ U k ω ≤ z * R k ω}
      let Z := {ω : Ω k | R k ω = 0}
      have heq : (fun ω => ω ∈ A ∪ Z) =ᶠ[ae (P k).toMeasure] (fun ω => ω ∈ B k ∪ Z) := by
        filter_upwards [hR_nonneg k] with ω hω
        by_cases hzero : R k ω = 0
        · change (_ ∨ R k ω = 0) = (_ ∨ R k ω = 0)
          simp [hzero]
        · have hp : 0 < R k ω := lt_of_le_of_ne hω (Ne.symm hzero)
          change ((-z * R k ω ≤ U k ω ∧ U k ω ≤ z * R k ω) ∨ R k ω = 0) =
            ((-z ≤ U k ω / R k ω ∧ U k ω / R k ω ≤ z) ∨ R k ω = 0)
          rw [le_div_iff₀ hp, div_le_iff₀ hp]
      have hm := measureReal_congr (s := A ∪ Z) (t := B k ∪ Z) heq
      constructor
      · calc
          coverage k ≤ (P k).toMeasure.real (A ∪ Z) := measureReal_mono (fun _ h => Or.inl h)
          _ = (P k).toMeasure.real (B k ∪ Z) := hm
          _ ≤ _ := measureReal_union_le _ _
      · calc
          (P k).toMeasure.real (B k) ≤ (P k).toMeasure.real (B k ∪ Z) :=
            measureReal_mono (fun _ h => Or.inl h)
          _ = (P k).toMeasure.real (A ∪ Z) := hm.symm
          _ ≤ _ := measureReal_union_le _ _
    have hlo := hB.sub hR_zero
    have hhi := hB.add hR_zero
    rw [sub_zero] at hlo
    rw [add_zero] at hhi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
      (Eventually.of_forall fun k => sub_le_iff_le_add.mpr (hbound k).2)
      (Eventually.of_forall fun k => (hbound k).1)
  · have hzs : z ≤ z / Real.sqrt r := by
      rw [le_div_iff₀ hs]
      exact mul_le_of_le_one_right hz.le (Real.sqrt_le_one.mpr hr_le_one)
    have h := hmono.monotone hzs
    rw [hzCDF] at h
    dsimp [coverageLimit]
    linarith
  /- @proof-region region.target-node.session.373f83afe998a1fb end -/

end

end Statlib.Imported

