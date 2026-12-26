import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1482401666_59639be5_1d136ae1

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem gaussian_weighted_region_scaling_b4141043 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m r : ℕ) (u : Fin m → Support r) (G : Ω → Support r)
    (hm : 0 < m) (hr : 0 < r) (hG : Measurable G)
    (hLaw : Measure.map G P = standardLaw r)
    (hF : ContDiff ℝ 1 (fun a : Fin m → ℝ => (standardLaw r).real (region u a 0))),
    ∀ a : Fin m → ℝ,
      traceIntegral P G u a = - (∑ j : Fin m,
        a j * deriv (fun t : ℝ => (standardLaw r).real (region u (Function.update a j t) 0))
          (a j)) := by
  /- @proof-region region.target-node.session.497d5061620294c6 begin -/
  classical
  intro Ω _ P _ m r u G hm hr hG hLaw hF a
  let F : (Fin m → ℝ) → ℝ := fun b => (standardLaw r).real (region u b 0)
  let L := fderiv ℝ F a
  have hL : HasFDerivAt F L a :=
    (hF.differentiable (by norm_num) a).hasFDerivAt
  let e : Fin m → Fin m → ℝ := fun j k => if k = j then 1 else 0
  have hcoord (j : Fin m) :
      deriv (fun t : ℝ => F (Function.update a j t)) (a j) = L (e j) := by
    have hpath : (fun t : ℝ => Function.update a j t) =
        (fun t => a + (t - a j) • e j) := by
      funext t k
      by_cases hk : k = j
      · subst k
        simp [e]
      · simp [e, hk]
    have hD : HasDerivAt (fun t : ℝ => a + (t - a j) • e j) (e j) (a j) := by
      simpa using (((hasDerivAt_id (a j)).sub_const (a j)).smul_const (e j)).const_add a
    have hpoint : a + (a j - a j) • e j = a := by simp
    change deriv (F ∘ (fun t : ℝ => Function.update a j t)) (a j) = L (e j)
    rw [hpath]
    exact ((show HasFDerivAt F L (a + (a j - a j) • e j) by rwa [hpoint]).comp_hasDerivAt
      (a j) hD).deriv
  have hsum : L a = ∑ j : Fin m, a j * L (e j) := by
    have ha : (∑ j : Fin m, a j • e j) = a := by
      ext k
      simp [e, Pi.smul_apply, smul_eq_mul]
    calc
      L a = L (∑ j : Fin m, a j • e j) := congrArg L ha.symm
      _ = ∑ j : Fin m, a j * L (e j) := by simp [map_sum, smul_eq_mul]
  have hscale : HasDerivAt (fun t : ℝ => F (t • a)) (L a) 1 := by
    have hD : HasDerivAt (fun t : ℝ => t • a) a 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const a
    exact (show HasFDerivAt F L ((1 : ℝ) • a) by simpa using hL).comp_hasDerivAt 1 hD
  have htrace : HasDerivAt (fun t : ℝ => F (t • a)) (-traceIntegral P G u a) 1 := by
    let μ := standardLaw r
    let A := region u a 0
    let w (t : ℝ) (x : Support r) : ℝ := t ^ r * Real.exp ((1 - t ^ 2) * ‖x‖ ^ 2 / 2)
    have hA : MeasurableSet A := by
      have h : A = ⋂ j : Fin m, {x : Support r | inner ℝ (u j) x ≤ a j + 0} := by
        ext x
        simp [A, region]
      rw [h]
      exact (isClosed_iInter fun j => isClosed_le (continuous_const.inner continuous_id)
        continuous_const).measurableSet
    have hw (t : ℝ) : Continuous (w t) := by
      unfold w
      fun_prop
    have hwn (t : ℝ) (ht : 0 < t) (x : Support r) : 0 ≤ w t x := by
      unfold w
      positivity
    have hmap (t : ℝ) (ht : 0 < t) :
        Measure.map (fun x : Support r => t⁻¹ • x) μ =
          μ.withDensity (fun x => ENNReal.ofReal (w t x)) :=
      standard_law_inv_smul_with_density_59639be5 r hr t ht
    have hmmap (t : ℝ) : Measurable (fun x : Support r => t⁻¹ • x) := by fun_prop
    have hfun (t : ℝ) (ht : 0 < t) : F (t • a) = ∫ x in A, w t x ∂μ := by
      have hsets : region u (t • a) 0 = (fun x : Support r => t⁻¹ • x) ⁻¹' A := by
        ext x
        change (∀ j : Fin m, inner ℝ (u j) x ≤ t * a j + 0) ↔
          (∀ j : Fin m, inner ℝ (u j) (t⁻¹ • x) ≤ a j + 0)
        simp only [add_zero, real_inner_smul_right]
        apply forall_congr'
        intro j
        rw [mul_comm t⁻¹, ← div_eq_mul_inv, div_le_iff₀ ht, mul_comm (a j) t]
      change (μ (region u (t • a) 0)).toReal = _
      rw [hsets, ← Measure.map_apply (hmmap t) hA, hmap t ht, withDensity_apply _ hA]
      exact (integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall (hwn t ht)) (hw t).measurable.aestronglyMeasurable).symm
    have htrace' : traceIntegral P G u a = ∫ x in A, (‖x‖ ^ 2 - (r : ℝ)) ∂μ := by
      let g : Support r → ℝ := fun x => ‖x‖ ^ 2 - (r : ℝ)
      have hg : Measurable g := by unfold g; fun_prop
      have hIg : Measurable (A.indicator g) := hg.indicator hA
      have hcomp : (G ⁻¹' A).indicator (g ∘ G) = (A.indicator g) ∘ G := by
        funext ω
        by_cases h : G ω ∈ A <;> simp [h, Set.indicator]
      change (∫ ω, ((G ⁻¹' A).indicator (g ∘ G)) ω ∂P) = ∫ x in A, g x ∂μ
      rw [hcomp]
      change (∫ ω, A.indicator g (G ω) ∂P) = ∫ x in A, g x ∂μ
      rw [← integral_map hG.aemeasurable hIg.aestronglyMeasurable, hLaw, integral_indicator hA]
    have hwi (t : ℝ) (ht : 0 < t) : Integrable (w t) μ := by
      refine ⟨(hw t).measurable.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (hwn t ht))).2 ?_⟩
      have hmass := congrArg (fun ν : Measure (Support r) => ν Set.univ) (hmap t ht)
      change (Measure.map (fun x : Support r => t⁻¹ • x) μ) Set.univ =
        (μ.withDensity (fun x => ENNReal.ofReal (w t x))) Set.univ at hmass
      rw [Measure.map_apply (hmmap t) MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hmass
      rw [← hmass]
      change standardLaw r Set.univ < ⊤
      rw [← hLaw, Measure.map_apply hG MeasurableSet.univ, Set.preimage_univ]
      exact (measure_ne_top P Set.univ).lt_top
    let q (x : Support r) : ℝ := ‖x‖ ^ 2
    have hqi : Integrable (fun x => Real.exp (15 * q x / 32)) μ := by
      have hi := (hwi (1 / 4) (by norm_num)).const_mul (((1 / 4 : ℝ) ^ r)⁻¹)
      have he : (fun x => (((1 / 4 : ℝ) ^ r)⁻¹) * w (1 / 4) x) =
          (fun x => Real.exp (15 * q x / 32)) := by
        funext x
        unfold w q
        rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (1 / 4 : ℝ) ^ r ≠ 0), one_mul]
        congr 1
        ring
      rwa [he] at hi
    let d (t : ℝ) (x : Support r) : ℝ :=
      ((r : ℝ) * t ^ (r - 1) - t ^ r * t * q x) * Real.exp ((1 - t ^ 2) * q x / 2)
    have hd (t : ℝ) (x : Support r) : HasDerivAt (fun s => w s x) (d t x) t := by
      have hp (n : ℕ) : HasDerivAt (fun s : ℝ => s ^ n) ((n : ℝ) * t ^ (n - 1)) t := by
        simpa only [id, mul_one] using (hasDerivAt_id t).pow n
      have he : HasDerivAt (fun s : ℝ => (1 - s ^ 2) * q x / 2) (-t * q x) t := by
        convert ((((hp 2).const_sub 1).mul_const (q x)).div_const 2) using 1 <;> push_cast <;> ring
      convert (hp r).fun_mul he.exp using 1
      dsimp [d]
      ring
    have hd1 (x : Support r) : d 1 x = (r : ℝ) - ‖x‖ ^ 2 := by
      simp [d, q]
    let C₁ : ℝ := (r : ℝ) * 2 ^ (r - 1)
    let C₂ : ℝ := (2 : ℝ) ^ r * 2
    let B (x : Support r) : ℝ := (C₁ + 16 * C₂) * Real.exp (15 * q x / 32)
    have hB : Integrable B (μ.restrict A) := (hqi.const_mul (C₁ + 16 * C₂)).restrict
    let S := Set.Ioo (1 / 2 : ℝ) 2
    have hS : S ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hbound (x : Support r) (t : ℝ) (ht : t ∈ S) : ‖d t x‖ ≤ B x := by
      have ht₀ : 0 ≤ t := le_trans (by norm_num) ht.1.le
      have ht₂ : t ≤ 2 := ht.2.le
      have hq : 0 ≤ q x := by unfold q; positivity
      have h₁ : (r : ℝ) * t ^ (r - 1) ≤ C₁ := by
        unfold C₁
        gcongr
      have h₂ : t ^ r * t * q x ≤ C₂ * q x := by
        unfold C₂
        gcongr
      have hE : Real.exp ((1 - t ^ 2) * q x / 2) ≤ Real.exp (3 * q x / 8) := by
        have hp : (1 / 2 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht.1.le 2
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right (show 1 - t ^ 2 ≤ 3 / 4 by linarith) hq
        linarith
      have he₁ : Real.exp (3 * q x / 8) ≤ Real.exp (15 * q x / 32) :=
        Real.exp_le_exp.mpr (by linarith)
      have he₂ : q x * Real.exp (3 * q x / 8) ≤ 16 * Real.exp (15 * q x / 32) := by
        calc
          _ ≤ (16 * Real.exp (q x / 16)) * Real.exp (3 * q x / 8) := by
            gcongr
            linarith [Real.add_one_le_exp (q x / 16)]
          _ = 16 * Real.exp (q x / 16 + 3 * q x / 8) := by rw [Real.exp_add, mul_assoc]
          _ ≤ _ := by gcongr; linarith
      calc
        ‖d t x‖ ≤ ((r : ℝ) * t ^ (r - 1) + t ^ r * t * q x) *
            Real.exp ((1 - t ^ 2) * q x / 2) := by
          unfold d
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          simpa only [abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) * t ^ (r - 1)),
            abs_of_nonneg (by positivity : 0 ≤ t ^ r * t * q x)] using
            abs_sub ((r : ℝ) * t ^ (r - 1)) (t ^ r * t * q x)
        _ ≤ (C₁ + C₂ * q x) * Real.exp (3 * q x / 8) := by
          exact mul_le_mul (add_le_add h₁ h₂) hE (by positivity) (by unfold C₁ C₂; positivity)
        _ = C₁ * Real.exp (3 * q x / 8) + C₂ * (q x * Real.exp (3 * q x / 8)) := by ring
        _ ≤ B x := by
          unfold B
          rw [add_mul]
          have hn₁ : 0 ≤ C₁ := by unfold C₁; positivity
          have hn₂ : 0 ≤ C₂ := by unfold C₂; positivity
          calc
            _ ≤ C₁ * Real.exp (15 * q x / 32) + C₂ * (16 * Real.exp (15 * q x / 32)) :=
              add_le_add (mul_le_mul_of_nonneg_left he₁ hn₁) (mul_le_mul_of_nonneg_left he₂ hn₂)
            _ = _ := by ring
    have hdmeas : Continuous (d 1) := by
      unfold d q
      fun_prop
    have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ.restrict A) (F := w) (F' := d) (bound := B) hS
      (Filter.Eventually.of_forall fun t => (hw t).measurable.aestronglyMeasurable)
      (hwi 1 (by norm_num)).restrict hdmeas.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall hbound) hB (Filter.Eventually.of_forall fun x t _ => hd t x)).2
    have heq : (fun t : ℝ => F (t • a)) =ᶠ[nhds 1] (fun t => ∫ x in A, w t x ∂μ) :=
      Filter.mem_of_superset hS (fun t ht => hfun t (lt_of_lt_of_le (by norm_num) ht.1.le))
    have hD' := hD.congr_of_eventuallyEq heq
    have hval : (∫ x in A, d 1 x ∂μ) = -traceIntegral P G u a := by
      rw [htrace', ← integral_neg]
      apply congrArg (fun f : Support r → ℝ => ∫ x in A, f x ∂μ)
      funext x
      rw [hd1, neg_sub]
    rwa [hval] at hD'
  change traceIntegral P G u a = - (∑ j : Fin m,
    a j * deriv (fun t : ℝ => F (Function.update a j t)) (a j))
  simp_rw [hcoord]
  rw [← hsum, hscale.unique htrace, neg_neg]
  /- @proof-region region.target-node.session.497d5061620294c6 end -/

end

end Statlib.Imported

