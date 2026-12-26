import Lean
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Vocabulary
import ProverJobs.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Base

namespace PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_01d3865b_b0f4_47f6_b08b_aa31a27a1c83.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem gaussian_cutoff_sandwich_8b3d7c50 : ∀ (d : ℕ) (hd : 0 < d) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (A : Set (Fin d → ℝ)) (hA : MeasurableSet A)
    (eta sigma : ℝ) (heta : 0 < eta) (hsigma : 0 < sigma),
    let enlarge : ℝ → Set (Fin d → ℝ) := fun r =>
      {x | ∃ a : Fin d → ℝ, a ∈ A ∧ yurinskiiNormP p (x - a) < r}
    let g : (Fin d → ℝ) → ℝ := fun x =>
      @ite ℝ (A = ∅) (Classical.propDecidable (A = ∅)) 0
        (max 0 (1 - sInf ((fun b : Fin d → ℝ => yurinskiiNormP p (x - b)) ''
          enlarge eta) / eta))
    let gaussian : Measure (Fin d → ℝ) :=
      Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    let f : (Fin d → ℝ) → ℝ := fun x => ∫ z, g (x + sigma • z) ∂gaussian
    let eps : ℝ := gaussian.real {z : Fin d → ℝ | eta / sigma < yurinskiiNormP p z}
    Continuous f ∧ (∀ x : Fin d → ℝ, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x : Fin d → ℝ,
        (1 - eps) * A.indicator (fun _ => (1 : ℝ)) x ≤ f x ∧
          f x ≤ eps + (1 - eps) * (enlarge (3 * eta)).indicator (fun _ => (1 : ℝ)) x := by
  /- @proof-region region.target-node.session.7b2f23210c1f3ed5 begin -/
  classical
  intro d hd p hp A hA eta sigma heta hsigma enlarge g gaussian f eps
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let T : (Fin d → ℝ) → PiLp p (fun _ : Fin d => ℝ) := WithLp.toLp p
  have hT : Continuous T := PiLp.continuous_toLp p _
  have hnorm (x : Fin d → ℝ) : yurinskiiNormP p x = ‖T x‖ := by
    by_cases h : p = ⊤
    · subst p
      simpa only [yurinskiiNormP, if_pos rfl, T] using (PiLp.norm_toLp x).symm
    · have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
      rw [yurinskiiNormP, if_neg h]
      simp only [T, PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 h), Real.norm_eq_abs]
      rfl
  have hdist (x y : Fin d → ℝ) : yurinskiiNormP p (x - y) = dist (T x) (T y) := by
    rw [hnorm, dist_eq_norm]
    exact congrArg norm (WithLp.toLp_sub p x y)
  have hsmul (c : ℝ) (z : Fin d → ℝ) :
      yurinskiiNormP p (c • z) = |c| * yurinskiiNormP p z := by
    rw [hnorm, hnorm]
    change ‖WithLp.toLp p (c • z)‖ = _
    rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  have hncont : Continuous (yurinskiiNormP (d := d) p) := by
    have heq : yurinskiiNormP (d := d) p = fun x => ‖T x‖ := funext hnorm
    rw [heq]
    exact hT.norm
  let B := T '' enlarge eta
  let D := fun x : Fin d → ℝ => Metric.infDist (T x) B
  have hD (x : Fin d → ℝ) :
      sInf ((fun b => yurinskiiNormP p (x - b)) '' enlarge eta) = D x := by
    have hset : (fun b => yurinskiiNormP p (x - b)) '' enlarge eta =
        (fun b => dist (T x) b) '' B := by
      ext r
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨T b, ⟨b, hb, rfl⟩, (hdist x b).symm⟩
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨b, hb, hdist x b⟩
    rw [hset]
    change _ = Metric.infDist (T x) B
    rw [Metric.infDist_eq_iInf]
    change sInf _ = sInf (Set.range fun b : B => dist (T x) b.1)
    congr 1
    ext r
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b.1, b.2, rfl⟩
  have hg (x : Fin d → ℝ) :
      g x = if A = ∅ then 0 else max 0 (1 - D x / eta) := by
    change (if A = ∅ then 0 else max 0 (1 - _ / eta)) = _
    rw [hD]
  have hgc : Continuous g := by
    by_cases hempty : A = ∅
    · have heq : g = fun _ => 0 := funext fun x => by rw [hg, if_pos hempty]
      rw [heq]
      exact continuous_const
    · have heq : g = fun x => max 0 (1 - D x / eta) := funext fun x => by
        rw [hg, if_neg hempty]
      have hcD : Continuous D := (Metric.continuous_infDist_pt B).comp hT
      rw [heq]
      exact continuous_const.max (continuous_const.sub (hcD.div_const eta))
  have hgr (x : Fin d → ℝ) : 0 ≤ g x ∧ g x ≤ 1 := by
    rw [hg]
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · have hn : 0 ≤ D x := Metric.infDist_nonneg
      exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [div_nonneg hn heta.le])⟩
  have hupperGeom (x y : Fin d → ℝ)
      (hy : yurinskiiNormP p (x - y) ≤ eta) (hgpos : 0 < g y) :
      x ∈ enlarge (3 * eta) := by
    by_cases hempty : A = ∅
    · rw [hg, if_pos hempty] at hgpos
      exact (lt_irrefl _ hgpos).elim
    have hne : B.Nonempty := by
      have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨a, ha⟩ := hAne
      refine ⟨T a, a, ⟨a, ha, ?_⟩, rfl⟩
      rw [hdist, dist_self]
      exact heta
    rw [hg, if_neg hempty] at hgpos
    have hlt : D y < eta := by
      by_contra! hge
      have hq : 1 ≤ D y / eta := (le_div_iff₀ heta).2 (by simpa using hge)
      have hm : max 0 (1 - D y / eta) ≤ 0 := max_le le_rfl (by linarith)
      exact (not_lt_of_ge hm) hgpos
    obtain ⟨_, ⟨b, hb, rfl⟩, hyb⟩ := (Metric.infDist_lt_iff hne).1 hlt
    obtain ⟨a, ha, hbA⟩ := hb
    refine ⟨a, ha, ?_⟩
    rw [hdist] at hy hbA ⊢
    linarith [dist_triangle (T x) (T y) (T a), dist_triangle (T y) (T b) (T a)]
  have hlowerGeom (a y : Fin d → ℝ) (ha : a ∈ A)
      (hy : yurinskiiNormP p (y - a) ≤ eta) : g y = 1 := by
    have hempty : A ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨a, ha⟩
    let H : ℝ → PiLp p (fun _ : Fin d => ℝ) := fun t => T (a + t • (y - a))
    have hH : Continuous H := hT.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hsub : H '' Set.Ioo (0 : ℝ) 1 ⊆ B := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨a + t • (y - a), ⟨a, ha, ?_⟩, rfl⟩
      change yurinskiiNormP p ((a + t • (y - a)) - a) < eta
      have he : a + t • (y - a) - a = t • (y - a) := by abel
      rw [he, hsmul, abs_of_pos ht.1]
      calc
        t * yurinskiiNormP p (y - a) ≤ t * eta := mul_le_mul_of_nonneg_left hy ht.1.le
        _ < 1 * eta := mul_lt_mul_of_pos_right ht.2 heta
        _ = eta := one_mul _
    have h1 : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have hH1 : H 1 = T y := by
      have he : a + (1 : ℝ) • (y - a) = y := by rw [one_smul]; abel
      exact congrArg T he
    have hcl : T y ∈ closure B := by
      rw [← hH1]
      exact closure_mono hsub (image_closure_subset_closure_image hH ⟨1, h1, rfl⟩)
    have hzero : D y = 0 := Metric.infDist_zero_of_mem_closure hcl
    rw [hg, if_neg hempty, hzero, zero_div, sub_zero, max_eq_right zero_le_one]
  letI : IsProbabilityMeasure gaussian := by
    dsimp only [gaussian]
    infer_instance
  have hmeas (x : Fin d → ℝ) :
      AEStronglyMeasurable (fun z => g (x + sigma • z)) gaussian :=
    (hgc.comp (continuous_const.add (continuous_const.smul continuous_id))).aestronglyMeasurable
  have hbound (x z : Fin d → ℝ) : ‖g (x + sigma • z)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgr _).1]
    exact (hgr _).2
  have hint (x : Fin d → ℝ) : Integrable (fun z => g (x + sigma • z)) gaussian :=
    (integrable_const (1 : ℝ)).mono' (hmeas x) (Filter.Eventually.of_forall (hbound x))
  have hfc : Continuous f := by
    exact continuous_of_dominated (bound := fun _ => (1 : ℝ)) hmeas
      (fun x => Filter.Eventually.of_forall (hbound x)) (integrable_const _)
      (Filter.Eventually.of_forall fun z => hgc.comp (continuous_id.add continuous_const))
  have hfr (x : Fin d → ℝ) : f x ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨integral_nonneg (fun z => (hgr (x + sigma • z)).1), ?_⟩
    calc
      f x ≤ ∫ _ : Fin d → ℝ, (1 : ℝ) ∂gaussian :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => (hgr (x + sigma • z)).1)
          (integrable_const _) (Filter.Eventually.of_forall fun z => (hgr (x + sigma • z)).2)
      _ = 1 := by rw [integral_const, measureReal_univ_eq_one, one_smul]
  let bad : Set (Fin d → ℝ) := {z | eta / sigma < yurinskiiNormP p z}
  have hbad : MeasurableSet bad := measurableSet_lt measurable_const hncont.measurable
  have hgood : gaussian.real badᶜ = 1 - eps := by
    have hc := measureReal_add_measureReal_compl (μ := gaussian) hbad
    rw [measureReal_univ_eq_one] at hc
    change gaussian.real badᶜ = 1 - gaussian.real bad
    linarith
  have hsmall (z : Fin d → ℝ) (hz : z ∉ bad) : yurinskiiNormP p (sigma • z) ≤ eta := by
    have hzle : yurinskiiNormP p z ≤ eta / sigma := le_of_not_gt hz
    rw [hsmul, abs_of_pos hsigma, mul_comm]
    exact (le_div_iff₀ hsigma).1 hzle
  have hintInd (S : Set (Fin d → ℝ)) (hS : MeasurableSet S) :
      Integrable (S.indicator (fun _ => (1 : ℝ))) gaussian :=
    (integrable_const (1 : ℝ)).indicator hS
  have hmass (S : Set (Fin d → ℝ)) (hS : MeasurableSet S) :
      (∫ z, S.indicator (fun _ => (1 : ℝ)) z ∂gaussian) = gaussian.real S := by
    rw [integral_indicator hS, setIntegral_const]
    simp
  have hshift (x z : Fin d → ℝ) : x + sigma • z - x = sigma • z := by abel
  refine ⟨hfc, hfr, fun x => ⟨?_, ?_⟩⟩
  · by_cases hx : x ∈ A
    · simp only [Set.indicator, if_pos hx, mul_one]
      calc
        1 - eps = ∫ z, badᶜ.indicator (fun _ => (1 : ℝ)) z ∂gaussian := by
          rw [hmass _ hbad.compl, hgood]
        _ ≤ f x := by
          refine integral_mono (hintInd _ hbad.compl) (hint x) (fun z => ?_)
          by_cases hz : z ∈ bad
          · have hz' : z ∉ badᶜ := fun hc => hc hz
            simpa only [Set.indicator, if_neg hz'] using (hgr (x + sigma • z)).1
          · have hz' : z ∈ badᶜ := hz
            rw [Set.indicator, if_pos hz', hlowerGeom x _ hx (by rw [hshift]; exact hsmall z hz)]
    · simpa only [Set.indicator, if_neg hx, mul_zero] using (hfr x).1
  · by_cases hx : x ∈ enlarge (3 * eta)
    · simpa only [Set.indicator, if_pos hx, mul_one, add_sub_cancel] using (hfr x).2
    · simp only [Set.indicator, if_neg hx, mul_zero, add_zero]
      calc
        f x ≤ ∫ z, bad.indicator (fun _ => (1 : ℝ)) z ∂gaussian := by
          refine integral_mono (hint x) (hintInd _ hbad) (fun z => ?_)
          by_cases hz : z ∈ bad
          · simpa only [Set.indicator, if_pos hz] using (hgr (x + sigma • z)).2
          · simp only [Set.indicator, if_neg hz]
            have hh : yurinskiiNormP p (x - (x + sigma • z)) ≤ eta := by
              rw [hdist, dist_comm, ← hdist, hshift]
              exact hsmall z hz
            exact le_of_not_gt fun hp' => hx (hupperGeom x _ hh hp')
        _ = eps := hmass _ hbad
  /- @proof-region region.target-node.session.7b2f23210c1f3ed5 end -/

end Statlib.Imported

