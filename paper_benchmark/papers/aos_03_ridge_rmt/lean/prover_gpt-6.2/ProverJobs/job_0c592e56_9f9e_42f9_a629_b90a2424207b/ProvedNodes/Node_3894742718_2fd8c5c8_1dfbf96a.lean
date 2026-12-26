import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_stieltjes_pos_rat_unique_2fd8c5c8 : ∀ (P G : ProbabilityMeasure ℝ)
    (hP : (P : Measure ℝ) (Set.Iio (0 : ℝ)) = 0)
    (hG : (G : Measure ℝ) (Set.Iio (0 : ℝ)) = 0)
    (hStieltjes : ∀ q : ℚ, 0 < q →
      (ridgeStieltjes (P : Measure ℝ) (-(q : ℂ))).re =
        (ridgeStieltjes (G : Measure ℝ) (-(q : ℂ))).re),
    P = G := by
  /- @proof-region region.target-node.session.07bb6fd0226a358b begin -/
  intro P G hP hG hStieltjes
  have hae (μ : Measure ℝ) (hμ : μ (Set.Iio 0) = 0) : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    simpa only [not_le] using hμ
  have hreal (μ : Measure ℝ) (hμ : μ (Set.Iio 0) = 0) (q : ℚ) :
      (ridgeStieltjes μ (-(q : ℂ))).re = ∫ t, (t + (q : ℝ))⁻¹ ∂μ := by
    have hr : μ.restrict (Set.Ici 0) = μ := Measure.restrict_eq_self_of_ae_mem (hae μ hμ)
    unfold ridgeStieltjes
    rw [hr]
    have he : (fun t : ℝ => ((t : ℂ) - -(q : ℂ))⁻¹) =
        fun t : ℝ => (((t + (q : ℝ))⁻¹ : ℝ) : ℂ) := by
      funext t
      rw [sub_neg_eq_add, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_ratCast]
    rw [he, integral_complex_ofReal, Complex.ofReal_re]
  have hrat (q : ℚ) (hq : 0 < q) :
      (∫ t, (t + (q : ℝ))⁻¹ ∂(P : Measure ℝ)) =
        ∫ t, (t + (q : ℝ))⁻¹ ∂(G : Measure ℝ) := by
    rw [← hreal _ hP, ← hreal _ hG]
    exact hStieltjes q hq
  let D (n : ℕ) (a h t : ℝ) : ℝ := ∏ j ∈ Finset.range n, (t + a + (j : ℝ) * h)⁻¹
  have hmeas (n : ℕ) (a h : ℝ) : Measurable (D n a h) := by
    induction n with
    | zero => simp [D]
    | succ n ih =>
      simp only [D, Finset.prod_range_succ] at ih ⊢
      exact ih.mul ((measurable_id.add_const a).add_const ((n : ℝ) * h)).inv
  have hden {a h t : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (ht : 0 ≤ t) (j : ℕ) :
      0 < t + a + (j : ℝ) * h := by positivity
  have hbound {a h t : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (ht : 0 ≤ t) (n : ℕ) :
      ‖D n a h t‖ ≤ (a⁻¹)^n := by
    unfold D
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun j _ => (inv_pos.mpr (hden ha hh ht j)).le))]
    calc
      _ ≤ ∏ _j ∈ Finset.range n, a⁻¹ := by
        apply Finset.prod_le_prod
        · intro j _
          exact (inv_pos.mpr (hden ha hh ht j)).le
        · intro j _
          apply (inv_le_inv₀ (hden ha hh ht j) ha).2
          have hj : 0 ≤ (j : ℝ) * h := by positivity
          linarith
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have hint (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0)
      (n : ℕ) {a h : ℝ} (ha : 0 < a) (hh : 0 ≤ h) : Integrable (D n a h) μ := by
    apply (integrable_const (a⁻¹ ^ n)).mono' (hmeas n a h).aestronglyMeasurable
    filter_upwards [hae μ hμ] with t ht using hbound ha hh ht n
  have hstep {a h t : ℝ} (ha : 0 < a) (hh : 0 ≤ h) (ht : 0 ≤ t) (n : ℕ) :
      D (n+1) a h t - D (n+1) (a+h) h t = ((n+1 : ℕ) : ℝ) * h * D (n+2) a h t := by
    have hs (k : ℕ) : (∏ j ∈ Finset.range k, (t + a + ((j+1 : ℕ) : ℝ) * h)⁻¹) = D k (a+h) h t := by
      unfold D
      apply Finset.prod_congr rfl
      intro j _
      congr 1
      push_cast
      ring
    have hfront : D (n+1) a h t = D n (a+h) h t * (t+a)⁻¹ := by
      unfold D at ⊢
      rw [Finset.prod_range_succ', hs]
      simp [D]
    have hlast : D (n+1) (a+h) h t = D n (a+h) h t * (t+a+((n+1 : ℕ) : ℝ)*h)⁻¹ := by
      unfold D
      rw [Finset.prod_range_succ]
      congr 2
      push_cast
      ring
    have hboth : D (n+2) a h t = D (n+1) a h t * (t+a+((n+1 : ℕ) : ℝ)*h)⁻¹ := by
      unfold D
      rw [Finset.prod_range_succ]
    have hd : (t+a)⁻¹ - (t+a+((n+1 : ℕ) : ℝ)*h)⁻¹ =
        ((n+1 : ℕ) : ℝ)*h * ((t+a)⁻¹ * (t+a+((n+1 : ℕ) : ℝ)*h)⁻¹) := by
      have h₁ : t+a ≠ 0 := by positivity
      have h₂ := (hden ha hh ht (n+1)).ne'
      field_simp [h₁, h₂]
      <;> ring
    rw [hboth, hfront, hlast, ← mul_sub, hd]
    ring
  have hprod (n : ℕ) (a h : ℚ) (ha : 0 < a) (hh : 0 < h) :
      (∫ t, D (n+1) (a : ℝ) (h : ℝ) t ∂(P : Measure ℝ)) =
        ∫ t, D (n+1) (a : ℝ) (h : ℝ) t ∂(G : Measure ℝ) := by
    induction n generalizing a with
    | zero => simpa [D] using hrat a ha
    | succ n ih =>
      have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
      have hh' : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
      have hs : (0 : ℝ) < (a : ℝ) + (h : ℝ) := add_pos ha' hh'
      have hcalc (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
          ((n+1 : ℕ) : ℝ) * (h : ℝ) * (∫ t, D (n+2) (a : ℝ) (h : ℝ) t ∂μ) =
            (∫ t, D (n+1) (a : ℝ) (h : ℝ) t ∂μ) -
              ∫ t, D (n+1) ((a : ℝ) + (h : ℝ)) (h : ℝ) t ∂μ := by
        rw [← integral_const_mul, ← integral_sub (hint μ hμ _ ha' hh'.le) (hint μ hμ _ hs hh'.le)]
        apply integral_congr_ae
        filter_upwards [hae μ hμ] with t ht using (hstep ha' hh'.le ht n).symm
      apply mul_left_cancel₀ (a := ((n+1 : ℕ) : ℝ) * (h : ℝ)) (by positivity)
      rw [hcalc _ hP, hcalc _ hG, ih a ha]
      rw [← Rat.cast_add, ih (a+h) (add_pos ha hh)]
  let r (k : ℕ) : ℚ := ((k+1 : ℕ) : ℚ)⁻¹
  have hrpos (k : ℕ) : 0 < r k := by unfold r; positivity
  have hrlim : Tendsto (fun k => (r k : ℝ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun k : ℕ => ((k+1 : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono (fun k => ?_) tendsto_natCast_atTop_atTop
      push_cast
      linarith
    simpa only [r, Rat.cast_inv, Rat.cast_natCast] using tendsto_inv_atTop_zero.comp hc
  have hDlim (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun k => D m 1 (r k : ℝ) t) atTop (𝓝 (((t+1)⁻¹)^m)) := by
    have hc : ContinuousAt (fun s : ℝ => D m 1 s t) 0 := by
      induction m with
      | zero => simpa [D] using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0)
      | succ m ih =>
        have hd : ContinuousAt (fun s : ℝ => (t + 1 + (m : ℝ) * s)⁻¹) 0 := by
          apply ContinuousAt.inv₀
          · fun_prop
          · simp only [mul_zero, add_zero]
            positivity
        simpa only [D, Finset.prod_range_succ] using ih.mul hd
    simpa [D, Finset.prod_const, Finset.card_range] using hc.tendsto.comp hrlim
  have hmom (m : ℕ) :
      (∫ t, ((t+1)⁻¹)^m ∂(P : Measure ℝ)) = ∫ t, ((t+1)⁻¹)^m ∂(G : Measure ℝ) := by
    cases m with
    | zero => simp
    | succ m =>
      have hlim (μ : Measure ℝ) [IsFiniteMeasure μ] (hμ : μ (Set.Iio 0) = 0) :
          Tendsto (fun k => ∫ t, D (m+1) 1 (r k : ℝ) t ∂μ) atTop
            (𝓝 (∫ t, ((t+1)⁻¹)^(m+1) ∂μ)) := by
        apply tendsto_integral_of_dominated_convergence (fun _ => 1)
        · intro k
          exact (hmeas _ _ _).aestronglyMeasurable
        · exact integrable_const 1
        · intro k
          have hp : (0 : ℝ) < (r k : ℝ) := by exact_mod_cast hrpos k
          filter_upwards [hae μ hμ] with t ht
          simpa using hbound (a := 1) zero_lt_one hp.le ht (m+1)
        · filter_upwards [hae μ hμ] with t ht using hDlim (m+1) t ht
      apply tendsto_nhds_unique (hlim _ hP)
      apply (hlim _ hG).congr'
      exact Filter.Eventually.of_forall (fun k => by
        simpa using (hprod m 1 (r k) (by norm_num) (hrpos k)).symm)
  let K := ↥(Set.Icc (0 : ℝ) 1)
  let U : ℝ → K := fun t => ⟨(max t 0 + 1)⁻¹, by
    have ht : 0 ≤ max t 0 := le_max_right _ _
    have hd : 0 < max t 0 + 1 := by positivity
    refine ⟨(inv_pos.mpr hd).le, ?_⟩
    simpa using (inv_le_inv₀ hd (zero_lt_one : (0 : ℝ) < 1)).2 (by linarith)⟩
  have hUcont : Continuous U := by
    apply Continuous.subtype_mk
    exact (by fun_prop : Continuous (fun t : ℝ => max t 0 + 1)).inv₀
      (fun t => by have ht : 0 ≤ max t 0 := le_max_right _ _; positivity)
  have hUpow (μ : Measure ℝ) (hμ : μ (Set.Iio 0) = 0) (m : ℕ) :
      (∫ t, ((U t : ℝ))^m ∂μ) = ∫ t, ((t+1)⁻¹)^m ∂μ := by
    apply integral_congr_ae
    filter_upwards [hae μ hμ] with t ht
    change (max t 0 + 1)⁻¹ ^ m = (t+1)⁻¹ ^ m
    rw [max_eq_left ht]
  let M := Measure.map U (P : Measure ℝ)
  let N := Measure.map U (G : Measure ℝ)
  letI : IsFiniteMeasure M := Measure.isFiniteMeasure_map _ U
  letI : IsFiniteMeasure N := Measure.isFiniteMeasure_map _ U
  have hKpow (m : ℕ) : (∫ s : K, (s : ℝ)^m ∂M) = ∫ s : K, (s : ℝ)^m ∂N := by
    have hc : Continuous (fun s : K => (s : ℝ)^m) := continuous_subtype_val.pow m
    unfold M N
    rw [integral_map hUcont.measurable.aemeasurable hc.measurable.aestronglyMeasurable,
      integral_map hUcont.measurable.aemeasurable hc.measurable.aestronglyMeasurable,
      hUpow _ hP, hUpow _ hG, hmom]
  have hKint (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℝ)) : Integrable f μ := by
    apply (integrable_const ‖f‖).mono' f.continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm f)
  have hKpoly (p : Polynomial ℝ) :
      (∫ s : K, p.eval (s : ℝ) ∂M) = ∫ s : K, p.eval (s : ℝ) ∂N := by
    induction p using Polynomial.induction_on' with
    | add p q ihp ihq =>
      let f : C(K, ℝ) := ⟨fun s => p.eval (s : ℝ), p.continuous.comp continuous_subtype_val⟩
      let g : C(K, ℝ) := ⟨fun s => q.eval (s : ℝ), q.continuous.comp continuous_subtype_val⟩
      simp only [Polynomial.eval_add]
      change (∫ s, f s + g s ∂M) = ∫ s, f s + g s ∂N
      rw [integral_add (hKint M f) (hKint M g), integral_add (hKint N f) (hKint N g)]
      exact congrArg₂ (· + ·) ihp ihq
    | monomial m a =>
      simp only [Polynomial.eval_monomial, integral_const_mul, hKpow]
  have hKcont (μ : Measure K) [IsFiniteMeasure μ] : Continuous (fun f : C(K, ℝ) => ∫ s, f s ∂μ) := by
    rw [Metric.continuous_iff]
    intro f ε hε
    let c : ℝ := max 1 (μ.real Set.univ)
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨ε / c, div_pos hε hc, ?_⟩
    intro g hg
    rw [dist_eq_norm, ← integral_sub (hKint μ g) (hKint μ f)]
    have hb : ‖∫ s, g s - f s ∂μ‖ ≤ ‖g-f‖ * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      exact Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm (g-f))
    rw [dist_eq_norm] at hg
    calc
      _ ≤ ‖g-f‖ * μ.real Set.univ := hb
      _ ≤ ‖g-f‖ * c := mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
      _ < ε := (lt_div_iff₀ hc).mp hg
  have hKall (f : C(K, ℝ)) : (∫ s, f s ∂M) = ∫ s, f s ∂N := by
    let A := polynomialFunctions (Set.Icc (0 : ℝ) 1)
    have hclosed : IsClosed {g : C(K, ℝ) | (∫ s, g s ∂M) = ∫ s, g s ∂N} :=
      isClosed_eq (hKcont M) (hKcont N)
    have hsub : (A : Set C(K, ℝ)) ⊆ {g : C(K, ℝ) | (∫ s, g s ∂M) = ∫ s, g s ∂N} := by
      intro g hg
      change g ∈ (polynomialFunctions (Set.Icc (0 : ℝ) 1) : Set C(K, ℝ)) at hg
      rw [polynomialFunctions_coe] at hg
      obtain ⟨p, rfl⟩ := hg
      simpa only [Polynomial.toContinuousMapOnAlgHom_apply, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply] using hKpoly p
    have hf : f ∈ closure (A : Set C(K, ℝ)) := by
      rw [← Subalgebra.topologicalClosure_coe]
      exact continuousMap_mem_polynomialFunctions_closure 0 1 f
    exact hclosed.closure_subset (closure_mono hsub hf)
  have hmap : M = N := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    exact hKall f.toContinuousMap
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_Iic
  intro x
  by_cases hx : 0 ≤ x
  · let S : Set K := Subtype.val ⁻¹' Set.Ici ((x+1)⁻¹)
    have hS : MeasurableSet S := measurable_subtype_coe measurableSet_Ici
    have hpre : U ⁻¹' S = Set.Iic x := by
      ext t
      change (x+1)⁻¹ ≤ (max t 0 + 1)⁻¹ ↔ t ≤ x
      have ht : 0 ≤ max t 0 := le_max_right _ _
      rw [inv_le_inv₀ (by positivity) (by positivity)]
      constructor
      · intro h
        have hmax : max t 0 ≤ x := by linarith
        exact (max_le_iff.mp hmax).1
      · intro h
        have hmax : max t 0 ≤ x := max_le_iff.mpr ⟨h, hx⟩
        linarith
    have h := congrArg (fun μ : Measure K => μ S) hmap
    change Measure.map U (P : Measure ℝ) S = Measure.map U (G : Measure ℝ) S at h
    simpa only [Measure.map_apply hUcont.measurable hS, hpre] using h
  · have hsub : Set.Iic x ⊆ Set.Iio 0 := Set.Iic_subset_Iio.mpr (lt_of_not_ge hx)
    have hz (μ : Measure ℝ) (hμ : μ (Set.Iio 0) = 0) : μ (Set.Iic x) = 0 := by
      apply le_antisymm _ (zero_le _)
      exact (measure_mono hsub).trans_eq hμ
    rw [hz _ hP, hz _ hG]
  /- @proof-region region.target-node.session.07bb6fd0226a358b end -/

end Statlib.Imported

