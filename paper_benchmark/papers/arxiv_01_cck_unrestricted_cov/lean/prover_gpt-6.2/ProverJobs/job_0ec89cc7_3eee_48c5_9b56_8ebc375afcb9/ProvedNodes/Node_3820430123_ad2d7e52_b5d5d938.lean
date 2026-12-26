import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Exponential

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_3820430123_ad2d7e52 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (hm : 1 ≤ m) (h : ℝ) (hh : 0 < h),
    (∀ (G : Fin (m + 1) → Ω → ℝ),
      (∀ j : Fin (m + 1), Measurable (G j)) → iIndepFun G P →
      (∀ (j : Fin (m + 1)) (z : ℝ),
        P.real {w : Ω | G j w ≤ z} = Real.exp (-Real.exp (-z))) →
      (∀ v : Fin (m + 1) → ℝ,
        let U : Fin (m + 1) → Ω → ℝ := fun j w => v j + h * G j w
        (∀ᵐ w ∂P, ∃! j : Fin (m + 1), ∀ k : Fin (m + 1), k ≠ j → U k w < U j w) ∧
        (∀ j : Fin (m + 1),
          P.real {w : Ω | ∀ k : Fin (m + 1), k ≠ j → U k w < U j w} =
            Real.exp (v j / h) / (∑ k : Fin (m + 1), Real.exp (v k / h)))) ∧
      (let E : Fin (m + 1) → Ω → ℝ := fun j w => Real.exp (-G j w)
       iIndepFun E P ∧ (∀ j : Fin (m + 1), Measure.map (E j) P = expMeasure 1))) ∧
    (∀ (E : Fin (m + 1) → Ω → ℝ),
      (∀ j : Fin (m + 1), Measurable (E j)) → iIndepFun E P →
      (∀ j : Fin (m + 1), Measure.map (E j) P = expMeasure 1) →
      (∀ b : Fin m → ℝ,
        P.real {w : Ω | ∀ a : Fin m, b a ≤ h * Real.log (E a.succ w / E 0 w)} =
          (1 + ∑ a : Fin m, Real.exp (b a / h))⁻¹) ∧
      (let Gumbel : Fin (m + 1) → Ω → ℝ := fun j w => -Real.log (E j w)
       iIndepFun Gumbel P ∧
       (∀ (j : Fin (m + 1)) (z : ℝ),
         P.real {w : Ω | Gumbel j w ≤ z} = Real.exp (-Real.exp (-z))))) := by
  /- @proof-region region.external.36b6849fa314b7736f3d2573dc56afe7 begin -/
  intro Ω _ P _ m hm h hh
  have exp_cdf (r : ℝ) (hr : 0 < r) (x : ℝ) :
      (expMeasure r).real (Set.Iic x) = if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0 := by
    letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    rw [← cdf_eq_real, cdf_expMeasure_eq hr]
  have map_real {S : Type _} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} (hf : Measurable f)
      {s : Set ℝ} (hs : MeasurableSet s) :
      (Measure.map f μ).real s = μ.real (f ⁻¹' s) := by
    simp only [Measure.real, Measure.map_apply hf hs]
  have exp_io (r : ℝ) (hr : 0 < r) (x : ℝ) :
      (expMeasure r).real (Set.Iio x) = (expMeasure r).real (Set.Iic x) := by
    letI : NoAtoms (expMeasure r) := by unfold expMeasure gammaMeasure; infer_instance
    have hn : (expMeasure r).real ({x} : Set ℝ) = 0 := by simp [Measure.real]
    have hd : Disjoint (Set.Iio x) ({x} : Set ℝ) := by
      simp
    letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    have he := measureReal_union (μ := expMeasure r) hd (by measurability : MeasurableSet ({x} : Set ℝ))
    rw [Set.Iio_union_right, hn, add_zero] at he
    exact he.symm
  have exp_tail (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : 0 ≤ x) :
      (expMeasure r).real (Set.Ioi x) = Real.exp (-(r * x)) := by
    letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, exp_cdf r hr, if_pos hx]
    ring
  have exp_ge (r : ℝ) (hr : 0 < r) (x : ℝ) (hx : 0 ≤ x) :
      (expMeasure r).real (Set.Ici x) = Real.exp (-(r * x)) := by
    letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    rw [← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio, exp_io r hr,
      exp_cdf r hr, if_pos hx]
    ring
  have exp_pos_ae {S : Type _} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
      (E : S → ℝ) (hE : Measurable E) (hc : Measure.map E P = expMeasure 1) :
      ∀ᵐ w ∂P, 0 < E w := by
    rw [ae_iff]
    have he : P.real {w | ¬ 0 < E w} = 0 := by
      rw [show {w | ¬ 0 < E w} = E ⁻¹' Set.Iic 0 by ext w; simp [not_lt]]
      rw [← map_real hE measurableSet_Iic, hc, exp_cdf 1 one_pos]
      simp
    exact (ENNReal.toReal_eq_toReal (measure_ne_top P _) (by simp)).mp (by simpa [Measure.real] using he)
  have exp_to_gumbel {S : Type _} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
      (E : S → ℝ) (hE : Measurable E) (hc : Measure.map E P = expMeasure 1)
      (z : ℝ) : P.real {w | -Real.log (E w) ≤ z} = Real.exp (-Real.exp (-z)) := by
    calc
      _ = P.real (E ⁻¹' Set.Ici (Real.exp (-z))) := by
        apply measureReal_congr
        filter_upwards [exp_pos_ae E hE hc] with w hw
        change (-Real.log (E w) ≤ z) = (Real.exp (-z) ≤ E w)
        have he : (Real.exp (-z) ≤ E w) ↔ (-z ≤ Real.log (E w)) := by
          conv_lhs => rhs; rw [← Real.exp_log hw]
          exact Real.exp_le_exp
        exact propext (neg_le.trans he.symm)
      _ = _ := by
        rw [← map_real hE measurableSet_Ici, hc, exp_ge 1 one_pos _ (Real.exp_pos _).le, one_mul]
  have hp : ∀ᵐ x ∂expMeasure 1, 0 < x := by
    letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    rw [ae_iff]
    change expMeasure 1 {x : ℝ | ¬ 0 < x} = 0
    have hs : {x : ℝ | ¬ 0 < x} = Set.Iic 0 := by ext x; simp [not_lt]
    rw [hs]
    apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (by simp)).mp
    change (expMeasure 1).real (Set.Iic 0) = 0
    rw [exp_cdf 1 one_pos]
    simp
  have gumbel_to_exp (G : Fin (m + 1) → Ω → ℝ)
      (hG : ∀ j, Measurable (G j)) (hi : iIndepFun G P)
      (hc : ∀ j z, P.real {w | G j w ≤ z} = Real.exp (-Real.exp (-z))) :
      iIndepFun (fun j w => Real.exp (-G j w)) P ∧
      ∀ j, Measure.map (fun w => Real.exp (-G j w)) P = expMeasure 1 := by
    refine ⟨hi.comp (fun _ x => Real.exp (-x)) (fun _ => by fun_prop), ?_⟩
    intro j
    let μ := Measure.map (fun x : ℝ => -Real.log x) (expMeasure 1)
    have hμ : Measurable (fun x : ℝ => -Real.log x) := by fun_prop
    have hν : Measurable (fun x : ℝ => Real.exp (-x)) := by fun_prop
    letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hμ.aemeasurable
    have hf : Measure.map (G j) P = μ := by
      letI := Measure.isProbabilityMeasure_map (μ := P) (hG j).aemeasurable
      apply Measure.ext_of_Iic
      intro z
      apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
      change (Measure.map (G j) P).real (Set.Iic z) = μ.real (Set.Iic z)
      rw [map_real (hG j) measurableSet_Iic]
      change P.real {w | G j w ≤ z} = μ.real (Set.Iic z)
      rw [hc j z]
      have he : μ.real (Set.Iic z) = (expMeasure 1).real {x : ℝ | -Real.log x ≤ z} := by
        simp only [μ, Measure.real, Measure.map_apply hμ measurableSet_Iic]
        rfl
      rw [he, ← one_mul (Real.exp (-z)), ← exp_ge 1 one_pos _ (Real.exp_pos _).le]
      apply measureReal_congr
      filter_upwards [hp] with x hx
      change (Real.exp (-z) ≤ x) = (-Real.log x ≤ z)
      have hl : (Real.exp (-z) ≤ x) ↔ (-z ≤ Real.log x) := by
        conv_lhs => rhs; rw [← Real.exp_log hx]
        exact Real.exp_le_exp
      exact propext (hl.trans neg_le.symm)
    change Measure.map ((fun x : ℝ => Real.exp (-x)) ∘ G j) P = _
    rw [← Measure.map_map hν (hG j), hf]
    change Measure.map (fun x : ℝ => Real.exp (-x)) (Measure.map (fun x : ℝ => -Real.log x) (expMeasure 1)) = _
    rw [Measure.map_map hν hμ]
    conv_rhs => rw [← @Measure.map_id ℝ _ (expMeasure 1)]
    apply Measure.map_congr
    filter_upwards [hp] with x hx
    change Real.exp (- -Real.log x) = x
    rw [neg_neg, Real.exp_log hx]
  have exp_density (r : ℝ) : expMeasure r = volume.withDensity (exponentialPDF r) := by
    rfl
  have exp_pdf_meas (r : ℝ) : Measurable (exponentialPDF r) := by
    exact (measurable_exponentialPDFReal r).ennreal_ofReal
  have exp_laplace (s : ℝ) (hs : 0 ≤ s) :
      (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(s * x))) ∂expMeasure 1) =
        ENNReal.ofReal ((1 + s)⁻¹) := by
    have hr : 0 < 1 + s := by linarith
    rw [exp_density 1, lintegral_withDensity_eq_lintegral_mul _ (exp_pdf_meas 1) (by fun_prop)]
    calc
      _ = ∫⁻ x : ℝ, ENNReal.ofReal ((1 + s)⁻¹) * exponentialPDF (1 + s) x := by
        congr 1
        funext x
        simp only [Pi.mul_apply, exponentialPDF_eq, one_mul]
        split_ifs with hx
        · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
          congr 1
          rw [← Real.exp_add]
          have he : -x + -(s * x) = -((1 + s) * x) := by ring
          rw [he]
          field_simp
        · simp
      _ = _ := by
        rw [lintegral_const_mul _ (exp_pdf_meas _), lintegral_exponentialPDF_eq_one hr, mul_one]
  have race (E : Fin (m + 1) → Ω → ℝ) (hE : ∀ j, Measurable (E j)) (hi : iIndepFun E P)
      (hLaw : ∀ j, Measure.map (E j) P = expMeasure 1)
      (j : Fin (m + 1)) (c : Fin m → ℝ) (hc : ∀ a, 0 ≤ c a) :
      P.real {w | ∀ a : Fin m, c a * E j w < E (j.succAbove a) w} = (1 + ∑ a, c a)⁻¹ := by
    letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    let F : Ω → (Fin (m + 1) → ℝ) := fun w i => E i w
    have hF : Measurable F := by fun_prop
    have hmap : Measure.map F P = Measure.pi (fun _ : Fin (m + 1) => expMeasure 1) := by
      change Measure.map (fun w i => E i w) P = _
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun i => (hE i).aemeasurable)).mp hi]
      simp only [hLaw]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    let A : Set (ℝ × (Fin m → ℝ)) := {xy | ∀ a : Fin m, c a * xy.1 < xy.2 a}
    have hA : MeasurableSet A := by
      rw [show A = ⋂ a : Fin m, {xy : ℝ × (Fin m → ℝ) | c a * xy.1 < xy.2 a} by
        ext xy; simp [A]]
      exact MeasurableSet.iInter fun a => measurableSet_lt (by fun_prop) (by fun_prop)
    have hApply : ∀ w, e (F w) = (E j w, fun a => E (j.succAbove a) w) := by
      intro w
      rfl
    have hmapped : Measure.map (e ∘ F) P =
        (expMeasure 1).prod (Measure.pi fun _ : Fin m => expMeasure 1) := by
      rw [← Measure.map_map e.measurable hF, hmap]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => expMeasure 1) j).map_eq
    have hpre : (e ∘ F) ⁻¹' A = {w | ∀ a : Fin m, c a * E j w < E (j.succAbove a) w} := by
      ext w
      change (∀ a : Fin m, c a * (e (F w)).1 < (e (F w)).2 a) ↔ _
      rw [hApply]
      rfl
    simp only [Measure.real]
    rw [← hpre, ← Measure.map_apply (e.measurable.comp hF) hA, hmapped, Measure.prod_apply hA]
    have hsection (x : ℝ) (hx : 0 ≤ x) :
        (Measure.pi fun _ : Fin m => expMeasure 1) (Prod.mk x ⁻¹' A) =
          ENNReal.ofReal (Real.exp (-((∑ a, c a) * x))) := by
      have ht : Prod.mk x ⁻¹' A = Set.univ.pi (fun a : Fin m => Set.Ioi (c a * x)) := by
        ext y
        simp [A]
      rw [ht, Measure.pi_pi]
      have hhx (a : Fin m) : expMeasure 1 (Set.Ioi (c a * x)) = ENNReal.ofReal (Real.exp (-(c a * x))) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top (expMeasure 1) (Set.Ioi (c a * x)))]
        change ENNReal.ofReal ((expMeasure 1).real (Set.Ioi (c a * x))) = _
        rw [exp_tail 1 one_pos _ (mul_nonneg (hc a) hx), one_mul]
      simp only [hhx]
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
      exact fun a _ => (Real.exp_pos _).le
    have hL : (∫⁻ x : ℝ, (Measure.pi fun _ : Fin m => expMeasure 1) (Prod.mk x ⁻¹' A) ∂expMeasure 1) =
        ENNReal.ofReal ((1 + ∑ a, c a)⁻¹) := by
      rw [← exp_laplace _ (Finset.sum_nonneg (fun a _ => hc a))]
      apply lintegral_congr_ae
      filter_upwards [hp] with x hx using hsection x hx.le
    rw [hL]
    simp [inv_nonneg, show 0 ≤ 1 + ∑ a, c a by
      have hs : 0 ≤ ∑ a, c a := Finset.sum_nonneg fun a _ => hc a
      linarith]
  have gumbel_choice (G : Fin (m + 1) → Ω → ℝ) (hG : ∀ j, Measurable (G j))
      (hi : iIndepFun G P) (hc : ∀ j z, P.real {w | G j w ≤ z} = Real.exp (-Real.exp (-z)))
      (v : Fin (m + 1) → ℝ) :
      let U : Fin (m + 1) → Ω → ℝ := fun j w => v j + h * G j w
      (∀ᵐ w ∂P, ∃! j : Fin (m + 1), ∀ k : Fin (m + 1), k ≠ j → U k w < U j w) ∧
      ∀ j : Fin (m + 1), P.real {w | ∀ k : Fin (m + 1), k ≠ j → U k w < U j w} =
        Real.exp (v j / h) / (∑ k : Fin (m + 1), Real.exp (v k / h)) := by
    let U : Fin (m + 1) → Ω → ℝ := fun j w => v j + h * G j w
    let E : Fin (m + 1) → Ω → ℝ := fun j w => Real.exp (-G j w)
    let rate : Fin (m + 1) → ℝ := fun j => Real.exp (v j / h)
    have hr (j : Fin (m + 1)) : 0 < rate j := Real.exp_pos _
    let A : Fin (m + 1) → Set Ω := fun j => {w | ∀ k : Fin (m + 1), k ≠ j → U k w < U j w}
    have hA : ∀ j, MeasurableSet (A j) := by
      intro j
      rw [show A j = ⋂ k : Fin (m + 1), if k = j then Set.univ else {w | U k w < U j w} by
        ext w
        simp only [A, Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro hw k
          by_cases hk : k = j
          · simp [hk]
          · simpa [hk] using hw k hk
        · intro hw k hk
          simpa [hk] using hw k]
      apply MeasurableSet.iInter
      intro k
      split_ifs
      · exact MeasurableSet.univ
      · exact measurableSet_lt (by fun_prop) (by fun_prop)
    have hcmp (j k : Fin (m + 1)) (w : Ω) :
        U k w < U j w ↔ rate k / rate j * E j w < E k w := by
      have he (i : Fin (m + 1)) : Real.exp (-(U i w / h)) = E i w / rate i := by
        have hform : -(U i w / h) = -G i w - v i / h := by
          dsimp [U]
          field_simp [hh.ne']
          <;> ring
        rw [hform, Real.exp_sub]
      have horder : U k w < U j w ↔ -(U j w / h) < -(U k w / h) := by
        rw [neg_lt_neg_iff, div_lt_div_iff_of_pos_right hh]
      calc
        U k w < U j w ↔ Real.exp (-(U j w / h)) < Real.exp (-(U k w / h)) := horder.trans Real.exp_lt_exp.symm
        _ ↔ _ := by
          rw [he, he, lt_div_iff₀ (hr k)]
          rw [show rate k / rate j * E j w = E j w / rate j * rate k by ring]
    have hprob (j : Fin (m + 1)) : P.real (A j) = rate j / ∑ k, rate k := by
      have hset : A j = {w | ∀ a : Fin m, rate (j.succAbove a) / rate j * E j w < E (j.succAbove a) w} := by
        ext w
        change (∀ k, k ≠ j → U k w < U j w) ↔ _
        constructor
        · intro hw a
          exact (hcmp j _ _).mp (hw _ (j.succAbove_ne a))
        · intro hw k hk
          have hmem : k ∈ Set.range j.succAbove := by rw [Fin.range_succAbove]; simpa using hk
          obtain ⟨a, rfl⟩ := hmem
          exact (hcmp j _ _).mpr (hw a)
      rw [hset, race E (fun i => by fun_prop) (gumbel_to_exp G hG hi hc).1
        (gumbel_to_exp G hG hi hc).2 j (fun a => rate (j.succAbove a) / rate j)
        (fun a => (div_pos (hr _) (hr _)).le)]
      rw [Fin.sum_univ_succAbove rate j]
      have hj : rate j ≠ 0 := (hr j).ne'
      have hratio : 1 + (∑ a : Fin m, rate (j.succAbove a)) / rate j =
          (rate j + ∑ a : Fin m, rate (j.succAbove a)) / rate j := by
        rw [add_div, div_self hj]
      rw [← Finset.sum_div, hratio, inv_div]
    refine ⟨?_, hprob⟩
    have hd : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro w hiw hjw
      exact (lt_asymm (hiw j hij.symm)) (hjw i hij)
    have hsum : P.real (⋃ j, A j) = 1 := by
      rw [measureReal_iUnion_fintype hd hA]
      simp only [hprob]
      rw [← Finset.sum_div, div_self]
      exact (Finset.sum_pos (fun i _ => hr i) Finset.univ_nonempty).ne'
    have hU : ∀ᵐ w ∂P, w ∈ ⋃ j, A j := by
      rw [ae_iff]
      change P (⋃ j, A j)ᶜ = 0
      apply (measureReal_eq_zero_iff (measure_ne_top P _)).mp
      rw [probReal_compl_eq_one_sub (MeasurableSet.iUnion hA), hsum, sub_self]
    filter_upwards [hU] with w hw
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hw
    refine ⟨j, hj, ?_⟩
    intro k hk
    by_contra hkj
    exact lt_asymm (hj k hkj) (hk j (fun hjk => hkj hjk.symm))
  constructor
  · intro G hG hi hc
    exact ⟨gumbel_choice G hG hi hc, gumbel_to_exp G hG hi hc⟩
  · intro E hE hi hc
    let G : Fin (m + 1) → Ω → ℝ := fun j w => -Real.log (E j w)
    have hG : ∀ j, Measurable (G j) := fun j => by fun_prop
    have hGi : iIndepFun G P := hi.comp (fun _ x => -Real.log x) (fun _ => by fun_prop)
    have hGc (j : Fin (m + 1)) (z : ℝ) : P.real {w | G j w ≤ z} = Real.exp (-Real.exp (-z)) :=
      exp_to_gumbel (E j) (hE j) (hc j) z
    refine ⟨?_, ⟨hGi, hGc⟩⟩
    intro b
    let v : Fin (m + 1) → ℝ := Fin.cases 0 b
    let U : Fin (m + 1) → Ω → ℝ := fun j w => v j + h * G j w
    have hchoice := gumbel_choice G hG hGi hGc v
    have hpos : ∀ᵐ w ∂P, ∀ j, 0 < E j w :=
      ae_all_iff.mpr fun j => exp_pos_ae (E j) (hE j) (hc j)
    calc
      _ = P.real {w | ∀ k : Fin (m + 1), k ≠ 0 → U k w < U 0 w} := by
        apply measureReal_congr
        filter_upwards [hpos, hchoice.1] with w hw hwin
        obtain ⟨j, hj, _⟩ := hwin
        change (∀ a : Fin m, b a ≤ h * Real.log (E a.succ w / E 0 w)) =
          (∀ k : Fin (m + 1), k ≠ 0 → U k w < U 0 w)
        have hcmp (a : Fin m) : (b a ≤ h * Real.log (E a.succ w / E 0 w)) ↔ U a.succ w ≤ U 0 w := by
          rw [Real.log_div (hw _).ne' (hw _).ne']
          change (b a ≤ h * (Real.log (E a.succ w) - Real.log (E 0 w))) ↔
            v a.succ + h * (-Real.log (E a.succ w)) ≤ v 0 + h * (-Real.log (E 0 w))
          simp only [v, Fin.cases_succ, Fin.cases_zero, zero_add]
          constructor <;> intro ha <;> linarith only [ha]
        apply propext
        constructor
        · intro hb
          have hweak (k : Fin (m + 1)) (hk : k ≠ 0) : U k w ≤ U 0 w := by
            obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hk
            exact (hcmp a).mp (hb a)
          have hj0 : j = 0 := by
            by_contra hj0
            exact (not_lt_of_ge (hweak j hj0)) (hj 0 (fun h0 => hj0 h0.symm))
          subst j
          exact hj
        · intro hw'
          intro a
          apply (hcmp a).mpr
          exact (hw' a.succ (Fin.exists_succ_eq.mp ⟨a, rfl⟩)).le
      _ = _ := by
        change P.real {w | ∀ k : Fin (m + 1), k ≠ 0 → U k w < U 0 w} = _
        rw [hchoice.2 0, Fin.sum_univ_succ]
        simp [v]
  /- @proof-region region.external.36b6849fa314b7736f3d2573dc56afe7 end -/

end Statlib.Imported

