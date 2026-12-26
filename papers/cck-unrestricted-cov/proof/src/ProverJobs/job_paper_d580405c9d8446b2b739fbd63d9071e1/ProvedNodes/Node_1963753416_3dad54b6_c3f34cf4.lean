import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base

import Mathlib.Probability.Distributions.Exponential

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem statopia_math_node_1963753416_3dad54b6 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P],
    (∀ (m : ℕ), 0 < m →
      ∀ (b : Fin (m + 1) → ℝ) (shock : Fin (m + 1) → Ω → ℝ),
        (∀ j : Fin (m + 1), Measurable (shock j)) →
        iIndepFun shock P →
        (∀ j : Fin (m + 1), Measure.map (shock j) P = expMeasure 1) →
        ∀ k : Fin (m + 1),
          P.real {s : Ω | ∀ j : Fin (m + 1),
            b j - Real.log (shock j s) ≤ b k - Real.log (shock k s)} =
            Real.exp (b k) / (∑ j : Fin (m + 1), Real.exp (b j))) ∧
    (∀ (p r : ℕ), 0 < p →
      ∀ (Gamma : Matrix (Fin p) (Fin r) ℝ) (a : Fin (p + p) → ℝ) (h : ℝ),
        0 < h →
        ∀ (faceShock : Fin (p + p + 1) → Ω → ℝ),
          (∀ j : Fin (p + p + 1), Measurable (faceShock j)) →
          iIndepFun faceShock P →
          (∀ j : Fin (p + p + 1), Measure.map (faceShock j) P = expMeasure 1) →
          let A : Ω → Set (Support r) := fun s => {x | ∀ j : Fin (p + p),
            (∑ l : Fin r, signedNormal Gamma j l * EuclideanSpace.equiv (Fin r) ℝ x l) ≤
              a j + h * Real.log (faceShock j.succ s / faceShock 0 s)}
          (∀ x : Support r, smoother Gamma a h x = P.real {s : Ω | x ∈ A s}) ∧
          (∀ (X : Ω → Support r), Measurable X →
            IndepFun X (fun s : Ω => fun j : Fin (p + p + 1) => faceShock j s) P →
            MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) P
              (Set.indicator {s : Ω | X s ∈ A s} (fun _ : Ω => (1 : ℝ)))
              =ᵐ[P] (fun s : Ω => smoother Gamma a h (X s)))) := by
  /- @proof-region region.external.c5da52363da5f0c2948189f25712809e begin -/
  intro Ω _ P _
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  have hpos : ∀ {f : Ω → ℝ}, Measurable f → Measure.map f P = expMeasure 1 →
      ∀ᵐ s ∂P, 0 < f s := by
    intro f hf hlaw
    have hz : (expMeasure 1).real (Set.Iic 0) = 0 := by
      rw [← cdf_eq_real, cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1)]
      simp
    have hm : expMeasure 1 (Set.Iic 0) = 0 := by
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
    rw [← hlaw, Measure.map_apply hf measurableSet_Iic] at hm
    change P {s | ¬ 0 < f s} = 0
    simpa only [not_lt] using hm
  letI : NoAtoms (expMeasure 1) := by
    unfold expMeasure gammaMeasure
    exact noAtoms_withDensity _
  have htail : ∀ t : ℝ, 0 ≤ t → expMeasure 1 (Set.Ici t) = ENNReal.ofReal (Real.exp (-t)) := by
    intro t ht
    have hnull : ∀ᵐ x ∂expMeasure 1, x ≠ t := by
      change expMeasure 1 {x | ¬ x ≠ t} = 0
      simp
    have hsets : Set.Ici t =ᶠ[ae (expMeasure 1)] (Set.Iic t)ᶜ := by
      filter_upwards [hnull] with x hx
      change (t ≤ x) = (¬ x ≤ t)
      rw [not_le]
      exact propext ⟨fun htx => lt_of_le_of_ne htx hx.symm, le_of_lt⟩
    have hreal : (expMeasure 1).real (Set.Ici t) = Real.exp (-t) := by
      rw [measureReal_congr hsets, measureReal_compl measurableSet_Iic, ← cdf_eq_real,
        cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1)]
      simp [ht]
    rw [← hreal, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hrace : ∀ (m : ℕ), 0 < m →
      ∀ (b : Fin (m + 1) → ℝ) (shock : Fin (m + 1) → Ω → ℝ),
        (∀ j, Measurable (shock j)) → iIndepFun shock P →
        (∀ j, Measure.map (shock j) P = expMeasure 1) → ∀ k,
        P.real {s | ∀ j, b j - Real.log (shock j s) ≤ b k - Real.log (shock k s)} =
          Real.exp (b k) / ∑ j, Real.exp (b j) := by
    intro m hm b shock hme hi hlaw k
    have hvec : Measure.map (fun s j => shock j s) P =
        Measure.pi (fun _ : Fin (m + 1) => expMeasure 1) := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map (fun j => (hme j).aemeasurable)).mp hi]
      simp only [hlaw]
    classical
    let I := {j : Fin (m + 1) // j = k}
    let J := {j : Fin (m + 1) // j ≠ k}
    letI : Fintype I := Subtype.fintype (· = k)
    letI : Fintype J := Subtype.fintype (· ≠ k)
    let e : (Fin (m + 1) → ℝ) ≃ᵐ (I → ℝ) × (J → ℝ) :=
      MeasurableEquiv.piEquivPiSubtypeProd _ (· = k)
    have he : Measure.map e (Measure.pi (fun _ : Fin (m + 1) => expMeasure 1)) =
        (Measure.pi (fun _ : I => expMeasure 1)).prod (Measure.pi (fun _ : J => expMeasure 1)) :=
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin (m + 1) => expMeasure 1) (· = k)).map_eq
    let c : J → ℝ := fun j => Real.exp (b j - b k)
    let D : Set ((I → ℝ) × (J → ℝ)) := {z | ∀ j, z.1 ⟨k, rfl⟩ * c j ≤ z.2 j}
    have hD : MeasurableSet D := by
      have hEq : D = ⋂ j : J, {z : (I → ℝ) × (J → ℝ) | z.1 ⟨k, rfl⟩ * c j ≤ z.2 j} := by
        ext z
        simp [D]
      rw [hEq]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (((measurable_pi_apply _).comp measurable_fst).mul_const _) ((measurable_pi_apply _).comp measurable_snd)
    let V : Ω → Fin (m + 1) → ℝ := fun s j => shock j s
    have hV : Measurable V := measurable_pi_lambda _ hme
    have hmap : Measure.map (e ∘ V) P =
        (Measure.pi (fun _ : I => expMeasure 1)).prod (Measure.pi (fun _ : J => expMeasure 1)) := by
      rw [← Measure.map_map e.measurable hV, hvec, he]
    have hcmp : {s | ∀ j, b j - Real.log (shock j s) ≤ b k - Real.log (shock k s)}
        =ᶠ[ae P] (e ∘ V) ⁻¹' D := by
      filter_upwards [ae_all_iff.mpr (fun j => hpos (hme j) (hlaw j))] with s hs
      change (∀ j, b j - Real.log (shock j s) ≤ b k - Real.log (shock k s)) =
        (∀ j : J, shock k s * c j ≤ shock j s)
      apply propext
      have hlog (j : J) : (b j - Real.log (shock j s) ≤ b k - Real.log (shock k s)) ↔
          shock k s * c j ≤ shock j s := by
        rw [← Real.log_le_log_iff (mul_pos (hs k) (Real.exp_pos _)) (hs j),
          Real.log_mul (hs k).ne' (Real.exp_pos _).ne']
        dsimp [c]
        rw [Real.log_exp]
        constructor <;> intro hj <;> linarith
      refine ⟨fun h j => (hlog j).mp (h j), fun h j => ?_⟩
      by_cases hj : j = k
      · subst j; exact le_rfl
      · exact (hlog ⟨j, hj⟩).mpr (h ⟨j, hj⟩)
    rw [measureReal_congr hcmp, measureReal_def, ← Measure.map_apply (e.measurable.comp hV) hD,
      hmap, Measure.prod_apply hD]
    let S : ℝ := ∑ j : J, c j
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    let g : ℝ → ENNReal := fun t => ENNReal.ofReal (Real.exp (-(t * S)))
    have hg : Measurable g := by dsimp [g]; fun_prop
    have hEval := measurePreserving_eval (fun _ : I => expMeasure 1) (⟨k, rfl⟩ : I)
    have hnonneg : ∀ᵐ v ∂Measure.pi (fun _ : I => expMeasure 1), 0 ≤ v ⟨k, rfl⟩ := by
      have hzero : ∀ᵐ t ∂expMeasure 1, 0 ≤ t := by
        change expMeasure 1 {t | ¬ 0 ≤ t} = 0
        have ht := htail 0 le_rfl
        change expMeasure 1 (Set.Ici 0) = _ at ht
        have hc : expMeasure 1 (Set.Ici 0)ᶜ = 0 := by
          rw [measure_compl measurableSet_Ici (measure_ne_top _ _), ht]
          simp
        exact hc
      exact hEval.quasiMeasurePreserving.ae hzero
    have hsec : ∀ᵐ v ∂Measure.pi (fun _ : I => expMeasure 1),
        (Measure.pi (fun _ : J => expMeasure 1)) (Prod.mk v ⁻¹' D) = g (v ⟨k, rfl⟩) := by
      filter_upwards [hnonneg] with v hv
      have hset : Prod.mk v ⁻¹' D = Set.univ.pi (fun j : J => Set.Ici (v ⟨k, rfl⟩ * c j)) := by
        ext z
        simp [D]
        rfl
      rw [hset, Measure.pi_pi]
      trans ∏ j : J, ENNReal.ofReal (Real.exp (-(v ⟨k, rfl⟩ * c j)))
      · exact Finset.prod_congr rfl (fun j _ => htail _ (mul_nonneg hv (Real.exp_pos _).le))
      · dsimp [g, S]
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
        induction (Finset.univ : Finset J) using Finset.induction_on with
        | empty => simp
        | insert j F hj ih =>
          simp only [Finset.prod_insert hj, ENNReal.ofReal_mul (Real.exp_pos _).le, ih]
    rw [lintegral_congr_ae hsec, hEval.lintegral_comp hg]
    let R : ℝ := 1 + S
    have hR : 0 < R := by dsimp [R]; linarith
    have hmPDF (r : ℝ) : Measurable (exponentialPDF r) :=
      (measurable_exponentialPDFReal r).ennreal_ofReal
    have hexp : expMeasure 1 = volume.withDensity (exponentialPDF 1) := by
      unfold expMeasure gammaMeasure
      rfl
    rw [hexp, lintegral_withDensity_eq_lintegral_mul _ (hmPDF 1) hg]
    have hcalc (t : ℝ) : (exponentialPDF 1 * g) t =
        ENNReal.ofReal R⁻¹ * exponentialPDF R t := by
      change exponentialPDF 1 t * g t = _
      rw [exponentialPDF_eq, exponentialPDF_eq]
      by_cases ht : 0 ≤ t
      · simp only [ht, if_true, one_mul, g]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hR.le),
          ← Real.exp_add, ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
        congr 2
        dsimp [R]
        ring
      · simp [ht]
    simp_rw [hcalc]
    rw [lintegral_const_mul _ (hmPDF R), lintegral_exponentialPDF_eq_one hR, mul_one,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le)]
    have hsI : (∑ j : I, Real.exp (b j - b k)) = 1 := by
      letI : Unique I := ⟨⟨⟨k, rfl⟩⟩, fun j => Subtype.ext j.property⟩
      rw [Fintype.sum_unique]
      change Real.exp (b k - b k) = 1
      simp
    have hsum : R = (∑ j, Real.exp (b j)) / Real.exp (b k) := by
      rw [Finset.sum_div, ← Fintype.sum_subtype_add_sum_subtype (· = k)]
      simp only [← Real.exp_sub]
      change R = (∑ j : I, Real.exp (b j - b k)) + (∑ j : J, c j)
      rw [hsI]
    rw [hsum]
    field_simp
  refine ⟨hrace, ?_⟩
  intro p r hp Gamma a h hh faceShock hme hi hlaw A
  let u : Fin (p + p) → Support r → ℝ := fun j x =>
    ∑ l, signedNormal Gamma j l * EuclideanSpace.equiv (Fin r) ℝ x l
  have hfixed (x : Support r) : smoother Gamma a h x = P.real {s | x ∈ A s} := by
    let b : Fin (p + p + 1) → ℝ := Fin.cons 0 (fun j => (u j x - a j) / h)
    have hb0 : b 0 = 0 := Fin.cons_zero ..
    have hbs (j : Fin (p + p)) : b j.succ = (u j x - a j) / h := Fin.cons_succ ..
    have hcmp : {s | x ∈ A s} =ᶠ[ae P]
        {s | ∀ j, b j - Real.log (faceShock j s) ≤ b 0 - Real.log (faceShock 0 s)} := by
      filter_upwards [ae_all_iff.mpr (fun j => hpos (hme j) (hlaw j))] with s hs
      change (∀ j, u j x ≤ a j + h * Real.log (faceShock j.succ s / faceShock 0 s)) = _
      apply propext
      have hstep (j : Fin (p + p)) :
          u j x ≤ a j + h * Real.log (faceShock j.succ s / faceShock 0 s) ↔
            b j.succ - Real.log (faceShock j.succ s) ≤ b 0 - Real.log (faceShock 0 s) := by
        rw [hb0, hbs, Real.log_div (hs j.succ).ne' (hs 0).ne']
        have heq : (u j x ≤ a j + h * (Real.log (faceShock j.succ s) - Real.log (faceShock 0 s))) ↔
            (u j x - a j) / h ≤ Real.log (faceShock j.succ s) - Real.log (faceShock 0 s) := by
          rw [div_le_iff₀ hh]
          constructor <;> intro H <;> linarith
        rw [heq]
        constructor <;> intro H <;> linarith
      exact ⟨fun H => Fin.cases le_rfl (fun j => (hstep j).mp (H j)),
        fun H j => (hstep j).mpr (H j.succ)⟩
    rw [measureReal_congr hcmp, hrace (p + p) (by omega) b faceShock hme hi hlaw 0,
      Fin.sum_univ_succ, hb0, Real.exp_zero, one_div]
    simp only [hbs, smoother, u]
  refine ⟨hfixed, ?_⟩
  intro X hX hiX
  let V : Ω → Fin (p + p + 1) → ℝ := fun s j => faceShock j s
  have hV : Measurable V := measurable_pi_lambda _ hme
  let ν := Measure.map V P
  let μ := Measure.map X P
  let W : Ω → Support r × (Fin (p + p + 1) → ℝ) := fun s => (X s, V s)
  have hW : Measurable W := hX.prodMk hV
  have hWlaw : Measure.map W P = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hV.aemeasurable).mp hiX
  let E : Set (Support r × (Fin (p + p + 1) → ℝ)) :=
    {z | ∀ j, u j z.1 ≤ a j + h * Real.log (z.2 j.succ / z.2 0)}
  have hu (j : Fin (p + p)) : Continuous (u j) := by
    dsimp [u]
    have hc (l : Fin r) : Continuous (fun x : Support r => EuclideanSpace.equiv (Fin r) ℝ x l) :=
      PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) l
    fun_prop
  have hE : MeasurableSet E := by
    have heq : E = ⋂ j : Fin (p + p), {z | u j z.1 ≤ a j + h * Real.log (z.2 j.succ / z.2 0)} := by
      ext z
      simp [E]
    rw [heq]
    refine MeasurableSet.iInter fun j => measurableSet_le ((hu j).measurable.comp measurable_fst) ?_
    have hcoord (i : Fin (p + p + 1)) : Measurable (fun z : Support r × (Fin (p + p + 1) → ℝ) => z.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    fun_prop
  have hsm : Measurable (smoother Gamma a h) := by
    change Measurable (fun x => (1 + ∑ j : Fin (p + p), Real.exp ((u j x - a j) / h))⁻¹)
    fun_prop
  let f : Ω → ℝ := (W ⁻¹' E).indicator 1
  have hf : Integrable f P := (integrable_const (1 : ℝ)).indicator (hE.preimage hW)
  have hg : Integrable (fun s => smoother Gamma a h (X s)) P := by
    refine (integrable_const (1 : ℝ)).mono (hsm.comp hX).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_eq_abs, hfixed, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_one]
    exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
  have hcomap : MeasurableSpace.comap X inferInstance ≤ (inferInstance : MeasurableSpace Ω) := hX.comap_le
  have hXm : @Measurable Ω (Support r) (MeasurableSpace.comap X inferInstance) inferInstance X :=
    measurable_iff_comap_le.mpr le_rfl
  change P[f|MeasurableSpace.comap X inferInstance] =ᵐ[P] (fun s => smoother Gamma a h (X s))
  refine (ae_eq_condExp_of_forall_setIntegral_eq hcomap hf (fun _ _ _ => hg.integrableOn) ?_
    ((hsm.comp hXm).stronglyMeasurable.aestronglyMeasurable)).symm
  intro T hT _
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
  let F : Set (Support r × (Fin (p + p + 1) → ℝ)) := Prod.fst ⁻¹' B ∩ E
  have hF : MeasurableSet F := (hB.preimage measurable_fst).inter hE
  have hint : Integrable (F.indicator (fun _ => (1 : ℝ))) (μ.prod ν) := (integrable_const _).indicator hF
  have hfold : ∀ x : Support r, (∫ y, F.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν) =
      B.indicator (smoother Gamma a h) x := by
    intro x
    let C := Prod.mk x ⁻¹' E
    have hC : MeasurableSet C := hE.preimage (measurable_const.prodMk measurable_id)
    by_cases hx : x ∈ B
    · have hEq : (fun y => F.indicator (fun _ => (1 : ℝ)) (x, y)) = C.indicator 1 := by
        funext y
        by_cases hy : (x, y) ∈ E <;> simp [F, C, hx, hy]
      rw [hEq, integral_indicator_one hC, Set.indicator_of_mem hx, hfixed, measureReal_def,
        measureReal_def, Measure.map_apply hV hC]
      rfl
    · have hEq : (fun y => F.indicator (fun _ => (1 : ℝ)) (x, y)) = 0 := by
        funext y
        simp [F, hx]
      simp [hEq, hx]
  have hBm : Measurable (B.indicator (smoother Gamma a h)) := hsm.indicator hB
  have hFm : Measurable (F.indicator (fun _ => (1 : ℝ))) := measurable_const.indicator hF
  rw [← integral_indicator (hB.preimage hX), ← integral_indicator (hB.preimage hX)]
  have hleft : (X ⁻¹' B).indicator (fun s => smoother Gamma a h (X s)) =
      fun s => B.indicator (smoother Gamma a h) (X s) := by
    funext s
    by_cases hs : X s ∈ B <;> simp [hs]
  have hright : (X ⁻¹' B).indicator f = fun s => F.indicator (fun _ => (1 : ℝ)) (W s) := by
    classical
    funext s
    by_cases hs : X s ∈ B <;> by_cases he : W s ∈ E <;>
      simpa only [f, F, Set.indicator_apply, Set.mem_preimage, Set.mem_inter_iff,
        show (W s).1 = X s from rfl, hs, he, if_true, if_false, true_and, false_and, not_false, Pi.one_apply]
  rw [hleft, hright, ← integral_map hX.aemeasurable hBm.aestronglyMeasurable,
    ← integral_map hW.aemeasurable hFm.aestronglyMeasurable, hWlaw, integral_prod _ hint]
  exact congrArg (fun g : Support r → ℝ => ∫ x, g x ∂μ) (funext hfold).symm
  /- @proof-region region.external.c5da52363da5f0c2948189f25712809e end -/

end

end Statlib.Imported

