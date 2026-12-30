import Lean
import ProverJobs.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Vocabulary
import ProverJobs.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.ProvedNodes
import ProverJobs.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Base

namespace PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

theorem paper_06ea64073b234d37b7abe16b8f7eb0a7
    {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z]
    {n : ℕ} (hn : 0 < n) (epsilon delta : ℝ)
    (hepsilon : 0 ≤ epsilon) (hdelta : delta ∈ Set.Ico (0 : ℝ) 1)
    (M : Kernel (Fin n → X) Z) (hM : Private epsilon delta M)
    (P Q : ProbabilityMeasure X) :
    let a : ℝ := Real.exp epsilon - 1
    let t : ℝ := eventTVDist P Q
    let factor : ℝ := (1 + a * t) ^ n
    let allowance : ℝ := if a = 0 then (n : ℝ) * delta * t else
      (delta / a) * (factor - 1)
    ∀ A : Set Z, MeasurableSet A →
      ((iidReleaseLaw M P).real A ≤ factor * (iidReleaseLaw M Q).real A + allowance) ∧
      ((iidReleaseLaw M Q).real A ≤ factor * (iidReleaseLaw M P).real A + allowance)
:= by
  /- @proof-region region.root.5267d0f3d4fb begin -/
  classical
  intro a t factor allowance A hA
  letI : IsMarkovKernel M := hM.1
  have hα : 1 ≤ Real.exp epsilon := Real.one_le_exp hepsilon
  have ha : 0 ≤ a := sub_nonneg.mpr hα
  have hd : 0 ≤ delta := hdelta.1
  have ht : 0 ≤ t := by
    change 0 ≤ sSup {r : ℝ | ∃ B : Set X, MeasurableSet B ∧
      r = |(P : Measure X).real B - (Q : Measure X).real B|}
    apply le_csSup
    · refine ⟨1, ?_⟩
      rintro r ⟨B, _, rfl⟩
      have hp0 : 0 ≤ (P : Measure X).real B := measureReal_nonneg
      have hq0 : 0 ≤ (Q : Measure X).real B := measureReal_nonneg
      have hp1 : (P : Measure X).real B ≤ 1 := measureReal_le_one
      have hq1 : (Q : Measure X).real B ≤ 1 := measureReal_le_one
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact ⟨∅, MeasurableSet.empty, by simp [Measure.real]⟩
  have hswap : eventTVDist Q P = t := by
    change eventTVDist Q P = eventTVDist P Q
    unfold eventTVDist
    congr 1
    ext r
    constructor
    · rintro ⟨B, hB, hr⟩
      exact ⟨B, hB, hr.trans (abs_sub_comm _ _)⟩
    · rintro ⟨B, hB, hr⟩
      exact ⟨B, hB, hr.trans (abs_sub_comm _ _)⟩
  let c : ℝ := 1 + a * t
  have hc : 0 ≤ c := add_nonneg (by norm_num) (mul_nonneg ha ht)
  let f : (Fin n → X) → ℝ := fun x => (M x).real A
  have hf : Measurable f := (M.measurable_coe hA).ennreal_toReal
  have hf_bounds (x : Fin n → X) : f x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have hsection (R S : ProbabilityMeasure X) (hRS : eventTVDist R S = t)
      (i : Fin n) (x : Fin n → X) :
      (∫ u, f (Function.update x i u) ∂(R : Measure X)) ≤
        c * (∫ u, f (Function.update x i u) ∂(S : Measure X)) + delta * t := by
    have hupdate : Measurable (fun u : X => Function.update x i u) := by
      apply measurable_pi_lambda
      intro j
      by_cases hji : j = i
      · subst j
        simpa only [Function.update_self] using (measurable_id : Measurable (fun u : X => u))
      · simpa only [Function.update_of_ne hji] using
          (measurable_const : Measurable (fun _ : X => x j))
    have hcompare (u v : X) : f (Function.update x i u) ≤
        Real.exp epsilon * f (Function.update x i v) + delta := by
      have hadj : Adjacent (Function.update x i u) (Function.update x i v) := by
        intro j k hj hk
        have hj' : j = i := by
          by_contra he
          exact hj (by simp only [Function.update_of_ne he])
        have hk' : k = i := by
          by_contra he
          exact hk (by simp only [Function.update_of_ne he])
        exact hj'.trans hk'.symm
      have h := hM.2 _ _ A hadj hA
      have hfin : ENNReal.ofReal (Real.exp epsilon) * M (Function.update x i v) A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_lt_top _ _).ne
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) h
      rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.exp epsilon), ENNReal.toReal_ofReal hd]
        at hreal
      exact hreal
    have h := private_section_expectation_088e15ef R S (Real.exp epsilon) delta hα hd
      (fun u => f (Function.update x i u)) (hf.comp hupdate)
      (fun u => hf_bounds (Function.update x i u)) hcompare
    dsimp only at h
    rw [hRS] at h
    exact h
  have hrelease (R : ProbabilityMeasure X) :
      (∫ x, f x ∂(Measure.pi (fun _ : Fin n => (R : Measure X)))) =
        (iidReleaseLaw M R).real A := by
    change (∫ x, (M x A).toReal ∂(Measure.pi (fun _ : Fin n => (R : Measure X)))) =
      ((Measure.pi (fun _ : Fin n => (R : Measure X))).bind (fun x => M x) A).toReal
    rw [Measure.bind_apply hA M.measurable.aemeasurable]
    exact integral_toReal (M.measurable_coe hA).aemeasurable
      (Filter.Eventually.of_forall fun x => measure_lt_top (M x) A)
  have hall : delta * t * Finset.sum (Finset.range n) (fun j : ℕ => c ^ j) = allowance := by
    change _ = if a = 0 then (n : ℝ) * delta * t else delta / a * (c ^ n - 1)
    by_cases ha0 : a = 0
    · have hc1 : c = 1 := by simp [c, ha0]
      rw [if_pos ha0]
      simp [hc1]
      ring
    · rw [if_neg ha0]
      have hct : c - 1 = a * t := by dsimp [c]; ring
      have hgeom := geom_sum_mul c n
      rw [hct] at hgeom
      field_simp [ha0]
      calc
        delta * t * (∑ j ∈ Finset.range n, c ^ j) * a =
            delta * ((∑ j ∈ Finset.range n, c ^ j) * (a * t)) := by ring
        _ = delta * (c ^ n - 1) := by rw [hgeom]
  have hordered (R S : ProbabilityMeasure X) (hRS : eventTVDist R S = t) :
      (iidReleaseLaw M R).real A ≤ factor * (iidReleaseLaw M S).real A + allowance := by
    have h := product_hybrid_expectation_aeeae4d1 hn R S f hf hf_bounds c (delta * t) hc
      (hsection R S hRS)
    rw [hrelease R, hrelease S, hall] at h
    exact h
  exact ⟨hordered P Q rfl, hordered Q P hswap⟩
  /- @proof-region region.root.5267d0f3d4fb end -/

end

end Statlib.Imported

