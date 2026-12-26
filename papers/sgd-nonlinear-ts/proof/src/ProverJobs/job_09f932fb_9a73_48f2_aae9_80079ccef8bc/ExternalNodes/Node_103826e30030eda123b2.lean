import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

-- External DAG node: ext_model_4 (AXIOM)
example : Prop := (open Filter MeasureTheory ProbabilityTheory Topology in (open scoped ENNReal in (∀ {Omega Z : Type*} [MeasurableSpace Omega] [MeasurableSpace Z]
    {d : ℕ} (Q : Measure Omega) [IsProbabilityMeasure Q]
    (X : ℤ → Omega → Z) (F : Statlib.Imported.SGDState d × Z → Statlib.Imported.SGDState d)
    (hX : ∀ j : ℤ, Measurable (X j)) (hIndep : iIndepFun X Q)
    (hIdent : ∀ j : ℤ, IdentDistrib (X j) (X 1) Q Q)
    (hF : Measurable F)
    (p : ℝ) (a : Statlib.Imported.SGDState d) (rho : ℝ)
    (hp : 1 < p) (hrhoPos : 0 < rho) (hrhoLt : rho < 1)
    (hAnchor : (∫⁻ w, ENNReal.ofReal (‖F (a, X 1 w) - a‖ ^ p) ∂Q) < ∞)
    (hContract : ∀ x y : Statlib.Imported.SGDState d,
      (∫⁻ w, ENNReal.ofReal (‖F (x, X 1 w) - F (y, X 1 w)‖ ^ p) ∂Q) ≤
        ENNReal.ofReal (rho ^ p * ‖x - y‖ ^ p)),
    let innovationLaw := Measure.map (X 1) Q
    let stationary := fun pi : ProbabilityMeasure (Statlib.Imported.SGDState d) =>
      Measure.map F (pi.toMeasure.prod innovationLaw) = pi.toMeasure
    ∃ pi : ProbabilityMeasure (Statlib.Imported.SGDState d),
      stationary pi ∧
      (∀ other : ProbabilityMeasure (Statlib.Imported.SGDState d), stationary other → other = pi) ∧
      ∃ B : Omega → Statlib.Imported.SGDState d,
        (let past := ⨆ j : {j : ℤ // j ≤ 0}, MeasurableSpace.comap (X j.val) ‹MeasurableSpace Z›
         @Measurable Omega (Statlib.Imported.SGDState d) past inferInstance B) ∧
        Measure.map B Q = pi.toMeasure ∧
        ∀ x : Statlib.Imported.SGDState d,
          (∀ᵐ w ∂Q, Tendsto (fun n : ℕ => (List.range n).foldr
              (fun (i : ℕ) (u : Statlib.Imported.SGDState d) => F (u, X (-(i : ℤ)) w)) x)
            atTop (𝓝 (B w))) ∧
          (∀ f : BoundedContinuousFunction (Statlib.Imported.SGDState d) ℝ,
            Tendsto (fun n : ℕ => ∫ w, f ((List.range n).foldl
              (fun (u : Statlib.Imported.SGDState d) (i : ℕ) => F (u, X ((i : ℤ) + 1) w)) x) ∂Q)
              atTop (𝓝 (∫ y, f y ∂pi.toMeasure))))))
axiom ext_wu_and_shao_2004_remark_1_stationary_law_103826e3 : (open Filter MeasureTheory ProbabilityTheory Topology in (open scoped ENNReal in (∀ {Omega Z : Type*} [MeasurableSpace Omega] [MeasurableSpace Z]
    {d : ℕ} (Q : Measure Omega) [IsProbabilityMeasure Q]
    (X : ℤ → Omega → Z) (F : Statlib.Imported.SGDState d × Z → Statlib.Imported.SGDState d)
    (hX : ∀ j : ℤ, Measurable (X j)) (hIndep : iIndepFun X Q)
    (hIdent : ∀ j : ℤ, IdentDistrib (X j) (X 1) Q Q)
    (hF : Measurable F)
    (p : ℝ) (a : Statlib.Imported.SGDState d) (rho : ℝ)
    (hp : 1 < p) (hrhoPos : 0 < rho) (hrhoLt : rho < 1)
    (hAnchor : (∫⁻ w, ENNReal.ofReal (‖F (a, X 1 w) - a‖ ^ p) ∂Q) < ∞)
    (hContract : ∀ x y : Statlib.Imported.SGDState d,
      (∫⁻ w, ENNReal.ofReal (‖F (x, X 1 w) - F (y, X 1 w)‖ ^ p) ∂Q) ≤
        ENNReal.ofReal (rho ^ p * ‖x - y‖ ^ p)),
    let innovationLaw := Measure.map (X 1) Q
    let stationary := fun pi : ProbabilityMeasure (Statlib.Imported.SGDState d) =>
      Measure.map F (pi.toMeasure.prod innovationLaw) = pi.toMeasure
    ∃ pi : ProbabilityMeasure (Statlib.Imported.SGDState d),
      stationary pi ∧
      (∀ other : ProbabilityMeasure (Statlib.Imported.SGDState d), stationary other → other = pi) ∧
      ∃ B : Omega → Statlib.Imported.SGDState d,
        (let past := ⨆ j : {j : ℤ // j ≤ 0}, MeasurableSpace.comap (X j.val) ‹MeasurableSpace Z›
         @Measurable Omega (Statlib.Imported.SGDState d) past inferInstance B) ∧
        Measure.map B Q = pi.toMeasure ∧
        ∀ x : Statlib.Imported.SGDState d,
          (∀ᵐ w ∂Q, Tendsto (fun n : ℕ => (List.range n).foldr
              (fun (i : ℕ) (u : Statlib.Imported.SGDState d) => F (u, X (-(i : ℤ)) w)) x)
            atTop (𝓝 (B w))) ∧
          (∀ f : BoundedContinuousFunction (Statlib.Imported.SGDState d) ℝ,
            Tendsto (fun n : ℕ => ∫ w, f ((List.range n).foldl
              (fun (u : Statlib.Imported.SGDState d) (i : ℕ) => F (u, X ((i : ℤ) + 1) w)) x) ∂Q)
              atTop (𝓝 (∫ y, f y ∂pi.toMeasure))))))

