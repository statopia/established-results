import AppendixD1
import AppendixB5
import AppendixB2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

/-! ## Noiseless coupling (Appendix D) -/

/-- Projection of a sample `(X, β, z)` onto the noiseless sample `(X, β, 0)`. -/
def projNoiseless {n p : ℕ} (ω : Sample n p) : Sample n p :=
  (ω.1, ω.2.1, (0 : Fin n → ℝ))

lemma measurable_projNoiseless {n p : ℕ} :
    Measurable (projNoiseless (n := n) (p := p)) := by
  unfold projNoiseless
  exact (measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk measurable_const)

lemma noiseMeasure_zero_eq_dirac (n : ℕ) :
    noiseMeasure n 0 = Measure.dirac (0 : Fin n → ℝ) := by
  have hvar : noiseVar 0 = 0 := by
    ext
    simp [noiseVar]
  have hμ : ∀ _ : Fin n,
      gaussianReal (0 : ℝ) (noiseVar 0) = Measure.dirac (0 : ℝ) := by
    intro _
    rw [hvar]
    exact gaussianReal_zero_var (0 : ℝ)
  unfold noiseMeasure
  change Measure.pi (fun _ : Fin n => gaussianReal (0 : ℝ) (noiseVar 0)) =
    Measure.dirac (0 : Fin n → ℝ)
  rw [show (fun _ : Fin n => gaussianReal (0 : ℝ) (noiseVar 0)) =
      (fun _ : Fin n => Measure.dirac (0 : ℝ)) from funext hμ]
  refine Measure.pi_eq ?_
  intro s hs
  rw [Measure.dirac_apply' _ (MeasurableSet.pi Set.countable_univ (fun i _ => hs i))]
  by_cases hmem : (0 : Fin n → ℝ) ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hmem]
    change (1 : ENNReal) = ∏ i : Fin n, Measure.dirac (0 : ℝ) (s i)
    have hall : ∀ i, (0 : ℝ) ∈ s i := fun i => (Set.mem_pi.mp hmem) i (Set.mem_univ i)
    calc
      (1 : ENNReal) = ∏ _i : Fin n, (1 : ENNReal) := by simp
      _ = ∏ i : Fin n, Measure.dirac (0 : ℝ) (s i) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (hall i)]
        rfl
  · rw [Set.indicator_of_notMem hmem]
    change (0 : ENNReal) = ∏ j : Fin n, Measure.dirac (0 : ℝ) (s j)
    have hnot : ¬ ∀ i, (0 : ℝ) ∈ s i := by
      intro hall
      exact hmem (Set.mem_pi.mpr (fun i _ => hall i))
    push_neg at hnot
    obtain ⟨i, hi⟩ := hnot
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

lemma map_projNoiseless_modelMeasure {n p : ℕ} {σ : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] :
    (modelMeasure n p σ ν).map (projNoiseless (n := n) (p := p)) =
      modelMeasure n p 0 ν := by
  unfold modelMeasure
  change ((designMeasure n p).prod
      ((priorMeasure p ν).prod (noiseMeasure n σ))).map
      (Prod.map id (Prod.map id (fun _ : Fin n → ℝ => (0 : Fin n → ℝ)))) =
    (designMeasure n p).prod ((priorMeasure p ν).prod (noiseMeasure n 0))
  rw [← Measure.map_prod_map _ _ measurable_id
    (measurable_id.prodMap measurable_const)]
  simp only [Measure.map_id]
  congr 1
  rw [← Measure.map_prod_map _ _ measurable_id measurable_const]
  simp only [Measure.map_id]
  congr 1
  have hconst : (noiseMeasure n σ).map
      (fun _ : Fin n → ℝ => (0 : Fin n → ℝ)) = Measure.dirac (0 : Fin n → ℝ) := by
    rw [Measure.map_const]
    have huniv : noiseMeasure n σ Set.univ = 1 := measure_univ
    rw [huniv, one_smul]
  rw [hconst, noiseMeasure_zero_eq_dirac]

/-- Distributional transfer from the noisy experiment to the noiseless one along
the projection `(X, β, z) ↦ (X, β, 0)`. -/
lemma tendstoProbOne_zero_of_proj {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    [hν : IsProbabilityMeasure ν]
    {A : ∀ k, Set (Sample (n k) (p k))}
    (hA : ∀ k, MeasurableSet (A k))
    (h : TendstoProbOne (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k => (projNoiseless (n := n k) (p := p k)) ⁻¹' A k)) :
    TendstoProbOne (fun k => modelMeasure (n k) (p k) 0 ν) A := by
  unfold TendstoProbOne at *
  have hEq : ∀ k, (modelMeasure (n k) (p k) 0 ν (A k)).toReal =
      ((modelMeasure (n k) (p k) σ ν)
        ((projNoiseless (n := n k) (p := p k)) ⁻¹' A k)).toReal := by
    intro k
    have hmap := map_projNoiseless_modelMeasure (n := n k) (p := p k) (σ := σ) (ν := ν)
    rw [← hmap]
    exact congrArg ENNReal.toReal
      (Measure.map_apply (μ := modelMeasure (n k) (p k) σ ν)
        measurable_projNoiseless (hA k))
  simpa [hEq] using h

lemma tendstoInProb_zero_of_proj {n p : ℕ → ℕ} {σ : ℝ} {ν : Measure ℝ}
    [hν : IsProbabilityMeasure ν]
    {f : ∀ k, Sample (n k) (p k) → ℝ} {c : ℝ}
    (hf : ∀ k, Measurable (f k))
    (h : TendstoInProb (fun k => modelMeasure (n k) (p k) σ ν)
      (fun k ω => f k (projNoiseless (n := n k) (p := p k) ω)) c) :
    TendstoInProb (fun k => modelMeasure (n k) (p k) 0 ν) f c := by
  intro tol htol
  let B : ∀ k, Set (Sample (n k) (p k)) := fun k =>
    {ω | tol ≤ |f k ω - c|}
  have hB : ∀ k, MeasurableSet (B k) := fun k =>
    measurableSet_le measurable_const (((hf k).sub_const c).abs)
  have hfun :
      (fun k => (modelMeasure (n k) (p k) 0 ν (B k)).toReal) =
      (fun k => (modelMeasure (n k) (p k) σ ν
        {ω | tol ≤ |f k (projNoiseless (n := n k) (p := p k) ω) - c|}).toReal) := by
    funext k
    have hmap := map_projNoiseless_modelMeasure (n := n k) (p := p k) (σ := σ) (ν := ν)
    rw [← hmap]
    have happly := Measure.map_apply (μ := modelMeasure (n k) (p k) σ ν)
      (f := projNoiseless (n := n k) (p := p k)) measurable_projNoiseless (hB k)
    simpa [B, Set.preimage_setOf_eq] using congrArg ENNReal.toReal happly
  rw [hfun]
  simpa [B] using h tol htol

end
end LassoFDR
