import AppendixB
set_option maxHeartbeats 50000
set_option diagnostics true
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

instance designMeasure_isProbability (n p : ℕ) : IsProbabilityMeasure (designMeasure n p) := by
  unfold designMeasure
  infer_instance

instance noiseMeasure_isProbability (n : ℕ) (σ : ℝ) : IsProbabilityMeasure (noiseMeasure n σ) := by
  unfold noiseMeasure
  infer_instance

instance priorMeasure_isProbability (p : ℕ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (priorMeasure p P) := by
  unfold priorMeasure
  infer_instance

lemma wlln_pi_sq {r : ℕ → ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : Integrable (fun x : ℝ => x ^ 2) μ) (hr : Tendsto r atTop atTop) :
    TendstoInProb (Ω := fun k => Fin (r k) → ℝ)
      (fun k => Measure.pi (fun _ : Fin (r k) => μ))
      (fun k (x : Fin (r k) → ℝ) => (‖WithLp.toLp 2 x‖ ^ 2) / (r k : ℝ))
      (∫ x, x ^ 2 ∂μ) := by
  have hw : TendstoInProb (Ω := fun r => Fin r → ℝ)
      (fun r => Measure.pi (fun _ : Fin r => μ))
      (fun r (x : Fin r → ℝ) => (r : ℝ)⁻¹ * ∑ i : Fin r, x i ^ 2)
      (∫ x, x ^ 2 ∂μ) := by
    simpa using wlln_pi_nonneg (μ := μ) (f := fun x : ℝ => x ^ 2)
      (by fun_prop) (fun x => sq_nonneg x) hμ2
  have hw' := TendstoInProb.comp_atTop (r := r) hr hw
  refine TendstoInProb.congr_eventually ?_ hw'
  filter_upwards [hr.eventually (Ioi_mem_atTop 0)] with k _
  intro x
  rw [norm_sq_eq_sum_sq]
  simp
  rw [div_eq_mul_inv, mul_comm]

lemma test_lift_beta {n p : ℕ → ℕ} {σ : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP2 : Integrable (fun x : ℝ => x ^ 2) P)
    (hp : Tendsto p atTop atTop) :
    TendstoInProb (fun k => (designMeasure (n k) (p k)).prod
      ((priorMeasure (p k) P).prod (noiseMeasure (n k) σ)))
      (fun k ω => ‖betaOf ω‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂P) := by
  have hprior : TendstoInProb (Ω := fun k => Fin (p k) → ℝ)
      (fun k => priorMeasure (p k) P)
      (fun k (x : Fin (p k) → ℝ) => (‖WithLp.toLp 2 x‖ ^ 2) / (p k : ℝ))
      (∫ x, x ^ 2 ∂P) := by
    simpa [priorMeasure] using (wlln_pi_sq (r := p) hP2 hp)
  have hinner : TendstoInProb
      (fun k => (priorMeasure (p k) P).prod (noiseMeasure (n k) σ))
      (fun k (q : (Fin (p k) → ℝ) × (Fin (n k) → ℝ)) =>
        ‖WithLp.toLp 2 q.1‖ ^ 2 / (p k : ℝ))
      (∫ x, x ^ 2 ∂P) :=
    TendstoInProb.lift_fst_prod
      (Ω := fun k => Fin (p k) → ℝ)
      (α := fun k => Fin (p k) → ℝ)
      (β := fun k => Fin (n k) → ℝ)
      (μ := fun k => priorMeasure (p k) P)
      (ν := fun k => noiseMeasure (n k) σ) hprior
  exact TendstoInProb.lift_snd_prod
    (Ω := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
    (α := fun k => Fin (p k) → ℝ)
    (μ := fun k => designMeasure (n k) (p k))
    (ν := fun k => (Fin (p k) → ℝ) × (Fin (n k) → ℝ))
    (μ' := fun k => (priorMeasure (p k) P).prod (noiseMeasure (n k) σ)) hinner

end
end LassoFDR
