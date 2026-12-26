import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base

open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem min_kernel_energy_pos_148f2d35 : ∀ (d b : ℝ) (hdb : d < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc d b))
    (hm0 : (∫ u in Set.Icc d b, f u) = 0)
    (hm1 : (∫ u in Set.Icc d b, u * f u) = 1),
    0 < (∫ u in Set.Icc d b, ∫ v in Set.Icc d b, min u v * f u * f v) := by
  /- @proof-region region.target-node.session.8c38375a8b2055b2 begin -/
  intro d b hdb f hf hm0 hm1
  let J := Set.Icc d b
  let μ : Measure ℝ := volume.restrict J
  have hJ : MeasurableSet J := measurableSet_Icc
  letI : IsFiniteMeasure μ := by
    dsimp [μ, J]
    infer_instance
  have hfi : Integrable f μ := hf.integrableOn_compact isCompact_Icc
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hS : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  let H : ℝ → ℝ → ℝ := fun t u => S.indicator (fun p => f p.2) (t, u)
  have hHi : Integrable (Function.uncurry H) (μ.prod μ) :=
    (hfi.comp_snd μ).indicator hS
  let W : ℝ → ℝ := fun t => ∫ u, H t u ∂μ
  have hWi : Integrable W μ := hHi.integral_prod_left
  have hcut (x : ℝ) (hx : x ∈ J) :
      (∫ t, (Set.Iic x).indicator (fun _ : ℝ => (1 : ℝ)) t ∂μ) = x - d := by
    have hinter : Set.Iic x ∩ J = Set.Icc d x := by
      ext t
      change (t ≤ x ∧ d ≤ t ∧ t ≤ b) ↔ (d ≤ t ∧ t ≤ x)
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hx.2⟩⟩
    rw [integral_indicator measurableSet_Iic, integral_const]
    change ((μ.restrict (Set.Iic x)) Set.univ).toReal • (1 : ℝ) = x - d
    rw [show μ.restrict (Set.Iic x) = volume.restrict (Set.Icc d x) by
      simp only [μ, Measure.restrict_restrict measurableSet_Iic, hinter]]
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hx.1)]
  have hHcut (t u : ℝ) :
      H t u = (Set.Iic u).indicator (fun _ : ℝ => (1 : ℝ)) t * f u := by
    by_cases h : t ≤ u <;> simp [H, S, Set.indicator, h]
  have hcol (u : ℝ) (hu : u ∈ J) : (∫ t, H t u ∂μ) = (u - d) * f u := by
    simp only [hHcut, integral_mul_const, hcut u hu]
  have hmem : ∀ᵐ u ∂μ, u ∈ J := ae_restrict_mem hJ
  change (∫ u, f u ∂μ) = 0 at hm0
  change (∫ u, u * f u ∂μ) = 1 at hm1
  have hm1i : Integrable (fun u => u * f u) μ :=
    ((continuous_id.continuousOn : ContinuousOn (fun u : ℝ => u) J).mul hf).integrableOn_compact
      isCompact_Icc
  have hWone : (∫ t, W t ∂μ) = 1 := by
    calc
      (∫ t, W t ∂μ) = ∫ u, ∫ t, H t u ∂μ ∂μ := integral_integral_swap hHi
      _ = ∫ u, (u - d) * f u ∂μ := by
        apply integral_congr_ae
        filter_upwards [hmem] with u hu using hcol u hu
      _ = ∫ u, u * f u - d * f u ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun u => sub_mul u d (f u)
      _ = 1 := by rw [integral_sub hm1i (hfi.const_mul d), integral_const_mul, hm1, hm0, mul_zero, sub_zero]
  let K : ℝ → ℝ → ℝ → ℝ := fun u t v => (Set.Iic u).indicator (fun s => H s v) t
  have hKi (u : ℝ) : Integrable (Function.uncurry (K u)) (μ.prod μ) := by
    change Integrable (((Prod.fst : ℝ × ℝ → ℝ) ⁻¹' Set.Iic u).indicator
      (Function.uncurry H)) (μ.prod μ)
    exact hHi.indicator (measurableSet_Iic.preimage measurable_fst)
  have hKr (u t : ℝ) : (∫ v, K u t v ∂μ) = (Set.Iic u).indicator W t := by
    by_cases h : t ≤ u <;> simp [K, W, Set.indicator, h]
  have hKc (u v : ℝ) (hu : u ∈ J) (hv : v ∈ J) :
      (∫ t, K u t v ∂μ) = (min u v - d) * f v := by
    have hmin : min u v ∈ J := ⟨le_min hu.1 hv.1, (min_le_left u v).trans hu.2⟩
    calc
      (∫ t, K u t v ∂μ) = ∫ t, (Set.Iic (min u v)).indicator (fun _ : ℝ => (1 : ℝ)) t * f v ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun t => ?_
        by_cases h₁ : t ≤ u <;> by_cases h₂ : t ≤ v <;>
          simp [K, H, S, Set.indicator, h₁, h₂]
      _ = _ := by rw [integral_mul_const, hcut _ hmin]
  have hrow (u : ℝ) (hu : u ∈ J) :
      (∫ v, min u v * f u * f v ∂μ) = (∫ t, (Set.Iic u).indicator W t ∂μ) * f u := by
    calc
      (∫ v, min u v * f u * f v ∂μ) = (∫ v, min u v * f v ∂μ) * f u := by
        rw [← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun v => by ring)
      _ = (∫ v, ((min u v - d) * f v + d * f v) ∂μ) * f u := by
        congr 1
        exact integral_congr_ae (Eventually.of_forall fun v => by ring)
      _ = (∫ v, ∫ t, K u t v ∂μ ∂μ) * f u := by
        have hi : Integrable (fun v => (min u v - d) * f v) μ := by
          apply (hKi u).integral_prod_right.congr
          filter_upwards [hmem] with v hv using hKc u v hu hv
        rw [integral_add hi (hfi.const_mul d), integral_const_mul, hm0, mul_zero, add_zero]
        congr 1
        apply integral_congr_ae
        filter_upwards [hmem] with v hv using (hKc u v hu hv).symm
      _ = _ := by
        rw [← integral_integral_swap (hKi u)]
        congr 1
        exact integral_congr_ae (Eventually.of_forall (hKr u))
  let L : ℝ → ℝ → ℝ := fun t u => (Set.Iic u).indicator W t * f u
  have hLi : Integrable (Function.uncurry L) (μ.prod μ) := by
    have hi := (hWi.mul_prod hfi).indicator hS
    apply hi.congr
    refine Eventually.of_forall fun p => ?_
    rcases p with ⟨t, u⟩
    by_cases h : t ≤ u <;> simp [L, S, Function.uncurry, Set.indicator, h]
  have hLrow (t : ℝ) : (∫ u, L t u ∂μ) = W t * W t := by
    calc
      (∫ u, L t u ∂μ) = ∫ u, W t * H t u ∂μ := by
        apply integral_congr_ae
        refine Eventually.of_forall fun u => ?_
        by_cases h : t ≤ u <;> simp [L, H, S, Set.indicator, h]
      _ = _ := integral_const_mul (W t) (H t)
  have hsq : Integrable (fun t => W t * W t) μ :=
    hLi.integral_prod_left.congr (Eventually.of_forall hLrow)
  change 0 < (∫ u, ∫ v, min u v * f u * f v ∂μ ∂μ)
  calc
    0 < (∫ t, W t * W t ∂μ) := by
      have hn : 0 ≤ᶠ[ae μ] (fun t => W t * W t) :=
        Eventually.of_forall fun t => mul_self_nonneg (W t)
      have hnon : 0 ≤ (∫ t, W t * W t ∂μ) :=
        integral_nonneg fun t => mul_self_nonneg (W t)
      refine lt_of_le_of_ne hnon ?_
      intro heq
      have hz : (fun t => W t * W t) =ᶠ[ae μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hn hsq).mp heq.symm
      have hwz : W =ᶠ[ae μ] 0 := by
        filter_upwards [hz] with t ht
        change W t * W t = 0 at ht
        exact (mul_eq_zero.mp ht).elim id id
      have hzint := integral_congr_ae hwz
      change (∫ t, W t ∂μ) = (∫ _ : ℝ, (0 : ℝ) ∂μ) at hzint
      rw [hWone, integral_zero] at hzint
      exact one_ne_zero hzint
    _ = ∫ t, ∫ u, L t u ∂μ ∂μ :=
      integral_congr_ae (Eventually.of_forall fun t => (hLrow t).symm)
    _ = ∫ u, ∫ t, L t u ∂μ ∂μ := integral_integral_swap hLi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hmem] with u hu
      change (∫ t, (Set.Iic u).indicator W t * f u ∂μ) = _
      rw [integral_mul_const]
      exact (hrow u hu).symm
  /- @proof-region region.target-node.session.8c38375a8b2055b2 end -/

end Statlib.Imported
