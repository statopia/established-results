import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base

open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem min_kernel_positive_of_moments_7394ff65 : ∀ (d b : ℝ) (hdb : d < b) (L : ℝ → ℝ)
    (hL : ContinuousOn L (Set.Icc d b))
    (hZero : (∫ u in Set.Icc d b, L u ∂volume) = 0)
    (hOne : (∫ u in Set.Icc d b, u * L u ∂volume) = 1),
    0 < (∫ u in Set.Icc d b,
      (∫ v in Set.Icc d b, min u v * L u * L v ∂volume) ∂volume) := by
  /- @proof-region region.target-node.session.f4d1bb858b239a3a begin -/
  intro d b hdb L hL hZero hOne
  have conv (f : ℝ → ℝ) : (∫ x in d..b, f x) = ∫ x in Set.Icc d b, f x := by
    rw [intervalIntegral.integral_of_le hdb.le, integral_Icc_eq_integral_Ioc]
  let F (x : ℝ) : ℝ := ∫ t in d..x, L t
  have hFd : F d = 0 := by simp [F]
  have hFb : F b = 0 := (conv L).trans hZero
  have iCont {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc d b))
      {a c : ℝ} (ha : d ≤ a) (hac : a ≤ c) (hc : c ≤ b) :
      IntervalIntegrable f volume a c := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hac]
    exact hf.mono fun _ hx => ⟨ha.trans hx.1, hx.2.trans hc⟩
  have cPrim {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc d b)) :
      ContinuousOn (fun x => ∫ t in d..x, f t) (Set.Icc d b) := by
    simpa only [Set.uIcc_of_le hdb.le] using
      (intervalIntegral.continuousOn_primitive_interval'
        (iCont hf le_rfl hdb.le le_rfl) (by simp [Set.uIcc_of_le hdb.le, hdb.le] : d ∈ Set.uIcc d b))
  have hF : ContinuousOn F (Set.Icc d b) := cPrim hL
  let G (x : ℝ) : ℝ := ∫ t in d..x, F t
  have hG : ContinuousOn G (Set.Icc d b) := cPrim hF
  have dPrim {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc d b))
      {x : ℝ} (hx : x ∈ Set.Ioo d b) :
      HasDerivAt (fun y => ∫ t in d..y, f t) (f x) x := by
    have hn := Icc_mem_nhds hx.1 hx.2
    apply intervalIntegral.integral_hasDerivAt_right (iCont hf le_rfl hx.1.le hx.2.le)
    · simpa only [nhdsWithin_eq_nhds.mpr hn] using
        (hf.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc x)
    · exact hf.continuousAt hn
  have parts (u v u' v' : ℝ → ℝ) {c : ℝ} (hdc : d ≤ c) (hcb : c ≤ b)
      (hu : ContinuousOn u (Set.Icc d b)) (hv : ContinuousOn v (Set.Icc d b))
      (hu' : ContinuousOn u' (Set.Icc d b)) (hv' : ContinuousOn v' (Set.Icc d b))
      (du : ∀ x ∈ Set.Ioo d b, HasDerivAt u (u' x) x)
      (dv : ∀ x ∈ Set.Ioo d b, HasDerivAt v (v' x) x) :
      (∫ x in d..c, u x * v' x) = u c * v c - u d * v d - ∫ x in d..c, u' x * v x := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · rw [Set.uIcc_of_le hdc]
      exact hu.mono fun _ hx => ⟨hx.1, hx.2.trans hcb⟩
    · rw [Set.uIcc_of_le hdc]
      exact hv.mono fun _ hx => ⟨hx.1, hx.2.trans hcb⟩
    · rw [min_eq_left hdc, max_eq_right hdc]
      exact fun x hx => du x ⟨hx.1, hx.2.trans_le hcb⟩
    · rw [min_eq_left hdc, max_eq_right hdc]
      exact fun x hx => dv x ⟨hx.1, hx.2.trans_le hcb⟩
    · exact iCont hu' le_rfl hdc hcb
    · exact iCont hv' le_rfl hdc hcb
  have idParts {c : ℝ} (hdc : d ≤ c) (hcb : c ≤ b) :
      (∫ x in d..c, x * L x) = c * F c - G c := by
    have h := parts id F (fun _ => 1) L hdc hcb continuous_id.continuousOn hF
      continuous_const.continuousOn hL (fun x _ => hasDerivAt_id x) (fun _ hx => dPrim hL hx)
    simpa [hFd, G] using h
  have hGb : G b = -1 := by
    have h := idParts hdb.le le_rfl
    rw [conv (fun x => x * L x), hOne, hFb, mul_zero, zero_sub] at h
    linarith
  have hKernel (u : ℝ) (hu : u ∈ Set.Icc d b) :
      (∫ v in Set.Icc d b, min u v * L u * L v) = -(G u * L u) := by
    let k (v : ℝ) := min u v * L u * L v
    have hk : ContinuousOn k (Set.Icc d b) :=
      (((continuous_const (y := u)).min continuous_id).continuousOn.mul
        continuous_const.continuousOn).mul hL
    have hleft : (∫ v in d..u, k v) = (∫ v in d..u, v * L v) * L u := by
      rw [← intervalIntegral.integral_mul_const]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hu.1]
      intro v hv
      dsimp [k]
      rw [min_eq_right hv.2]
      ring
    have hright : (∫ v in u..b, k v) = (u * L u) * (∫ v in u..b, L v) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hu.2]
      intro v hv
      dsimp [k]
      rw [min_eq_left hv.1]
    have htail : (∫ v in u..b, L v) = -F u := by
      have hs := intervalIntegral.integral_add_adjacent_intervals
        (iCont hL le_rfl hu.1 hu.2) (iCont hL hu.1 hu.2 le_rfl)
      change F u + (∫ v in u..b, L v) = F b at hs
      rw [hFb] at hs
      linarith
    change (∫ v in Set.Icc d b, k v) = _
    rw [← conv k, ← intervalIntegral.integral_add_adjacent_intervals
      (iCont hk le_rfl hu.1 hu.2) (iCont hk hu.1 hu.2 le_rfl),
      hleft, hright, idParts hu.1 hu.2, htail]
    ring
  have hEnergy :
      (∫ u in Set.Icc d b, (∫ v in Set.Icc d b, min u v * L u * L v)) =
        ∫ u in d..b, F u * F u := by
    have h := parts G F F L hdb.le le_rfl hG hF hF hL
      (fun _ hx => dPrim hF hx) (fun _ hx => dPrim hL hx)
    rw [hFd, hFb, mul_zero, mul_zero, sub_self, zero_sub] at h
    calc
      _ = ∫ u in Set.Icc d b, -(G u * L u) :=
        setIntegral_congr_fun measurableSet_Icc hKernel
      _ = ∫ u in d..b, -(G u * L u) := (conv _).symm
      _ = ∫ u in d..b, F u * F u := by
        rw [intervalIntegral.integral_neg, h, neg_neg]
  rw [hEnergy]
  apply intervalIntegral.integral_pos hdb (hF.mul hF)
  · exact fun x _ => mul_self_nonneg (F x)
  · by_contra! hn
    have hz : ∀ x ∈ Set.Icc d b, F x = 0 := by
      intro x hx
      have hh := hn x hx
      nlinarith
    have hh : G b = 0 := by
      calc
        G b = ∫ x in d..b, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [Set.uIcc_of_le hdb.le]
          exact hz
        _ = 0 := by simp
    linarith
  /- @proof-region region.target-node.session.f4d1bb858b239a3a end -/

end Statlib.Imported
