import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2596721423_dc79d5ec_fdb89eb7

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ae_has_deriv_at_of_ac_derivative_approximants_8824aad8 : ∀ (Mk : ℕ → ℝ → ℝ) (M : ℝ → ℝ) (Dk : ℕ → ℝ → ℝ) (D : ℝ → ℝ)
    (q : ℝ → ℝ) (C : ℝ)
    (hq_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q t)
    (hq_int : Integrable q (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hMk_close : ∀ (k : ℕ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      |Mk k t - M t| ≤ 1 / ((k : ℝ) + 1))
    (hMk_ac : ∀ k : ℕ, AbsolutelyContinuousOnInterval (Mk k) 0 1)
    (hMk_deriv : ∀ k : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt (Mk k) (Dk k t) t)
    (hDk_close : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ k : ℕ, |Dk k t - D t| ≤ C * (1 / ((k : ℝ) + 1)) * q t),
    AbsolutelyContinuousOnInterval M 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), HasDerivAt M (D t) t := by
  /- @proof-region region.target-node.session.32a7e66c0aed941a begin -/
  intro Mk M Dk D q C hq_nonneg hq_int hMk_close hMk_ac hMk_deriv hDk_close
  have hIcc_mem : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), t ∈ Set.Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have hD_bound : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ k : ℕ, |Dk k t - D t| ≤ |C| * (1 / ((k : ℝ) + 1)) * q t := by
    filter_upwards [hDk_close, hIcc_mem] with t ht htm k
    have hq := hq_nonneg t htm
    have ha : 0 ≤ (1 : ℝ) / ((k : ℝ) + 1) := by positivity
    by_cases hC : 0 ≤ C
    · rw [abs_of_nonneg hC]
      exact ht k
    · have hCneg : C < 0 := lt_of_not_ge hC
      have hR : C * (1 / ((k : ℝ) + 1)) * q t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hCneg) ha) hq
      have hzero : |Dk k t - D t| = 0 :=
        le_antisymm (le_trans (ht k) hR) (abs_nonneg _)
      rw [hzero]
      exact mul_nonneg (mul_nonneg (abs_nonneg C) ha) hq
  have hFTC_data : ∀ k : ℕ,
      Integrable (Dk k) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          Mk k t - Mk k 0 = ∫ s in (0 : ℝ)..t, Dk k s := by
    intro k
    exact absolutely_continuous_ftc_of_ae_has_deriv_at_dc79d5ec
      (Mk k) (Dk k) (hMk_ac k) (hMk_deriv k)
  have hDk_int : ∀ k : ℕ, Integrable (Dk k) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    fun k => (hFTC_data k).1
  have hFTC : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Mk k t - Mk k 0 = ∫ s in (0 : ℝ)..t, Dk k s :=
    fun k => (hFTC_data k).2
  have hconv : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      Tendsto (fun k : ℕ => Dk k t) atTop (nhds (D t)) := by
    filter_upwards [hD_bound] with t ht
    have hscaled : Tendsto (fun k : ℕ => |C| * (1 / ((k : ℝ) + 1)) * q t) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => |C| * (1 / ((k : ℝ) + 1))) atTop (nhds (|C| * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |C|
      have h2 := h1.mul_const (q t)
      simpa using h2
    have hdiff : Tendsto (fun k : ℕ => Dk k t - D t) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun k => ?_) hscaled
      simpa [Real.norm_eq_abs] using ht k
    have hconst : Tendsto (fun _ : ℕ => D t) atTop (nhds (D t)) := tendsto_const_nhds
    have hsum := hdiff.add hconst
    simpa using hsum
  have hD_aesm : AEStronglyMeasurable D (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    aestronglyMeasurable_of_tendsto_ae (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) atTop
      (fun k => (hDk_int k).aestronglyMeasurable) hconv
  have hDk0_abs_int : Integrable (fun t => |Dk 0 t|) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs] using (hDk_int 0).norm
  have hq_scaled : Integrable (fun t => |C| * q t) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hq_int.const_mul |C|
  have hmajor_int : Integrable (fun t => |Dk 0 t| + |C| * q t)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hDk0_abs_int.add hq_scaled
  have hD_int : Integrable D (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine hmajor_int.mono' hD_aesm ?_
    filter_upwards [hD_bound] with t ht
    have h0 : |Dk 0 t - D t| ≤ |C| * q t := by
      simpa using ht 0
    have htri : |D t| ≤ |Dk 0 t| + |Dk 0 t - D t| := by
      calc
        |D t| = |Dk 0 t - (Dk 0 t - D t)| := by ring_nf
        _ ≤ |Dk 0 t| + |Dk 0 t - D t| := abs_sub _ _
    have hle : |D t| ≤ |Dk 0 t| + |C| * q t := by linarith
    simpa [Real.norm_eq_abs] using hle
  have hD_interval : IntervalIntegrable D volume (0 : ℝ) 1 := by
    have hOn : IntegrableOn D (Set.uIcc (0 : ℝ) 1) volume := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hD_int
    exact hOn.intervalIntegrable
  have hIntOn : ∀ {f : ℝ → ℝ},
      Integrable f (volume.restrict (Set.Icc (0 : ℝ) 1)) →
      ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → IntervalIntegrable f volume (0 : ℝ) t := by
    intro f hf t ht
    have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le ht.1]
      intro x hx
      exact ⟨hx.1, le_trans hx.2 ht.2⟩
    have hfIcc : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume := hf
    exact (hfIcc.mono_set hsub).intervalIntegrable
  have hIntDiff : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |(∫ s in (0 : ℝ)..t, Dk k s) - ∫ s in (0 : ℝ)..t, D s| ≤
        |C| * (1 / ((k : ℝ) + 1)) * (∫ x, q x ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    intro k t ht
    have hintDk : IntervalIntegrable (Dk k) volume (0 : ℝ) t := hIntOn (hDk_int k) ht
    have hintD : IntervalIntegrable D volume (0 : ℝ) t := hIntOn hD_int ht
    have hfabs_int : Integrable (fun x => |Dk k x - D x|)
        (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
      simpa [Real.norm_eq_abs] using ((hDk_int k).sub hD_int).norm
    have hsub_int : Set.Ioc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨le_of_lt hx.1, le_trans hx.2 ht.2⟩
    calc
      |(∫ s in (0 : ℝ)..t, Dk k s) - ∫ s in (0 : ℝ)..t, D s| =
          |∫ s in (0 : ℝ)..t, (Dk k s - D s)| := by
        rw [intervalIntegral.integral_sub hintDk hintD]
      _ = ‖∫ s in (0 : ℝ)..t, (Dk k s - D s)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ s in (0 : ℝ)..t, ‖Dk k s - D s‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht.1
      _ = ∫ s in (0 : ℝ)..t, |Dk k s - D s| := by
        simp only [Real.norm_eq_abs]
      _ ≤ ∫ x, |Dk k x - D x| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        rw [intervalIntegral.integral_of_le ht.1]
        change ∫ x in Set.Ioc (0 : ℝ) t, |Dk k x - D x| ∂volume ≤
          ∫ x in Set.Icc (0 : ℝ) 1, |Dk k x - D x| ∂volume
        refine setIntegral_mono_set hfabs_int ?_ ?_
        · exact Filter.Eventually.of_forall (fun x => abs_nonneg _)
        · exact Filter.Eventually.of_forall (fun x hx => hsub_int hx)
      _ ≤ ∫ x, (|C| * (1 / ((k : ℝ) + 1)) * q x)
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) := by
        refine integral_mono_ae hfabs_int (hq_int.const_mul _) ?_
        filter_upwards [hD_bound] with x hx
        exact hx k
      _ = |C| * (1 / ((k : ℝ) + 1)) *
          (∫ x, q x ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) := by
        rw [integral_const_mul]
  have hMk_tendsto : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k : ℕ => Mk k t) atTop (nhds (M t)) := by
    intro t ht
    have hinv : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hdiff : Tendsto (fun k : ℕ => Mk k t - M t) atTop (nhds 0) := by
      refine squeeze_zero_norm (fun k => ?_) hinv
      simpa [Real.norm_eq_abs] using hMk_close k t ht
    have hconst : Tendsto (fun _ : ℕ => M t) atTop (nhds (M t)) := tendsto_const_nhds
    have hsum := hdiff.add hconst
    simpa using hsum
  have hInt_tendsto : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k : ℕ => ∫ s in (0 : ℝ)..t, Dk k s) atTop
        (nhds (∫ s in (0 : ℝ)..t, D s)) := by
    intro t ht
    have hq_total : Tendsto
        (fun k : ℕ => |C| * (1 / ((k : ℝ) + 1)) *
          (∫ x, q x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => |C| * (1 / ((k : ℝ) + 1))) atTop (nhds (|C| * 0)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul |C|
      have h2 := h1.mul_const (∫ x, q x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
      simpa using h2
    have hdiff : Tendsto
        (fun k : ℕ => (∫ s in (0 : ℝ)..t, Dk k s) - ∫ s in (0 : ℝ)..t, D s)
        atTop (nhds 0) := by
      refine squeeze_zero_norm (fun k => ?_) hq_total
      simpa [Real.norm_eq_abs] using hIntDiff k t ht
    have hconst : Tendsto (fun _ : ℕ => ∫ s in (0 : ℝ)..t, D s) atTop
        (nhds (∫ s in (0 : ℝ)..t, D s)) := tendsto_const_nhds
    have hsum := hdiff.add hconst
    simpa using hsum
  have hM_repr : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      M t - M 0 = ∫ s in (0 : ℝ)..t, D s := by
    intro t ht
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hleft : Tendsto (fun k : ℕ => Mk k t - Mk k 0) atTop (nhds (M t - M 0)) :=
      (hMk_tendsto t ht).sub (hMk_tendsto 0 h0mem)
    have hright : Tendsto (fun k : ℕ => Mk k t - Mk k 0) atTop
        (nhds (∫ s in (0 : ℝ)..t, D s)) := by
      have hseq : (fun k : ℕ => Mk k t - Mk k 0) =
          fun k : ℕ => ∫ s in (0 : ℝ)..t, Dk k s := by
        funext k
        exact hFTC k t ht
      rw [hseq]
      exact hInt_tendsto t ht
    exact tendsto_nhds_unique hleft hright
  constructor
  · have hIntAC : AbsolutelyContinuousOnInterval
        (fun x => ∫ v in (0 : ℝ)..x, D v) 0 1 :=
      hD_interval.absolutelyContinuousOnInterval_intervalIntegral Set.left_mem_uIcc
    rw [absolutelyContinuousOnInterval_iff] at hIntAC ⊢
    intro ε hε
    obtain ⟨δ, hδ, hδprop⟩ := hIntAC ε hε
    refine ⟨δ, hδ, ?_⟩
    intro E hE hlen
    have hEorig := hE
    unfold AbsolutelyContinuousOnInterval.disjWithin at hE
    have hend : ∀ i ∈ Finset.range E.1,
        (E.2 i).1 ∈ Set.uIcc (0 : ℝ) 1 ∧ (E.2 i).2 ∈ Set.uIcc (0 : ℝ) 1 := hE.1
    have hEqsum :
        (∑ i ∈ Finset.range E.1, dist (M (E.2 i).1) (M (E.2 i).2)) =
          ∑ i ∈ Finset.range E.1,
            dist ((fun x => ∫ v in (0 : ℝ)..x, D v) (E.2 i).1)
              ((fun x => ∫ v in (0 : ℝ)..x, D v) (E.2 i).2) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hemp := hend i hi
      have hleftmem : (E.2 i).1 ∈ Set.Icc (0 : ℝ) 1 := by
        have h := hemp.1
        rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
      have hrightmem : (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
        have h := hemp.2
        rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h
      have hreprL := hM_repr (E.2 i).1 hleftmem
      have hreprR := hM_repr (E.2 i).2 hrightmem
      have hML : M (E.2 i).1 = M 0 + ∫ v in (0 : ℝ)..(E.2 i).1, D v := by
        linarith
      have hMR : M (E.2 i).2 = M 0 + ∫ v in (0 : ℝ)..(E.2 i).2, D v := by
        linarith
      rw [hML, hMR]
      simp only [Real.dist_eq]
      congr 1
      ring
    rw [hEqsum]
    exact hδprop E hEorig hlen
  · have hint_deriv := IntervalIntegrable.ae_hasDerivAt_integral
        (f := D) (a := (0 : ℝ)) (b := 1) hD_interval
    have hint_deriv_restrict : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        x ∈ Set.uIcc (0 : ℝ) 1 →
          ∀ c ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun y => ∫ t in c..y, D t) (D x) x :=
      MeasureTheory.ae_mono Measure.restrict_le_self hint_deriv
    have hIoo_mem : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
        x ∈ Set.Ioo (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [hint_deriv_restrict, hIoo_mem] with x hx hxmem
    have hx_uIcc : x ∈ Set.uIcc (0 : ℝ) 1 := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Set.Ioo_subset_Icc_self hxmem
    have hxDer : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, D t) (D x) x :=
      hx hx_uIcc 0 Set.left_mem_uIcc
    have hFDer : HasDerivAt (fun y => M 0 + (∫ t in (0 : ℝ)..y, D t)) (D x) x :=
      hxDer.const_add (M 0)
    have hmem_nhds : ∀ᶠ y in nhds x, y ∈ Set.Icc (0 : ℝ) 1 := by
      have hneigh : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hxmem
      exact Filter.mem_of_superset hneigh Set.Ioo_subset_Icc_self
    have hEq : M =ᶠ[nhds x] (fun y => M 0 + (∫ t in (0 : ℝ)..y, D t)) := by
      filter_upwards [hmem_nhds] with y hy
      have hyrepr := hM_repr y hy
      linarith
    exact hFDer.congr_of_eventuallyEq hEq
  /- @proof-region region.target-node.session.32a7e66c0aed941a end -/

end Statlib.Imported

