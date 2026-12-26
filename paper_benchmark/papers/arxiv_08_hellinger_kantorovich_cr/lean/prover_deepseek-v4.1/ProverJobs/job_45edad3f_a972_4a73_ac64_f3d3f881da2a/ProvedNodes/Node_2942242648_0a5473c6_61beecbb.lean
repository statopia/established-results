import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2874400579_d5df0d7b_fea665c3

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter Topology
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
theorem ac_uniform_l1_limit_final_0a5473c6 : ∀ (Mseq : ℕ → ℝ → ℝ) (M : ℝ → ℝ)
    (Rseq : ℕ → ℝ → ℝ) (R : ℝ → ℝ)
    (hM_uniform : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → |Mseq k t - M t| ≤ η)
    (hACk : ∀ k : ℕ, AbsolutelyContinuousOnInterval (Mseq k) 0 1)
    (hDERk : ∀ k : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt (Mseq k) (Rseq k t) t)
    (hR_int : Integrable R (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ k : ℕ, Integrable (Rseq k) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hR_l1 : Tendsto
      (fun k : ℕ => ∫ t : ℝ,
        |Rseq k t - R t| ∂(volume.restrict (Set.Icc (0 : ℝ) 1)))
      atTop (𝓝 0)),
    AbsolutelyContinuousOnInterval M 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt M (R t) t := by
  /- @proof-region region.target-node.session.f1a414574516c5bd begin -/
  intro Mseq M Rseq R hM_uniform hACk hDERk hR_int hR_l1
  have h_FTC : ∀ (k : ℕ) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      ∫ t : ℝ in (0 : ℝ)..x, Rseq k t = Mseq k x - Mseq k 0 := by
    intro k x hx
    exact absolutely_continuous_ftc_ae_deriv_d5df0d7b
      (Mseq k) (Rseq k) (hACk k) (hR_int.2 k) (hDERk k) x hx
  have h_int_eq : ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 →
      M x - M 0 = ∫ t : ℝ in (0 : ℝ)..x, R t := by
    intro x hx
    have hconv : ∀ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 →
        Tendsto (fun k : ℕ => Mseq k y) atTop (𝓝 (M y)) := by
      intro y hy
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases hM_uniform (ε / 2) (half_pos hε) with ⟨K, hK⟩
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt (hK k hk y hy) (half_lt_self hε)
    have hzeroI : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor <;> norm_num
    have hL : Tendsto (fun k : ℕ => Mseq k x - Mseq k 0)
        atTop (𝓝 (M x - M 0)) :=
      Tendsto.sub (hconv x hx) (hconv 0 hzeroI)
    have h0x : (0 : ℝ) ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hIoc_subset : Set.Ioc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      exact ⟨le_of_lt ht.1, ht.2.trans hx1⟩
    have hsubI : Set.uIcc (0 : ℝ) x ⊆ Set.Icc (0 : ℝ) 1 := by
      intro t ht
      rw [Set.uIcc_of_le h0x] at ht
      exact ⟨ht.1, ht.2.trans hx1⟩
    have hbound : ∀ k : ℕ,
        |(∫ t : ℝ in (0 : ℝ)..x, Rseq k t) - ∫ t : ℝ in (0 : ℝ)..x, R t|
          ≤ ∫ t : ℝ in Set.Icc (0 : ℝ) 1, |Rseq k t - R t| := by
      intro k
      have hIntRk : IntervalIntegrable (Rseq k) volume 0 x :=
        MeasureTheory.IntegrableOn.intervalIntegrable
          (MeasureTheory.IntegrableOn.mono_set (hR_int.2 k) hsubI)
      have hIntR : IntervalIntegrable R volume 0 x :=
        MeasureTheory.IntegrableOn.intervalIntegrable
          (MeasureTheory.IntegrableOn.mono_set hR_int.1 hsubI)
      rw [← intervalIntegral.integral_sub hIntRk hIntR]
      have h1 : |∫ t : ℝ in (0 : ℝ)..x, (Rseq k t - R t)|
          ≤ ∫ t : ℝ in (0 : ℝ)..x, |Rseq k t - R t| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm
            (f := fun t : ℝ => Rseq k t - R t) h0x
      have hIntAbsIcc :
          IntegrableOn (fun t : ℝ => |Rseq k t - R t|) (Set.Icc (0 : ℝ) 1) volume :=
        ((hR_int.2 k).sub hR_int.1).abs
      have h2 : ∫ t : ℝ in (0 : ℝ)..x, |Rseq k t - R t|
          ≤ ∫ t : ℝ in Set.Icc (0 : ℝ) 1, |Rseq k t - R t| := by
        rw [intervalIntegral.integral_of_le h0x]
        exact MeasureTheory.setIntegral_mono_set hIntAbsIcc
          (Filter.Eventually.of_forall fun t => abs_nonneg (Rseq k t - R t))
          (Filter.Eventually.of_forall fun t ht => hIoc_subset ht)
      exact le_trans h1 h2
    have hdiff0 : Tendsto
        (fun k : ℕ =>
          (∫ t : ℝ in (0 : ℝ)..x, Rseq k t) - ∫ t : ℝ in (0 : ℝ)..x, R t)
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendsto_atTop] at hR_l1
      rcases hR_l1 ε hε with ⟨K, hK⟩
      refine ⟨K, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hKabs : |(∫ t : ℝ in Set.Icc (0 : ℝ) 1, |Rseq k t - R t|)| < ε := by
        simpa [Real.dist_eq] using hK k hk
      have hKlt : (∫ t : ℝ in Set.Icc (0 : ℝ) 1, |Rseq k t - R t|) < ε :=
        lt_of_le_of_lt (le_abs_self _) hKabs
      exact lt_of_le_of_lt (hbound k) hKlt
    have hRlim : Tendsto (fun k : ℕ => ∫ t : ℝ in (0 : ℝ)..x, Rseq k t)
        atTop (𝓝 (∫ t : ℝ in (0 : ℝ)..x, R t)) := by
      have hadd := hdiff0.add
        (tendsto_const_nhds (x := ∫ t : ℝ in (0 : ℝ)..x, R t))
      simpa [sub_add_cancel] using hadd
    have hfun : (fun k : ℕ => Mseq k x - Mseq k 0) =
        (fun k : ℕ => ∫ t : ℝ in (0 : ℝ)..x, Rseq k t) := by
      funext k
      exact (h_FTC k x hx).symm
    rw [hfun] at hL
    exact (tendsto_nhds_unique hRlim hL).symm
  have hR_intervalInt : IntervalIntegrable R volume 0 1 :=
    MeasureTheory.IntegrableOn.intervalIntegrable
      (by
        simpa [Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using hR_int.1)
  constructor
  · rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    have hIntAC : AbsolutelyContinuousOnInterval
        (fun x : ℝ => ∫ v : ℝ in (0 : ℝ)..x, R v) 0 1 :=
      IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral
        hR_intervalInt (by simp)
    rw [absolutelyContinuousOnInterval_iff] at hIntAC
    rcases hIntAC ε hε with ⟨δ, hδ, hδbound⟩
    refine ⟨δ, hδ, fun E hE hlen => ?_⟩
    have hsum := hδbound E hE hlen
    have hE' := hE
    simp only [AbsolutelyContinuousOnInterval.disjWithin] at hE'
    have h01u : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)
    have hsum_eq :
        (∑ i ∈ Finset.range E.1, dist (M (E.2 i).1) (M (E.2 i).2))
          = ∑ i ∈ Finset.range E.1,
              dist ((fun x : ℝ => ∫ v : ℝ in (0 : ℝ)..x, R v) (E.2 i).1)
                ((fun x : ℝ => ∫ v : ℝ in (0 : ℝ)..x, R v) (E.2 i).2) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hend := hE'.1 i hi
      have haI : (E.2 i).1 ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [h01u] using hend.1
      have hbI : (E.2 i).2 ∈ Set.Icc (0 : ℝ) 1 := by
        simpa [h01u] using hend.2
      have haeq := h_int_eq (E.2 i).1 haI
      have hbeq := h_int_eq (E.2 i).2 hbI
      have hMa : M (E.2 i).1 = M 0 + ∫ v : ℝ in (0 : ℝ)..(E.2 i).1, R v := by
        linarith
      have hMb : M (E.2 i).2 = M 0 + ∫ v : ℝ in (0 : ℝ)..(E.2 i).2, R v := by
        linarith
      rw [Real.dist_eq, Real.dist_eq, hMa, hMb]
      ring
    rw [hsum_eq]
    exact hsum
  · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hF_ae : ∀ᵐ t : ℝ ∂volume, t ∈ Set.uIcc (0 : ℝ) 1 →
        ∀ c ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => ∫ v : ℝ in c..x, R v) (R t) t :=
      IntervalIntegrable.ae_hasDerivAt_integral hR_intervalInt
    have hvol_pair : volume ({0, 1} : Set ℝ) = 0 := by
      rw [show ({0, 1} : Set ℝ) = ({0} : Set ℝ) ∪ ({1} : Set ℝ) by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]]
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    have hnot_end : ∀ᵐ t : ℝ ∂volume, t ≠ (0 : ℝ) ∧ t ≠ (1 : ℝ) := by
      rw [MeasureTheory.ae_iff]
      have hset : {t : ℝ | ¬(t ≠ (0 : ℝ) ∧ t ≠ (1 : ℝ))} = ({0, 1} : Set ℝ) := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hset]
      exact hvol_pair
    filter_upwards [hF_ae, hnot_end] with t hFt hne htI
    have h01u : Set.uIcc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 :=
      Set.uIcc_of_le (show (0 : ℝ) ≤ 1 by norm_num)
    have ht_u : t ∈ Set.uIcc (0 : ℝ) 1 := by simpa [h01u] using htI
    have h0_u : (0 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := by simp
    have htG : HasDerivAt (fun x : ℝ => ∫ v : ℝ in (0 : ℝ)..x, R v) (R t) t :=
      hFt ht_u 0 h0_u
    have hht : HasDerivAt (fun x : ℝ => M 0 + ∫ v : ℝ in (0 : ℝ)..x, R v) (R t) t :=
      htG.const_add (M 0)
    have ht_ne0 : (0 : ℝ) < t := lt_of_le_of_ne htI.1 (Ne.symm hne.1)
    have ht_lt1 : t < 1 := lt_of_le_of_ne htI.2 hne.2
    have hr : 0 < min t (1 - t) := lt_min ht_ne0 (by linarith)
    have hev_mem : ∀ᶠ y : ℝ in 𝓝 t, y ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Metric.ball_mem_nhds t hr] with y hy
      have hy' : |y - t| < min t (1 - t) := by
        simpa [Metric.mem_ball, Real.dist_eq] using hy
      rcases abs_lt.mp hy' with ⟨hyl, hyu⟩
      have hpos : (0 : ℝ) < y := by
        have hr_le : min t (1 - t) ≤ t := min_le_left _ _
        linarith
      have hlt1 : y < (1 : ℝ) := by
        have hr_le : min t (1 - t) ≤ 1 - t := min_le_right _ _
        linarith
      exact ⟨le_of_lt hpos, le_of_lt hlt1⟩
    have heq : M =ᶠ[𝓝 t]
        (fun y : ℝ => M 0 + ∫ v : ℝ in (0 : ℝ)..y, R v) := by
      filter_upwards [hev_mem] with y hy
      have hy_eq := h_int_eq y hy
      linarith
    exact hht.congr_of_eventuallyEq heq
  /- @proof-region region.target-node.session.f1a414574516c5bd end -/

end Statlib.Imported

