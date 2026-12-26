import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_974634790_b9b80088_bb19ab0f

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
theorem locally_lipschitz_fderiv_zero_ae_of_ae_zero_f19164ba : ∀ (d : ℕ) (μ : Measure (DataSpace d)) [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure (DataSpace d)))
    (h : DataSpace d → ℝ) (hh : LocallyLipschitz h)
    (hzero : ∀ᵐ x ∂μ, h x = 0),
    ∀ᵐ x ∂μ, fderiv ℝ h x = 0 := by
  /- @proof-region region.target-node.session.89a64bd6ea34abea begin -/
  intro d μ instμ hμ h hh hzero
  by_cases hd : d = 0
  · subst d
    refine Filter.Eventually.of_forall ?_
    intro x
    ext v
    have hv : v = 0 := Subsingleton.elim v 0
    rw [hv]
    exact map_zero _
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hdiff_vol : ∀ᵐ x ∂(volume : Measure (DataSpace d)), DifferentiableAt ℝ h x := by
      have hboss : ∀ n : ℕ,
          ∃ (K : NNReal) (g : DataSpace d → ℝ),
            LipschitzWith K g ∧
              Set.EqOn h g (Metric.closedBall (0 : DataSpace d) (n : ℝ)) := by
        intro n
        have hcomp : IsCompact (Metric.closedBall (0 : DataSpace d) (n : ℝ)) :=
          ProperSpace.isCompact_closedBall (0 : DataSpace d) (n : ℝ)
        rcases LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcomp
            (hh.locallyLipschitzOn (s := Metric.closedBall (0 : DataSpace d) (n : ℝ))) with
          ⟨K, hK⟩
        rcases hK.extend_real with ⟨g, hgLip, hgEq⟩
        exact ⟨K, g, hgLip, hgEq⟩
      choose K g hKlip hgEq using hboss
      have hcover : ∀ᵐ x ∂(volume : Measure (DataSpace d)),
          ∀ n : ℕ, x ∈ Metric.ball (0 : DataSpace d) (n : ℝ) →
            DifferentiableAt ℝ h x := by
        rw [MeasureTheory.ae_all_iff]
        intro n
        filter_upwards [(hKlip n).ae_differentiableAt] with x hgdiff
        intro hxball
        have hmem : Metric.ball (0 : DataSpace d) (n : ℝ) ∈ nhds x :=
          Metric.isOpen_ball.mem_nhds hxball
        have heq : h =ᶠ[nhds x] g n := by
          filter_upwards [hmem] with y hy
          exact (hgEq n) (Metric.ball_subset_closedBall hy)
        exact heq.differentiableAt_iff.mpr hgdiff
      filter_upwards [hcover] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖)
      exact hx n (by
        rw [Metric.mem_ball, dist_zero_right]
        exact hn)
    have hdiff_mu : ∀ᵐ x ∂μ, DifferentiableAt ℝ h x := by
      rw [MeasureTheory.ae_iff] at hdiff_vol ⊢
      exact hμ hdiff_vol
    have hdens_metric : ∀ᵐ x ∂μ,
        Filter.Tendsto
          (fun r : ℝ =>
            ((volume : Measure (DataSpace d))
                ({y : DataSpace d | h y = 0} ∩ Metric.closedBall x r)).toReal /
              ((volume : Measure (DataSpace d)) (Metric.closedBall x r)).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ)) := by
      let lam : Measure (DataSpace d) := volume
      let Z : Set (DataSpace d) := {y : DataSpace d | h y = 0}
      letI : IsUnifLocDoublingMeasure lam :=
        Measure.isUnifLocDoublingMeasureOfIsAddHaarMeasure lam
      have hbase : ∀ᵐ x ∂lam.restrict Z,
          Filter.Tendsto
            (fun r : ℝ => lam (Z ∩ Metric.closedBall x r) / lam (Metric.closedBall x r))
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ENNReal)) := by
        filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div lam Z (1 : ℝ)]
          with x hx
        have hx' := hx (l := nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
          (w := fun _ : ℝ => x) (δ := fun r : ℝ => r) Filter.tendsto_id ?_
        · simpa [one_mul] using hx'
        · filter_upwards [self_mem_nhdsWithin] with r hr
          rw [Metric.mem_closedBall]
          simpa using hr.le
      have hbase_real : ∀ᵐ x ∂lam.restrict Z,
          Filter.Tendsto
            (fun r : ℝ =>
              (lam (Z ∩ Metric.closedBall x r)).toReal /
                (lam (Metric.closedBall x r)).toReal)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ)) := by
        filter_upwards [hbase] with x hx
        have hcomp :=
          (ENNReal.tendsto_toReal (a := (1 : ENNReal)) (by simp)).comp hx
        have hcomp' : Filter.Tendsto
            (fun r : ℝ => ENNReal.toReal
              (lam (Z ∩ Metric.closedBall x r) / lam (Metric.closedBall x r)))
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ)) := by
          simpa only [Function.comp_apply] using hcomp
        simpa only [ENNReal.toReal_div, ENNReal.toReal_one] using hcomp'
      have hZcomp : μ Zᶜ = 0 := by
        have hzero' := hzero
        rw [MeasureTheory.ae_iff] at hzero'
        simpa [Z] using hzero'
      have hZmeas : MeasurableSet Z :=
        (isClosed_eq hh.continuous continuous_const).measurableSet
      rw [MeasureTheory.ae_iff]
      rw [MeasureTheory.ae_iff] at hbase_real
      let S : Set (DataSpace d) :=
        {x : DataSpace d |
          ¬ Filter.Tendsto
            (fun r : ℝ =>
              (lam (Z ∩ Metric.closedBall x r)).toReal /
                (lam (Metric.closedBall x r)).toReal)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ))}
      have hEq : (lam.restrict Z) S = lam (S ∩ Z) := by
        have houter := congrArg
          (fun m : OuterMeasure (DataSpace d) => (m : Set (DataSpace d) → ENNReal))
          (Measure.restrict_toOuterMeasure_eq_toOuterMeasure_restrict
            (μ := lam) hZmeas)
        have houter' := congrFun houter S
        simpa [OuterMeasure.restrict, Set.inter_comm] using houter'
      have hlamSZ : lam (S ∩ Z) = 0 := by
        rw [← hEq]
        exact hbase_real
      have hSZ : μ (S ∩ Z) = 0 := hμ hlamSZ
      refine measure_mono_null ?_ (measure_union_null hSZ hZcomp)
      intro x hx
      by_cases hxZ : x ∈ Z
      · exact Or.inl ⟨hx, hxZ⟩
      · exact Or.inr hxZ
    have hdens_euc : ∀ᵐ x ∂μ,
        Filter.Tendsto
          (fun r : ℝ =>
            ((volume : Measure (DataSpace d))
                ({y : DataSpace d | h y = 0} ∩
                  {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)})).toReal /
              ((volume : Measure (DataSpace d))
                {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ)) := by
      filter_upwards [hdens_metric] with x hx
      let c : ℝ := (d : ℝ)
      have hd1nat : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd
      have hc_pos : 0 < c := by
        dsimp [c]
        exact_mod_cast hdpos
      have hc_one : 1 ≤ c := by
        dsimp [c]
        exact_mod_cast hd1nat
      let Z : Set (DataSpace d) := {y : DataSpace d | h y = 0}
      have hZmeas : MeasurableSet Z :=
        (isClosed_eq hh.continuous continuous_const).measurableSet
      have hE_sub_B : ∀ ⦃r : ℝ⦄, 0 ≤ r →
          {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} ⊆
            Metric.closedBall x r := by
        intro r hr y hy
        rw [Metric.mem_closedBall, dist_eq_norm]
        rw [pi_norm_le_iff_of_nonneg hr]
        intro i
        have hy' : euclidNormSq (y - x) ≤ r ^ (2 : ℕ) := hy
        unfold euclidNormSq at hy'
        have hcoord_sq : ((y - x) i) ^ (2 : ℕ) ≤
            ∑ j : Fin d, ((y - x) j) ^ (2 : ℕ) :=
          Finset.single_le_sum (fun j _ => sq_nonneg ((y - x) j)) (Finset.mem_univ i)
        have hsq : ((y - x) i) ^ (2 : ℕ) ≤ r ^ (2 : ℕ) :=
          le_trans hcoord_sq hy'
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [hsq, hr]
      have hB_sub_E : ∀ ⦃r : ℝ⦄, 0 < r →
          Metric.closedBall x (r / c) ⊆
            {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} := by
        intro r hr y hy
        change euclidNormSq (y - x) ≤ r ^ (2 : ℕ)
        unfold euclidNormSq
        have hnorm : ‖y - x‖ ≤ r / c := by
          simpa [dist_eq_norm] using (Metric.mem_closedBall.mp hy)
        have hcoord : ∀ i : Fin d, |(y - x) i| ≤ r / c := by
          intro i
          have h1 : ‖(y - x) i‖ ≤ ‖y - x‖ := norm_le_pi_norm (y - x) i
          have h2 : ‖(y - x) i‖ ≤ r / c := le_trans h1 hnorm
          simpa [Real.norm_eq_abs] using h2
        calc
          ∑ i : Fin d, ((y - x) i) ^ (2 : ℕ)
              ≤ ∑ _i : Fin d, (r / c) ^ (2 : ℕ) := by
                apply Finset.sum_le_sum
                intro i _
                have h2 : |(y - x) i| ^ (2 : ℕ) ≤ (r / c) ^ (2 : ℕ) := by
                  nlinarith [abs_nonneg ((y - x) i),
                    div_nonneg hr.le hc_pos.le, hcoord i]
                simpa [sq_abs] using h2
          _ = (d : ℝ) * (r / c) ^ (2 : ℕ) := by simp
          _ ≤ r ^ (2 : ℕ) := by
                dsimp [c]
                have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdpos
                have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1nat
                rw [div_pow]
                have hdiv : (d : ℝ) * (r ^ (2 : ℕ) / (d : ℝ) ^ (2 : ℕ)) =
                    r ^ (2 : ℕ) / (d : ℝ) := by
                  field_simp [hdR.ne']
                rw [hdiv]
                rw [div_le_iff₀ hdR]
                nlinarith [sq_nonneg r, hdR1]
      have hcont_euc : Continuous
          (fun y : DataSpace d => euclidNormSq (y - x)) := by
        unfold euclidNormSq
        fun_prop
      have hEmeas : ∀ r : ℝ,
          MeasurableSet {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} := by
        intro r
        exact (isClosed_le hcont_euc continuous_const).measurableSet
      have hBmeas : ∀ r : ℝ, MeasurableSet (Metric.closedBall x r) := by
        intro r
        exact Metric.isClosed_closedBall.measurableSet
      let lam : Measure (DataSpace d) := volume
      have hB_pos : ∀ {r : ℝ}, 0 < r → 0 < lam (Metric.closedBall x r) := by
        intro r hr
        have hball := Metric.measure_ball_pos lam x hr
        exact lt_of_lt_of_le hball (measure_mono Metric.ball_subset_closedBall)
      have hB_top : ∀ r : ℝ, lam (Metric.closedBall x r) < ⊤ := by
        intro r
        exact measure_closedBall_lt_top
      have hB_toReal_pos : ∀ {r : ℝ}, 0 < r →
          0 < (lam (Metric.closedBall x r)).toReal := by
        intro r hr
        exact ENNReal.toReal_pos (ne_of_gt (hB_pos hr)) (ne_of_lt (hB_top r))
      let C0 : ℝ := (lam (Metric.ball (0 : DataSpace d) (1 : ℝ))).toReal
      have hC0_pos : 0 < C0 := by
        dsimp [C0]
        exact ENNReal.toReal_pos
          (ne_of_gt (Metric.measure_ball_pos lam (0 : DataSpace d) zero_lt_one))
          (ne_of_lt measure_ball_lt_top)
      have hV : ∀ {t : ℝ}, 0 < t →
          (lam (Metric.closedBall x t)).toReal = t ^ d * C0 := by
        intro t ht
        rw [Measure.addHaar_closedBall (μ := lam) x ht.le]
        rw [Module.finrank_fin_fun]
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht.le d)]
      have hV_scale : ∀ {r : ℝ}, 0 < r →
          (lam (Metric.closedBall x r)).toReal /
              (lam (Metric.closedBall x (r / c))).toReal = c ^ d := by
        intro r hr
        have hrc : 0 < r / c := div_pos hr hc_pos
        rw [hV hr, hV hrc]
        have hpow : c ^ d * (r / c) ^ d = r ^ d := by
          rw [div_pow]
          field_simp [pow_ne_zero d hc_pos.ne']
        have hden_ne : (r / c) ^ d * C0 ≠ 0 :=
          mul_ne_zero (pow_ne_zero d hrc.ne') hC0_pos.ne'
        rw [div_eq_iff hden_ne]
        rw [← mul_assoc, hpow]
      have hdensity_eq :
          (fun r : ℝ =>
            1 - (lam (Z ∩ Metric.closedBall x r)).toReal /
              (lam (Metric.closedBall x r)).toReal) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))]
          (fun r : ℝ =>
            (lam (Metric.closedBall x r \ Z)).toReal /
              (lam (Metric.closedBall x r)).toReal) := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hBZr_top : lam (Metric.closedBall x r ∩ Z) ≠ ⊤ := by
          exact ne_of_lt (lt_of_le_of_lt
            (measure_mono (Set.inter_subset_left)) (hB_top r))
        have hBdiff_top : lam (Metric.closedBall x r \ Z) ≠ ⊤ := by
          exact ne_of_lt (lt_of_le_of_lt
            (measure_mono (Set.diff_subset)) (hB_top r))
        have hsum := measure_inter_add_diff (μ := lam) (Metric.closedBall x r) hZmeas
        have hsum_real := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add hBZr_top hBdiff_top] at hsum_real
        have hVne : (lam (Metric.closedBall x r)).toReal ≠ 0 :=
          ne_of_gt (hB_toReal_pos hr)
        have hnum_eq : lam (Z ∩ Metric.closedBall x r) =
            lam (Metric.closedBall x r ∩ Z) := by
          rw [Set.inter_comm]
        rw [hnum_eq]
        field_simp [hVne]
        linarith [hsum_real]
      have hcomp_m : Filter.Tendsto
          (fun r : ℝ =>
            (lam (Metric.closedBall x r \ Z)).toReal /
              (lam (Metric.closedBall x r)).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
        have htmp0 : Filter.Tendsto
            (fun r : ℝ =>
              (1 : ℝ) - (lam (Z ∩ Metric.closedBall x r)).toReal /
                (lam (Metric.closedBall x r)).toReal)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds ((1 : ℝ) - 1)) :=
          Filter.Tendsto.const_sub (1 : ℝ) hx
        have htmp : Filter.Tendsto
            (fun r : ℝ =>
              (1 : ℝ) - (lam (Z ∩ Metric.closedBall x r)).toReal /
                (lam (Metric.closedBall x r)).toReal)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
          simpa using htmp0
        exact Filter.Tendsto.congr' hdensity_eq htmp
      have hE_pos : ∀ {r : ℝ}, 0 < r →
          0 < lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} := by
        intro r hr
        have hrc : 0 < r / c := div_pos hr hc_pos
        exact lt_of_lt_of_le (hB_pos hrc) (measure_mono (hB_sub_E hr))
      have hE_top : ∀ {r : ℝ}, 0 < r →
          lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} < ⊤ := by
        intro r hr
        exact lt_of_le_of_lt (measure_mono (hE_sub_B hr.le)) (hB_top r)
      have hcomp_E_le : ∀ᶠ r : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)),
          (lam ({y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} \ Z)).toReal /
              (lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal ≤
            c ^ d *
              ((lam (Metric.closedBall x r \ Z)).toReal /
                (lam (Metric.closedBall x r)).toReal) := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        let E : Set (DataSpace d) :=
          {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}
        let B : Set (DataSpace d) := Metric.closedBall x r
        have hrc : 0 < r / c := div_pos hr hc_pos
        have hnum_mono : lam (E \ Z) ≤ lam (B \ Z) := by
          apply measure_mono
          intro y hy
          exact ⟨hE_sub_B hr.le hy.1, hy.2⟩
        have hnum_le_real : (lam (E \ Z)).toReal ≤ (lam (B \ Z)).toReal := by
          apply ENNReal.toReal_mono
          · exact ne_of_lt (lt_of_le_of_lt
              (measure_mono (Set.diff_subset)) (hB_top r))
          · exact hnum_mono
        have hdenBcE : lam (Metric.closedBall x (r / c)) ≤ lam E :=
          measure_mono (hB_sub_E hr)
        have hdenBc_le :
            (lam (Metric.closedBall x (r / c))).toReal ≤ (lam E).toReal := by
          apply ENNReal.toReal_mono
          · exact ne_of_lt (hE_top hr)
          · exact hdenBcE
        have hE_toReal_pos : 0 < (lam E).toReal :=
          ENNReal.toReal_pos (ne_of_gt (hE_pos hr)) (ne_of_lt (hE_top hr))
        have hstep1 : (lam (E \ Z)).toReal / (lam E).toReal ≤
            (lam (B \ Z)).toReal / (lam E).toReal :=
          div_le_div_of_nonneg_right hnum_le_real (le_of_lt hE_toReal_pos)
        have hstep2 : (lam (B \ Z)).toReal / (lam E).toReal ≤
            (lam (B \ Z)).toReal /
              (lam (Metric.closedBall x (r / c))).toReal :=
          div_le_div_of_nonneg_left ENNReal.toReal_nonneg
            (hB_toReal_pos hrc) hdenBc_le
        have hdenB_ne : (lam (Metric.closedBall x r)).toReal ≠ 0 :=
          ne_of_gt (hB_toReal_pos hr)
        have hdenBc_ne :
            (lam (Metric.closedBall x (r / c))).toReal ≠ 0 :=
          ne_of_gt (hB_toReal_pos hrc)
        have hupper_eq :
            (lam (B \ Z)).toReal /
                (lam (Metric.closedBall x (r / c))).toReal =
              ((lam (B \ Z)).toReal / (lam B).toReal) * c ^ d := by
          dsimp [B]
          rw [← hV_scale hr]
          field_simp [hdenB_ne, hdenBc_ne]
        calc
          (lam (E \ Z)).toReal / (lam E).toReal
              ≤ (lam (B \ Z)).toReal /
                  (lam (Metric.closedBall x (r / c))).toReal :=
                le_trans hstep1 hstep2
          _ = ((lam (B \ Z)).toReal / (lam B).toReal) * c ^ d := hupper_eq
          _ = c ^ d *
                ((lam (Metric.closedBall x r \ Z)).toReal /
                  (lam (Metric.closedBall x r)).toReal) := by
                dsimp [B]
                ring
      have hscaled : Filter.Tendsto
          (fun r : ℝ =>
            c ^ d *
              ((lam (Metric.closedBall x r \ Z)).toReal /
                (lam (Metric.closedBall x r)).toReal))
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
        have h1 := Filter.Tendsto.const_mul (c ^ d) hcomp_m
        simpa using h1
      have hcomp_E_zero : Filter.Tendsto
          (fun r : ℝ =>
            (lam ({y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} \ Z)).toReal /
              (lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (0 : ℝ)) := by
        refine squeeze_zero'
          (Filter.Eventually.of_forall (fun r : ℝ =>
            div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)) ?_ hscaled
        filter_upwards [hcomp_E_le] with r hr
        exact hr
      have heuc_eq :
          (fun r : ℝ =>
            (lam (Z ∩ {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)})).toReal /
              (lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal)
            =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))]
          (fun r : ℝ =>
            1 - (lam ({y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} \ Z)).toReal /
              (lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal) := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        let E : Set (DataSpace d) :=
          {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}
        change (lam (Z ∩ E)).toReal / (lam E).toReal =
          1 - (lam (E \ Z)).toReal / (lam E).toReal
        have hEZ_top : lam (E ∩ Z) ≠ ⊤ := by
          exact ne_of_lt (lt_of_le_of_lt
            (measure_mono (Set.inter_subset_left)) (hE_top hr))
        have hEdiff_top : lam (E \ Z) ≠ ⊤ := by
          exact ne_of_lt (lt_of_le_of_lt
            (measure_mono (Set.diff_subset)) (hE_top hr))
        have hsum := measure_inter_add_diff (μ := lam) E hZmeas
        have hsum_real := congrArg ENNReal.toReal hsum
        rw [ENNReal.toReal_add hEZ_top hEdiff_top] at hsum_real
        have hE_real_ne : (lam E).toReal ≠ 0 :=
          ne_of_gt (ENNReal.toReal_pos
            (ne_of_gt (hE_pos hr)) (ne_of_lt (hE_top hr)))
        have hnum_eq : lam (Z ∩ E) = lam (E ∩ Z) := by
          rw [Set.inter_comm]
        rw [hnum_eq]
        field_simp [hE_real_ne]
        linarith [hsum_real]
      have hlim0 : Filter.Tendsto
          (fun r : ℝ =>
            (1 : ℝ) -
              (lam ({y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} \ Z)).toReal /
                (lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds ((1 : ℝ) - 0)) :=
        Filter.Tendsto.const_sub (1 : ℝ) hcomp_E_zero
      have hlim : Filter.Tendsto
          (fun r : ℝ =>
            (1 : ℝ) -
              (lam ({y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)} \ Z)).toReal /
                (lam {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ)) := by
        simpa using hlim0
      exact Filter.Tendsto.congr' heuc_eq.symm hlim
    have hcombined : ∀ᵐ x ∂μ,
        DifferentiableAt ℝ h x ∧ h x = 0 ∧
          Filter.Tendsto
            (fun r : ℝ =>
              ((volume : Measure (DataSpace d))
                  ({y : DataSpace d | h y = 0} ∩
                    {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)})).toReal /
                ((volume : Measure (DataSpace d))
                  {y : DataSpace d | euclidNormSq (y - x) ≤ r ^ (2 : ℕ)}).toReal)
            (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ))) (nhds (1 : ℝ)) := by
      filter_upwards [hdiff_mu, hzero, hdens_euc] with x hx1 hx2 hx3
      exact ⟨hx1, hx2, hx3⟩
    filter_upwards [hcombined] with x hx
    exact fderiv_zero_of_zero_set_density_one_b9b80088 hdpos x h hx.1 hx.2.1 hx.2.2
  /- @proof-region region.target-node.session.89a64bd6ea34abea end -/

end Statlib.Imported

