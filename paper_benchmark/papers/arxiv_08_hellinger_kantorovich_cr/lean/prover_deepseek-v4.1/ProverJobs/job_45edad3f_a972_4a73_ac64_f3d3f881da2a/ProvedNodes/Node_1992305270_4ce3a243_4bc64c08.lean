import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1443418565_2f01551f_e42bdbfc
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3330384366_b8829431_90159d19

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported
open Topology

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem weighted_sobolev_density_smooth_compact_4ce3a243 : ∀ (d : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (μ : Measure (DataSpace d)) (hμ : IsProbabilityMeasure μ)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (g : DataSpace d → ℝ) (hg : LocallyLipschitz g)
    (hint : Integrable (fun x : DataSpace d =>
      lam * (g x) ^ 2 + (1 - lam) * gradSq g x) μ),
    ∃ f : ℕ → DataSpace d → ℝ,
      (∀ n : ℕ, SmoothCompactSupport (f n)) ∧
      Tendsto (fun n : ℕ => ∫ x : DataSpace d,
        lam * (f n x - g x) ^ 2 +
          (1 - lam) * gradSq (fun y : DataSpace d => f n y - g y) x ∂μ)
        atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.7992cd3d8c254279 begin -/
  intro d lam hlam0 hlam1 μ hμ hac g hg hint
  classical
  let E : (DataSpace d → ℝ) → (DataSpace d → ℝ) → ℝ := fun u v =>
    ∫ x : DataSpace d,
      lam * (u x - v x) ^ 2 +
        (1 - lam) * gradSq (fun y : DataSpace d => u y - v y) x ∂μ
  obtain ⟨h, hlip, hcomp, hhint, hlim⟩ :=
    compact_cutoff_approximation_weighted_energy_b8829431 d lam hlam0 hlam1 μ hμ hac g hg hint
  have hmoll : ∀ n : ℕ, ∃ F : ℕ → DataSpace d → ℝ,
      (∀ m : ℕ, SmoothCompactSupport (F m)) ∧
      Tendsto (fun m : ℕ => E (F m) (h n)) atTop (𝓝 0) := fun n =>
    mollify_compact_lipschitz_weighted_energy_2f01551f d lam hlam0 hlam1 μ hμ hac
      (h n) (hlip n) (hcomp n) (hhint n)
  choose F hF using hmoll
  have hex : ∀ n : ℕ, ∃ m : ℕ,
      E (F n m) (h n) < (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hev : ∀ᶠ m : ℕ in atTop, E (F n m) (h n) < (1 : ℝ) / ((n : ℝ) + 1) :=
      ((show Tendsto (fun m : ℕ => E (F n m) (h n)) atTop (𝓝 0) from (hF n).2).eventually
        (Iio_mem_nhds hpos))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    exact ⟨N, hN N le_rfl⟩
  choose m hm using hex
  refine ⟨fun n : ℕ => F n (m n), ?_, ?_⟩
  · intro n
    exact (hF n).1 (m n)
  · have h_one_sub : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
    have h_lam_nonneg : 0 ≤ lam := le_of_lt hlam0
    have henergy_nonneg : ∀ u v : DataSpace d → ℝ, 0 ≤ E u v := by
      intro u v
      apply integral_nonneg
      intro x
      apply add_nonneg
      · exact mul_nonneg h_lam_nonneg (sq_nonneg _)
      · apply mul_nonneg h_one_sub
        exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
    have hbound : ∀ n : ℕ,
        E (F n (m n)) g ≤ 2 * E (F n (m n)) (h n) + 2 * E (h n) g := by
      intro n
      have hae_lip : ∀ f : DataSpace d → ℝ, LocallyLipschitz f →
          ∀ᵐ x : DataSpace d ∂μ, DifferentiableAt ℝ f x := by
        intro f hf
        have hvol : ∀ᵐ x : DataSpace d ∂(volume : Measure (DataSpace d)),
            DifferentiableAt ℝ f x := by
          have hball : ∀ k : ℕ, ∀ᵐ x : DataSpace d ∂(volume : Measure (DataSpace d)),
              x ∈ Metric.ball (0 : DataSpace d) ((k : ℝ) + 1) → DifferentiableAt ℝ f x := by
            intro k
            obtain ⟨K, hK⟩ := (hf.locallyLipschitzOn).exists_lipschitzOnWith_of_compact
              (ProperSpace.isCompact_closedBall (0 : DataSpace d) ((k : ℝ) + 1))
            have hKb : LipschitzOnWith K f (Metric.ball (0 : DataSpace d) ((k : ℝ) + 1)) :=
              hK.mono Metric.ball_subset_closedBall
            have hae := hKb.ae_differentiableWithinAt_of_mem
              (μ := (volume : Measure (DataSpace d)))
            filter_upwards [hae] with x hx hxball
            exact (hx hxball).differentiableAt (Metric.isOpen_ball.mem_nhds hxball)
          have hall := MeasureTheory.ae_all_iff.2 hball
          filter_upwards [hall] with x hx
          obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
          apply hx k
          rw [Metric.mem_ball]
          have h0 : dist x (0 : DataSpace d) = ‖x‖ := by simp [dist_eq_norm]
          rw [h0]
          linarith
        rw [MeasureTheory.ae_iff] at hvol ⊢
        exact hac hvol
      let u : DataSpace d → ℝ := F n (m n)
      let v : DataSpace d → ℝ := h n
      have hu_smooth : SmoothCompactSupport u := (hF n).1 (m n)
      have hu_lip : LocallyLipschitz u :=
        (hu_smooth.1.of_le (by simp)).locallyLipschitz
      have hv_lip : LocallyLipschitz v := hlip n
      have hdiff_ae : ∀ᵐ x : DataSpace d ∂μ,
          DifferentiableAt ℝ (fun y : DataSpace d => u y - v y) x ∧
          DifferentiableAt ℝ (fun y : DataSpace d => v y - g y) x := by
        filter_upwards [hae_lip _ (hu_lip.sub hv_lip), hae_lip _ (hv_lip.sub hg)] with x hu hv
        exact ⟨hu, hv⟩
      have hgrad_ae : ∀ᵐ x : DataSpace d ∂μ,
          gradSq (fun y : DataSpace d => u y - g y) x ≤
            2 * gradSq (fun y : DataSpace d => u y - v y) x +
            2 * gradSq (fun y : DataSpace d => v y - g y) x := by
        filter_upwards [hdiff_ae] with x hx
        have hfun : (fun y : DataSpace d => u y - g y) =
            (fun y : DataSpace d => u y - v y) +
              (fun y : DataSpace d => v y - g y) := by
          ext y
          simp only [Pi.add_apply]
          ring
        have hfderiv : fderiv ℝ (fun y : DataSpace d => u y - g y) x =
            fderiv ℝ (fun y : DataSpace d => u y - v y) x +
              fderiv ℝ (fun y : DataSpace d => v y - g y) x := by
          rw [hfun]
          exact fderiv_add hx.1 hx.2
        simp only [gradSq, pderiv, hfderiv, ContinuousLinearMap.add_apply]
        calc
          ∑ a : Fin d,
              (fderiv ℝ (fun y : DataSpace d => u y - v y) x (Pi.single a (1 : ℝ)) +
                fderiv ℝ (fun y : DataSpace d => v y - g y) x (Pi.single a (1 : ℝ))) ^ 2
              ≤ ∑ a : Fin d,
                  (2 * (fderiv ℝ (fun y : DataSpace d => u y - v y) x
                        (Pi.single a (1 : ℝ))) ^ 2 +
                    2 * (fderiv ℝ (fun y : DataSpace d => v y - g y) x
                        (Pi.single a (1 : ℝ))) ^ 2) := by
                apply Finset.sum_le_sum
                intro a _
                nlinarith [sq_nonneg
                  (fderiv ℝ (fun y : DataSpace d => u y - v y) x (Pi.single a (1 : ℝ)) -
                    fderiv ℝ (fun y : DataSpace d => v y - g y) x (Pi.single a (1 : ℝ)))]
          _ = 2 * (∑ a : Fin d,
                (fderiv ℝ (fun y : DataSpace d => u y - v y) x
                  (Pi.single a (1 : ℝ))) ^ 2) +
              2 * (∑ a : Fin d,
                (fderiv ℝ (fun y : DataSpace d => v y - g y) x
                  (Pi.single a (1 : ℝ))) ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum]
      have hpoint : ∀ᵐ x : DataSpace d ∂μ,
          lam * (u x - g x) ^ 2 +
              (1 - lam) * gradSq (fun y : DataSpace d => u y - g y) x ≤
            2 * (lam * (u x - v x) ^ 2 +
              (1 - lam) * gradSq (fun y : DataSpace d => u y - v y) x) +
            2 * (lam * (v x - g x) ^ 2 +
              (1 - lam) * gradSq (fun y : DataSpace d => v y - g y) x) := by
        filter_upwards [hgrad_ae] with x hx
        have hval : (u x - g x) ^ 2 ≤
            2 * (u x - v x) ^ 2 + 2 * (v x - g x) ^ 2 := by
          nlinarith [sq_nonneg ((u x - v x) - (v x - g x))]
        have hm1 := mul_le_mul_of_nonneg_left hval h_lam_nonneg
        have hm2 := mul_le_mul_of_nonneg_left hx h_one_sub
        calc
          lam * (u x - g x) ^ 2 +
              (1 - lam) * gradSq (fun y : DataSpace d => u y - g y) x
              ≤ lam * (2 * (u x - v x) ^ 2 + 2 * (v x - g x) ^ 2) +
                  (1 - lam) * (2 * gradSq (fun y : DataSpace d => u y - v y) x +
                    2 * gradSq (fun y : DataSpace d => v y - g y) x) := by
                linarith
          _ = 2 * (lam * (u x - v x) ^ 2 +
                (1 - lam) * gradSq (fun y : DataSpace d => u y - v y) x) +
              2 * (lam * (v x - g x) ^ 2 +
                (1 - lam) * gradSq (fun y : DataSpace d => v y - g y) x) := by
                ring
      have hu_sq_int : Integrable (fun x : DataSpace d => (u x) ^ 2) μ := by
        apply Continuous.integrable_of_hasCompactSupport
        · exact (hu_smooth.1.continuous.pow 2)
        · have hsupp : Function.support (fun x : DataSpace d => (u x) ^ 2) =
              Function.support u := by
            ext x
            simp [Function.support]
          simpa [HasCompactSupport, tsupport, hsupp] using hu_smooth.2
      have hpcont : ∀ a : Fin d, Continuous (fun x : DataSpace d => pderiv u x a) := by
        intro a
        have hfdcont : Continuous
            (fun p : DataSpace d × DataSpace d => fderiv ℝ u p.1 p.2) :=
          (hu_smooth.1.contDiff_fderiv_apply (m := 0) (by simp)).continuous
        have hcomp : Continuous (fun x : DataSpace d =>
            (x, (Pi.single a (1 : ℝ) : DataSpace d))) :=
          continuous_id.prodMk continuous_const
        simpa [pderiv] using hfdcont.comp hcomp
      have hgradcont : Continuous (fun x : DataSpace d => gradSq u x) := by
        unfold gradSq
        exact continuous_finset_sum _ (fun a _ => (hpcont a).pow 2)
      have hu_grad_int : Integrable (fun x : DataSpace d => gradSq u x) μ := by
        apply Continuous.integrable_of_hasCompactSupport hgradcont
        have hsupp : Function.support (fun x : DataSpace d => gradSq u x) ⊆
            Function.support (fderiv ℝ u) := by
          intro x hx hzero
          apply hx
          simp [gradSq, pderiv, hzero]
        have hclosed : IsClosed (tsupport (fun x : DataSpace d => gradSq u x)) :=
          isClosed_tsupport _
        have hmono : tsupport (fun x : DataSpace d => gradSq u x) ⊆
            tsupport (fderiv ℝ u) := closure_mono hsupp
        exact (hu_smooth.2.fderiv ℝ).of_isClosed_subset hclosed hmono
      have hu_full : Integrable (fun x : DataSpace d => (u x) ^ 2 + gradSq u x) μ :=
        hu_sq_int.add hu_grad_int
      have hpderiv_meas : ∀ (f : DataSpace d → ℝ), LocallyLipschitz f →
          ∀ a : Fin d, AEStronglyMeasurable (fun x : DataSpace d => pderiv f x a) μ := by
        intro f hf a
        let e : DataSpace d := Pi.single a (1 : ℝ)
        let q : ℕ → DataSpace d → ℝ := fun k x =>
          ((k : ℝ) + 1) * (f (x + ((1 : ℝ) / ((k : ℝ) + 1)) • e) - f x)
        have hq : ∀ k : ℕ, AEStronglyMeasurable (q k) μ := by
          intro k
          have harg : Continuous (fun x : DataSpace d =>
              x + ((1 : ℝ) / ((k : ℝ) + 1)) • e) :=
            continuous_id.add continuous_const
          have hnum : Continuous (fun x : DataSpace d =>
              f (x + ((1 : ℝ) / ((k : ℝ) + 1)) • e) - f x) :=
            (hf.continuous.comp harg).sub hf.continuous
          exact (continuous_const.mul hnum).aestronglyMeasurable
        have htend_ae : ∀ᵐ x : DataSpace d ∂μ,
            Tendsto (fun k : ℕ => q k x) atTop (𝓝 (pderiv f x a)) := by
          filter_upwards [hae_lip f hf] with x hx
          have hc : Tendsto (fun k : ℕ => ‖(k : ℝ) + 1‖) atTop atTop := by
            have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
              Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
            convert h1 using 1
            ext k
            rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hlim := (hx.hasFDerivAt).lim e (c := fun k : ℕ => (k : ℝ) + 1) hc
          simpa [q, e, pderiv, one_div, inv_inv, smul_eq_mul] using hlim
        exact aestronglyMeasurable_of_tendsto_ae atTop hq htend_ae
      have hgrad_nonneg : ∀ (f : DataSpace d → ℝ) (x : DataSpace d), 0 ≤ gradSq f x := by
        intro f x
        unfold gradSq
        exact Finset.sum_nonneg (fun a _ => sq_nonneg _)
      have hgrad_meas : ∀ f : DataSpace d → ℝ, LocallyLipschitz f →
          AEStronglyMeasurable (fun x : DataSpace d => gradSq f x) μ := by
        intro f hf
        have hsum := Finset.aestronglyMeasurable_sum (s := Finset.univ)
            (f := fun a x => (pderiv f x a) ^ 2)
            (fun a _ => (hpderiv_meas f hf a).pow 2)
        have heq : (∑ a : Fin d, fun x : DataSpace d => (pderiv f x a) ^ 2) =
            fun x : DataSpace d => ∑ a : Fin d, (pderiv f x a) ^ 2 := by
          ext x
          rw [Finset.sum_apply]
        rw [heq] at hsum
        simpa [gradSq] using hsum
      have hgrad_sub_ae : ∀ (f q : DataSpace d → ℝ), LocallyLipschitz f → LocallyLipschitz q →
          ∀ᵐ x : DataSpace d ∂μ,
            gradSq (fun y : DataSpace d => f y - q y) x ≤
              2 * gradSq f x + 2 * gradSq q x := by
        intro f q hf hq
        filter_upwards [hae_lip f hf, hae_lip q hq] with x hxf hxq
        have hfderiv : fderiv ℝ (fun y : DataSpace d => f y - q y) x =
            fderiv ℝ f x - fderiv ℝ q x :=
          fderiv_sub hxf hxq
        simp only [gradSq, pderiv, hfderiv, ContinuousLinearMap.sub_apply]
        calc
          ∑ a : Fin d,
              (fderiv ℝ f x (Pi.single a (1 : ℝ)) -
                fderiv ℝ q x (Pi.single a (1 : ℝ))) ^ 2
              ≤ ∑ a : Fin d,
                  (2 * (fderiv ℝ f x (Pi.single a (1 : ℝ))) ^ 2 +
                    2 * (fderiv ℝ q x (Pi.single a (1 : ℝ))) ^ 2) := by
                apply Finset.sum_le_sum
                intro a _
                nlinarith [sq_nonneg
                  (fderiv ℝ f x (Pi.single a (1 : ℝ)) +
                    fderiv ℝ q x (Pi.single a (1 : ℝ)))]
          _ = 2 * (∑ a : Fin d,
                (fderiv ℝ f x (Pi.single a (1 : ℝ))) ^ 2) +
              2 * (∑ a : Fin d,
                (fderiv ℝ q x (Pi.single a (1 : ℝ))) ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum]
      let P : (DataSpace d → ℝ) → (DataSpace d → ℝ) → DataSpace d → ℝ :=
        fun a b x => lam * (a x - b x) ^ 2 +
          (1 - lam) * gradSq (fun y : DataSpace d => a y - b y) x
      have hP_nonneg : ∀ (a b : DataSpace d → ℝ) (x : DataSpace d), 0 ≤ P a b x := by
        intro a b x
        dsimp [P]
        apply add_nonneg
        · exact mul_nonneg h_lam_nonneg (sq_nonneg _)
        · exact mul_nonneg h_one_sub (hgrad_nonneg _ x)
      have hP_meas : ∀ (a b : DataSpace d → ℝ), LocallyLipschitz a → LocallyLipschitz b →
          AEStronglyMeasurable (P a b) μ := by
        intro a b ha hb
        have hval : AEStronglyMeasurable
            (fun x : DataSpace d => (a x - b x) ^ 2) μ :=
          ((ha.continuous.sub hb.continuous).pow 2).aestronglyMeasurable
        have hgr : AEStronglyMeasurable
            (fun x : DataSpace d => gradSq (fun y : DataSpace d => a y - b y) x) μ :=
          hgrad_meas (fun y => a y - b y) (ha.sub hb)
        have h1 := hval.const_mul lam
        have h2 := hgr.const_mul (1 - lam)
        simpa [P] using h1.add h2
      have hv_full : Integrable (fun x : DataSpace d => (v x) ^ 2 + gradSq v x) μ := by
        simpa [v] using hhint n
      have hBuv_int : Integrable (fun x : DataSpace d =>
          2 * ((u x) ^ 2 + gradSq u x) + 2 * ((v x) ^ 2 + gradSq v x)) μ :=
        (hu_full.const_mul 2).add (hv_full.const_mul 2)
      have hPuv_int : Integrable (P u v) μ := by
        have hsub := hgrad_sub_ae u v hu_lip hv_lip
        have hdom_ae : ∀ᵐ x : DataSpace d ∂μ,
            P u v x ≤
              2 * ((u x) ^ 2 + gradSq u x) + 2 * ((v x) ^ 2 + gradSq v x) := by
          filter_upwards [hsub] with x hx
          have hval : (u x - v x) ^ 2 ≤
              2 * (u x) ^ 2 + 2 * (v x) ^ 2 := by
            nlinarith [sq_nonneg (u x + v x)]
          have hm1 := mul_le_mul_of_nonneg_left hval h_lam_nonneg
          have hm2 := mul_le_mul_of_nonneg_left hx h_one_sub
          have hval_nonneg : 0 ≤ 2 * (u x) ^ 2 + 2 * (v x) ^ 2 := by positivity
          have hcoef_val : lam * (2 * (u x) ^ 2 + 2 * (v x) ^ 2) ≤
              2 * (u x) ^ 2 + 2 * (v x) ^ 2 := by
            calc
              lam * (2 * (u x) ^ 2 + 2 * (v x) ^ 2)
                  ≤ 1 * (2 * (u x) ^ 2 + 2 * (v x) ^ 2) :=
                    mul_le_mul_of_nonneg_right hlam1 hval_nonneg
              _ = 2 * (u x) ^ 2 + 2 * (v x) ^ 2 := one_mul _
          have hgrad_nonneg_sum : 0 ≤ 2 * gradSq u x + 2 * gradSq v x := by
            have hu0 := hgrad_nonneg u x
            have hv0 := hgrad_nonneg v x
            linarith
          have hcoef_grad : (1 - lam) * (2 * gradSq u x + 2 * gradSq v x) ≤
              2 * gradSq u x + 2 * gradSq v x := by
            have hle1 : 1 - lam ≤ 1 := by linarith
            calc
              (1 - lam) * (2 * gradSq u x + 2 * gradSq v x)
                  ≤ 1 * (2 * gradSq u x + 2 * gradSq v x) :=
                    mul_le_mul_of_nonneg_right hle1 hgrad_nonneg_sum
              _ = 2 * gradSq u x + 2 * gradSq v x := one_mul _
          calc
            P u v x = lam * (u x - v x) ^ 2 +
                (1 - lam) * gradSq (fun y : DataSpace d => u y - v y) x := rfl
            _ ≤ lam * (2 * (u x) ^ 2 + 2 * (v x) ^ 2) +
                (1 - lam) * (2 * gradSq u x + 2 * gradSq v x) := by linarith
            _ ≤ (2 * (u x) ^ 2 + 2 * (v x) ^ 2) +
                (2 * gradSq u x + 2 * gradSq v x) := by linarith
            _ = 2 * ((u x) ^ 2 + gradSq u x) +
                2 * ((v x) ^ 2 + gradSq v x) := by ring
        have hnorm_ae : ∀ᵐ x : DataSpace d ∂μ,
            ‖P u v x‖ ≤
              2 * ((u x) ^ 2 + gradSq u x) + 2 * ((v x) ^ 2 + gradSq v x) := by
          filter_upwards [hdom_ae] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hP_nonneg u v x)]
          exact hx
        exact Integrable.mono' hBuv_int (hP_meas u v hu_lip hv_lip) hnorm_ae
      have hBvg_int : Integrable (fun x : DataSpace d =>
          2 * ((v x) ^ 2 + gradSq v x) +
            2 * (lam * (g x) ^ 2 + (1 - lam) * gradSq g x)) μ :=
        (hv_full.const_mul 2).add (hint.const_mul 2)
      have hPvg_int : Integrable (P v g) μ := by
        have hsub := hgrad_sub_ae v g hv_lip hg
        have hdom_ae : ∀ᵐ x : DataSpace d ∂μ,
            P v g x ≤
              2 * ((v x) ^ 2 + gradSq v x) +
                2 * (lam * (g x) ^ 2 + (1 - lam) * gradSq g x) := by
          filter_upwards [hsub] with x hx
          have hval : (v x - g x) ^ 2 ≤
              2 * (v x) ^ 2 + 2 * (g x) ^ 2 := by
            nlinarith [sq_nonneg (v x + g x)]
          have hm1 := mul_le_mul_of_nonneg_left hval h_lam_nonneg
          have hm2 := mul_le_mul_of_nonneg_left hx h_one_sub
          have hv2_nonneg : 0 ≤ (v x) ^ 2 := sq_nonneg _
          have hvg_nonneg := hgrad_nonneg v x
          have hle1 : 1 - lam ≤ 1 := by linarith
          have h1 : lam * (v x) ^ 2 ≤ (v x) ^ 2 := by
            calc
              lam * (v x) ^ 2 ≤ 1 * (v x) ^ 2 :=
                mul_le_mul_of_nonneg_right hlam1 hv2_nonneg
              _ = (v x) ^ 2 := one_mul _
          have h2 : (1 - lam) * gradSq v x ≤ gradSq v x := by
            calc
              (1 - lam) * gradSq v x ≤ 1 * gradSq v x :=
                mul_le_mul_of_nonneg_right hle1 hvg_nonneg
              _ = gradSq v x := one_mul _
          have hfirst : 2 * (lam * (v x) ^ 2) + 2 * ((1 - lam) * gradSq v x) ≤
              2 * (v x) ^ 2 + 2 * gradSq v x := by linarith
          calc
            P v g x = lam * (v x - g x) ^ 2 +
                (1 - lam) * gradSq (fun y : DataSpace d => v y - g y) x := rfl
            _ ≤ lam * (2 * (v x) ^ 2 + 2 * (g x) ^ 2) +
                (1 - lam) * (2 * gradSq v x + 2 * gradSq g x) := by linarith
            _ = (2 * (lam * (v x) ^ 2) + 2 * ((1 - lam) * gradSq v x)) +
                2 * (lam * (g x) ^ 2 + (1 - lam) * gradSq g x) := by ring
            _ ≤ (2 * (v x) ^ 2 + 2 * gradSq v x) +
                2 * (lam * (g x) ^ 2 + (1 - lam) * gradSq g x) := by linarith
            _ = 2 * ((v x) ^ 2 + gradSq v x) +
                2 * (lam * (g x) ^ 2 + (1 - lam) * gradSq g x) := by ring
        have hnorm_ae : ∀ᵐ x : DataSpace d ∂μ,
            ‖P v g x‖ ≤
              2 * ((v x) ^ 2 + gradSq v x) +
                2 * (lam * (g x) ^ 2 + (1 - lam) * gradSq g x) := by
          filter_upwards [hdom_ae] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (hP_nonneg v g x)]
          exact hx
        exact Integrable.mono' hBvg_int (hP_meas v g hv_lip hg) hnorm_ae
      have hupper_int : Integrable (fun x : DataSpace d =>
          2 * P u v x + 2 * P v g x) μ :=
        (hPuv_int.const_mul 2).add (hPvg_int.const_mul 2)
      have hnonneg_ae : (0 : DataSpace d → ℝ) ≤ᶠ[ae μ]
          fun x : DataSpace d => P u g x :=
        Filter.Eventually.of_forall (fun x => hP_nonneg u g x)
      have hle_ae : (fun x : DataSpace d => P u g x) ≤ᶠ[ae μ]
          (fun x : DataSpace d => 2 * P u v x + 2 * P v g x) := by
        filter_upwards [hpoint] with x hx
        simpa [P] using hx
      have hmono := MeasureTheory.integral_mono_of_nonneg hnonneg_ae hupper_int hle_ae
      have hIntUpper : ∫ x : DataSpace d, (2 * P u v x + 2 * P v g x) ∂μ =
          2 * (∫ x : DataSpace d, P u v x ∂μ) +
            2 * (∫ x : DataSpace d, P v g x ∂μ) := by
        rw [MeasureTheory.integral_add (hPuv_int.const_mul 2) (hPvg_int.const_mul 2)]
        simp_rw [MeasureTheory.integral_const_mul]
      rw [hIntUpper] at hmono
      simpa [P, E, u, v] using hmono
    have hupper : Tendsto
        (fun n : ℕ => 2 * ((1 : ℝ) / ((n : ℝ) + 1)) + 2 * E (h n) g) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ => 2 * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
        simpa only [mul_zero] using h1
      have hmul : Tendsto (fun n : ℕ => 2 * E (h n) g) atTop (𝓝 0) := by
        simpa [E] using hlim.const_mul (2 : ℝ)
      simpa only [zero_add] using hdiv.add hmul
    have hmain : Tendsto (fun n : ℕ => E (F n (m n)) g) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => henergy_nonneg _ _)
      · intro n
        have h2 : 2 * E (F n (m n)) (h n) ≤ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (le_of_lt (hm n)) (by norm_num)
        calc
          E (F n (m n)) g ≤ 2 * E (F n (m n)) (h n) + 2 * E (h n) g := hbound n
          _ ≤ 2 * ((1 : ℝ) / ((n : ℝ) + 1)) + 2 * E (h n) g := by linarith
      · exact hupper
    exact hmain
  /- @proof-region region.target-node.session.7992cd3d8c254279 end -/

end Statlib.Imported

