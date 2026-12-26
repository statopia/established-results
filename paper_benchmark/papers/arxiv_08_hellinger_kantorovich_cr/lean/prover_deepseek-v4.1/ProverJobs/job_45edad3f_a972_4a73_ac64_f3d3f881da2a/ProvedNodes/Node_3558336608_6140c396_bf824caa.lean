import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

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
theorem locally_lipschitz_fderiv_ae_eq_of_ae_eq_6140c396 : ∀ (d : ℕ) (μ : Measure (DataSpace d))
    (f g : DataSpace d → ℝ)
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (hfg : f =ᵐ[μ] g),
    ∀ᵐ x ∂μ, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ g x ∧
      fderiv ℝ f x = fderiv ℝ g x ∧
      (∀ v : DataSpace d, fderiv ℝ f x v = fderiv ℝ g x v) ∧
      (∀ a : Fin d, pderiv f x a = pderiv g x a) ∧
      gradSq f x = gradSq g x := by
  /- @proof-region region.target-node.session.55431b7721c2d982 begin -/
  intro d μ f g hf hg hac hfg
  let E : Set (DataSpace d) := {x | f x = g x}
  have hE : ∀ᵐ x ∂μ, x ∈ E := hfg
  have hcont_f : Continuous f := hf.continuous
  have hcont_g : Continuous g := hg.continuous
  have hE_meas : MeasurableSet E := isClosed_eq hcont_f hcont_g |>.measurableSet
  have hvol_diff : ∀ (u : DataSpace d → ℝ), LocallyLipschitz u →
      ∀ᵐ x ∂(volume : Measure (DataSpace d)), DifferentiableAt ℝ u x := by
    intro u hu
    have hball_ae : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure (DataSpace d)),
        x ∈ Metric.closedBall (0 : DataSpace d) n →
          DifferentiableWithinAt ℝ u (Metric.closedBall (0 : DataSpace d) n) x := by
      intro n
      have hcomp : IsCompact (Metric.closedBall (0 : DataSpace d) n) :=
        ProperSpace.isCompact_closedBall 0 n
      obtain ⟨K, hK⟩ := (hu.locallyLipschitzOn).exists_lipschitzOnWith_of_compact hcomp
      have hmeas : MeasurableSet (Metric.closedBall (0 : DataSpace d) n) :=
        hcomp.isClosed.measurableSet
      have h_ae := hK.ae_differentiableWithinAt (μ := (volume : Measure (DataSpace d))) hmeas
      exact (MeasureTheory.ae_restrict_iff' hmeas).mp h_ae
    have hbad_null : (volume : Measure (DataSpace d))
        (⋃ n : ℕ, {x | x ∈ Metric.closedBall (0 : DataSpace d) n ∧
          ¬ DifferentiableWithinAt ℝ u (Metric.closedBall (0 : DataSpace d) n) x}) = 0 := by
      apply MeasureTheory.measure_iUnion_null
      intro n
      have hn := hball_ae n
      rw [MeasureTheory.ae_iff] at hn
      simpa [_root_.not_imp] using hn
    have hvol : (volume : Measure (DataSpace d))
        {x | ¬ DifferentiableAt ℝ u x} = 0 := by
      apply MeasureTheory.measure_mono_null ?_ hbad_null
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : DataSpace d))
      have hxball : x ∈ Metric.ball (0 : DataSpace d) n := by
        simpa [Metric.mem_ball] using hn
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      refine ⟨Metric.ball_subset_closedBall hxball, ?_⟩
      intro hdu
      apply hx
      apply hdu.differentiableAt
      exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hxball)
        Metric.ball_subset_closedBall
    exact (MeasureTheory.ae_iff).mpr hvol
  have hdiff_f : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x := by
    have hnull : μ {x | ¬ DifferentiableAt ℝ f x} = 0 := hac (hvol_diff f hf)
    exact (MeasureTheory.ae_iff).mpr hnull
  have hdiff_g : ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
    have hnull : μ {x | ¬ DifferentiableAt ℝ g x} = 0 := hac (hvol_diff g hg)
    exact (MeasureTheory.ae_iff).mpr hnull
  have hdens_restrict :
      ∀ᵐ x ∂((volume : Measure (DataSpace d)).restrict E),
        Tendsto (fun r : ℝ =>
          (volume : Measure (DataSpace d)) (E ∩ Metric.closedBall x r) /
            (volume : Measure (DataSpace d)) (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    haveI : IsUnifLocDoublingMeasure (volume : Measure (DataSpace d)) :=
      Measure.isUnifLocDoublingMeasureOfIsAddHaarMeasure (volume : Measure (DataSpace d))
    have h := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div
      (volume : Measure (DataSpace d)) E (1 : ℝ)
    filter_upwards [h] with x hx
    have hmem : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0),
        x ∈ Metric.closedBall x ((1 : ℝ) * r) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp [Metric.mem_closedBall]
      exact le_of_lt (Set.mem_Ioi.mp hr)
    simpa [one_mul] using hx (fun _ => x) (fun r : ℝ => r) tendsto_id hmem
  have hdens_vol : ∀ᵐ x ∂(volume : Measure (DataSpace d)), x ∈ E →
      Tendsto (fun r : ℝ =>
        (volume : Measure (DataSpace d)) (E ∩ Metric.closedBall x r) /
          (volume : Measure (DataSpace d)) (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    (MeasureTheory.ae_restrict_iff' hE_meas).mp hdens_restrict
  have hdens_μ : ∀ᵐ x ∂μ, x ∈ E →
      Tendsto (fun r : ℝ =>
        (volume : Measure (DataSpace d)) (E ∩ Metric.closedBall x r) /
          (volume : Measure (DataSpace d)) (Metric.closedBall x r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hbad : (volume : Measure (DataSpace d))
        {x | ¬ (x ∈ E → Tendsto (fun r : ℝ =>
          (volume : Measure (DataSpace d)) (E ∩ Metric.closedBall x r) /
            (volume : Measure (DataSpace d)) (Metric.closedBall x r))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1))} = 0 :=
      (MeasureTheory.ae_iff).mp hdens_vol
    exact (MeasureTheory.ae_iff).mpr (hac hbad)
  have hderiv : ∀ᵐ x ∂μ, DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
      fderiv ℝ f x = fderiv ℝ g x := by
    filter_upwards [hE, hdens_μ] with x hxE hdens
    intro hdf hdg
    have hdensT := hdens hxE
    by_cases hd0 : d = 0
    · subst d
      ext v
      have hv : v = (0 : DataSpace 0) := by
        funext i
        exact Fin.elim0 i
      rw [hv]
      rw [(fderiv ℝ f x).map_zero, (fderiv ℝ g x).map_zero]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      let L : DataSpace d →L[ℝ] ℝ := fderiv ℝ f x - fderiv ℝ g x
      suffices hLzero : L = 0 by
        have h' : fderiv ℝ f x - fderiv ℝ g x = 0 := by simpa [L] using hLzero
        exact sub_eq_zero.mp h'
      by_contra hLne
      have hex : ∃ v : DataSpace d, L v ≠ 0 := by
        by_contra h
        apply hLne
        ext v
        by_contra hv
        exact h ⟨v, hv⟩
      obtain ⟨v, hvL⟩ := hex
      have hvne : v ≠ 0 := by
        intro hv0
        apply hvL
        rw [hv0]
        exact L.map_zero
      let u : DataSpace d := (‖v‖)⁻¹ • v
      have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hvne
      have hu_norm : ‖u‖ = 1 := by
        rw [show u = (‖v‖)⁻¹ • v from rfl, norm_smul]
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
        field_simp [hnv]
      have huL : L u ≠ 0 := by
        have hval : L u = (‖v‖)⁻¹ * L v := by
          simp [u]
        rw [hval]
        exact mul_ne_zero (inv_ne_zero hnv) hvL
      let q : ℝ := |L u|
      have hqpos : 0 < q := abs_pos.mpr huL
      have hcomp1 : IsCompact (Metric.closedBall x (1 : ℝ)) :=
        ProperSpace.isCompact_closedBall x 1
      obtain ⟨Kf, hKf⟩ := (hf.locallyLipschitzOn).exists_lipschitzOnWith_of_compact hcomp1
      obtain ⟨Kg, hKg⟩ := (hg.locallyLipschitzOn).exists_lipschitzOnWith_of_compact hcomp1
      let K : ℝ := (Kf : ℝ) + (Kg : ℝ) + 1
      have hKpos : 0 < K := by
        have h1 : (0 : ℝ) ≤ (Kf : ℝ) := NNReal.coe_nonneg Kf
        have h2 : (0 : ℝ) ≤ (Kg : ℝ) := NNReal.coe_nonneg Kg
        simp [K]
        linarith
      let s : ℝ := min (1 / 8) (q / (16 * K))
      have hs_pos : 0 < s := by
        apply lt_min
        · norm_num
        · positivity
      have hs_le_eighth : s ≤ 1 / 8 := min_le_left _ _
      have hs_le_q : s ≤ q / (16 * K) := min_le_right _ _
      have hs_bound : ((Kf : ℝ) + (Kg : ℝ)) * s ≤ q / 16 := by
        have hnonneg : 0 ≤ (Kf : ℝ) + (Kg : ℝ) := by positivity
        have h1 : ((Kf : ℝ) + (Kg : ℝ)) * s ≤
            ((Kf : ℝ) + (Kg : ℝ)) * (q / (16 * K)) :=
          mul_le_mul_of_nonneg_left hs_le_q hnonneg
        have hleK : (Kf : ℝ) + (Kg : ℝ) ≤ K := by
          dsimp [K]
          linarith
        have h2 : ((Kf : ℝ) + (Kg : ℝ)) * (q / (16 * K)) ≤ K * (q / (16 * K)) :=
          mul_le_mul_of_nonneg_right hleK (by positivity)
        have h3 : K * (q / (16 * K)) = q / 16 := by
          field_simp [hKpos.ne']
        linarith
      have hsub : DifferentiableAt ℝ (f - g) x := hdf.sub hdg
      have hL_eq : fderiv ℝ (f - g) x = L := by
        simp [L, fderiv_sub hdf hdg]
      have hhas : HasFDerivAt (f - g) L x := by
        rw [← hL_eq]
        exact hsub.hasFDerivAt
      have hrem_ev : ∀ᶠ y : DataSpace d in nhds x,
          ‖(f - g) y - (f - g) x - L (y - x)‖ ≤ (q / 2) * ‖y - x‖ := by
        have hlit : (fun y : DataSpace d => (f - g) y - (f - g) x - L (y - x))
            =o[nhds x] (fun y : DataSpace d => y - x) :=
          hasFDerivAtFilter_iff_isLittleO.mp hhas
        exact (Asymptotics.isLittleO_iff.mp hlit) (by positivity)
      have htend_y : Tendsto (fun R : ℝ => x + (R / 4) • u)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds x) := by
        have hcont : Continuous (fun R : ℝ => x + (R / 4) • u) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      have hrem_R : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ‖(f - g) (x + (R / 4) • u) - (f - g) x -
              L ((x + (R / 4) • u) - x)‖ ≤
            (q / 2) * ‖(x + (R / 4) • u) - x‖ :=
        htend_y.eventually hrem_ev
      let k : ℕ := Module.finrank ℝ (DataSpace d)
      have hk : 0 < k := by
        haveI : Nonempty (Fin d) := ⟨⟨0, hdpos⟩⟩
        haveI : Nontrivial (DataSpace d) := inferInstance
        exact Module.finrank_pos
      let B : ENNReal := (volume : Measure (DataSpace d)) (Metric.ball (0 : DataSpace d) 1)
      have hBpos : 0 < B := by
        have hcpos : 0 < (volume : Measure (DataSpace d))
            (Metric.closedBall (0 : DataSpace d) (1 / 2)) :=
          Metric.measure_closedBall_pos (volume : Measure (DataSpace d))
            (0 : DataSpace d) (r := (1 / 2 : ℝ)) (by norm_num)
        have hsub : Metric.closedBall (0 : DataSpace d) (1 / 2) ⊆
            Metric.ball (0 : DataSpace d) 1 := by
          intro z hz
          rw [Metric.mem_closedBall] at hz
          rw [Metric.mem_ball]
          linarith
        exact lt_of_lt_of_le hcpos (MeasureTheory.measure_mono hsub)
      have hB_lt_top : B < ⊤ := by
        have htop : (volume : Measure (DataSpace d))
            (Metric.closedBall (0 : DataSpace d) 1) < ⊤ :=
          (ProperSpace.isCompact_closedBall (0 : DataSpace d) 1).measure_lt_top
        exact lt_of_le_of_lt
          (MeasureTheory.measure_mono (Metric.ball_subset_closedBall)) htop
      have hBtoReal_pos : 0 < B.toReal := by
        exact ENNReal.toReal_pos (ne_of_gt hBpos) (ne_of_lt hB_lt_top)
      let c : ℝ := s ^ k
      have hc_pos : 0 < c := pow_pos hs_pos k
      have hdens_real : Tendsto (fun R : ℝ =>
          (volume (E ∩ Metric.closedBall x R) /
            volume (Metric.closedBall x R)).toReal)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (1 : ℝ)) := by
        have hcomp := (ENNReal.tendsto_toReal (a := (1 : ENNReal))
          (by norm_num)).comp hdensT
        have h1 : (1 : ENNReal).toReal = (1 : ℝ) := by norm_num
        simpa only [Function.comp_apply, h1] using hcomp
      have hev_ratio : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          (1 - c / 2) <
            (volume (E ∩ Metric.closedBall x R) /
              volume (Metric.closedBall x R)).toReal :=
        hdens_real.eventually (Ioi_mem_nhds (by linarith))
      have hev_R_lt_one : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), R < 1 := by
        have hmem : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
            R ∈ Metric.ball (0 : ℝ) 1 :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        filter_upwards [hmem] with R hR
        have hRabs : |R| < 1 := by
          simpa [Metric.mem_ball, Real.dist_eq] using hR
        exact (abs_lt.mp hRabs).2
      have hmemIoi : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          R ∈ Set.Ioi 0 := self_mem_nhdsWithin
      have hev_bounds : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          R ∈ Set.Ioi 0 ∧ R < 1 := by
        filter_upwards [hmemIoi, hev_R_lt_one] with R hRpos hRlt
        exact ⟨hRpos, hRlt⟩
      have hcombined : ∀ᶠ R : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          ‖(f - g) (x + (R / 4) • u) - (f - g) x -
              L ((x + (R / 4) • u) - x)‖ ≤
            (q / 2) * ‖(x + (R / 4) • u) - x‖ ∧
          (1 - c / 2 < (volume (E ∩ Metric.closedBall x R) /
              volume (Metric.closedBall x R)).toReal) ∧
          (R ∈ Set.Ioi 0 ∧ R < 1) := by
        filter_upwards [hrem_R, hev_ratio, hev_bounds] with R h1 h2 h3
        exact ⟨h1, h2, h3⟩
      obtain ⟨R, hR⟩ := Filter.Eventually.exists hcombined
      have hremR := hR.1
      have hratio := hR.2.1
      have hRbounds := hR.2.2
      rcases hRbounds with ⟨hRmem, hRlt⟩
      have hRpos : 0 < R := Set.mem_Ioi.mp hRmem
      let y : DataSpace d := x + (R / 4) • u
      have hyx_eq : y - x = (R / 4) • u := by simp [y]
      have hyx_norm : ‖y - x‖ = R / 4 := by
        rw [hyx_eq, norm_smul, hu_norm, mul_one]
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hdist_yx : dist y x = R / 4 := by
        rw [dist_eq_norm, hyx_norm]
      have hremR' : ‖(f - g) y - (f - g) x - L (y - x)‖ ≤
          (q / 2) * ‖y - x‖ := by
        simpa [y] using hremR
      have hfgx0 : (f - g) x = 0 := by
        change f x - g x = 0
        have hxEeq : f x = g x := hxE
        linarith
      have hrem_abs : |(f - g) y - L (y - x)| ≤ q * R / 8 := by
        have h := hremR'
        rw [hyx_norm, hfgx0, sub_zero, Real.norm_eq_abs] at h
        convert h using 1
        ring
      have hLy : |L (y - x)| = (R / 4) * q := by
        rw [hyx_eq]
        simp [map_smul, q, abs_mul, abs_of_nonneg (show 0 ≤ R / 4 by linarith)]
      have hhy : q * R / 8 ≤ |(f - g) y| := by
        have hrev := abs_sub_abs_le_abs_sub (L (y - x)) ((f - g) y)
        have hcomm : |L (y - x) - (f - g) y| =
            |(f - g) y - L (y - x)| := abs_sub_comm _ _
        rw [hLy, hcomm] at hrev
        linarith
      have hsubset : Metric.closedBall y (s * R) ⊆
          Eᶜ ∩ Metric.closedBall x R := by
        intro z hz
        rw [Metric.mem_closedBall] at hz
        have hy1 : y ∈ Metric.closedBall x (1 : ℝ) := by
          rw [Metric.mem_closedBall, hdist_yx]
          linarith
        have hz1 : z ∈ Metric.closedBall x (1 : ℝ) := by
          rw [Metric.mem_closedBall]
          have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
          calc
            dist z x ≤ dist z y + dist y x := htri
            _ ≤ s * R + R / 4 := by linarith
            _ ≤ (1 / 8) * R + R / 4 := by nlinarith
            _ ≤ 1 := by nlinarith
        have hf_lip : dist (f z) (f y) ≤ (Kf : ℝ) * (s * R) := by
          have h := hKf.dist_le_mul z hz1 y hy1
          exact le_trans h (mul_le_mul_of_nonneg_left hz (NNReal.coe_nonneg Kf))
        have hg_lip : dist (g z) (g y) ≤ (Kg : ℝ) * (s * R) := by
          have h := hKg.dist_le_mul z hz1 y hy1
          exact le_trans h (mul_le_mul_of_nonneg_left hz (NNReal.coe_nonneg Kg))
        have hlip : |(f - g) z - (f - g) y| ≤ q * R / 16 := by
          have hfg_eq : (f - g) z - (f - g) y =
              (f z - f y) - (g z - g y) := by
            simp only [Pi.sub_apply]
            ring
          calc
            |(f - g) z - (f - g) y| =
                |(f z - f y) - (g z - g y)| := by rw [hfg_eq]
            _ ≤ |f z - f y| + |g z - g y| := by
              have htri := abs_add_le (f z - f y) (-(g z - g y))
              have hgy : |g y + -g z| = |g z - g y| := by
                rw [show g y + -g z = g y - g z by ring, abs_sub_comm]
              simpa [sub_eq_add_neg, abs_neg, hgy] using htri
            _ = dist (f z) (f y) + dist (g z) (g y) := by
              simp [Real.dist_eq]
            _ ≤ (Kf : ℝ) * (s * R) + (Kg : ℝ) * (s * R) := by
              exact add_le_add hf_lip hg_lip
            _ = ((Kf : ℝ) + (Kg : ℝ)) * (s * R) := by ring
            _ = (((Kf : ℝ) + (Kg : ℝ)) * s) * R := by ring
            _ ≤ (q / 16) * R :=
              mul_le_mul_of_nonneg_right hs_bound hRpos.le
            _ = q * R / 16 := by ring
        have hnz : 0 < |(f - g) z| := by
          have hrev := abs_sub_abs_le_abs_sub ((f - g) y) ((f - g) z)
          have hcomm : |(f - g) y - (f - g) z| =
              |(f - g) z - (f - g) y| := abs_sub_comm _ _
          rw [hcomm] at hrev
          have hqRpos : 0 < q * R := mul_pos hqpos hRpos
          linarith [hrev, hlip, hhy, hqRpos]
        have hz_notE : z ∉ E := by
          intro hzE
          have hz0 : (f - g) z = 0 := by
            change f z - g z = 0
            have hzEeq : f z = g z := hzE
            linarith
          rw [hz0, abs_zero] at hnz
          linarith
        have hz_closedR : z ∈ Metric.closedBall x R := by
          rw [Metric.mem_closedBall]
          have htri : dist z x ≤ dist z y + dist y x := dist_triangle z y x
          calc
            dist z x ≤ dist z y + dist y x := htri
            _ ≤ s * R + R / 4 := by linarith
            _ ≤ (1 / 8) * R + R / 4 := by nlinarith
            _ ≤ R := by nlinarith
        exact ⟨hz_notE, hz_closedR⟩
      let A : ENNReal :=
        (volume : Measure (DataSpace d)) (E ∩ Metric.closedBall x R)
      let C : ENNReal :=
        (volume : Measure (DataSpace d)) (Eᶜ ∩ Metric.closedBall x R)
      let D : ENNReal :=
        (volume : Measure (DataSpace d)) (Metric.closedBall x R)
      have hsR_nonneg : 0 ≤ s * R := mul_nonneg hs_pos.le hRpos.le
      have hball_y_formula : (volume : Measure (DataSpace d))
          (Metric.closedBall y (s * R)) = ENNReal.ofReal ((s * R) ^ k) * B := by
        simpa [B, k] using Measure.addHaar_closedBall
          (volume : Measure (DataSpace d)) y hsR_nonneg
      have hD_formula : D = ENNReal.ofReal (R ^ k) * B := by
        simpa [D, B, k] using Measure.addHaar_closedBall
          (volume : Measure (DataSpace d)) x hRpos.le
      have hD_lt_top : D < ⊤ :=
        (ProperSpace.isCompact_closedBall x R).measure_lt_top
      have hC_le_D : C ≤ D :=
        MeasureTheory.measure_mono (Set.inter_subset_right)
      have hC_lt_top : C < ⊤ := lt_of_le_of_lt hC_le_D hD_lt_top
      have hA_lt_top : A < ⊤ :=
        lt_of_le_of_lt (MeasureTheory.measure_mono (Set.inter_subset_right : 
          E ∩ Metric.closedBall x R ⊆ Metric.closedBall x R)) hD_lt_top
      have hC_toReal_lb : (s * R) ^ k * B.toReal ≤ C.toReal := by
        have hle : (volume : Measure (DataSpace d))
            (Metric.closedBall y (s * R)) ≤ C := by
          exact MeasureTheory.measure_mono hsubset
        rw [hball_y_formula] at hle
        have hle' := ENNReal.toReal_mono (ne_of_lt hC_lt_top) hle
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
          (pow_nonneg hsR_nonneg k)] using hle'
      have hRk_pos : 0 < R ^ k := pow_pos hRpos k
      have hD_toReal : D.toReal = R ^ k * B.toReal := by
        rw [hD_formula, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hRpos.le k)]
      have hD_toReal_pos : 0 < D.toReal := by
        rw [hD_toReal]
        exact mul_pos hRk_pos hBtoReal_pos
      have hCdiv : c ≤ C.toReal / D.toReal := by
        have hq1 : ((s * R) ^ k * B.toReal) / D.toReal ≤
            C.toReal / D.toReal :=
          div_le_div_of_nonneg_right hC_toReal_lb hD_toReal_pos.le
        have heq : ((s * R) ^ k * B.toReal) / D.toReal = c := by
          rw [hD_toReal, mul_pow]
          field_simp [hRk_pos.ne', hBtoReal_pos.ne']
          dsimp [c]
        simpa [heq] using hq1
      have hunion : (E ∩ Metric.closedBall x R) ∪
          (Eᶜ ∩ Metric.closedBall x R) = Metric.closedBall x R := by
        ext z
        by_cases hz : z ∈ E <;> simp [hz]
      have hdisj : Disjoint (E ∩ Metric.closedBall x R)
          (Eᶜ ∩ Metric.closedBall x R) := by
        rw [Set.disjoint_left]
        intro z hzE hzC
        exact hzC.1 hzE.1
      have hball_meas : MeasurableSet (Metric.closedBall x R) :=
        (ProperSpace.isCompact_closedBall x R).isClosed.measurableSet
      have hC_meas : MeasurableSet (Eᶜ ∩ Metric.closedBall x R) :=
        hE_meas.compl.inter hball_meas
      have hsum_ENN : A + C = D := by
        have hu := MeasureTheory.measure_union
          (μ := (volume : Measure (DataSpace d))) hdisj hC_meas
        rw [hunion] at hu
        simpa [A, C, D] using hu.symm
      have hsum_real : A.toReal + C.toReal = D.toReal := by
        have h := congrArg ENNReal.toReal hsum_ENN
        rw [ENNReal.toReal_add (ne_of_lt hA_lt_top) (ne_of_lt hC_lt_top)] at h
        exact h
      have hAdiv_le : A.toReal / D.toReal ≤ 1 - c := by
        have hAdiv_eq : A.toReal / D.toReal = 1 - C.toReal / D.toReal := by
          field_simp [hD_toReal_pos.ne']
          linarith
        rw [hAdiv_eq]
        linarith
      have hratio_le : ((volume : Measure (DataSpace d))
          (E ∩ Metric.closedBall x R) /
            (volume : Measure (DataSpace d)) (Metric.closedBall x R)).toReal ≤ 1 - c := by
        rw [ENNReal.toReal_div]
        exact hAdiv_le
      linarith
  filter_upwards [hdiff_f, hdiff_g, hderiv] with x hf' hg' hd
  refine ⟨hf', hg', hd hf' hg', ?_, ?_, ?_⟩
  · intro v
    rw [hd hf' hg']
  · intro a
    simp [pderiv, hd hf' hg']
  · simp [gradSq, pderiv, hd hf' hg']
  /- @proof-region region.target-node.session.55431b7721c2d982 end -/

end Statlib.Imported

