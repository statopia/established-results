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
theorem mollified_pderiv_identity_ae_a11fff20 : ∀ (d : ℕ) (hd : 0 < d)
    (h rho : DataSpace d → ℝ)
    (hh_lip : LocallyLipschitz h)
    (hh_supp : HasCompactSupport h)
    (hrho_nonneg : ∀ z : DataSpace d, 0 ≤ rho z)
    (hrho_smooth : SmoothCompactSupport rho)
    (hrho_int : (∫ z : DataSpace d, rho z ∂(volume : Measure (DataSpace d))) = 1)
    (hrho_supp : ∀ z : DataSpace d, rho z ≠ 0 → euclidNormSq z ≤ 1)
    (eps : ℕ → ℝ)
    (heps : ∀ n : ℕ, eps n = (1 : ℝ) / ((n : ℝ) + 1))
    (rhoN : ℕ → DataSpace d → ℝ)
    (hrhoN : ∀ (n : ℕ) (z : DataSpace d),
      rhoN n z = ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z))
    (f : ℕ → DataSpace d → ℝ)
    (hf : ∀ (n : ℕ) (x : DataSpace d),
      f n x = ∫ y : DataSpace d, h y * rhoN n (x - y) ∂(volume : Measure (DataSpace d)))
    (hf_smooth : ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f n)),
    ∃ (M : ℝ) (q : Fin d → DataSpace d → ℝ),
      (∀ a : Fin d, Measurable (q a)) ∧
      (∀ (a : Fin d) (x : DataSpace d), |q a x| ≤ M) ∧
      (∀ᵐ x ∂(volume : Measure (DataSpace d)),
        DifferentiableAt ℝ h x ∧ ∀ a : Fin d, pderiv h x a = q a x) ∧
      (∀ (n : ℕ) (a : Fin d), ∀ᵐ x ∂(volume : Measure (DataSpace d)),
        pderiv (f n) x a =
          ∫ y : DataSpace d, q a y * rhoN n (x - y) ∂(volume : Measure (DataSpace d))) := by
  /- @proof-region region.target-node.session.26f3145b2322287c begin -/
  classical
  intro d hd h rho hh_lip hh_supp hrho_nonneg hrho_smooth hrho_int hrho_supp
    eps heps rhoN hrhoN f hf hf_smooth
  have hglob : ∃ C : NNReal, LipschitzWith C h := by
    have hzero_tsupport : ∀ x : DataSpace d, x ∉ tsupport h → h x = 0 := by
      intro x hx
      by_contra hne
      exact hx (subset_closure hne)
    obtain ⟨R0, hR0⟩ := hh_supp.isBounded.subset_closedBall (0 : DataSpace d)
    let R : ℝ := |R0| + 1
    have hRpos : 0 < R := by positivity
    have hsupp_sub : tsupport h ⊆ Metric.closedBall (0 : DataSpace d) R := by
      intro x hx
      have hx' : dist x (0 : DataSpace d) ≤ R0 := Metric.mem_closedBall.mp (hR0 hx)
      exact Metric.mem_closedBall.mpr (le_trans hx' (by linarith [le_abs_self R0]))
    have hzero_R : ∀ x : DataSpace d, R < ‖x‖ → h x = 0 := by
      intro x hx
      apply hzero_tsupport x
      intro hxmem
      have hxle : ‖x‖ ≤ R := by
        have hdist : dist x (0 : DataSpace d) ≤ R := Metric.mem_closedBall.mp (hsupp_sub hxmem)
        simpa using hdist
      linarith
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (s := Metric.closedBall (0 : DataSpace d) (R + 1))
      (ProperSpace.isCompact_closedBall (0 : DataSpace d) (R + 1))
      (hh_lip.locallyLipschitzOn)
    have hKdist : ∀ x ∈ Metric.closedBall (0 : DataSpace d) (R + 1),
        ∀ y ∈ Metric.closedBall (0 : DataSpace d) (R + 1),
          dist (h x) (h y) ≤ (K : ℝ) * dist x y :=
      lipschitzOnWith_iff_dist_le_mul.mp hK
    have hsphere : ∀ y x : DataSpace d, ‖y‖ ≤ R → R + 1 < ‖x‖ →
        ∃ z : DataSpace d, ‖z‖ = R + 1 ∧ dist y z ≤ dist y x := by
      intro y x hy hx
      by_cases hy0 : y = 0
      · subst y
        haveI : Nontrivial (DataSpace d) := by
          haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
          infer_instance
        obtain ⟨z, hz⟩ := exists_norm_eq (DataSpace d) (c := R + 1) (by linarith)
        refine ⟨z, hz, ?_⟩
        simp [dist_zero_left, hz, hx.le]
      · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        let z : DataSpace d := ((R + 1) / ‖y‖) • y
        refine ⟨z, ?_, ?_⟩
        · simp only [z, norm_smul, Real.norm_eq_abs]
          have hcoef : 0 ≤ (R + 1) / ‖y‖ := by positivity
          rw [abs_of_nonneg hcoef]
          field_simp [hyn.ne']
        · have hdist_eq : dist y z = R + 1 - ‖y‖ := by
            rw [dist_eq_norm]
            have hsub : y - z = (1 - (R + 1) / ‖y‖) • y := by
              simp [z, sub_smul]
            rw [hsub, norm_smul, Real.norm_eq_abs]
            have hcoef : 1 - (R + 1) / ‖y‖ ≤ 0 := by
              have : 1 ≤ (R + 1) / ‖y‖ := by
                rw [le_div_iff₀ hyn]
                linarith
              linarith
            rw [abs_of_nonpos hcoef]
            field_simp [hyn.ne']
            ring
          have hdist_yx : R + 1 - ‖y‖ < dist y x := by
            rw [dist_comm, dist_eq_norm]
            have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
              simpa [sub_add_cancel] using norm_add_le (x - y) y
            linarith
          rw [hdist_eq]
          exact hdist_yx.le
    have hglobal : ∀ x y : DataSpace d, dist (h x) (h y) ≤ (K : ℝ) * dist x y := by
      intro x y
      by_cases hx : x ∈ Metric.closedBall (0 : DataSpace d) (R + 1)
      · by_cases hy : y ∈ Metric.closedBall (0 : DataSpace d) (R + 1)
        · exact hKdist x hx y hy
        · have hyR : R + 1 < ‖y‖ := by
            have hyle : R + 1 < dist y (0 : DataSpace d) := by
              simpa [Metric.mem_closedBall] using hy
            simpa using hyle
          have hx_le : ‖x‖ ≤ R + 1 := by
            have hx' := Metric.mem_closedBall.mp hx
            simpa using hx'
          by_cases hxR' : R < ‖x‖
          · have hx_zero : h x = 0 := hzero_R x hxR'
            have hy_zero : h y = 0 := hzero_R y (by linarith)
            have hnonneg : 0 ≤ (K : ℝ) * dist x y :=
              mul_nonneg (by positivity) dist_nonneg
            simpa [hx_zero, hy_zero] using hnonneg
          · have hx_le_R : ‖x‖ ≤ R := le_of_not_gt hxR'
            obtain ⟨z, hz_norm, hz_dist⟩ := hsphere x y hx_le_R hyR
            have hz_mem : z ∈ Metric.closedBall (0 : DataSpace d) (R + 1) := by
              simp [Metric.mem_closedBall, hz_norm]
            have hz_zero : h z = 0 := hzero_R z (by linarith)
            have hy_zero : h y = 0 := hzero_R y (by linarith)
            have h1 : dist (h x) (h z) ≤ (K : ℝ) * dist x z :=
              hKdist x hx z hz_mem
            have h1' : dist (h x) 0 ≤ (K : ℝ) * dist x z := by
              simpa [hz_zero] using h1
            have h2 : dist (h x) (h y) ≤ (K : ℝ) * dist x y := by
              simpa [hy_zero] using
                (calc dist (h x) 0 ≤ (K : ℝ) * dist x z := h1'
                  _ ≤ (K : ℝ) * dist x y :=
                    mul_le_mul_of_nonneg_left hz_dist (by positivity))
            exact h2
      · by_cases hy : y ∈ Metric.closedBall (0 : DataSpace d) (R + 1)
        · have hxR : R + 1 < ‖x‖ := by
            have hxle : R + 1 < dist x (0 : DataSpace d) := by
              simpa [Metric.mem_closedBall] using hx
            simpa using hxle
          have hy_le : ‖y‖ ≤ R + 1 := by
            have hy' := Metric.mem_closedBall.mp hy
            simpa using hy'
          by_cases hyR' : R < ‖y‖
          · have hx_zero : h x = 0 := hzero_R x (by linarith)
            have hy_zero : h y = 0 := hzero_R y hyR'
            have hnonneg : 0 ≤ (K : ℝ) * dist x y :=
              mul_nonneg (by positivity) dist_nonneg
            simpa [hx_zero, hy_zero] using hnonneg
          · have hy_le_R : ‖y‖ ≤ R := le_of_not_gt hyR'
            obtain ⟨z, hz_norm, hz_dist⟩ := hsphere y x hy_le_R hxR
            have hz_mem : z ∈ Metric.closedBall (0 : DataSpace d) (R + 1) := by
              simp [Metric.mem_closedBall, hz_norm]
            have hz_zero : h z = 0 := hzero_R z (by linarith)
            have hx_zero : h x = 0 := hzero_R x (by linarith)
            have h1 : dist (h y) (h z) ≤ (K : ℝ) * dist y z :=
              hKdist y hy z hz_mem
            have h1' : dist (h y) 0 ≤ (K : ℝ) * dist y z := by
              simpa [hz_zero] using h1
            have h2 : dist (h y) (h x) ≤ (K : ℝ) * dist y x := by
              simpa [hx_zero] using
                (calc dist (h y) 0 ≤ (K : ℝ) * dist y z := h1'
                  _ ≤ (K : ℝ) * dist y x :=
                    mul_le_mul_of_nonneg_left hz_dist (by positivity))
            simpa [dist_comm] using h2
        · have hxR : R + 1 < ‖x‖ := by
            have hxle : R + 1 < dist x (0 : DataSpace d) := by
              simpa [Metric.mem_closedBall] using hx
            simpa using hxle
          have hyR : R + 1 < ‖y‖ := by
            have hyle : R + 1 < dist y (0 : DataSpace d) := by
              simpa [Metric.mem_closedBall] using hy
            simpa using hyle
          have hx_zero : h x = 0 := hzero_R x (by linarith)
          have hy_zero : h y = 0 := hzero_R y (by linarith)
          have hnonneg : 0 ≤ (K : ℝ) * dist x y :=
            mul_nonneg (by positivity) dist_nonneg
          simpa [hx_zero, hy_zero] using hnonneg
    exact ⟨K, lipschitzWith_iff_dist_le_mul.mpr hglobal⟩
  obtain ⟨C, hC⟩ := hglob
  have hae_diff : ∀ᵐ x : DataSpace d ∂(volume : Measure (DataSpace d)),
      DifferentiableAt ℝ h x := by
    exact hC.ae_differentiableAt (μ := volume)
  let e : Fin d → DataSpace d := fun a => (Pi.single a (1 : ℝ) : DataSpace d)
  let t : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  let D : Fin d → ℕ → DataSpace d → ℝ := fun a k x =>
    (h (x + t k • e a) - h x) / t k
  let q : Fin d → DataSpace d → ℝ := fun a x =>
    Filter.limsup (fun k => D a k x) Filter.atTop
  let M : ℝ := (C : ℝ) * ∑ a : Fin d, ‖e a‖
  have ht_pos : ∀ k : ℕ, 0 < t k := by
    intro k
    simp [t]
    positivity
  have hD_tendsto_of_diff : ∀ (a : Fin d) (y : DataSpace d),
      DifferentiableAt ℝ h y →
        Tendsto (fun k : ℕ => D a k y) atTop (nhds (pderiv h y a)) := by
    intro a y hy
    have hline : HasDerivAt (fun s : ℝ => y + s • e a) (e a) 0 := by
      have hs : HasDerivAt (fun s : ℝ => s • e a) ((1 : ℝ) • e a) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (e a)
      simpa using hs.const_add y
    have hderiv : HasDerivAt (fun s : ℝ => h (y + s • e a))
        (pderiv h y a) 0 := by
      have hyF : HasFDerivAt h (fderiv ℝ h y) (y + (0 : ℝ) • e a) := by
        simpa using hy.hasFDerivAt
      have hcomp := hyF.comp_hasDerivAt 0 hline
      simpa [Function.comp, pderiv, e] using hcomp
    have ht_tendsto : Tendsto (fun k : ℕ => t k) atTop (nhds 0) := by
      simpa [t, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht_within : Tendsto (fun k : ℕ => t k) atTop
        (nhdsWithin 0 (({0} : Set ℝ)ᶜ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ht_tendsto (Eventually.of_forall (fun k => (ht_pos k).ne'))
    have hslope : Tendsto (fun k : ℕ => slope (fun s : ℝ => h (y + s • e a)) 0 (t k))
        atTop (nhds (pderiv h y a)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).comp ht_within
    refine hslope.congr' ?_
    exact Eventually.of_forall (fun k => by
      simp [slope, D]
      rw [div_eq_mul_inv, mul_comm])
  have hq_meas : ∀ a : Fin d, Measurable (q a) := by
    intro a
    have hcont : Continuous h := hC.continuous
    have hDmeas : ∀ k : ℕ, Measurable (D a k) := by
      intro k
      have h1 : Continuous (fun x : DataSpace d => x + t k • e a) :=
        continuous_id.add continuous_const
      have h2 : Continuous (fun x : DataSpace d => h (x + t k • e a)) :=
        hcont.comp h1
      have h3 : Continuous (fun x : DataSpace d =>
          h (x + t k • e a) - h x) := h2.sub hcont
      exact h3.measurable.div_const (t k)
    exact Measurable.limsup hDmeas
  have hq_bound : ∀ (a : Fin d) (x : DataSpace d), |q a x| ≤ M := by
    have hD_bound : ∀ (a : Fin d) (k : ℕ) (x : DataSpace d),
        |D a k x| ≤ (C : ℝ) * ‖e a‖ := by
      intro a k x
      let B : ℝ := (C : ℝ) * ‖e a‖
      have hlip := (lipschitzWith_iff_dist_le_mul.mp hC) (x + t k • e a) x
      have hdist : dist (x + t k • e a) x = t k * ‖e a‖ := by
        rw [dist_eq_norm]
        have hsub : x + t k • e a - x = t k • e a := by abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k)]
      have habs : |h (x + t k • e a) - h x| ≤
          (C : ℝ) * (t k * ‖e a‖) := by
        simpa [Real.dist_eq, hdist] using hlip
      change |(h (x + t k • e a) - h x) / t k| ≤ B
      rw [abs_div, abs_of_pos (ht_pos k)]
      calc
        |h (x + t k • e a) - h x| / t k
            ≤ ((C : ℝ) * (t k * ‖e a‖)) / t k :=
              div_le_div_of_nonneg_right habs (ht_pos k).le
        _ = B := by
          simp only [B]
          field_simp [(ht_pos k).ne']
    intro a x
    let B : ℝ := (C : ℝ) * ‖e a‖
    have hbd : ∀ k : ℕ, |D a k x| ≤ B := fun k => hD_bound a k x
    have hcob_D : Filter.IsCoboundedUnder (fun x1 x2 : ℝ => x1 ≤ x2)
        Filter.atTop (fun k => D a k x) := by
      refine ⟨-B, ?_⟩
      intro y hy
      rw [Filter.eventually_map] at hy
      obtain ⟨k, hk⟩ := hy.exists
      have hk' : -B ≤ D a k x := (abs_le.mp (hbd k)).1
      linarith
    have hbdd_D : Filter.IsBoundedUnder (fun x1 x2 : ℝ => x1 ≤ x2)
        Filter.atTop (fun k => D a k x) := by
      refine ⟨B, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall (fun k => (abs_le.mp (hbd k)).2)
    have hcob_const : Filter.IsCoboundedUnder (fun x1 x2 : ℝ => x1 ≤ x2)
        Filter.atTop (fun _ : ℕ => -B) := by
      refine ⟨-B, ?_⟩
      intro y hy
      rw [Filter.eventually_map] at hy
      obtain ⟨k, hk⟩ := hy.exists
      exact hk
    have hbdd_const : Filter.IsBoundedUnder (fun x1 x2 : ℝ => x1 ≤ x2)
        Filter.atTop (fun _ : ℕ => B) := by
      refine ⟨B, ?_⟩
      rw [Filter.eventually_map]
      exact Eventually.of_forall (fun _ => le_rfl)
    have hup : Filter.limsup (fun k => D a k x) Filter.atTop ≤ B := by
      have hmono := Filter.limsup_le_limsup (f := Filter.atTop)
        (u := fun k => D a k x) (v := fun _ : ℕ => B)
        (Eventually.of_forall (fun k => (abs_le.mp (hbd k)).2))
        hcob_D hbdd_const
      have hconst : Filter.limsup (fun _ : ℕ => (B : ℝ)) Filter.atTop = B :=
        Filter.Tendsto.limsup_eq tendsto_const_nhds
      simpa [hconst] using hmono
    have hlow : -B ≤ Filter.limsup (fun k => D a k x) Filter.atTop := by
      have hmono := Filter.limsup_le_limsup (f := Filter.atTop)
        (u := fun _ : ℕ => -B) (v := fun k => D a k x)
        (Eventually.of_forall (fun k => (abs_le.mp (hbd k)).1))
        hcob_const hbdd_D
      have hconst : Filter.limsup (fun _ : ℕ => (-B : ℝ)) Filter.atTop = -B :=
        Filter.Tendsto.limsup_eq tendsto_const_nhds
      simpa [hconst] using hmono
    have hqB : |q a x| ≤ B := by
      change |Filter.limsup (fun k => D a k x) Filter.atTop| ≤ B
      exact abs_le.mpr ⟨hlow, hup⟩
    have hBM : B ≤ M := by
      have hsingle : ‖e a‖ ≤ ∑ b : Fin d, ‖e b‖ := by
        exact Finset.single_le_sum (fun b _ => norm_nonneg (e b))
          (Finset.mem_univ a)
      exact mul_le_mul_of_nonneg_left hsingle (NNReal.coe_nonneg C)
    exact hqB.trans hBM
  have hae_pderiv_q : ∀ a : Fin d, ∀ᵐ x : DataSpace d ∂(volume : Measure (DataSpace d)),
      pderiv h x a = q a x := by
    intro a
    filter_upwards [hae_diff] with y hy
    have hlim : q a y = pderiv h y a := by
      change Filter.limsup (fun k => D a k y) Filter.atTop = pderiv h y a
      exact (hD_tendsto_of_diff a y hy).limsup_eq
    exact hlim.symm
  have hae_diff_q : ∀ᵐ x : DataSpace d ∂(volume : Measure (DataSpace d)),
      DifferentiableAt ℝ h x ∧ ∀ a : Fin d, pderiv h x a = q a x := by
    have hall : ∀ᵐ x : DataSpace d ∂(volume : Measure (DataSpace d)),
        ∀ a : Fin d, pderiv h x a = q a x := by
      rw [Filter.eventually_all]
      exact hae_pderiv_q
    filter_upwards [hae_diff, hall] with x hx hq
    exact ⟨hx, hq⟩
  have hmoll : ∀ (n : ℕ) (a : Fin d), ∀ᵐ x : DataSpace d ∂(volume : Measure (DataSpace d)),
      pderiv (f n) x a =
        ∫ y : DataSpace d, q a y * rhoN n (x - y) ∂(volume : Measure (DataSpace d)) := by
    intro n a
    have hcont_h : Continuous h := hC.continuous
    obtain ⟨Ch, hCh⟩ := hcont_h.bounded_above_of_compact_support hh_supp
    have heps_pos : 0 < eps n := by
      rw [heps n]
      positivity
    have heps_ne : eps n ≠ 0 := heps_pos.ne'
    have hrho_cont : Continuous rho := hrho_smooth.1.continuous
    have hrhoN_fun : rhoN n = fun z : DataSpace d =>
        ((eps n) ^ d)⁻¹ * rho ((eps n)⁻¹ • z) := by
      funext z
      exact hrhoN n z
    have hcomp_cont : Continuous (fun z : DataSpace d => rho ((eps n)⁻¹ • z)) :=
      hrho_cont.comp (continuous_const.smul continuous_id)
    have hrhoN_cont : Continuous (rhoN n) := by
      rw [hrhoN_fun]
      exact continuous_const.mul hcomp_cont
    have hcomp_supp : HasCompactSupport
        (fun z : DataSpace d => rho ((eps n)⁻¹ • z)) :=
      hrho_smooth.2.comp_smul (inv_ne_zero heps_ne)
    have hrhoN_supp : HasCompactSupport (rhoN n) := by
      rw [hrhoN_fun]
      exact hcomp_supp.mul_left
    have hrhoN_int : Integrable (rhoN n) (volume : Measure (DataSpace d)) :=
      hrhoN_cont.integrable_of_hasCompactSupport hrhoN_supp
    have hint_prod : ∀ p : DataSpace d,
        Integrable (fun z : DataSpace d => h (p - z) * rhoN n z)
          (volume : Measure (DataSpace d)) := by
      intro p
      have hcont_p : Continuous (fun z : DataSpace d => h (p - z)) :=
        hcont_h.comp (continuous_const.sub continuous_id)
      exact hrhoN_int.bdd_mul hcont_p.aestronglyMeasurable
        (Eventually.of_forall (fun z => hCh (p - z)))
    have htrans : ∀ p : DataSpace d, f n p =
        ∫ z : DataSpace d, h (p - z) * rhoN n z ∂(volume : Measure (DataSpace d)) := by
      intro p
      rw [hf n p]
      let F : DataSpace d → ℝ := fun z => h (p - z) * rhoN n z
      have htr := MeasureTheory.integral_sub_left_eq_self
        (f := F) (μ := (volume : Measure (DataSpace d))) p
      simpa [F, sub_sub_cancel] using htr
    have hquot_eq : ∀ (k : ℕ) (x : DataSpace d),
        (f n (x + t k • e a) - f n x) / t k =
        ∫ z : DataSpace d,
          ((h (x + t k • e a - z) - h (x - z)) / t k) * rhoN n z := by
      intro k x
      let p : DataSpace d := x + t k • e a
      let Fp : DataSpace d → ℝ := fun z => h (p - z) * rhoN n z
      let Fx : DataSpace d → ℝ := fun z => h (x - z) * rhoN n z
      have hFp : Integrable Fp (volume : Measure (DataSpace d)) := hint_prod p
      have hFx : Integrable Fx (volume : Measure (DataSpace d)) := hint_prod x
      calc
        (f n (x + t k • e a) - f n x) / t k
            = ((∫ z : DataSpace d, Fp z ∂(volume : Measure (DataSpace d))) -
                ∫ z : DataSpace d, Fx z ∂(volume : Measure (DataSpace d))) / t k := by
                simp only [p, Fp, Fx]
                rw [htrans (x + t k • e a), htrans x]
        _ = (∫ z : DataSpace d, (Fp z - Fx z) ∂(volume : Measure (DataSpace d))) / t k := by
                rw [MeasureTheory.integral_sub hFp hFx]
        _ = ∫ z : DataSpace d, (Fp z - Fx z) / t k ∂(volume : Measure (DataSpace d)) :=
                (MeasureTheory.integral_div (t k) (fun z : DataSpace d => Fp z - Fx z)).symm
        _ = ∫ z : DataSpace d,
              ((h (x + t k • e a - z) - h (x - z)) / t k) * rhoN n z := by
                apply MeasureTheory.integral_congr_ae
                exact Eventually.of_forall (fun z => by
                  simp only [p, Fp, Fx]
                  ring)
    apply Eventually.of_forall
    intro x
    let B : ℝ := (C : ℝ) * ‖e a‖
    have hD_bound_a : ∀ (k : ℕ) (y : DataSpace d), |D a k y| ≤ B := by
      intro k y
      have hlip := (lipschitzWith_iff_dist_le_mul.mp hC) (y + t k • e a) y
      have hdist : dist (y + t k • e a) y = t k * ‖e a‖ := by
        rw [dist_eq_norm]
        have hsub : y + t k • e a - y = t k • e a := by abel
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos k)]
      have habs : |h (y + t k • e a) - h y| ≤
          (C : ℝ) * (t k * ‖e a‖) := by
        simpa [Real.dist_eq, hdist] using hlip
      change |(h (y + t k • e a) - h y) / t k| ≤ B
      rw [abs_div, abs_of_pos (ht_pos k)]
      calc
        |h (y + t k • e a) - h y| / t k
            ≤ ((C : ℝ) * (t k * ‖e a‖)) / t k :=
              div_le_div_of_nonneg_right habs (ht_pos k).le
        _ = B := by
          simp only [B]
          field_simp [(ht_pos k).ne']
    have hmaj_int : Integrable (fun z : DataSpace d => B * ‖rhoN n z‖)
        (volume : Measure (DataSpace d)) :=
      (hrhoN_int.norm).const_mul B
    have hae_diff_trans : ∀ᵐ z : DataSpace d ∂(volume : Measure (DataSpace d)),
        DifferentiableAt ℝ h (x - z) := by
      have hmp := MeasureTheory.Measure.measurePreserving_sub_left
        (volume : Measure (DataSpace d)) x
      exact hmp.quasiMeasurePreserving.ae hae_diff
    have hG_aesm : ∀ k : ℕ, AEStronglyMeasurable
        (fun z : DataSpace d =>
          ((h (x + t k • e a - z) - h (x - z)) / t k) * rhoN n z)
        (volume : Measure (DataSpace d)) := by
      intro k
      have h1 : Continuous (fun z : DataSpace d => h (x + t k • e a - z)) :=
        hcont_h.comp (continuous_const.sub continuous_id)
      have h2 : Continuous (fun z : DataSpace d => h (x - z)) :=
        hcont_h.comp (continuous_const.sub continuous_id)
      have hc : Continuous (fun z : DataSpace d =>
          ((h (x + t k • e a - z) - h (x - z)) / t k) * rhoN n z) :=
        ((h1.sub h2).div_const (t k)).mul hrhoN_cont
      exact hc.aestronglyMeasurable
    have hG_bound : ∀ (k : ℕ) (z : DataSpace d),
        ‖((h (x + t k • e a - z) - h (x - z)) / t k) * rhoN n z‖
          ≤ B * ‖rhoN n z‖ := by
      intro k z
      have hb : |(h (x + t k • e a - z) - h (x - z)) / t k| ≤ B := by
        have h' := hD_bound_a k (x - z)
        have harg : x + t k • e a - z = (x - z) + t k • e a := by abel
        simpa [D, harg] using h'
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    have hG_lim : ∀ᵐ z : DataSpace d ∂(volume : Measure (DataSpace d)),
        Tendsto
          (fun k : ℕ =>
            ((h (x + t k • e a - z) - h (x - z)) / t k) * rhoN n z)
          atTop (nhds (pderiv h (x - z) a * rhoN n z)) := by
      filter_upwards [hae_diff_trans] with z hz
      have hDlim : Tendsto (fun k : ℕ => D a k (x - z)) atTop
          (nhds (pderiv h (x - z) a)) :=
        hD_tendsto_of_diff a (x - z) hz
      have hmul : Tendsto (fun k : ℕ => D a k (x - z) * rhoN n z) atTop
          (nhds (pderiv h (x - z) a * rhoN n z)) :=
        hDlim.mul tendsto_const_nhds
      refine hmul.congr' (Eventually.of_forall (fun k => ?_))
      simp only [D]
      rw [show x + t k • e a - z = x - z + t k • e a by abel]
    have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
      (μ := (volume : Measure (DataSpace d)))
      (F := fun (k : ℕ) (z : DataSpace d) =>
        ((h (x + t k • e a - z) - h (x - z)) / t k) * rhoN n z)
      (f := fun z : DataSpace d => pderiv h (x - z) a * rhoN n z)
      (fun z : DataSpace d => B * ‖rhoN n z‖) hG_aesm hmaj_int
      (fun k => Eventually.of_forall (hG_bound k)) hG_lim
    have hseq_int : Tendsto
        (fun k : ℕ => (f n (x + t k • e a) - f n x) / t k) atTop
        (nhds (∫ z : DataSpace d, pderiv h (x - z) a * rhoN n z
          ∂(volume : Measure (DataSpace d)))) :=
      hDCT.congr' (Eventually.of_forall (fun k => (hquot_eq k x).symm))
    have hf_diff : DifferentiableAt ℝ (f n) x :=
      ((hf_smooth n).differentiable (by simp)).differentiableAt
    have hline_f : HasDerivAt (fun s : ℝ => x + s • e a) (e a) 0 := by
      have hs : HasDerivAt (fun s : ℝ => s • e a) ((1 : ℝ) • e a) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (e a)
      simpa using hs.const_add x
    have hderiv_f : HasDerivAt (fun s : ℝ => f n (x + s • e a))
        (pderiv (f n) x a) 0 := by
      have hxF : HasFDerivAt (f n) (fderiv ℝ (f n) x) (x + (0 : ℝ) • e a) := by
        simpa using hf_diff.hasFDerivAt
      have hcomp := hxF.comp_hasDerivAt 0 hline_f
      simpa [Function.comp, pderiv, e] using hcomp
    have ht_tendsto : Tendsto (fun k : ℕ => t k) atTop (nhds 0) := by
      simpa [t, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht_within : Tendsto (fun k : ℕ => t k) atTop
        (nhdsWithin 0 (({0} : Set ℝ)ᶜ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ht_tendsto (Eventually.of_forall (fun k => (ht_pos k).ne'))
    have hf_slope : Tendsto
        (fun k : ℕ => slope (fun s : ℝ => f n (x + s • e a)) 0 (t k))
        atTop (nhds (pderiv (f n) x a)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv_f).comp ht_within
    have hf_lim : Tendsto
        (fun k : ℕ => (f n (x + t k • e a) - f n x) / t k) atTop
        (nhds (pderiv (f n) x a)) := by
      refine hf_slope.congr' (Eventually.of_forall (fun k => ?_))
      simp [slope]
      rw [div_eq_mul_inv, mul_comm]
    have hlim_eq : pderiv (f n) x a =
        ∫ z : DataSpace d, pderiv h (x - z) a * rhoN n z
          ∂(volume : Measure (DataSpace d)) := by
      exact tendsto_nhds_unique hf_lim hseq_int
    have htrans_p : (∫ z : DataSpace d,
          pderiv h (x - z) a * rhoN n z ∂(volume : Measure (DataSpace d))) =
        ∫ y : DataSpace d, pderiv h y a * rhoN n (x - y)
          ∂(volume : Measure (DataSpace d)) := by
      let F : DataSpace d → ℝ := fun y => pderiv h y a * rhoN n (x - y)
      have htr := MeasureTheory.integral_sub_left_eq_self
        (f := F) (μ := (volume : Measure (DataSpace d))) x
      simpa [F, sub_sub_cancel] using htr
    have hcongr_ae : (∫ y : DataSpace d, pderiv h y a * rhoN n (x - y)
          ∂(volume : Measure (DataSpace d))) =
        ∫ y : DataSpace d, q a y * rhoN n (x - y)
          ∂(volume : Measure (DataSpace d)) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hae_pderiv_q a] with y hy
      rw [hy]
    exact hlim_eq.trans (htrans_p.trans hcongr_ae)
  refine ⟨M, q, hq_meas, hq_bound, hae_diff_q, hmoll⟩
  /- @proof-region region.target-node.session.26f3145b2322287c end -/

end Statlib.Imported

