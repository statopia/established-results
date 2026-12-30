import Lean
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Vocabulary
import ProverJobs.job_paper_d2aa8a9862674b06987cb55e1e55457e.Base

namespace PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e

open MeasureTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d2aa8a9862674b06987cb55e1e55457e.Statlib.Imported

open MeasureTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem monotone_density_threshold_0bb39661 : ∀ (g : ℝ → ℝ)
    (hg_meas : Measurable (fun x : Set.Ioo (0 : ℝ) 1 => g x.1))
    (hg_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ g x)
    (hg_mono : MonotoneOn g (Set.Ioo (0 : ℝ) 1))
    (hg_int : IntegrableOn g (Set.Ioo (0 : ℝ) 1) volume)
    (gamma : ℝ) (hgamma : 0 ≤ gamma)
    (h : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (phi : ℝ → ℝ)
    (hphi_meas : Measurable (fun x : Set.Icc (0 : ℝ) 1 => phi x.1))
    (hphi_range : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ phi x ∧ phi x ≤ 1)
    (hphi_int : ∫ x in Set.Ioo (0 : ℝ) 1, phi x ≤ 1 - h),
    (∫ x in Set.Ioo (0 : ℝ) 1, phi x * g x) + gamma * phi 1 ≤
      (∫ x in Set.Ioo h 1, g x) + gamma := by
  /- @proof-region region.target-node.session.f25c512b023cc9cf begin -/
  intro g hg_meas hg_nonneg hg_mono hg_int gamma hgamma h hh phi hphi_meas hphi_range hphi_int
  have hphi_meas_Ioo : Measurable (fun x : Set.Ioo (0 : ℝ) 1 => phi x.1) := by
    have hsub : Measurable (fun x : Set.Ioo (0 : ℝ) 1 =>
        (⟨x.1, ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩⟩ : Set.Icc (0 : ℝ) 1)) :=
      measurable_subtype_coe.subtype_mk
        (p := fun y : ℝ => y ∈ Set.Icc (0 : ℝ) 1)
        (h := fun x => ⟨le_of_lt x.2.1, le_of_lt x.2.2⟩)
    exact hphi_meas.comp hsub
  have hphi_aesm : AEStronglyMeasurable phi (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hphi_meas_Ioo).aestronglyMeasurable
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo hg_meas).aestronglyMeasurable
  have hfin : volume (Set.Ioo (0 : ℝ) 1) < ⊤ := by simp
  have hae_phi : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖phi x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hp := hphi_range x hxIcc
    rw [Real.norm_eq_abs, abs_of_nonneg hp.1]
    exact hp.2
  have hphi_intble : IntegrableOn phi (Set.Ioo (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound hfin hphi_aesm 1 hae_phi
  have hphi_g_aesm :
      AEStronglyMeasurable (fun x => phi x * g x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    hphi_aesm.mul hg_aesm
  have hae_phi_g :
      ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖phi x * g x‖ ≤ ‖g x‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    have hp := hphi_range x hxIcc
    have hgx := hg_nonneg x hx
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp.1, abs_of_nonneg hgx]
    have hnonneg := mul_nonneg (sub_nonneg.mpr hp.2) hgx
    nlinarith
  have hphi_g_intble : IntegrableOn (fun x => phi x * g x) (Set.Ioo (0 : ℝ) 1) volume :=
    Integrable.mono hg_int hphi_g_aesm hae_phi_g
  rcases lt_or_eq_of_le hh.1 with hpos | hzero
  · rcases lt_or_eq_of_le hh.2 with hlt1 | hone
    · let psi : ℝ → ℝ := (Set.Ioi h).indicator (fun _ : ℝ => (1 : ℝ))
      have hhI : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hpos, hlt1⟩
      have hc_nonneg : 0 ≤ g h := hg_nonneg h hhI
      have hpsi_meas : Measurable psi := by
        dsimp [psi]
        exact measurable_const.indicator measurableSet_Ioi
      have hpsi_aesm : AEStronglyMeasurable psi (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        hpsi_meas.aestronglyMeasurable
      have hae_psi : ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖psi x‖ ≤ 1 := by
        filter_upwards with x
        by_cases hx : x ∈ Set.Ioi h
        · simp [psi, hx]
        · simp [psi, hx]
      have hpsi_intble : IntegrableOn psi (Set.Ioo (0 : ℝ) 1) volume :=
        IntegrableOn.of_bound hfin hpsi_aesm 1 hae_psi
      have hgpsi_aesm :
          AEStronglyMeasurable (fun x => g x * psi x) (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        hg_aesm.mul hpsi_aesm
      have hae_gpsi :
          ∀ᵐ x ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ‖g x * psi x‖ ≤ ‖g x‖ := by
        filter_upwards with x
        rw [norm_mul]
        have hpsi_norm : ‖psi x‖ ≤ 1 := by
          by_cases hx : x ∈ Set.Ioi h
          · simp [psi, hx]
          · simp [psi, hx]
        have hle := mul_le_mul_of_nonneg_left hpsi_norm (norm_nonneg (g x))
        simpa using hle
      have hgpsi_intble : IntegrableOn (fun x => g x * psi x) (Set.Ioo (0 : ℝ) 1) volume :=
        Integrable.mono hg_int hgpsi_aesm hae_gpsi
      have hphipsi_intble :
          IntegrableOn (fun x => phi x - psi x) (Set.Ioo (0 : ℝ) 1) volume :=
        hphi_intble.sub hpsi_intble
      have hconst_intble :
          IntegrableOn (fun x => g h * (phi x - psi x)) (Set.Ioo (0 : ℝ) 1) volume :=
        hphipsi_intble.const_mul (g h)
      have hRhs_intble :
          IntegrableOn (fun x => g x * psi x + g h * (phi x - psi x))
            (Set.Ioo (0 : ℝ) 1) volume :=
        hgpsi_intble.add hconst_intble
      have hset : Set.Ioo (0 : ℝ) 1 ∩ Set.Ioi h = Set.Ioo h 1 := by
        ext x
        constructor
        · rintro ⟨⟨hx0, hx1⟩, hxh⟩
          exact ⟨hxh, hx1⟩
        · rintro ⟨hxh, hx1⟩
          exact ⟨⟨lt_trans hpos hxh, hx1⟩, hxh⟩
      have hgpsi_integral :
          (∫ x in Set.Ioo (0 : ℝ) 1, g x * psi x) =
            ∫ x in Set.Ioo h 1, g x := by
        have hpoint : (fun x => g x * psi x) = (Set.Ioi h).indicator g := by
          ext x
          by_cases hx : x ∈ Set.Ioi h
          · simp [psi, hx]
          · simp [psi, hx]
        rw [hpoint, setIntegral_indicator measurableSet_Ioi, hset]
      have hpsi_integral :
          (∫ x in Set.Ioo (0 : ℝ) 1, psi x) = 1 - h := by
        have hpsi_eq : psi = (Set.Ioi h).indicator (fun _ : ℝ => (1 : ℝ)) := rfl
        rw [hpsi_eq, setIntegral_indicator measurableSet_Ioi, hset]
        rw [setIntegral_const]
        have hvol : volume.real (Set.Ioo h 1) = 1 - h := by
          change (volume (Set.Ioo h 1)).toReal = 1 - h
          rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt hlt1))]
        rw [hvol]
        simp
      have hpointwise :
          ∀ x ∈ Set.Ioo (0 : ℝ) 1,
            phi x * g x ≤ g x * psi x + g h * (phi x - psi x) := by
        intro x hx
        have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
        have hp := hphi_range x hxIcc
        have hgx := hg_nonneg x hx
        by_cases hxlt : x < h
        · have hgxh : g x ≤ g h := hg_mono hx hhI (le_of_lt hxlt)
          have hpsi0 : psi x = 0 := by simp [psi, not_lt.mpr (le_of_lt hxlt)]
          rw [hpsi0]
          have hprod := mul_nonneg hp.1 (sub_nonneg.mpr hgxh)
          nlinarith
        · by_cases hxeq : x = h
          · subst x
            have hpsi0 : psi h = 0 := by simp [psi]
            rw [hpsi0]
            simp only [mul_zero, zero_add, sub_zero]
            exact le_of_eq (mul_comm (phi h) (g h))
          · have hltx : h < x := lt_of_le_of_ne (le_of_not_gt hxlt) (Ne.symm hxeq)
            have hghx : g h ≤ g x := hg_mono hhI hx (le_of_lt hltx)
            have hpsi1 : psi x = 1 := by simp [psi, hltx]
            rw [hpsi1]
            have hprod := mul_nonneg (sub_nonneg.mpr hghx) (sub_nonneg.mpr hp.2)
            nlinarith
      have hmain_integral :
          (∫ x in Set.Ioo (0 : ℝ) 1, phi x * g x) ≤
            ∫ x in Set.Ioo (0 : ℝ) 1,
              (g x * psi x + g h * (phi x - psi x)) := by
        apply integral_mono_ae hphi_g_intble hRhs_intble
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact hpointwise x hx
      have hRhs_integral :
          (∫ x in Set.Ioo (0 : ℝ) 1,
              (g x * psi x + g h * (phi x - psi x))) =
            (∫ x in Set.Ioo h 1, g x) +
              g h * ((∫ x in Set.Ioo (0 : ℝ) 1, phi x) - (1 - h)) := by
        rw [integral_add hgpsi_intble hconst_intble]
        rw [hgpsi_integral, integral_const_mul]
        rw [integral_sub hphi_intble hpsi_intble, hpsi_integral]
      have h_extra_nonpos :
          g h * ((∫ x in Set.Ioo (0 : ℝ) 1, phi x) - (1 - h)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hc_nonneg (sub_nonpos.mpr hphi_int)
      have h_int_le :
          (∫ x in Set.Ioo (0 : ℝ) 1, phi x * g x) ≤ ∫ x in Set.Ioo h 1, g x := by
        have h := hmain_integral
        rw [hRhs_integral] at h
        linarith
      have hgamma_phi : gamma * phi 1 ≤ gamma := by
        have hp1 := hphi_range 1 (by norm_num)
        have hnonneg := mul_nonneg hgamma (sub_nonneg.mpr hp1.2)
        nlinarith
      linarith
    · subst h
      have hphi_nonneg_ae : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] phi := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact (hphi_range x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).1
      have hphi_integral_nonneg : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1, phi x :=
        setIntegral_nonneg measurableSet_Ioo fun x hx =>
          (hphi_range x ⟨le_of_lt hx.1, le_of_lt hx.2⟩).1
      have hphi_integral_le_zero : (∫ x in Set.Ioo (0 : ℝ) 1, phi x) ≤ 0 := by
        simpa using hphi_int
      have hphi_integral_eq : (∫ x in Set.Ioo (0 : ℝ) 1, phi x) = 0 :=
        le_antisymm hphi_integral_le_zero hphi_integral_nonneg
      have hphi_ae_zero : phi =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 :=
        (setIntegral_eq_zero_iff_of_nonneg_ae hphi_nonneg_ae hphi_intble).mp hphi_integral_eq
      have hphi_g_zero : (∫ x in Set.Ioo (0 : ℝ) 1, phi x * g x) = 0 := by
        have hcongr : (fun x => phi x * g x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
            (fun _ : ℝ => (0 : ℝ)) := by
          filter_upwards [hphi_ae_zero] with x hx
          simp [hx]
        simpa using integral_congr_ae (μ := volume.restrict (Set.Ioo (0 : ℝ) 1)) hcongr
      have hright_zero : (∫ x in Set.Ioo (1 : ℝ) 1, g x) = 0 := by simp
      have hgamma_phi : gamma * phi 1 ≤ gamma := by
        have hp1 := hphi_range 1 (by norm_num)
        have hnonneg := mul_nonneg hgamma (sub_nonneg.mpr hp1.2)
        nlinarith
      rw [hphi_g_zero, hright_zero]
      linarith
  · subst h
    have hmono_int : (∫ x in Set.Ioo (0 : ℝ) 1, phi x * g x) ≤
        (∫ x in Set.Ioo (0 : ℝ) 1, g x) := by
      apply integral_mono_ae hphi_g_intble hg_int
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have hp := hphi_range x hxIcc
      have hgx := hg_nonneg x hx
      have hnonneg := mul_nonneg (sub_nonneg.mpr hp.2) hgx
      nlinarith
    have hgamma_phi : gamma * phi 1 ≤ gamma := by
      have hp1 := hphi_range 1 (by norm_num)
      have hnonneg := mul_nonneg hgamma (sub_nonneg.mpr hp1.2)
      nlinarith
    linarith
  /- @proof-region region.target-node.session.f25c512b023cc9cf end -/

end Statlib.Imported

