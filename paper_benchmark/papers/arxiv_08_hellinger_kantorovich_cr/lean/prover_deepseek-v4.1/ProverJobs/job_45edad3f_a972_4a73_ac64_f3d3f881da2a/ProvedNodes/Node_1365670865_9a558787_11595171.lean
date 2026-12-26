import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2355752779_9c785de9_4bf9a472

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
theorem cumulative_inverse_tau_properties_9a558787 : ∀ (s t eta : ℝ) (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (heta : 0 < eta)
    (h : ℝ → ℝ)
    (h_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (h_nonneg : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ h u)
    (h_memLp : MemLp h (2 : ENNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (h_qint : IntervalIntegrable (fun u : ℝ => h u + eta) volume s t)
    (hL : 0 < ∫ u in s..t, (h u + eta)),
    ∃ τ : ℝ → ℝ,
      τ 0 = s ∧
      τ 1 = t ∧
      Set.image τ (Set.Icc (0 : ℝ) 1) = Set.Icc s t ∧
      ContinuousOn τ (Set.Icc (0 : ℝ) 1) ∧
      (∀ r₁ r₂ : ℝ, r₁ ∈ Set.Icc (0 : ℝ) 1 → r₂ ∈ Set.Icc (0 : ℝ) 1 →
        r₁ < r₂ → τ r₁ < τ r₂) ∧
      (∀ r₁ r₂ : ℝ, r₁ ∈ Set.Icc (0 : ℝ) 1 → r₂ ∈ Set.Icc (0 : ℝ) 1 →
        |τ r₁ - τ r₂| ≤
          ((∫ u in s..t, (h u + eta)) / eta) * |r₁ - r₂|) ∧
      (∀ N : Set ℝ, volume N = 0 →
        volume {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ τ r ∈ N} = 0) ∧
      (∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
        (∫ u in s..τ r, (h u + eta)) /
            (∫ u in s..t, (h u + eta)) = r) ∧
      (∀ u : ℝ, u ∈ Set.Icc s t →
        τ ((∫ v in s..u, (h v + eta)) /
            (∫ v in s..t, (h v + eta))) = u) := by
  /- @proof-region region.target-node.session.2bfd36a7afc74338 begin -/
  classical
  intro s t eta hs hst ht heta h h_meas h_nonneg h_memLp h_qint hL
  let q : ℝ → ℝ := fun u => h u + eta
  let L : ℝ := ∫ u in s..t, q u
  let Φ : ℝ → ℝ := fun u => (∫ v in s..u, q v) / L
  have hLpos : 0 < L := hL
  have hΦ_s : Φ s = 0 := by
    simp [Φ]
  have hΦ_t : Φ t = 1 := by
    simp [Φ, L, q, hLpos.ne']
  have h_lower : ∀ u v : ℝ, u ∈ Set.Icc s t → v ∈ Set.Icc s t → u ≤ v →
      (eta / L) * (v - u) ≤ Φ v - Φ u := by
    intro u v hu hv huv
    have hsub01 : Set.Icc u v ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      exact ⟨le_trans hs (le_trans hu.1 hx.1), le_trans hx.2 (le_trans hv.2 ht)⟩
    have hh_ae : ∀ᵐ x ∂(volume.restrict (Set.Icc u v)), 0 ≤ h x :=
      MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub01 h_nonneg
    have hq_ae : (fun _ : ℝ => eta) ≤ᶠ[ae (volume.restrict (Set.Icc u v))] q := by
      filter_upwards [hh_ae] with x hx
      simp [q, hx]
    have huv_uIcc : Set.uIcc u v ⊆ Set.uIcc s t := by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le hst.le]
      exact Set.Icc_subset_Icc hu.1 hv.2
    have h_qint_uv : IntervalIntegrable q volume u v := h_qint.mono_set huv_uIcc
    have h_const_uIcc : IntervalIntegrable (fun _ : ℝ => eta) volume u v :=
      intervalIntegral.intervalIntegrable_const
    have h_int_lower : eta * (v - u) ≤ ∫ x in u..v, q x := by
      have hmono := intervalIntegral.integral_mono_ae_restrict huv h_const_uIcc h_qint_uv hq_ae
      simpa [intervalIntegral.integral_const, mul_comm] using hmono
    have hsu_uIcc : Set.uIcc s u ⊆ Set.uIcc s t := by
      rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le hst.le]
      exact Set.Icc_subset_Icc le_rfl hu.2
    have h_qint_su : IntervalIntegrable q volume s u := h_qint.mono_set hsu_uIcc
    have hadd := intervalIntegral.integral_add_adjacent_intervals h_qint_su h_qint_uv
    have hΦ_diff : Φ v - Φ u = (∫ x in u..v, q x) / L := by
      dsimp [Φ]
      rw [← sub_div, ← hadd, add_sub_cancel_left]
    calc
      (eta / L) * (v - u) = (eta * (v - u)) / L := by ring
      _ ≤ (∫ x in u..v, q x) / L := by
        exact (div_le_div_iff_of_pos_right hLpos).2 h_int_lower
      _ = Φ v - Φ u := hΦ_diff.symm
  have hΦ_cont : ContinuousOn Φ (Set.Icc s t) := by
    have hprim : ContinuousOn (fun b : ℝ => ∫ x in s..b, q x) (Set.uIcc s t) :=
      intervalIntegral.continuousOn_primitive_interval' h_qint (by simp [Set.mem_uIcc])
    have hdiv : ContinuousOn (fun b : ℝ => (∫ x in s..b, q x) / L) (Set.uIcc s t) :=
      hprim.div_const L
    simpa [Set.uIcc_of_le hst.le, Φ] using hdiv
  have hΦ_strict : StrictMonoOn Φ (Set.Icc s t) := by
    intro u hu v hv huv
    have hlow := h_lower u v hu hv huv.le
    have hpos : 0 < (eta / L) * (v - u) :=
      mul_pos (div_pos heta hLpos) (sub_pos.mpr huv)
    linarith
  have hΦ_onto : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 → ∃ u ∈ Set.Icc s t, Φ u = r := by
    intro r hr
    have himg := intermediate_value_Icc hst.le hΦ_cont
    have hrst : r ∈ Set.Icc (Φ s) (Φ t) := by
      simpa [hΦ_s, hΦ_t] using hr
    rcases himg hrst with ⟨u, hu, hΦu⟩
    exact ⟨u, hu, hΦu⟩
  let τ : ℝ → ℝ := fun r =>
    if hr : r ∈ Set.Icc (0 : ℝ) 1 then Classical.choose (hΦ_onto r hr) else s
  have hτ_spec : ∀ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 →
      τ r ∈ Set.Icc s t ∧ Φ (τ r) = r := by
    intro r hr
    dsimp [τ]
    rw [dif_pos hr]
    exact Classical.choose_spec (hΦ_onto r hr)
  have hΦ_mono : MonotoneOn Φ (Set.Icc s t) := hΦ_strict.monotoneOn
  have hΦ_inj : Set.InjOn Φ (Set.Icc s t) := by
    intro a ha b hb hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exfalso
      exact (ne_of_lt (hΦ_strict ha hb hlt)) hab
    · exact heq
    · exfalso
      exact (ne_of_lt (hΦ_strict hb ha hgt)) hab.symm
  have hsmem : s ∈ Set.Icc s t := ⟨le_rfl, hst.le⟩
  have htmem : t ∈ Set.Icc s t := ⟨hst.le, le_rfl⟩
  have hΦ_mem01 : ∀ u : ℝ, u ∈ Set.Icc s t → Φ u ∈ Set.Icc (0 : ℝ) 1 := by
    intro u hu
    have h1 := hΦ_mono hsmem hu hu.1
    have h2 := hΦ_mono hu htmem hu.2
    simpa [hΦ_s, hΦ_t] using And.intro h1 h2
  have hτΦ : ∀ u : ℝ, u ∈ Set.Icc s t → τ (Φ u) = u := by
    intro u hu
    have hspec := hτ_spec (Φ u) (hΦ_mem01 u hu)
    exact hΦ_inj hspec.1 hu (by rw [hspec.2])
  have hτ_lip : ∀ r1 r2 : ℝ, r1 ∈ Set.Icc (0 : ℝ) 1 → r2 ∈ Set.Icc (0 : ℝ) 1 →
      |τ r1 - τ r2| ≤ (L / eta) * |r1 - r2| := by
    have hmain : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a < b →
        |τ a - τ b| ≤ (L / eta) * |a - b| := by
      intro a b ha hb hab
      have hsa := hτ_spec a ha
      have hsb := hτ_spec b hb
      have huv : τ a < τ b := by
        by_contra hnot
        have hle : τ b ≤ τ a := le_of_not_gt hnot
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · have := hΦ_strict hsb.1 hsa.1 hlt'
          rw [hsb.2, hsa.2] at this
          linarith
        · have hba : b = a := by
            calc
              b = Φ (τ b) := hsb.2.symm
              _ = Φ (τ a) := by rw [heq']
              _ = a := hsa.2
          linarith
      have hlow := h_lower (τ a) (τ b) hsa.1 hsb.1 huv.le
      rw [hsb.2, hsa.2] at hlow
      have hdist : τ b - τ a ≤ (L / eta) * (b - a) := by
        calc
          τ b - τ a = (L / eta) * ((eta / L) * (τ b - τ a)) := by
            field_simp [heta.ne', hLpos.ne']
          _ ≤ (L / eta) * (b - a) :=
            mul_le_mul_of_nonneg_left hlow (le_of_lt (div_pos hLpos heta))
      have hleft : |τ a - τ b| = τ b - τ a := by
        rw [abs_of_neg (sub_neg.mpr huv)]
        ring
      have hright : |a - b| = b - a := by
        rw [abs_of_neg (sub_neg.mpr hab)]
        ring
      rw [hleft, hright]
      exact hdist
    intro r1 r2 hr1 hr2
    rcases lt_trichotomy r1 r2 with hlt | heq | hgt
    · exact hmain r1 r2 hr1 hr2 hlt
    · subst r2
      simp
    · have h := hmain r2 r1 hr2 hr1 hgt
      simpa [abs_sub_comm] using h
  refine ⟨τ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hτ0 := hτ_spec 0 (by constructor <;> norm_num)
    exact hΦ_inj hτ0.1 hsmem (by rw [hτ0.2, hΦ_s])
  · have hτ1 := hτ_spec 1 (by constructor <;> norm_num)
    exact hΦ_inj hτ1.1 htmem (by rw [hτ1.2, hΦ_t])
  · ext r
    constructor
    · intro hr
      rcases hr with ⟨x, hx, rfl⟩
      exact (hτ_spec x hx).1
    · intro hr
      exact ⟨Φ r, hΦ_mem01 r hr, hτΦ r hr⟩
  · have hLip : LipschitzOnWith (L / eta).toNNReal τ (Set.Icc (0 : ℝ) 1) := by
      refine LipschitzOnWith.of_dist_le' (K := L / eta) ?_
      intro r1 hr1 r2 hr2
      simpa [Real.dist_eq] using hτ_lip r1 r2 hr1 hr2
    exact hLip.continuousOn
  · intro r1 r2 hr1 hr2 hlt
    have hsa := hτ_spec r1 hr1
    have hsb := hτ_spec r2 hr2
    by_contra hnot
    have hle : τ r2 ≤ τ r1 := le_of_not_gt hnot
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · have hltΦ := hΦ_strict hsb.1 hsa.1 hlt'
      rw [hsb.2, hsa.2] at hltΦ
      linarith
    · have h21 : r2 = r1 := by
        calc
          r2 = Φ (τ r2) := hsb.2.symm
          _ = Φ (τ r1) := by rw [heq']
          _ = r1 := hsa.2
      linarith
  · intro r1 r2 hr1 hr2
    simpa [L, q] using hτ_lip r1 r2 hr1 hr2
  · intro N hN
    have himg_null :=
      normalized_interval_primitive_image_null_9c785de9 s t L q hst.le hLpos.ne' h_qint N hN
    have hset : {r : ℝ | r ∈ Set.Icc (0 : ℝ) 1 ∧ τ r ∈ N} = Φ '' (N ∩ Set.Icc s t) := by
      ext r
      constructor
      · rintro ⟨hr01, hrN⟩
        have hspec := hτ_spec r hr01
        exact ⟨τ r, ⟨hrN, hspec.1⟩, hspec.2⟩
      · rintro ⟨u, ⟨huN, hu_st⟩, rfl⟩
        exact ⟨hΦ_mem01 u hu_st, by rw [hτΦ u hu_st]; exact huN⟩
    rw [hset]
    simpa [Φ] using himg_null
  · intro r hr
    simpa [Φ, q] using (hτ_spec r hr).2
  · intro u hu
    simpa [Φ, L, q] using hτΦ u hu
  /- @proof-region region.target-node.session.2bfd36a7afc74338 end -/

end Statlib.Imported

