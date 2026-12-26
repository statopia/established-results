import Lean
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Vocabulary
import ProverJobs.job_paper_f356811b86344d2789bba2787d7b171c.Base

namespace PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f356811b86344d2789bba2787d7b171c.Statlib.Imported
open MeasureTheory Filter Topology
open scoped ContDiff

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory Filter Topology
open scoped ContDiff

set_option autoImplicit false in
theorem antitone_lower_lintegral_tendsto_zero_1f45f8c8 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω)
    (v : Ω → ENNReal)
    (hv : MeasureTheory.lintegral ν v < ⊤)
    (u : ℝ → Ω → ENNReal)
    (hu_le : ∀ R : ℝ, 1 ≤ R → ∀ x : Ω, u R x ≤ v x)
    (hu_anti : ∀ R S : ℝ, 1 ≤ R → R ≤ S → ∀ x : Ω, u S x ≤ u R x)
    (hu_pt : ∀ x : Ω, v x < ⊤ →
      Tendsto (fun R : ℝ => u R x)
        (Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R})
        (𝓝 (0 : ENNReal))),
    Tendsto (fun R : ℝ => MeasureTheory.lintegral ν (u R))
      (Filter.atTop ⊓ Filter.principal {R : ℝ | 1 ≤ R})
      (𝓝 (0 : ENNReal)) := by
  /- @proof-region region.target-node.session.6201691b5cac6903 begin -/
  intro Ω _ ν v hv u hu_le hu_anti hu_pt
  let f : ℕ → Ω → ENNReal := fun n x => u ((n : ℝ) + 1) x
  let w : Ω → ENNReal := fun x => ⨅ n : ℕ, f n x
  have hf_le : ∀ n : ℕ, ∀ x : Ω, f n x ≤ v x := by
    intro n x
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact hu_le ((n : ℝ) + 1) (by linarith) x
  have hf_anti : ∀ n m : ℕ, n ≤ m → ∀ x : Ω, f m x ≤ f n x := by
    intro n m hnm x
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnmR : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact hu_anti ((n : ℝ) + 1) ((m : ℝ) + 1) (by linarith)
      (by linarith) x
  have hcont : Tendsto (fun n : ℕ => ∫⁻ x, f n x ∂ν) atTop
      (𝓝 (∫⁻ x, w x ∂ν)) := by
    have hb_le : ∀ n : ℕ, ∫⁻ x, w x ∂ν ≤ ∫⁻ x, f n x ∂ν := by
      intro n
      exact MeasureTheory.lintegral_mono (fun x => iInf_le (fun n => f n x) n)
    have h_approx : ∀ c : ENNReal, ∫⁻ x, w x ∂ν < c →
        ∃ n : ℕ, ∫⁻ x, f n x ∂ν < c := by
      intro c hc
      by_contra hno
      push_neg at hno
      obtain ⟨c', hbc', hc'c⟩ := exists_between hc
      have hlt : ∀ n : ℕ, c' < ∫⁻ x, f n x ∂ν :=
        fun n => lt_of_lt_of_le hc'c (hno n)
      have hs_exists : ∀ n : ℕ, ∃ g : MeasureTheory.SimpleFunc Ω ENNReal,
          ⇑g ≤ f n ∧ c' < g.lintegral ν := by
        intro n
        have h1 : c' < MeasureTheory.lintegral ν (f n) := hlt n
        rw [MeasureTheory.lintegral_def] at h1
        rcases lt_iSup_iff.mp h1 with ⟨g, hg⟩
        rcases lt_iSup_iff.mp hg with ⟨hg_le, hg_int⟩
        exact ⟨g, hg_le, hg_int⟩
      choose s hs_le hs_int using hs_exists
      let H : ℕ → Ω → ENNReal := fun k x => ⨆ j : ℕ, s (j + k) x
      have hH_meas : ∀ k : ℕ, Measurable (H k) := by
        intro k
        exact Measurable.iSup (fun j : ℕ => (s (j + k)).measurable)
      have hH_succ : ∀ k : ℕ, H (k + 1) ≤ H k := by
        intro k x
        refine iSup_le (fun j : ℕ => ?_)
        have hjk : j + (k + 1) = (j + 1) + k := by omega
        rw [hjk]
        exact le_iSup (fun m : ℕ => s (m + k) x) (j + 1)
      have hH_anti : ∀ x : Ω, Antitone (fun k : ℕ => H k x) := by
        intro x
        exact antitone_nat_of_succ_le (fun k => hH_succ k x)
      have hH_le_f : ∀ (k : ℕ) (x : Ω), H k x ≤ f k x := by
        intro k x
        refine iSup_le (fun j : ℕ => ?_)
        exact le_trans (hs_le (j + k) x) (hf_anti k (j + k) (Nat.le_add_left k j) x)
      let F : Ω → ENNReal := fun x => ⨅ k : ℕ, H k x
      have hH_pt : ∀ x : Ω, Tendsto (fun k : ℕ => H k x) atTop (𝓝 (F x)) := by
        intro x
        exact tendsto_atTop_ciInf (hH_anti x)
          ⟨0, by rintro _ ⟨k, rfl⟩; exact bot_le⟩
      have hlimH : Tendsto (fun k : ℕ => ∫⁻ x, H k x ∂ν) atTop
          (𝓝 (∫⁻ x, F x ∂ν)) := by
        exact MeasureTheory.lintegral_tendsto_of_tendsto_of_antitone
          (μ := ν) (f := H) (F := F)
          (fun k => (hH_meas k).aemeasurable)
          (by
            filter_upwards with x
            exact hH_anti x)
          (by
            have h0_le : ∫⁻ x, H 0 x ∂ν ≤ ∫⁻ x, f 0 x ∂ν :=
              MeasureTheory.lintegral_mono (fun x => hH_le_f 0 x)
            have hf0_le_v : ∫⁻ x, f 0 x ∂ν ≤ ∫⁻ x, v x ∂ν :=
              MeasureTheory.lintegral_mono (hf_le 0)
            exact ne_of_lt (lt_of_le_of_lt (le_trans h0_le hf0_le_v) hv))
          (by
            filter_upwards with x
            exact hH_pt x)
      have hF_le_w : ∫⁻ x, F x ∂ν ≤ ∫⁻ x, w x ∂ν := by
        refine MeasureTheory.lintegral_mono (fun x => ?_)
        refine le_iInf (fun n : ℕ => ?_)
        exact le_trans (iInf_le (fun k : ℕ => H k x) n) (hH_le_f n x)
      have hF_lt_c' : ∫⁻ x, F x ∂ν < c' := lt_of_le_of_lt hF_le_w hbc'
      have hevent : ∀ᶠ k : ℕ in atTop, ∫⁻ x, H k x ∂ν < c' :=
        (tendsto_order.mp hlimH).2 c' hF_lt_c'
      rcases Filter.eventually_atTop.mp hevent with ⟨N, hN⟩
      have hH_N_gt : c' < ∫⁻ x, H N x ∂ν := by
        have hs_le_H : ⇑(s N) ≤ H N := by
          intro x
          simpa using le_iSup (fun j : ℕ => s (j + N) x) 0
        have hslin : (s N).lintegral ν = ∫⁻ x, s N x ∂ν :=
          (MeasureTheory.SimpleFunc.lintegral_eq_lintegral (s N) ν).symm
        have hsN_gt : c' < ∫⁻ x, s N x ∂ν := by
          rw [← hslin]
          exact hs_int N
        exact lt_of_lt_of_le hsN_gt (MeasureTheory.lintegral_mono hs_le_H)
      exact not_lt_of_gt hH_N_gt (hN N le_rfl)
    rw [tendsto_order]
    constructor
    · intro a ha
      filter_upwards with n
      exact lt_of_lt_of_le ha (hb_le n)
    · intro a ha
      obtain ⟨N, hN⟩ := h_approx a ha
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn => ?_⟩
      have h_anti_int : ∫⁻ x, f n x ∂ν ≤ ∫⁻ x, f N x ∂ν :=
        MeasureTheory.lintegral_mono (hf_anti N n hn)
      exact lt_of_le_of_lt h_anti_int hN
  have hw_zero : ∫⁻ x, w x ∂ν = 0 := by
    have hw_fin : ∀ x : Ω, v x < ⊤ → w x = 0 := by
      intro x hx
      have hmap : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop
          (atTop ⊓ 𝓟 {R : ℝ | 1 ≤ R}) := by
        refine tendsto_inf.mpr ⟨?_, ?_⟩
        · rw [Filter.tendsto_atTop]
          intro b
          filter_upwards [(Filter.tendsto_atTop.mp tendsto_natCast_atTop_atTop) (b - 1)] with n hn
          linarith
        · rw [Filter.tendsto_principal]
          filter_upwards with n
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
      have hsub : Tendsto (fun n : ℕ => f n x) atTop (𝓝 0) := by
        simpa [f, Function.comp_def] using (hu_pt x hx).comp hmap
      have hf_anti_x : Antitone (fun n : ℕ => f n x) := by
        intro n m hnm
        exact hf_anti n m hnm x
      have hw_tends : Tendsto (fun n : ℕ => f n x) atTop (𝓝 (w x)) := by
        exact tendsto_atTop_ciInf hf_anti_x
          ⟨0, by rintro _ ⟨n, rfl⟩; exact bot_le⟩
      exact tendsto_nhds_unique hw_tends hsub
    have h_null : ∀ B : Set Ω, MeasurableSet B →
        (∀ x ∈ B, v x = ⊤) → ν B = 0 := by
      intro B hB hBtop
      by_contra hne
      have hbound : ∀ n : ℕ, (n : ENNReal) * ν B ≤ ∫⁻ x, v x ∂ν := by
        intro n
        have hle : B.indicator (fun _ : Ω => (n : ENNReal)) ≤ v := by
          intro x
          by_cases hx : x ∈ B
          · simp [Set.indicator, hx, hBtop x hx]
          · simp [Set.indicator, hx]
        have hi := MeasureTheory.lintegral_mono (μ := ν) hle
        rwa [MeasureTheory.lintegral_indicator_const hB (n : ENNReal)] at hi
      rcases ENNReal.exists_nat_mul_gt (a := ν B) (b := ∫⁻ x, v x ∂ν)
          hne (ne_of_lt hv) with ⟨n, hn⟩
      exact not_lt_of_ge (hbound n) hn
    apply le_antisymm ?_ (zero_le _)
    rw [MeasureTheory.lintegral_def]
    refine iSup_le (fun g => ?_)
    refine iSup_le (fun hg => ?_)
    let B : Set Ω := {x | g x ≠ 0}
    have hBmeas : MeasurableSet B := by
      have h0 : MeasurableSet ({0} : Set ENNReal) := measurableSet_singleton 0
      exact g.measurable h0.compl
    have hBtop : ∀ x ∈ B, v x = ⊤ := by
      intro x hx
      by_contra hvt
      have hlt : v x < ⊤ := lt_top_iff_ne_top.mpr hvt
      have hg_pos : 0 < g x := lt_of_le_of_ne (zero_le _) (Ne.symm hx)
      have hw_pos : 0 < w x := lt_of_lt_of_le hg_pos (hg x)
      rw [hw_fin x hlt] at hw_pos
      exact lt_irrefl (0 : ENNReal) hw_pos
    have hBnull : ν B = 0 := h_null B hBmeas hBtop
    have hae : ∀ᵐ x ∂ν, g x = 0 := by
      rw [MeasureTheory.ae_iff]
      simpa [B] using hBnull
    have hgint : ∫⁻ x, g x ∂ν = 0 :=
      (MeasureTheory.lintegral_eq_zero_iff g.measurable).mpr hae
    have hgl : g.lintegral ν = 0 := by
      rw [← MeasureTheory.SimpleFunc.lintegral_eq_lintegral g ν]
      exact hgint
    simpa [hgl]
  have hn_tendsto : Tendsto (fun n : ℕ => ∫⁻ x, f n x ∂ν) atTop (𝓝 0) := by
    simpa [hw_zero] using hcont
  have hreal : Tendsto (fun R : ℝ => ∫⁻ x, u R x ∂ν)
      (atTop ⊓ 𝓟 {R : ℝ | 1 ≤ R}) (𝓝 0) := by
    rw [tendsto_order]
    constructor
    · intro a ha
      exact (not_lt_of_ge (zero_le a) ha).elim
    · intro a ha
      have hnat_ev : ∀ᶠ n : ℕ in atTop, ∫⁻ x, f n x ∂ν < a :=
        (tendsto_order.mp hn_tendsto).2 a ha
      rcases Filter.eventually_atTop.mp hnat_ev with ⟨N, hN⟩
      have hreal_ev : ∀ᶠ R : ℝ in atTop, ∫⁻ x, u R x ∂ν < a := by
        rw [Filter.eventually_atTop]
        refine ⟨(N : ℝ) + 1, fun R hR => ?_⟩
        have hNR : (N : ℝ) + 1 ≤ R := hR
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        have hR1 : (1 : ℝ) ≤ R := by linarith
        have hle_fun : u R ≤ f N := by
          intro x
          exact hu_anti ((N : ℝ) + 1) R (by linarith) hNR x
        have hle_int : ∫⁻ x, u R x ∂ν ≤ ∫⁻ x, f N x ∂ν :=
          MeasureTheory.lintegral_mono hle_fun
        exact lt_of_le_of_lt hle_int (hN N le_rfl)
      exact Filter.Eventually.filter_mono inf_le_left hreal_ev
  exact hreal
  /- @proof-region region.target-node.session.6201691b5cac6903 end -/

end Statlib.Imported

