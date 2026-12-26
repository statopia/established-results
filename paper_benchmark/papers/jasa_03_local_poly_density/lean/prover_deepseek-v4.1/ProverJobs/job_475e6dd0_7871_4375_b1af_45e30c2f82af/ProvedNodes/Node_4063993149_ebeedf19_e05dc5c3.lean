import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem interval_mass_extension_open_convex_ebeedf19 : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ]
    (g : ℝ → ℝ) (V : Set ℝ) (a b : ℝ)
    (hab : a < b)
    (hV_open : IsOpen V)
    (hV_conv : Set.OrdConnected V)
    (hg_cont : ContinuousOn g V)
    (hg_nonneg : ∀ y : ℝ, y ∈ V → 0 ≤ g y)
    (h_atom : ∀ y : ℝ, μ {y} = 0)
    (h_interval : ∀ c d : ℝ, c < d → Set.Icc c d ⊆ V →
      μ.real (Set.Ioc c d) = ∫ y in Set.Ioc c d, g y)
    (h_outside : μ ((Set.Ioc a b) \ V) = 0),
    μ.real (Set.Ioc a b) = ∫ y in Set.Ioc a b, (Set.indicator V g) y ∧
      IntegrableOn (Set.indicator V g) (Set.Ioc a b) volume := by
  /- @proof-region region.target-node.session.f70f335af59e334d begin -/
  intro μ _ g V a b hab hV_open hV_conv hg_cont hg_nonneg h_atom h_interval h_outside
  let S : Set ℝ := V ∩ Set.Ioo a b
  have hμS : μ.real S = μ.real (Set.Ioc a b) := by
    have hOutReal : μ.real (Set.Ioc a b \ V) = 0 := by
      simp [Measure.real, h_outside]
    have hU : μ.real (Set.Ioc a b ∩ V) = μ.real (Set.Ioc a b) := by
      have h := MeasureTheory.measureReal_diff_null (μ := μ) (s₁ := Set.Ioc a b)
        (s₂ := Set.Ioc a b \ V) hOutReal (measure_ne_top μ _)
      convert h using 2
      ext x
      simp only [Set.mem_diff, Set.mem_inter_iff]
      tauto
    have hAtom : μ.real ({b} : Set ℝ) = 0 := by
      simp [Measure.real, h_atom b]
    have hSb : μ.real (S) = μ.real (Set.Ioc a b ∩ V) := by
      have h := MeasureTheory.measureReal_diff_null (μ := μ) (s₁ := Set.Ioc a b ∩ V)
        (s₂ := ({b} : Set ℝ)) hAtom (measure_ne_top μ _)
      have hSet : (Set.Ioc a b ∩ V) \ ({b} : Set ℝ) = S := by
        ext x
        simp only [S, Set.mem_diff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨⟨hax, hxb⟩, hxV⟩, hne⟩
          exact ⟨hxV, hax, lt_of_le_of_ne hxb hne⟩
        · rintro ⟨hxV, hax, hxb⟩
          exact ⟨⟨⟨hax, le_of_lt hxb⟩, hxV⟩, ne_of_lt hxb⟩
      simpa [hSet] using h
    exact hSb.trans hU
  have hMeasureIntS : (μ.real S = ∫ y in S, g y) ∧ IntegrableOn g S volume := by
    by_cases hSne : S.Nonempty
    · have hSne' : S.Nonempty := hSne
      obtain ⟨m, hmS⟩ := hSne
      let α := sInf S
      let β := sSup S
      have hBddBelow : BddBelow S := ⟨a, fun x hx => le_of_lt hx.2.1⟩
      have hBddAbove : BddAbove S := ⟨b, fun x hx => le_of_lt hx.2.2⟩
      have hS_open : IsOpen S := hV_open.inter isOpen_Ioo
      have hS_eq : S = Set.Ioo α β := by
        ext x
        constructor
        · intro hxS
          obtain ⟨ε, hε, hball⟩ := (Metric.isOpen_iff.mp hS_open) x hxS
          have hx1 : x - ε / 2 ∈ S := hball (by
            rw [Metric.mem_ball, Real.dist_eq]
            have hsub : x - ε / 2 - x = -(ε / 2) := by ring
            rw [hsub, abs_neg, abs_of_pos (half_pos hε)]
            linarith)
          have hx2 : x + ε / 2 ∈ S := hball (by
            rw [Metric.mem_ball, Real.dist_eq]
            have hsub : x + ε / 2 - x = ε / 2 := by ring
            rw [hsub, abs_of_pos (half_pos hε)]
            linarith)
          refine ⟨?_, ?_⟩
          · dsimp [α]
            exact lt_of_le_of_lt (csInf_le hBddBelow hx1) (by linarith)
          · dsimp [β]
            exact lt_of_lt_of_le (by linarith) (le_csSup hBddAbove hx2)
        · intro hxI
          dsimp [α] at hxI
          dsimp [β] at hxI
          obtain ⟨y1, hy1S, hy1x⟩ := exists_lt_of_csInf_lt hSne' hxI.1
          obtain ⟨y2, hy2S, hxy2⟩ := exists_lt_of_lt_csSup hSne' hxI.2
          have hxV : x ∈ V :=
            hV_conv.out hy1S.1 hy2S.1 ⟨le_of_lt hy1x, le_of_lt hxy2⟩
          exact ⟨hxV, lt_trans hy1S.2.1 hy1x, lt_trans hxy2 hy2S.2.2⟩
      have hmI : m ∈ Set.Ioo α β := by simpa [hS_eq] using hmS
      have hαm : α < m := hmI.1
      have hmβ : m < β := hmI.2
      have hmnα_pos : 0 < m - α := sub_pos.mpr hαm
      have hβmm_pos : 0 < β - m := sub_pos.mpr hmβ
      have hden_pos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 2 := by
        intro n
        positivity
      have hden_gt_one : ∀ n : ℕ, (1 : ℝ) < (n : ℝ) + 2 := by
        intro n
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      let c : ℕ → ℝ := fun n => α + (m - α) / ((n : ℝ) + 2)
      let d : ℕ → ℝ := fun n => β - (β - m) / ((n : ℝ) + 2)
      have hc_bounds : ∀ n, α < c n ∧ c n < m := by
        intro n
        have hp := hden_pos n
        have hgt := hden_gt_one n
        have hdivpos : 0 < (m - α) / ((n : ℝ) + 2) := div_pos hmnα_pos hp
        have hdivlt : (m - α) / ((n : ℝ) + 2) < m - α := by
          rw [div_lt_iff₀ hp]
          nlinarith
        constructor <;> dsimp [c] <;> linarith
      have hd_bounds : ∀ n, m < d n ∧ d n < β := by
        intro n
        have hp := hden_pos n
        have hgt := hden_gt_one n
        have hdivpos : 0 < (β - m) / ((n : ℝ) + 2) := div_pos hβmm_pos hp
        have hdivlt : (β - m) / ((n : ℝ) + 2) < β - m := by
          rw [div_lt_iff₀ hp]
          nlinarith
        constructor <;> dsimp [d] <;> linarith
      have hcd : ∀ n, c n < d n := fun n =>
        lt_trans (hc_bounds n).2 (hd_bounds n).1
      have hc_mem : ∀ n, c n ∈ S := by
        intro n
        rw [hS_eq]
        exact ⟨(hc_bounds n).1, lt_trans (hc_bounds n).2 hmβ⟩
      have hd_mem : ∀ n, d n ∈ S := by
        intro n
        rw [hS_eq]
        exact ⟨lt_trans hαm (hd_bounds n).1, (hd_bounds n).2⟩
      have hc_anti : Antitone c := by
        apply antitone_nat_of_succ_le
        intro n
        have hp := hden_pos n
        have hle_nat : n + 2 ≤ n + 1 + 2 := by omega
        have hle : (n : ℝ) + 2 ≤ (((n + 1 : ℕ)) : ℝ) + 2 := by
          have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
        have hdiv := div_le_div_of_nonneg_left (le_of_lt hmnα_pos) hp hle
        dsimp [c]
        linarith
      have hd_mono : Monotone d := by
        apply monotone_nat_of_le_succ
        intro n
        have hp := hden_pos n
        have hle_nat : n + 2 ≤ n + 1 + 2 := by omega
        have hle : (n : ℝ) + 2 ≤ (((n + 1 : ℕ)) : ℝ) + 2 := by
          have hcast : (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          linarith
        have hdiv := div_le_div_of_nonneg_left (le_of_lt hβmm_pos) hp hle
        dsimp [d]
        linarith
      let K : ℕ → Set ℝ := fun n => Set.Ioc (c n) (d n)
      have hK_mono : Monotone K := by
        intro n k hnk x hx
        exact ⟨lt_of_le_of_lt (hc_anti hnk) hx.1, le_trans hx.2 (hd_mono hnk)⟩
      have hK_subset : ∀ n, K n ⊆ S := by
        intro n x hx
        rw [hS_eq]
        exact ⟨lt_trans (hc_bounds n).1 hx.1, lt_of_le_of_lt hx.2 (hd_bounds n).2⟩
      have hUnion : (⋃ n, K n) = S := by
        ext x
        constructor
        · intro hx
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
          exact hK_subset n hxn
        · intro hxS
          rw [hS_eq] at hxS
          rcases le_total x m with hxm | hmx
          · have hδ : 0 < x - α := sub_pos.mpr hxS.1
            obtain ⟨n, hn⟩ := exists_nat_gt ((m - α) / (x - α))
            have hden_gt : (m - α) / (x - α) < (n : ℝ) + 2 := by
              have : (n : ℝ) < (n : ℝ) + 2 := by norm_num
              linarith
            have hdiv : (m - α) / ((n : ℝ) + 2) < x - α := by
              rw [div_lt_iff₀ (hden_pos n)]
              have hmul := mul_lt_mul_of_pos_right hden_gt hδ
              have hleft : ((m - α) / (x - α)) * (x - α) = m - α := by
                field_simp [ne_of_gt hδ]
              rw [hleft] at hmul
              simpa [mul_comm] using hmul
            refine Set.mem_iUnion.mpr ⟨n, ?_⟩
            have hcn : c n < x := by dsimp [c]; linarith
            have hxd : x ≤ d n := le_of_lt (lt_of_le_of_lt hxm (hd_bounds n).1)
            exact ⟨hcn, hxd⟩
          · have hδ : 0 < β - x := sub_pos.mpr hxS.2
            obtain ⟨n, hn⟩ := exists_nat_gt ((β - m) / (β - x))
            have hden_gt : (β - m) / (β - x) < (n : ℝ) + 2 := by
              have : (n : ℝ) < (n : ℝ) + 2 := by norm_num
              linarith
            have hdiv : (β - m) / ((n : ℝ) + 2) < β - x := by
              rw [div_lt_iff₀ (hden_pos n)]
              have hmul := mul_lt_mul_of_pos_right hden_gt hδ
              have hleft : ((β - m) / (β - x)) * (β - x) = β - m := by
                field_simp [ne_of_gt hδ]
              rw [hleft] at hmul
              simpa [mul_comm] using hmul
            refine Set.mem_iUnion.mpr ⟨n, ?_⟩
            have hcx : c n < x := lt_of_lt_of_le (hc_bounds n).2 hmx
            have hxd : x ≤ d n := by dsimp [d]; linarith
            exact ⟨hcx, hxd⟩
      have hμUnion : μ S = ⨆ n, μ (K n) := by
        rw [← hUnion]
        exact hK_mono.measure_iUnion
      have hK_integrable : ∀ n, IntegrableOn g (K n) volume := by
        intro n
        have hIccV : Set.Icc (c n) (d n) ⊆ V :=
          hV_conv.out (hc_mem n).1 (hd_mem n).1
        have hIccInt : IntegrableOn g (Set.Icc (c n) (d n)) volume :=
          (hg_cont.mono hIccV).integrableOn_compact isCompact_Icc
        exact hIccInt.mono_set Set.Ioc_subset_Icc_self
      have hS_meas : MeasurableSet S := hS_open.measurableSet
      have hg_cont_S : ContinuousOn g S := hg_cont.mono (fun x hx => hx.1)
      have hAE_gS : AEStronglyMeasurable g (volume.restrict S) :=
        hg_cont_S.aestronglyMeasurable hS_meas
      let φ : ℝ → ENNReal := fun y => ENNReal.ofReal (g y)
      have hAEM : ∀ n, AEMeasurable ((K n).indicator φ) (volume.restrict S) := by
        intro n
        have hK_meas : MeasurableSet (K n) := measurableSet_Ioc
        have h1 : AEStronglyMeasurable ((K n).indicator g) (volume.restrict S) :=
          hAE_gS.indicator hK_meas
        have h2 : AEMeasurable (ENNReal.ofReal ∘ ((K n).indicator g))
            (volume.restrict S) :=
          ENNReal.measurable_ofReal.comp_aemeasurable h1.aemeasurable
        have hfun : (ENNReal.ofReal ∘ ((K n).indicator g)) =
            (K n).indicator φ := by
          funext x
          by_cases hx : x ∈ K n <;> simp [φ, Set.indicator, hx]
        rwa [hfun] at h2
      have hsup_apply : ∀ x ∈ S, (⨆ n, (K n).indicator φ x) = φ x := by
        intro x hxS
        have hxUnion : x ∈ ⋃ n, K n := by
          rw [hUnion]
          exact hxS
        obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxUnion
        apply le_antisymm
        · apply iSup_le
          intro k
          by_cases hxk : x ∈ K k
          · simp [Set.indicator, hxk]
          · simp [Set.indicator, hxk]
        · have hfn : (K n).indicator φ x = φ x := by simp [Set.indicator, hxn]
          rw [← hfn]
          exact le_iSup (fun k => (K k).indicator φ x) n
      have h_aeS : ∀ᵐ x ∂(volume.restrict S), x ∈ S := ae_restrict_mem hS_meas
      have hsup_eq_ae :
          (fun x => ⨆ n, (K n).indicator φ x) =ᶠ[ae (volume.restrict S)] φ := by
        filter_upwards [h_aeS] with x hxS
        exact hsup_apply x hxS
      have hLHS_eq :
          ∫⁻ x, (⨆ n, (K n).indicator φ x) ∂(volume.restrict S) =
            ∫⁻ x, φ x ∂(volume.restrict S) :=
        lintegral_congr_ae hsup_eq_ae
      have hmono_ae : ∀ᵐ x ∂(volume.restrict S),
          Monotone fun n => (K n).indicator φ x := by
        filter_upwards with x
        intro n k hnk
        by_cases hxn : x ∈ K n
        · have hxk : x ∈ K k := hK_mono hnk hxn
          simp [Set.indicator, hxn, hxk]
        · simp [Set.indicator, hxn]
      have hlin :
          ∫⁻ x, φ x ∂(volume.restrict S) =
            ⨆ n, ∫⁻ x, (K n).indicator φ x ∂(volume.restrict S) := by
        rw [← hLHS_eq]
        exact MeasureTheory.lintegral_iSup' hAEM hmono_ae
      have hstage : ∀ n,
          ∫⁻ x, (K n).indicator φ x ∂(volume.restrict S) = μ (K n) := by
        intro n
        have hK_meas : MeasurableSet (K n) := measurableSet_Ioc
        have hK_subV : K n ⊆ V := fun x hx => (hK_subset n hx).1
        have hIccV : Set.Icc (c n) (d n) ⊆ V :=
          hV_conv.out (hc_mem n).1 (hd_mem n).1
        have hIntK := h_interval (c n) (d n) (hcd n) hIccV
        have h_nonneg_K : 0 ≤ᶠ[ae (volume.restrict (K n))] g := by
          filter_upwards [ae_restrict_mem hK_meas] with x hx
          exact hg_nonneg x (hK_subV hx)
        have hAE_K : AEStronglyMeasurable g (volume.restrict (K n)) :=
          (hg_cont.mono hK_subV).aestronglyMeasurable hK_meas
        have hIntLin : ∫ x in K n, g x =
            (∫⁻ x in K n, φ x ∂volume).toReal :=
          MeasureTheory.integral_eq_lintegral_of_nonneg_ae h_nonneg_K hAE_K
        have hLtTop : ∫⁻ x in K n, φ x ∂volume < ⊤ :=
          (hK_integrable n).setLIntegral_lt_top
        have htoReal : (∫⁻ x in K n, φ x ∂volume).toReal = (μ (K n)).toReal := by
          calc
            (∫⁻ x in K n, φ x ∂volume).toReal = ∫ x in K n, g x := hIntLin.symm
            _ = μ.real (K n) := hIntK.symm
            _ = (μ (K n)).toReal := by simp [Measure.real]
        have hvolEq : ∫⁻ x in K n, φ x ∂volume = μ (K n) := by
          calc
            ∫⁻ x in K n, φ x ∂volume =
                ENNReal.ofReal (∫⁻ x in K n, φ x ∂volume).toReal :=
              (ENNReal.ofReal_toReal hLtTop.ne).symm
            _ = ENNReal.ofReal (μ (K n)).toReal := by rw [htoReal]
            _ = μ (K n) := ENNReal.ofReal_toReal (measure_ne_top μ _)
        have hrestrict : (volume.restrict S).restrict (K n) = volume.restrict (K n) := by
          rw [MeasureTheory.Measure.restrict_restrict (μ := volume) (t := S) hK_meas]
          congr 1
          exact Set.inter_eq_left.mpr (hK_subset n)
        calc
          ∫⁻ x, (K n).indicator φ x ∂(volume.restrict S)
              = ∫⁻ x in K n, φ x ∂(volume.restrict S) := by
                rw [MeasureTheory.lintegral_indicator hK_meas]
          _ = ∫⁻ x in K n, φ x ∂volume := by rw [hrestrict]
          _ = μ (K n) := hvolEq
      have hlin_mu : ∫⁻ x, φ x ∂(volume.restrict S) = μ S := by
        rw [hlin]
        calc
          (⨆ n, ∫⁻ x, (K n).indicator φ x ∂(volume.restrict S)) =
              ⨆ n, μ (K n) := by
            exact iSup_congr hstage
          _ = μ S := hμUnion.symm
      have hIntegrandLin :
          ∫⁻ y in S, φ y ∂volume = ∫⁻ y, φ y ∂(volume.restrict S) := rfl
      have h_nonneg_aeS : 0 ≤ᶠ[ae (volume.restrict S)] g := by
        filter_upwards [h_aeS] with x hx
        exact hg_nonneg x hx.1
      have hIntS_real : ∫ y in S, g y =
          (∫⁻ y in S, φ y ∂volume).toReal :=
        MeasureTheory.integral_eq_lintegral_of_nonneg_ae h_nonneg_aeS hAE_gS
      have hval : ∫ y in S, g y = μ.real S := by
        calc
          ∫ y in S, g y = (∫⁻ y in S, φ y ∂volume).toReal := hIntS_real
          _ = (∫⁻ y, φ y ∂(volume.restrict S)).toReal := by rw [hIntegrandLin]
          _ = (μ S).toReal := by rw [hlin_mu]
          _ = μ.real S := by simp [Measure.real]
      have hInt_gS : Integrable g (volume.restrict S) :=
        (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable hAE_gS h_nonneg_aeS).mp (by
          rw [hlin_mu]
          exact measure_ne_top μ S)
      exact ⟨hval.symm, by simpa [IntegrableOn] using hInt_gS⟩
    · have hS_empty : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
      constructor
      · simp [hS_empty]
      · simp [hS_empty, IntegrableOn]
  have hS_open_outer : IsOpen S := hV_open.inter isOpen_Ioo
  have hS_meas_outer : MeasurableSet S := hS_open_outer.measurableSet
  have hIoc_meas : MeasurableSet (Set.Ioc a b) := measurableSet_Ioc
  have hEqOff : ∀ x, x ≠ b →
      S.indicator g x = (Set.Ioc a b).indicator (Set.indicator V g) x := by
    intro x hxb
    by_cases hxS : x ∈ S
    · have hxV : x ∈ V := hxS.1
      have hxab : x ∈ Set.Ioo a b := hxS.2
      have hxI : x ∈ Set.Ioc a b := ⟨hxab.1, le_of_lt hxab.2⟩
      simp [Set.indicator, hxS, hxV, hxI]
    · have hL : S.indicator g x = 0 := by simp [Set.indicator, hxS]
      rw [hL]
      by_cases hxI : x ∈ Set.Ioc a b
      · have hnotV : x ∉ V := by
          intro hxV
          have hxb_lt : x < b := lt_of_le_of_ne hxI.2 hxb
          exact hxS ⟨hxV, hxI.1, hxb_lt⟩
        simp [Set.indicator, hxI, hnotV]
      · simp [Set.indicator, hxI]
  have h_ae_eq :
      (S.indicator g) =ᶠ[ae volume]
        ((Set.Ioc a b).indicator (Set.indicator V g)) := by
    change ∀ᵐ x ∂volume,
      S.indicator g x = (Set.Ioc a b).indicator (Set.indicator V g) x
    rw [MeasureTheory.ae_iff]
    apply measure_mono_null ?_ (Real.volume_singleton (a := b))
    intro x hx
    by_contra hxb
    exact hx (hEqOff x hxb)
  have hIntS : ∫ y in S, g y = ∫ y in Set.Ioc a b, (Set.indicator V g) y := by
    calc
      ∫ y in S, g y = ∫ y, S.indicator g y :=
        (MeasureTheory.integral_indicator hS_meas_outer).symm
      _ = ∫ y, (Set.Ioc a b).indicator (Set.indicator V g) y :=
        integral_congr_ae h_ae_eq
      _ = ∫ y in Set.Ioc a b, (Set.indicator V g) y :=
        MeasureTheory.integral_indicator hIoc_meas
  have hIntegrableS : IntegrableOn g S volume := hMeasureIntS.2
  have hTargetIntegrable : IntegrableOn (Set.indicator V g) (Set.Ioc a b) volume := by
    have h1 : IntegrableOn (S.indicator g) (Set.Ioc a b) volume :=
      (hIntegrableS.integrable_indicator hS_meas_outer).integrableOn
    have h_ae_r1 : (S.indicator g) =ᶠ[ae (volume.restrict (Set.Ioc a b))]
        ((Set.Ioc a b).indicator (Set.indicator V g)) := h_ae_eq.restrict
    have h_ae_r2 : ((Set.Ioc a b).indicator (Set.indicator V g)) =ᶠ[ae (volume.restrict (Set.Ioc a b))] (Set.indicator V g) := by
      filter_upwards [ae_restrict_mem hIoc_meas] with x hx
      simp [Set.indicator, hx]
    exact h1.congr_fun_ae (h_ae_r1.trans h_ae_r2)
  constructor
  · exact hμS.symm.trans (hMeasureIntS.1.trans hIntS)
  · exact hTargetIntegrable
  /- @proof-region region.target-node.session.f70f335af59e334d end -/

end Statlib.Imported

