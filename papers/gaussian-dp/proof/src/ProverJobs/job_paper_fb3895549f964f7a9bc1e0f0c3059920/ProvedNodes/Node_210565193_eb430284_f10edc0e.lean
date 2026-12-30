import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem threshold_conjugate_equality_eb430284 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (hP : IsProbabilityMeasure P)
    (L : Ω → ℝ≥0∞)
    (hL : Measurable L)
    (hL_top : P {ω | L ω = ⊤} = 0)
    (hL_int : ∫⁻ ω, L ω ∂P < ⊤),
    ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      ∃ φ : Ω → ℝ,
        Measurable φ ∧
        (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧
        (∫ ω, φ ω ∂(P.withDensity L)) ≥
          sInf { y : ℝ | ∃ s : ℝ, 0 ≤ s ∧
            y = (∫⁻ ω, max (L ω - ENNReal.ofReal s) 0 ∂P).toReal + s * α } := by
  /- @proof-region region.target-node.session.c78a21fd55646240 begin -/
  classical
  intro Ω _ P hP L hL hL_top hL_int α hα
  haveI : IsProbabilityMeasure P := hP
  by_cases hα0 : α = 0
  · subst α
    refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
    · intro ω; exact ⟨le_rfl, zero_le_one⟩
    · simp
    · let f : Ω → ℝ := fun ω => (L ω).toReal
      have hL_ne_top_ae : ∀ᵐ ω ∂P, L ω ≠ ⊤ := by
        rw [MeasureTheory.ae_iff]
        simpa using hL_top
      have hf_meas : Measurable f := hL.ennreal_toReal
      have hf_int : Integrable f P := by
        rw [MeasureTheory.integrable_toReal_iff hL.aemeasurable hL_ne_top_ae]
        exact ne_of_lt hL_int
      have hF_eq0 : ∀ r : ℝ, 0 ≤ r →
          (∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P).toReal =
            ∫ ω, max (f ω - r) 0 ∂P := by
        intro r hr
        let gr : Ω → ℝ := fun ω => max (f ω - r) 0
        have hgr_meas : Measurable gr :=
          (hf_meas.sub_const r).max measurable_const
        have hgr_nonneg : ∀ ω, 0 ≤ gr ω := fun ω => le_max_right _ _
        have hgr_int : Integrable gr P := by
          refine MeasureTheory.Integrable.mono' hf_int hgr_meas.aestronglyMeasurable ?_
          filter_upwards with ω
          rw [Real.norm_eq_abs, abs_of_nonneg (hgr_nonneg ω)]
          dsimp only [gr]
          apply max_le
          · linarith
          · dsimp only [f]
            exact ENNReal.toReal_nonneg
        have hAE : (fun ω => max (L ω - ENNReal.ofReal r) 0) =ᵐ[P]
            (fun ω => ENNReal.ofReal (gr ω)) := by
          filter_upwards [hL_ne_top_ae] with ω hω
          dsimp only [gr, f]
          rw [ENNReal.ofReal_max]
          have hsub := ENNReal.ofReal_sub (L ω).toReal hr
          rw [hsub, ENNReal.ofReal_toReal hω, ENNReal.ofReal_zero]
        have hlint : ∫⁻ ω, ENNReal.ofReal (gr ω) ∂P =
            ∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P :=
          (MeasureTheory.lintegral_congr_ae hAE).symm
        have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgr_int
          (Filter.Eventually.of_forall hgr_nonneg)
        have hmain : ENNReal.ofReal (∫ ω, gr ω ∂P) =
            ∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P := hof.trans hlint
        have hint_nonneg : 0 ≤ ∫ ω, gr ω ∂P :=
          integral_nonneg fun ω => hgr_nonneg ω
        calc
          (∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P).toReal
              = (ENNReal.ofReal (∫ ω, gr ω ∂P)).toReal := by rw [← hmain]
          _ = ∫ ω, gr ω ∂P := ENNReal.toReal_ofReal hint_nonneg
      let Fseq : ℕ → Ω → ℝ := fun n ω => max (f ω - (n : ℝ)) 0
      have hFseq_meas : ∀ n, Measurable (Fseq n) :=
        fun n => (hf_meas.sub_const (n : ℝ)).max measurable_const
      have hFseq_bound : ∀ n, ∀ᵐ ω ∂P, ‖Fseq n ω‖ ≤ f ω := by
        intro n
        filter_upwards with ω
        have hf_nonneg : 0 ≤ f ω := ENNReal.toReal_nonneg
        have hFn_nonneg : 0 ≤ Fseq n ω := le_max_right _ _
        rw [Real.norm_eq_abs, abs_of_nonneg hFn_nonneg]
        dsimp only [Fseq]
        apply max_le
        · have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          linarith
        · exact ENNReal.toReal_nonneg
      have hFseq_tendsto : ∀ᵐ ω ∂P,
          Tendsto (fun n : ℕ => Fseq n ω) atTop (nhds 0) := by
        filter_upwards with ω
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_gt (f ω)
        refine ⟨N, ?_⟩
        intro n hn
        have hnr : f ω ≤ (n : ℝ) := by
          have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        have hzero : Fseq n ω = 0 := by
          dsimp only [Fseq]
          apply le_antisymm
          · apply max_le
            · linarith
            · exact le_rfl
          · exact le_max_right _ _
        rw [hzero]
        simpa using hε
      have hdc := MeasureTheory.tendsto_integral_of_dominated_convergence
        (μ := P) (F := Fseq) (f := fun _ : Ω => (0 : ℝ)) (bound := f)
        (fun n => (hFseq_meas n).aestronglyMeasurable)
        hf_int hFseq_bound hFseq_tendsto
      have hdc0 : Tendsto (fun n : ℕ => ∫ ω, Fseq n ω ∂P) atTop (nhds 0) := by
        simpa using hdc
      have hy_eq : ∀ n : ℕ,
          (∫⁻ ω, max (L ω - ENNReal.ofReal (n : ℝ)) 0 ∂P).toReal =
            ∫ ω, Fseq n ω ∂P := by
        intro n
        simpa [Fseq] using hF_eq0 (n : ℝ) (Nat.cast_nonneg n)
      have hy_fun : (fun n : ℕ =>
            (∫⁻ ω, max (L ω - ENNReal.ofReal (n : ℝ)) 0 ∂P).toReal) =
          (fun n : ℕ => ∫ ω, Fseq n ω ∂P) := funext hy_eq
      have hy_tendsto : Tendsto (fun n : ℕ =>
            (∫⁻ ω, max (L ω - ENNReal.ofReal (n : ℝ)) 0 ∂P).toReal)
          atTop (nhds 0) := by
        rw [hy_fun]
        exact hdc0
      let S0 : Set ℝ := {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧
        y = (∫⁻ ω, max (L ω - ENNReal.ofReal s) 0 ∂P).toReal + s * 0}
      have hS0_bdd : BddBelow S0 := by
        refine ⟨0, ?_⟩
        rintro y ⟨s, hs, rfl⟩
        simp only [mul_zero, add_zero]
        exact ENNReal.toReal_nonneg
      have hmem_n : ∀ n : ℕ,
          (∫⁻ ω, max (L ω - ENNReal.ofReal (n : ℝ)) 0 ∂P).toReal ∈ S0 := by
        intro n
        refine ⟨(n : ℝ), Nat.cast_nonneg n, ?_⟩
        simp
      have hinf_le : sInf S0 ≤ 0 := by
        refine ge_of_tendsto' hy_tendsto ?_
        intro n
        exact csInf_le hS0_bdd (hmem_n n)
      simpa [S0] using hinf_le
  · have hαpos : 0 < α := lt_of_le_of_ne hα.1 (Ne.symm hα0)
    let T : Set ℝ := {s : ℝ | 0 ≤ s ∧ P {ω | ENNReal.ofReal s < L ω} ≤ ENNReal.ofReal α}
    have hT_nonempty : T.Nonempty := by
      let tail : ℕ → Set Ω := fun n => {ω | (n : ℝ≥0∞) < L ω}
      have hmeas_tail : ∀ n, NullMeasurableSet (tail n) P :=
        fun _ => (hL measurableSet_Ioi).nullMeasurableSet
      have hanti : Antitone tail := by
        intro m n hmn ω h
        dsimp only [tail, Set.mem_setOf_eq] at h ⊢
        exact lt_of_le_of_lt (Nat.cast_le.mpr hmn) h
      have hInter : (⋂ n, tail n) = {ω | L ω = ⊤} := by
        ext ω
        constructor
        · intro hω
          have hmem : ∀ n : ℕ, (n : ℝ≥0∞) < L ω := by
            simpa [Set.mem_iInter, tail] using hω
          by_contra hne
          obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (r := L ω) hne
          exact (lt_asymm (hmem n) hn)
        · intro hω
          have hLtop : L ω = ⊤ := by simpa using hω
          rw [Set.mem_iInter]
          intro n
          change (n : ℝ≥0∞) < L ω
          rw [hLtop]
          simp
      have hlim := MeasureTheory.tendsto_measure_iInter_atTop hmeas_tail hanti
        ⟨0, measure_ne_top P _⟩
      have hlim0 : Tendsto (fun n => P (tail n)) atTop (nhds (0 : ℝ≥0∞)) := by
        simpa [hInter, hL_top] using hlim
      have hneigh : Set.Iio (ENNReal.ofReal α) ∈ nhds (0 : ℝ≥0∞) :=
        Iio_mem_nhds (by simpa using ENNReal.ofReal_pos.mpr hαpos)
      have hev := hlim0.eventually hneigh
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N, hN⟩ := hev
      refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
      have hNlt : P (tail N) < ENNReal.ofReal α := hN N le_rfl
      dsimp only [tail] at hNlt
      rw [← ENNReal.ofReal_natCast N] at hNlt
      exact le_of_lt hNlt
    have hT_bdd_below : BddBelow T := ⟨0, fun s hs => hs.1⟩
    let sstar : ℝ := sInf T
    have hsstar_nonneg : 0 ≤ sstar :=
      le_csInf hT_nonempty (fun s hs => hs.1)
    have htail_upper : P {ω | ENNReal.ofReal sstar < L ω} ≤ ENNReal.ofReal α := by
      let u : ℕ → Set Ω := fun n =>
        {ω | ENNReal.ofReal (sstar + 1 / ((n : ℝ) + 1)) < L ω}
      have hmono : Monotone u := by
        intro m n hmn ω h
        dsimp only [u, Set.mem_setOf_eq] at h ⊢
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have hmnr : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        have hδ : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
          one_div_le_one_div_of_le hm (by linarith)
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) h
      have hle_n : ∀ n, P (u n) ≤ ENNReal.ofReal α := by
        intro n
        have hslt : sstar < sstar + 1 / ((n : ℝ) + 1) := by
          have : 0 < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        obtain ⟨t, htT, htlt⟩ :=
          exists_lt_of_csInf_lt hT_nonempty hslt
        have hsub : u n ⊆ {ω | ENNReal.ofReal t < L ω} := by
          intro ω hω
          dsimp only [u, Set.mem_setOf_eq] at hω
          exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htlt.le) hω
        exact le_trans (measure_mono hsub) htT.2
      have hUnion : (⋃ n, u n) = {ω | ENNReal.ofReal sstar < L ω} := by
        ext ω
        constructor
        · intro hω
          rw [Set.mem_iUnion] at hω
          obtain ⟨n, hn⟩ := hω
          dsimp only [u, Set.mem_setOf_eq] at hn
          have hδpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
          exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hn
        · intro hω
          rw [Set.mem_iUnion]
          dsimp only [Set.mem_setOf_eq] at hω
          by_cases htop : L ω = ⊤
          · refine ⟨0, ?_⟩
            dsimp only [u, Set.mem_setOf_eq]
            rw [htop]
            exact ENNReal.ofReal_lt_top
          · have hε : 0 < (L ω).toReal - sstar := by
              have hlt := (ENNReal.ofReal_lt_iff_lt_toReal hsstar_nonneg htop).mp hω
              linarith
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
            refine ⟨n, ?_⟩
            dsimp only [u, Set.mem_setOf_eq]
            rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) htop]
            linarith
      have hlim := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) hmono
      have hlim' : Tendsto (fun n => P (u n)) atTop
          (nhds (P {ω | ENNReal.ofReal sstar < L ω})) := by
        simpa [hUnion] using hlim
      exact le_of_tendsto' hlim' hle_n
    have htail_lower : ENNReal.ofReal α ≤ P {ω | ENNReal.ofReal sstar ≤ L ω} := by
      by_cases hs0 : sstar = 0
      · rw [hs0]
        have hαE : ENNReal.ofReal α ≤ ENNReal.ofReal (1 : ℝ) :=
          ENNReal.ofReal_le_ofReal hα.2
        simpa using hαE
      · have hsstar_pos : 0 < sstar := lt_of_le_of_ne hsstar_nonneg (Ne.symm hs0)
        let t : ℕ → ℝ := fun n => sstar - sstar / ((n : ℝ) + 1)
        let v : ℕ → Set Ω := fun n => {ω | ENNReal.ofReal (t n) < L ω}
        have ht_nonneg : ∀ n, 0 ≤ t n := by
          intro n
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hden : (1 : ℝ) ≤ (n : ℝ) + 1 := by
            have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            linarith
          have hone : 1 / ((n : ℝ) + 1) ≤ 1 := by
            rw [div_le_one hpos]
            exact hden
          have hmul := mul_le_mul_of_nonneg_left hone hsstar_nonneg
          have hdiv : sstar / ((n : ℝ) + 1) ≤ sstar := by
            rw [div_eq_mul_one_div]
            simpa only [mul_one] using hmul
          dsimp only [t]
          linarith
        have ht_lt : ∀ n, t n < sstar := by
          intro n
          have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hdivpos : 0 < sstar / ((n : ℝ) + 1) := div_pos hsstar_pos hpos
          dsimp only [t]
          linarith
        have hgt : ∀ n, ENNReal.ofReal α < P (v n) := by
          intro n
          have hnot : ¬ t n ∈ T := by
            intro hmem
            have hle : sstar ≤ t n := by
              simpa [sstar] using csInf_le hT_bdd_below hmem
            linarith [ht_lt n]
          have hnot_le : ¬ P (v n) ≤ ENNReal.ofReal α := by
            intro hle
            exact hnot ⟨ht_nonneg n, hle⟩
          exact lt_of_not_ge hnot_le
        have hanti : Antitone v := by
          intro m n hmn ω h
          dsimp only [v, Set.mem_setOf_eq] at h ⊢
          have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hmnr : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
          have hδ : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le hm (by linarith)
          have hdiv : sstar * (1 / ((n : ℝ) + 1)) ≤
              sstar * (1 / ((m : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hδ hsstar_nonneg
          have hdiv' : sstar / ((n : ℝ) + 1) ≤ sstar / ((m : ℝ) + 1) := by
            calc
              sstar / ((n : ℝ) + 1) = sstar * (1 / ((n : ℝ) + 1)) := by
                rw [div_eq_mul_one_div]
              _ ≤ sstar * (1 / ((m : ℝ) + 1)) := hdiv
              _ = sstar / ((m : ℝ) + 1) :=
                (div_eq_mul_one_div sstar ((m : ℝ) + 1)).symm
          have htm_le : t m ≤ t n := by
            dsimp only [t]
            exact sub_le_sub_left hdiv' sstar
          exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal htm_le) h
        have hInter : (⋂ n, v n) = {ω | ENNReal.ofReal sstar ≤ L ω} := by
          ext ω
          constructor
          · intro hω
            have hmem : ∀ n, ENNReal.ofReal (t n) < L ω := by
              simpa [Set.mem_iInter, v] using hω
            by_contra hnotle
            have hltL : L ω < ENNReal.ofReal sstar := lt_of_not_ge hnotle
            have hne_top : L ω ≠ ⊤ := by
              intro htop
              rw [htop] at hltL
              exact (not_lt_of_ge ENNReal.ofReal_lt_top.le) hltL
            have hreal_lt : (L ω).toReal < sstar := by
              have h1 : ENNReal.ofReal (L ω).toReal < ENNReal.ofReal sstar := by
                rwa [ENNReal.ofReal_toReal hne_top]
              exact (ENNReal.ofReal_lt_ofReal_iff hsstar_pos).mp h1
            have hε : 0 < sstar - (L ω).toReal := by linarith
            have hεdiv : 0 < (sstar - (L ω).toReal) / sstar :=
              div_pos hε hsstar_pos
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt hεdiv
            have hquot : sstar / ((N : ℝ) + 1) < sstar - (L ω).toReal := by
              have h1 := mul_lt_mul_of_pos_left hN hsstar_pos
              have h2 : sstar * ((sstar - (L ω).toReal) / sstar) =
                  sstar - (L ω).toReal := by
                field_simp [hsstar_pos.ne']
              rw [h2] at h1
              rw [div_eq_mul_one_div]
              exact h1
            have ht_gt : (L ω).toReal < t N := by
              dsimp only [t]
              linarith
            have ht_pos : 0 < t N := lt_of_le_of_lt ENNReal.toReal_nonneg ht_gt
            have hgtL : L ω < ENNReal.ofReal (t N) := by
              rw [← ENNReal.ofReal_toReal hne_top]
              exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr ht_gt
            exact (lt_asymm (hmem N) hgtL)
          · intro hω
            rw [Set.mem_iInter]
            intro n
            dsimp only [v, Set.mem_setOf_eq]
            have hmem : ENNReal.ofReal sstar ≤ L ω := by simpa using hω
            exact lt_of_lt_of_le
              ((ENNReal.ofReal_lt_ofReal_iff hsstar_pos).mpr (ht_lt n)) hmem
        have hlim := MeasureTheory.tendsto_measure_iInter_atTop (μ := P)
          (fun n => (hL measurableSet_Ioi).nullMeasurableSet) hanti
          ⟨0, measure_ne_top P _⟩
        have hlim' := hlim
        change Tendsto (fun n => P (v n)) atTop (nhds (P (⋂ n, v n))) at hlim'
        rw [hInter] at hlim'
        exact ge_of_tendsto' hlim' (fun n => le_of_lt (hgt n))
    let A : Set Ω := {ω | ENNReal.ofReal sstar < L ω}
    let Z : Set Ω := {ω | L ω = ENNReal.ofReal sstar}
    let a : ℝ := (P A).toReal
    let q : ℝ := (P Z).toReal
    have hA_meas : MeasurableSet A := hL measurableSet_Ioi
    have hZ_meas : MeasurableSet Z := hL (measurableSet_singleton _)
    have ha_le : a ≤ α := by
      dsimp only [a]
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top htail_upper
      simpa [ENNReal.toReal_ofReal hα.1] using h1
    have hq_ge : α - a ≤ q := by
      have hB_eq : {ω | ENNReal.ofReal sstar ≤ L ω} = A ∪ Z := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_union, A, Z]
        constructor
        · intro h
          rcases lt_or_eq_of_le h with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr heq.symm
        · rintro (h | h)
          · exact le_of_lt h
          · exact le_of_eq h.symm
      have hdisj : Disjoint A Z := by
        rw [Set.disjoint_left]
        intro ω hωA hωZ
        have hlt : ENNReal.ofReal sstar < L ω := hωA
        have heq : L ω = ENNReal.ofReal sstar := hωZ
        exact (ne_of_gt hlt) heq
      have hPB : P {ω | ENNReal.ofReal sstar ≤ L ω} = P A + P Z := by
        rw [hB_eq, measure_union hdisj hZ_meas]
      have hαE : ENNReal.ofReal α ≤ P A + P Z := by
        simpa [hPB] using htail_lower
      have hsum_ne_top : P A + P Z ≠ ⊤ := by
        rw [← hPB]
        exact measure_ne_top P _
      have hreal : α ≤ (P A + P Z).toReal := by
        have h1 := ENNReal.toReal_mono hsum_ne_top hαE
        simpa [ENNReal.toReal_ofReal hα.1] using h1
      rw [ENNReal.toReal_add (measure_ne_top P A) (measure_ne_top P Z)] at hreal
      change α ≤ a + q at hreal
      linarith
    let c : ℝ := if q = 0 then 0 else (α - a) / q
    have hc_bounds : 0 ≤ c ∧ c ≤ 1 := by
      have hq_nonneg : 0 ≤ q := ENNReal.toReal_nonneg
      dsimp only [c]
      split_ifs with hq0
      · norm_num
      · have hq_pos : 0 < q := lt_of_le_of_ne hq_nonneg (Ne.symm hq0)
        refine ⟨div_nonneg (sub_nonneg.mpr ha_le) hq_pos.le, ?_⟩
        rw [div_le_one hq_pos]
        exact hq_ge
    let φ : Ω → ℝ := fun ω =>
      if ENNReal.ofReal sstar < L ω then 1
      else if L ω = ENNReal.ofReal sstar then c else 0
    have hφ_meas : Measurable φ := by
      dsimp only [φ]
      refine Measurable.ite hA_meas measurable_const ?_
      exact Measurable.ite hZ_meas measurable_const measurable_const
    have hφ_bounds : ∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1 := by
      intro ω
      dsimp only [φ]
      split_ifs
      · simp
      · exact hc_bounds
      · simp
    have hφ_P_eq : ∫ ω, φ ω ∂P = α := by
      have hAZ : Disjoint A Z := by
        rw [Set.disjoint_left]
        intro ω hωA hωZ
        have hlt : ENNReal.ofReal sstar < L ω := by simpa [A] using hωA
        have heq : L ω = ENNReal.ofReal sstar := by simpa [Z] using hωZ
        exact (ne_of_gt hlt) heq
      let IA : Ω → ℝ := A.indicator (fun _ => (1 : ℝ))
      let IZ : Ω → ℝ := Z.indicator (fun _ => c)
      have hsum : ∀ ω, φ ω = IA ω + IZ ω := by
        intro ω
        by_cases hωA : ω ∈ A
        · have hωZ : ω ∉ Z := Set.disjoint_left.mp hAZ hωA
          have hcond : ENNReal.ofReal sstar < L ω := by simpa [A] using hωA
          simp [φ, IA, IZ, Set.indicator_of_mem hωA,
            Set.indicator_of_notMem hωZ, hcond]
        · by_cases hωZ : ω ∈ Z
          · have heq : L ω = ENNReal.ofReal sstar := by simpa [Z] using hωZ
            simp [φ, IA, IZ, Set.indicator_of_notMem hωA,
              Set.indicator_of_mem hωZ, heq]
          · have hcond1 : ¬ ENNReal.ofReal sstar < L ω := by
              intro hc
              exact hωA (by simpa [A] using hc)
            have hcond2 : ¬ L ω = ENNReal.ofReal sstar := by
              intro heq
              exact hωZ (by simpa [Z] using heq)
            simp [φ, IA, IZ, Set.indicator_of_notMem hωA,
              Set.indicator_of_notMem hωZ, hcond1, hcond2]
      have hIA_meas : AEStronglyMeasurable IA P :=
        (measurable_const.indicator hA_meas).aestronglyMeasurable
      have hIZ_meas : AEStronglyMeasurable IZ P :=
        ((measurable_const : Measurable fun _ : Ω => c).indicator hZ_meas).aestronglyMeasurable
      have hIA_int : Integrable IA P := by
        refine MeasureTheory.Integrable.of_bound hIA_meas 1 ?_
        filter_upwards with ω
        by_cases hωA : ω ∈ A
        · simp [IA, Set.indicator_of_mem hωA]
        · simp [IA, Set.indicator_of_notMem hωA]
      have hIZ_int : Integrable IZ P := by
        refine MeasureTheory.Integrable.of_bound hIZ_meas 1 ?_
        filter_upwards with ω
        by_cases hωZ : ω ∈ Z
        · have hnorm : ‖c‖ ≤ (1 : ℝ) := by
            rw [Real.norm_eq_abs, abs_of_nonneg hc_bounds.1]
            exact hc_bounds.2
          simpa [IZ, Set.indicator_of_mem hωZ] using hnorm
        · simp [IZ, Set.indicator_of_notMem hωZ]
      have hacq : a + c * q = α := by
        dsimp only [c]
        split_ifs with hq0
        · have : α ≤ a := by linarith [hq_ge, hq0]
          linarith [ha_le]
        · rw [div_mul_cancel₀ _ hq0]
          ring
      have hint_eq : ∫ ω, φ ω ∂P = a + c * q := by
        calc
          ∫ ω, φ ω ∂P = ∫ ω, (IA ω + IZ ω) ∂P :=
            integral_congr_ae (Filter.Eventually.of_forall hsum)
          _ = ∫ ω, IA ω ∂P + ∫ ω, IZ ω ∂P := integral_add hIA_int hIZ_int
          _ = P.real A • (1 : ℝ) + P.real Z • c := by
            rw [MeasureTheory.integral_indicator_const (μ := P) (1 : ℝ) hA_meas,
              MeasureTheory.integral_indicator_const (μ := P) c hZ_meas]
          _ = a + c * q := by
            simp [a, q, MeasureTheory.measureReal_def, smul_eq_mul, mul_comm]
      rw [hint_eq, hacq]
    have hφ_P : ∫ ω, φ ω ∂P ≤ α := le_of_eq hφ_P_eq
    let f : Ω → ℝ := fun ω => (L ω).toReal
    have hL_ne_top_ae : ∀ᵐ ω ∂P, L ω ≠ ⊤ := by
      rw [MeasureTheory.ae_iff]
      simpa using hL_top
    have hf_meas : Measurable f := hL.ennreal_toReal
    have hf_int : Integrable f P := by
      rw [MeasureTheory.integrable_toReal_iff hL.aemeasurable hL_ne_top_ae]
      exact ne_of_lt hL_int
    have hF_eq : ∀ r : ℝ, 0 ≤ r →
        (∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P).toReal =
          ∫ ω, max (f ω - r) 0 ∂P := by
      intro r hr
      let gr : Ω → ℝ := fun ω => max (f ω - r) 0
      have hgr_meas : Measurable gr :=
        (hf_meas.sub_const r).max measurable_const
      have hgr_nonneg : ∀ ω, 0 ≤ gr ω := fun ω => le_max_right _ _
      have hgr_int : Integrable gr P := by
        refine MeasureTheory.Integrable.mono' hf_int hgr_meas.aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (hgr_nonneg ω)]
        dsimp only [gr]
        apply max_le
        · linarith
        · dsimp only [f]
          exact ENNReal.toReal_nonneg
      have hAE : (fun ω => max (L ω - ENNReal.ofReal r) 0) =ᵐ[P]
          (fun ω => ENNReal.ofReal (gr ω)) := by
        filter_upwards [hL_ne_top_ae] with ω hω
        dsimp only [gr, f]
        rw [ENNReal.ofReal_max]
        have hsub := ENNReal.ofReal_sub (L ω).toReal hr
        rw [hsub, ENNReal.ofReal_toReal hω, ENNReal.ofReal_zero]
      have hlint : ∫⁻ ω, ENNReal.ofReal (gr ω) ∂P =
          ∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P :=
        (MeasureTheory.lintegral_congr_ae hAE).symm
      have hof := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hgr_int
        (Filter.Eventually.of_forall hgr_nonneg)
      have hmain : ENNReal.ofReal (∫ ω, gr ω ∂P) =
          ∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P := hof.trans hlint
      have hint_nonneg : 0 ≤ ∫ ω, gr ω ∂P :=
        integral_nonneg fun ω => hgr_nonneg ω
      calc
        (∫⁻ ω, max (L ω - ENNReal.ofReal r) 0 ∂P).toReal
            = (ENNReal.ofReal (∫ ω, gr ω ∂P)).toReal := by rw [← hmain]
        _ = ∫ ω, gr ω ∂P := ENNReal.toReal_ofReal hint_nonneg
    let G : ℝ → ℝ := fun s =>
      (∫⁻ ω, max (L ω - ENNReal.ofReal s) 0 ∂P).toReal + s * α
    have hG_min : ∀ s : ℝ, 0 ≤ s → G sstar ≤ G s := by
      intro s hs
      have hmax_meas : ∀ r : ℝ, Measurable (fun ω => max (f ω - r) 0) :=
        fun r => (hf_meas.sub_const r).max measurable_const
      have hmax_int : ∀ r : ℝ, 0 ≤ r → Integrable (fun ω => max (f ω - r) 0) P := by
        intro r hr
        refine MeasureTheory.Integrable.mono' hf_int
          (hmax_meas r).aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        dsimp only [f]
        apply max_le
        · linarith
        · exact ENNReal.toReal_nonneg
      have hGstar : G sstar = (∫ ω, max (f ω - sstar) 0 ∂P) + sstar * α := by
        dsimp only [G]
        rw [hF_eq sstar hsstar_nonneg]
      have hGs : G s = (∫ ω, max (f ω - s) 0 ∂P) + s * α := by
        dsimp only [G]
        rw [hF_eq s hs]
      rw [hGstar, hGs]
      by_cases hle : sstar ≤ s
      · let J : Ω → ℝ := A.indicator (fun _ => s - sstar)
        have hJ_meas : AEStronglyMeasurable J P :=
          ((measurable_const : Measurable fun _ : Ω => s - sstar).indicator hA_meas).aestronglyMeasurable
        have hsub_nonneg : 0 ≤ s - sstar := by linarith
        have hJ_int : Integrable J P := by
          refine MeasureTheory.Integrable.of_bound hJ_meas (s - sstar) ?_
          filter_upwards with ω
          by_cases hωA : ω ∈ A
          · rw [Real.norm_eq_abs]
            have hJval : J ω = s - sstar := by
              simp [J, Set.indicator_of_mem hωA]
            rw [hJval, abs_of_nonneg hsub_nonneg]
          · have hJval : J ω = 0 := by
              simp [J, Set.indicator_of_notMem hωA]
            rw [hJval]
            simpa using hsub_nonneg
        have hpoint : ∀ ω, max (f ω - sstar) 0 ≤ max (f ω - s) 0 + J ω := by
          intro ω
          by_cases hωA : ω ∈ A
          · have hAcond : ENNReal.ofReal sstar < L ω := by simpa [A] using hωA
            have hJval : J ω = s - sstar := by
              simp [J, Set.indicator_of_mem hωA]
            rw [hJval]
            by_cases htop : L ω = ⊤
            · have hf0 : f ω = 0 := by simp [f, htop]
              rw [hf0]
              apply max_le
              · have hM : 0 ≤ max (0 - s) 0 := le_max_right _ _
                linarith [hsstar_nonneg, hs, hsub_nonneg]
              · have hM : 0 ≤ max (0 - s) 0 := le_max_right _ _
                linarith [hsub_nonneg]
            · have hf_gt : sstar < f ω := by
                have h1 := (ENNReal.ofReal_lt_iff_lt_toReal hsstar_nonneg htop).mp hAcond
                simpa [f] using h1
              by_cases hsf : f ω ≤ s
              · apply max_le
                · have hM : 0 ≤ max (f ω - s) 0 := le_max_right _ _
                  linarith
                · have hM : 0 ≤ max (f ω - s) 0 := le_max_right _ _
                  linarith
              · have hsf' : s < f ω := lt_of_not_ge hsf
                apply max_le
                · have hM : f ω - s ≤ max (f ω - s) 0 := le_max_left _ _
                  linarith
                · have hM : f ω - s ≤ max (f ω - s) 0 := le_max_left _ _
                  linarith
          · have hnotA : ¬ ENNReal.ofReal sstar < L ω := by
              intro hc
              exact hωA (by simpa [A] using hc)
            have hL_le : L ω ≤ ENNReal.ofReal sstar := le_of_not_gt hnotA
            have hf_le : f ω ≤ sstar := by
              have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL_le
              simpa [f, ENNReal.toReal_ofReal hsstar_nonneg] using h1
            have hJval : J ω = 0 := by
              simp [J, Set.indicator_of_notMem hωA]
            rw [hJval]
            apply max_le
            · have hM : 0 ≤ max (f ω - s) 0 := le_max_right _ _
              linarith
            · have hM : 0 ≤ max (f ω - s) 0 := le_max_right _ _
              linarith
        have hsum_int : Integrable (fun ω => max (f ω - s) 0 + J ω) P :=
          (hmax_int s hs).add hJ_int
        have hmono := MeasureTheory.integral_mono (hmax_int sstar hsstar_nonneg)
          hsum_int hpoint
        have hJ_integral : ∫ ω, J ω ∂P = P.real A • (s - sstar) := by
          simpa [J] using
            MeasureTheory.integral_indicator_const (μ := P) (s - sstar) hA_meas
        have hsum_eq : ∫ ω, (max (f ω - s) 0 + J ω) ∂P =
            (∫ ω, max (f ω - s) 0 ∂P) + a * (s - sstar) := by
          rw [integral_add (hmax_int s hs) hJ_int, hJ_integral, smul_eq_mul]
          rfl
        rw [hsum_eq] at hmono
        have hterm : a * (s - sstar) ≤ α * (s - sstar) :=
          mul_le_mul_of_nonneg_right ha_le hsub_nonneg
        linarith
      · have hlt : s < sstar := lt_of_not_ge hle
        let B : Set Ω := {ω | ENNReal.ofReal sstar ≤ L ω}
        have hB_meas : MeasurableSet B := hL measurableSet_Ici
        let K : Ω → ℝ := B.indicator (fun _ => sstar - s)
        have hK_meas : AEStronglyMeasurable K P :=
          ((measurable_const : Measurable fun _ : Ω => sstar - s).indicator hB_meas).aestronglyMeasurable
        have hdiff_nonneg : 0 ≤ sstar - s := by linarith
        have hK_int : Integrable K P := by
          refine MeasureTheory.Integrable.of_bound hK_meas (sstar - s) ?_
          filter_upwards with ω
          by_cases hωB : ω ∈ B
          · rw [Real.norm_eq_abs]
            have hKval : K ω = sstar - s := by
              simp [K, Set.indicator_of_mem hωB]
            rw [hKval, abs_of_nonneg hdiff_nonneg]
          · have hKval : K ω = 0 := by
              simp [K, Set.indicator_of_notMem hωB]
            rw [hKval]
            simpa using hdiff_nonneg
        have hpoint : ∀ᵐ ω ∂P, max (f ω - sstar) 0 + K ω ≤ max (f ω - s) 0 := by
          filter_upwards [hL_ne_top_ae] with ω hne
          by_cases hωB : ω ∈ B
          · have hBcond : ENNReal.ofReal sstar ≤ L ω := by simpa [B] using hωB
            have hKval : K ω = sstar - s := by
              simp [K, Set.indicator_of_mem hωB]
            rw [hKval]
            have hf_ge : sstar ≤ f ω := by
              have h1 := ENNReal.toReal_mono hne hBcond
              simpa [f, ENNReal.toReal_ofReal hsstar_nonneg] using h1
            have hmaxle : max (f ω - sstar) 0 ≤ f ω - sstar := by
              apply max_le
              · exact le_rfl
              · linarith
            have hM : f ω - s ≤ max (f ω - s) 0 := le_max_left _ _
            linarith
          · have hKval : K ω = 0 := by
              simp [K, Set.indicator_of_notMem hωB]
            rw [hKval, add_zero]
            have hnotB : ¬ ENNReal.ofReal sstar ≤ L ω := by
              intro hc
              exact hωB (by simpa [B] using hc)
            have hL_lt : L ω < ENNReal.ofReal sstar := lt_of_not_ge hnotB
            have hL_lt_top : L ω < ⊤ := lt_trans hL_lt ENNReal.ofReal_lt_top
            have hne2 : L ω ≠ ⊤ := lt_top_iff_ne_top.mp hL_lt_top
            have hf_lt : f ω < sstar := by
              have h1 : ENNReal.ofReal (L ω).toReal < ENNReal.ofReal sstar := by
                rwa [ENNReal.ofReal_toReal hne2]
              exact (ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < sstar)).mp h1
            have hmaxle : max (f ω - sstar) 0 ≤ 0 := by
              apply max_le
              · linarith
              · exact le_rfl
            have hM : 0 ≤ max (f ω - s) 0 := le_max_right _ _
            linarith
        have hsum_int : Integrable (fun ω => max (f ω - sstar) 0 + K ω) P :=
          (hmax_int sstar hsstar_nonneg).add hK_int
        have hmono := MeasureTheory.integral_mono_ae hsum_int (hmax_int s hs) hpoint
        have hK_integral : ∫ ω, K ω ∂P = P.real B • (sstar - s) := by
          simpa [K] using
            MeasureTheory.integral_indicator_const (μ := P) (sstar - s) hB_meas
        have hB_real : α ≤ P.real B := by
          have h1 := ENNReal.toReal_mono (measure_ne_top P B) htail_lower
          simpa [B, MeasureTheory.measureReal_def, ENNReal.toReal_ofReal hα.1] using h1
        have hsum_eq : ∫ ω, (max (f ω - sstar) 0 + K ω) ∂P =
            (∫ ω, max (f ω - sstar) 0 ∂P) + P.real B * (sstar - s) := by
          rw [integral_add (hmax_int sstar hsstar_nonneg) hK_int, hK_integral, smul_eq_mul]
        rw [hsum_eq] at hmono
        have hterm : (sstar - s) * α ≤ (sstar - s) * P.real B :=
          mul_le_mul_of_nonneg_left hB_real hdiff_nonneg
        nlinarith
    have hG_inf : sInf {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = G s} = G sstar := by
      have hmem : G sstar ∈ {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = G s} :=
        ⟨sstar, hsstar_nonneg, rfl⟩
      have hbdd : BddBelow {y : ℝ | ∃ s : ℝ, 0 ≤ s ∧ y = G s} :=
        ⟨G sstar, by
          rintro y ⟨s, hs, rfl⟩
          exact hG_min s hs⟩
      apply le_antisymm
      · exact csInf_le hbdd hmem
      · exact le_csInf ⟨G sstar, hmem⟩ (by
          rintro y ⟨s, hs, rfl⟩
          exact hG_min s hs)
    have hφ_density : ∫ ω, φ ω ∂(P.withDensity L) ≥ G sstar := by
      have hmax_star_meas : Measurable (fun ω => max (f ω - sstar) 0) :=
        (hf_meas.sub_const sstar).max measurable_const
      have hmax_star_int : Integrable (fun ω => max (f ω - sstar) 0) P := by
        refine MeasureTheory.Integrable.mono' hf_int hmax_star_meas.aestronglyMeasurable ?_
        filter_upwards with ω
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        dsimp only [f]
        apply max_le
        · linarith
        · exact ENNReal.toReal_nonneg
      have hφ_int : Integrable φ P := by
        refine MeasureTheory.Integrable.of_bound hφ_meas.aestronglyMeasurable 1 ?_
        filter_upwards with ω
        have hb := hφ_bounds ω
        rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
        exact hb.2
      have htfφ_int : Integrable (fun ω => sstar * φ ω) P :=
        hφ_int.const_mul sstar
      have hprod_ae : (fun ω => f ω * φ ω) =ᵐ[P]
          (fun ω => max (f ω - sstar) 0 + sstar * φ ω) := by
        filter_upwards [hL_ne_top_ae] with ω hne
        by_cases hgt : ENNReal.ofReal sstar < L ω
        · have hft : sstar < f ω := by
            have h1 := (ENNReal.ofReal_lt_iff_lt_toReal hsstar_nonneg hne).mp hgt
            simpa [f] using h1
          have hmax : max (f ω - sstar) 0 = f ω - sstar := by
            apply le_antisymm
            · apply max_le
              · exact le_rfl
              · linarith
            · exact le_max_left _ _
          dsimp only [φ]
          rw [if_pos hgt, hmax]
          ring
        · by_cases heq : L ω = ENNReal.ofReal sstar
          · have hft : f ω = sstar := by
              have h1 : (L ω).toReal = (ENNReal.ofReal sstar).toReal := by rw [heq]
              simpa [f, ENNReal.toReal_ofReal hsstar_nonneg] using h1
            dsimp only [φ]
            rw [if_neg hgt, if_pos heq, hft]
            simp
          · have hlt : L ω < ENNReal.ofReal sstar :=
              lt_of_le_of_ne (le_of_not_gt hgt) heq
            have hL_lt_top : L ω < ⊤ := lt_trans hlt ENNReal.ofReal_lt_top
            have hne2 : L ω ≠ ⊤ := lt_top_iff_ne_top.mp hL_lt_top
            have hft : f ω < sstar := by
              have h1 : ENNReal.ofReal (L ω).toReal < ENNReal.ofReal sstar := by
                rwa [ENNReal.ofReal_toReal hne2]
              have hsstar_pos' : 0 < sstar := by
                have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal sstar :=
                  lt_of_le_of_lt (zero_le (L ω)) hlt
                exact ENNReal.ofReal_pos.mp hpos
              exact (ENNReal.ofReal_lt_ofReal_iff hsstar_pos').mp h1
            have hmax0 : max (f ω - sstar) 0 = 0 := by
              apply le_antisymm
              · apply max_le
                · linarith
                · exact le_rfl
              · exact le_max_right _ _
            dsimp only [φ]
            rw [if_neg hgt, if_neg heq, hmax0]
            ring
      have hint_eq : ∫ ω, f ω * φ ω ∂P =
          (∫ ω, max (f ω - sstar) 0 ∂P) + sstar * ∫ ω, φ ω ∂P := by
        calc
          ∫ ω, f ω * φ ω ∂P =
              ∫ ω, (max (f ω - sstar) 0 + sstar * φ ω) ∂P :=
            integral_congr_ae hprod_ae
          _ = (∫ ω, max (f ω - sstar) 0 ∂P) +
              ∫ ω, sstar * φ ω ∂P := integral_add hmax_star_int htfφ_int
          _ = (∫ ω, max (f ω - sstar) 0 ∂P) +
              sstar * ∫ ω, φ ω ∂P := by
            rw [MeasureTheory.integral_const_mul (μ := P) sstar φ]
      have hL_lt_top_ae : ∀ᵐ ω ∂P, L ω < ⊤ := by
        filter_upwards [hL_ne_top_ae] with ω hω
        exact lt_top_iff_ne_top.mpr hω
      have hdens_eq : ∫ ω, φ ω ∂(P.withDensity L) =
          ∫ ω, f ω * φ ω ∂P := by
        have h := integral_withDensity_eq_integral_toReal_smul (μ := P)
          hL hL_lt_top_ae φ
        simpa [f, smul_eq_mul] using h
      have hcalc : ∫ ω, φ ω ∂(P.withDensity L) = G sstar := by
        calc
          ∫ ω, φ ω ∂(P.withDensity L) = ∫ ω, f ω * φ ω ∂P := hdens_eq
          _ = (∫ ω, max (f ω - sstar) 0 ∂P) + sstar * ∫ ω, φ ω ∂P := hint_eq
          _ = (∫ ω, max (f ω - sstar) 0 ∂P) + sstar * α := by
            rw [hφ_P_eq]
          _ = G sstar := by
            dsimp only [G]
            rw [hF_eq sstar hsstar_nonneg]
      rw [hcalc]
    refine ⟨φ, hφ_meas, hφ_bounds, hφ_P, ?_⟩
    rwa [hG_inf]
  /- @proof-region region.target-node.session.c78a21fd55646240 end -/

end Statlib.Imported

