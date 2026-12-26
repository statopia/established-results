import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_3611078214_330b5575_a52d0e56
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_732217831_7bc77356_46b3b50f
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_8eb6bebf45e6453b9238

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem stat_upper_scan_average_02ecf187 : ∀ (k : ℕ → ℕ)
    (hk_poly : PositivePolynomialOrder k)
    (hk_le : ∀ᶠ m in atTop, k m ≤ m)
    (mu : ℕ → ℝ)
    (hmu_pos : ∀ m, 0 < mu m)
    (hmu_gg : PolyGG mu (muStat k)),
    ∃ Δ : ∀ m, (Edge m → ℝ) → ℝ,
      IsTestSeq Δ ∧ StrongDetection k mu Δ := by
  /- @proof-region region.target-node.session.cec5166e05f347e2 begin -/
  intro k hk_poly hk_le mu hmu_pos hmu_gg
  classical
  let extScan := fun (m K : ℕ) (C : Finset (Finset (Edge m))) (μ : ℝ) =>
    PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.scanTest m K C μ
  let extAvg := fun (m K : ℕ) (μ : ℝ) =>
    PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.averageTest m K μ
  let extNumEdges := fun (m : ℕ) =>
    PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges m
  let extRisk := fun (m : ℕ) (μ : ℝ) (C : Finset (Finset (Edge m)))
      (ν : ↥C → ℝ) (d : (Edge m → ℝ) → ℝ) =>
    PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.risk
      (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.nullMeasure m)
      (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.mixtureMeasure m μ C ν)
      d
  have measScan : ∀ (m K : ℕ) (C : Finset (Finset (Edge m))) (μ : ℝ),
      Measurable (extScan m K C μ) := by
    intro m K C μ
    dsimp only [extScan]
    unfold PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.scanTest
    have hsum : ∀ s : Finset (Edge m),
        Measurable (fun y : Edge m → ℝ => ∑ e ∈ s, y e) := by
      intro s
      exact Finset.measurable_sum s (fun e _ => measurable_pi_apply e)
    have hT : Measurable (fun y : Edge m → ℝ =>
        ⨆ s : ↥C, ∑ e ∈ (s : Finset (Edge m)), y e) := by
      exact Measurable.iSup (fun s : ↥C => hsum (s : Finset (Edge m)))
    exact Measurable.ite (measurableSet_lt measurable_const hT)
      measurable_const measurable_const
  have measAvg : ∀ (m K : ℕ) (μ : ℝ), Measurable (extAvg m K μ) := by
    intro m K μ
    dsimp only [extAvg]
    unfold PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.averageTest
    have hT : Measurable (fun y : Edge m → ℝ => ∑ e : Edge m, y e) := by
      exact Finset.measurable_sum Finset.univ (fun e _ => measurable_pi_apply e)
    exact Measurable.ite (measurableSet_lt measurable_const hT)
      measurable_const measurable_const
  have valScan : ∀ (m K : ℕ) (C : Finset (Finset (Edge m))) (μ : ℝ) (y : Edge m → ℝ),
      extScan m K C μ y = 0 ∨ extScan m K C μ y = 1 := by
    intro m K C μ y
    dsimp only [extScan]
    unfold PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.scanTest
    split_ifs <;> simp
  have valAvg : ∀ (m K : ℕ) (μ : ℝ) (y : Edge m → ℝ),
      extAvg m K μ y = 0 ∨ extAvg m K μ y = 1 := by
    intro m K μ y
    dsimp only [extAvg]
    unfold PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.averageTest
    split_ifs <;> simp
  have hnumEdges_le : ∀ m, extNumEdges m ≤ Nat.choose m 2 := by
    intro m
    classical
    let pair : Edge m → Finset (Fin m) := fun e => {e.val.1, e.val.2}
    have hpair_mem : ∀ e : Edge m,
        pair e ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)) := by
      intro e
      rw [Finset.mem_powersetCard]
      constructor
      · intro x hx
        simp
      · have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        simp [pair, hne]
    have hinj : Function.Injective pair := by
      intro e₁ e₂ h
      have h1 : e₁.val.1 = e₂.val.1 ∨ e₁.val.1 = e₂.val.2 := by
        have : e₁.val.1 ∈ pair e₂ := by rw [← h]; simp [pair]
        simpa [pair] using this
      have h2 : e₁.val.2 = e₂.val.1 ∨ e₁.val.2 = e₂.val.2 := by
        have : e₁.val.2 ∈ pair e₂ := by rw [← h]; simp [pair]
        simpa [pair] using this
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exfalso
        have he1 : (e₁.val.1).val < (e₁.val.2).val := e₁.property
        rw [h1, h2] at he1
        exact lt_irrefl _ he1
      · apply Subtype.ext
        apply Prod.ext
        · exact h1
        · exact h2
      · exfalso
        have he1 : (e₁.val.1).val < (e₁.val.2).val := e₁.property
        have he2 : (e₂.val.1).val < (e₂.val.2).val := e₂.property
        rw [h1, h2] at he1
        exact (lt_asymm he2) he1
      · exfalso
        have he1 : (e₁.val.1).val < (e₁.val.2).val := e₁.property
        rw [h1, h2] at he1
        exact lt_irrefl _ he1
    dsimp only [extNumEdges]
    unfold PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.numEdges
    calc
      Fintype.card (PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.Edge m)
          = ((Finset.univ : Finset (Edge m)).image pair).card := by
              rw [Finset.card_image_of_injective]
              · simp
              · exact hinj
      _ ≤ (Finset.powersetCard 2 (Finset.univ : Finset (Fin m))).card := by
            apply Finset.card_le_card
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
            exact hpair_mem e
      _ = Nat.choose m 2 := by
            simp [Finset.card_powersetCard]
  let Struct : ℕ → Prop := fun m =>
    2 ≤ m ∧ 2 ≤ k m ∧ k m ≤ m ∧ 1 ≤ Nat.choose (k m) 2
  let Kf : ℕ → ℕ := fun m => Nat.choose (k m) 2
  let delta : ℕ → ℝ := fun m => (1 : ℝ) / (m : ℝ)
  let scanCond : (m : ℕ) → Finset (Finset (Edge m)) → Prop := fun m C =>
    Real.sqrt ((2 : ℝ) / (Kf m : ℝ) * Real.log (C.card : ℝ)) +
      2 * Real.sqrt ((2 : ℝ) / (Kf m : ℝ) * Real.log (2 / delta m)) ≤ mu m
  let avgCond : ℕ → Prop := fun m =>
    Real.sqrt (8 * (extNumEdges m : ℝ) / (Kf m : ℝ) ^ 2 * Real.log (2 / delta m)) ≤ mu m
  have hper : ∀ m, ∃ (C : Finset (Finset (Edge m))) (ν : ↥C → ℝ)
      (d : (Edge m → ℝ) → ℝ),
      Measurable d ∧ (∀ y, d y = 0 ∨ d y = 1) ∧
      (Struct m →
        C.card ≤ Nat.choose m (k m) ∧
        ((scanCond m C ∨ avgCond m) → risk m (k m) (mu m) d ≤ delta m)) := by
    intro m
    by_cases hS : Struct m
    · rcases clique_class_prior_bridge_330b5575 m (k m) hS.2.1 hS.2.2.1 (mu m) with
        ⟨C0, ν0, hcard_each, hcardC, hν0, hνsum, hMix, hRiskEq⟩
      let d : (Edge m → ℝ) → ℝ :=
        if scanCond m C0 then extScan m (Kf m) C0 (mu m)
        else if avgCond m then extAvg m (Kf m) (mu m)
        else fun _ => 0
      have hmeas_d : Measurable d := by
        by_cases hs : scanCond m C0
        · simpa [d, hs] using measScan m (Kf m) C0 (mu m)
        · by_cases ha : avgCond m
          · simpa [d, hs, ha] using measAvg m (Kf m) (mu m)
          · simpa [d, hs, ha] using
              (measurable_const : Measurable (fun _ : Edge m → ℝ => (0 : ℝ)))
      have hval_d : ∀ y, d y = 0 ∨ d y = 1 := by
        intro y
        by_cases hs : scanCond m C0
        · simpa [d, hs] using valScan m (Kf m) C0 (mu m) y
        · by_cases ha : avgCond m
          · simpa [d, hs, ha] using valAvg m (Kf m) (mu m) y
          · simp [d, hs, ha]
      have hmpos_nat : 0 < m := by omega
      have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
      have hdelta_pos : 0 < delta m := by
        dsimp only [delta]
        positivity
      have hdelta_lt : delta m < 1 := by
        dsimp only [delta]
        rw [div_lt_one hmpos]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hS.1
        linarith
      have hExt :=
        PaperProofTasks.job_paper_f6989976e9764dd89cc226ddc5c3c69c.Statlib.Imported.paper_f6989976e9764dd89cc226ddc5c3c69c
          m hS.1 (Kf m) hS.2.2.2 C0 hcard_each ν0 hν0 hνsum
          (delta m) (mu m) hdelta_pos hdelta_lt (hmu_pos m)
      have hrisk_prop :
          (scanCond m C0 ∨ avgCond m) → risk m (k m) (mu m) d ≤ delta m := by
        intro hor
        by_cases hs : scanCond m C0
        · have hd : d = extScan m (Kf m) C0 (mu m) := by simp [d, hs]
          have hb := hExt.2.2 (by simpa [scanCond, Kf, delta] using hs)
          rw [hRiskEq d, hd]
          simpa [extRisk, extScan] using hb
        · have ha : avgCond m := hor.resolve_left hs
          have hd : d = extAvg m (Kf m) (mu m) := by simp [d, hs, ha]
          have hb := hExt.2.1 (by simpa [avgCond, Kf, delta, extNumEdges] using ha)
          rw [hRiskEq d, hd]
          simpa [extRisk, extAvg] using hb
      refine ⟨C0, ν0, d, hmeas_d, hval_d, ?_⟩
      intro _
      exact ⟨hcardC, hrisk_prop⟩
    · refine ⟨∅, (fun _ => 0), (fun _ => 0), ?_, ?_, ?_⟩
      · exact measurable_const
      · intro y
        left
        rfl
      · intro hs
        exact (hS hs).elim
  choose Cm νm Δm hprop using hper
  have hrisk_ev : ∀ᶠ m in atTop,
      risk m (k m) (mu m) (Δm m) ≤ delta m := by
    filter_upwards [eventual_scan_average_bounds_7bc77356 k hk_poly hk_le mu hmu_pos hmu_gg]
      with m hm
    have hSm : Struct m := ⟨hm.1.1, hm.1.2.1, hm.1.2.2.1, hm.1.2.2.2⟩
    have hp := hprop m
    have hcard_le : (Cm m).card ≤ Nat.choose m (k m) := (hp.2.2 hSm).1
    have hrisk_imp := (hp.2.2 hSm).2
    have hmpos_nat : 0 < m := by omega
    have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos_nat
    have hKnat : 0 < Kf m := by
      dsimp only [Kf]
      omega
    have hKpos : (0 : ℝ) < (Kf m : ℝ) := by exact_mod_cast hKnat
    have hlog2 : Real.log (2 / delta m) = Real.log (2 * (m : ℝ)) := by
      congr 1
      dsimp only [delta]
      field_simp [ne_of_gt hmpos]
    have hlog_card_le : Real.log ((Cm m).card : ℝ) ≤
        Real.log (Nat.choose m (k m) : ℝ) := by
      by_cases hCzero : (Cm m).card = 0
      · rw [hCzero]
        simp only [Nat.cast_zero, Real.log_zero]
        apply Real.log_nonneg
        have hchoose_pos : 0 < Nat.choose m (k m) := Nat.choose_pos hSm.2.2.1
        have hchoose_ge : (1 : ℝ) ≤ (Nat.choose m (k m) : ℝ) := by
          exact_mod_cast hchoose_pos
        exact hchoose_ge
      · have hCnatpos : 0 < (Cm m).card := Nat.pos_of_ne_zero hCzero
        have hCpos : (0 : ℝ) < ((Cm m).card : ℝ) := by exact_mod_cast hCnatpos
        have hleR : ((Cm m).card : ℝ) ≤ (Nat.choose m (k m) : ℝ) := by
          exact_mod_cast hcard_le
        exact Real.log_le_log hCpos hleR
    by_cases hbranch : Real.sqrt (1 / (k m : ℝ)) ≤ (m : ℝ) / (k m : ℝ) ^ 2
    · have hscanC : scanCond m (Cm m) := by
        dsimp only [scanCond]
        have hcoef : 0 ≤ (2 : ℝ) / (Kf m : ℝ) :=
          div_nonneg (by norm_num) (le_of_lt hKpos)
        have h1 : Real.sqrt ((2 : ℝ) / (Kf m : ℝ) *
              Real.log ((Cm m).card : ℝ)) ≤
            Real.sqrt (2 * Real.log (Nat.choose m (k m) : ℝ) / (Kf m : ℝ)) := by
          apply Real.sqrt_le_sqrt
          have hmul := mul_le_mul_of_nonneg_left hlog_card_le hcoef
          convert hmul using 1 <;> ring
        have h2 : Real.sqrt ((2 : ℝ) / (Kf m : ℝ) * Real.log (2 / delta m)) =
            Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (Kf m : ℝ)) := by
          rw [hlog2]
          congr 1
          ring
        rw [h2]
        exact le_trans (add_le_add h1 le_rfl) (hm.2.1 hbranch)
      exact hrisk_imp (Or.inl hscanC)
    · have hbranch_lt : (m : ℝ) / (k m : ℝ) ^ 2 < Real.sqrt (1 / (k m : ℝ)) :=
        lt_of_not_ge hbranch
      have hLog_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) := by
        apply Real.log_nonneg
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hSm.1
        linarith
      have hK2pos : 0 < (Kf m : ℝ) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hKpos)
      have hcoef : 0 ≤ 8 * Real.log (2 * (m : ℝ)) / (Kf m : ℝ) ^ 2 :=
        div_nonneg (mul_nonneg (by norm_num) hLog_nonneg) (le_of_lt hK2pos)
      have hnumR : (extNumEdges m : ℝ) ≤ (Nat.choose m 2 : ℝ) := by
        exact_mod_cast hnumEdges_le m
      have hmul := mul_le_mul_of_nonneg_left hnumR hcoef
      have hsqrt_le :
          Real.sqrt (8 * (extNumEdges m : ℝ) / (Kf m : ℝ) ^ 2 *
              Real.log (2 * (m : ℝ))) ≤
            Real.sqrt (8 * (Nat.choose m 2 : ℝ) * Real.log (2 * (m : ℝ)) /
              (Kf m : ℝ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        convert hmul using 1 <;> ring
      have havgC : avgCond m := by
        dsimp only [avgCond]
        rw [hlog2]
        exact le_trans hsqrt_le (hm.2.2 hbranch_lt)
      exact hrisk_imp (Or.inr havgC)
  have hTest : IsTestSeq Δm := by
    intro m
    exact ⟨(hprop m).1, (hprop m).2.1⟩
  have hStrong : StrongDetection k mu Δm := by
    unfold StrongDetection
    rcases Filter.eventually_atTop.mp hrisk_ev with ⟨N, hN⟩
    let upper : ℕ → ℝ := fun m =>
      if m < N then risk m (k m) (mu m) (Δm m) else delta m
    have hdelta_tendsto : Tendsto (fun m : ℕ => delta m) atTop (𝓝 0) := by
      dsimp only [delta]
      exact tendsto_one_div_atTop_nhds_zero_nat
    have hupper_tendsto : Tendsto upper atTop (𝓝 0) := by
      have heq : (fun m : ℕ => delta m) =ᶠ[atTop] upper := by
        filter_upwards [Filter.eventually_ge_atTop N] with m hm
        simp [upper, not_lt.mpr hm]
      exact hdelta_tendsto.congr' heq
    have hrisk_nonneg : ∀ m, 0 ≤ risk m (k m) (mu m) (Δm m) := by
      intro m
      dsimp only [risk, Measure.real]
      exact add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hrisk_le_upper : ∀ m, risk m (k m) (mu m) (Δm m) ≤ upper m := by
      intro m
      by_cases hmN : m < N
      · simp [upper, hmN]
      · have hmge : N ≤ m := le_of_not_gt hmN
        simp [upper, hmN, hN m hmge]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      hupper_tendsto hrisk_nonneg hrisk_le_upper
  exact ⟨Δm, hTest, hStrong⟩
  /- @proof-region region.target-node.session.cec5166e05f347e2 end -/

end Statlib.Imported

