import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem quantile_level_existence_and_lower_bound_d5617fe1 : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X)
    (hX_int : Integrable X μ) (hX_zero : ∫ ω, X ω ∂μ = 0)
    (hX2_int : Integrable (fun ω => (X ω) ^ 2) μ)
    (V0 : ℝ) (hV0 : 0 < V0)
    (hX2_le : ∫ ω, (X ω) ^ 2 ∂μ ≤ V0)
    (τ p l : ℝ) (hτ : 0 < τ) (hp : p = (3 / 2) * τ)
    (hl : l = 2 * Real.sqrt (V0 / τ)) (hτ_lt : (7 / 4) * τ < 1),
    ∃ v : ℝ,
      μ.real {ω : Ω | v ≤ X ω} ≥ p ∧
      μ.real {ω : Ω | v < X ω} ≤ p ∧
      v ≥ -l := by
  /- @proof-region region.target-node.session.1ce7922cca8119d0 begin -/
  intro Ω _ μ _ X hX hX_int hX_zero hX2_int V0 hV0 hX2_le τ p l hτ hp hl hτ_lt
  have hp_pos : 0 < p := by
    rw [hp]
    nlinarith [hτ]
  have hp_lt_one : p < 1 := by
    rw [hp]
    nlinarith [hτ, hτ_lt]
  have hl_pos : 0 < l := by
    rw [hl]
    have hdiv : 0 < V0 / τ := div_pos hV0 hτ
    have hsqrt : 0 < Real.sqrt (V0 / τ) := Real.sqrt_pos.mpr hdiv
    nlinarith
  have hl_sq : l ^ 2 = 4 * V0 / τ := by
    rw [hl]
    have hdiv : 0 ≤ V0 / τ := (div_pos hV0 hτ).le
    calc
      (2 * Real.sqrt (V0 / τ)) ^ 2 = 4 * (Real.sqrt (V0 / τ)) ^ 2 := by ring
      _ = 4 * (V0 / τ) := by rw [Real.sq_sqrt hdiv]
      _ = 4 * V0 / τ := by ring
  let B : Set Ω := {ω | l ^ 2 ≤ (X ω) ^ 2}
  have hmarkov : l ^ 2 * μ.real B ≤ ∫ ω, (X ω) ^ 2 ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      hX2_int (l ^ 2)
  have hB_le : μ.real B ≤ τ / 4 := by
    have hmul : l ^ 2 * μ.real B ≤ l ^ 2 * (τ / 4) := by
      calc
        l ^ 2 * μ.real B ≤ V0 := le_trans hmarkov hX2_le
        _ = l ^ 2 * (τ / 4) := by
          rw [hl_sq]
          field_simp [hτ.ne']
    exact le_of_mul_le_mul_left hmul (pow_pos hl_pos 2)
  let L0 : Set Ω := {ω | X ω ≤ -l - 1}
  have hL0_sub_B : L0 ⊆ B := by
    intro ω hω
    have hx : X ω < -l := by
      dsimp [L0] at hω
      linarith
    have hneg : 0 < -X ω := by linarith [hl_pos]
    have hlt : l < -X ω := by linarith
    have hsq : l ^ 2 ≤ (-X ω) ^ 2 := pow_le_pow_left₀ hl_pos.le hlt.le 2
    dsimp [B]
    nlinarith [hsq]
  have hL0_le : μ.real L0 ≤ τ / 4 := le_trans (measureReal_mono hL0_sub_B) hB_le
  have hτ4_lt_q : τ / 4 < 1 - p := by
    rw [hp]
    nlinarith [hτ_lt]
  have hL0_lt_q : μ.real L0 < 1 - p := lt_of_le_of_lt hL0_le hτ4_lt_q
  let Ppos : Set Ω := {ω | l < X ω}
  have hPpos_sub_B : Ppos ⊆ B := by
    intro ω hω
    dsimp [Ppos] at hω
    dsimp [B]
    exact pow_le_pow_left₀ hl_pos.le hω.le 2
  have hPpos_le : μ.real Ppos ≤ τ / 4 := le_trans (measureReal_mono hPpos_sub_B) hB_le
  have hXle_l : 1 - p ≤ μ.real {ω | X ω ≤ l} := by
    have hmeas : MeasurableSet Ppos := hX measurableSet_Ioi
    have hcompl : μ.real {ω | X ω ≤ l} = 1 - μ.real Ppos := by
      have hset : {ω | X ω ≤ l} = Pposᶜ := by
        ext ω
        dsimp [Ppos]
        exact not_lt.symm
      rw [hset, measureReal_compl hmeas]
      simp
    rw [hcompl]
    nlinarith [hPpos_le, hp, hτ]
  let S : Set ℝ := {t | 1 - p ≤ μ.real {ω | X ω ≤ t}}
  have hS_nonempty : S.Nonempty := ⟨l, hXle_l⟩
  have hbdd : BddBelow S := by
    refine ⟨-l - 1, ?_⟩
    intro t ht
    by_contra hnot
    have htlt : t < -l - 1 := lt_of_not_ge hnot
    have hsub : {ω | X ω ≤ t} ⊆ L0 := by
      intro ω hω
      dsimp [L0]
      have : X ω ≤ t := hω
      linarith
    have hle : μ.real {ω | X ω ≤ t} ≤ μ.real L0 := measureReal_mono hsub
    have htq : 1 - p ≤ μ.real {ω | X ω ≤ t} := ht
    linarith
  let v : ℝ := sInf S
  have exists_recip_lt : ∀ {y : ℝ}, 0 < y → ∃ n : ℕ, 1 / ((n : ℝ) + 1) < y := by
    intro y hy
    obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / y)
    have hNy : 1 < (N : ℝ) * y := by
      rwa [div_lt_iff₀ hy] at hNgt
    have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    refine ⟨N, ?_⟩
    rw [div_lt_iff₀ hden]
    nlinarith
  let U : ℕ → Set Ω := fun n => {ω | X ω ≤ v + 1 / ((n : ℝ) + 1)}
  have hU_ge : ∀ n : ℕ, 1 - p ≤ μ.real (U n) := by
    intro n
    have hvlt : sInf S < v + 1 / ((n : ℝ) + 1) := by
      dsimp [v]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨t, htS, htlt⟩ := exists_lt_of_csInf_lt hS_nonempty hvlt
    have hsub : {ω | X ω ≤ t} ⊆ U n := by
      intro ω hω
      dsimp [U]
      have : X ω ≤ t := hω
      linarith
    exact le_trans htS (measureReal_mono hsub)
  have hU_antitone : Antitone U := by
    intro m n hmn ω hω
    dsimp [U] at hω ⊢
    have hden_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hrec : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hden_m hcast
    linarith
  have hU_inter : (⋂ n, U n) = {ω | X ω ≤ v} := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_setOf_eq, U]
    constructor
    · intro hω
      by_contra hnot
      have hgt : v < X ω := lt_of_not_ge hnot
      have hy : 0 < X ω - v := sub_pos.mpr hgt
      obtain ⟨N, hNrec⟩ := exists_recip_lt hy
      have := hω N
      linarith
    · intro hω n
      have hnonneg : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hU_meas : ∀ n, NullMeasurableSet (U n) μ := by
    intro n
    exact (hX (measurableSet_Iic (a := v + 1 / ((n : ℝ) + 1)))).nullMeasurableSet
  have hU_enn : Tendsto (fun n => μ (U n)) atTop (nhds (μ (⋂ n, U n))) :=
    tendsto_measure_iInter_atTop hU_meas hU_antitone ⟨0, measure_ne_top μ (U 0)⟩
  have hU_real : Tendsto (fun n => μ.real (U n)) atTop (nhds (μ.real (⋂ n, U n))) := by
    have hcomp := (ENNReal.tendsto_toReal (measure_ne_top μ (⋂ n, U n))).comp hU_enn
    simpa [MeasureTheory.Measure.real_def] using hcomp
  have hU_real' : Tendsto (fun n => μ.real (U n)) atTop (nhds (μ.real {ω | X ω ≤ v})) := by
    simpa [hU_inter] using hU_real
  have hFv_ge : 1 - p ≤ μ.real {ω | X ω ≤ v} :=
    ge_of_tendsto hU_real' (Filter.Eventually.of_forall hU_ge)
  let D : ℕ → Set Ω := fun n => {ω | X ω ≤ v - 1 / ((n : ℝ) + 1)}
  have hD_mono : Monotone D := by
    intro m n hmn ω hω
    dsimp [D] at hω ⊢
    have hden_m : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hcast : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hmn 1
    have hrec : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le hden_m hcast
    linarith
  have hD_lt_q : ∀ n : ℕ, μ.real (D n) < 1 - p := by
    intro n
    have hnotS : v - 1 / ((n : ℝ) + 1) ∉ S := by
      intro ht
      have hle : sInf S ≤ v - 1 / ((n : ℝ) + 1) := csInf_le hbdd ht
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      dsimp [v] at hle ⊢
      linarith
    exact lt_of_not_ge hnotS
  have hD_union : (⋃ n, D n) = {ω | X ω < v} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, D]
    constructor
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hω
      have hy : 0 < v - X ω := sub_pos.mpr hω
      obtain ⟨N, hNrec⟩ := exists_recip_lt hy
      refine ⟨N, ?_⟩
      linarith
  have hD_enn : Tendsto (fun n => μ (D n)) atTop (nhds (μ (⋃ n, D n))) :=
    tendsto_measure_iUnion_atTop hD_mono
  have hD_real : Tendsto (fun n => μ.real (D n)) atTop (nhds (μ.real (⋃ n, D n))) := by
    have hcomp := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, D n))).comp hD_enn
    simpa [MeasureTheory.Measure.real_def] using hcomp
  have hD_real' : Tendsto (fun n => μ.real (D n)) atTop (nhds (μ.real {ω | X ω < v})) := by
    simpa [hD_union] using hD_real
  have hFleft_le : μ.real {ω | X ω < v} ≤ 1 - p :=
    le_of_tendsto hD_real' (Filter.Eventually.of_forall fun n => le_of_lt (hD_lt_q n))
  have hge : p ≤ μ.real {ω | v ≤ X ω} := by
    have hmeas : MeasurableSet {ω | X ω < v} := hX measurableSet_Iio
    have hset : {ω | v ≤ X ω} = ({ω | X ω < v})ᶜ := by
      ext ω
      simp
    have heq : μ.real {ω | v ≤ X ω} = 1 - μ.real {ω | X ω < v} := by
      rw [hset, measureReal_compl hmeas]
      simp
    rw [heq]
    linarith
  have hle : μ.real {ω | v < X ω} ≤ p := by
    have hmeas : MeasurableSet {ω | X ω ≤ v} := hX measurableSet_Iic
    have hset : {ω | v < X ω} = ({ω | X ω ≤ v})ᶜ := by
      ext ω
      simp
    have heq : μ.real {ω | v < X ω} = 1 - μ.real {ω | X ω ≤ v} := by
      rw [hset, measureReal_compl hmeas]
      simp
    rw [heq]
    linarith
  have hC_sub_B : {ω | X ω < -l} ⊆ B := by
    intro ω hω
    have hx : X ω < -l := hω
    have hlt : l < -X ω := by linarith
    have hsq : l ^ 2 ≤ (-X ω) ^ 2 := pow_le_pow_left₀ hl_pos.le hlt.le 2
    dsimp [B]
    nlinarith [hsq]
  have hC_le : μ.real {ω | X ω < -l} ≤ τ / 4 :=
    le_trans (measureReal_mono hC_sub_B) hB_le
  have h_low : -l ≤ v := by
    by_contra hnot
    have hvlt : v < -l := lt_of_not_ge hnot
    have hmeasC : MeasurableSet {ω | X ω < -l} := hX measurableSet_Iio
    have hsetC : {ω | -l ≤ X ω} = ({ω | X ω < -l})ᶜ := by
      ext ω
      simp
    have heqC : μ.real {ω | -l ≤ X ω} = 1 - μ.real {ω | X ω < -l} := by
      rw [hsetC, measureReal_compl hmeasC]
      simp
    have hmono : μ.real {ω | -l ≤ X ω} ≤ μ.real {ω | v < X ω} := by
      have hsub : {ω | -l ≤ X ω} ⊆ {ω | v < X ω} := by
        intro ω hω
        have hx : -l ≤ X ω := hω
        dsimp
        linarith
      exact measureReal_mono hsub
    have hcomb : 1 - τ / 4 ≤ p := by
      calc
        1 - τ / 4 ≤ μ.real {ω | -l ≤ X ω} := by linarith
        _ ≤ μ.real {ω | v < X ω} := hmono
        _ ≤ p := hle
    rw [hp] at hcomb
    nlinarith [hτ_lt, hcomb]
  exact ⟨v, hge, hle, h_low⟩
  /- @proof-region region.target-node.session.1ce7922cca8119d0 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

