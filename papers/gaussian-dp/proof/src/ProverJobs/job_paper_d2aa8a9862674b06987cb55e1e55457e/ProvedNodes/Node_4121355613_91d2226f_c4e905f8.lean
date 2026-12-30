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
theorem tradeoff_zero_continuity_91d2226f : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q],
    ContinuousWithinAt (tradeOff P Q) (Set.Icc (0 : ℝ) 1) 0 := by
  /- @proof-region region.target-node.session.71cbae504ee85adc begin -/
  intro Ω _ P Q _ _
  let μ : Measure Ω := P + Q
  let p : Ω → ENNReal := Measure.rnDeriv P μ
  have hPμ : P ≪ μ := by
    intro s hs
    have hle : P s ≤ μ s := by
      simp [μ]
    rw [hs] at hle
    exact le_antisymm hle (zero_le _)
  have hQμ : Q ≪ μ := by
    intro s hs
    have hle : Q s ≤ μ s := by
      simp [μ]
    rw [hs] at hle
    exact le_antisymm hle (zero_le _)
  have hpMeas : Measurable p := Measure.measurable_rnDeriv P μ
  have hpFin : ∀ᵐ x ∂μ, p x < ⊤ := Measure.rnDeriv_lt_top P μ
  have hwith : μ.withDensity p = P := Measure.withDensity_rnDeriv_eq P μ hPμ
  have hpInt (g : Ω → ℝ) :
      ∫ ω, g ω ∂P = ∫ ω, (p ω).toReal • g ω ∂μ := by
    rw [← hwith]
    exact integral_withDensity_eq_integral_toReal_smul hpMeas hpFin g
  let N : Set Ω := {x | p x = 0}
  have hNmeas : MeasurableSet N := hpMeas (measurableSet_singleton 0)
  have hP_N_toReal : (P N).toReal = 0 := by
    have h := Statlib.HypothesisTesting.measure_eq_integral_indicator (μ := P) (s := N) hNmeas
    rw [hpInt (N.indicator fun _ => (1 : ℝ))] at h
    have hfun : (fun ω => (p ω).toReal • (N.indicator fun _ => (1 : ℝ)) ω) = 0 := by
      funext ω
      by_cases hω : p ω = 0
      · simp [N, hω]
      · have hω' : ω ∉ N := by simp [N, hω]
        simp [Set.indicator_of_notMem hω']
    rw [hfun] at h
    simpa using h
  have hPN : P N = 0 := by
    have htop : P N ≠ ⊤ := measure_ne_top P N
    exact ((ENNReal.toReal_eq_zero_iff (P N)).mp hP_N_toReal).resolve_right htop
  have integrable_unit (ν : Measure Ω) [IsProbabilityMeasure ν] {φ : Ω → ℝ}
      (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
      Integrable φ ν := by
    refine Integrable.of_bound hφ.aestronglyMeasurable 1 ?_
    filter_upwards with x
    simpa [Real.norm_eq_abs, abs_of_nonneg (h0 x)] using h1 x
  have integral_Q_bounds {φ : Ω → ℝ} (hφ : Measurable φ)
      (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
      0 ≤ ∫ x, φ x ∂Q ∧ ∫ x, φ x ∂Q ≤ 1 := by
    constructor
    · exact integral_nonneg h0
    · have hφint : Integrable φ Q := integrable_unit Q hφ h0 h1
      have h1int : Integrable (fun _ : Ω => (1 : ℝ)) Q :=
        Integrable.of_bound measurable_const.aestronglyMeasurable 1 (Filter.Eventually.of_forall (by simp))
      have hle : ∫ x, φ x ∂Q ≤ ∫ x, (fun _ : Ω => (1 : ℝ)) x ∂Q :=
        integral_mono hφint h1int h1
      simpa using hle
  let gN : Ω → ℝ := N.indicator (fun _ => (1 : ℝ))
  have hgNmeas : Measurable gN := measurable_const.indicator hNmeas
  have hgN0 : ∀ ω, 0 ≤ gN ω := by
    intro ω
    by_cases hω : ω ∈ N
    · simp [gN, Set.indicator_of_mem hω]
    · simp [gN, Set.indicator_of_notMem hω]
  have hgN1 : ∀ ω, gN ω ≤ 1 := by
    intro ω
    by_cases hω : ω ∈ N
    · simp [gN, Set.indicator_of_mem hω]
    · simp [gN, Set.indicator_of_notMem hω]
  have hgN_intP : ∫ ω, gN ω ∂P = 0 := by
    have h := Statlib.HypothesisTesting.measure_eq_integral_indicator (μ := P) (s := N) hNmeas
    dsimp [gN]
    rw [← h, hPN]
    simp
  have hgN_intQ : ∫ ω, gN ω ∂Q = (Q N).toReal := by
    simpa [gN] using (Statlib.HypothesisTesting.measure_eq_integral_indicator (μ := Q) (s := N) hNmeas).symm
  have hT0 : tradeOff P Q 0 = 1 - (Q N).toReal := by
    let S : Set ℝ := {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
      (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
      (∫ ω, φ ω ∂P) ≤ 0 ∧
      y = 1 - ∫ ω, φ ω ∂Q}
    have hmemN : (1 - (Q N).toReal) ∈ S := by
      refine ⟨gN, hgNmeas, fun ω => ⟨hgN0 ω, hgN1 ω⟩, ?_, ?_⟩
      · simpa [hgN_intP]
      · rw [hgN_intQ]
    have hnonempty : S.Nonempty := ⟨_, hmemN⟩
    have hbdd : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro y ⟨φ, hφ, hb, -, hy⟩
      have hq := integral_Q_bounds hφ (fun x => (hb x).1) (fun x => (hb x).2)
      rw [hy]
      linarith [hq.2]
    change sInf S = 1 - (Q N).toReal
    apply le_antisymm
    · exact csInf_le hbdd hmemN
    · apply le_csInf hnonempty
      rintro y ⟨φ, hφ, hb, hPfeas, hy⟩
      have hPnonneg : 0 ≤ ∫ ω, φ ω ∂P := integral_nonneg (fun x => (hb x).1)
      have hPzero : ∫ ω, φ ω ∂P = 0 := le_antisymm hPfeas hPnonneg
      have hφintP : Integrable φ P := integrable_unit P hφ (fun x => (hb x).1) (fun x => (hb x).2)
      have hφae : φ =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => (hb x).1) hφintP).mp hPzero
      let Z : Set Ω := {x | φ x ≠ 0}
      have hZmeas : MeasurableSet Z := by
        have hz0 : MeasurableSet {x : Ω | φ x = 0} := hφ (measurableSet_singleton 0)
        exact hz0.compl
      have hPZ : P Z = 0 := by
        apply (measure_eq_zero_iff_ae_notMem).mpr
        filter_upwards [hφae] with x hx
        simp [Z, hx]
      let gZ : Ω → ENNReal := Z.indicator (fun _ => (1 : ENNReal))
      have hgZmeas : Measurable gZ := measurable_const.indicator hZmeas
      have hPZ_lin : ∫⁻ x, gZ x ∂P = 0 := by
        have h := lintegral_indicator_one (μ := P) (s := Z) hZmeas
        rw [hPZ] at h
        simpa [gZ] using h
      have hlin := lintegral_withDensity_eq_lintegral_mul μ hpMeas hgZmeas
      rw [hwith] at hlin
      have hLμ : ∫⁻ x, (p * gZ) x ∂μ = 0 := by
        rw [← hlin]
        exact hPZ_lin
      have hprodMeas : Measurable (p * gZ) := hpMeas.mul hgZmeas
      have hprodZero : (p * gZ) =ᵐ[μ] 0 := (lintegral_eq_zero_iff hprodMeas).mp hLμ
      have hμ_ZN : μ (Z ∩ Nᶜ) = 0 := by
        apply (measure_eq_zero_iff_ae_notMem).mpr
        filter_upwards [hprodZero] with x hx hmem
        have hZx : x ∈ Z := hmem.1
        have hxnotN : x ∉ N := hmem.2
        have hpne : p x ≠ 0 := by simpa [N] using hxnotN
        have hprod : p x * gZ x = p x := by
          simp [gZ, Set.indicator_of_mem hZx]
        have hx' : (p * gZ) x = 0 := hx
        change p x * gZ x = 0 at hx'
        rw [hprod] at hx'
        exact hpne hx'
      have hQ_ZN : Q (Z ∩ Nᶜ) = 0 := hQμ hμ_ZN
      have hnotZN : ∀ᵐ x ∂Q, x ∉ Z ∩ Nᶜ :=
        (measure_eq_zero_iff_ae_notMem).mp hQ_ZN
      have hφintQ : Integrable φ Q := integrable_unit Q hφ (fun x => (hb x).1) (fun x => (hb x).2)
      have hgNintQ : Integrable gN Q := integrable_unit Q hgNmeas hgN0 hgN1
      have hle_ae : φ ≤ᵐ[Q] gN := by
        filter_upwards [hnotZN] with x hx
        by_cases hxN : x ∈ N
        · have hgx : gN x = 1 := by simp [gN, Set.indicator_of_mem hxN]
          rw [hgx]
          exact (hb x).2
        · have hxnotZ : x ∉ Z := by
            intro hxZ
            exact hx ⟨hxZ, hxN⟩
          have hφx : φ x = 0 := by simpa [Z] using hxnotZ
          have hgx : gN x = 0 := by simp [gN, Set.indicator_of_notMem hxN]
          rw [hφx, hgx]
      have hIntLe : ∫ x, φ x ∂Q ≤ ∫ x, gN x ∂Q :=
        integral_mono_ae hφintQ hgNintQ hle_ae
      rw [hy]
      linarith [hIntLe, hgN_intQ]
  let feasible : ℝ → Set ℝ := fun α => {y : ℝ | ∃ φ : Ω → ℝ, Measurable φ ∧
    (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
    (∫ ω, φ ω ∂P) ≤ α ∧ y = 1 - ∫ ω, φ ω ∂Q}
  have hf_nonempty : ∀ α, 0 ≤ α → (feasible α).Nonempty := by
    intro α hα
    refine ⟨1, (fun _ : Ω => (0 : ℝ)), measurable_const, ?_, ?_, ?_⟩
    · intro ω
      norm_num
    · simp [hα]
    · simp
  have hf_bdd : ∀ α, BddBelow (feasible α) := by
    intro α
    refine ⟨0, ?_⟩
    rintro y ⟨φ, hφ, hb, -, hy⟩
    have hq := integral_Q_bounds hφ (fun x => (hb x).1) (fun x => (hb x).2)
    rw [hy]
    linarith [hq.2]
  have hAnti : ∀ α, 0 ≤ α → tradeOff P Q α ≤ tradeOff P Q 0 := by
    intro α hα
    change sInf (feasible α) ≤ sInf (feasible 0)
    have hsub : feasible 0 ⊆ feasible α := by
      rintro y ⟨φ, hφ, hb, hP, hy⟩
      exact ⟨φ, hφ, hb, le_trans hP hα, hy⟩
    apply le_csInf (hf_nonempty 0 le_rfl)
    intro y hy
    exact csInf_le (hf_bdd α) (hsub hy)
  have h_abs_zero : ∀ B : Set Ω, MeasurableSet B → P B = 0 → Q (B ∩ Nᶜ) = 0 := by
    intro B hB hPB
    let gB : Ω → ENNReal := B.indicator (fun _ => (1 : ENNReal))
    have hgBmeas : Measurable gB := measurable_const.indicator hB
    have hPBlin : ∫⁻ x, gB x ∂P = 0 := by
      have h := lintegral_indicator_one (μ := P) (s := B) hB
      rw [hPB] at h
      simpa [gB] using h
    have hlin := lintegral_withDensity_eq_lintegral_mul μ hpMeas hgBmeas
    rw [hwith] at hlin
    have hLμ : ∫⁻ x, (p * gB) x ∂μ = 0 := by
      rw [← hlin]
      exact hPBlin
    have hprodZero : (p * gB) =ᵐ[μ] 0 :=
      (lintegral_eq_zero_iff (hpMeas.mul hgBmeas)).mp hLμ
    have hμBN : μ (B ∩ Nᶜ) = 0 := by
      apply (measure_eq_zero_iff_ae_notMem).mpr
      filter_upwards [hprodZero] with x hx hmem
      have hBx : x ∈ B := hmem.1
      have hxnotN : x ∉ N := hmem.2
      have hpne : p x ≠ 0 := by simpa [N] using hxnotN
      have hprod : p x * gB x = p x := by
        simp [gB, Set.indicator_of_mem hBx]
      have hx' : (p * gB) x = 0 := hx
      change p x * gB x = 0 at hx'
      rw [hprod] at hx'
      exact hpne hx'
    exact hQμ hμBN
  have h_absCont : ∀ η > 0, ∃ δ > 0, ∀ B : Set Ω, MeasurableSet B →
      (P B).toReal < δ → (Q (B ∩ Nᶜ)).toReal < η := by
    intro η hη
    by_contra h
    push_neg at h
    let δn : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
    have hδnpos : ∀ n, 0 < δn n := fun n => pow_pos (by norm_num) _
    choose B hB using fun n => h (δn n) (hδnpos n)
    have hBmeas : ∀ n, MeasurableSet (B n) := fun n => (hB n).1
    have hPB : ∀ n, (P (B n)).toReal < δn n := fun n => (hB n).2.1
    have hQB : ∀ n, η ≤ (Q (B n ∩ Nᶜ)).toReal := fun n => (hB n).2.2
    let r : ENNReal := (2 : ENNReal)⁻¹
    have hPBen : ∀ j, P (B j) ≤ r ^ (j + 1) := by
      intro j
      calc
        P (B j) = ENNReal.ofReal ((P (B j)).toReal) :=
          (ENNReal.ofReal_toReal (measure_ne_top P (B j))).symm
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 1)) :=
          ENNReal.ofReal_le_ofReal (le_of_lt (hPB j))
        _ = r ^ (j + 1) := by
          have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = r := by
            dsimp [r]
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
            norm_num
          rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2), hhalf]
    let C : ℕ → Set Ω := fun n => ⋃ k : ℕ, B (n + k)
    have hCmeas : ∀ n, MeasurableSet (C n) :=
      fun n => MeasurableSet.iUnion (fun k => hBmeas (n + k))
    have hCanti : Antitone C := by
      intro m n hmn x hx
      simp [C] at hx ⊢
      rcases hx with ⟨k, hk⟩
      refine ⟨n - m + k, ?_⟩
      have hn : m + (n - m + k) = n + k := by omega
      rw [hn]
      exact hk
    have hPCn_le : ∀ n, P (C n) ≤ r ^ n := by
      intro n
      have hUnion : P (C n) ≤ ∑' k : ℕ, P (B (n + k)) := by
        simpa [C] using measure_iUnion_le (μ := P) (fun k : ℕ => B (n + k))
      have hsumle : (∑' k : ℕ, P (B (n + k))) ≤ ∑' k : ℕ, r ^ (n + k + 1) := by
        exact ENNReal.tsum_le_tsum (fun k => hPBen (n + k))
      have hgeom : (∑' k : ℕ, r ^ (n + k + 1)) = r ^ n := by
        calc
          (∑' k : ℕ, r ^ (n + k + 1)) = ∑' k : ℕ, r ^ (n + 1) * r ^ k := by
            apply tsum_congr
            intro k
            rw [← pow_add]
            congr 1
            omega
          _ = r ^ (n + 1) * (∑' k : ℕ, r ^ k) := by
            rw [ENNReal.tsum_mul_left]
          _ = r ^ (n + 1) * 2 := by
            have htwo : (∑' k : ℕ, r ^ k) = 2 := by
              simpa [r] using ENNReal.tsum_geometric_two
            rw [htwo]
          _ = r ^ n := by
            rw [pow_succ, mul_assoc]
            have hr2 : r * 2 = 1 := by
              dsimp [r]
              exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
            rw [hr2, mul_one]
      calc
        P (C n) ≤ ∑' k : ℕ, P (B (n + k)) := hUnion
        _ ≤ ∑' k : ℕ, r ^ (n + k + 1) := hsumle
        _ = r ^ n := hgeom
    let Cint : Set Ω := ⋂ n : ℕ, C n
    have hCintmeas : MeasurableSet Cint := MeasurableSet.iInter (fun n => hCmeas n)
    have hPCint_le : ∀ n, P Cint ≤ r ^ n := by
      intro n
      have hsub : Cint ⊆ C n := by
        intro x hx
        exact Set.mem_iInter.mp hx n
      exact le_trans (measure_mono hsub) (hPCn_le n)
    have hPCint_real : ∀ n, (P Cint).toReal ≤ (1 / 2 : ℝ) ^ n := by
      intro n
      have hrn_ne : r ^ n ≠ ⊤ := ENNReal.pow_ne_top (by dsimp [r]; norm_num)
      have hb := ENNReal.toReal_mono hrn_ne (hPCint_le n)
      simpa [r] using hb
    have htend : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hPCint_toReal : (P Cint).toReal = 0 := by
      have hle : (P Cint).toReal ≤ 0 :=
        ge_of_tendsto htend (Filter.Eventually.of_forall hPCint_real)
      exact le_antisymm hle ENNReal.toReal_nonneg
    have hPCint_zero : P Cint = 0 := by
      have htop : P Cint ≠ ⊤ := measure_ne_top P Cint
      exact ((ENNReal.toReal_eq_zero_iff (P Cint)).mp hPCint_toReal).resolve_right htop
    let A : ℕ → Set Ω := fun n => C n ∩ Nᶜ
    have hAmeas : ∀ n, MeasurableSet (A n) :=
      fun n => (hCmeas n).inter hNmeas.compl
    have hAanti : Antitone A := by
      intro m n hmn x hx
      exact ⟨hCanti hmn hx.1, hx.2⟩
    have hQlim : Filter.Tendsto (fun n => Q (A n)) Filter.atTop (nhds (Q (⋂ n, A n))) :=
      tendsto_measure_iInter_atTop (μ := Q) (s := A)
        (fun n => (hAmeas n).nullMeasurableSet) hAanti
        ⟨0, measure_ne_top Q (A 0)⟩
    have hAineq : ∀ n, ENNReal.ofReal η ≤ Q (A n) := by
      intro n
      have hxsub : B n ∩ Nᶜ ⊆ A n := by
        intro x hx
        refine ⟨?_, hx.2⟩
        simp [C]
        exact ⟨0, by simpa using hx.1⟩
      have hmeasLE : Q (B n ∩ Nᶜ) ≤ Q (A n) := measure_mono hxsub
      have hrealLE : (Q (B n ∩ Nᶜ)).toReal ≤ (Q (A n)).toReal :=
        ENNReal.toReal_mono (measure_ne_top Q (A n)) hmeasLE
      have hηle : η ≤ (Q (A n)).toReal := le_trans (hQB n) hrealLE
      calc
        ENNReal.ofReal η ≤ ENNReal.ofReal ((Q (A n)).toReal) :=
          ENNReal.ofReal_le_ofReal hηle
        _ = Q (A n) := ENNReal.ofReal_toReal (measure_ne_top Q (A n))
    have hQge_inter : ENNReal.ofReal η ≤ Q (⋂ n, A n) :=
      ge_of_tendsto hQlim (Filter.Eventually.of_forall hAineq)
    have hInterEq : (⋂ n : ℕ, A n) = Cint ∩ Nᶜ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_inter_iff, A, Cint]
      constructor
      · intro hx
        exact ⟨fun i => (hx i).1, (hx 0).2⟩
      · intro hx i
        exact ⟨hx.1 i, hx.2⟩
    have hQge : ENNReal.ofReal η ≤ Q (Cint ∩ Nᶜ) := by
      simpa [hInterEq] using hQge_inter
    have hQzero : Q (Cint ∩ Nᶜ) = 0 := h_abs_zero Cint hCintmeas hPCint_zero
    rw [hQzero] at hQge
    have hpos : (0 : ENNReal) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη
    exact (not_le_of_gt hpos) hQge
  have hnear : ∀ α η : ℝ, 0 ≤ α → 0 < η →
      ∃ φ : Ω → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧ 1 - ∫ ω, φ ω ∂Q < tradeOff P Q α + η := by
    intro α η hα hη
    have hlt : sInf (feasible α) < sInf (feasible α) + η := lt_add_of_pos_right _ hη
    obtain ⟨y, hy, hylt⟩ := exists_lt_of_csInf_lt (hf_nonempty α hα) hlt
    rcases hy with ⟨φ, hφ, hb, hP, hy_eq⟩
    refine ⟨φ, hφ, hb, hP, ?_⟩
    have hylt' : y < tradeOff P Q α + η := by simpa [tradeOff, feasible] using hylt
    rw [hy_eq] at hylt'
    exact hylt'
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let η : ℝ := ε / 4
  have hηpos : 0 < η := by dsimp [η]; linarith
  obtain ⟨δac, hδacpos, hδac⟩ := h_absCont η hηpos
  let δ : ℝ := min 1 (η * δac)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min zero_lt_one (mul_pos hηpos hδacpos)
  refine ⟨δ, hδpos, ?_⟩
  intro α hα hdist
  have hα0 : 0 ≤ α := hα.1
  have hdist' : |α| < δ := by simpa [Real.dist_eq] using hdist
  have hαlt : α < η * δac := by
    have h1 : α < δ := by simpa [abs_of_nonneg hα0] using hdist'
    exact lt_of_lt_of_le h1 (by dsimp [δ]; exact min_le_right _ _)
  obtain ⟨φ, hφ, hb, hPfeas, hclose⟩ := hnear α η hα0 hηpos
  let S : Set Ω := {x | η < φ x}
  have hSmeas : MeasurableSet S := hφ measurableSet_Ioi
  have hφintP : Integrable φ P := integrable_unit P hφ (fun x => (hb x).1) (fun x => (hb x).2)
  have hφintQ : Integrable φ Q := integrable_unit Q hφ (fun x => (hb x).1) (fun x => (hb x).2)
  have hSintP : Integrable (fun x => (S.indicator fun _ => (1 : ℝ)) x) P := by
    refine integrable_unit P (measurable_const.indicator hSmeas) ?_ ?_
    · intro x
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · intro x
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
  have hpoint_markov : ∀ x, (S.indicator fun _ => (1 : ℝ)) x ≤ (1 / η) * φ x := by
    intro x
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
      have hφx : η < φ x := hx
      have hinv : 0 < η⁻¹ := inv_pos.mpr hηpos
      have hmul : η⁻¹ * η < η⁻¹ * φ x := mul_lt_mul_of_pos_left hφx hinv
      have hηne : η ≠ 0 := hηpos.ne'
      exact le_of_lt (by simpa [one_div, inv_mul_cancel₀ hηne] using hmul)
    · simp [Set.indicator_of_notMem hx]
      exact mul_nonneg (le_of_lt (inv_pos.mpr hηpos)) (hb x).1
  have hRHSintP : Integrable (fun x => (1 / η) * φ x) P := hφintP.const_mul (1 / η)
  have hMarkov_int := integral_mono hSintP hRHSintP hpoint_markov
  have hSreal : ∫ x, (S.indicator fun _ => (1 : ℝ)) x ∂P = (P S).toReal :=
    (Statlib.HypothesisTesting.measure_eq_integral_indicator (μ := P) (s := S) hSmeas).symm
  have hRHSint : ∫ x, (1 / η) * φ x ∂P = (1 / η) * ∫ x, φ x ∂P := by
    simpa [one_div] using integral_const_mul η⁻¹ φ (μ := P)
  rw [hSreal, hRHSint] at hMarkov_int
  have hMarkov_le : (P S).toReal ≤ (1 / η) * α :=
    le_trans hMarkov_int (mul_le_mul_of_nonneg_left hPfeas (le_of_lt (one_div_pos.mpr hηpos)))
  have hdivlt : (1 / η) * α < δac := by
    calc
      (1 / η) * α < (1 / η) * (η * δac) :=
        mul_lt_mul_of_pos_left hαlt (one_div_pos.mpr hηpos)
      _ = δac := by field_simp [hηpos.ne']
  have hPSlt : (P S).toReal < δac := lt_of_le_of_lt hMarkov_le hdivlt
  have hQSlt : (Q (S ∩ Nᶜ)).toReal < η := hδac S hSmeas hPSlt
  let D : Set Ω := S ∩ Nᶜ
  have hDmeas : MeasurableSet D := hSmeas.inter hNmeas.compl
  let gη : Ω → ℝ := fun x => gN x + η + D.indicator (fun _ => (1 : ℝ)) x
  have hφle : ∀ x, φ x ≤ gη x := by
    intro x
    dsimp [gη]
    by_cases hxN : x ∈ N
    · have hgnx : gN x = 1 := by simp [gN, Set.indicator_of_mem hxN]
      have hDnonneg : 0 ≤ D.indicator (fun _ => (1 : ℝ)) x := by
        by_cases hxD : x ∈ D
        · simp [Set.indicator_of_mem hxD]
        · simp [Set.indicator_of_notMem hxD]
      rw [hgnx]
      linarith [(hb x).2, hηpos.le, hDnonneg]
    · have hgnx : gN x = 0 := by simp [gN, Set.indicator_of_notMem hxN]
      rw [hgnx]
      by_cases hxS : x ∈ S
      · have hxD : x ∈ D := ⟨hxS, hxN⟩
        have hDind : D.indicator (fun _ => (1 : ℝ)) x = 1 := by simp [Set.indicator_of_mem hxD]
        rw [hDind]
        linarith [(hb x).2, hηpos.le]
      · have hφleη : φ x ≤ η := le_of_not_gt hxS
        have hxnotD : x ∉ D := by
          intro hxD
          exact hxS hxD.1
        have hDind : D.indicator (fun _ => (1 : ℝ)) x = 0 := by simp [Set.indicator_of_notMem hxnotD]
        rw [hDind]
        linarith
  have hintgNQ : Integrable gN Q := integrable_unit Q hgNmeas hgN0 hgN1
  have hintConst : Integrable (fun _ : Ω => η) Q :=
    Integrable.of_bound measurable_const.aestronglyMeasurable |η| (Filter.Eventually.of_forall (by simp))
  have hintDind : Integrable (fun x => (D.indicator fun _ => (1 : ℝ)) x) Q := by
    refine integrable_unit Q (measurable_const.indicator hDmeas) ?_ ?_
    · intro x
      by_cases hx : x ∈ D
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    · intro x
      by_cases hx : x ∈ D
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
  have hintSum1 : Integrable (fun x => gN x + η) Q := hintgNQ.add hintConst
  have hintgη : Integrable gη Q := by
    simpa [gη] using hintSum1.add hintDind
  have hIntgη := integral_mono hφintQ hintgη hφle
  have hIntgη_eq : ∫ x, gη x ∂Q = (Q N).toReal + η + (Q D).toReal := by
    have hConstInt : ∫ _ : Ω, η ∂Q = η := by simp
    have hInner : ∫ x, (gN x + η) ∂Q = ∫ x, gN x ∂Q + η := by
      have h := integral_add hintgNQ hintConst
      rw [hConstInt] at h
      exact h
    have hDint : ∫ x, (D.indicator fun _ => (1 : ℝ)) x ∂Q = (Q D).toReal :=
      (Statlib.HypothesisTesting.measure_eq_integral_indicator (μ := Q) (s := D) hDmeas).symm
    have hOut : ∫ x, gη x ∂Q =
        ∫ x, (gN x + η) ∂Q + ∫ x, (D.indicator fun _ => (1 : ℝ)) x ∂Q := by
      simpa [gη] using integral_add hintSum1 hintDind
    rw [hOut, hInner, hgN_intQ, hDint]
  have hIntQlt : ∫ x, φ x ∂Q < (Q N).toReal + 2 * η := by
    have hD_eq : (Q D).toReal = (Q (S ∩ Nᶜ)).toReal := rfl
    rw [hIntgη_eq] at hIntgη
    rw [hD_eq] at hIntgη
    linarith [hIntgη, hQSlt]
  have hTanti := hAnti α hα0
  have hTlow : 1 - (Q N).toReal - 3 * η < tradeOff P Q α := by
    linarith [hclose, hIntQlt]
  have hdiff_upper : tradeOff P Q α - tradeOff P Q 0 ≤ 0 := by
    linarith [hTanti]
  have hdiff_lower : -ε < tradeOff P Q α - tradeOff P Q 0 := by
    dsimp [η] at hTlow
    linarith [hTlow, hT0]
  have habs : |tradeOff P Q α - tradeOff P Q 0| < ε := abs_lt.mpr ⟨hdiff_lower, by linarith⟩
  simpa [Real.dist_eq] using habs
  /- @proof-region region.target-node.session.71cbae504ee85adc end -/

end Statlib.Imported

