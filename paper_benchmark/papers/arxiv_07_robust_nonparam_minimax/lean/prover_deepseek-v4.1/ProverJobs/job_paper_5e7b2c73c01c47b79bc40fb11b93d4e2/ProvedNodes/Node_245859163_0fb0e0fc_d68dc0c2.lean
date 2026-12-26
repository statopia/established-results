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
theorem truncated_variable_second_moment_bound_0fb0e0fc : ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (hμ : IsProbabilityMeasure μ)
    (Y : Ω → ℝ) (hY_meas : Measurable Y) (hY_mem : MemLp Y 2 μ)
    (V0 : ℝ) (hV0 : 0 < V0)
    (hY_mean : ∫ ω, Y ω ∂μ = 0)
    (hY_second : ∫ ω, (Y ω) ^ 2 ∂μ ≤ V0)
    (p : ℝ) (hp : 0 < p)
    (ell : ℝ) (hell : 0 ≤ ell)
    (v : ℝ) (hv : -ell ≤ v)
    (htail : μ.real {ω : Ω | v < Y ω} ≤ p),
    let X : Ω → ℝ := fun ω => min v (max (-ell) (Y ω))
    let m : ℝ := ∫ ω, X ω ∂μ
    let D : ℝ := ∫ ω, max (Y ω - v) 0 ∂μ
    let theta : ℝ := if 0 ≤ v then (1 : ℝ) else 1 - 2 * p
    ∫ ω, (X ω - m) ^ 2 ∂μ ≤ ∫ ω, (X ω) ^ 2 ∂μ ∧
      ∫ ω, (X ω) ^ 2 ∂μ ≤ V0 - theta * D ^ 2 / p := by
  /- @proof-region region.target-node.session.b57640d13ec657f3 begin -/
  intro Ω _ μ hμ Y hY_meas hY_mem V0 hV0 hY_mean hY_second p hp ell hell v hv htail
  classical
  dsimp only
  set X : Ω → ℝ := fun ω => min v (max (-ell) (Y ω)) with hX_def
  set m : ℝ := ∫ ω, X ω ∂μ with hm_def
  set D : ℝ := ∫ ω, max (Y ω - v) 0 ∂μ with hD_def
  set theta : ℝ := if 0 ≤ v then (1 : ℝ) else 1 - 2 * p with htheta_def
  have hX_bounds : ∀ ω : Ω, -ell ≤ X ω ∧ X ω ≤ v := by
    intro ω
    rw [hX_def]
    exact ⟨le_min hv (le_max_left _ _), min_le_left _ _⟩
  have hX_meas : Measurable X := by
    rw [hX_def]
    fun_prop
  have hX_norm_bound : ∀ ω : Ω, ‖X ω‖ ≤ |v| + ell + 1 := by
    intro ω
    rw [Real.norm_eq_abs, abs_le]
    have hb := hX_bounds ω
    have hv_le_abs : v ≤ |v| := le_abs_self v
    have habs_nonneg : 0 ≤ |v| := abs_nonneg v
    constructor <;> linarith
  have hX_aes : AEStronglyMeasurable X μ := hX_meas.aestronglyMeasurable
  have hX_int : Integrable X μ :=
    Integrable.of_bound hX_aes (|v| + ell + 1) (Eventually.of_forall hX_norm_bound)
  have hX_mem : MemLp X 2 μ :=
    MemLp.of_bound hX_aes (|v| + ell + 1) (Eventually.of_forall hX_norm_bound)
  have hX2_int : Integrable (fun ω => X ω ^ 2) μ := hX_mem.integrable_sq
  have h2mX_int : Integrable (fun ω => (2 * m) * X ω) μ :=
    hX_int.const_mul (2 * m)
  have hlin_int : Integrable (fun ω => X ω ^ 2 - (2 * m) * X ω) μ :=
    hX2_int.sub h2mX_int
  have hm_const_int : Integrable (fun _ : Ω => m ^ 2) μ := integrable_const _
  have h_center_eq : ∫ ω, (X ω - m) ^ 2 ∂μ = ∫ ω, X ω ^ 2 ∂μ - m ^ 2 := by
    calc
      ∫ ω, (X ω - m) ^ 2 ∂μ
          = ∫ ω, (X ω ^ 2 - (2 * m) * X ω + m ^ 2) ∂μ := by
            congr 1
            funext ω
            ring
      _ = ∫ ω, X ω ^ 2 - (2 * m) * X ω ∂μ + ∫ ω, m ^ 2 ∂μ := by
            rw [integral_add hlin_int hm_const_int]
      _ = (∫ ω, X ω ^ 2 ∂μ - ∫ ω, (2 * m) * X ω ∂μ) + ∫ ω, m ^ 2 ∂μ := by
            rw [integral_sub hX2_int h2mX_int]
      _ = (∫ ω, X ω ^ 2 ∂μ - (2 * m) * ∫ ω, X ω ∂μ) + m ^ 2 := by
            rw [integral_const_mul]
            have hm2_integral : ∫ ω, m ^ 2 ∂μ = m ^ 2 := by
              rw [integral_const]
              simp
            rw [hm2_integral]
      _ = ∫ ω, X ω ^ 2 ∂μ - m ^ 2 := by
            have h_intX : ∫ ω, X ω ∂μ = m := hm_def.symm
            rw [h_intX]
            ring
  constructor
  · rw [h_center_eq]
    linarith [sq_nonneg m]
  · have hY_int : Integrable Y μ := hY_mem.integrable (by norm_num)
    have hY2_int : Integrable (fun ω => Y ω ^ 2) μ := hY_mem.integrable_sq
    have hYv_meas : Measurable (fun ω => Y ω - v) := hY_meas.sub measurable_const
    have hU_meas : Measurable (fun ω => max (Y ω - v) 0) := hYv_meas.max measurable_const
    have hYv_sq_int : Integrable (fun ω => (Y ω - v) ^ 2) μ := by
      have h1 : Integrable (fun ω => (2 * v) * Y ω) μ := hY_int.const_mul (2 * v)
      have h2 : Integrable (fun ω => Y ω ^ 2 - (2 * v) * Y ω) μ := hY2_int.sub h1
      have h3 : Integrable (fun ω => (Y ω ^ 2 - (2 * v) * Y ω) + v ^ 2) μ :=
        h2.add (integrable_const _)
      have heq : (fun ω => (Y ω - v) ^ 2) = fun ω => Y ω ^ 2 - (2 * v) * Y ω + v ^ 2 := by
        funext ω
        ring
      rw [heq]
      exact h3
    have hU2_int : Integrable (fun ω => (max (Y ω - v) 0) ^ 2) μ := by
      have hU2_aes : AEStronglyMeasurable (fun ω => (max (Y ω - v) 0) ^ 2) μ :=
        (by fun_prop : Measurable (fun ω => (max (Y ω - v) 0) ^ 2)).aestronglyMeasurable
      refine Integrable.mono' hYv_sq_int hU2_aes ?_
      refine Eventually.of_forall ?_
      intro ω
      have hnorm_eq : ‖(max (Y ω - v) 0) ^ 2‖ = (max (Y ω - v) 0) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hnorm_eq]
      have hpow : (max (Y ω - v) 0) ^ 2 ≤ (Y ω - v) ^ 2 := by
        by_cases h : 0 ≤ Y ω - v
        · simp [max_eq_left h]
        · have h' : Y ω - v ≤ 0 := le_of_not_ge h
          simp [max_eq_right h']
          nlinarith [sq_nonneg (Y ω - v)]
      exact hpow
    have hU_int : Integrable (fun ω => max (Y ω - v) 0) μ := by
      have hbound_int : Integrable (fun ω => (max (Y ω - v) 0) ^ 2 + 1) μ :=
        hU2_int.add (integrable_const (1 : ℝ))
      refine Integrable.mono' hbound_int hU_meas.aestronglyMeasurable ?_
      refine Eventually.of_forall ?_
      intro ω
      have hu_nonneg : 0 ≤ max (Y ω - v) 0 := le_max_right _ _
      rw [Real.norm_eq_abs, abs_of_nonneg hu_nonneg]
      nlinarith [sq_nonneg (max (Y ω - v) 0 - (1 / 2 : ℝ))]
    let B : Set Ω := Y ⁻¹' Set.Ioi v
    have hB_meas : MeasurableSet B := hY_meas (measurableSet_Ioi (a := v))
    have hU_ind : (fun ω => max (Y ω - v) 0) = B.indicator (fun ω => Y ω - v) := by
      funext ω
      by_cases h : v < Y ω
      · have hsub : 0 ≤ Y ω - v := sub_nonneg.mpr (le_of_lt h)
        simp [B, h, max_eq_left hsub]
      · have hsub : Y ω - v ≤ 0 := by linarith
        simp [B, h, max_eq_right hsub]
    have hD_eq_set : D = ∫ ω in B, (Y ω - v) ∂μ := by
      rw [hD_def, hU_ind, integral_indicator hB_meas]
    have hS_nonneg : 0 ≤ ∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ :=
      integral_nonneg (fun ω => sq_nonneg _)
    have hD_sq_le_measure :
        D ^ 2 ≤ (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) * μ.real B := by
      let g : Ω → ℝ := B.indicator (fun _ : Ω => (1 : ℝ))
      have hg_meas : Measurable g :=
        (measurable_const : Measurable (fun _ : Ω => (1 : ℝ))).indicator hB_meas
      have hg_nonneg : ∀ ω, 0 ≤ g ω := by
        intro ω
        by_cases h : ω ∈ B <;> simp [g, h]
      have hg_bound : ∀ ω, ‖g ω‖ ≤ 1 := by
        intro ω
        by_cases h : ω ∈ B <;> simp [g, h]
      have hpow2 : ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 := by
        intro x
        have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [h2, Real.rpow_natCast]
      have hU_memLp : MemLp (fun ω => max (Y ω - v) 0) (ENNReal.ofReal (2 : ℝ)) μ := by
        have h2 : MemLp (fun ω => max (Y ω - v) 0) 2 μ :=
          (memLp_two_iff_integrable_sq hU_meas.aestronglyMeasurable).mpr hU2_int
        simpa using h2
      have hg_memLp : MemLp g (ENNReal.ofReal (2 : ℝ)) μ :=
        MemLp.of_bound hg_meas.aestronglyMeasurable 1 (Eventually.of_forall hg_bound)
      have hg_sq_int : ∫ ω, g ω ^ (2 : ℝ) ∂μ = μ.real B := by
        have hg_sq : ∀ ω, g ω ^ (2 : ℝ) = g ω := by
          intro ω
          rw [hpow2]
          by_cases h : ω ∈ B <;> simp [g, h]
        simp_rw [hg_sq]
        simp [g, integral_indicator hB_meas, setIntegral_one_eq_measureReal]
      have hUg : ∀ ω, (max (Y ω - v) 0) * g ω = max (Y ω - v) 0 := by
        intro ω
        by_cases h : ω ∈ B
        · simp [g, h]
        · have hnot : ¬ v < Y ω := by simpa [B] using h
          have hz : max (Y ω - v) 0 = 0 := by
            rw [max_eq_right]
            linarith
          simp [g, h, hz]
      have hpq : (2 : ℝ).HolderConjugate 2 := by
        rw [Real.holderConjugate_iff]
        norm_num
      have hholder :=
        MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
          (Eventually.of_forall (fun ω => le_max_right (Y ω - v) 0))
          (Eventually.of_forall hg_nonneg) hU_memLp hg_memLp
      have hD_le_sqrt : D ≤ (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (μ.real B) ^ (1 / 2 : ℝ) := by
        have hUg_int :
            ∫ ω, (max (Y ω - v) 0) * g ω ∂μ = ∫ ω, (max (Y ω - v) 0) ∂μ := by
          congr 1
          funext ω
          exact hUg ω
        have hfpow_int :
            ∫ ω, (max (Y ω - v) 0) ^ (2 : ℝ) ∂μ =
              ∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ := by
          congr 1
          funext ω
          exact hpow2 _
        rw [hUg_int, hfpow_int, hg_sq_int] at hholder
        rw [hD_def]
        exact hholder
      have hq_nonneg : 0 ≤ μ.real B := ENNReal.toReal_nonneg
      have hR_nonneg :
          0 ≤ (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (μ.real B) ^ (1 / 2 : ℝ) :=
        mul_nonneg (Real.rpow_nonneg hS_nonneg (1 / 2 : ℝ))
          (Real.rpow_nonneg hq_nonneg (1 / 2 : ℝ))
      have hD_nonneg : 0 ≤ D := by
        rw [hD_def]
        exact integral_nonneg (fun ω => le_max_right (Y ω - v) 0)
      have hD_sq_le_R_sq :
          D ^ 2 ≤ ((∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (μ.real B) ^ (1 / 2 : ℝ)) ^ 2 := by
        have hdiff : 0 ≤ (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (μ.real B) ^ (1 / 2 : ℝ) - D := sub_nonneg.mpr hD_le_sqrt
        have hsum : 0 ≤ (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (μ.real B) ^ (1 / 2 : ℝ) + D := add_nonneg hR_nonneg hD_nonneg
        have hprod : 0 ≤
            ((∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
              (μ.real B) ^ (1 / 2 : ℝ) - D) *
            ((∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
              (μ.real B) ^ (1 / 2 : ℝ) + D) :=
          mul_nonneg hdiff hsum
        nlinarith
      have hR_sq :
          ((∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (μ.real B) ^ (1 / 2 : ℝ)) ^ 2 =
            (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) * μ.real B := by
        rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        rw [Real.sq_sqrt hS_nonneg, Real.sq_sqrt hq_nonneg]
      have hD_sq_le : D ^ 2 ≤ (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) * μ.real B := by
        rw [← hR_sq]
        exact hD_sq_le_R_sq
      exact hD_sq_le
    have htail_cs : D ^ 2 / p ≤ ∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ := by
      have hq_le_p : μ.real B ≤ p := by
        simpa [B] using htail
      have hSq_le_pS : (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) * μ.real B ≤
          (∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ) * p :=
        mul_le_mul_of_nonneg_left hq_le_p hS_nonneg
      have hD2_le_pS : D ^ 2 ≤ p * ∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ := by
        nlinarith
      rw [div_le_iff₀ hp]
      nlinarith
    by_cases hv_nonneg : 0 ≤ v
    · have hpoint : ∀ ω, X ω ^ 2 ≤ Y ω ^ 2 - (max (Y ω - v) 0) ^ 2 := by
        intro ω
        by_cases hlow : Y ω ≤ -ell
        · have hle_ell_v : Y ω ≤ v := by linarith
          have hXeq : X ω = -ell := by
            rw [hX_def]
            simp [hlow, min_eq_right hv]
          have hUeq : max (Y ω - v) 0 = 0 := by
            rw [max_eq_right]
            linarith
          rw [hXeq, hUeq]
          have hell_le_negY : ell ≤ -Y ω := by linarith
          have hnonneg : 0 ≤ ell := hell
          nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hell_le_negY)]
        · have hlow' : -ell < Y ω := lt_of_not_ge hlow
          by_cases hhigh : Y ω ≤ v
          · have hXeq : X ω = Y ω := by
              simp [hX_def, max_eq_right (le_of_lt hlow'), min_eq_right hhigh]
            have hUeq : max (Y ω - v) 0 = 0 := by
              rw [max_eq_right]
              linarith
            rw [hXeq, hUeq]
            simp
          · have hhigh' : v < Y ω := lt_of_not_ge hhigh
            have hXeq : X ω = v := by
              simp [hX_def, max_eq_right (le_of_lt hlow'), min_eq_left (le_of_lt hhigh')]
            have hUeq : max (Y ω - v) 0 = Y ω - v := by
              exact max_eq_left (sub_nonneg.mpr (le_of_lt hhigh'))
            rw [hXeq, hUeq]
            have hprod : 0 ≤ v * (Y ω - v) := mul_nonneg hv_nonneg (sub_nonneg.mpr (le_of_lt hhigh'))
            nlinarith
      have hRHS_int : Integrable (fun ω => Y ω ^ 2 - (max (Y ω - v) 0) ^ 2) μ :=
        hY2_int.sub hU2_int
      have hint_le : ∫ ω, X ω ^ 2 ∂μ ≤ ∫ ω, Y ω ^ 2 - (max (Y ω - v) 0) ^ 2 ∂μ :=
        integral_mono hX2_int hRHS_int hpoint
      have hint_sub : ∫ ω, Y ω ^ 2 - (max (Y ω - v) 0) ^ 2 ∂μ =
          ∫ ω, Y ω ^ 2 ∂μ - ∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ := by
        rw [integral_sub hY2_int hU2_int]
      rw [htheta_def]
      simp only [if_pos hv_nonneg]
      have hD_intU : D = ∫ ω, max (Y ω - v) 0 ∂μ := hD_def
      have hmul_one : (1 : ℝ) * D ^ 2 / p = D ^ 2 / p := by ring
      rw [hmul_one]
      have hCS_D : D ^ 2 / p ≤ ∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ := htail_cs
      linarith
    · have hv_neg : v < 0 := lt_of_not_ge hv_nonneg
      have hμ_univ_real : μ.real Set.univ = 1 := by simp
      have hBc_meas : MeasurableSet Bᶜ := hB_meas.compl
      have hq_compl : μ.real Bᶜ = 1 - μ.real B := by
        rw [measureReal_compl hB_meas, hμ_univ_real]
      have hBindY_int : Integrable (B.indicator Y) μ := hY_int.indicator hB_meas
      have hBcindY_int : Integrable (Bᶜ.indicator Y) μ := hY_int.indicator hBc_meas
      have hY_split_fun : (fun ω : Ω => Y ω) = fun ω => B.indicator Y ω + Bᶜ.indicator Y ω := by
        funext ω
        by_cases h : ω ∈ B <;> simp [h]
      have hY_split_int : ∫ ω, Y ω ∂μ =
          ∫ ω, B.indicator Y ω ∂μ + ∫ ω, Bᶜ.indicator Y ω ∂μ := by
        rw [hY_split_fun]
        exact integral_add hBindY_int hBcindY_int
      have hBY_set : ∫ ω, B.indicator Y ω ∂μ = ∫ ω in B, Y ω ∂μ :=
        integral_indicator hB_meas
      have hBcY_set : ∫ ω, Bᶜ.indicator Y ω ∂μ = ∫ ω in Bᶜ, Y ω ∂μ :=
        integral_indicator hBc_meas
      have hset_sum : (∫ ω in B, Y ω ∂μ) + (∫ ω in Bᶜ, Y ω ∂μ) = 0 := by
        rw [← hBY_set, ← hBcY_set]
        linarith [hY_split_int, hY_mean]
      have hB1d_int : Integrable (B.indicator (fun _ : Ω => (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator hB_meas
      have hBY_fun : B.indicator Y =
          fun ω => max (Y ω - v) 0 + v * B.indicator (fun _ : Ω => (1 : ℝ)) ω := by
        funext ω
        by_cases h : ω ∈ B
        · have hgt : v < Y ω := by simpa [B] using h
          have hsub : 0 ≤ Y ω - v := sub_nonneg.mpr (le_of_lt hgt)
          have hmax : max (Y ω - v) 0 = Y ω - v := max_eq_left hsub
          simp [h, hmax]
        · have hnot : ¬ v < Y ω := by simpa [B] using h
          have hsub : Y ω - v ≤ 0 := by linarith
          have hmax : max (Y ω - v) 0 = 0 := max_eq_right hsub
          simp [h, hmax]
      have hVterm_int :
          Integrable (fun ω => v * B.indicator (fun _ : Ω => (1 : ℝ)) ω) μ :=
        hB1d_int.const_mul v
      have hBY_eq : ∫ ω in B, Y ω ∂μ = D + v * μ.real B := by
        rw [← hBY_set, hBY_fun, integral_add hU_int hVterm_int]
        have hV_eval :
            ∫ ω, v * B.indicator (fun _ : Ω => (1 : ℝ)) ω ∂μ = v * μ.real B := by
          rw [integral_const_mul]
          congr 1
          rw [integral_indicator hB_meas]
          exact setIntegral_one_eq_measureReal
        rw [hD_def.symm, hV_eval]
      have hBc1d_int : Integrable (Bᶜ.indicator (fun _ : Ω => (1 : ℝ))) μ :=
        (integrable_const (1 : ℝ)).indicator hBc_meas
      have hBc_ind_le_fun :
          Bᶜ.indicator Y ≤ fun ω => v * Bᶜ.indicator (fun _ : Ω => (1 : ℝ)) ω := by
        intro ω
        by_cases h : ω ∈ Bᶜ
        · have hnot : ¬ v < Y ω := by simpa [B] using h
          have hle : Y ω ≤ v := le_of_not_gt hnot
          simp [h, hle]
        · simp [h]
      have hBc_int_le := integral_mono hBcindY_int (hBc1d_int.const_mul v) hBc_ind_le_fun
      have hBcY_le : ∫ ω in Bᶜ, Y ω ∂μ ≤ v * μ.real Bᶜ := by
        have hR_eval :
            ∫ ω, v * Bᶜ.indicator (fun _ : Ω => (1 : ℝ)) ω ∂μ = v * μ.real Bᶜ := by
          rw [integral_const_mul]
          congr 1
          rw [integral_indicator hBc_meas]
          exact setIntegral_one_eq_measureReal
        rw [← hBcY_set, ← hR_eval]
        exact hBc_int_le
      have hBcY_le' : ∫ ω in Bᶜ, Y ω ∂μ ≤ v * (1 - μ.real B) := by
        simpa [hq_compl] using hBcY_le
      have hD_ge_negv : -v ≤ D := by
        have hsum' : (D + v * μ.real B) + ∫ ω in Bᶜ, Y ω ∂μ = 0 := by
          simpa [hBY_eq] using hset_sum
        nlinarith [hsum', hBcY_le']
      have hD_pos : 0 < D := lt_of_lt_of_le (neg_pos.mpr hv_neg) hD_ge_negv
      have hU_sq_ind : (fun ω => (max (Y ω - v) 0) ^ 2) =
          B.indicator (fun ω => (Y ω - v) ^ 2) := by
        funext ω
        have h1 := congrFun hU_ind ω
        rw [h1]
        by_cases h : ω ∈ B <;> simp [h]
      have hU2_set : ∫ ω, (max (Y ω - v) 0) ^ 2 ∂μ =
          ∫ ω in B, (Y ω - v) ^ 2 ∂μ := by
        rw [hU_sq_ind, integral_indicator hB_meas]
      have hD_sq_le_qT : D ^ 2 ≤
          (∫ ω in B, (Y ω - v) ^ 2 ∂μ) * μ.real B := by
        rw [← hU2_set]
        exact hD_sq_le_measure
      have hq_nonneg : 0 ≤ μ.real B := ENNReal.toReal_nonneg
      have hq_pos : 0 < μ.real B := by
        rcases eq_or_lt_of_le hq_nonneg with hq0 | hqpos
        · exfalso
          have hzero : D ^ 2 ≤ 0 := by
            have h := hD_sq_le_qT
            rw [← hq0] at h
            simpa using h
          have hD2_pos : 0 < D ^ 2 := sq_pos_of_pos hD_pos
          linarith
        · exact hqpos
      have hT_ge : D ^ 2 / μ.real B ≤ ∫ ω in B, (Y ω - v) ^ 2 ∂μ := by
        rw [div_le_iff₀ hq_pos]
        exact hD_sq_le_qT
      have hT_ge' : (1 / μ.real B) * D ^ 2 ≤ ∫ ω in B, (Y ω - v) ^ 2 ∂μ := by
        have hdeq : D ^ 2 / μ.real B = (1 / μ.real B) * D ^ 2 := by ring
        rwa [hdeq] at hT_ge
      have hYsqv2_int : Integrable (fun ω => Y ω ^ 2 - v ^ 2) μ :=
        hY2_int.sub (integrable_const (v ^ 2))
      have hIndYsqv2_int : Integrable (B.indicator (fun ω => Y ω ^ 2 - v ^ 2)) μ :=
        hYsqv2_int.indicator hB_meas
      have hIndYv2_int : Integrable (B.indicator (fun ω => (Y ω - v) ^ 2)) μ :=
        hYv_sq_int.indicator hB_meas
      have hIndYv_int : Integrable (B.indicator (fun ω => Y ω - v)) μ := by
        simpa [hU_ind] using hU_int
      have h2vU_int :
          Integrable (fun ω => (2 * v) * B.indicator (fun ω => Y ω - v) ω) μ :=
        hIndYv_int.const_mul (2 * v)
      have hW_fun :
          B.indicator (fun ω => Y ω ^ 2 - v ^ 2) =
          fun ω => B.indicator (fun ω => (Y ω - v) ^ 2) ω +
            (2 * v) * B.indicator (fun ω => Y ω - v) ω := by
        funext ω
        by_cases h : ω ∈ B
        · simp [h]
          ring
        · simp [h]
      have hW_eq :
          ∫ ω in B, (Y ω ^ 2 - v ^ 2) ∂μ =
            ∫ ω in B, (Y ω - v) ^ 2 ∂μ + (2 * v) * D := by
        have hsetW_ind : ∫ ω, B.indicator (fun ω => Y ω ^ 2 - v ^ 2) ω ∂μ =
            ∫ ω in B, (Y ω ^ 2 - v ^ 2) ∂μ := integral_indicator hB_meas
        rw [← hsetW_ind, hW_fun, integral_add hIndYv2_int h2vU_int]
        have h1 : ∫ ω, B.indicator (fun ω => (Y ω - v) ^ 2) ω ∂μ =
            ∫ ω in B, (Y ω - v) ^ 2 ∂μ := integral_indicator hB_meas
        have h2 : ∫ ω, (2 * v) * B.indicator (fun ω => Y ω - v) ω ∂μ = (2 * v) * D := by
          rw [integral_const_mul]
          congr 1
          rw [← hU_ind, hD_def.symm]
        rw [h1, h2]
      have hnegv_mul_le : (-v) * D ≤ D * D :=
        mul_le_mul_of_nonneg_right hD_ge_negv hD_pos.le
      have h2vD_ge : -2 * D ^ 2 ≤ 2 * v * D := by
        nlinarith [hnegv_mul_le]
      have hW_ge : (1 / μ.real B - 2) * D ^ 2 ≤
          ∫ ω in B, (Y ω ^ 2 - v ^ 2) ∂μ := by
        have hcomb : (1 / μ.real B - 2) * D ^ 2 =
            (1 / μ.real B) * D ^ 2 - 2 * D ^ 2 := by ring
        nlinarith [hT_ge', h2vD_ge, hW_eq, hcomb]
      have hq_le_p : μ.real B ≤ p := by simpa [B] using htail
      have hinv_le : 1 / p ≤ 1 / μ.real B :=
        one_div_le_one_div_of_le hq_pos hq_le_p
      have hcoef_le : 1 / p - 2 ≤ 1 / μ.real B - 2 := by linarith
      have hcoef_mul : (1 / p - 2) * D ^ 2 ≤ (1 / μ.real B - 2) * D ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg D)
      have htheta_neg : theta = 1 - 2 * p := by
        rw [htheta_def]
        simp [hv_nonneg]
      have htheta_expr : theta * D ^ 2 / p = (1 / p - 2) * D ^ 2 := by
        rw [htheta_neg]
        field_simp [hp.ne']
      have hW_ge_final : theta * D ^ 2 / p ≤
          ∫ ω in B, (Y ω ^ 2 - v ^ 2) ∂μ := by
        rw [htheta_expr]
        linarith [hcoef_mul, hW_ge]
      have hpoint_neg : ∀ ω, X ω ^ 2 ≤
          Y ω ^ 2 - B.indicator (fun ω => Y ω ^ 2 - v ^ 2) ω := by
        intro ω
        by_cases hmem : ω ∈ B
        · have hgt : v < Y ω := by simpa [B] using hmem
          have hXeq : X ω = v := by
            simp [hX_def, max_eq_right (show -ell ≤ Y ω by linarith),
              min_eq_left (le_of_lt hgt)]
          have hind : B.indicator (fun ω => Y ω ^ 2 - v ^ 2) ω = Y ω ^ 2 - v ^ 2 := by
            simp [hmem]
          rw [hXeq, hind]
          nlinarith
        · have hnot : ¬ v < Y ω := by simpa [B] using hmem
          have hle_v : Y ω ≤ v := le_of_not_gt hnot
          have hind : B.indicator (fun ω => Y ω ^ 2 - v ^ 2) ω = 0 := by
            simp [hmem]
          rw [hind, sub_zero]
          by_cases hlow : Y ω ≤ -ell
          · have hXeq : X ω = -ell := by
              rw [hX_def]
              simp [hlow, min_eq_right hv]
            rw [hXeq]
            have hell_le_negY : ell ≤ -Y ω := by linarith
            nlinarith [mul_nonneg hell (sub_nonneg.mpr hell_le_negY)]
          · have hlow' : -ell < Y ω := lt_of_not_ge hlow
            have hXeq : X ω = Y ω := by
              simp [hX_def, max_eq_right (le_of_lt hlow'), min_eq_right hle_v]
            rw [hXeq]
      have hRHS_neg_int : Integrable
          (fun ω => Y ω ^ 2 - B.indicator (fun ω => Y ω ^ 2 - v ^ 2) ω) μ :=
        hY2_int.sub hIndYsqv2_int
      have hint_X_le := integral_mono hX2_int hRHS_neg_int hpoint_neg
      have hRHS_eval :
          ∫ ω, Y ω ^ 2 - B.indicator (fun ω => Y ω ^ 2 - v ^ 2) ω ∂μ =
            ∫ ω, Y ω ^ 2 ∂μ - ∫ ω in B, (Y ω ^ 2 - v ^ 2) ∂μ := by
        rw [integral_sub hY2_int hIndYsqv2_int, integral_indicator hB_meas]
      have hX2_le : ∫ ω, X ω ^ 2 ∂μ ≤
          ∫ ω, Y ω ^ 2 ∂μ - ∫ ω in B, (Y ω ^ 2 - v ^ 2) ∂μ := by
        rw [← hRHS_eval]
        exact hint_X_le
      linarith [hX2_le, hW_ge_final, hY_second]
  /- @proof-region region.target-node.session.b57640d13ec657f3 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

