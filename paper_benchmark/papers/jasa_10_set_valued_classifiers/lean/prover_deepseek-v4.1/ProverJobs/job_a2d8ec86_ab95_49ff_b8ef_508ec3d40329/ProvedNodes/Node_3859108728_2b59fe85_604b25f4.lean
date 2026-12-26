import Lean
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Vocabulary
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Base
import ProverJobs.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.ExternalNodes.Node_6515c10a3b2a6920f75d

namespace PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_a2d8ec86_ab95_49ff_b8ef_508ec3d40329.Statlib.Imported
open MeasureTheory

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory

set_option autoImplicit false in
theorem total_empirical_cdf_control_2b59fe85 : ∀ {X : Type*} [MeasurableSpace X]
    {K : ℕ} (hK : 0 < K)
    (π : Fin K → ℝ) (hπ_pos : ∀ y : Fin K, 0 < π y)
    (hπ_sum : ∑ y : Fin K, π y = 1)
    (P_y : Fin K → Measure X) (hP_y : ∀ y : Fin K, IsProbabilityMeasure (P_y y))
    (p : Fin K → X → ℝ) (hp_meas : ∀ y : Fin K, Measurable (p y)),
    ∃ N0 : ℕ, 2 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n →
      (labelSample n π P_y).real
        {ω : Fin n → X × Fin K |
          2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) <
            sSup {d : ℝ | ∃ t : ℝ,
              |(1 / (n : ℝ)) *
                  (∑ i : Fin n,
                    if p (ω i).2 (ω i).1 ≤ t then (1 : ℝ) else 0) -
                labelCDF π P_y p t| = d}} ≤
        1 / (n : ℝ) := by
  /- @proof-region region.target-node.session.e163a34a83772b75 begin -/
  intro X _ K hK π hπ_pos hπ_sum P_y hP_y p hp_meas
  refine ⟨2, le_rfl, ?_⟩
  intro n hn
  haveI hQ_prob : IsProbabilityMeasure (labelJoint π P_y) := by
    refine ⟨?_⟩
    rw [labelJoint, Measure.finset_sum_apply]
    have hterm : ∀ y : Fin K,
        (ENNReal.ofReal (π y) • ((P_y y).prod (Measure.dirac y))) Set.univ =
          ENNReal.ofReal (π y) := by
      intro y
      rw [Measure.smul_apply, smul_eq_mul, Measure.prod_apply MeasurableSet.univ]
      have hP : P_y y Set.univ = 1 := (hP_y y).measure_univ
      simp [hP]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => (hπ_pos y).le), hπ_sum]
    simp
  haveI hS_prob : IsProbabilityMeasure (labelSample n π P_y) := by
    unfold labelSample
    infer_instance
  let g : X × Fin K → ℝ := fun z => p z.2 z.1
  have hg_meas : Measurable g := by
    classical
    have h_eq : g = fun z : X × Fin K =>
        ∑ y : Fin K, if z.2 = y then p y z.1 else (0 : ℝ) := by
      funext z
      simp [g]
    rw [h_eq]
    apply Finset.measurable_sum
    intro y _
    have hpred : MeasurableSet {z : X × Fin K | z.2 = y} :=
      measurable_snd (measurableSet_singleton y)
    exact Measurable.ite hpred ((hp_meas y).comp measurable_fst) measurable_const
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  let j0 : Fin n := ⟨0, hn1⟩
  have hQ_univ : labelJoint π P_y Set.univ = 1 := hQ_prob.measure_univ
  have hcoord_map : ∀ i : Fin n,
      Measure.map (Function.eval i) (labelSample n π P_y) = labelJoint π P_y := by
    intro i
    rw [labelSample, Measure.pi_map_eval]
    simp [hQ_univ]
  let U : Fin n → (Fin n → X × Fin K) → ℝ := fun i ω => g (ω i)
  have hU_meas : ∀ i : Fin n, Measurable (U i) := by
    intro i
    exact hg_meas.comp (measurable_pi_apply i)
  have hU_iindep : ProbabilityTheory.iIndepFun U (labelSample n π P_y) := by
    have h := ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin n => labelJoint π P_y)
      (X := fun _ (z : X × Fin K) => g z)
      (fun _ => hg_meas.aemeasurable)
    simpa [U, labelSample] using h
  have hUi_map : ∀ i : Fin n,
      Measure.map (U i) (labelSample n π P_y) =
        Measure.map g (labelJoint π P_y) := by
    intro i
    change Measure.map (g ∘ Function.eval i) (labelSample n π P_y) = _
    rw [← Measure.map_map hg_meas (measurable_pi_apply i), hcoord_map i]
  have hU_ident : ∀ i : Fin n,
      ProbabilityTheory.IdentDistrib (U i) (U j0)
        (labelSample n π P_y) (labelSample n π P_y) := by
    intro i
    refine ⟨(hU_meas i).aemeasurable, (hU_meas j0).aemeasurable, ?_⟩
    rw [hUi_map i, hUi_map j0]
  have hQ_real : ∀ t : ℝ,
      (labelJoint π P_y).real {z : X × Fin K | g z ≤ t} =
        labelCDF π P_y p t := by
    intro t
    rw [Measure.real_def, labelJoint, Measure.finset_sum_apply]
    have hset_meas : MeasurableSet {z : X × Fin K | g z ≤ t} :=
      hg_meas measurableSet_Iic
    have hterm_measure : ∀ y : Fin K,
        (ENNReal.ofReal (π y) • ((P_y y).prod (Measure.dirac y)))
            {z : X × Fin K | g z ≤ t} =
          ENNReal.ofReal (π y) * P_y y {x : X | p y x ≤ t} := by
      intro y
      rw [Measure.smul_apply, smul_eq_mul]
      rw [Measure.prod_apply hset_meas]
      have hint : (fun x : X =>
          (Measure.dirac y) (Prod.mk x ⁻¹' {z : X × Fin K | g z ≤ t})) =
          ({x : X | p y x ≤ t}.indicator fun _ => (1 : ENNReal)) := by
        funext x
        by_cases hxy : p y x ≤ t
        · have hy : y ∈ {a : Fin K | p a x ≤ t} := hxy
          have hx : x ∈ {x : X | p y x ≤ t} := hxy
          simp [g, hy, hx]
        · have hy : y ∉ {a : Fin K | p a x ≤ t} := hxy
          have hx : x ∉ {x : X | p y x ≤ t} := hxy
          simp [g, hy, hx]
      have hlin : (∫⁻ x : X,
          ({x : X | p y x ≤ t}.indicator fun _ => (1 : ENNReal)) x ∂(P_y y)) =
            P_y y {x : X | p y x ≤ t} := by
        rw [lintegral_indicator_const]
        · simp
        · exact hp_meas y measurableSet_Iic
      rw [hint, hlin]
    simp_rw [hterm_measure]
    rw [ENNReal.toReal_sum]
    · rw [labelCDF]
      apply Finset.sum_congr rfl
      intro y _
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hπ_pos y).le]
      simp [labelCDFY, Measure.real_def]
    · intro y _
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top (P_y y) _)
  have hcdf : ∀ t : ℝ,
      (labelSample n π P_y).real
          {ω : Fin n → X × Fin K | U ⟨0, hn1⟩ ω ≤ t} =
        labelCDF π P_y p t := by
    intro t
    have hset_meas : MeasurableSet {z : X × Fin K | g z ≤ t} :=
      hg_meas measurableSet_Iic
    calc
      (labelSample n π P_y).real {ω : Fin n → X × Fin K | U j0 ω ≤ t}
          = (labelSample n π P_y).real
              (Function.eval j0 ⁻¹' {z : X × Fin K | g z ≤ t}) := by rfl
      _ = (Measure.map (Function.eval j0) (labelSample n π P_y)).real
              {z : X × Fin K | g z ≤ t} := by
            simp only [Measure.real_def]
            rw [Measure.map_apply (measurable_pi_apply j0) hset_meas]
      _ = (labelJoint π P_y).real {z : X × Fin K | g z ≤ t} := by
            rw [hcoord_map j0]
      _ = labelCDF π P_y p t := hQ_real t
  let η : ℝ := 2 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  have hn_real_pos : 0 < (n : ℝ) := by
    exact_mod_cast (by omega : 0 < n)
  have hn_real_gt_one : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_real_gt_one
  have hη_pos : 0 < η := by
    dsimp [η]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hlog_pos hn_real_pos))
  have hDKW := ext_dvoretzky_kiefer_wolfowitz_inequality_6515c10a
    (μ := labelSample n π P_y) (m := n) (hm := hn1) (U := U)
    hU_meas hU_iindep hU_ident η hη_pos
  have hDKW' : (labelSample n π P_y).real
      {ω : Fin n → X × Fin K |
        η < sSup {d : ℝ | ∃ t : ℝ,
          |(1 / (n : ℝ)) *
              (∑ i : Fin n, if U i ω ≤ t then (1 : ℝ) else 0) -
            labelCDF π P_y p t| = d}} ≤
      2 * Real.exp (-2 * (n : ℝ) * η ^ 2) := by
    simpa [hcdf] using hDKW
  have hη_sq : η ^ 2 = 4 * (Real.log (n : ℝ) / (n : ℝ)) := by
    dsimp [η]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_real_pos.le)]
    norm_num
  have hExponent : -2 * (n : ℝ) * η ^ 2 = -(8 * Real.log (n : ℝ)) := by
    rw [hη_sq]
    field_simp [hn_real_pos.ne']
    ring
  have hExpEq : Real.exp (-2 * (n : ℝ) * η ^ 2) = 1 / (n : ℝ) ^ 8 := by
    rw [hExponent, Real.exp_neg]
    have h8 : Real.exp (8 * Real.log (n : ℝ)) = (n : ℝ) ^ 8 := by
      rw [show (8 : ℝ) * Real.log (n : ℝ) =
          ((8 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hn_real_pos]
    rw [h8, one_div]
  have hn7 : (2 : ℝ) ≤ (n : ℝ) ^ 7 := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h2n 7
    norm_num at hpow
    linarith
  have hExpBound : 2 * Real.exp (-2 * (n : ℝ) * η ^ 2) ≤ 1 / (n : ℝ) := by
    rw [hExpEq]
    have hpow8_pos : 0 < (n : ℝ) ^ 8 := pow_pos hn_real_pos 8
    have hEq : (1 : ℝ) / (n : ℝ) = (n : ℝ) ^ 7 / (n : ℝ) ^ 8 := by
      field_simp [hn_real_pos.ne']
    rw [hEq]
    calc
      2 * (1 / (n : ℝ) ^ 8) = 2 / (n : ℝ) ^ 8 := by ring
      _ ≤ (n : ℝ) ^ 7 / (n : ℝ) ^ 8 := by
            exact div_le_div_of_nonneg_right hn7 hpow8_pos.le
  have hMain : (labelSample n π P_y).real
      {ω : Fin n → X × Fin K |
        η < sSup {d : ℝ | ∃ t : ℝ,
          |(1 / (n : ℝ)) *
              (∑ i : Fin n, if U i ω ≤ t then (1 : ℝ) else 0) -
            labelCDF π P_y p t| = d}} ≤ 1 / (n : ℝ) :=
    le_trans hDKW' hExpBound
  simpa [η, U, g] using hMain
  /- @proof-region region.target-node.session.e163a34a83772b75 end -/

end Statlib.Imported

