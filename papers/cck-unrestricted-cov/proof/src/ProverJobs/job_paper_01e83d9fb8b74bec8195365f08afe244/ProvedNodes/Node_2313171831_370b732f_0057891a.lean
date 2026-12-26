import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem bounded_phase_characteristic_decay_370b732f : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ) (hWm : Measurable W) (hPhase : ∀ᵐ ω ∂P, |W ω| ≤ (1 : ℝ) / 2),
    ‖∫ ω, Complex.exp (Complex.I * (W ω : ℂ)) ∂P‖ ≤
      Real.exp (-(ProbabilityTheory.variance W P) / 8) := by
  /- @proof-region region.target-node.session.5c7380e64c60f400 begin -/
  intro Ω _ P _ W hWm hPhase
  have hLp : MemLp W 2 P := by
    apply MemLp.of_bound hWm.aestronglyMeasurable (1 / 2)
    simpa using hPhase
  have hcos (s : ℝ) (hs : |s| ≤ 1) : Real.cos s ≤ 1 - s ^ 2 / 8 := by
    have ha : 0 ≤ |s| / 2 := by positivity
    have hb : |s| / 2 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have hc := Real.mul_le_sin ha hb
    have hd : |s| / 4 ≤ Real.sin (|s| / 2) := by
      calc
        |s| / 4 ≤ 2 / Real.pi * (|s| / 2) := by
          have hp : 0 < Real.pi := by linarith [Real.two_le_pi]
          have hp' : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
            apply (le_div_iff₀ hp).2
            linarith [Real.pi_le_four]
          calc
            |s| / 4 = (1 / 2 : ℝ) * (|s| / 2) := by ring
            _ ≤ 2 / Real.pi * (|s| / 2) := mul_le_mul_of_nonneg_right hp' ha
        _ ≤ Real.sin (|s| / 2) := hc
    have he : (|s| / 4) ^ 2 ≤ Real.sin (|s| / 2) ^ 2 := by
      gcongr
    have hf : 2 * (|s| / 2) = |s| := by ring
    have hg := Real.cos_two_mul (|s| / 2)
    rw [hf, Real.cos_abs] at hg
    have hi : Real.sin (|s| / 2) ^ 2 + Real.cos (|s| / 2) ^ 2 = 1 := by exact Real.sin_sq_add_cos_sq _
    rw [div_pow, sq_abs] at he
    nlinarith only [he, hg, hi]
  let D : Ω × Ω → ℝ := fun z => W z.1 - W z.2
  have hDm : Measurable D := (hWm.comp measurable_fst).sub (hWm.comp measurable_snd)
  have hfBound : ∀ᵐ z ∂P.prod P, |W (z : Ω × Ω).1| ≤ (1 : ℝ) / 2 :=
    measurePreserving_fst.quasiMeasurePreserving.ae hPhase
  have hsBound : ∀ᵐ z ∂P.prod P, |W (z : Ω × Ω).2| ≤ (1 : ℝ) / 2 :=
    measurePreserving_snd.quasiMeasurePreserving.ae hPhase
  have hDb : ∀ᵐ z ∂P.prod P, |D z| ≤ 1 := by
    filter_upwards [hfBound, hsBound] with z hf hs
    change |W z.1 - W z.2| ≤ 1
    have hf' := abs_le.mp hf
    have hs' := abs_le.mp hs
    exact abs_le.mpr ⟨by linarith [hf'.1, hs'.2], by linarith [hf'.2, hs'.1]⟩
  let F (s : ℝ) : ℂ := Complex.exp (Complex.I * (s : ℂ))
  have hFm : Measurable F :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.measurable_ofReal)
  have hFn (s : ℝ) : ‖F s‖ = 1 := by
    simp [F, Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im]
  have hFr (s : ℝ) : (F s).re = Real.cos s := by
    simp [F, Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  have hFD : Integrable (fun z => F (D z)) (P.prod P) := by
    apply MemLp.integrable (q := 2) (by norm_num)
    apply MemLp.of_bound (hFm.comp hDm).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun z => le_of_eq (hFn (D z)))
  let φ : ℂ := ∫ x, F (W x) ∂P
  have hFsub (s t : ℝ) : F (s - t) = F s * (starRingEnd ℂ) (F t) := by
    simp only [F, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add, Complex.ofReal_sub]
    congr 1
    ring
  have hConj : (∫ x, (starRingEnd ℂ) (F (W x)) ∂P) = (starRingEnd ℂ) φ := by
    simpa only [Complex.conjCLE_apply] using
      (Complex.conjCLE.integral_comp_comm (μ := P) (fun x => F (W x)))
  have hSymm : (∫ z, F (D z) ∂P.prod P) = (Complex.normSq φ : ℂ) := by
    calc
      (∫ z, F (D z) ∂P.prod P) =
          ∫ z : Ω × Ω, F (W z.1) * (starRingEnd ℂ) (F (W z.2)) ∂P.prod P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun z => hFsub (W z.1) (W z.2))
      _ = φ * (∫ x, (starRingEnd ℂ) (F (W x)) ∂P) :=
        integral_prod_mul (fun x => F (W x)) (fun x => (starRingEnd ℂ) (F (W x)))
      _ = (Complex.normSq φ : ℂ) := by rw [hConj, Complex.mul_conj]
  have hRe : (∫ z, Real.cos (D z) ∂P.prod P) = ‖φ‖ ^ 2 := by
    have h := Complex.reCLM.integral_comp_comm hFD
    simpa only [Complex.reCLM_apply, hFr, hSymm, Complex.ofReal_re, Complex.sq_norm] using h
  have hWi : Integrable W P := hLp.integrable (by norm_num)
  have hW2 : Integrable (fun x => W x ^ 2) P := hLp.integrable_sq
  have hA : Integrable (fun z : Ω × Ω => W z.1 ^ 2) (P.prod P) :=
    measurePreserving_fst.integrable_comp_of_integrable hW2
  have hB : Integrable (fun z : Ω × Ω => W z.2 ^ 2) (P.prod P) :=
    measurePreserving_snd.integrable_comp_of_integrable hW2
  have hC : Integrable (fun z : Ω × Ω => W z.1 * W z.2) (P.prod P) := hWi.mul_prod hWi
  have hExpand : (fun z => D z ^ 2) =
      fun z : Ω × Ω => (W z.1 ^ 2 + W z.2 ^ 2) - 2 * (W z.1 * W z.2) := by
    funext z
    dsimp [D]
    ring
  have hD2 : Integrable (fun z => D z ^ 2) (P.prod P) := by
    rw [hExpand]
    exact (hA.add hB).sub (hC.const_mul 2)
  have hDVar : (∫ z, D z ^ 2 ∂P.prod P) = 2 * variance W P := by
    have hAB : Integrable (fun z : Ω × Ω => W z.1 ^ 2 + W z.2 ^ 2) (P.prod P) := hA.add hB
    rw [hExpand, integral_sub hAB (hC.const_mul 2), integral_add hA hB,
      integral_const_mul, integral_prod_mul,
      integral_fun_fst (fun x => W x ^ 2), integral_fun_snd (fun x => W x ^ 2),
      probReal_univ, one_smul, variance_eq_sub hLp]
    change (∫ x, W x ^ 2 ∂P) + (∫ x, W x ^ 2 ∂P) - 2 * ((∫ x, W x ∂P) * (∫ x, W x ∂P)) =
      2 * ((∫ x, W x ^ 2 ∂P) - (∫ x, W x ∂P) ^ 2)
    ring
  have hCosi : Integrable (fun z => Real.cos (D z)) (P.prod P) := by
    simpa only [Complex.reCLM_apply, hFr] using (Complex.reCLM.integrable_comp hFD)
  have hOne : Integrable (fun _ : Ω × Ω => (1 : ℝ)) (P.prod P) := integrable_const 1
  have hBound : ‖φ‖ ^ 2 ≤ 1 - variance W P / 4 := by
    rw [← hRe]
    calc
      (∫ z, Real.cos (D z) ∂P.prod P) ≤ ∫ z, 1 - D z ^ 2 / 8 ∂P.prod P := by
        apply integral_mono_ae hCosi (hOne.sub (hD2.div_const 8))
        filter_upwards [hDb] with z hz
        exact hcos (D z) hz
      _ = 1 - variance W P / 4 := by
        rw [integral_sub hOne (hD2.div_const 8), integral_const, probReal_univ,
          one_smul, integral_div, hDVar]
        ring
  let a : ℝ := -(variance W P) / 8
  have hSq : ‖φ‖ ^ 2 ≤ Real.exp a ^ 2 := by
    calc
      ‖φ‖ ^ 2 ≤ 1 - variance W P / 4 := hBound
      _ = (a + a) + 1 := by dsimp [a]; ring
      _ ≤ Real.exp (a + a) := Real.add_one_le_exp _
      _ = Real.exp a ^ 2 := by rw [Real.exp_add, pow_two]
  change ‖φ‖ ≤ Real.exp a
  nlinarith [norm_nonneg φ, Real.exp_pos a]
  /- @proof-region region.target-node.session.5c7380e64c60f400 end -/

end Statlib.Imported

