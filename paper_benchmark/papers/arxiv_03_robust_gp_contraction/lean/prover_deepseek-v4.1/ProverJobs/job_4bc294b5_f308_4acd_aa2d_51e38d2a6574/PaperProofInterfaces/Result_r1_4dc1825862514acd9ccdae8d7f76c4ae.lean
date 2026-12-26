import Lean
import ProverJobs.job_paper_fac4b904b5294c829383cffee54a95ed.Vocabulary
import ProverJobs.job_paper_fac4b904b5294c829383cffee54a95ed.ProvedNodes
import ProverJobs.job_paper_fac4b904b5294c829383cffee54a95ed.Base

namespace PaperProofTasks.job_paper_fac4b904b5294c829383cffee54a95ed

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_fac4b904b5294c829383cffee54a95ed
    (n : ℕ) (hn : 1 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Fin n → Ω → ℝ)
    (hξ_meas : ∀ i, Measurable (ξ i))
    (hξ_indep : ProbabilityTheory.iIndepFun ξ P)
    (hξ_distrib : ∀ i, MeasureTheory.Measure.map (ξ i) P =
      ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) :
    (∀ t : ℝ, 0 < t →
      P.real {ω : Ω | ∃ i : Fin n, t < |ξ i ω|} ≤
        (n : ℝ) * (Real.sqrt (2 / Real.pi) / t) *
          Real.exp (-(t ^ 2) / 2)) ∧
    (∀ c : ℝ, 1 ≤ c → 1 < n →
      P.real {ω : Ω | ∃ i : Fin n,
          Real.sqrt (2 * c * Real.log (n : ℝ)) < |ξ i ω|} ≤
        ((n : ℝ) ^ (1 - c)) /
          Real.sqrt (2 * c * Real.log (n : ℝ)))
:= by
  /- @proof-region region.root.72f22505e9d6 begin -/
  have hfirst : ∀ t : ℝ, 0 < t →
      P.real {ω : Ω | ∃ i : Fin n, t < |ξ i ω|} ≤
        (n : ℝ) * (Real.sqrt (2 / Real.pi) / t) * Real.exp (-(t ^ 2) / 2) := by
    intro t ht
    let A : Fin n → Set Ω := fun i => {ω : Ω | t < |ξ i ω|}
    have hE : {ω : Ω | ∃ i : Fin n, t < |ξ i ω|} = ⋃ i : Fin n, A i := by
      ext ω
      simp [A]
    have hset : MeasurableSet {x : ℝ | t < |x|} := by measurability
    have hAi : ∀ i : Fin n,
        P.real (A i) ≤ (Real.sqrt (2 / Real.pi) / t) * Real.exp (-(t ^ 2) / 2) := by
      intro i
      have hpre : A i = (ξ i) ⁻¹' {x : ℝ | t < |x|} := rfl
      have hmap := Measure.map_apply (μ := P) (f := ξ i) (hξ_meas i) hset
      have hreal : P.real (A i) = (Measure.map (ξ i) P).real {x : ℝ | t < |x|} := by
        rw [hpre]
        simp only [Measure.real]
        rw [← hmap]
      rw [hreal, hξ_distrib i]
      exact standard_gaussian_two_sided_mills_tail_5e5896a9 t ht
    calc
      P.real {ω : Ω | ∃ i : Fin n, t < |ξ i ω|}
          = P.real (⋃ i : Fin n, A i) := by rw [hE]
      _ ≤ ∑ i : Fin n, P.real (A i) := MeasureTheory.measureReal_iUnion_fintype_le A
      _ ≤ ∑ _i : Fin n,
            ((Real.sqrt (2 / Real.pi) / t) * Real.exp (-(t ^ 2) / 2)) :=
          Finset.sum_le_sum (fun i _ => hAi i)
      _ = (n : ℝ) * (Real.sqrt (2 / Real.pi) / t) * Real.exp (-(t ^ 2) / 2) := by
          simp [mul_assoc]
  constructor
  · exact hfirst
  · intro c hc hn1
    have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hnR
    have hc_pos : 0 < c := by linarith
    have harg_pos : 0 < 2 * c * Real.log (n : ℝ) := by
      exact mul_pos (mul_pos (by norm_num) hc_pos) hlog_pos
    have ht_pos : 0 < Real.sqrt (2 * c * Real.log (n : ℝ)) :=
      Real.sqrt_pos.mpr harg_pos
    have hstep := hfirst (Real.sqrt (2 * c * Real.log (n : ℝ))) ht_pos
    have hs_sq : Real.sqrt (2 * c * Real.log (n : ℝ)) ^ 2 = 2 * c * Real.log (n : ℝ) :=
      Real.sq_sqrt (le_of_lt harg_pos)
    have hexp :
        Real.exp (-(Real.sqrt (2 * c * Real.log (n : ℝ)) ^ 2) / 2) =
          (n : ℝ) ^ (-c) := by
      rw [hs_sq]
      have harg : -(2 * c * Real.log (n : ℝ)) / 2 =
          Real.log (n : ℝ) * (-c) := by ring
      rw [harg]
      exact (Real.rpow_def_of_pos hn_pos (-c)).symm
    have hpow : (n : ℝ) * (n : ℝ) ^ (-c) = (n : ℝ) ^ (1 - c) := by
      calc
        (n : ℝ) * (n : ℝ) ^ (-c)
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-c) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (-c)) := by rw [Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ (1 - c) := rfl
    have hq_le_one : Real.sqrt (2 / Real.pi) ≤ 1 := by
      rw [Real.sqrt_le_one]
      rw [div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    calc
      P.real {ω : Ω | ∃ i : Fin n,
          Real.sqrt (2 * c * Real.log (n : ℝ)) < |ξ i ω|}
          ≤ (n : ℝ) * (Real.sqrt (2 / Real.pi) / Real.sqrt (2 * c * Real.log (n : ℝ))) *
              Real.exp (-(Real.sqrt (2 * c * Real.log (n : ℝ)) ^ 2) / 2) := hstep
      _ = (n : ℝ) * (Real.sqrt (2 / Real.pi) / Real.sqrt (2 * c * Real.log (n : ℝ))) *
              (n : ℝ) ^ (-c) := by rw [hexp]
      _ = Real.sqrt (2 / Real.pi) * ((n : ℝ) * (n : ℝ) ^ (-c)) /
              Real.sqrt (2 * c * Real.log (n : ℝ)) := by
            field_simp [ne_of_gt ht_pos]
      _ = Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (1 - c) /
              Real.sqrt (2 * c * Real.log (n : ℝ)) := by rw [hpow]
      _ ≤ (n : ℝ) ^ (1 - c) / Real.sqrt (2 * c * Real.log (n : ℝ)) := by
            have hApos : 0 < (n : ℝ) ^ (1 - c) := Real.rpow_pos_of_pos hn_pos (1 - c)
            have hqA : Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (1 - c) ≤
                (n : ℝ) ^ (1 - c) := by
              calc
                Real.sqrt (2 / Real.pi) * (n : ℝ) ^ (1 - c)
                    ≤ 1 * (n : ℝ) ^ (1 - c) :=
                      mul_le_mul_of_nonneg_right hq_le_one (le_of_lt hApos)
                _ = (n : ℝ) ^ (1 - c) := by rw [one_mul]
            exact div_le_div_of_nonneg_right hqA (le_of_lt ht_pos)
  /- @proof-region region.root.72f22505e9d6 end -/

end Statlib.Imported

