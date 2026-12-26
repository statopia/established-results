import Lean
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Vocabulary
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.ProvedNodes
import ProverJobs.job_ded1accf_045a_4b84_9e35_341f92f2dbe6.Base

namespace PaperProofTasks.job_ded1accf_045a_4b84_9e35_341f92f2dbe6

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

theorem Theorem_1 (L cl : ℝ) (hL : 0 ≤ L) (hcl : 0 < cl) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Omega : Type u} [MeasurableSpace Omega] (mu : Measure Omega)
        [IsProbabilityMeasure mu] (n d : ℕ) [NeZero n] [NeZero d]
        (rows : Fin n → Fin d → ℝ) (y eps : Fin n → Omega → ℝ)
        (betaStar : Fin d → ℝ) (delta cu : ℝ),
        huberDesignBound rows = L →
        huberGramCondition rows cl cu →
        0 < delta →
        (∀ i : Fin n, Measurable (y i) ∧ Measurable (eps i)) →
        iIndepFun y mu →
        (∀ i : Fin n, y i =ᵐ[mu] fun w : Omega => huberDot (rows i) betaStar + eps i w) →
        (∀ i : Fin n, condExp (MeasurableSpace.comap
          (fun _ : Omega => rows i) inferInstance) mu (eps i) =ᵐ[mu] (0 : Omega → ℝ)) →
        (∀ i : Fin n, Integrable (fun w : Omega => Real.rpow |eps i w| (1 + delta)) mu) →
        ∀ (t tau0 : ℝ), 0 < t →
          C * (d : ℝ) ^ 2 * t ≤ (n : ℝ) →
          huberNu mu eps delta ≤ ENNReal.ofReal tau0 →
          0 < huberTau n delta t tau0 →
          ∀ (betaHat : Omega → Fin d → ℝ), Measurable betaHat →
            (∀ᵐ w ∂mu, IsMinOn (huberEmpiricalLoss (huberTau n delta t tau0)
                rows (fun i : Fin n => y i w)) Set.univ (betaHat w)) →
            1 - (2 * (d : ℝ) + 1) * Real.exp (-t) ≤
              mu.real {w : Omega | huberLq 2 (betaHat w - betaStar) ≤
                4 * cl⁻¹ * L * tau0 * Real.rpow (d : ℝ) (1 / 2) *
                  Real.rpow (t / (n : ℝ)) (min (delta / (1 + delta)) (1 / 2))}
:= by
  /- @proof-region region.root.87cc70736e58 begin -/
  let C : ℝ := 1 + 32 * L ^ 2 / cl
  have hC : 32 * L ^ 2 / cl < C := by dsimp [C]; linarith
  have hCp : 0 < C := lt_of_le_of_lt (by positivity) hC
  refine ⟨C, hCp, ?_⟩
  intro Omega m mu prob n d hn0 hd0 rows y eps betaStar delta cu
    hDesign hGram hdelta hmeas hindep hreg hcenter hmoment
    t tau0 ht hsize hnu hTau betaHat hHat hMin
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hd : 0 < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hCd : 0 < C * (d : ℝ) ^ 2 := mul_pos hCp (by positivity)
  have hSample : t / (n : ℝ) ≤ 1 / (C * (d : ℝ) ^ 2) := by
    apply (div_le_iff₀ hn).2
    rw [one_div, inv_mul_eq_div]
    exact (le_div_iff₀ hCd).2 (by simpa only [mul_comm t] using hsize)
  have hRows (i : Fin n) (j : Fin d) : |rows i j| ≤ L := by
    rw [← hDesign]
    exact (Finset.le_sup' (fun k : Fin d => |rows i k|) (Finset.mem_univ j)).trans
      (Finset.le_sup' (fun k : Fin n => huberLInf (rows k)) (Finset.mem_univ i))
  have hLp : 0 < L := by
    by_contra! hz
    have hzero (i : Fin n) (j : Fin d) : rows i j = 0 :=
      abs_eq_zero.mp (le_antisymm ((hRows i j).trans hz) (abs_nonneg _))
    have hGzero : huberGram rows = 0 := by
      ext j k
      simp [huberGram, hzero]
    apply hGram.1
    rw [hGzero]
    exact Matrix.det_zero (inferInstance : Nonempty (Fin d))
  let p : ℝ := min (1 + delta) 2
  let tau : ℝ := huberTau n delta t tau0
  have hpLower : 1 < p := lt_min (by linarith) (by norm_num)
  have hpUpper : p ≤ 2 := min_le_right _ _
  have hrec : max (1 / (1 + delta)) (1 / 2) = 1 / p := by
    dsimp only [p]
    rcases le_total (1 + delta) (2 : ℝ) with h | h
    · rw [max_eq_left (one_div_le_one_div_of_le (by positivity) h), min_eq_left h]
    · rw [max_eq_right (one_div_le_one_div_of_le (by norm_num) h), min_eq_right h]
  have hexp : 1 - 1 / p = min (delta / (1 + delta)) (1 / 2) := by
    have he : 1 - 1 / (1 + delta) = delta / (1 + delta) := by
      field_simp <;> ring
    dsimp only [p]
    rcases le_total (1 + delta) (2 : ℝ) with h | h
    · have hr := one_div_le_one_div_of_le (by positivity : 0 < 1 + delta) h
      have hle : delta / (1 + delta) ≤ 1 / 2 := by linarith
      rw [min_eq_left h, he, min_eq_left hle]
    · have hr := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) h
      have hle : 1 / 2 ≤ delta / (1 + delta) := by linarith
      rw [min_eq_right h, min_eq_right hle]
      norm_num
  have hTauEq : tau = tau0 * Real.rpow ((n : ℝ) / t) (1 / p) := by
    simp only [tau, huberTau, hrec]
  have hTau0 : 0 < tau0 := by
    have hpow : 0 < Real.rpow ((n : ℝ) / t) (1 / p) :=
      Real.rpow_pos_of_pos (div_pos hn ht) _
    have hpos : 0 < tau := hTau
    rw [hTauEq] at hpos
    by_contra! hz
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hz hpow.le)) hpos
  have heps (i : Fin n) : Measurable (eps i) := (hmeas i).2
  obtain ⟨hIndep, hLaw⟩ := huber_error_laws_32a8ce61 mu n d rows y eps betaStar
    delta hdelta hmeas hindep hreg hcenter hmoment
  have hBudget : (∀ i : Fin n, Integrable (fun w => Real.rpow |eps i w / tau| p) mu) ∧
      (∑ i : Fin n, (∫ w, Real.rpow |eps i w / tau| p ∂mu)) ≤ t := by
    rw [hTauEq]
    exact huber_normalized_moment_budget_b4eb8ee6 mu eps heps delta t tau0 hdelta ht hTau0 hnu
  let score (j : Fin d) (w : Omega) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i : Fin n, (rows i j / L) * max (-1) (min 1 (eps i w / tau))
  let count (w : Omega) : ℝ :=
    (n : ℝ)⁻¹ * ∑ i : Fin n, ({v : Omega | tau / 2 < |eps i v|} : Set Omega).indicator
      (fun _ => (1 : ℝ)) w
  let E1 : Set Omega := {w | ∀ j, |score j w| ≤ 2 * t / (n : ℝ)}
  let E2 : Set Omega := {w | count w ≤ 9 * t / (n : ℝ)}
  have hScoreBound : mu.real E1ᶜ ≤ 2 * (d : ℝ) * Real.exp (-t) :=
    huber_score_tail_fce7a32a mu n d rows eps t tau L p hIndep heps
      (fun i => (hLaw i).1) (fun i => (hLaw i).2) ht hTau hLp hpLower hpUpper hRows
      hBudget.1 hBudget.2
  have hCountBound : mu.real E2ᶜ ≤ Real.exp (-t) := by
    have hset : E2ᶜ = {w | 9 * t / (n : ℝ) < count w} := by
      ext w
      simp [E2, not_le]
    rw [hset]
    exact huber_count_tail_4afabb4d mu n eps heps hIndep tau t p hTau ht hpLower hpUpper
      hBudget.1 hBudget.2
  have hE1 : MeasurableSet E1 := by
    change MeasurableSet {w | ∀ j, |score j w| ≤ 2 * t / (n : ℝ)}
    rw [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro j
    apply measurableSet_le _ measurable_const
    have hs : Measurable (score j) := by
      unfold score
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i hi
      have hi' := heps i
      fun_prop
    fun_prop
  have hE2 : MeasurableSet E2 := by
    apply measurableSet_le _ measurable_const
    unfold count
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i hi
    apply Measurable.indicator measurable_const
    apply measurableSet_lt measurable_const
    have hi' := heps i
    fun_prop
  have hScale : tau * (t / (n : ℝ)) =
      tau0 * Real.rpow (t / (n : ℝ)) (min (delta / (1 + delta)) (1 / 2)) := by
    have hbase : 0 < t / (n : ℝ) := div_pos ht hn
    have hinv : (n : ℝ) / t = (t / (n : ℝ))⁻¹ := by field_simp
    rw [hTauEq, ← hexp, hinv]
    change tau0 * ((t / (n : ℝ))⁻¹) ^ (1 / p) * (t / (n : ℝ)) =
      tau0 * (t / (n : ℝ)) ^ (1 - 1 / p)
    rw [Real.inv_rpow hbase.le, Real.rpow_sub hbase, Real.rpow_one]
    simp only [div_eq_mul_inv]
    ring
  have hRadius : 4 * cl⁻¹ * L * Real.rpow (d : ℝ) (1 / 2) * tau * t / (n : ℝ) =
      4 * cl⁻¹ * L * tau0 * Real.rpow (d : ℝ) (1 / 2) *
        Real.rpow (t / (n : ℝ)) (min (delta / (1 + delta)) (1 / 2)) := by
    calc
      _ = (4 * cl⁻¹ * L * Real.rpow (d : ℝ) (1 / 2)) * (tau * (t / (n : ℝ))) := by ring
      _ = _ := by rw [hScale]; ring
  let T : Set Omega := {w | huberLq 2 (betaHat w - betaStar) ≤
    4 * cl⁻¹ * L * tau0 * Real.rpow (d : ℝ) (1 / 2) *
      Real.rpow (t / (n : ℝ)) (min (delta / (1 + delta)) (1 / 2))}
  change 1 - (2 * (d : ℝ) + 1) * Real.exp (-t) ≤ mu.real T
  have hregAE : ∀ᵐ w ∂mu, ∀ i, y i w = huberDot (rows i) betaStar + eps i w :=
    ae_all_iff.mpr hreg
  have hIncl : (E1 ∩ E2 : Set Omega) ≤ᶠ[ae mu] T := by
    filter_upwards [hregAE, hMin] with w hr hm
    change w ∈ E1 ∩ E2 → w ∈ T
    intro hw
    have hs : ∀ j, |score j w| ≤ 2 * t / (n : ℝ) := hw.1
    have hb : count w ≤ 9 * t / (n : ℝ) := hw.2
    have hcountEq : count w = (n : ℝ)⁻¹ * ∑ i : Fin n,
        if tau / 2 < |eps i w| then (1 : ℝ) else 0 := by
      unfold count
      apply congrArg (fun a : ℝ => (n : ℝ)⁻¹ * a)
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hh : tau / 2 < |eps i w| <;> simp [hh, Set.indicator]
    rw [hcountEq] at hb
    have hloc := huber_deterministic_localization_d9c30c88 n d L cl cu tau t C
      hLp hcl hTau ht hC hSample rows (fun i => y i w) (fun i => eps i w) betaStar
      (betaHat w) hRows hGram hr hm hs hb
    rw [hRadius] at hloc
    exact hloc
  have hmono : mu.real (E1 ∩ E2) ≤ mu.real T :=
    ENNReal.toReal_mono (measure_ne_top mu T) hIncl.measure_le
  have hBad : mu.real ((E1 ∩ E2)ᶜ) ≤ (2 * (d : ℝ) + 1) * Real.exp (-t) := by
    rw [Set.compl_inter]
    have hu := measureReal_union_le (μ := mu) E1ᶜ E2ᶜ
    linarith
  rw [measureReal_compl (hE1.inter hE2), measureReal_univ_eq_one] at hBad
  linarith
  /- @proof-region region.root.87cc70736e58 end -/

end Statlib.Imported

