import Lean
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Vocabulary
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.ProvedNodes
import ProverJobs.job_paper_b3f5a20377f741d5ba0cc3fe548adf11.Base

namespace PaperProofTasks.job_paper_b3f5a20377f741d5ba0cc3fe548adf11

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
noncomputable section

lemma paper_b3f5a20377f741d5ba0cc3fe548adf11
    (n p s : ℕ → ℕ) (hnPos : ∀ m : ℕ, 0 < n m) (hpPos : ∀ m : ℕ, 0 < p m)
    (hn : Tendsto n atTop atTop) (hp : Tendsto p atTop atTop)
    (hRatio : Tendsto (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) atTop (𝓝 (1 : ℝ)))
    (hSubsetRatio : Tendsto (fun m : ℕ => (s m : ℝ) / (p m : ℝ)) atTop
      (𝓝 (1 / 100 : ℝ)))
    (sigma : ℝ≥0) (hSigma : 0 < sigma) :
    Tendsto (fun m : ℕ => (lassoDesignLaw (n m) (p m)).real
      {X : LassoDesign (n m) (p m) |
        ∀ S : Finset (Fin (p m)), S.card = s m → lassoColumnLowerBound X S (1 / 2 : ℝ)})
      atTop (𝓝 (1 : ℝ))
:= by
  /- @proof-region region.root.d9522f6854fe begin -/
  have hSN : Tendsto (fun m : ℕ => (s m : ℝ) / (n m : ℝ)) atTop
      (𝓝 (1 / 100 : ℝ)) := by
    have h := hSubsetRatio.div hRatio (by norm_num)
    have heq : (fun m : ℕ => (s m : ℝ) / (n m : ℝ)) =
        (fun m : ℕ => (s m : ℝ) / (p m : ℝ)) /
          (fun m : ℕ => (n m : ℝ) / (p m : ℝ)) := by
      funext m
      change (s m : ℝ) / (n m : ℝ) =
        ((s m : ℝ) / (p m : ℝ)) / ((n m : ℝ) / (p m : ℝ))
      have hn0 : (n m : ℝ) ≠ 0 := by exact_mod_cast (hnPos m).ne'
      have hp0 : (p m : ℝ) ≠ 0 := by exact_mod_cast (hpPos m).ne'
      field_simp
    rw [heq]
    simpa only [div_one] using h
  have hsPos : ∀ᶠ m in atTop, 0 < s m := by
    filter_upwards [hSN.eventually_const_lt (show (0 : ℝ) < 1 / 100 by norm_num)] with m hm
    by_contra! h
    have hz : s m = 0 := by omega
    simp [hz] at hm
  have hsn : ∀ᶠ m in atTop, s m ≤ n m := by
    filter_upwards [hSN.eventually_lt_const (show (1 / 100 : ℝ) < 1 by norm_num)] with m hm
    have hn0 : (0 : ℝ) < n m := by exact_mod_cast hnPos m
    have hh := (div_lt_iff₀ hn0).mp hm
    have hc : (s m : ℝ) ≤ n m := by linarith
    exact_mod_cast hc
  have hsp : ∀ᶠ m in atTop, s m ≤ p m := by
    filter_upwards [hSubsetRatio.eventually_lt_const (show (1 / 100 : ℝ) < 1 by norm_num)] with m hm
    have hp0 : (0 : ℝ) < p m := by exact_mod_cast hpPos m
    have hh := (div_lt_iff₀ hp0).mp hm
    have hc : (s m : ℝ) ≤ p m := by linarith
    exact_mod_cast hc
  have hsqrt : Real.sqrt (1 / 100 : ℝ) = 1 / 10 := by
    have heq : (1 / 100 : ℝ) = (1 / 10 : ℝ)^2 := by norm_num
    rw [heq, Real.sqrt_sq (by norm_num)]
  have hThresholdLimit : Tendsto
      (fun m : ℕ => 1 - Real.sqrt ((s m : ℝ) / (n m : ℝ)) - 399 / 1000)
      atTop (𝓝 (501 / 1000 : ℝ)) := by
    have h := ((Real.continuous_sqrt.tendsto (1 / 100 : ℝ)).comp hSN)
    have h' := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sub
      (tendsto_const_nhds (x := (399 / 1000 : ℝ)))
    have heq : (1 : ℝ) - Real.sqrt (1 / 100) - 399 / 1000 = 501 / 1000 := by
      rw [hsqrt]
      norm_num
    rw [← heq]
    exact h'
  let G (m : ℕ) : Set (LassoDesign (n m) (p m)) :=
    {X | ∀ S : Finset (Fin (p m)), S.card = s m → lassoColumnLowerBound X S (1 / 2 : ℝ)}
  let B (m : ℕ) : ℝ := (Nat.choose (p m) (s m) : ℝ) *
    Real.exp (-(n m : ℝ) * (399 / 1000 : ℝ)^2 / 2)
  have hFail : ∀ᶠ m in atTop, (lassoDesignLaw (n m) (p m)).real (G m)ᶜ ≤ B m := by
    filter_upwards [hsPos, hsn, hsp,
      hThresholdLimit.eventually_const_lt (show (1 / 2 : ℝ) < 501 / 1000 by norm_num)]
      with m hm hmn hmp hmt
    have hh := design_failure_union_bound_5928c854 (n m) (p m) (s m)
      (hnPos m) (hpPos m) hm (le_min hmn hmp) hmt.le
    simpa only [G, B, neg_mul] using hh
  have hB : Tendsto B atTop (𝓝 0) :=
    entropy_decay_bound_4984347b n p s hpPos hp hRatio hSubsetRatio
  have hProb (m : ℕ) : IsProbabilityMeasure (lassoDesignLaw (n m) (p m)) := by
    unfold lassoDesignLaw
    letI : ∀ _ : Fin (p m), IsProbabilityMeasure (gaussianReal 0 ((n m : ℝ≥0)⁻¹)) :=
      fun _ => ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
    letI : ∀ _ : Fin (n m), IsProbabilityMeasure
        (Measure.pi (fun _ : Fin (p m) => gaussianReal 0 ((n m : ℝ≥0)⁻¹))) :=
      fun _ => Measure.pi.instIsProbabilityMeasure _
    exact Measure.pi.instIsProbabilityMeasure _
  have hLower : ∀ᶠ m in atTop, 1 - B m ≤ (lassoDesignLaw (n m) (p m)).real (G m) := by
    filter_upwards [hFail] with m hm
    letI := hProb m
    have hh := measureReal_union_le (μ := lassoDesignLaw (n m) (p m)) (G m) (G m)ᶜ
    rw [Set.union_compl_self, measureReal_univ_eq_one] at hh
    linarith
  have hUpper : ∀ᶠ m in atTop, (lassoDesignLaw (n m) (p m)).real (G m) ≤ (1 : ℝ) := by
    filter_upwards [] with m
    letI := hProb m
    exact measureReal_le_one
  have hLim : Tendsto (fun m => (1 : ℝ) - B m) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hB
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hLim tendsto_const_nhds hLower hUpper
  /- @proof-region region.root.d9522f6854fe end -/

end

end Statlib.Imported

