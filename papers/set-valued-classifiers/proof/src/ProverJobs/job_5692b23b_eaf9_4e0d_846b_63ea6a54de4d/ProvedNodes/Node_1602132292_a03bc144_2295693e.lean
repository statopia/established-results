import Lean
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Vocabulary
import ProverJobs.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Base

namespace PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5692b23b_eaf9_4e0d_846b_63ea6a54de4d.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem label14_cdf_center_a03bc144 : ∀ {X : Type*} [MeasurableSpace X]
    (Q : Measure X) [IsProbabilityMeasure Q] (f : X → ℝ)
    (hf : Measurable f) (hfRange : ∀ x : X, f x ∈ Set.Icc (0 : ℝ) 1)
    (t beta gamma c2 s0 : ℝ) (hBeta : beta ∈ Set.Ioo (0 : ℝ) 1)
    (hGamma : 0 < gamma) (hc2 : 0 < c2) (hs0 : 0 < s0),
    let F : ℝ → ℝ := fun u : ℝ => Q.real {x : X | f x ≤ u}
    (∀ s : ℝ, s ∈ Set.Icc (-s0) s0 →
      |F (t + s) - F t| ≤ c2 * Real.rpow |s| gamma) →
    (Q.real {x : X | t ≤ f x} = 1 - beta ∨ t = label14Quantile F beta) →
    F t = beta := by
  /- @proof-region region.target-node.session.043bab7ba7e6cf67 begin -/
  intro X _ Q _ f hf hfRange t beta gamma c2 s0 hBeta hGamma hc2 hs0 F hBound hCut
  have hMono : Monotone F := by
    intro u v huv
    exact measureReal_mono (μ := Q) (by
      intro x hx
      exact le_trans hx huv)
  let d : ℕ → ℝ := fun n => s0 / ((n : ℝ) + 1)
  have hdPos (n : ℕ) : 0 < d n := by
    dsimp [d]
    positivity
  have hdLe (n : ℕ) : d n ≤ s0 := by
    dsimp [d]
    have hn : (0 : ℝ) ≤ n := by positivity
    rw [div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
    nlinarith
  have hdAnti : Antitone d := by
    intro m n hmn
    dsimp [d]
    gcongr
  have hd : Filter.Tendsto d Filter.atTop (nhds 0) := by
    simpa only [d, Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_const_div_atTop_nhds_zero_nat s0).comp (Filter.tendsto_add_atTop_nat 1)
  have hpow : Filter.Tendsto (fun n => c2 * (d n) ^ gamma) Filter.atTop (nhds 0) := by
    have hcont : ContinuousAt (fun z : ℝ => z ^ gamma) 0 :=
      continuousAt_id.rpow_const (Or.inr hGamma.le)
    have h := hcont.tendsto.comp hd
    simpa only [Function.comp_def, Real.zero_rpow hGamma.ne', mul_zero] using
      (Filter.Tendsto.mul (f := fun _ : ℕ => c2) tendsto_const_nhds h)
  have hlim (a : ℕ → ℝ) (ha : ∀ n, |a n| = d n) :
      Filter.Tendsto (fun n => F (t + a n)) Filter.atTop (nhds (F t)) := by
    refine Metric.tendsto_nhds.mpr (fun ε hε => ?_)
    filter_upwards [Metric.tendsto_nhds.mp hpow ε hε] with n hn
    have hdn := hdLe n
    have habs := abs_le.mp (show |a n| ≤ s0 by rw [ha]; exact hdn)
    have h := hBound (a n) habs
    rw [ha] at h
    rw [Real.dist_eq]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    exact h.trans_lt hn
  have hneg : Filter.Tendsto (fun n => F (t - d n)) Filter.atTop (nhds (F t)) := by
    simpa only [sub_eq_add_neg] using hlim (fun n => -d n) (fun n => by
      rw [abs_neg, abs_of_pos (hdPos n)])
  have hpos : Filter.Tendsto (fun n => F (t + d n)) Filter.atTop (nhds (F t)) :=
    hlim d (fun n => abs_of_pos (hdPos n))
  rcases hCut with hCov | hQuant
  · have hCompl : {x : X | f x < t} = {x : X | t ≤ f x}ᶜ := by
      ext x
      simp [not_le]
    have hMass : Q.real {x : X | f x < t} = beta := by
      rw [hCompl, measureReal_compl (measurableSet_le measurable_const hf),
        probReal_univ, hCov]
      ring
    apply le_antisymm
    · apply le_of_tendsto hneg
      filter_upwards [] with n
      rw [← hMass]
      exact measureReal_mono (μ := Q) (by
        intro x hx
        exact lt_of_le_of_lt hx (sub_lt_self t (hdPos n)))
    · let A : ℕ → Set X := fun n => {x | f x ≤ t - d n}
      have hA : Monotone A := by
        intro m n hmn x hx
        exact le_trans hx (sub_le_sub_left (hdAnti hmn) t)
      have hUnion : (⋃ n, A n) = {x : X | f x < t} := by
        ext x
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨n, hn⟩
          exact lt_of_le_of_lt hn (sub_lt_self t (hdPos n))
        · intro hx
          change f x < t at hx
          have he := Metric.tendsto_nhds.mp hd (t - f x) (sub_pos.mpr hx)
          obtain ⟨n, hn⟩ := he.exists
          rw [Real.dist_eq, sub_zero, abs_of_pos (hdPos n)] at hn
          exact ⟨n, show f x ≤ t - d n by linarith⟩
      rw [← hMass, ← hUnion]
      have hMeasure : Filter.Tendsto (fun n => Q.real (A n)) Filter.atTop
          (nhds (Q.real (⋃ n, A n))) :=
        (ENNReal.tendsto_toReal (measure_ne_top Q (⋃ n, A n))).comp
          (tendsto_measure_iUnion_atTop (μ := Q) hA)
      apply le_of_tendsto hMeasure
      filter_upwards [] with n
      exact hMono (sub_le_self t (hdPos n).le)
  · let M : Set ℝ := {u | beta ≤ F u}
    have hInf : t = sInf M := hQuant
    have hM : M.Nonempty := by
      refine ⟨1, ?_⟩
      change beta ≤ Q.real {x | f x ≤ 1}
      have hSet : {x | f x ≤ 1} = (Set.univ : Set X) := by
        ext x
        simp [(hfRange x).2]
      rw [hSet, probReal_univ]
      exact hBeta.2.le
    have hBdd : BddBelow M := by
      refine ⟨0, ?_⟩
      intro u hu
      by_contra! h
      have hSet : {x | f x ≤ u} = (∅ : Set X) := by
        ext x
        have hx := (hfRange x).1
        simp [not_le.mpr (h.trans_le hx)]
      change beta ≤ Q.real {x | f x ≤ u} at hu
      rw [hSet] at hu
      simp at hu
      exact (not_le_of_gt hBeta.1) hu
    apply le_antisymm
    · apply le_of_tendsto hneg
      filter_upwards [] with n
      apply le_of_lt
      apply lt_of_not_ge
      intro hn
      have hle : sInf M ≤ t - d n := csInf_le hBdd hn
      rw [← hInf] at hle
      linarith [hdPos n]
    · apply le_of_tendsto_of_tendsto tendsto_const_nhds hpos
      filter_upwards [] with n
      have hlt : sInf M < t + d n := by rw [← hInf]; linarith [hdPos n]
      obtain ⟨u, hu, hult⟩ := exists_lt_of_csInf_lt hM hlt
      exact le_trans (show beta ≤ F u from hu) (hMono hult.le)
  /- @proof-region region.target-node.session.043bab7ba7e6cf67 end -/

end Statlib.Imported

