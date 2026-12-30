import Lean
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Vocabulary
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Base
import ProverJobs.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.ExternalNodes.Node_34badc463c8e4ea7a666

namespace PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ModelDirectionLimits then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ModelDirectionLimits))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits
open ModelDirectionLimits

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ModelDirectionLimits then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ModelDirectionLimits))
open _root_.PaperProofTasks.job_paper_c7efbe3dec514f4fb91f1f32e5b98ff7.Statlib.Imported.ModelDirectionLimits

set_option autoImplicit false in
theorem finite_release_profile_28d92a98 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    (epsilon delta : ℕ → ℝ)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (M : (n : ℕ) → Kernel (Fin n → X) (Vec m))
    (hM : ∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n))
    (i : ℕ → ℕ) (hi : StrictMono i) (hiPos : ∀ j : ℕ, 0 < i j)
    (U V : ℕ → ProbabilityMeasure X)
    (hgamma : ∀ᶠ j : ℕ in atTop, 0 < gamma (epsilon (i j)) (delta (i j)))
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hkappaLimit : Tendsto (fun j : ℕ => kappaSeq epsilon delta (i j)) atTop (𝓝 kappa))
    (d : ℝ) (hd : 0 ≤ d)
    (hu : Tendsto (fun j : ℕ => tau epsilon delta (i j) *
      PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist
        (U j) (V j)) atTop (𝓝 d)),
    ∃ c b : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ c j) ∧ (∀ j : ℕ, 0 ≤ b j) ∧
      Tendsto c atTop (𝓝 (Real.exp (kappa * d))) ∧
      Tendsto b atTop (𝓝 (profileDelta kappa d)) ∧
      (∀ᶠ j : ℕ in atTop,
        let L : Measure (CompactOutput m) := releaseLaw (M (i j)) (U j : Measure X)
        let R : Measure (CompactOutput m) := releaseLaw (M (i j)) (V j : Measure X)
        ∀ A : Set (CompactOutput m), MeasurableSet A →
          L A ≤ ENNReal.ofReal (c j) * R A + ENNReal.ofReal (b j) ∧
          R A ≤ ENNReal.ofReal (c j) * L A + ENNReal.ofReal (b j)) := by
  /- @proof-region region.target-node.session.3775ec22a5c5c796 begin -/
  classical
  intro X _ _ m epsilon delta hprivacy M hM i hi hiPos U V hgamma kappa hkappa hkappaLimit d hd hu
  let a (j : ℕ) := Real.exp (epsilon (i j)) - 1
  let t (j : ℕ) := PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist (U j) (V j)
  let k (j : ℕ) := kappaSeq epsilon delta (i j)
  let u (j : ℕ) := tau epsilon delta (i j) * t j
  let c (j : ℕ) := (1 + a j * t j) ^ i j
  let b (j : ℕ) := if a j = 0 then (i j : ℝ) * delta (i j) * t j
    else delta (i j) / a j * (c j - 1)
  have ha : ∀ j, 0 ≤ a j := by
    intro j
    obtain ⟨he, _⟩ := hprivacy (i j) (hiPos j)
    have h := Real.exp_le_exp.mpr he
    simpa [a, sub_nonneg] using h
  have hδ : ∀ j, 0 ≤ delta (i j) := fun j => (hprivacy (i j) (hiPos j)).2.1
  have ht : ∀ j, 0 ≤ t j := by
    intro j
    unfold t PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist
    apply Real.sSup_nonneg
    rintro r ⟨B, hB, rfl⟩
    exact abs_nonneg _
  have hbase : ∀ j, 1 ≤ 1 + a j * t j := fun j => by linarith [mul_nonneg (ha j) (ht j)]
  have hc : ∀ j, 1 ≤ c j := fun j => one_le_pow₀ (hbase j)
  have hb : ∀ j, 0 ≤ b j := by
    intro j
    unfold b
    split
    · exact mul_nonneg (mul_nonneg (by positivity) (hδ j)) (ht j)
    · exact mul_nonneg (div_nonneg (hδ j) (ha j)) (sub_nonneg.mpr (hc j))
  have hku : ∀ᶠ j in atTop, k j * u j = (i j : ℝ) * (a j * t j) := by
    filter_upwards [hgamma] with j hg
    have hg' : a j + delta (i j) ≠ 0 := ne_of_gt hg
    change a j / (a j + delta (i j)) * ((i j : ℝ) * (a j + delta (i j)) * t j) = _
    field_simp
    <;> ring
  have hdu : ∀ᶠ j in atTop, (1 - k j) * u j = (i j : ℝ) * (delta (i j) * t j) := by
    filter_upwards [hgamma] with j hg
    have hg' : a j + delta (i j) ≠ 0 := ne_of_gt hg
    change (1 - a j / (a j + delta (i j))) * ((i j : ℝ) * (a j + delta (i j)) * t j) = _
    field_simp
    <;> ring
  have hv : Tendsto (fun j => (i j : ℝ) * (a j * t j)) atTop (𝓝 (kappa * d)) :=
    (hkappaLimit.mul hu).congr' hku
  let x (j : ℕ) := a j * t j
  let l (j : ℕ) := Real.log (1 + x j)
  let z (j : ℕ) := (i j : ℝ) * l j
  let E (r : ℝ) := ∫ s in (0 : ℝ)..1, Real.exp (r * s)
  have hexpInt (r q : ℝ) : r * (∫ s in (0 : ℝ)..q, Real.exp (r * s)) = Real.exp (r * q) - 1 := by
    rw [← intervalIntegral.integral_const_mul]
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Real.exp (r * s)) (f' := fun s => r * Real.exp (r * s))
      (a := 0) (b := q)
      (fun s _ => by convert ((hasDerivAt_id s).const_mul r).exp using 1 <;> simp [mul_comm])
      (by fun_prop : Continuous (fun s : ℝ => r * Real.exp (r * s))).intervalIntegrable)
  have hE (r : ℝ) : r * E r = Real.exp r - 1 := by
    simpa [E] using hexpInt r 1
  have hEzero : E 0 = 1 := by simp [E, intervalIntegral.integral_const]
  have hEpos (r : ℝ) : 0 < E r := by
    apply intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1)
    · exact (by fun_prop : Continuous (fun s : ℝ => Real.exp (r * s))).continuousOn
    · exact fun s _ => (Real.exp_pos _).le
    · exact ⟨0, by simp, Real.exp_pos _⟩
  have hEcont : Continuous E := by
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun r s : ℝ => Real.exp (r * s)) (by unfold Function.uncurry; fun_prop)
      (s := fun _ : ℝ => 1) continuous_const
  have hiR : Tendsto (fun j => (i j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hi.tendsto_atTop
  have hx : Tendsto x atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_zero.comp hiR).mul hv using 1
    · ext j
      have hj : (i j : ℝ) ≠ 0 := by exact_mod_cast (hiPos j).ne'
      change x j = (i j : ℝ)⁻¹ * ((i j : ℝ) * x j)
      rw [← mul_assoc, inv_mul_cancel₀ hj, one_mul]
    · simp
  have hl : Tendsto l atTop (𝓝 0) := by
    have hbaseLim : Tendsto (fun j => 1 + x j) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hx
    simpa [l] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hbaseLim
  have hxE (j : ℕ) : l j * E (l j) = x j := by
    rw [hE, show Real.exp (l j) = 1 + x j from Real.exp_log (lt_of_lt_of_le zero_lt_one (hbase j))]
    ring
  have hzEq (j : ℕ) : z j * E (l j) = (i j : ℝ) * x j := by
    change ((i j : ℝ) * l j) * E (l j) = _
    rw [mul_assoc, hxE]
  have hEl : Tendsto (fun j => E (l j)) atTop (𝓝 1) := hEzero ▸ hEcont.continuousAt.tendsto.comp hl
  have hz : Tendsto z atTop (𝓝 (kappa * d)) := by
    simpa only [div_one] using (hv.div hEl one_ne_zero).congr' (Eventually.of_forall fun j =>
      (eq_div_iff (hEpos _).ne').mpr (hzEq j) |>.symm)
  have hcExp (j : ℕ) : Real.exp (z j) = c j := by
    change Real.exp ((i j : ℝ) * Real.log (1 + a j * t j)) = _
    rw [Real.exp_nat_mul, Real.exp_log (lt_of_lt_of_le zero_lt_one (hbase j))]
  refine ⟨c, b, hc, hb, ?_, ?_, ?_⟩
  · exact (Real.continuous_exp.continuousAt.tendsto.comp hz).congr' (Eventually.of_forall hcExp)
  · have hbEq (j : ℕ) : ((i j : ℝ) * (delta (i j) * t j)) * E (z j) / E (l j) = b j := by
      by_cases h : a j = 0
      · have hl0 : l j = 0 := by simp [l, x, h]
        have hz0 : z j = 0 := by simp [z, hl0]
        simp [b, h, hl0, hz0, hEzero, mul_assoc]
      · have hc' : c j - 1 = z j * E (z j) := by rw [hE, hcExp]
        simp only [b, if_neg h, hc']
        apply (div_eq_iff (hEpos _).ne').2
        calc
          _ = delta (i j) / a j * ((i j : ℝ) * x j) * E (z j) := by
            dsimp [x]
            field_simp
            <;> ring
          _ = _ := by rw [← hzEq]; ring
    have hlim : Tendsto (fun j => (i j : ℝ) * (delta (i j) * t j)) atTop
        (𝓝 ((1 - kappa) * d)) := ((tendsto_const_nhds.sub hkappaLimit).mul hu).congr' hdu
    have hprofile : (1 - kappa) * d * E (kappa * d) = profileDelta kappa d := by
      by_cases hk0 : kappa = 0
      · simp [profileDelta, hk0, hEzero, intervalIntegral.integral_const]
      · have hI : d * E (kappa * d) = ∫ s in (0 : ℝ)..d, Real.exp (kappa * s) := by
          apply mul_left_cancel₀ hk0
          rw [hexpInt, ← mul_assoc, hE]
        rw [profileDelta, mul_assoc, hI]
    simpa only [div_one, hprofile] using
      ((hlim.mul (hEcont.continuousAt.tendsto.comp hz)).div hEl one_ne_zero).congr'
        (Eventually.of_forall hbEq)
  · apply Eventually.of_forall
    intro j
    dsimp only
    intro A hA
    letI : BorelSpace (CompactOutput m) := ⟨rfl⟩
    have hsome : Measurable (OnePoint.some : Vec m → CompactOutput m) :=
      OnePoint.continuous_coe.measurable
    let B := (OnePoint.some : Vec m → CompactOutput m) ⁻¹' A
    have hB : MeasurableSet B := hsome hA
    obtain ⟨he, hdj⟩ := hprivacy (i j) (hiPos j)
    letI : IsMarkovKernel (M (i j)) := (hM (i j) (hiPos j)).1
    have hpriv : PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.Private
        (epsilon (i j)) (delta (i j)) (M (i j)) := hM (i j) (hiPos j)
    have H := PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.paper_06ea64073b234d37b7abe16b8f7eb0a7
      (hiPos j) (epsilon (i j)) (delta (i j)) he hdj (M (i j)) hpriv (U j) (V j) B hB
    let F (P : ProbabilityMeasure X) :=
      PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.iidReleaseLaw (M (i j)) P
    have hF (P : ProbabilityMeasure X) : releaseLaw (M (i j)) (P : Measure X) A = F P B := by
      unfold releaseLaw
      rw [Measure.map_apply hsome hA]
      rfl
    have hfin (P : ProbabilityMeasure X) : F P B ≠ ⊤ := by
      haveI : IsProbabilityMeasure (F P) := by
        constructor
        change ((Measure.pi (fun _ : Fin (i j) => (P : Measure X))).bind
          (fun y => M (i j) y)) Set.univ = 1
        rw [Measure.bind_apply MeasurableSet.univ (M (i j)).measurable.aemeasurable]
        simp
      exact measure_ne_top _ _
    have hconv (P Q : ProbabilityMeasure X) (hq : (F P).real B ≤ c j * (F Q).real B + b j) :
        F P B ≤ ENNReal.ofReal (c j) * F Q B + ENNReal.ofReal (b j) := by
      have h := ENNReal.ofReal_le_ofReal hq
      simp only [Measure.real] at h
      rw [ENNReal.ofReal_add (mul_nonneg (zero_le_one.trans (hc j)) ENNReal.toReal_nonneg) (hb j),
        ENNReal.ofReal_mul (zero_le_one.trans (hc j)), ENNReal.ofReal_toReal (hfin P),
        ENNReal.ofReal_toReal (hfin Q)] at h
      exact h
    change (F (U j)).real B ≤ c j * (F (V j)).real B + b j ∧
      (F (V j)).real B ≤ c j * (F (U j)).real B + b j at H
    simpa only [hF] using And.intro (hconv _ _ H.1) (hconv _ _ H.2)
  /- @proof-region region.target-node.session.3775ec22a5c5c796 end -/

end
end Statlib.Imported

