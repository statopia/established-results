import Lean
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Vocabulary
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.Base
import ProverJobs.job_paper_48c2b9c471de4f22888891587f59e1f2.ExternalNodes.Node_ec391fd31b8746c08f22

namespace PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction
open PrivacyTangentExtraction

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.PrivacyTangentExtraction then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.PrivacyTangentExtraction))
open _root_.PaperProofTasks.job_paper_48c2b9c471de4f22888891587f59e1f2.Statlib.Imported.PrivacyTangentExtraction

set_option autoImplicit false in
theorem perturbation_finite_profile_27f8bffe : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {m : ℕ}
    (P0 : ProbabilityMeasure X) (epsilon delta : ℕ → ℝ)
    (D : Set (TangentSpace (P0 : Measure X)))
    (Paux : ℕ → D → ProbabilityMeasure X)
    (hPaux : IsPerturbationFamily P0 (tau epsilon delta) D Paux)
    (hprivacy : ∀ n : ℕ, 0 < n → 0 ≤ epsilon n ∧ delta n ∈ Set.Ico (0 : ℝ) 1)
    (M : (n : ℕ) → Kernel (Fin n → X) (Vec m))
    (hDP : ∀ n : ℕ, 0 < n → Private (epsilon n) (delta n) (M n))
    (f g : D),
    let d : ℝ := tangentDist f.val g.val
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      let k : ℝ := kappaSeq epsilon delta n
      let C : ℝ := (1 + k * d / (n : ℝ)) ^ n
      let B : ℝ := (1 - k) * (∫ s in (0 : ℝ)..d, (1 + k * s / (n : ℝ)) ^ (n - 1))
      let Q : D → Measure (CompactOutput m) := fun h : D =>
        ↑(@compactReleaseLaw X _ n m (M n) (hDP n hn).1 (Paux n h))
      ∀ A : Set (CompactOutput m), MeasurableSet A →
        (Q f).real A ≤ C * (Q g).real A + B := by
  /- @proof-region region.target-node.session.b020686806ed1924 begin -/
  classical
  intro X _ _ m P0 epsilon delta D Paux hPaux hprivacy M hDP f g
  let d : ℝ := tangentDist f.val g.val
  change ∀ᶠ n : ℕ in atTop, _
  obtain ⟨Nf, _, hf⟩ := hPaux f
  obtain ⟨Ng, _, hg⟩ := hPaux g
  filter_upwards [eventually_ge_atTop Nf, eventually_ge_atTop Ng] with n hnf hng
  intro hn
  dsimp only
  obtain ⟨hτ, hfn, hfden⟩ := hf n hnf
  obtain ⟨_, hgn, hgden⟩ := hg n hng
  obtain ⟨hε, hδ⟩ := hprivacy n hn
  let a : ℝ := Real.exp (epsilon n) - 1
  let γ : ℝ := gamma (epsilon n) (delta n)
  let k : ℝ := kappaSeq epsilon delta n
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hτeq : tau epsilon delta n = (n : ℝ) * γ := rfl
  have hγ : 0 < γ := by
    rw [hτeq] at hτ
    exact pos_of_mul_pos_right hτ hnR.le
  have hk : k = a / γ := rfl
  have hka : k * γ = a := (eq_div_iff hγ.ne').mp hk
  have hγa : γ = a + delta n := rfl
  have hkd : (1 - k) * γ = delta n := by
    rw [sub_mul, one_mul, hka, hγa]
    ring
  have hbase : a * (d / tau epsilon delta n) = k * d / (n : ℝ) := by
    rw [hτeq, ← hka]
    field_simp [hnR.ne', hγ.ne']
    <;> ring
  have hderiv : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => (1 + k * x / (n : ℝ)) ^ n)
        (k * (1 + k * s / (n : ℝ)) ^ (n - 1)) s := by
    intro s
    have hlin : HasDerivAt (fun x : ℝ => 1 + k * x / (n : ℝ)) (k / (n : ℝ)) s := by
      simpa using ((((hasDerivAt_id s).const_mul k).div_const (n : ℝ)).const_add 1)
    convert hlin.pow n using 1
    field_simp [hnR.ne']
    <;> ring
  have hFTC : k * (∫ s in (0 : ℝ)..d, (1 + k * s / (n : ℝ)) ^ (n - 1)) =
      (1 + k * d / (n : ℝ)) ^ n - 1 := by
    rw [← intervalIntegral.integral_const_mul]
    have hcont : Continuous (fun s : ℝ => k * (1 + k * s / (n : ℝ)) ^ (n - 1)) := by
      fun_prop
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) (hcont.intervalIntegrable 0 d)
  have hallow :
      (if a = 0 then (n : ℝ) * delta n * (d / tau epsilon delta n)
       else delta n / a * ((1 + a * (d / tau epsilon delta n)) ^ n - 1)) =
      (1 - k) * (∫ s in (0 : ℝ)..d, (1 + k * s / (n : ℝ)) ^ (n - 1)) := by
    by_cases ha : a = 0
    · have hk0 : k = 0 := by simp [hk, ha]
      have hδγ : delta n = γ := by simp [hγa, ha]
      rw [if_pos ha, hδγ, hτeq, hk0, ← mul_div_assoc,
        mul_div_cancel_left₀ _ (mul_ne_zero hnR.ne' hγ.ne')]
      simp
    · rw [if_neg ha, hbase, ← hFTC]
      have hratio : delta n / a * k = 1 - k := by
        rw [← hka] at ha
        rw [← hkd, ← hka]
        have hkne : k ≠ 0 := fun h => ha (by simp [h])
        field_simp [hkne, hγ.ne']
        <;> ring
      rw [← mul_assoc, hratio]
  have hpriv' : PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.Private
      (epsilon n) (delta n) (M n) := hDP n hn
  have hfinite := PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.paper_06ea64073b234d37b7abe16b8f7eb0a7
    hn (epsilon n) (delta n) hε hδ (M n) hpriv' (Paux n f) (Paux n g)
  dsimp only at hfinite
  have htv : PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist
      (Paux n f) (Paux n g) = d / tau epsilon delta n := by
    unfold PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.eventTVDist
    let μ : Measure X := P0
    let T : ℝ := tau epsilon delta n
    have hmass (u : Lp ℝ 1 μ) (p : ProbabilityMeasure X)
        (hu : ∀ᵐ x ∂μ, 0 ≤ 1 + u x / T)
        (hp : (p : Measure X) = μ.withDensity (fun x => ENNReal.ofReal (1 + u x / T)))
        (H : Set X) (hH : MeasurableSet H) :
        (p : Measure X).real H = ∫ x in H, (1 + u x / T) ∂μ := by
      have hiu : Integrable (fun x => 1 + u x / T) μ := by
        have hc : Integrable (fun _ : X => (1 : ℝ)) μ := by
          dsimp [μ]
          exact integrable_const 1
        exact hc.add ((L1.integrable_coeFn u).div_const T)
      rw [Measure.real, hp, withDensity_apply _ hH]
      apply (integral_eq_lintegral_of_nonneg_ae _ hiu.aestronglyMeasurable.restrict).symm
      exact ae_restrict_of_ae hu
    let w : X → ℝ := fun x => f.val.val x - g.val.val x
    have hfI := L1.integrable_coeFn f.val.val
    have hgI := L1.integrable_coeFn g.val.val
    have hwI : Integrable w μ := hfI.sub hgI
    have hw0 : (∫ x, w x ∂μ) = 0 := by
      dsimp only [w]
      rw [integral_sub hfI hgI, f.val.property, g.val.property, sub_self]
    have hdiff (H : Set X) (hH : MeasurableSet H) :
        (Paux n f : Measure X).real H - (Paux n g : Measure X).real H =
          (∫ x in H, w x ∂μ) / T := by
      rw [hmass _ _ hfn hfden H hH, hmass _ _ hgn hgden H hH]
      have hc : Integrable (fun _ : X => (1 : ℝ)) (μ.restrict H) := by
        have hc' : Integrable (fun _ : X => (1 : ℝ)) (P0 : Measure X) := integrable_const 1
        exact hc'.integrableOn
      rw [integral_add hc (hfI.integrableOn.div_const T),
        integral_add hc (hgI.integrableOn.div_const T)]
      have hwH : (∫ x in H, w x ∂μ) =
          (∫ x in H, f.val.val x ∂μ) - (∫ x in H, g.val.val x ∂μ) := by
        exact integral_sub hfI.integrableOn hgI.integrableOn
      rw [integral_div, integral_div, hwH]
      ring
    have hnorm : (∫ x, ‖w x‖ ∂μ) = 2 * d := by
      let u : Lp ℝ 1 μ := f.val.val - g.val.val
      have heq : (fun x => ‖u x‖) =ᶠ[ae μ] fun x => ‖w x‖ := by
        filter_upwards [Lp.coeFn_sub f.val.val g.val.val] with x hx
        exact congrArg norm hx
      calc
        (∫ x, ‖w x‖ ∂μ) = ∫ x, ‖u x‖ ∂μ := integral_congr_ae heq.symm
        _ = ‖u‖ := by
          rw [integral_norm_eq_lintegral_enorm (L1.integrable_coeFn u).aestronglyMeasurable,
            Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
        _ = 2 * d := by dsimp [u, d, tangentDist]; ring
    have hcompl (H : Set X) (hH : MeasurableSet H) :
        (∫ x in Hᶜ, w x ∂μ) = -(∫ x in H, w x ∂μ) := by
      rw [setIntegral_compl hH hwI, hw0, zero_sub]
    have hnormsum (H : Set X) (hH : MeasurableSet H) :
        (∫ x in H, ‖w x‖ ∂μ) + (∫ x in Hᶜ, ‖w x‖ ∂μ) = 2 * d :=
      (integral_add_compl hH hwI.norm).trans hnorm
    have hub (H : Set X) (hH : MeasurableSet H) :
        |(Paux n f : Measure X).real H - (Paux n g : Measure X).real H| ≤ d / T := by
      have h₁ := norm_integral_le_integral_norm (μ := μ.restrict H) w
      have h₂ := norm_integral_le_integral_norm (μ := μ.restrict Hᶜ) w
      rw [hcompl H hH, norm_neg] at h₂
      rw [Real.norm_eq_abs] at h₁ h₂
      rw [hdiff H hH, abs_div, abs_of_pos hτ]
      exact div_le_div_of_nonneg_right (by linarith only [h₁, h₂, hnormsum H hH]) hτ.le
    let wm : X → ℝ := hwI.aestronglyMeasurable.mk w
    have hwm : Measurable wm := hwI.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have heq : w =ᶠ[ae μ] wm := hwI.aestronglyMeasurable.ae_eq_mk
    let H : Set X := {x | 0 ≤ wm x}
    have hH : MeasurableSet H := measurableSet_le measurable_const hwm
    have hpos : (∫ x in H, ‖w x‖ ∂μ) = ∫ x in H, w x ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) hH, ae_restrict_of_ae heq] with x hx he
      have hx' : 0 ≤ wm x := hx
      rw [Real.norm_eq_abs, abs_of_nonneg (he ▸ hx')]
    have hneg : (∫ x in Hᶜ, ‖w x‖ ∂μ) = -(∫ x in Hᶜ, w x ∂μ) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := μ) hH.compl, ae_restrict_of_ae heq] with x hx he
      have hx' : ¬ 0 ≤ wm x := hx
      rw [Real.norm_eq_abs, abs_of_neg (he ▸ lt_of_not_ge hx')]
    have hatt : (∫ x in H, w x ∂μ) = d := by
      have hs := hnormsum H hH
      rw [hpos, hneg, hcompl H hH, neg_neg] at hs
      linarith only [hs]
    have hd : 0 ≤ d := by
      dsimp [d, tangentDist]
      positivity
    let S : Set ℝ := {r | ∃ H : Set X, MeasurableSet H ∧
      r = |(Paux n f : Measure X).real H - (Paux n g : Measure X).real H|}
    change sSup S = d / T
    have hall : ∀ r ∈ S, r ≤ d / T := by
      intro r hr
      obtain ⟨J, hJ, rfl⟩ := hr
      exact hub J hJ
    have hmem : d / T ∈ S := by
      refine ⟨H, hH, ?_⟩
      rw [hdiff H hH, hatt, abs_of_nonneg (div_nonneg hd hτ.le)]
    exact le_antisymm (csSup_le ⟨_, hmem⟩ hall) (le_csSup ⟨_, hall⟩ hmem)
  rw [htv] at hfinite
  intro A hA
  letI : IsMarkovKernel (M n) := (hDP n hn).1
  let i : Vec m → CompactOutput m := OnePoint.some
  have hi : Measurable i := OnePoint.continuous_coe.measurable
  have hmap (p : ProbabilityMeasure X) :
      (↑(compactReleaseLaw (M n) p) : Measure (CompactOutput m)).real A =
      (PaperProofTasks.job_paper_06ea64073b234d37b7abe16b8f7eb0a7.Statlib.Imported.iidReleaseLaw
        (M n) p).real (i ⁻¹' A) := by
    have heq : (↑(compactReleaseLaw (M n) p) : Measure (CompactOutput m)) =
        Measure.map i (⇑(M n) ∘ₘ Measure.pi (fun _ : Fin n => (p : Measure X))) := by
      unfold compactReleaseLaw
      exact ProbabilityMeasure.toMeasure_map _ _
    rw [heq, Measure.real, Measure.map_apply hi hA]
    rfl
  have hcomp := (hfinite (i ⁻¹' A) (hi hA)).1
  change _ ≤ (1 + a * (d / tau epsilon delta n)) ^ n * _ + _ at hcomp
  rw [hallow, hbase] at hcomp
  rw [hmap (Paux n f), hmap (Paux n g)]
  exact hcomp
  /- @proof-region region.target-node.session.b020686806ed1924 end -/

end Statlib.Imported

