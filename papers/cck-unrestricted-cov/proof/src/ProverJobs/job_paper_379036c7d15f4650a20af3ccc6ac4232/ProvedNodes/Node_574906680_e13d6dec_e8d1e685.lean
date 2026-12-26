import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_1772274266_9f61a296_0ae07701
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_341081961_985d94f6_b099c804

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem facet_tube_mass_e13d6dec : ∃ c1 : ℝ, 0 < c1 ∧
      ∀ (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
        (u : Fin m → Support r) (hu : ∀ a : Fin m, ‖u a‖ = 1)
        (hli : LinearIndependent ℝ u)
        (R : Support r → ℝ) (hLip : LipschitzWith 1 R)
        (hR : ∀ (a : Fin m) (g : Support r), 1 + |Inner.inner ℝ (u a) g| ≤ R g),
        let F : (Fin m → ℝ) → ℝ := fun b => (standardLaw r).real (region u b 0)
        let F1 : Fin m → (Fin m → ℝ) → ℝ := fun j b =>
          deriv (fun t : ℝ => F (Function.update b j t)) (b j)
        ∀ (b : Fin m → ℝ) (j : Fin m),
          let E : Set (Support r) := {g : Support r | ∃ (x : Support r) (t : ℝ),
            Inner.inner ℝ (u j) x = b j ∧
            (∀ a : Fin m, a ≠ j → Inner.inner ℝ (u a) x < b a) ∧
            0 < t ∧ t < 1 / (4 * R x) ∧ g = x + t • u j}
          MeasurableSet E ∧
            c1 * (1 + (b j) ^ 2) * F1 j b ≤
              (∫ w, E.indicator (fun g : Support r => (R g) ^ 3) w ∂(standardLaw r)) := by
  /- @proof-region region.target-node.session.d320cb480abb289c begin -/
  classical
  refine ⟨(3 / 4 : ℝ)^3 * Real.exp (-(1 / 4 + 1 / 32)) / 4, by positivity, ?_⟩
  intro m r hm hr u hu hli R hLip hR F F1 b j E
  let v := u j
  let L : Support r → ℝ := fun g => Inner.inner ℝ v g
  let T : Support r → ℝ := fun g => L g - b j
  let X : Support r → Support r := fun g => g - T g • v
  have hv : ‖v‖ = 1 := hu j
  have hself : Inner.inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hRad (g : Support r) : 1 ≤ R g := by linarith [hR j g, abs_nonneg (L g)]
  have hX (g : Support r) : L (X g) = b j := by
    change Inner.inner ℝ v (g - (L g - b j) • v) = b j
    rw [inner_sub_right, inner_smul_right, hself]
    change L g - (L g - b j) * 1 = b j
    ring
  have hrec (g : Support r) : g = X g + T g • v := by
    dsimp [X]
    abel
  have hmem (g : Support r) : g ∈ E ↔
      (∀ a : Fin m, a ≠ j → Inner.inner ℝ (u a) (X g) < b a) ∧
        0 < T g ∧ T g < 1 / (4 * R (X g)) := by
    constructor
    · rintro ⟨x, t, hx, ha, ht, ht', rfl⟩
      have htx : T (x + t • v) = t := by
        change Inner.inner ℝ v (x + t • v) - b j = t
        rw [inner_add_right, inner_smul_right, hself]
        change L x = b j at hx
        change L x + t * 1 - b j = t
        linarith
      have hxx : X (x + t • v) = x := by
        change x + t • v - T (x + t • v) • v = x
        rw [htx]
        abel
      rw [htx, hxx]
      exact ⟨ha, ht, ht'⟩
    · rintro ⟨ha, ht, ht'⟩
      exact ⟨X g, T g, hX g, ha, ht, ht', hrec g⟩
  have hTc : Continuous T := (continuous_const.inner continuous_id).sub continuous_const
  have hXc : Continuous X := continuous_id.sub (hTc.smul continuous_const)
  have hcut : Continuous (fun g : Support r => 1 / (4 * R (X g))) :=
    continuous_const.div (continuous_const.mul (hLip.continuous.comp hXc))
      (fun g => by linarith [hRad (X g)])
  have hE : MeasurableSet E := by
    have hEq : E = (⋂ a : Fin m, ⋂ (_ : a ≠ j),
        {g : Support r | Inner.inner ℝ (u a) (X g) < b a}) ∩
        ({g : Support r | 0 < T g} ∩ {g : Support r | T g < 1 / (4 * R (X g))}) := by
      ext g
      simpa using hmem g
    rw [hEq]
    exact (MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      measurableSet_lt (continuous_const.inner hXc).measurable measurable_const).inter
      ((measurableSet_lt measurable_const hTc.measurable).inter
        (measurableSet_lt hTc.measurable hcut.measurable))
  refine ⟨hE, ?_⟩
  let D : Support r → Support r := fun g => g - L g • v
  let μ : Measure (Support r) := standardLaw r
  let ν : Measure (Support r) := Measure.map D μ
  have hsplit : Measure.map (fun g : Support r => (D g, L g)) μ =
      ν.prod (gaussianReal 0 1) := standard_law_unit_residual_axial_prod_985d94f6 r hr v hv
  have hLc : Continuous L := continuous_const.inner continuous_id
  have hDc : Continuous D := continuous_id.sub (hLc.smul continuous_const)
  have hD (g : Support r) : D g = (ℝ ∙ v)ᗮ.starProjection g := by
    have h := Submodule.starProjection_add_starProjection_orthogonal (K := ℝ ∙ v) g
    rw [Submodule.starProjection_unit_singleton ℝ hv, add_comm] at h
    exact sub_eq_of_eq_add h.symm
  let A : Set (Support r) := {h | ∀ a : Fin m, a ≠ j →
    Inner.inner ℝ (u a) (b j • v + h) < b a}
  have hA : MeasurableSet A := by
    have hEq : A = ⋂ a : Fin m, ⋂ (_ : a ≠ j),
        {h : Support r | Inner.inner ℝ (u a) (b j • v + h) < b a} := by
      ext h
      simp [A]
    rw [hEq]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun _ =>
      measurableSet_lt (continuous_const.inner (continuous_const.add continuous_id)).measurable
        measurable_const
  have hF : F1 j b = gaussianPDFReal 0 1 (b j) * ν.real A := by
    have hbc := gaussian_boundary_calculus_9f61a296 m r hm hr u hu hli
    have hcenter := (hbc.2.1 b {j} (Or.inl (by simp))).2
    have hjspan : Submodule.span ℝ (u '' (({j} : Finset (Fin m)) : Set (Fin m))) = ℝ ∙ v := by
      simp [v, Set.image_singleton]
    have hz := hcenter (b j • v) (by
      refine ⟨?_, ?_⟩
      · change b j • v ∈ Submodule.span ℝ (u '' (({j} : Finset (Fin m)) : Set (Fin m)))
        rw [hjspan]
        exact (ℝ ∙ v).smul_mem _ (Submodule.mem_span_singleton_self v)
      · intro i hi
        have hij : i = j := by simpa using hi
        subst i
        change Inner.inner ℝ v (b j • v) = b j
        rw [inner_smul_right, hself, mul_one])
    have h := (hbc.2.2.1 b j).1
    dsimp only at hz h
    rw [← hz] at h
    have hproj (g : Support r) :
        (Submodule.span ℝ (u '' (({j} : Finset (Fin m)) : Set (Fin m))))ᗮ.starProjection g = D g := by
      rw [hD g]
      exact congrArg (fun K : Submodule ℝ (Support r) => Kᗮ.starProjection g) hjspan
    simpa only [F1, A, ν, μ, Finset.mem_singleton, hproj] using h
  let C : ℝ := (3 / 4)^3 * Real.exp (-(1 / 4 + 1 / 32)) / 4
  change C * (1 + (b j)^2) * F1 j b ≤ _
  rw [hF]
  have hlocal (x : Support r) (hx : L x = b j) (t : ℝ) (ht : 0 < t)
      (ht' : t < 1 / (4 * R x)) :
      (3 / 4 * R x)^3 * (Real.exp (-(1 / 4 + 1 / 32)) * gaussianPDFReal 0 1 (b j)) ≤
        R (x + t • v)^3 * gaussianPDFReal 0 1 (b j + t) := by
    have hpos : 0 < 4 * R x := by linarith [hRad x]
    have htr : t * (4 * R x) < 1 := (lt_div_iff₀ hpos).mp ht'
    have htq : t ≤ 1 / 4 := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr (hRad x))]
    have hab : |b j| ≤ R x := by
      have h : 1 + |L x| ≤ R x := hR j x
      rw [hx] at h
      linarith
    have hbt : b j * t ≤ 1 / 4 := by
      have hbj := (abs_le.mp hab).2
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hbj)]
    have htt : t^2 ≤ (1/4 : ℝ)^2 := pow_le_pow_left₀ ht.le htq 2
    have hpdf : Real.exp (-(1 / 4 + 1 / 32)) * gaussianPDFReal 0 1 (b j) ≤
        gaussianPDFReal 0 1 (b j + t) := by
      simp only [gaussianPDFReal_def, NNReal.coe_one, sub_zero, mul_one]
      rw [← mul_assoc, mul_comm (Real.exp (-(1 / 4 + 1 / 32))), mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith
    have hdist : dist (R x) (R (x + t • v)) ≤ t := by
      rw [dist_comm]
      simpa [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv] using
        hLip.dist_le_mul (x + t • v) x
    have hlower : 3 / 4 * R x ≤ R (x + t • v) := by
      rw [dist_eq_norm, Real.norm_eq_abs] at hdist
      have h := (abs_le.mp hdist).2
      linarith [hRad x]
    have hRx : 0 ≤ R x := by linarith [hRad x]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) hlower 3) hpdf
    · unfold gaussianPDFReal
      positivity
    · have := hRad (x + t • v)
      positivity
  have hsq (x : Support r) (hx : L x = b j) : 1 + (b j)^2 ≤ (R x)^2 := by
    have hh : 1 + |L x| ≤ R x := hR j x
    rw [hx] at hh
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |b j|) hh 2
    nlinarith [sq_abs (b j), abs_nonneg (b j)]
  have hInt : Integrable (E.indicator (fun g : Support r => (R g)^3)) μ := by
    apply Integrable.indicator _ hE
    let e := (EuclideanSpace.equiv (Fin r) ℝ).symm
    let μ₀ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
    change Integrable (fun g : Support r => (R g)^3) (Measure.map e μ₀)
    have hc : Continuous (fun g : Support r => (R g)^3) := hLip.continuous.pow 3
    apply (integrable_map_measure hc.aestronglyMeasurable e.continuous.measurable.aemeasurable).2
    have hmajor := (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg
      r (r : ℝ) (by positivity)).const_mul (6 * Real.exp (R 0))
    refine hmajor.mono' (hc.comp e.continuous).aestronglyMeasurable (.of_forall fun z => ?_)
    have hn : ‖e z‖ ≤ (r : ℝ) * ‖z‖ := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc
        (∑ i : Fin r, ‖(e z).ofLp i‖^2) ≤ ∑ _i : Fin r, ‖z‖^2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z i) 2
        _ = (r : ℝ) * ‖z‖^2 := by simp [nsmul_eq_mul]
        _ ≤ ((r : ℝ) * ‖z‖)^2 := by
          have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
          have h := mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ (r : ℝ) by positivity)
          nlinarith [mul_nonneg h (sq_nonneg ‖z‖)]
    have hl := hLip.dist_le_mul (e z) 0
    have hb : R (e z) ≤ R 0 + (r : ℝ) * ‖z‖ := by
      rw [dist_eq_norm, Real.norm_eq_abs] at hl
      simp [dist_eq_norm] at hl
      linarith [le_abs_self (R (e z) - R 0)]
    have hp : 0 ≤ R (e z) := le_trans (by norm_num) (hRad _)
    have hpow := Real.pow_div_factorial_le_exp (R (e z)) hp 3
    change ‖R (e z)^3‖ ≤ (6 * Real.exp (R 0)) * Real.exp ((r : ℝ) * ‖z‖)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp _)]
    calc
      R (e z)^3 ≤ 6 * Real.exp (R (e z)) := by norm_num at hpow; linarith
      _ ≤ 6 * Real.exp (R 0 + (r : ℝ) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (by norm_num)
      _ = _ := by rw [Real.exp_add, mul_assoc]
  have hzD (g : Support r) : L (D g) = 0 := by
    change Inner.inner ℝ v (g - L g • v) = 0
    rw [inner_sub_right, inner_smul_right, hself, mul_one]
    exact sub_self _
  let B : Set (Support r) := A ∩ {h | L h = 0}
  have hB : MeasurableSet B := hA.inter (hLc.measurable measurableSet_eq)
  have hBA : ν B = ν A := by
    change Measure.map D μ B = Measure.map D μ A
    rw [Measure.map_apply hDc.measurable hB, Measure.map_apply hDc.measurable hA]
    congr 1
    ext g
    simp [B, hzD]
  let Y : Support r × ℝ → Support r := fun p => p.1 + p.2 • v
  have hYc : Continuous Y := continuous_fst.add (continuous_snd.smul continuous_const)
  have hY (g : Support r) : Y (D g, L g) = g := by
    change g - L g • v + L g • v = g
    abel
  let f : Support r → ℝ := E.indicator (fun g : Support r => (R g)^3)
  have hf : Measurable f := (hLip.continuous.pow 3).measurable.indicator hE
  have hfpos (g : Support r) : 0 ≤ f g := by
    by_cases hg : g ∈ E
    · simpa [f, hg] using pow_nonneg (show 0 ≤ R g by linarith [hRad g]) 3
    · simp [f, hg]
  let M : ℝ := C * (1 + (b j)^2) * gaussianPDFReal 0 1 (b j)
  have hM : 0 ≤ M := by
    dsimp [M, C]
    have := gaussianPDFReal_nonneg 0 1 (b j)
    positivity
  have hpull : ENNReal.ofReal (∫ g, f g ∂μ) =
      ∫⁻ h, ∫⁻ s, ENNReal.ofReal (f (Y (h, s))) ∂(gaussianReal 0 1) ∂ν := by
    have hmeas : Measurable (fun p => ENNReal.ofReal (f (Y p))) :=
      (hf.comp hYc.measurable).ennreal_ofReal
    change Integrable f μ at hInt
    rw [ofReal_integral_eq_lintegral_ofReal hInt (.of_forall hfpos), ← lintegral_prod _ hmeas.aemeasurable,
      ← hsplit, lintegral_map hmeas (hDc.prodMk hLc).measurable]
    simp only [hY]
  have hslice (h : Support r) (hh : h ∈ B) : ENNReal.ofReal M ≤
      ∫⁻ s, ENNReal.ofReal (f (Y (h, s))) ∂(gaussianReal 0 1) := by
    let x : Support r := b j • v + h
    have hx : L x = b j := by
      change Inner.inner ℝ v (b j • v + h) = b j
      rw [inner_add_right, inner_smul_right, hself, mul_one]
      exact add_eq_left.mpr hh.2
    let d : ℝ := 1 / (4 * R x)
    have hd : 0 < d := by dsimp [d]; have := hRad x; positivity
    let I : Set ℝ := Set.Ioo (b j) (b j + d)
    let K : ℝ := (3 / 4 * R x)^3 * (Real.exp (-(1 / 4 + 1 / 32)) * gaussianPDFReal 0 1 (b j))
    have hK : 0 ≤ K := by dsimp [K]; have := hRad x; have := gaussianPDFReal_nonneg 0 1 (b j); positivity
    have hleb : ENNReal.ofReal (K * d) ≤
        ∫⁻ s, ENNReal.ofReal (f (Y (h, s))) ∂(gaussianReal 0 1) := by
      have hc : Continuous (fun s : ℝ => Y (h, s)) :=
        hYc.comp (continuous_const.prodMk continuous_id)
      have hm : Measurable (fun s : ℝ => ENNReal.ofReal (f (Y (h, s)))) :=
        (hf.comp hc.measurable).ennreal_ofReal
      rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hm]
      calc
        ENNReal.ofReal (K * d) = ∫⁻ s, I.indicator (fun _ => ENNReal.ofReal K) s := by
          rw [lintegral_indicator isOpen_Ioo.measurableSet, setLIntegral_const, Real.volume_Ioo,
            ENNReal.ofReal_mul hK]
          congr 1
          congr 1
          dsimp [I]
          ring
        _ ≤ _ := by
          apply lintegral_mono
          intro s
          by_cases hs : s ∈ I
          · have hs' : b j < s ∧ s < b j + d := hs
            let t := s - b j
            have ht : 0 < t := by dsimp [t]; linarith
            have ht' : t < d := by dsimp [t]; linarith
            have hst : b j + t = s := by dsimp [t]; ring
            have heq : Y (h, s) = x + t • v := by
              change h + s • v = b j • v + h + t • v
              conv_lhs => rw [← hst, add_smul]
              abel
            have hmE : Y (h, s) ∈ E := ⟨x, t, hx, hh.1, ht, ht', heq⟩
            simp only [Set.indicator_of_mem hs, Pi.mul_apply, gaussianPDF_def, f,
              Set.indicator_of_mem hmE]
            rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 s), mul_comm (gaussianPDFReal 0 1 s),
              heq, ← hst]
            exact ENNReal.ofReal_le_ofReal (hlocal x hx t ht ht')
          · simp [hs]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hleb
    have hcoef : 0 ≤ C * gaussianPDFReal 0 1 (b j) := by
      have := gaussianPDFReal_nonneg 0 1 (b j)
      dsimp [C]
      positivity
    calc
      M = (C * gaussianPDFReal 0 1 (b j)) * (1 + (b j)^2) := by dsimp [M]; ring
      _ ≤ (C * gaussianPDFReal 0 1 (b j)) * (R x)^2 :=
        mul_le_mul_of_nonneg_left (hsq x hx) hcoef
      _ = K * d := by
        have hRx : R x ≠ 0 := by linarith [hRad x]
        dsimp [C, K, d]
        field_simp
        <;> ring
  letI : IsProbabilityMeasure μ := by
    unfold μ standardLaw
    letI : IsProbabilityMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r) := by
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.standardPi
      infer_instance
    apply Measure.isProbabilityMeasure_map
    exact (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.aemeasurable
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hDc.measurable.aemeasurable
  rw [← mul_assoc]
  change M * ν.real A ≤ ∫ g, f g ∂μ
  refine (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hfpos)).mp ?_
  rw [hpull, ENNReal.ofReal_mul hM, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν A), ← hBA,
    ← setLIntegral_const B (ENNReal.ofReal M), ← lintegral_indicator hB]
  apply lintegral_mono
  intro h
  by_cases hh : h ∈ B
  · simpa only [Set.indicator_of_mem hh] using hslice h hh
  · simp [hh]
  /- @proof-region region.target-node.session.d320cb480abb289c end -/

end

end Statlib.Imported

