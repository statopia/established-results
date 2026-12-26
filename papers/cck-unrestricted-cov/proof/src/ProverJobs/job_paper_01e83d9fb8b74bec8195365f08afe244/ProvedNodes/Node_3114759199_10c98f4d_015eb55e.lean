import Statlib.StatFoundation.RandomVariable.Gaussian.Standard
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
theorem g2_standard_gaussian_split_laws_10c98f4d : ∀ (r : ℕ) (hr : 0 < r) (μ : Measure (g2Space r)) [IsProbabilityMeasure μ]
    (hμ : Measure.map (fun (x : g2Space r) (j : Fin r) => x j) μ =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r)
    (σ : ℝ) (hσ : 0 ≤ σ),
    let muA : Measure (g2Space r) := Measure.map (fun x : g2Space r => σ • x) μ
    let muF : Measure (g2Space r) :=
      Measure.map (fun xy : g2Space r × g2Space r => σ • xy.1 + σ • xy.2) (μ.prod μ)
    IsGaussian muA ∧ IsGaussian muF ∧
    muF = Measure.map (fun x : g2Space r => (Real.sqrt 2 * σ) • x) μ ∧
    MemLp (fun x : g2Space r => x) 2 muA ∧
    MemLp (fun x : g2Space r => x) 2 muF ∧
    (∫ x : g2Space r, x ∂muA) = 0 ∧
    (∫ x : g2Space r, x ∂muF) = 0 ∧
    (∀ j k : Fin r,
      (∫ x : g2Space r, x j * x k ∂muA) = (if j = k then σ ^ (2 : ℕ) else 0) ∧
      (∫ x : g2Space r, x j * x k ∂muF) = (if j = k then 2 * σ ^ (2 : ℕ) else 0)) := by
  /- @proof-region region.target-node.session.ae705ba9dbdbacf6 begin -/
  classical
  intro r hr μ hprob hμ σ hσ
  dsimp only
  let E := g2Space r
  let e : E ≃L[ℝ] (Fin r → ℝ) := PiLp.continuousLinearEquiv 2 ℝ _
  have he : Measure.map e μ = _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r := hμ
  let S (a : ℝ) : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  let T : E × E → E := fun xy => σ • xy.1 + σ • xy.2
  have hT : Measurable T := by
    exact ((S σ).continuous.measurable.comp measurable_fst).add
      ((S σ).continuous.measurable.comp measurable_snd)
  let V (c : Fin r → ℝ) : NNReal := ∑ j, ⟨c j ^ 2, sq_nonneg _⟩
  have hlin (c : Fin r → ℝ) :
      Measure.map (fun x : E => ∑ j, c j * e x j) μ = gaussianReal 0 (V c) := by
    have hmeas : Measurable (fun z : Fin r → ℝ => ∑ j, c j * z j) := by
      fun_prop
    change Measure.map ((fun z : Fin r → ℝ => ∑ j, c j * z j) ∘ e) μ = _
    rw [← Measure.map_map hmeas e.continuous.measurable, he]
    exact _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr c
  have hproj (L : E →L[ℝ] ℝ) : ∃ v, Measure.map L μ = gaussianReal 0 v := by
    let c : Fin r → ℝ := fun j => L (e.symm (Pi.single j 1))
    have hrepr (x : E) : (∑ j, c j * e x j) = L x := by
      let b (j : Fin r) : Fin r → ℝ := Pi.single j 1
      have hb (j : Fin r) : e x j • b j = Pi.single j (e x j) := by
        funext i
        by_cases hij : i = j <;> simp [b, Pi.single, Function.update_apply, hij]
      have hx : (∑ j : Fin r, e x j • b j) = e x := by
        simp_rw [hb]
        funext i
        simp
      have hh := congrArg (fun z => L (e.symm z)) hx
      simpa [c, map_sum, map_smul, mul_comm] using hh
    exact ⟨V c, by simpa only [hrepr] using hlin c⟩
  let ν (a : ℝ) : Measure E := Measure.map (S a) μ
  let ξ : Measure E := Measure.map T (μ.prod μ)
  have hscale (L : E →L[ℝ] ℝ) (v : NNReal)
      (hL : Measure.map L μ = gaussianReal 0 v) (a : ℝ) :
      Measure.map L (ν a) = gaussianReal 0 (⟨a ^ 2, sq_nonneg _⟩ * v) := by
    have ha : Measurable (fun x : ℝ => a * x) := by fun_prop
    calc
      Measure.map L (ν a) = Measure.map (fun x : ℝ => a * x) (Measure.map L μ) := by
        dsimp only [ν]
        rw [Measure.map_map L.continuous.measurable (S a).continuous.measurable,
          Measure.map_map ha L.continuous.measurable]
        congr 1
        funext x
        change L (a • x) = a * L x
        rw [map_smul]
        rfl
      _ = _ := by rw [hL, gaussianReal_map_const_mul, mul_zero]
  letI hgauss (a : ℝ) : IsGaussian (ν a) := isGaussian_of_map_eq_gaussianReal (fun L => by
    obtain ⟨v, hv⟩ := hproj L
    exact ⟨0, _, hscale L v hv a⟩)
  have hsq : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsplit : ξ = ν (Real.sqrt 2 * σ) := by
    letI : IsFiniteMeasure ξ := Measure.isFiniteMeasure_map _ _
    letI : IsFiniteMeasure (ν (Real.sqrt 2 * σ)) := Measure.isFiniteMeasure_map _ _
    apply Measure.ext_of_charFunDual
    funext L
    have hp : Measure.map L ξ = Measure.map L (ν (Real.sqrt 2 * σ)) := by
      obtain ⟨v, hv⟩ := hproj L
      let K := L.comp (S σ)
      have hk : Measure.map K μ = gaussianReal 0 (⟨σ ^ 2, sq_nonneg _⟩ * v) := by
        change Measure.map (L ∘ S σ) μ = _
        rw [← Measure.map_map L.continuous.measurable (S σ).continuous.measurable]
        exact hscale L v hv σ
      have hf : Measure.map (fun xy : E × E => K xy.1) (μ.prod μ) = Measure.map K μ := by
        change Measure.map (K ∘ Prod.fst) (μ.prod μ) = _
        rw [← Measure.map_map K.continuous.measurable measurable_fst, Measure.map_fst_prod]
        simp
      have hg : Measure.map (fun xy : E × E => K xy.2) (μ.prod μ) = Measure.map K μ := by
        change Measure.map (K ∘ Prod.snd) (μ.prod μ) = _
        rw [← Measure.map_map K.continuous.measurable measurable_snd, Measure.map_snd_prod]
        simp
      have hadd := gaussianReal_add_gaussianReal_of_indepFun
        (indepFun_prod (μ := μ) (ν := μ) K.continuous.measurable K.continuous.measurable)
        (hf.trans hk) (hg.trans hk)
      have hcomp : L ∘ T = (fun xy : E × E => K xy.1) + (fun xy : E × E => K xy.2) := by
        funext xy
        change L (σ • xy.1 + σ • xy.2) = L (σ • xy.1) + L (σ • xy.2)
        rw [map_add]
      dsimp only [ξ]
      rw [Measure.map_map L.continuous.measurable hT, hcomp, hadd, hscale L v hv, zero_add]
      congr 1
      apply Subtype.ext
      change σ ^ 2 * (v : ℝ) + σ ^ 2 * (v : ℝ) = (Real.sqrt 2 * σ) ^ 2 * (v : ℝ)
      rw [hsq]
      ring
    have hc := congrArg (fun m : Measure ℝ => charFunDual m (ContinuousLinearMap.id ℝ ℝ)) hp
    simpa only [charFunDual_map, ContinuousLinearMap.id_comp] using hc
  let P (j : Fin r) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp e.toContinuousLinearMap
  have hmean (a : ℝ) (L : E →L[ℝ] ℝ) (v : NNReal)
      (hv : Measure.map L (ν a) = gaussianReal 0 v) : ∫ x, L x ∂ν a = 0 := by
    calc
      (∫ x, L x ∂ν a) = ∫ y : ℝ, y ∂Measure.map L (ν a) :=
        (integral_map L.continuous.measurable.aemeasurable
          continuous_id.aestronglyMeasurable).symm
      _ = 0 := by rw [hv, integral_id_gaussianReal]
  have hsecond (a : ℝ) (L : E →L[ℝ] ℝ) (v : NNReal)
      (hv : Measure.map L (ν a) = gaussianReal 0 v) : ∫ x, (L x) ^ 2 ∂ν a = (v : ℝ) := by
    have hv' := variance_map (X := id) (μ := ν a) (Y := L)
      measurable_id.aemeasurable L.continuous.measurable.aemeasurable
    change _ = ProbabilityTheory.variance (fun x => L x) (ν a) at hv'
    rw [hv, variance_id_gaussianReal, variance_eq_integral L.continuous.measurable.aemeasurable,
      hmean a L v hv] at hv'
    simpa only [sub_zero] using hv'.symm
  let C (j : Fin r) (i : Fin r) : ℝ := if i = j then 1 else 0
  have hc (j : Fin r) (x : E) : (∑ i, C j i * e x i) = P j x := by
    change (∑ i, C j i * e x i) = e x j
    simp [C, ite_mul, Finset.sum_ite_eq']
  have hV (c : Fin r → ℝ) : (V c : ℝ) = ∑ i, (c i) ^ 2 :=
    NNReal.coe_sum Finset.univ (fun i => ⟨(c i) ^ 2, sq_nonneg _⟩)
  have hcV (j : Fin r) : V (C j) = 1 := by
    apply Subtype.ext
    change (V (C j) : ℝ) = (1 : ℝ)
    rw [hV]
    simp [C, Finset.sum_ite_eq']
  have hp (j : Fin r) : Measure.map (P j) μ = gaussianReal 0 1 := by
    simpa only [hc, hcV] using hlin (C j)
  have hzero (a : ℝ) : (∫ x : E, x ∂ν a) = 0 := by
    apply e.injective
    funext j
    change P j (∫ x : E, x ∂ν a) = 0
    have hd : Integrable (fun x : E => x) (ν a) := IsGaussian.integrable_id
    rw [← (P j).integral_comp_comm hd]
    exact hmean a (P j) _ (hscale (P j) 1 (hp j) a)
  have hdiag (a : ℝ) (j : Fin r) : ∫ x, (P j x) ^ 2 ∂ν a = a ^ 2 := by
    simpa only [mul_one] using hsecond a (P j) _ (hscale (P j) 1 (hp j) a)
  have hpair (j k : Fin r) (hjk : j ≠ k) :
      Measure.map (P j + P k) μ = gaussianReal 0 2 := by
    let c (i : Fin r) := C j i + C k i
    have hf (x : E) : (∑ i, c i * e x i) = (P j + P k) x := by
      change (∑ i, (C j i + C k i) * e x i) = P j x + P k x
      simp only [add_mul, Finset.sum_add_distrib, hc]
    have hv : V c = 2 := by
      apply Subtype.ext
      change (V c : ℝ) = (2 : ℝ)
      rw [hV]
      have hh (i : Fin r) : (c i) ^ 2 = C j i + C k i := by
        by_cases hi : i = j
        · subst i
          simp [c, C, hjk]
        · by_cases hik : i = k
          · subst i
            simp [c, C, Ne.symm hjk]
          · simp [c, C, hi, hik]
      simp only [hh, Finset.sum_add_distrib]
      simp [C, Finset.sum_ite_eq']
      norm_num
    simpa only [hf, hv] using hlin c
  have hmoment (a : ℝ) (j k : Fin r) :
      (∫ x : E, x j * x k ∂ν a) = if j = k then a ^ 2 else 0 := by
    change (∫ x : E, P j x * P k x ∂ν a) = _
    by_cases hjk : j = k
    · subst k
      simpa only [if_pos rfl, pow_two] using hdiag a j
    · rw [if_neg hjk]
      have hs : (∫ x, ((P j + P k) x) ^ 2 ∂ν a) = a ^ 2 * 2 :=
        hsecond a (P j + P k) _ (hscale (P j + P k) 2 (hpair j k hjk) a)
      have hi (L : E →L[ℝ] ℝ) : Integrable (fun x => (L x) ^ 2) (ν a) := by
        have hm : MemLp (fun x : E => x) 2 (ν a) := IsGaussian.memLp_two_fun_id
        exact (L.lipschitz.comp_memLp L.map_zero hm).integrable_sq
      have hid (x : E) :
          2 * (P j x * P k x) = ((P j + P k) x) ^ 2 - ((P j x) ^ 2 + (P k x) ^ 2) := by
        change 2 * (P j x * P k x) = (P j x + P k x) ^ 2 - ((P j x) ^ 2 + (P k x) ^ 2)
        ring
      have hv : 2 * (∫ x : E, P j x * P k x ∂ν a) = a ^ 2 * 2 - (a ^ 2 + a ^ 2) := by
        rw [← integral_const_mul]
        simp only [hid]
        have hsum : Integrable (fun x => (P j x) ^ 2 + (P k x) ^ 2) (ν a) :=
          (hi (P j)).add (hi (P k))
        rw [integral_sub (hi (P j + P k)) hsum,
          integral_add (hi (P j)) (hi (P k)), hs, hdiag, hdiag]
      linarith
  change IsGaussian (ν σ) ∧ IsGaussian ξ ∧ ξ = ν (Real.sqrt 2 * σ) ∧
    MemLp (fun x : E => x) 2 (ν σ) ∧ MemLp (fun x : E => x) 2 ξ ∧
    (∫ x : E, x ∂ν σ) = 0 ∧ (∫ x : E, x ∂ξ) = 0 ∧
    (∀ j k : Fin r,
      (∫ x : E, x j * x k ∂ν σ) = (if j = k then σ ^ 2 else 0) ∧
      (∫ x : E, x j * x k ∂ξ) = (if j = k then 2 * σ ^ 2 else 0))
  rw [hsplit]
  refine ⟨hgauss _, hgauss _, rfl, IsGaussian.memLp_two_fun_id,
    IsGaussian.memLp_two_fun_id, hzero _, hzero _, fun j k => ⟨hmoment σ j k, ?_⟩⟩
  simpa only [hsq] using hmoment (Real.sqrt 2 * σ) j k
  /- @proof-region region.target-node.session.ae705ba9dbdbacf6 end -/

end Statlib.Imported

