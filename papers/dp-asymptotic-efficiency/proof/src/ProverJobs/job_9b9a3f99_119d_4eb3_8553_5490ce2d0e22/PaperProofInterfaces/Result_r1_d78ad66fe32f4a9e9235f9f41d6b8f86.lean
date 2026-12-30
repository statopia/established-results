import Lean
import ProverJobs.job_paper_851b789ed48e4a0faf7157b60f7036c1.Vocabulary
import ProverJobs.job_paper_851b789ed48e4a0faf7157b60f7036c1.ProvedNodes
import ProverJobs.job_paper_851b789ed48e4a0faf7157b60f7036c1.Base

namespace PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem paper_851b789ed48e4a0faf7157b60f7036c1
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ}
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1) :
    ∃ nu : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)),
      MemLp (fun z : EuclideanSpace ℝ (Fin m) => z) 2 (nu : Measure _) ∧
      (∫ z : EuclideanSpace ℝ (Fin m), z ∂(nu : Measure _)) = 0 ∧
      ∃ K : Kernel E (EuclideanSpace ℝ (Fin m)),
        linearQueryProfilePrivate kappa K ∧
          ∀ x : E, K x = Measure.map (fun z : EuclideanSpace ℝ (Fin m) => T x + z)
            (nu : Measure _)
:= by
  /- @proof-region region.root.c9bda49531b9 begin -/
  classical
  let P := Fin m → ℝ
  let V := EuclideanSpace ℝ (Fin m)
  let μ : Measure P := (Measure.pi (fun _ : Fin m => (volume : Measure ℝ))).withDensity
    (fun u : P => ENNReal.ofReal (∏ j : Fin m, (1 / 2 : ℝ) * Real.exp (-|u j|)))
  have hmom : μ Set.univ = 1 ∧ ∀ j : Fin m,
      MemLp (fun u : P => u j) 2 μ ∧ (∫ u : P, u j ∂μ) = 0 :=
    unit_laplace_product_moments_9046e2e3 m
  letI : IsProbabilityMeasure μ := ⟨hmom.1⟩
  let R : Fin m → E →L[ℝ] ℝ := fun j => (EuclideanSpace.proj j).comp T
  let r : ℝ := if kappa = 0 then 1 else kappa
  have hr : 0 < r := by
    by_cases h : kappa = 0
    · simp [r, h]
    · simpa [r, h] using lt_of_le_of_ne hkappa.1 (Ne.symm h)
  let b : Fin m → ℝ := fun j => ((m : ℝ) + 1) * (‖R j‖ + 1) / r
  have hb (j : Fin m) : 0 < b j := by
    dsimp [b]
    positivity
  let S : P → V := fun u => WithLp.toLp 2 (fun j => b j * u j)
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have hSsum (u : P) : S u = ∑ j : Fin m, (b j * u j) • e j := by
    symm
    simpa only [e, EuclideanSpace.basisFun_repr] using e.sum_repr (S u)
  have hS : Continuous S := by
    simp only [funext hSsum]
    fun_prop
  have hterms (j : Fin m) : MemLp (fun u : P => (b j * u j) • e j) 2 μ := by
    have hj : MemLp (fun u : P => b j * u j) 2 μ := (hmom.2 j).1.const_smul (b j)
    exact hj.continuousLinearMap_comp (ContinuousLinearMap.toSpanSingleton ℝ (e j))
  have hS2 : MemLp S 2 μ := by
    rw [funext hSsum]
    exact memLp_finset_sum Finset.univ (fun j _ => hterms j)
  have hS0 : (∫ u : P, S u ∂μ) = 0 := by
    simp only [hSsum]
    rw [integral_finset_sum Finset.univ (fun j _ => (hterms j).integrable (by norm_num))]
    simp only [integral_smul_const, integral_const_mul, fun j => (hmom.2 j).2, mul_zero,
      zero_smul, Finset.sum_const_zero]
  let ν : ProbabilityMeasure V := ⟨Measure.map S μ, ⟨by
    rw [Measure.map_apply hS.measurable MeasurableSet.univ]
    simpa only [Set.preimage_univ] using hmom.1⟩⟩
  have hId : ∀ (η : Measure V), AEStronglyMeasurable (fun z : V => z) η := by
    intro η
    exact continuous_id.aestronglyMeasurable
  refine ⟨ν, ?_, ?_, ?_⟩
  · change MemLp (fun z : V => z) 2 (Measure.map S μ)
    exact (memLp_map_measure_iff (hId _) hS.measurable.aemeasurable).2 hS2
  · change (∫ z : V, z ∂Measure.map S μ) = 0
    rw [integral_map hS.measurable.aemeasurable (hId _)]
    exact hS0
  · let H : E × V → V := fun p => T p.1 + p.2
    have hH : Measurable H := (T.continuous.measurable.comp measurable_fst).add measurable_snd
    have htrans (x : E) : Measurable (fun z : V => T x + z) := by fun_prop
    letI : IsProbabilityMeasure (ν : Measure V) := ν.property
    let C := Kernel.const E (ν : Measure V)
    let K := (Kernel.prod (Kernel.deterministic id measurable_id) C).map H
    have hK (x : E) : K x = Measure.map (fun z : V => T x + z) (ν : Measure V) := by
      apply Measure.ext
      intro A hA
      rw [Kernel.map_apply' _ hH _ hA,
        Kernel.deterministic_prod_apply' measurable_id C x (hH hA),
        Kernel.const_apply, Measure.map_apply (htrans x) hA]
      rfl
    have hMarkov : IsMarkovKernel K := by
      constructor
      intro x
      constructor
      rw [hK x, Measure.map_apply (htrans x) MeasurableSet.univ]
      exact ν.property.1
    let F : E → P → V := fun x u => T x + S u
    have hF (x : E) : Measurable (F x) := (htrans x).comp hS.measurable
    have hKF (x : E) : K x = Measure.map (F x) μ := by
      rw [hK x]
      exact Measure.map_map (htrans x) hS.measurable
    have hdom (x y : E) (A : Set V) (hA : MeasurableSet A) :
        K x A ≤ ENNReal.ofReal (Real.exp (r * ‖x - y‖)) * K y A := by
      let d : ℝ := ‖x - y‖
      have hd : 0 ≤ d := norm_nonneg _
      let q : ℝ := r * d / ((m : ℝ) + 1)
      have hm : 0 < (m : ℝ) + 1 := by positivity
      let h : P := fun j => R j (x - y) / b j
      have hcoord (j : Fin m) : b j * h j = R j (x - y) := by
        dsimp only [h]
        field_simp [(hb j).ne']
      have hbound (j : Fin m) : |h j| ≤ q := by
        dsimp only [h]
        rw [abs_div, abs_of_pos (hb j), div_le_iff₀ (hb j)]
        have hop : |R j (x - y)| ≤ ‖R j‖ * d := (R j).le_opNorm (x - y)
        have hqb : q * b j = (‖R j‖ + 1) * d := by
          dsimp only [q, b]
          field_simp [hm.ne', hr.ne']
        rw [hqb]
        linarith
      have hsum : (∑ j : Fin m, |h j|) ≤ r * d := by
        calc
          _ ≤ ∑ _j : Fin m, q := Finset.sum_le_sum (fun j _ => hbound j)
          _ = (m : ℝ) * q := by simp [Finset.sum_const]
          _ ≤ r * d := by
            dsimp only [q]
            rw [← mul_div_assoc, div_le_iff₀ hm]
            nlinarith [mul_nonneg hr.le hd]
      have hshift (u : P) : F x u = F y (h + u) := by
        apply WithLp.ofLp_injective 2
        funext j
        change (T x).ofLp j + b j * u j = (T y).ofLp j + b j * (h j + u j)
        have hrow : R j (x - y) = (T x).ofLp j - (T y).ofLp j := by
          rw [map_sub]
          rfl
        rw [mul_add, hcoord, hrow]
        ring
      let B : Set P := F y ⁻¹' A
      have hB : MeasurableSet B := hF y hA
      have hτ : Measurable (fun u : P => h + u) := by fun_prop
      have hpre : F x ⁻¹' A = (fun u : P => h + u) ⁻¹' B := by
        ext u
        change F x u ∈ A ↔ F y (h + u) ∈ A
        rw [hshift]
      have hbnd : (Measure.map (fun u : P => h + u) μ) B ≤
          ENNReal.ofReal (Real.exp (∑ j : Fin m, |h j|)) * μ B :=
        unit_laplace_translation_domination_0658a43b m h B hB
      rw [hKF x, hKF y, Measure.map_apply (hF x) hA, Measure.map_apply (hF y) hA,
        hpre, ← Measure.map_apply hτ hB]
      refine hbnd.trans ?_
      gcongr
    refine ⟨K, ⟨hMarkov, ?_⟩, hK⟩
    intro x y A hA
    by_cases hk : kappa = 0
    · letI : IsMarkovKernel K := hMarkov
      let d : ℝ := ‖x - y‖
      have hd : 0 ≤ d := norm_nonneg _
      have hx : K x A ≠ ⊤ := measure_ne_top (K x) A
      have hy : K y A ≠ ⊤ := measure_ne_top (K y) A
      let u : ℝ := (K x A).toReal
      let v : ℝ := (K y A).toReal
      have hu0 : 0 ≤ u := by positivity
      have hv0 : 0 ≤ v := by positivity
      have hu1 : u ≤ 1 := by
        change (K x A).toReal ≤ 1
        simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤)
          (prob_le_one : K x A ≤ 1)
      have hevent : K x A ≤ ENNReal.ofReal (Real.exp d) * K y A := by
        simpa [r, hk, d] using hdom x y A hA
      have huv : u ≤ Real.exp d * v := by
        have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) hevent
        simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos d).le] using hh
      have hmul : Real.exp (-d) * u ≤ v := by
        rw [Real.exp_neg]
        exact (inv_mul_le_iff₀ (Real.exp_pos d)).2 huv
      have hdiff : u ≤ v + d := by
        have hp : (1 - d) * u ≤ Real.exp (-d) * u :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-d)]) hu0
        have hdu : d * u ≤ d := by simpa using mul_le_mul_of_nonneg_left hu1 hd
        linarith [hp.trans hmul]
      have hreal := ENNReal.ofReal_le_ofReal hdiff
      rw [ENNReal.ofReal_add hv0 hd] at hreal
      dsimp only [u, v] at hreal
      rw [ENNReal.ofReal_toReal hx, ENNReal.ofReal_toReal hy] at hreal
      simpa [hk, linearQueryProfilePhi, d] using hreal
    · have hh : K x A ≤ ENNReal.ofReal (Real.exp (kappa * ‖x - y‖)) * K y A := by
        simpa [r, hk] using hdom x y A hA
      exact hh.trans le_self_add
  /- @proof-region region.root.c9bda49531b9 end -/

end Statlib.Imported

