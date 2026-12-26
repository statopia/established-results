import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem multivariate_tv_continuity_along_orthogonal_9b75a376 : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (theta : Vec d),
    Tendsto
      (fun v : {v : Vec d // ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0} =>
        sSup { r : ℝ |
          ∃ A : Set (Fin n → Vec d),
            MeasurableSet A ∧
            r = |((sampleMeasure n (theta + (v : Vec d)) Sigma) A).toReal -
                  ((sampleMeasure n theta Sigma) A).toReal| })
      (𝓝 (⟨0, by intro w hw; simp [eucDot]⟩ :
        {v : Vec d // ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0}))
      (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.8c1700481e789651 begin -/
  intro d n hn Sigma hSigma_symm hSigma_psd theta
  let K : Submodule ℝ (Vec d) :=
    { carrier := {v | ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0}
      add_mem' := by
        intro x y hx hy w hw
        have h1 : eucDot w (x + y) = eucDot w x + eucDot w y := by
          unfold eucDot
          simp only [Pi.add_apply]
          calc
            ∑ i : Fin d, w i * (x i + y i)
                = ∑ i : Fin d, (w i * x i + w i * y i) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    ring
            _ = (∑ i : Fin d, w i * x i) + (∑ i : Fin d, w i * y i) :=
                    Finset.sum_add_distrib
        rw [h1, hx w hw, hy w hw, add_zero]
      zero_mem' := by
        intro w hw
        simp [eucDot]
      smul_mem' := by
        intro a x hx w hw
        have h1 : eucDot w (a • x) = a * eucDot w x := by
          unfold eucDot
          calc
            ∑ i : Fin d, w i * (a • x) i
                = ∑ i : Fin d, w i * (a * x i) := by
                    apply Finset.sum_congr rfl
                    intro i _
                    simp [Pi.smul_apply, smul_eq_mul]
            _ = a * (∑ i : Fin d, w i * x i) := by
                    rw [Finset.mul_sum]
                    apply Finset.sum_congr rfl
                    intro i _
                    ring
        rw [h1, hx w hw, mul_zero] }
  let tvSet (μ ν : Measure (Fin n → Vec d)) : Set ℝ :=
    { r : ℝ |
      ∃ A : Set (Fin n → Vec d),
        MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal| }
  let tv (μ ν : Measure (Fin n → Vec d)) : ℝ := sSup (tvSet μ ν)
  change Tendsto
    (fun v : K => tv (sampleMeasure n (theta + (v : Vec d)) Sigma)
      (sampleMeasure n theta Sigma))
    (𝓝 (0 : K)) (𝓝 (0 : ℝ))
  have hB : (1 / 2 : ℝ) • (Sigma + Sigma.transpose) = Sigma := by
    rw [hSigma_symm]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hBpsd : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    rw [hB]
    exact hSigma_psd
  haveI hgauss_prob (m : Vec d) :
      IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hBpsd]
    apply Measure.isProbabilityMeasure_map
    measurability
  haveI hprob (m : Vec d) : IsProbabilityMeasure (sampleMeasure n m Sigma) := by
    unfold sampleMeasure
    infer_instance
  have hgauss_trans (m z : Vec d) :
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (m + z) Sigma
        = Measure.map (fun x : Vec d => z + x)
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hBpsd, dif_pos hBpsd]
    rw [Measure.map_map (by measurability) (by measurability)]
    congr 1
    funext y
    simp [add_assoc, add_comm, add_left_comm]
  have hsample_trans (m z : Vec d) :
      Measure.map (fun x : Fin n → Vec d => fun i => z + x i)
          (sampleMeasure n m Sigma)
        = sampleMeasure n (m + z) Sigma := by
    unfold sampleMeasure
    have hpi :
        Measure.map (fun x : Fin n → Vec d => fun i => z + x i)
          (Measure.pi fun _ : Fin n =>
            Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma)
        = Measure.pi fun _ : Fin n =>
            Measure.map (fun x : Vec d => z + x)
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := by
      haveI hm : IsProbabilityMeasure
          (Measure.map (fun x : Vec d => z + x)
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma)) :=
        Measure.isProbabilityMeasure_map (by measurability)
      exact Measure.pi_map_pi (f := fun _ : Fin n => fun x : Vec d => z + x)
        (fun _ => by measurability)
    rw [hpi]
    congr 1
    funext i
    exact (hgauss_trans m z).symm
  have htvSet_nonempty (μ ν : Measure (Fin n → Vec d))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : (tvSet μ ν).Nonempty := by
    refine ⟨0, Set.univ, MeasurableSet.univ, ?_⟩
    simp
  have htvSet_bdd (μ ν : Measure (Fin n → Vec d))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : BddAbove (tvSet μ ν) := by
    refine ⟨1, ?_⟩
    rintro r ⟨A, hA, rfl⟩
    have hμ0 : 0 ≤ (μ A).toReal := ENNReal.toReal_nonneg
    have hν0 : 0 ≤ (ν A).toReal := ENNReal.toReal_nonneg
    have hμ_le : μ A ≤ (1 : ENNReal) := by
      simpa using measure_mono (μ := μ) (Set.subset_univ A)
    have hν_le : ν A ≤ (1 : ENNReal) := by
      simpa using measure_mono (μ := ν) (Set.subset_univ A)
    have hμ1 : (μ A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp) hμ_le
    have hν1 : (ν A).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp) hν_le
    rw [abs_le]
    constructor <;> linarith
  have htv_nonneg (μ ν : Measure (Fin n → Vec d))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ tv μ ν := by
    exact le_csSup (htvSet_bdd μ ν) ⟨Set.univ, MeasurableSet.univ, by simp⟩
  have htv_self (μ : Measure (Fin n → Vec d)) [IsProbabilityMeasure μ] :
      tv μ μ = 0 := by
    apply le_antisymm
    · apply csSup_le (htvSet_nonempty μ μ)
      rintro r ⟨A, hA, rfl⟩
      simp
    · exact htv_nonneg μ μ
  have htv_triangle (μ ν ρ : Measure (Fin n → Vec d))
      [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] :
      tv μ ρ ≤ tv μ ν + tv ν ρ := by
    apply csSup_le (htvSet_nonempty μ ρ)
    rintro r ⟨A, hA, rfl⟩
    have h1 : |(μ A).toReal - (ν A).toReal| ≤ tv μ ν :=
      le_csSup (htvSet_bdd μ ν) ⟨A, hA, rfl⟩
    have h2 : |(ν A).toReal - (ρ A).toReal| ≤ tv ν ρ :=
      le_csSup (htvSet_bdd ν ρ) ⟨A, hA, rfl⟩
    calc
      |(μ A).toReal - (ρ A).toReal|
          ≤ |(μ A).toReal - (ν A).toReal| + |(ν A).toReal - (ρ A).toReal| := by
            calc
              |(μ A).toReal - (ρ A).toReal|
                  = |((μ A).toReal - (ν A).toReal) + ((ν A).toReal - (ρ A).toReal)| := by
                    congr 1
                    ring
              _ ≤ |(μ A).toReal - (ν A).toReal| + |(ν A).toReal - (ρ A).toReal| := by
                    exact abs_add_le _ _
      _ ≤ tv μ ν + tv ν ρ := add_le_add h1 h2
  have htv_translate (z : Vec d) (μ ν : Measure (Fin n → Vec d)) :
      tv (Measure.map (fun x : Fin n → Vec d => fun i => z + x i) μ)
          (Measure.map (fun x : Fin n → Vec d => fun i => z + x i) ν)
        = tv μ ν := by
    let T : (Fin n → Vec d) → (Fin n → Vec d) := fun x i => z + x i
    let Tinv : (Fin n → Vec d) → (Fin n → Vec d) := fun x i => -z + x i
    have hT : Measurable T := by measurability
    have hTinv : Measurable Tinv := by measurability
    have hset : tvSet (Measure.map T μ) (Measure.map T ν) = tvSet μ ν := by
      ext r
      constructor
      · rintro ⟨A, hA, rfl⟩
        refine ⟨T ⁻¹' A, hT hA, ?_⟩
        rw [Measure.map_apply hT hA, Measure.map_apply hT hA]
      · rintro ⟨B, hB, rfl⟩
        refine ⟨Tinv ⁻¹' B, hTinv hB, ?_⟩
        have hpre : T ⁻¹' (Tinv ⁻¹' B) = B := by
          ext x
          constructor
          · intro hx
            simpa [T, Tinv] using hx
          · intro hx
            simpa [T, Tinv] using hx
        rw [Measure.map_apply hT (hTinv hB), Measure.map_apply hT (hTinv hB), hpre]
    change sSup (tvSet (Measure.map T μ) (Measure.map T ν)) = sSup (tvSet μ ν)
    rw [hset]
  have htv_base (z δ : Vec d) :
      tv (sampleMeasure n (z + δ) Sigma) (sampleMeasure n z Sigma)
        = tv (sampleMeasure n δ Sigma) (sampleMeasure n 0 Sigma) := by
    have h1 : sampleMeasure n (z + δ) Sigma
        = Measure.map (fun x : Fin n → Vec d => fun i => z + x i)
            (sampleMeasure n δ Sigma) := by
      rw [add_comm z δ]
      exact (hsample_trans δ z).symm
    have h2 : sampleMeasure n z Sigma
        = Measure.map (fun x : Fin n → Vec d => fun i => z + x i)
            (sampleMeasure n 0 Sigma) := by
      simpa using (hsample_trans 0 z).symm
    rw [h1, h2]
    exact htv_translate z (sampleMeasure n δ Sigma) (sampleMeasure n 0 Sigma)
  let r := Module.finrank ℝ K
  let b : Module.Basis (Fin r) ℝ K := Module.finBasis ℝ K
  let c : K → Fin r → ℝ := fun v i => (b.repr v) i
  have hrepr (v : K) :
      (v : Vec d) = ∑ i : Fin r, c v i • (b i : Vec d) := by
    have h := congrArg (fun x : K => (x : Vec d)) (Module.Basis.sum_repr b v)
    simpa only [Submodule.coe_sum, Submodule.coe_smul, c] using h.symm
  have hcont (i : Fin r) : Continuous (fun v : K => c v i) := by
    simpa [c, Module.Basis.coord_apply] using
      LinearMap.continuous_of_finiteDimensional (b.coord i)
  have hctend (i : Fin r) : Tendsto (fun v : K => c v i) (𝓝 0) (𝓝 0) := by
    have h := (hcont i).tendsto (0 : K)
    simpa [c] using h
  have hray (i : Fin r) :
      Tendsto
        (fun s : ℝ =>
          tv (sampleMeasure n (s • (b i : Vec d)) Sigma)
             (sampleMeasure n 0 Sigma))
        (𝓝 0) (𝓝 0) := by
    have hdep := singular_gaussian_kernel_fiber_measurability_edbdfa3c
      d n hn Sigma hSigma_symm hSigma_psd 0
    have horth : ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w (b i : Vec d) = 0 :=
      fun w hw => (b i).property w hw
    have h := hdep.2 (b i : Vec d) horth
    simpa [tv, tvSet, zero_add] using h
  have hterm (i : Fin r) :
      Tendsto
        (fun v : K =>
          tv (sampleMeasure n (c v i • (b i : Vec d)) Sigma)
             (sampleMeasure n 0 Sigma))
        (𝓝 0) (𝓝 0) := by
    simpa [Function.comp] using (hray i).comp (hctend i)
  let q : K → Finset (Fin r) → Vec d :=
    fun v s => ∑ i ∈ s, c v i • (b i : Vec d)
  have hbound_finset (v : K) (s : Finset (Fin r)) :
      tv (sampleMeasure n (theta + q v s) Sigma)
          (sampleMeasure n theta Sigma)
        ≤ ∑ i ∈ s,
            tv (sampleMeasure n (c v i • (b i : Vec d)) Sigma)
               (sampleMeasure n 0 Sigma) := by
    classical
    induction s using Finset.induction_on with
    | empty =>
        simpa [q, htv_self]
    | insert i s hi ih =>
        let δ : Vec d := c v i • (b i : Vec d)
        have hvec : theta + q v (insert i s) = (theta + q v s) + δ := by
          simp only [q, δ, Finset.sum_insert hi]
          abel
        have htri := htv_triangle
          (sampleMeasure n ((theta + q v s) + δ) Sigma)
          (sampleMeasure n (theta + q v s) Sigma)
          (sampleMeasure n theta Sigma)
        calc
          tv (sampleMeasure n (theta + q v (insert i s)) Sigma)
              (sampleMeasure n theta Sigma)
              = tv (sampleMeasure n ((theta + q v s) + δ) Sigma)
                  (sampleMeasure n theta Sigma) := by rw [hvec]
          _ ≤ tv (sampleMeasure n ((theta + q v s) + δ) Sigma)
                (sampleMeasure n (theta + q v s) Sigma)
              + tv (sampleMeasure n (theta + q v s) Sigma)
                  (sampleMeasure n theta Sigma) := htri
          _ = tv (sampleMeasure n δ Sigma) (sampleMeasure n 0 Sigma)
              + tv (sampleMeasure n (theta + q v s) Sigma)
                  (sampleMeasure n theta Sigma) := by
                rw [htv_base (theta + q v s) δ]
          _ ≤ tv (sampleMeasure n δ Sigma) (sampleMeasure n 0 Sigma)
              + ∑ k ∈ s,
                  tv (sampleMeasure n (c v k • (b k : Vec d)) Sigma)
                     (sampleMeasure n 0 Sigma) := by
                exact add_le_add (le_refl _) ih
          _ = ∑ k ∈ insert i s,
                tv (sampleMeasure n (c v k • (b k : Vec d)) Sigma)
                   (sampleMeasure n 0 Sigma) := by
                rw [Finset.sum_insert hi]
  have hq_univ (v : K) : q v Finset.univ = (v : Vec d) := by
    simpa [q] using (hrepr v).symm
  have hbound (v : K) :
      tv (sampleMeasure n (theta + (v : Vec d)) Sigma)
          (sampleMeasure n theta Sigma)
        ≤ ∑ i : Fin r,
            tv (sampleMeasure n (c v i • (b i : Vec d)) Sigma)
               (sampleMeasure n 0 Sigma) := by
    have h := hbound_finset v Finset.univ
    have hq := hq_univ v
    simpa [hq] using h
  have hsum_tendsto :
      Tendsto
        (fun v : K => ∑ i : Fin r,
          tv (sampleMeasure n (c v i • (b i : Vec d)) Sigma)
             (sampleMeasure n 0 Sigma))
        (𝓝 0) (𝓝 0) := by
    have hs : ∀ s : Finset (Fin r),
        Tendsto
          (fun v : K => ∑ i ∈ s,
            tv (sampleMeasure n (c v i • (b i : Vec d)) Sigma)
               (sampleMeasure n 0 Sigma))
          (𝓝 0) (𝓝 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (tendsto_const_nhds :
            Tendsto (fun _ : K => (0 : ℝ)) (𝓝 (0 : K)) (𝓝 (0 : ℝ)))
      | insert i s hi ih =>
          simpa [Finset.sum_insert hi] using (hterm i).add ih
    simpa using hs Finset.univ
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun _ : K => (0 : ℝ))
    (h := fun v : K => ∑ i : Fin r,
      tv (sampleMeasure n (c v i • (b i : Vec d)) Sigma)
         (sampleMeasure n 0 Sigma))
  · simpa using (tendsto_const_nhds :
      Tendsto (fun _ : K => (0 : ℝ)) (𝓝 (0 : K)) (𝓝 (0 : ℝ)))
  · exact hsum_tendsto
  · intro v
    exact htv_nonneg (sampleMeasure n (theta + (v : Vec d)) Sigma)
      (sampleMeasure n theta Sigma)
  · intro v
    exact hbound v
  /- @proof-region region.target-node.session.8c1700481e789651 end -/

end Statlib.Imported

