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
theorem singular_sample_measure_fiber_tv_continuity_6dfe05ad : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (mu : Vec d) (M : ℝ) (hM : 0 < M)
    (t : Vec d) (ht : t ∈ localBall M),
    let K : Set (Vec d) :=
      {s : Vec d | s ∈ localBall M ∧
        ∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s)}
    t ∈ K ∧ K.Nonempty ∧ IsCompact K ∧
      ∀ s0 : Vec d, s0 ∈ K →
        Tendsto
          (fun s : Vec d =>
            sSup { r : ℝ | ∃ A : Set (Fin n → Vec d),
              MeasurableSet A ∧
              r = |((sampleMeasure n (localMean n mu s) Sigma) A).toReal -
                   ((sampleMeasure n (localMean n mu s0) Sigma) A).toReal| })
          (𝓝[K] s0) (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.4ad6b50e2769ee86 begin -/
  intro d n hn Sigma hSigma_symm hSigma_psd mu M hM t ht
  let K : Set (Vec d) :=
    {s : Vec d | s ∈ localBall M ∧
      ∀ w : Vec d, Sigma.mulVec w = 0 →
        eucDot w (localMean n mu t) = eucDot w (localMean n mu s)}
  change t ∈ K ∧ K.Nonempty ∧ IsCompact K ∧
    ∀ s0 : Vec d, s0 ∈ K →
      Tendsto
        (fun s : Vec d =>
          sSup { r : ℝ | ∃ A : Set (Fin n → Vec d),
            MeasurableSet A ∧
            r = |((sampleMeasure n (localMean n mu s) Sigma) A).toReal -
                 ((sampleMeasure n (localMean n mu s0) Sigma) A).toReal| })
        (𝓝[K] s0) (𝓝 (0 : ℝ))
  have htK : t ∈ K := ⟨ht, fun w _ => rfl⟩
  refine ⟨htK, ⟨t, htK⟩, ?_, ?_⟩
  · have hcont_eucNorm : Continuous (fun x : Vec d => eucNorm x) := by
      unfold eucNorm eucDot
      fun_prop
    have hball : IsClosed (localBall (d := d) M) := by
      simpa [localBall] using
        (isClosed_le hcont_eucNorm (continuous_const : Continuous fun _ : Vec d => M))
    have hcont_dot (w : Vec d) :
        Continuous (fun s : Vec d => eucDot w (localMean n mu s)) := by
      unfold eucDot localMean
      fun_prop
    have hcondition : IsClosed
        {s : Vec d | ∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s)} := by
      rw [show {s : Vec d | ∀ w : Vec d, Sigma.mulVec w = 0 →
            eucDot w (localMean n mu t) = eucDot w (localMean n mu s)} =
          ⋂ w : {w : Vec d // Sigma.mulVec w = 0},
            {s : Vec d | eucDot w.1 (localMean n mu t) =
              eucDot w.1 (localMean n mu s)} by
        ext s
        simp]
      exact isClosed_iInter fun w =>
        isClosed_eq (continuous_const) (hcont_dot w.1)
    have hKclosed : IsClosed K := by
      change IsClosed (localBall M ∩
        {s : Vec d | ∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s)})
      exact hball.inter hcondition
    have hbox : IsCompact (Set.univ.pi fun _ : Fin d => Set.Icc (-M) M) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    have hsubset : K ⊆ Set.univ.pi fun _ : Fin d => Set.Icc (-M) M := by
      intro s hs
      simp only [Set.mem_univ_pi, Set.mem_univ, forall_const]
      intro i
      have hsum : s i * s i ≤ eucDot s s := by
        rw [eucDot]
        exact Finset.single_le_sum (f := fun j : Fin d => s j * s j)
          (fun j _ => mul_self_nonneg (s j)) (Finset.mem_univ i)
      have hsumsq : (s i) ^ 2 ≤ eucDot s s := by
        simpa [sq] using hsum
      have habs : |s i| ≤ eucNorm s := by
        calc
          |s i| = Real.sqrt ((s i) ^ 2) := (Real.sqrt_sq_eq_abs (s i)).symm
          _ ≤ Real.sqrt (eucDot s s) := Real.sqrt_le_sqrt hsumsq
          _ = eucNorm s := rfl
      have hleM : |s i| ≤ M := le_trans habs hs.1
      exact ⟨(abs_le.mp hleM).1, (abs_le.mp hleM).2⟩
    exact hbox.of_isClosed_subset hKclosed hsubset
  · intro s0 hs0
    have hdot_add (w x y : Vec d) :
        eucDot w (x + y) = eucDot w x + eucDot w y := by
      simp [eucDot, mul_add, Finset.sum_add_distrib]
    have hdot_smul (c : ℝ) (w x : Vec d) :
        eucDot w (c • x) = c * eucDot w x := by
      simp only [eucDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hdot_sub (w x y : Vec d) :
        eucDot w (x - y) = eucDot w x - eucDot w y := by
      rw [sub_eq_add_neg, hdot_add, show (-y : Vec d) = (-1 : ℝ) • y by simp,
        hdot_smul]
      ring
    let V : Submodule ℝ (Vec d) :=
      { carrier := {v : Vec d | ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0}
        zero_mem' := by
          intro w _
          simp [eucDot]
        add_mem' := by
          intro x y hx hy w hw
          rw [hdot_add, hx w hw, hy w hw, add_zero]
        smul_mem' := by
          intro c x hx w hw
          rw [hdot_smul, hx w hw, mul_zero] }
    have hdep :=
      (singular_gaussian_kernel_fiber_measurability_edbdfa3c d n hn Sigma
        hSigma_symm hSigma_psd (0 : Vec d)).2
    let shift (a : Vec d) : (Fin n → Vec d) → (Fin n → Vec d) :=
      fun x i => x i + a
    have hps_sigma : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
      have hmatrix : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
        calc
          ((1 / 2 : ℝ) • (Sigma + Sigma.transpose))
              = (1 / 2 : ℝ) • (Sigma + Sigma) := by rw [hSigma_symm]
          _ = (1 / 2 : ℝ) • ((2 : ℝ) • Sigma) := by
            rw [← two_smul ℝ Sigma]
          _ = ((1 / 2 : ℝ) * 2) • Sigma := by rw [smul_smul]
          _ = Sigma := by norm_num
      rw [hmatrix]
      exact hSigma_psd
    have hgauss_prob (m : Vec d) :
        IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            m Sigma) := by
      simp only [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure,
        dif_pos hps_sigma]
      constructor
      rw [Measure.map_apply (by measurability) MeasurableSet.univ]
      simp
    have hgauss_add (m a : Vec d) :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            (m + a) Sigma =
          Measure.map (fun v : Vec d => v + a)
            (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
              m Sigma) := by
      simp only [Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure,
        dif_pos hps_sigma]
      rw [Measure.map_map (by measurability) (by measurability)]
      congr 1
      funext y i
      simp only [Function.comp_apply, Pi.add_apply]
      ring
    have hsample_add (m a : Vec d) :
        sampleMeasure n (m + a) Sigma =
          Measure.map (shift a) (sampleMeasure n m Sigma) := by
      unfold sampleMeasure
      symm
      haveI : ∀ _ : Fin n,
          SigmaFinite
            (Measure.map (fun v : Vec d => v + a)
              (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
                m Sigma)) := by
        intro _
        haveI := hgauss_prob m
        infer_instance
      rw [Measure.pi_map_pi
        (f := fun _ : Fin n => fun v : Vec d => v + a)]
      · congr 1
        funext i
        exact (hgauss_add m a).symm
      · intro i
        measurability
    have hsample_prob (m : Vec d) :
        IsProbabilityMeasure (sampleMeasure n m Sigma) := by
      unfold sampleMeasure
      haveI : ∀ _ : Fin n, IsProbabilityMeasure
          (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
            m Sigma) := fun _ => hgauss_prob m
      infer_instance
    let tv (μ ν : Measure (Fin n → Vec d)) : ℝ :=
      sSup { r : ℝ | ∃ A : Set (Fin n → Vec d),
        MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal| }
    have htv_nonempty (μ ν : Measure (Fin n → Vec d)) :
        { r : ℝ | ∃ A : Set (Fin n → Vec d),
          MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal| }.Nonempty :=
      ⟨0, ∅, MeasurableSet.empty, by simp⟩
    have htv_bdd (μ ν : Measure (Fin n → Vec d))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
        BddAbove { r : ℝ | ∃ A : Set (Fin n → Vec d),
          MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal| } := by
      refine ⟨1, ?_⟩
      rintro r ⟨A, _, rfl⟩
      have hμ0 : 0 ≤ (μ A).toReal := measureReal_nonneg
      have hν0 : 0 ≤ (ν A).toReal := measureReal_nonneg
      have hμ1 : (μ A).toReal ≤ 1 := by
        calc
          (μ A).toReal ≤ (μ Set.univ).toReal :=
            measureReal_mono (Set.subset_univ A)
          _ = 1 := by simp
      have hν1 : (ν A).toReal ≤ 1 := by
        calc
          (ν A).toReal ≤ (ν Set.univ).toReal :=
            measureReal_mono (Set.subset_univ A)
          _ = 1 := by simp
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have htv_nonneg (μ ν : Measure (Fin n → Vec d))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
        0 ≤ tv μ ν := by
      exact le_csSup (htv_bdd μ ν)
        (show (0 : ℝ) ∈ _ from ⟨∅, MeasurableSet.empty, by simp⟩)
    have htv_triangle (μ ν ρ : Measure (Fin n → Vec d))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
        [IsProbabilityMeasure ρ] :
        tv μ ν ≤ tv μ ρ + tv ρ ν := by
      refine csSup_le (htv_nonempty μ ν) ?_
      rintro r ⟨A, hA, rfl⟩
      have h1 : |(μ A).toReal - (ρ A).toReal| ≤ tv μ ρ :=
        le_csSup (htv_bdd μ ρ) ⟨A, hA, rfl⟩
      have h2 : |(ρ A).toReal - (ν A).toReal| ≤ tv ρ ν :=
        le_csSup (htv_bdd ρ ν) ⟨A, hA, rfl⟩
      calc
        |(μ A).toReal - (ν A).toReal|
            ≤ |(μ A).toReal - (ρ A).toReal| +
                |(ρ A).toReal - (ν A).toReal| := abs_sub_le _ _ _
        _ ≤ tv μ ρ + tv ρ ν := add_le_add h1 h2
    have hmap_prob (f : (Fin n → Vec d) → (Fin n → Vec d))
        (hf : Measurable f) (μ : Measure (Fin n → Vec d))
        [IsProbabilityMeasure μ] :
        IsProbabilityMeasure (Measure.map f μ) := by
      constructor
      rw [Measure.map_apply hf MeasurableSet.univ]
      simp
    have hshift_inv (a : Vec d) (x : Fin n → Vec d) :
        shift (-a) (shift a x) = x := by
      funext i
      simp [shift]
    have htv_map_shift (a : Vec d) (μ ν : Measure (Fin n → Vec d))
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
        tv (Measure.map (shift a) μ) (Measure.map (shift a) ν) = tv μ ν := by
      have hshift : Measurable (shift a) := by measurability
      have hshift_neg : Measurable (shift (-a)) := by measurability
      haveI : IsProbabilityMeasure (Measure.map (shift a) μ) :=
        hmap_prob (shift a) hshift μ
      haveI : IsProbabilityMeasure (Measure.map (shift a) ν) :=
        hmap_prob (shift a) hshift ν
      apply le_antisymm
      · refine csSup_le (htv_nonempty _ _) ?_
        rintro r ⟨A, hA, rfl⟩
        have hpre : MeasurableSet (shift a ⁻¹' A) := hshift hA
        rw [Measure.map_apply hshift hA, Measure.map_apply hshift hA]
        exact le_csSup (htv_bdd μ ν) ⟨shift a ⁻¹' A, hpre, rfl⟩
      · refine csSup_le (htv_nonempty μ ν) ?_
        rintro r ⟨B, hB, rfl⟩
        let A : Set (Fin n → Vec d) := shift (-a) ⁻¹' B
        have hA : MeasurableSet A := hshift_neg hB
        have hpre_eq : shift a ⁻¹' A = B := by
          ext x
          simp [A, Set.mem_preimage, hshift_inv a x]
        have hmem : |((Measure.map (shift a) μ) A).toReal -
            ((Measure.map (shift a) ν) A).toReal| ≤
            tv (Measure.map (shift a) μ) (Measure.map (shift a) ν) :=
          le_csSup (htv_bdd _ _) ⟨A, hA, rfl⟩
        rw [Measure.map_apply hshift hA, Measure.map_apply hshift hA,
          hpre_eq] at hmem
        exact hmem
    have hV_mem {s : Vec d} (hs : s ∈ K) :
        localMean n mu s - localMean n mu s0 ∈ V := by
      intro w hw
      rw [hdot_sub]
      have heq : eucDot w (localMean n mu s) =
          eucDot w (localMean n mu s0) :=
        (hs.2 w hw).symm.trans (hs0.2 w hw)
      rw [heq, sub_self]
    let r := Module.finrank ℝ V
    let b := Module.finBasis ℝ V
    let sV (s : {s : Vec d // s ∈ K}) : V :=
      ⟨localMean n mu s.1 - localMean n mu s0, hV_mem s.2⟩
    have hlocalMean_cont : Continuous (fun s : Vec d => localMean n mu s) := by
      unfold localMean
      fun_prop
    have hsV_tend : Tendsto sV (𝓝 ⟨s0, hs0⟩) (𝓝 (0 : V)) := by
      rw [tendsto_subtype_rng]
      have h1 : Tendsto (fun s : {s : Vec d // s ∈ K} => localMean n mu s.1)
          (𝓝 ⟨s0, hs0⟩) (𝓝 (localMean n mu s0)) :=
        (hlocalMean_cont.comp continuous_subtype_val).tendsto ⟨s0, hs0⟩
      have hconst : Tendsto (fun _ : {s : Vec d // s ∈ K} =>
          localMean n mu s0) (𝓝 ⟨s0, hs0⟩) (𝓝 (localMean n mu s0)) :=
        tendsto_const_nhds
      have hsub := h1.sub hconst
      simpa [sV] using hsub
    have hcont_coord (j : Fin r) :
        Continuous (fun v : V => (b.repr v) j) := by
      have hlin : Continuous (b.coord j) :=
        LinearMap.continuous_of_finiteDimensional (b.coord j)
      simpa using hlin
    have hcoeff_tend (j : Fin r) :
        Tendsto (fun s : {s : Vec d // s ∈ K} => (b.repr (sV s)) j)
          (𝓝 ⟨s0, hs0⟩) (𝓝 0) := by
      have hcomp := ((hcont_coord j).tendsto (0 : V)).comp hsV_tend
      simpa using hcomp
    let vj (j : Fin r) : Vec d := ((b j : V) : Vec d)
    have hvj (j : Fin r) :
        ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w (vj j) = 0 :=
      fun w hw => (b j).2 w hw
    have hterm_tend (j : Fin r) :
        Tendsto (fun s : {s : Vec d // s ∈ K} =>
          tv (sampleMeasure n ((b.repr (sV s) j) • vj j) Sigma)
            (sampleMeasure n 0 Sigma))
          (𝓝 ⟨s0, hs0⟩) (𝓝 0) := by
      have hdir := hdep (vj j) (hvj j)
      have hdir' : Tendsto (fun t : ℝ =>
          tv (sampleMeasure n (0 + t • vj j) Sigma)
            (sampleMeasure n 0 Sigma)) (𝓝 0) (𝓝 0) := by
        simpa [tv] using hdir
      have hcomp := hdir'.comp (hcoeff_tend j)
      simpa using hcomp
    have hsum_tend :
        Tendsto (fun s : {s : Vec d // s ∈ K} =>
          ∑ j : Fin r,
            tv (sampleMeasure n ((b.repr (sV s) j) • vj j) Sigma)
              (sampleMeasure n 0 Sigma))
          (𝓝 ⟨s0, hs0⟩) (𝓝 0) := by
      have h := tendsto_finset_sum (Finset.univ : Finset (Fin r))
        (fun j _ => hterm_tend j)
      simpa using h
    have htv_self (μ : Measure (Fin n → Vec d)) [IsProbabilityMeasure μ] :
        tv μ μ = 0 := by
      apply le_antisymm
      · refine csSup_le (htv_nonempty μ μ) ?_
        rintro r ⟨A, _, rfl⟩
        simp
      · exact htv_nonneg μ μ
    have htv_translate_mean (m a : Vec d) :
        tv (sampleMeasure n (m + a) Sigma) (sampleMeasure n m Sigma) =
          tv (sampleMeasure n a Sigma) (sampleMeasure n 0 Sigma) := by
      haveI hm_a := hsample_prob (m + a)
      haveI hm := hsample_prob m
      have hmap := htv_map_shift (-m)
        (sampleMeasure n (m + a) Sigma) (sampleMeasure n m Sigma)
      have he1 := hsample_add (m + a) (-m)
      have he2 := hsample_add m (-m)
      have hma : (m + a) + (-m) = a := by abel
      have hm0 : m + (-m) = 0 := by abel
      rw [hma] at he1
      rw [hm0] at he2
      rw [← he1, ← he2] at hmap
      exact hmap.symm
    have htv_sum_le (S : Finset (Fin r)) (coeff : Fin r → ℝ) :
        tv (sampleMeasure n (∑ j ∈ S, coeff j • vj j) Sigma)
            (sampleMeasure n 0 Sigma)
          ≤ ∑ j ∈ S,
            tv (sampleMeasure n (coeff j • vj j) Sigma)
              (sampleMeasure n 0 Sigma) := by
      induction S using Finset.induction_on with
      | empty =>
          haveI : IsProbabilityMeasure (sampleMeasure n 0 Sigma) :=
            hsample_prob 0
          simpa [htv_self]
      | insert j S hjnot ih =>
          rw [Finset.sum_insert hjnot, Finset.sum_insert hjnot]
          let x : Vec d := coeff j • vj j
          let y : Vec d := ∑ i ∈ S, coeff i • vj i
          haveI hxy : IsProbabilityMeasure
              (sampleMeasure n (x + y) Sigma) := hsample_prob (x + y)
          haveI h0 : IsProbabilityMeasure (sampleMeasure n 0 Sigma) :=
            hsample_prob 0
          haveI hy : IsProbabilityMeasure (sampleMeasure n y Sigma) :=
            hsample_prob y
          have htri := htv_triangle
            (sampleMeasure n (x + y) Sigma)
            (sampleMeasure n 0 Sigma)
            (sampleMeasure n y Sigma)
          have htrans : tv (sampleMeasure n (x + y) Sigma)
              (sampleMeasure n y Sigma) =
              tv (sampleMeasure n x Sigma) (sampleMeasure n 0 Sigma) := by
            have h := htv_translate_mean y x
            rw [add_comm y x] at h
            exact h
          calc
            tv (sampleMeasure n (x + y) Sigma)
                (sampleMeasure n 0 Sigma)
                ≤ tv (sampleMeasure n (x + y) Sigma)
                    (sampleMeasure n y Sigma) +
                  tv (sampleMeasure n y Sigma)
                    (sampleMeasure n 0 Sigma) := htri
            _ = tv (sampleMeasure n x Sigma)
                    (sampleMeasure n 0 Sigma) +
                  tv (sampleMeasure n y Sigma)
                    (sampleMeasure n 0 Sigma) := by rw [htrans]
            _ ≤ tv (sampleMeasure n x Sigma)
                    (sampleMeasure n 0 Sigma) +
                  ∑ i ∈ S,
                    tv (sampleMeasure n (coeff i • vj i) Sigma)
                      (sampleMeasure n 0 Sigma) :=
            add_le_add (le_refl _) ih
    have htv_mean_diff {s : Vec d} (hs : s ∈ K) :
        tv (sampleMeasure n (localMean n mu s) Sigma)
            (sampleMeasure n (localMean n mu s0) Sigma) =
          tv (sampleMeasure n
                (localMean n mu s - localMean n mu s0) Sigma)
            (sampleMeasure n 0 Sigma) := by
      have h := htv_translate_mean (localMean n mu s0)
        (localMean n mu s - localMean n mu s0)
      have hm : localMean n mu s0 +
          (localMean n mu s - localMean n mu s0) =
          localMean n mu s := by abel
      simpa [hm] using h
    have hrepr (s : {s : Vec d // s ∈ K}) :
        ∑ j : Fin r, (b.repr (sV s)) j • vj j =
          localMean n mu s.1 - localMean n mu s0 := by
      calc
        ∑ j : Fin r, (b.repr (sV s)) j • vj j
            = ((∑ j : Fin r, (b.repr (sV s)) j • b j : V) :
                Vec d) := by
              simp [vj]
        _ = (sV s : Vec d) := by rw [b.sum_repr (sV s)]
        _ = localMean n mu s.1 - localMean n mu s0 := rfl
    have hbound (s : {s : Vec d // s ∈ K}) :
        tv (sampleMeasure n (localMean n mu s.1) Sigma)
            (sampleMeasure n (localMean n mu s0) Sigma)
          ≤ ∑ j : Fin r,
            tv (sampleMeasure n ((b.repr (sV s)) j • vj j) Sigma)
              (sampleMeasure n 0 Sigma) := by
      rw [htv_mean_diff s.2, ← hrepr s]
      exact htv_sum_le Finset.univ (fun j => (b.repr (sV s)) j)
    rw [tendsto_nhdsWithin_iff_subtype hs0]
    change Tendsto
      (fun s : {s : Vec d // s ∈ K} =>
        tv (sampleMeasure n (localMean n mu s.1) Sigma)
           (sampleMeasure n (localMean n mu s0) Sigma))
      (𝓝 ⟨s0, hs0⟩) (𝓝 0)
    refine squeeze_zero ?_ ?_ hsum_tend
    · intro s
      haveI := hsample_prob (localMean n mu s.1)
      haveI := hsample_prob (localMean n mu s0)
      exact htv_nonneg _ _
    · intro s
      exact hbound s
  /- @proof-region region.target-node.session.4ad6b50e2769ee86 end -/

end Statlib.Imported

