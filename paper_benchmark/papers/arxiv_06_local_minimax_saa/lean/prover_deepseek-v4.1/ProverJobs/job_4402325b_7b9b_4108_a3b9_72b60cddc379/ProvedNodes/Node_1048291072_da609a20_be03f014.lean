import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1829410188_6bfaddf2_aafa9fec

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
theorem sample_measure_tv_tendsto_of_kernel_orthogonal_da609a20 : ∀ (d n : ℕ) (hn : 1 ≤ n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (theta v : Vec d)
    (hv : ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0),
    Tendsto
      (fun s : ℝ =>
        sSup { r : ℝ | ∃ A : Set (Fin n → Vec d),
          MeasurableSet A ∧
            r = |((sampleMeasure n (theta + s • v) Sigma) A).toReal -
                 ((sampleMeasure n theta Sigma) A).toReal| })
      (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.ec974f5e9e3bbced begin -/
  intro d n hn Sigma hSigma_symm hSigma_psd theta v hv
  have hM_eq : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
    rw [hSigma_symm, smul_add, ← add_smul]
    norm_num
  have hM_psd : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    rw [hM_eq]
    exact hSigma_psd
  let A : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt ((1 / 2 : ℝ) • (Sigma + Sigma.transpose))
  have hA_psd : A.PosSemidef := by
    dsimp [A]
    exact Matrix.PosSemidef.posSemidef_sqrt
  have hA_symm : A.transpose = A := by
    simpa [Matrix.IsHermitian] using hA_psd.isHermitian
  have hA_sq : A * A = Sigma := by
    have hsq : A ^ 2 = Sigma := by
      dsimp [A]
      rw [hM_psd.sq_sqrt, hM_eq]
    simpa [pow_two] using hsq
  have hkerA : ∀ w : Vec d, A.mulVec w = 0 ↔ Sigma.mulVec w = 0 := by
    intro w
    constructor
    · intro hw
      rw [← hA_sq, ← Matrix.mulVec_mulVec]
      simp [hw]
    · intro hw
      have hinner : eucDot w (Sigma.mulVec w) =
          eucDot (A.mulVec w) (A.mulVec w) := by
        rw [← hA_sq]
        change w ⬝ᵥ (A * A).mulVec w = (A.mulVec w) ⬝ᵥ (A.mulVec w)
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, hA_symm]
      have hsum : ∑ i : Fin d, (A.mulVec w) i * (A.mulVec w) i = 0 := by
        have h0 : eucDot (A.mulVec w) (A.mulVec w) = 0 := by
          rw [← hinner, hw]
          simp [eucDot]
        simpa [eucDot] using h0
      funext i
      exact mul_self_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg
          (f := fun i : Fin d => (A.mulVec w) i * (A.mulVec w) i)
          (fun i _ => mul_self_nonneg _)).mp hsum i (Finset.mem_univ i))
  have hv_orth_kerA : ∀ w : Vec d, A.mulVec w = 0 → eucDot w v = 0 := by
    intro w hw
    exact hv w ((hkerA w).mp hw)
  obtain ⟨u, hu⟩ : ∃ u : Vec d, A.mulVec u = v := by
    let E := EuclideanSpace ℝ (Fin d)
    let T : E →ₗ[ℝ] E := Matrix.toEuclideanLin A
    let ve : E := WithLp.toLp 2 v
    have hT_symm : T.IsSymmetric := by
      intro x y
      have hx : T x = WithLp.toLp 2 (A.mulVec x.ofLp) := by
        dsimp [T]
        rw [← WithLp.toLp_ofLp 2 (Matrix.toEuclideanLin A x)]
        congr 1
      have hy : T y = WithLp.toLp 2 (A.mulVec y.ofLp) := by
        dsimp [T]
        rw [← WithLp.toLp_ofLp 2 (Matrix.toEuclideanLin A y)]
        congr 1
      rw [hx, ← WithLp.toLp_ofLp 2 y, ← WithLp.toLp_ofLp 2 x, hy,
        EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
      simp only [star_trivial]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm]
    have hve : ve ∈ T.kerᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hwT : T w = 0 := by
        simpa [LinearMap.mem_ker] using hw
      have hAw : A.mulVec w.ofLp = 0 := by
        have hw_of := congrArg (fun z : E => WithLp.ofLp z) hwT
        change (T w).ofLp = (0 : E).ofLp at hw_of
        have h1 : WithLp.ofLp (T w) = A.mulVec w.ofLp := by
          dsimp [T]
          exact Matrix.ofLp_toEuclideanLin_apply A w
        have h0 : WithLp.ofLp (0 : E) = 0 := rfl
        rw [h1, h0] at hw_of
        exact hw_of
      have horth := hv_orth_kerA w.ofLp hAw
      rw [← WithLp.toLp_ofLp 2 w]
      change inner ℝ (WithLp.toLp 2 w.ofLp) (WithLp.toLp 2 v) = 0
      rw [EuclideanSpace.inner_toLp_toLp]
      simpa [dotProduct, eucDot, mul_comm] using horth
    have hrange : T.kerᗮ = T.range := by
      have ho := hT_symm.orthogonal_range
      calc
        T.kerᗮ = (T.rangeᗮ)ᗮ := by rw [ho]
        _ = T.range.topologicalClosure :=
          Submodule.orthogonal_orthogonal_eq_closure T.range
        _ = T.range := Submodule.topologicalClosure_eq_self T.range
    have hve_range : ve ∈ T.range := by
      rw [← hrange]
      exact hve
    rcases hve_range with ⟨y, hy⟩
    refine ⟨WithLp.ofLp y, ?_⟩
    have hy_of := congrArg (fun z : E => z.ofLp) hy
    simpa [T, ve, Matrix.ofLp_toEuclideanLin_apply] using hy_of
  let g0 : Measure (Vec d) :=
    Measure.pi fun _ : Fin d =>
      ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)
  let J : Matrix (Fin d) (Fin d) ℝ := (1 / 2 : ℝ) •
    ((1 : Matrix (Fin d) (Fin d) ℝ) + (1 : Matrix (Fin d) (Fin d) ℝ).transpose)
  have hIeq : J = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    dsimp [J]
    simp only [Matrix.transpose_one]
    rw [smul_add, ← add_smul]
    norm_num
  have hI_psd : J.PosSemidef := by
    rw [hIeq]
    exact Matrix.PosSemidef.one
  have hI_sqrt : hI_psd.sqrt = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hreal : CFC.sqrt J = cfc (fun x : ℝ => Real.sqrt x) J := by
      rw [CFC.sqrt_eq_cfc]
      rw [cfc_real_eq_nnreal J (fun x _ => Real.sqrt_nonneg x) hI_psd.nonneg]
      congr 1
      funext x
      apply Subtype.ext
      let r : NNReal := (Real.sqrt (x : ℝ)).toNNReal
      change ((NNReal.sqrt x : NNReal) : ℝ) = (r : ℝ)
      have hr : (r : ℝ) = Real.sqrt (x : ℝ) :=
        Real.coe_toNNReal _ (Real.sqrt_nonneg (x : ℝ))
      have hsq : ((NNReal.sqrt x : NNReal) : ℝ) ^ 2 = (x : ℝ) := by
        have hx := congrArg (fun y : NNReal => (y : ℝ)) (NNReal.sq_sqrt x)
        simpa [NNReal.coe_pow] using hx
      calc
        ((NNReal.sqrt x : NNReal) : ℝ) =
            Real.sqrt (((NNReal.sqrt x : NNReal) : ℝ) ^ 2) :=
          (Real.sqrt_sq (NNReal.sqrt x).2).symm
        _ = Real.sqrt (x : ℝ) := by rw [hsq]
        _ = (r : ℝ) := hr.symm
    have hold : hI_psd.sqrt = hI_psd.isHermitian.cfc (fun x : ℝ => Real.sqrt x) := by
      unfold Matrix.PosSemidef.sqrt
      unfold Matrix.IsHermitian.cfc
      rfl
    have hcfc : hI_psd.sqrt = CFC.sqrt J := by
      calc
        hI_psd.sqrt = hI_psd.isHermitian.cfc (fun x : ℝ => Real.sqrt x) := hold
        _ = cfc (fun x : ℝ => Real.sqrt x) J :=
          (Matrix.IsHermitian.cfc_eq hI_psd.isHermitian _).symm
        _ = CFC.sqrt J := hreal.symm
    rw [hcfc, Matrix.PosSemidef.sqrt_eq_one_iff hI_psd]
    exact hIeq
  have hsqrtfun :
      (fun x : NNReal => (Real.sqrt (x : ℝ)).toNNReal) = fun x => NNReal.sqrt x := by
    funext x
    apply Subtype.ext
    let r : NNReal := (Real.sqrt (x : ℝ)).toNNReal
    change (r : ℝ) = ((NNReal.sqrt x : NNReal) : ℝ)
    have hr : (r : ℝ) = Real.sqrt (x : ℝ) :=
      Real.coe_toNNReal _ (Real.sqrt_nonneg (x : ℝ))
    have hsq : ((NNReal.sqrt x : NNReal) : ℝ) ^ 2 = (x : ℝ) := by
      have hx := congrArg (fun y : NNReal => (y : ℝ)) (NNReal.sq_sqrt x)
      simpa [NNReal.coe_pow] using hx
    calc
      (r : ℝ) = Real.sqrt (x : ℝ) := hr
      _ = Real.sqrt (((NNReal.sqrt x : NNReal) : ℝ) ^ 2) := by rw [hsq]
      _ = ((NNReal.sqrt x : NNReal) : ℝ) := Real.sqrt_sq (NNReal.sqrt x).2
  have hM_sqrt : hM_psd.sqrt = A := by
    have hreal : CFC.sqrt ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) =
        cfc (fun x : ℝ => Real.sqrt x)
          ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := by
      rw [CFC.sqrt_eq_cfc]
      rw [cfc_real_eq_nnreal _ (fun x _ => Real.sqrt_nonneg x) hM_psd.nonneg]
      congr 1
      exact hsqrtfun.symm
    have hold : hM_psd.sqrt =
        hM_psd.isHermitian.cfc (fun x : ℝ => Real.sqrt x) := by
      unfold Matrix.PosSemidef.sqrt
      unfold Matrix.IsHermitian.cfc
      rfl
    calc
      hM_psd.sqrt = hM_psd.isHermitian.cfc (fun x : ℝ => Real.sqrt x) := hold
      _ = cfc (fun x : ℝ => Real.sqrt x)
          ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) :=
        (Matrix.IsHermitian.cfc_eq hM_psd.isHermitian _).symm
      _ = CFC.sqrt ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) := hreal.symm
      _ = A := rfl
  have hcoordSigma (m : Vec d) :
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma =
        Measure.map (fun y : Vec d => m + A.mulVec y) g0 := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hM_psd, hM_sqrt]
  have hcoordI (m : Vec d) :
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m
          (1 : Matrix (Fin d) (Fin d) ℝ) =
        Measure.map (fun y : Vec d => m + y) g0 := by
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hI_psd, hI_sqrt]
    congr 1
    funext y
    simp [Matrix.one_mulVec]
  let gamma0 : Measure (Fin n → Vec d) := Measure.pi fun _ : Fin n => g0
  have hgamma0 : sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ) = gamma0 := by
    unfold sampleMeasure
    dsimp [gamma0]
    congr 1
    funext _
    rw [hcoordI 0]
    simp
  have hpushSigma (m : Vec d) :
      sampleMeasure n m Sigma =
        Measure.map (fun y : Fin n → Vec d => fun i => m + A.mulVec (y i)) gamma0 := by
    unfold sampleMeasure
    dsimp [gamma0]
    have hf_meas : Measurable (fun y : Vec d => m + A.mulVec y) := by
      fun_prop
    simp only [hcoordSigma m]
    rw [Measure.pi_map_pi (μ := fun _ : Fin n => g0)
      (f := fun _ : Fin n => (fun y : Vec d => m + A.mulVec y))
      (fun _ => hf_meas.aemeasurable)]
  have hpushId (m : Vec d) :
      sampleMeasure n m (1 : Matrix (Fin d) (Fin d) ℝ) =
        Measure.map (fun z : Fin n → Vec d => fun i => m + z i) gamma0 := by
    unfold sampleMeasure
    dsimp [gamma0]
    have hf_meas : Measurable (fun y : Vec d => m + y) := by
      fun_prop
    simp only [hcoordI m]
    rw [Measure.pi_map_pi (μ := fun _ : Fin n => g0)
      (f := fun _ : Fin n => (fun y : Vec d => m + y))
      (fun _ => hf_meas.aemeasurable)]
  let F : (Fin n → Vec d) → (Fin n → Vec d) :=
    fun y i => theta + A.mulVec (y i)
  have hF_meas : Measurable F := by
    fun_prop
  have hpushShift (s : ℝ) :
      sampleMeasure n (theta + s • v) Sigma =
        Measure.map F (sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    let G : (Fin n → Vec d) → (Fin n → Vec d) := fun z i => s • u + z i
    have hG_meas : Measurable G := by
      fun_prop
    have hcomp : F ∘ G = fun z i => theta + s • v + A.mulVec (z i) := by
      funext z i
      dsimp [F, G]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, hu, add_assoc]
    calc
      sampleMeasure n (theta + s • v) Sigma =
          Measure.map (fun z i => theta + s • v + A.mulVec (z i)) gamma0 :=
        hpushSigma _
      _ = Measure.map (F ∘ G) gamma0 := by rw [hcomp]
      _ = Measure.map F (Measure.map G gamma0) :=
        (Measure.map_map hF_meas hG_meas).symm
      _ = Measure.map F
          (sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
        rw [hpushId (s • u)]
  haveI hgauss : IsProbabilityMeasure
      (ProbabilityTheory.gaussianReal (0 : ℝ) (1 : NNReal)) := inferInstance
  haveI hg0_prob : IsProbabilityMeasure g0 := by
    dsimp [g0]
    infer_instance
  haveI hgamma0_prob : IsProbabilityMeasure gamma0 := by
    dsimp [gamma0]
    infer_instance
  have prob_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
      IsProbabilityMeasure (Measure.map f μ) := by
    constructor
    rw [Measure.map_apply hf MeasurableSet.univ]
    simp
  have hnu_prob (m : Vec d) :
      IsProbabilityMeasure
        (sampleMeasure n m (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    have hf : Measurable (fun z : Fin n → Vec d => fun i => m + z i) := by
      fun_prop
    rw [hpushId m]
    exact prob_map gamma0 hf
  have hmeasure_real_le_one {α : Type} [MeasurableSpace α]
      (μ : Measure α) [IsProbabilityMeasure μ] (C : Set α) :
      (μ C).toReal ≤ 1 := by
    have hle : μ C ≤ (1 : ENNReal) := by
      rw [← MeasureTheory.IsProbabilityMeasure.measure_univ (μ := μ)]
      exact measure_mono (Set.subset_univ C)
    have h := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) hle
    simpa using h
  have hsource_bdd (s : ℝ) :
      BddAbove { r : ℝ | ∃ C : Set (Fin n → Vec d), MeasurableSet C ∧
        r = |((sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal -
             ((sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal| } := by
    refine ⟨1, ?_⟩
    rintro r ⟨C, _hC, rfl⟩
    haveI hsprob : IsProbabilityMeasure
        (sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) := hnu_prob (s • u)
    haveI h0prob : IsProbabilityMeasure
        (sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := hnu_prob 0
    have ha0 : 0 ≤ ((sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal :=
      ENNReal.toReal_nonneg
    have ha1 : ((sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal ≤ 1 :=
      hmeasure_real_le_one _ C
    have hb0 : 0 ≤ ((sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal :=
      ENNReal.toReal_nonneg
    have hb1 : ((sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal ≤ 1 :=
      hmeasure_real_le_one _ C
    rw [abs_le]
    constructor <;> linarith
  let T : ℝ → ℝ := fun s =>
    sSup { r : ℝ | ∃ C : Set (Fin n → Vec d), MeasurableSet C ∧
      r = |((sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal -
           ((sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) C).toReal| }
  let V : ℝ → ℝ := fun s =>
    sSup { r : ℝ | ∃ C : Set (Fin n → Vec d), MeasurableSet C ∧
      r = |((sampleMeasure n (theta + s • v) Sigma) C).toReal -
           ((sampleMeasure n theta Sigma) C).toReal| }
  have hT_tendsto : Tendsto T (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [T] using standard_gaussian_sample_tv_shift_tendsto_6bfaddf2 d n hn u
  have hpush0 : sampleMeasure n theta Sigma =
      Measure.map F (sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    simpa using hpushShift (0 : ℝ)
  have hV_elem_le (s : ℝ) {r : ℝ}
      (hr : r ∈ { r : ℝ | ∃ C : Set (Fin n → Vec d), MeasurableSet C ∧
        r = |((sampleMeasure n (theta + s • v) Sigma) C).toReal -
             ((sampleMeasure n theta Sigma) C).toReal| }) :
      r ≤ T s := by
    rcases hr with ⟨C, hC, rfl⟩
    let B : Set (Fin n → Vec d) := F ⁻¹' C
    have hB : MeasurableSet B := hF_meas hC
    have hval :
        |((sampleMeasure n (theta + s • v) Sigma) C).toReal -
          ((sampleMeasure n theta Sigma) C).toReal|
        = |((sampleMeasure n (s • u) (1 : Matrix (Fin d) (Fin d) ℝ)) B).toReal -
           ((sampleMeasure n (0 : Vec d) (1 : Matrix (Fin d) (Fin d) ℝ)) B).toReal| := by
      simp only [hpushShift s, hpush0, Measure.map_apply hF_meas hC]
      rfl
    rw [hval]
    exact le_csSup (hsource_bdd s) ⟨B, hB, rfl⟩
  have hV_nonempty (s : ℝ) :
      ({ r : ℝ | ∃ C : Set (Fin n → Vec d), MeasurableSet C ∧
        r = |((sampleMeasure n (theta + s • v) Sigma) C).toReal -
             ((sampleMeasure n theta Sigma) C).toReal| }).Nonempty := by
    exact ⟨_, Set.univ, MeasurableSet.univ, rfl⟩
  have hV_le_T (s : ℝ) : V s ≤ T s := by
    exact csSup_le (hV_nonempty s) (fun r hr => hV_elem_le s hr)
  have hV_bdd (s : ℝ) :
      BddAbove { r : ℝ | ∃ C : Set (Fin n → Vec d), MeasurableSet C ∧
        r = |((sampleMeasure n (theta + s • v) Sigma) C).toReal -
             ((sampleMeasure n theta Sigma) C).toReal| } := by
    exact ⟨T s, fun r hr => hV_elem_le s hr⟩
  have hV_nonneg (s : ℝ) : 0 ≤ V s := by
    let r0 : ℝ := |((sampleMeasure n (theta + s • v) Sigma) Set.univ).toReal -
      ((sampleMeasure n theta Sigma) Set.univ).toReal|
    have hr0 : r0 ∈ { r : ℝ | ∃ C : Set (Fin n → Vec d), MeasurableSet C ∧
        r = |((sampleMeasure n (theta + s • v) Sigma) C).toReal -
             ((sampleMeasure n theta Sigma) C).toReal| } :=
      ⟨Set.univ, MeasurableSet.univ, rfl⟩
    have h0 : 0 ≤ r0 := abs_nonneg _
    have hle : r0 ≤ V s := by
      exact le_csSup (hV_bdd s) hr0
    linarith
  change Tendsto V (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ))
  exact squeeze_zero (fun s => hV_nonneg s) (fun s => hV_le_T s) hT_tendsto
  /- @proof-region region.target-node.session.ec974f5e9e3bbced end -/

end Statlib.Imported

