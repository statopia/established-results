import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_2016718267_bb87e3cf_66a6a697

open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem diffuse_gaussian_bayes_risk_f8812a51 : ∀ (d : ℕ) (A H : Mat d) (hA : A.PosSemidef) (s : ℝ) (hs : 0 < s),
    ∃ p : ProbabilityMeasure (Vec d),
      let nu : Measure (Vec d × Vec d) := shiftLaw p A
      (p : Measure (Vec d)) = gaussianLaw (0 : Vec d) (s • A) ∧
        MemLp (fun q : Vec d × Vec d => q.1) 2 nu ∧
        (∫ q : Vec d × Vec d, quadratic H (q.1 - posteriorMean p A q) ∂nu) =
          (s / (1 + s)) * Matrix.trace (A * H) := by
  /- @proof-region region.target-node.session.69713f48797559f8 begin -/
  classical
  intro d A H hA s hs
  have hsA : (s • A).PosSemidef := hA.smul hs.le
  have hprob (C : Mat d) (hC : C.PosSemidef) :
      IsProbabilityMeasure (gaussianLaw (0 : Vec d) C) := by
    unfold gaussianLaw Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    have ht : C.transpose = C := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
    have hsym : ((1 / 2 : ℝ) • (C + C)).PosSemidef :=
      (hC.add hC).smul (by positivity : 0 ≤ (1 / 2 : ℝ))
    simp only [ht, dif_pos hsym]
    constructor
    have hto : Measurable (fun u : Fin d → ℝ => (WithLp.toLp 2 u : Vec d)) :=
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable
    rw [Measure.map_apply hto MeasurableSet.univ]
    simp only [Set.preimage_univ]
    have hm (K : Mat d) : Measurable (fun y : Fin d → ℝ =>
        (0 : Vec d).ofLp + K.mulVec y) :=
      (continuous_const.add (continuous_const.matrix_mulVec continuous_id)).measurable
    rw [Measure.map_apply (hm _) MeasurableSet.univ]
    simp
  letI := hprob (s • A) hsA
  letI := hprob A hA
  let p : ProbabilityMeasure (Vec d) := ⟨gaussianLaw 0 (s • A), inferInstance⟩
  let ν : Measure (Vec d × Vec d) := shiftLaw p A
  letI : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure ((gaussianLaw (0 : Vec d) (s • A)).prod (gaussianLaw (0 : Vec d) A))
    infer_instance
  let T : Vec d × Vec d → Vec d := Prod.fst
  let Z : Vec d × Vec d → Vec d := Prod.snd
  have hT : ProbabilityTheory.HasLaw T (gaussianLaw 0 (s • A)) ν := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    change Measure.map Prod.fst ((gaussianLaw (0 : Vec d) (s • A)).prod (gaussianLaw (0 : Vec d) A)) = _
    simp [Measure.map_fst_prod]
  have hZ : ProbabilityTheory.HasLaw Z (gaussianLaw 0 A) ν := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    change Measure.map Prod.snd ((gaussianLaw (0 : Vec d) (s • A)).prod (gaussianLaw (0 : Vec d) A)) = _
    simp [Measure.map_snd_prod]
  let X : Fin 2 → (Vec d × Vec d) → Vec d := ![T, Z]
  let C : Fin 2 → Mat d := ![s • A, A]
  have hC : ∀ i, (C i).PosSemidef := by
    intro i
    fin_cases i <;> simpa [C] using (by first | exact hsA | exact hA)
  have hX : ∀ i, ProbabilityTheory.HasLaw (X i) (gaussianLaw (0 : Vec d) (C i)) ν := by
    intro i
    fin_cases i
    · simpa [X, C] using hT
    · simpa [X, C] using hZ
  have hXi : ProbabilityTheory.iIndepFun X ν := by
    apply (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map (fun i => (hX i).aemeasurable)).2
    let μ : Fin 2 → Measure (Vec d) := fun i => gaussianLaw 0 (C i)
    have hm (i : Fin 2) : Measure.map (X i) ν = μ i := (hX i).2
    simp only [hm]
    letI (i : Fin 2) : IsProbabilityMeasure (μ i) := hprob (C i) (hC i)
    have he := (MeasureTheory.measurePreserving_piFinTwo μ).symm (MeasurableEquiv.piFinTwo (fun _ => Vec d))
    have heq : (fun (q : Vec d × Vec d) i => X i q) =
        ⇑(MeasurableEquiv.piFinTwo (fun _ : Fin 2 => Vec d)).symm := by
      funext q i
      fin_cases i <;> rfl
    rw [heq]
    exact he.2
  let α : ℝ := s / (1 + s)
  have hα : 0 ≤ α := by dsimp [α]; positivity
  let c : Fin 2 → Fin 2 → ℝ := ![![1 - α, -α], ![1, 1]]
  let B : Fin 2 → Fin 2 → Mat d := fun j i => c j i • (1 : Mat d)
  let Y : Vec d × Vec d → Vec d := fun q => T q + Z q
  let D : Vec d × Vec d → Vec d := fun q => (1 - α) • T q + (-α) • Z q
  have hblock := gaussian_linear_blocks_bb87e3cf.{0, 0, 0, 0} d (Fin 2) (Fin 2) ν X (fun _ => 0)
    C hC hX hXi B (fun _ => 0)
  let W (j : Fin 2) (q : Vec d × Vec d) : Vec d :=
    (0 : Vec d) + ∑ i : Fin 2, WithLp.toLp 2 ((B j i).mulVec (X i q).ofLp)
  let S (j k : Fin 2) : Mat d := ∑ i : Fin 2, B j i * C i * (B k i).transpose
  have hact (r : ℝ) (x : Vec d) :
      (WithLp.toLp 2 ((r • (1 : Mat d)).mulVec x.ofLp) : Vec d) = r • x := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  have hWD : W 0 = D := by
    funext q
    simp [W, D, B, c, X, Fin.sum_univ_two, hact]
  have hWY : W 1 = Y := by
    funext q
    simp [W, Y, B, c, X, Fin.sum_univ_two, hact]
  have hS (j k : Fin 2) : S j k = (c j 0 * s * c k 0 + c j 1 * c k 1) • A := by
    simp only [S, Fin.sum_univ_two, B, C, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    rw [add_smul, mul_assoc]
    congr 1 <;> congr 1 <;> ring
  have hden : 1 + s ≠ 0 := by positivity
  have hS00 : S 0 0 = α • A := by
    rw [hS]
    congr 1
    simp [c, α]
    field_simp
    <;> ring
  have hS01 : S 0 1 = 0 := by
    rw [hS]
    have hh : c 0 0 * s * c 1 0 + c 0 1 * c 1 1 = 0 := by
      simp [c, α]
      field_simp
      <;> ring
    simp [hh]
  have hTLp : MemLp T 2 ν := (hblock.2.2.2 (s • A) H hsA ν T hT).1
  have hu (j : Fin 2) : (0 : Vec d) +
      ∑ i : Fin 2, WithLp.toLp 2 ((B j i).mulVec (0 : Vec d).ofLp) = 0 := by
    simp
  have hDLaw : ProbabilityTheory.HasLaw D (gaussianLaw 0 (α • A)) ν := by
    have h := hblock.2.1 0
    change ProbabilityTheory.HasLaw (W 0)
      (gaussianLaw ((0 : Vec d) + ∑ i : Fin 2,
        WithLp.toLp 2 ((B 0 i).mulVec (0 : Vec d).ofLp)) (S 0 0)) ν at h
    rwa [hu, hWD, hS00] at h
  have hDY : ProbabilityTheory.IndepFun D Y ν := by
    have hdis : Disjoint ({0} : Set (Fin 2)) {1} := by simp
    have hcross (j : ({0} : Set (Fin 2))) (k : ({1} : Set (Fin 2))) :
        S j.val k.val = 0 := by
      have hj : j.val = 0 := j.property
      have hk : k.val = 1 := k.property
      rw [hj, hk, hS01]
    have hi := hblock.2.2.1 {0} {1} hdis hcross
    let j : ({0} : Set (Fin 2)) := ⟨0, rfl⟩
    let k : ({1} : Set (Fin 2)) := ⟨1, rfl⟩
    have hjm : Measurable (fun f : ({0} : Set (Fin 2)) → Vec d => f j) :=
      @measurable_pi_apply _ (fun _ => Vec d) _ j
    have hkm : Measurable (fun f : ({1} : Set (Fin 2)) → Vec d => f k) :=
      @measurable_pi_apply _ (fun _ => Vec d) _ k
    have hie := hi.comp hjm hkm
    change ProbabilityTheory.IndepFun (W 0) (W 1) ν at hie
    rwa [hWD, hWY] at hie
  obtain ⟨hDLp, hDquad⟩ := hblock.2.2.2 (α • A) H (hA.smul hα) ν D hDLaw
  have hDm : Measurable D := by dsimp [D, T, Z]; fun_prop
  have hYm : Measurable Y := by dsimp [Y, T, Z]; fun_prop
  have hDi : Integrable D ν := hDLp.integrable (by norm_num)
  have hTi : Integrable T ν := hTLp.integrable (by norm_num)
  have hdecomp (q : Vec d × Vec d) : T q = α • Y q + D q := by
    dsimp [Y, D]
    module
  have hGi : Integrable (fun q => α • Y q) ν := by
    have heq : (fun q => T q - D q) = (fun q => α • Y q) := by
      funext q
      rw [hdecomp q, add_sub_cancel_right]
    rw [← heq]
    exact hTi.sub hDi
  have hnegLaw : ProbabilityTheory.HasLaw (fun q => -D q) (gaussianLaw 0 (α • A)) ν := by
    let B' (j i : Fin 2) : Mat d := (-c j i) • (1 : Mat d)
    have h' := (gaussian_linear_blocks_bb87e3cf.{0, 0, 0, 0} d (Fin 2) (Fin 2) ν X (fun _ => 0)
      C hC hX hXi B' (fun _ => 0)).2.1 0
    have hB' (j i : Fin 2) : B' j i = - B j i := by simp [B', B]
    have hmean : (0 : Vec d) +
        ∑ i : Fin 2, WithLp.toLp 2 ((B' 0 i).mulVec (0 : Vec d).ofLp) = 0 := by simp
    have hcov : (∑ i : Fin 2, B' 0 i * C i * (B' 0 i).transpose) = α • A := by
      simpa [hB', S] using hS00
    have hfun : (fun q : Vec d × Vec d => (0 : Vec d) +
        ∑ i : Fin 2, WithLp.toLp 2 ((B' 0 i).mulVec (X i q).ofLp)) = fun q => -D q := by
      funext q
      simp only [B', Fin.sum_univ_two, hact, zero_add]
      rw [neg_smul, neg_smul, ← neg_add]
      simp [c, X, D]
    change ProbabilityTheory.HasLaw
      (fun q => (0 : Vec d) + ∑ i : Fin 2, WithLp.toLp 2 ((B' 0 i).mulVec (X i q).ofLp))
      (gaussianLaw ((0 : Vec d) + ∑ i : Fin 2, WithLp.toLp 2 ((B' 0 i).mulVec (0 : Vec d).ofLp))
        (∑ i : Fin 2, B' 0 i * C i * (B' 0 i).transpose)) ν at h'
    rwa [hfun, hmean, hcov] at h'
  have hDzero : (∫ q, D q ∂ν) = 0 := by
    have hi : AEStronglyMeasurable (id : Vec d → Vec d) (gaussianLaw 0 (α • A)) :=
      measurable_id.stronglyMeasurable.aestronglyMeasurable
    have he := (hDLaw.integral_comp hi).trans (hnegLaw.integral_comp hi).symm
    change (∫ q, D q ∂ν) = ∫ q, -D q ∂ν at he
    rw [integral_neg] at he
    have hh : (2 : ℝ) • (∫ q, D q ∂ν) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    simpa using hh
  have htests (U : Set (Vec d)) (hU : MeasurableSet U) : (∫ q in Y ⁻¹' U, D q ∂ν) = 0 := by
    let F : Vec d × Vec d → Vec d × Vec d := fun q => (Y q, D q)
    have hFm : Measurable F := hYm.prodMk hDm
    have hF := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      hYm.aemeasurable hDm.aemeasurable).mp hDY.symm
    change Measure.map F ν = (Measure.map Y ν).prod (Measure.map D ν) at hF
    let G : Vec d × Vec d → Vec d := (Prod.fst ⁻¹' U).indicator Prod.snd
    have hGm : Measurable G := measurable_snd.indicator (measurable_fst hU)
    have hGF : G ∘ F = (Y ⁻¹' U).indicator D := by
      funext q
      by_cases hq : Y q ∈ U <;> simp [G, F, hq]
    have hGiMap : Integrable G (Measure.map F ν) := by
      apply (integrable_map_measure hGm.stronglyMeasurable.aestronglyMeasurable hFm.aemeasurable).2
      rw [hGF]
      exact hDi.indicator (hYm hU)
    rw [hF] at hGiMap
    have hDm0 : (∫ z, z ∂Measure.map D ν) = 0 := by
      have hi : AEStronglyMeasurable (id : Vec d → Vec d) (Measure.map D ν) :=
        measurable_id.stronglyMeasurable.aestronglyMeasurable
      exact (integral_map hDm.aemeasurable hi).trans hDzero
    calc
      _ = ∫ q, (Y ⁻¹' U).indicator D q ∂ν := (integral_indicator (hYm hU)).symm
      _ = ∫ z, G z ∂Measure.map F ν := by
        rw [← hGF]
        exact (integral_map hFm.aemeasurable hGm.stronglyMeasurable.aestronglyMeasurable).symm
      _ = ∫ y, ∫ z, G (y, z) ∂Measure.map D ν ∂Measure.map Y ν := by
        rw [hF]
        exact integral_prod G hGiMap
      _ = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards with y
        by_cases hy : y ∈ U <;> simp [G, hy, hDm0]
  have hpost : (fun q => α • Y q) =ᵐ[ν] posteriorMean p A := by
    let m := MeasurableSpace.comap Y (inferInstance : MeasurableSpace (Vec d))
    have hm : m ≤ Prod.instMeasurableSpace := by
      exact measurable_iff_comap_le.mp hYm
    have hGY : @Measurable _ _ m _ Y := measurable_iff_comap_le.mpr le_rfl
    have hGm : @Measurable _ _ m _ (fun q => α • Y q) := by
      letI : MeasurableSpace (Vec d × Vec d) := m
      exact hGY.const_smul α
    change (fun q => α • Y q) =ᵐ[ν] MeasureTheory.condExp m ν T
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hTi ?_ ?_ ?_
    · intro V hV _
      exact hGi.integrableOn
    · intro V hV _
      rcases MeasurableSpace.measurableSet_comap.mp hV with ⟨U, hU, rfl⟩
      calc
        (∫ q in Y ⁻¹' U, α • Y q ∂ν) = (∫ q in Y ⁻¹' U, α • Y q ∂ν) +
            ∫ q in Y ⁻¹' U, D q ∂ν := by rw [htests U hU, add_zero]
        _ = ∫ q in Y ⁻¹' U, (α • Y q + D q) ∂ν :=
          (integral_add hGi.integrableOn hDi.integrableOn).symm
        _ = ∫ q in Y ⁻¹' U, T q ∂ν := by simp only [← hdecomp]
    · exact hGm.stronglyMeasurable.aestronglyMeasurable
  refine ⟨p, rfl, hTLp, ?_⟩
  change (∫ q, quadratic H (T q - posteriorMean p A q) ∂ν) = _
  calc
    _ = ∫ q, quadratic H (D q) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hpost] with q hq
      rw [← hq, hdecomp q]
      congr 1
      abel
    _ = _ := hDquad
    _ = _ := by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl
  /- @proof-region region.target-node.session.69713f48797559f8 end -/

end Statlib.Imported
