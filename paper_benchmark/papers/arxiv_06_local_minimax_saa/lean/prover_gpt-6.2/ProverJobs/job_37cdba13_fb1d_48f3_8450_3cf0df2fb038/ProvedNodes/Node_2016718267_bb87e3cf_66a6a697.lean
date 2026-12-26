import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_3104376431_daa0d4f0_dfe691f7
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
theorem gaussian_linear_blocks_bb87e3cf : ∀ (d : ℕ) (I J : Type*) [Fintype I] [Fintype J]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : I → Ω → Vec d) (m : I → Vec d) (A : I → Mat d)
    (hA : ∀ i : I, (A i).PosSemidef)
    (hX : ∀ i : I, ProbabilityTheory.HasLaw (X i) (gaussianLaw (m i) (A i)) μ)
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (B : J → I → Mat d) (b : J → Vec d),
    let act (M : Mat d) (x : Vec d) : Vec d := WithLp.toLp 2 (M.mulVec x.ofLp)
    let W (j : J) (ω : Ω) : Vec d := b j + ∑ i : I, act (B j i) (X i ω)
    let u (j : J) : Vec d := b j + ∑ i : I, act (B j i) (m i)
    let S (j k : J) : Mat d := ∑ i : I, B j i * A i * (B k i).transpose
    (∀ v : J → Vec d,
      (∫ ω : Ω, Complex.exp (Complex.I *
        (↑(∑ j : J, inner ℝ (v j) (W j ω)) : ℂ)) ∂μ) =
        Complex.exp (Complex.I * (↑(∑ j : J, inner ℝ (v j) (u j)) : ℂ) -
          (1 / 2 : ℂ) * (↑(∑ j : J, ∑ k : J,
            inner ℝ (v j) (act (S j k) (v k))) : ℂ))) ∧
    (∀ j : J, ProbabilityTheory.HasLaw (W j) (gaussianLaw (u j) (S j j)) μ) ∧
    (∀ s t : Set J, Disjoint s t →
      (∀ (j : s) (k : t), S (j : J) (k : J) = 0) →
      ProbabilityTheory.IndepFun
        (fun (ω : Ω) (j : s) => W (j : J) ω)
        (fun (ω : Ω) (k : t) => W (k : J) ω) μ) ∧
    (∀ (C H : Mat d), C.PosSemidef →
      ∀ {Ξ : Type*} [MeasurableSpace Ξ] (ν : Measure Ξ) (Z : Ξ → Vec d),
        ProbabilityTheory.HasLaw Z (gaussianLaw (0 : Vec d) C) ν →
        MemLp Z 2 ν ∧ (∫ ξ : Ξ, quadratic H (Z ξ) ∂ν) = Matrix.trace (C * H)) := by
  /- @proof-region region.target-node.session.e91ec20688a131f2 begin -/
  classical
  intro d I J _ _ Ω _ μ _ X m A hA hX hIndep B b
  dsimp only
  let act (M : Mat d) (x : Vec d) : Vec d := WithLp.toLp 2 (M.mulVec x.ofLp)
  let W (j : J) (ω : Ω) : Vec d := b j + ∑ i : I, act (B j i) (X i ω)
  let u (j : J) : Vec d := b j + ∑ i : I, act (B j i) (m i)
  let S (j k : J) : Mat d := ∑ i : I, B j i * A i * (B k i).transpose
  have hAdj (M : Mat d) (v x : Vec d) :
      inner ℝ v (act M x) = inner ℝ (act M.transpose v) x := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, act, WithLp.ofLp_toLp]
    rw [dotProduct_comm (Matrix.mulVec M x.ofLp), Matrix.dotProduct_mulVec,
      ← Matrix.transpose_transpose M, Matrix.vecMul_transpose]
    simp only [Matrix.transpose_transpose]
    exact dotProduct_comm _ _
  have hActMul (M N : Mat d) (x : Vec d) : act M (act N x) = act (M * N) x := by
    simp only [act, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
  have hActMSum (F : Finset I) (M : I → Mat d) (x : Vec d) :
      act (∑ k ∈ F, M k) x = ∑ k ∈ F, act (M k) x := by
    apply WithLp.ofLp_injective
    simp only [act, WithLp.ofLp_toLp, WithLp.ofLp_sum, Matrix.sum_mulVec]
  have hActVSum (F : Finset J) (M : Mat d) (x : J → Vec d) :
      act M (∑ k ∈ F, x k) = ∑ k ∈ F, act M (x k) := by
    apply WithLp.ofLp_injective
    simp only [act, WithLp.ofLp_toLp, WithLp.ofLp_sum, Matrix.mulVec_sum]
  have hJoint : ∀ v : J → Vec d,
      (∫ ω : Ω, Complex.exp (Complex.I * (↑(∑ j : J, inner ℝ (v j) (W j ω)) : ℂ)) ∂μ) =
      Complex.exp (Complex.I * (↑(∑ j : J, inner ℝ (v j) (u j)) : ℂ) -
        (1 / 2 : ℂ) * (↑(∑ j : J, ∑ k : J, inner ℝ (v j) (act (S j k) (v k))) : ℂ)) := by
    intro v
    let a (i : I) : Vec d := ∑ j : J, act (B j i).transpose (v j)
    let β : ℝ := ∑ j : J, inner ℝ (v j) (b j)
    have hl (x : I → Vec d) :
        (∑ j : J, inner ℝ (v j) (b j + ∑ i : I, act (B j i) (x i))) =
          β + ∑ i : I, inner ℝ (a i) (x i) := by
      simp only [inner_add_right, inner_sum, Finset.sum_add_distrib, β, a, sum_inner, hAdj]
      congr 1
      exact Finset.sum_comm
    have hq : (∑ j : J, ∑ k : J, inner ℝ (v j) (act (S j k) (v k))) =
        ∑ i : I, inner ℝ (a i) (act (A i) (a i)) := by
      have hterm (j k : J) (i : I) :
          inner ℝ (v j) (act (B j i * A i * (B k i).transpose) (v k)) =
            inner ℝ (act (B j i).transpose (v j)) (act (A i) (act (B k i).transpose (v k))) := by
        rw [← hActMul, ← hActMul, hAdj (B j i)]
      simp only [S, hActMSum, inner_sum, hterm, a, hActVSum, sum_inner]
      let g (j k : J) (i : I) := inner ℝ (act (B j i).transpose (v j))
        (act (A i) (act (B k i).transpose (v k)))
      change (∑ j, ∑ k, ∑ i, g j k i) = ∑ i, ∑ k, ∑ j, g j k i
      calc
        (∑ j, ∑ k, ∑ i, g j k i) = ∑ k, ∑ j, ∑ i, g j k i := Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ j, g j k i := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ i, ∑ k, ∑ j, g j k i := Finset.sum_comm
    let f (i : I) (x : Vec d) : ℂ := Complex.exp (Complex.I * (↑(inner ℝ (a i) x) : ℂ))
    have hf (i : I) : Continuous (f i) := by
      dsimp [f]
      fun_prop
    have hi (i : I) : (∫ ω, f i (X i ω) ∂μ) =
        Complex.exp (Complex.I * (↑(inner ℝ (a i) (m i)) : ℂ) -
          (1 / 2 : ℂ) * (↑(inner ℝ (a i) (act (A i) (a i))) : ℂ)) := by
      rw [← integral_map (hX i).aemeasurable (hf i).aestronglyMeasurable, (hX i).map_eq]
      rw [← gaussian_law_char_fun_daa0d4f0 d (m i) (A i) (hA i) (a i)]
      simp only [f, charFun_apply]
      congr 1
      funext x
      rw [real_inner_comm x (a i), mul_comm]
    have hw (ω : Ω) : (∑ j : J, inner ℝ (v j) (W j ω)) =
        β + ∑ i : I, inner ℝ (a i) (X i ω) := hl (fun i => X i ω)
    have hu : (∑ j : J, inner ℝ (v j) (u j)) =
        β + ∑ i : I, inner ℝ (a i) (m i) := hl m
    rw [hu, hq]
    conv_lhs => simp only [hw, Complex.ofReal_add, Complex.ofReal_sum, mul_add, Finset.mul_sum,
      Complex.exp_add, Complex.exp_sum]
    rw [integral_const_mul, hIndep.integral_fun_prod_comp (fun i => (hX i).aemeasurable)
      (fun i => (hf i).aestronglyMeasurable)]
    simp only [hi, ← Complex.exp_sum, Complex.ofReal_add, Complex.ofReal_sum]
    rw [← Complex.exp_add]
    congr 1
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hActZero (M : Mat d) : act M 0 = 0 := by
    change WithLp.toLp 2 (M.mulVec 0) = (0 : Vec d)
    rw [Matrix.mulVec_zero]
    rfl
  have hSdiag (j : J) : (S j j).PosSemidef := by
    have hterm (i : I) : (B j i * A i * (B j i).transpose).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (hA i).mul_mul_conjTranspose_same (B j i)
    dsimp only [S]
    generalize (Finset.univ : Finset I) = F
    induction F using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Matrix.PosSemidef.zero : (0 : Mat d).PosSemidef)
    | insert i F hi ih => simpa only [Finset.sum_insert hi] using (hterm i).add ih
  have hW (j : J) : AEMeasurable (W j) μ := by
    have ha (M : Mat d) : Continuous (act M) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
        (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ)))
    dsimp only [W]
    fun_prop (disch := first | exact (hX _).aemeasurable | exact (ha _).measurable)
  have hLawProb (p : Vec d) (C : Mat d) (hC : C.PosSemidef) :
      IsProbabilityMeasure (gaussianLaw p C) := by
    constructor
    rw [gaussianLaw, Measure.map_apply
      (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).measurable MeasurableSet.univ]
    simp only [Set.preimage_univ]
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    split
    · rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ
    · rename_i hbad
      exfalso
      apply hbad
      have he := hC.isHermitian.eq
      rw [Matrix.conjTranspose_eq_transpose_of_trivial] at he
      convert hC using 1
      rw [he]
      ext x y
      change (1 / 2 : ℝ) * (C x y + C x y) = C x y
      ring
  refine ⟨hJoint, ?_, ?_, ?_⟩
  · intro j
    refine ⟨hW j, ?_⟩
    letI := hLawProb (u j) (S j j) (hSdiag j)
    apply Measure.ext_of_charFun
    funext v
    have hf : Continuous (fun x : Vec d => Complex.exp ((↑(inner ℝ x v) : ℂ) * Complex.I)) := by
      fun_prop
    rw [charFun_apply, integral_map (hW j) hf.aestronglyMeasurable,
      gaussian_law_char_fun_daa0d4f0 d (u j) (S j j) (hSdiag j)]
    have hflip (ω : Ω) : (↑(inner ℝ (W j ω) v) : ℂ) * Complex.I =
        Complex.I * (↑(inner ℝ v (W j ω)) : ℂ) := by
      rw [real_inner_comm v (W j ω), mul_comm]
    simp only [hflip]
    let q (k : J) : Vec d := if k = j then v else 0
    have hleft (k : J) (x : Vec d) : inner ℝ (q k) x =
        if k = j then inner ℝ v x else 0 := by
      by_cases hk : k = j <;> simp [q, hk]
    simpa [hleft, q, apply_ite, hActZero] using hJoint q
  · intro s t hst hzero
    have hsym (j k : J) : (S j k).transpose = S k j := by
      have he (i : I) : (A i).transpose = A i := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hA i).isHermitian.eq
      simp only [S, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.transpose_transpose, he, mul_assoc]
    let Ws : Ω → PiLp 2 (fun _ : s => Vec d) := fun ω => WithLp.toLp 2 (fun j : s => W j ω)
    let Wt : Ω → PiLp 2 (fun _ : t => Vec d) := fun ω => WithLp.toLp 2 (fun j : t => W j ω)
    have hs : AEMeasurable Ws μ :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (aemeasurable_pi_lambda _ (fun j => hW j))
    have ht : AEMeasurable Wt μ :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (aemeasurable_pi_lambda _ (fun j => hW j))
    have hh : ProbabilityTheory.IndepFun Ws Wt μ := by
      apply (ProbabilityTheory.indepFun_iff_charFun_prod hs ht).2
      intro a
      let x (j : J) : Vec d := if hj : j ∈ s then a.ofLp.1.ofLp ⟨j, hj⟩ else 0
      let y (j : J) : Vec d := if hj : j ∈ t then a.ofLp.2.ofLp ⟨j, hj⟩ else 0
      have hsum (r : Set J) (z : r → Vec d) (w : J → Vec d) :
          (∑ j : J, inner ℝ (if hj : j ∈ r then z ⟨j, hj⟩ else 0) (w j)) =
            ∑ j : r, inner ℝ (z j) (w j) := by
        let f (j : J) := if hj : j ∈ r then inner ℝ (z ⟨j, hj⟩) (w j) else 0
        have hf (j : J) : inner ℝ (if hj : j ∈ r then z ⟨j, hj⟩ else 0) (w j) = f j := by
          by_cases hj : j ∈ r <;> simp [f, hj]
        simp only [hf]
        calc
          (∑ j : J, f j) = ∑ j : J, if j ∈ r then f j else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            by_cases hj : j ∈ r <;> simp [f, hj]
          _ = ∑ j ∈ Finset.univ.filter (fun j => j ∈ r), f j := (Finset.sum_filter _ _).symm
          _ = ∑ j : r, f j := Finset.sum_subtype _ (by simp) f
          _ = ∑ j : r, inner ℝ (z j) (w j) := by
            apply Finset.sum_congr rfl
            intro j _
            simp [f, j.property]
      have hp : AEMeasurable (fun ω => WithLp.toLp 2 (Ws ω, Wt ω)) μ := by
        exact (WithLp.prod_continuous_toLp 2 _ _).measurable.comp_aemeasurable (by fun_prop)
      rw [charFun_apply, integral_map hp (by fun_prop), charFun_apply, integral_map hs (by fun_prop),
        charFun_apply, integral_map ht (by fun_prop)]
      have hxs (ω : Ω) : inner ℝ (Ws ω) a.ofLp.1 = ∑ j, inner ℝ (x j) (W j ω) := by
        rw [real_inner_comm a.ofLp.1, PiLp.inner_apply]
        exact (hsum s a.ofLp.1.ofLp (fun j => W j ω)).symm
      have hyt (ω : Ω) : inner ℝ (Wt ω) a.ofLp.2 = ∑ j, inner ℝ (y j) (W j ω) := by
        rw [real_inner_comm a.ofLp.2, PiLp.inner_apply]
        exact (hsum t a.ofLp.2.ofLp (fun j => W j ω)).symm
      have hxy (ω : Ω) : inner ℝ (WithLp.toLp 2 (Ws ω, Wt ω)) a =
          ∑ j : J, inner ℝ (x j + y j) (W j ω) := by
        simp only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, hxs, hyt,
          inner_add_left, Finset.sum_add_distrib]
      simp only [hxy, hxs, hyt, mul_comm _ Complex.I]
      rw [hJoint (fun j => x j + y j), hJoint x, hJoint y, ← Complex.exp_add]
      congr 1
      have hAz (v : Vec d) : act 0 v = 0 := by
        change WithLp.toLp 2 ((0 : Mat d).mulVec v.ofLp) = (0 : Vec d)
        rw [Matrix.zero_mulVec]
        rfl
      have hc (j k : J) : inner ℝ (x j) (act (S j k) (y k)) = 0 := by
        by_cases hj : j ∈ s
        · by_cases hk : k ∈ t
          · have hz : S j k = 0 := hzero ⟨j, hj⟩ ⟨k, hk⟩
            rw [hz, hAz, inner_zero_right]
          · simp [y, hk, hActZero]
        · simp [x, hj]
      have hd (j k : J) : inner ℝ (y j) (act (S j k) (x k)) = 0 := by
        by_cases hj : j ∈ t
        · by_cases hk : k ∈ s
          · have hz : S j k = 0 := by
              have hz' : S k j = 0 := hzero ⟨k, hk⟩ ⟨j, hj⟩
              rw [← hsym k j, hz']
              simp
            rw [hz, hAz, inner_zero_right]
          · simp [x, hk, hActZero]
        · simp [y, hj]
      have hAdd (M : Mat d) (v w : Vec d) : act M (v + w) = act M v + act M w := by
        apply WithLp.ofLp_injective
        simp only [act, WithLp.ofLp_add, Matrix.mulVec_add]
      simp only [inner_add_left, inner_add_right, hAdd, hc, hd, add_zero, zero_add,
        Finset.sum_add_distrib, Complex.ofReal_add]
      ring
    exact hh.comp (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_ofLp 2 _).measurable
  · intro C H hC Ξ _ ν Z hZ
    let ρ := gaussianLaw (0 : Vec d) C
    letI : IsProbabilityMeasure ρ := hLawProb 0 C hC
    let L : Vec d →L[ℝ] Vec d := (Matrix.toEuclideanCLM : Mat d ≃⋆ₐ[ℝ] (Vec d →L[ℝ] Vec d)) C
    let F : Vec d →L[ℝ] Vec d →L[ℝ] ℝ := (innerSL ℝ).comp L
    have hF (x y : Vec d) : F x y = inner ℝ (act C x) y := by
      have hx : L x = act C x := by
        apply WithLp.ofLp_injective
        exact Matrix.ofLp_toEuclideanCLM C x
      change inner ℝ (L x) y = _
      rw [hx]
    have hFt : F.toBilinForm.IsPosSemidef := by
      have he : C.transpose = C := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
      constructor
      · constructor
        intro x y
        change F x y = F y x
        rw [hF, hF, real_inner_comm y (act C x), hAdj, he]
      · constructor
        intro x
        change 0 ≤ F x x
        rw [hF, real_inner_comm x (act C x), EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
        exact hC.dotProduct_mulVec_nonneg x.ofLp
    have hφ (v : Vec d) : charFun ρ v =
        Complex.exp ((↑(inner ℝ v (0 : Vec d)) : ℂ) * Complex.I - (↑(F v v) : ℂ) / 2) := by
      rw [gaussian_law_char_fun_daa0d4f0 d 0 C hC, hF, real_inner_comm v (act C v)]
      congr 1
      ring
    letI : ProbabilityTheory.IsGaussian ρ :=
      ProbabilityTheory.isGaussian_iff_gaussian_charFun.2 ⟨0, F, hFt, hφ⟩
    have hMom := ProbabilityTheory.gaussian_charFun_congr (μ := ρ) 0 F hFt hφ
    have hLp : MemLp id 2 ρ := ProbabilityTheory.IsGaussian.memLp_id ρ 2 (by simp)
    have hmap : Measure.map Z ν = ρ := hZ.map_eq
    refine ⟨?_, ?_⟩
    · have hm : MemLp id 2 (Measure.map Z ν) := by rw [hmap]; exact hLp
      exact (memLp_map_measure_iff hm.aestronglyMeasurable hZ.aemeasurable).mp hm
    · let e (i : Fin d) : Vec d := EuclideanSpace.single i 1
      have hE (i : Fin d) (x : Vec d) : inner ℝ (e i) x = x.ofLp i := by
        simp [e, EuclideanSpace.inner_single_left]
      have hLpCoord (i : Fin d) : MemLp (fun x : Vec d => x.ofLp i) 2 ρ := by
        have hp := ((innerSL ℝ) (e i)).comp_memLp' hLp
        change MemLp (fun x => inner ℝ (e i) x) 2 ρ at hp
        simpa only [hE] using hp
      have hCorr (i j : Fin d) : (∫ x : Vec d, x.ofLp i * x.ofLp j ∂ρ) = C i j := by
        have hm : (∫ x : Vec d, id x ∂ρ) = 0 := hMom.1.symm
        have hc := ProbabilityTheory.covarianceBilin_apply hLp (e j) (e i)
        rw [← hMom.2, hm, hF, real_inner_comm (e i) (act C (e j)), hE] at hc
        simp only [sub_zero, hE] at hc
        have hentry : (act C (e j)).ofLp i = C i j := by
          change (C.mulVec (EuclideanSpace.single j (1 : ℝ)).ofLp) i = C i j
          rw [EuclideanSpace.ofLp_single, Matrix.mulVec_single]
          simp [Matrix.col_apply]
        rw [hentry] at hc
        calc
          (∫ x : Vec d, x.ofLp i * x.ofLp j ∂ρ) = ∫ x : Vec d, x.ofLp j * x.ofLp i ∂ρ := by
            congr 1
            funext x
            exact mul_comm _ _
          _ = C i j := hc.symm
      have hInt (i j : Fin d) : Integrable (fun x : Vec d => (x.ofLp i * x.ofLp j) * H i j) ρ :=
        ((hLpCoord i).integrable_mul (hLpCoord j)).mul_const _
      have hQ : Continuous (quadratic H) := by
        unfold quadratic
        fun_prop (disch := exact PiLp.continuous_ofLp 2 (fun _ : Fin d => ℝ))
      rw [show (fun ξ => quadratic H (Z ξ)) = quadratic H ∘ Z from rfl,
        hZ.integral_comp hQ.aestronglyMeasurable]
      change (∫ x : Vec d, quadratic H x ∂ρ) = _
      calc
        (∫ x : Vec d, quadratic H x ∂ρ) =
            ∫ x : Vec d, ∑ i : Fin d, ∑ j : Fin d, (x.ofLp i * x.ofLp j) * H i j ∂ρ := by
          congr 1
          funext x
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = ∑ i : Fin d, ∑ j : Fin d, C i j * H i j := by
          rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hInt i j))]
          apply Finset.sum_congr rfl
          intro i _
          rw [integral_finset_sum _ (fun j _ => hInt i j)]
          simp only [integral_mul_const, hCorr]
        _ = Matrix.trace (C * H) := by
          change (∑ i : Fin d, ∑ j : Fin d, C i j * H i j) = ∑ i : Fin d, (C * H) i i
          simp only [Matrix.mul_apply]
          calc
            (∑ i : Fin d, ∑ j : Fin d, C i j * H i j) =
                ∑ i : Fin d, ∑ j : Fin d, C j i * H j i := Finset.sum_comm
            _ = ∑ i : Fin d, ∑ j : Fin d, C i j * H j i := by
              apply Finset.sum_congr rfl
              intro i _
              apply Finset.sum_congr rfl
              intro j _
              have he := hC.isHermitian.eq
              rw [Matrix.conjTranspose_eq_transpose_of_trivial] at he
              have hij : C i j = C j i := congrFun (congrFun he j) i
              rw [hij]
  /- @proof-region region.target-node.session.e91ec20688a131f2 end -/

end Statlib.Imported
