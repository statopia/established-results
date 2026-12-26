import MediationIntegration

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

set_option maxHeartbeats 800000
namespace PaperModel
variable (P : PaperModel)

/-- Exact conditional law on the two-fold rank event, as in (C.12). -/
lemma conditional_rank_law (n : ℕ) (t : ℝ) (B : P.Design n) (hB : P.good n B) :
    P.rawKernel n t B = P.redKernel n t (P.Qraw n B.2) := by
  obtain ⟨U,hU,hP⟩ := projection_frame hB.1 (P.qlt n).le
  let w := B.2 *ᵥ ((gram B.2)⁻¹ *ᵥ P.e n)
  let a := Real.sqrt (sqnorm w)
  let f : P.LatentRed n → ℂ := fun z =>
    cexpR t (Real.sqrt (2*(P.N n:ℝ))*(
      (P.β n + z.1.2) ⬝ᵥ
        (biasN (P.r n) (P.p n) P.κ •
          (P.θ n - P.κ • (resolvent (sampleGram z.1.1) P.κ *ᵥ P.θ n) +
            (P.r n:ℝ)⁻¹ • (resolvent (sampleGram z.1.1) P.κ *ᵥ
              (z.1.1ᵀ *ᵥ z.2)))) - P.gamma n))
  have hf : Measurable f := by
    let G : P.LatentRed n → Mat (P.p n) (P.p n) := fun z => resolvent (sampleGram z.1.1) P.κ
    have hG : Measurable G := (measurable_resolvent _).comp (measurable_sampleGram.comp (measurable_fst.comp measurable_fst))
    have hS : Measurable (fun z : P.LatentRed n => G z *ᵥ P.θ n) :=
      measurable_mulVec.comp (hG.prodMk measurable_const)
    have hZD : Measurable (fun z : P.LatentRed n => z.1.1ᵀ *ᵥ z.2) :=
      measurable_mulVec.comp ((measurable_mat_transpose.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)
    have hN : Measurable (fun z : P.LatentRed n => G z *ᵥ (z.1.1ᵀ *ᵥ z.2)) :=
      measurable_mulVec.comp (hG.prodMk hZD)
    have hθ : Measurable (fun z : P.LatentRed n =>
        P.θ n - P.κ • (G z *ᵥ P.θ n) + (P.r n:ℝ)⁻¹ • (G z *ᵥ (z.1.1ᵀ *ᵥ z.2))) :=
      (measurable_const.sub (hS.const_smul P.κ)).add (hN.const_smul ((P.r n:ℝ)⁻¹))
    have hβ : Measurable (fun z : P.LatentRed n => P.β n + z.1.2) :=
      measurable_const.add (measurable_snd.comp measurable_fst)
    have hγ := measurable_dotProduct.comp (hβ.prodMk (hθ.const_smul (biasN (P.r n) (P.p n) P.κ)))
    exact (measurable_cexpR t).comp (measurable_const.mul (hγ.sub_const (P.gamma n)))
  have hTa : Measurable (fun E : Mat (P.N n) (P.p n) => Uᵀ * E) :=
    measurable_mat_mul.comp (measurable_const.prodMk measurable_id)
  have hTb : Measurable (fun E : Mat (P.N n) (P.p n) => Eᵀ *ᵥ w) :=
    measurable_mulVec.comp (measurable_mat_transpose.prodMk measurable_const)
  have hTd : Measurable (fun d : Vec (P.N n) => Uᵀ *ᵥ d) :=
    measurable_mulVec.comp (measurable_const.prodMk measurable_id)
  have hQ : P.Qraw n B.2 / (P.N n:ℝ) = sqnorm w := by
    unfold Qraw w
    rw [P.ols_precision_norm n hB.2]
    field_simp [show (P.N n:ℝ) ≠ 0 by exact_mod_cast (Nat.zero_lt_of_lt (P.qlt n)).ne']
  unfold rawKernel redKernel latentRawLaw latentRedLaw
  calc
    _ = ∫ z : P.LatentRaw n, f ((Uᵀ*z.1.1,z.1.2ᵀ *ᵥ w),Uᵀ *ᵥ z.2) ∂
        (((stdMatrix (P.N n) (P.p n)).prod (stdMatrix (P.N n) (P.p n))).prod (stdGaussian (Fin (P.N n)))) := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [rawStatistic, P.gammaHat_frame n B hB U hP, f, w]
    _ = ∫ z, f z ∂(((stdMatrix (P.r n) (P.p n)).prod
          ((stdGaussian (Fin (P.p n))).map (fun x => a • x))).prod (stdGaussian (Fin (P.r n)))) := by
      rw [triple_map_integral _ _ _ f hf _ _ _ hTa hTb hTd,
        gaussian_map_matrix U hU, gaussian_ols_noise w, gaussian_project_vec U hU]
      rfl
    _ = ∫ z : P.LatentRed n, f ((z.1.1,a • z.1.2),z.2) ∂
          (((stdMatrix (P.r n) (P.p n)).prod (stdGaussian (Fin (P.p n)))).prod (stdGaussian (Fin (P.r n)))) := by
      symm
      convert triple_map_integral (stdMatrix (P.r n) (P.p n)) (stdGaussian (Fin (P.p n)))
        (stdGaussian (Fin (P.r n))) f hf id (fun x => a • x) id measurable_id
          (measurable_id.const_smul a) measurable_id using 1
      simp
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      unfold f redStatistic ReducedModel.gammaHat ReducedModel.betaHat ReducedModel.signal ReducedModel.G ReducedModel.Q
      simp only [reduced, max_eq_right (P.Qraw_nonneg n B.2), hQ, a, ReducedModel.cN, β]

lemma raw_cf_integral (n) (t) : cf (P.rawLaw n) (P.rawStatistic n) t =
    ∫ B, P.rawKernel n t B ∂P.designs n :=
  integral_four _ _ _ _ _ ((measurable_cexpR t).comp (P.rawStatisticm n)) (fun z => le_of_eq (norm_cexpR _ _))

lemma red_cf_integral (n) (t) : cf (P.reduced.μ₂ n) (P.redStatistic n) t =
    ∫ B, P.redKernel n t (P.Qraw n B.2) ∂P.designs n := by
  have he := integral_four (P.Qlaw n) (stdMatrix (P.r n) (P.p n)) (stdGaussian (Fin (P.p n)))
    (stdGaussian (Fin (P.r n))) (fun z => cexpR t (P.redStatistic n z))
    ((measurable_cexpR t).comp (P.redStatisticm n)) (fun z => le_of_eq (norm_cexpR _ _))
  change _ = ∫ B, P.redKernel n t (P.Qraw n B.2) ∂P.designs n
  rw [show cf (P.reduced.μ₂ n) (P.redStatistic n) t = ∫ q, P.redKernel n t q ∂P.Qlaw n from he]
  unfold Qlaw designs
  rw [integral_map (P.Qrawm n).aemeasurable (P.redKernelm n t).aestronglyMeasurable]
  symm
  simpa using integral_fun_snd (μ := P.designLaw n) (ν := P.designLaw n) (fun x => P.redKernel n t (P.Qraw n x))

lemma raw_red_cf_bound (n) (t) :
    ‖cf (P.rawLaw n) (P.rawStatistic n) t - cf (P.reduced.μ₂ n) (P.redStatistic n) t‖ ≤
      2 * (P.designs n {z | ¬P.good n z}).toReal := by
  rw [P.raw_cf_integral, P.red_cf_integral]
  have hRm := P.rawKernelm n t
  have hSm : Measurable (fun z : P.Design n => P.redKernel n t (P.Qraw n z.2)) := (P.redKernelm n t).comp ((P.Qrawm n).comp measurable_snd)
  rw [← integral_sub (integrable_bounded hRm (P.rawKernel_bound n t))
    (integrable_bounded hSm (fun B => P.redKernel_bound n t (P.Qraw n B.2)))]
  have h := integral_error_bound (μ := P.designs n) (P.goodm n).compl (hRm.sub hSm)
    (C := 2) (ε := 0) (by norm_num) (by norm_num)
    (fun z => (norm_sub_le _ _).trans (by linarith [P.rawKernel_bound n t z, P.redKernel_bound n t (P.Qraw n z.2)]))
    (fun z hz => by
      have hgood : P.good n z := by simpa using hz
      change ‖P.rawKernel n t z - P.redKernel n t (P.Qraw n z.2)‖ ≤ 0
      rw [P.conditional_rank_law n t z hgood, sub_self, norm_zero])
  simpa using h

end PaperModel
end Mediation
