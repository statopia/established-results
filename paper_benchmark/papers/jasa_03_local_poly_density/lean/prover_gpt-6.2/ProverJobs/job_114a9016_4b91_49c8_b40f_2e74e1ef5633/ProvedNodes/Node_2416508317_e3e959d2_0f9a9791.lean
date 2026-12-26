import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Vocabulary
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.Base
import ProverJobs.job_114a9016_4b91_49c8_b40f_2e74e1ef5633.ProvedNodes.Node_427564989_148f2d35_13ddf761
open Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

namespace Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators

set_option autoImplicit false in
theorem slope_window_moments_e3e959d2 : ∀ (p : ℕ) (hp : 1 ≤ p)
    (d b : ℝ) (hd : -1 ≤ d) (hdb : d < b) (hb : b ≤ 1)
    (K : ℝ → ℝ) (hKNonneg : ∀ u : ℝ, 0 ≤ K u)
    (hKCont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hKSupport : closure (Function.support K) = Set.Icc (-1 : ℝ) 1),
    let J := Set.Icc d b
    let r := lpDensityBasis p
    let e := lpDensitySlopeVector p
    let M := lpDensityA p J K 1 0 1
    let Gamma := lpDensityB p J K 1 0 1
    let ell := fun u : ℝ => dotProduct e (M⁻¹.mulVec (r u)) * K u
    let kappa := ∫ u in J, ∫ v in J, min u v * ell u * ell v
    M.PosDef ∧ M.det ≠ 0 ∧
      (∫ u in J, ell u) = 0 ∧
      (∫ u in J, u * ell u) = 1 ∧
      dotProduct e (M⁻¹.mulVec (Gamma.mulVec (M⁻¹.mulVec e))) = kappa ∧
      0 < kappa := by
  /- @proof-region region.target-node.session.6571c8388d857454 begin -/
  intro p hp d b hd hdb hb K hKNonneg hKCont hKSupport J r e M Gamma ell kappa
  have hJ : J ⊆ Set.Icc (-1 : ℝ) 1 := by
    intro u hu
    exact ⟨hd.trans hu.1, hu.2.trans hb⟩
  have hcompact : IsCompact J := isCompact_Icc
  have hK : ContinuousOn K J := hKCont.mono hJ
  have hr (i : Fin (p + 1)) : Continuous (fun u : ℝ => r u i) := by
    change Continuous (fun u : ℝ => u ^ i.val)
    fun_prop
  have hregion : lpDensityRegion J 0 1 = J := by
    ext u
    simp [lpDensityRegion]
  have hM (i j : Fin (p + 1)) : M i j = ∫ u in J, r u i * r u j * K u := by
    simp [M, lpDensityA, hregion, r]
  have hGamma (i j : Fin (p + 1)) : Gamma i j =
      ∫ u in J, ∫ v in J, min u v * r u i * r v j * K u * K v := by
    simp [Gamma, lpDensityB, hregion, r]
  classical
  have hsym : M.transpose = M := by
    ext i j
    change M j i = M i j
    rw [hM, hM]
    congr 1
    funext u
    ring
  have hpos : M.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · change M.conjTranspose = M
      ext i j
      rw [Matrix.conjTranspose_apply]
      change M j i = M i j
      exact congrArg (fun A : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ => A i j) hsym
    intro z hz
    change 0 < dotProduct z (M.mulVec z)
    let P : ℝ → ℝ := fun u => ∑ i, z i * r u i
    let F : ℝ → ℝ := fun u => P u ^ 2 * K u
    have hPc : Continuous P := by
      dsimp [P]
      fun_prop (disch := assumption)
    have hFc : ContinuousOn F J := (hPc.continuousOn.pow 2).mul hK
    have hcont (i j : Fin (p + 1)) :
        ContinuousOn (fun u => z i * z j * (r u i * r u j * K u)) J :=
      continuousOn_const.mul (((hr i).continuousOn.mul (hr j).continuousOn).mul hK)
    have hquad : dotProduct z (M.mulVec z) = ∫ u in J, F u := by
      calc
        _ = ∑ i, ∑ j, (z i * z j) * (∫ u in J, r u i * r u j * K u) := by
          unfold dotProduct Matrix.mulVec
          apply Finset.sum_congr rfl
          intro i hi
          change z i * (∑ j, M i j * z j) = _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hM]
          ring
        _ = ∑ i, ∑ j, ∫ u in J, z i * z j * (r u i * r u j * K u) := by
          simp only [integral_const_mul]
        _ = ∫ u in J, ∑ i, ∑ j, z i * z j * (r u i * r u j * K u) := by
          rw [integral_finset_sum]
          · apply Finset.sum_congr rfl
            intro i hi
            rw [integral_finset_sum]
            intro j hj
            exact ContinuousOn.integrableOn_compact hcompact (hcont i j)
          · intro i hi
            apply ContinuousOn.integrableOn_compact hcompact
            fun_prop (disch := exact hcont _ _)
        _ = _ := by
          congr 1
          funext u
          change (∑ i, ∑ j, z i * z j * (r u i * r u j * K u)) = (∑ i, z i * r u i) ^ 2 * K u
          rw [pow_two, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          ring
    rw [hquad]
    let Q : Polynomial ℝ := ∑ i : Fin (p + 1), Polynomial.monomial i.val (z i)
    have hcoeff (i : Fin (p + 1)) : Q.coeff i.val = z i := by
      simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji
        rw [if_neg (fun h => hji (Fin.ext_iff.mpr h))]
      · simp
    have hQ : Q ≠ 0 := by
      intro heq
      apply hz
      funext i
      rw [← hcoeff, heq, Polynomial.coeff_zero]
      rfl
    have heval (u : ℝ) : Q.eval u = P u := by
      simp only [Q, P, Polynomial.eval_finset_sum, Polynomial.eval_monomial, r, lpDensityBasis]
    obtain ⟨x, hx, hxP⟩ : ∃ x ∈ Set.Ioo d b, P x ≠ 0 := by
      by_contra! h
      apply (Set.Ioo_infinite hdb)
      apply (Polynomial.finite_setOf_isRoot hQ).subset
      intro x hx
      change Q.eval x = 0
      exact (heval x).trans (h x hx)
    let U := Set.Ioo d b ∩ (fun u => P u ^ 2) ⁻¹' Set.Ioi (0 : ℝ)
    have hU : IsOpen U := isOpen_Ioo.inter (isOpen_Ioi.preimage (hPc.pow 2))
    have hxU : x ∈ U := ⟨hx, sq_pos_of_ne_zero hxP⟩
    have hxcl : x ∈ closure (Function.support K) := by
      rw [hKSupport]
      exact hJ (Set.Ioo_subset_Icc_self hx)
    obtain ⟨y, hyU, hyK⟩ := mem_closure_iff.mp hxcl U hU hxU
    have hyKpos : 0 < K y := lt_of_le_of_ne (hKNonneg y) (Ne.symm hyK)
    have hyF : 0 < F y := mul_pos hyU.2 hyKpos
    let V := Set.Ioo d b ∩ F ⁻¹' Set.Ioi (0 : ℝ)
    have hV : IsOpen V :=
      (hFc.mono Set.Ioo_subset_Icc_self).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hVpos : 0 < volume V := hV.measure_pos volume ⟨y, hyU.1, hyF⟩
    have hVsub : V ⊆ Function.support F ∩ J := by
      intro u hu
      exact ⟨ne_of_gt hu.2, Set.Ioo_subset_Icc_self hu.1⟩
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ (ContinuousOn.integrableOn_compact hcompact hFc)).mpr
    · exact hVpos.trans_le (measure_mono hVsub)
    · exact Filter.Eventually.of_forall fun u => mul_nonneg (sq_nonneg _) (hKNonneg u)
  have hdet : M.det ≠ 0 := ne_of_gt hpos.det_pos
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have hinvsym : (M⁻¹).transpose = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hsym]
  let w := M⁻¹.mulVec e
  have hwM : M.mulVec w = e := by
    change M.mulVec (M⁻¹.mulVec e) = e
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have hleft (z : Fin (p + 1) → ℝ) :
      dotProduct e (M⁻¹.mulVec z) = dotProduct w z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hinvsym]
  have hellsum (u : ℝ) : ell u = ∑ i, w i * (r u i * K u) := by
    change dotProduct e (M⁻¹.mulVec (r u)) * K u = _
    rw [hleft, dotProduct, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hell : ContinuousOn ell J := by
    change ContinuousOn (fun u => dotProduct e (M⁻¹.mulVec (r u)) * K u) J
    apply ContinuousOn.mul _ hK
    unfold dotProduct Matrix.mulVec
    fun_prop (disch := assumption)
  have hpull (q : ℝ → ℝ) (hq : ContinuousOn q J) :
      (∫ u in J, q u * ell u) = ∑ i, w i * ∫ u in J, q u * (r u i * K u) := by
    calc
      (∫ u in J, q u * ell u) = ∫ u in J, ∑ i, w i * (q u * (r u i * K u)) := by
        congr 1
        funext u
        rw [hellsum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i, ∫ u in J, w i * (q u * (r u i * K u)) := by
        apply integral_finset_sum
        intro i hi
        exact ContinuousOn.integrableOn_compact hcompact
          (continuousOn_const.mul (hq.mul ((hr i).continuousOn.mul hK)))
      _ = _ := by simp only [integral_const_mul]
  have hmom (j : Fin (p + 1)) : (∫ u in J, r u j * ell u) = e j := by
    rw [hpull _ (hr j).continuousOn, ← hwM]
    change (∑ i, w i * ∫ u in J, r u j * (r u i * K u)) = ∑ i, M j i * w i
    apply Finset.sum_congr rfl
    intro i hi
    rw [hM, mul_comm (w i)]
    simp only [mul_assoc]
  let j0 : Fin (p + 1) := ⟨0, by omega⟩
  let j1 : Fin (p + 1) := ⟨1, by omega⟩
  have hm0 : (∫ u in J, ell u) = 0 := by
    simpa [r, lpDensityBasis, e, lpDensitySlopeVector, j0] using hmom j0
  have hm1 : (∫ u in J, u * ell u) = 1 := by
    simpa [r, lpDensityBasis, e, lpDensitySlopeVector, j1] using hmom j1
  have hkpos : 0 < kappa := min_kernel_energy_pos_148f2d35 d b hdb ell hell hm0 hm1
  have hmin (f : ℝ → ℝ) (hf : ContinuousOn f J) :
      ContinuousOn (fun u => ∫ v in J, min u v * f v) J := by
    apply continuousOn_of_dominated (bound := fun v => ‖f v‖)
    · intro u hu
      exact (ContinuousOn.integrableOn_compact hcompact
        ((continuous_const.min continuous_id).continuousOn.mul hf)).aestronglyMeasurable
    · intro u hu
      filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet J from measurableSet_Icc)] with v hv
      have hmn : ‖min u v‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨le_min (hJ hu).1 (hJ hv).1, (min_le_left u v).trans (hJ hu).2⟩
      rw [norm_mul]
      nlinarith [norm_nonneg (f v)]
    · exact (ContinuousOn.integrableOn_compact hcompact hf).norm
    · exact Filter.Eventually.of_forall fun v =>
        ((continuous_id.min continuous_const).continuousOn.mul continuousOn_const)
  have hentry (i j : Fin (p + 1)) : Gamma i j =
      ∫ u in J, (r u i * K u) * (∫ v in J, min u v * (r v j * K v)) := by
    rw [hGamma]
    congr 1
    funext u
    rw [← integral_const_mul]
    congr 1
    funext v
    ring
  have hinner (u : ℝ) :
      (∫ v in J, min u v * ell v) = ∑ j, w j * ∫ v in J, min u v * (r v j * K v) :=
    hpull _ (continuous_const.min continuous_id).continuousOn
  have hentrysum (i : Fin (p + 1)) :
      (∫ u in J, (r u i * K u) * (∫ v in J, min u v * ell v)) =
        ∑ j, Gamma i j * w j := by
    calc
      _ = ∫ u in J, ∑ j, w j * ((r u i * K u) * (∫ v in J, min u v * (r v j * K v))) := by
        congr 1
        funext u
        rw [hinner, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ j, ∫ u in J, w j * ((r u i * K u) * (∫ v in J, min u v * (r v j * K v))) := by
        apply integral_finset_sum
        intro j hj
        exact ContinuousOn.integrableOn_compact hcompact (continuousOn_const.mul
          (((hr i).continuousOn.mul hK).mul (hmin _ ((hr j).continuousOn.mul hK))))
      _ = _ := by
        simp only [integral_const_mul, hentry, mul_comm]
  refine ⟨hpos, hdet, hm0, hm1, ?_, hkpos⟩
  change dotProduct e (M⁻¹.mulVec (Gamma.mulVec w)) = _
  rw [hleft]
  have hk : kappa = ∫ u in J, (∫ v in J, min u v * ell v) * ell u := by
    change (∫ u in J, ∫ v in J, min u v * ell u * ell v) = _
    congr 1
    funext u
    rw [← integral_mul_const]
    congr 1
    funext v
    ring
  rw [hk, hpull _ (hmin _ hell)]
  change (∑ i, w i * (∑ j, Gamma i j * w j)) = _
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hentrysum]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun u => mul_comm _ _
  /- @proof-region region.target-node.session.6571c8388d857454 end -/

end Statlib.Imported
