import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3213089109_018492a9_65ac6b6f
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3493359769_75e98f9a_11889714
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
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
universe u v

set_option autoImplicit false in
theorem tilted_dirichlet_square_completion_f8dd6507 : ∀ (r : ℕ) (hr : 1 ≤ r)
    (V : EuclideanSpace ℝ (Fin r) → ℝ) (hV : ContDiff ℝ ⊤ V)
    (hInt : Integrable (fun y : EuclideanSpace ℝ (Fin r) => Real.exp (-V y)) volume)
    (hZ : 0 < ∫ y : EuclideanSpace ℝ (Fin r), Real.exp (-V y) ∂volume)
    (s : EuclideanSpace ℝ (Fin r) → ℝ) (hs : ContDiff ℝ ⊤ s)
    (hsBound : ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin r), |s y| ≤ M)
    (A : EuclideanSpace ℝ (Fin r) → ℝ) (hA : Continuous A)
    (hABound : ∃ M : ℝ, ∀ y : EuclideanSpace ℝ (Fin r), |A y| ≤ M),
    let E := EuclideanSpace ℝ (Fin r)
    let e : Fin r → E := EuclideanSpace.basisFun (Fin r) ℝ
    let Z : ℝ := ∫ y : E, Real.exp (-V y) ∂volume
    let mu : Measure E := volume.withDensity (fun y : E => ENNReal.ofReal (Z⁻¹ * Real.exp (-V y)))
    let sMean : ℝ := ∫ y : E, s y ∂mu
    let d : ℝ := (∫ y : E, A y ∂mu) - (∫ y : E, (s y - sMean) ^ (2 : ℕ) ∂mu)
    let hess (u : E → ℝ) (y a b : E) : ℝ := iteratedFDeriv ℝ 2 u y ![a, b]
    let J (f : E → ℝ) : ℝ :=
      ∫ y : E, (A y - 2 * inner ℝ (gradient s y) (gradient f y) +
        hess V y (gradient f y) (gradient f y) +
        ∑ i : Fin r, ∑ k : Fin r, (hess f y (e i) (e k)) ^ (2 : ℕ)) ∂mu
    (∀ f : E → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f →
      HasCompactSupport f → d ≤ J f) ∧
    (∀ eps : ℝ, 0 < eps → ∃ f : E → ℝ,
      ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ HasCompactSupport f ∧ J f < d + eps) := by
  /- @proof-region region.target-node.session.fb3fdd91097f3649 begin -/
  intro r hr V hV hInt hZ s hs hsBound A hA hABound E e Z mu sMean d hess J
  let grad : (E → ℝ) → E → E := gradient
  let L : (E → ℝ) → E → ℝ := fun f y =>
    @Laplacian.laplacian (E → ℝ) (E → ℝ) InnerProductSpace.instLaplacian f y -
      inner ℝ (grad V y) (grad f y)
  have hclosure : closure {u : Lp ℝ 2 mu | ∃ f : E → ℝ,
      ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ (⇑u =ᵐ[mu] L f)} =
      {u : Lp ℝ 2 mu | (∫ y : E, u y ∂mu) = 0} :=
    ext_lemma_3_of_cordero_erausquin_fradelizi_and_4e38c0b2 r hr V hV hInt hZ
  have hZ' : 0 < Z := hZ
  have hmass : mu Set.univ = 1 := by
    dsimp only [mu]
    rw [withDensity_apply _ MeasurableSet.univ]
    simp only [Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul Z⁻¹)
      (Filter.Eventually.of_forall fun y => mul_nonneg (inv_nonneg.mpr hZ'.le) (Real.exp_pos _).le)]
    rw [integral_const_mul]
    change ENNReal.ofReal (Z⁻¹ * Z) = 1
    rw [inv_mul_cancel₀ hZ'.ne', ENNReal.ofReal_one]
  letI : IsProbabilityMeasure mu := ⟨hmass⟩
  have hbounded : ∀ (g : E → ℝ), Continuous g → (∃ M : ℝ, ∀ y, |g y| ≤ M) → Integrable g mu := by
    rintro g hg ⟨M, hM⟩
    exact Integrable.of_bound hg.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hM y)
  have hsInt : Integrable s mu := hbounded s hs.continuous hsBound
  have hAInt : Integrable A mu := hbounded A hA hABound
  let b : E → ℝ := fun y => s y - sMean
  have hbCont : Continuous b := hs.continuous.sub continuous_const
  have hbBound : ∃ M : ℝ, ∀ y : E, |b y| ≤ M := by
    obtain ⟨M, hM⟩ := hsBound
    refine ⟨M + |sMean|, fun y => ?_⟩
    exact (abs_sub _ _).trans (add_le_add (hM y) le_rfl)
  have hbSq : Integrable (fun y : E => (b y) ^ (2 : ℕ)) mu := by
    obtain ⟨M, hM⟩ := hbBound
    refine hbounded _ (hbCont.pow 2) ⟨M ^ 2, fun y => ?_⟩
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (b y), abs_nonneg (b y), hM y,
      mul_nonneg (sub_nonneg.mpr (hM y)) (add_nonneg (abs_nonneg (b y)) ((abs_nonneg (b y)).trans (hM y)))]
  have hsq : ∀ f : E → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f → HasCompactSupport f →
      J f = d + ∫ y : E, (s y - sMean + L f y) ^ (2 : ℕ) ∂mu := by
    intro f hf hfc
    have hLap : Laplacian.laplacian f = fun y : E =>
        ∑ i : Fin r, iteratedFDeriv ℝ 2 f y ![e i, e i] :=
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin r) ℝ)
    obtain ⟨hgreen, hbochner⟩ := weighted_laplacian_integrated_identities_75e98f9a r hr V
      (hV.of_le le_top) hInt hZ f hf hfc
    have hb : ContDiff ℝ (↑(⊤ : ENat)) b := (hs.of_le le_top).sub contDiff_const
    obtain ⟨hibl, hig, hg⟩ := hgreen b hb
    obtain ⟨hil, hie, he⟩ := hbochner
    let G : E → ℝ := fun y => inner ℝ (grad s y) (grad f y)
    let F : E → ℝ := fun y => iteratedFDeriv ℝ 2 V y ![grad f y, grad f y] +
      ∑ i : Fin r, ∑ k : Fin r, (iteratedFDeriv ℝ 2 f y ![e i, e k]) ^ (2 : ℕ)
    have hgrad : gradient b = grad s := by
      funext y
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun z : E => s z - sMean) y) =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ s y)
      rw [fderiv_sub_const]
    have hbi : Integrable (fun y => b y * L f y) mu := by
      simpa only [L, hLap] using hibl
    have hGi : Integrable G mu := by simpa only [G, hgrad] using hig
    have hGi' : (∫ y, b y * L f y ∂mu) = -(∫ y, G y ∂mu) := by
      simpa only [L, hLap, G, hgrad] using hg
    have hLi : Integrable (fun y => (L f y) ^ (2 : ℕ)) mu := by
      simpa only [L, hLap] using hil
    have hFi : Integrable F mu := hie
    have hFi' : (∫ y, (L f y) ^ (2 : ℕ) ∂mu) = ∫ y, F y ∂mu := by
      simpa only [L, hLap, F] using he
    have hJ : J f = ∫ y, (A y - 2 * G y) + F y ∂mu := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by dsimp only [J, F, G, grad, hess]; ring
    have hSquare : (fun y : E => (s y - sMean + L f y) ^ (2 : ℕ)) =
        fun y => ((b y) ^ (2 : ℕ) + 2 * (b y * L f y)) + (L f y) ^ (2 : ℕ) := by
      funext y
      dsimp only [b]
      ring
    have hSub : Integrable (fun y => A y - 2 * G y) mu := hAInt.sub (hGi.const_mul 2)
    have hAdd : Integrable (fun y => b y ^ (2 : ℕ) + 2 * (b y * L f y)) mu :=
      hbSq.add (hbi.const_mul 2)
    rw [hJ, hSquare, integral_add hSub hFi,
      integral_sub hAInt (hGi.const_mul 2), integral_add hAdd hLi,
      integral_add hbSq (hbi.const_mul 2), integral_const_mul, integral_const_mul, hGi', hFi']
    change (∫ y, A y ∂mu) - 2 * (∫ y, G y ∂mu) + (∫ y, F y ∂mu) =
      ((∫ y, A y ∂mu) - (∫ y, (b y) ^ (2 : ℕ) ∂mu)) +
        (((∫ y, (b y) ^ (2 : ℕ) ∂mu) + 2 * -(∫ y, G y ∂mu)) + (∫ y, F y ∂mu))
    ring
  constructor
  · intro f hf hfc
    rw [hsq f hf hfc]
    exact le_add_of_nonneg_right (integral_nonneg fun y => sq_nonneg _)
  · intro eps heps
    let a : E → ℝ := fun y => -b y
    have ha : MemLp a 2 mu := by
      obtain ⟨M, hM⟩ := hbBound
      exact MemLp.of_bound hbCont.neg.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun y => by simpa only [a, Real.norm_eq_abs, abs_neg] using hM y)
    let u : Lp ℝ 2 mu := ha.toLp a
    have hu : (⇑u : E → ℝ) =ᵐ[mu] a := ha.coeFn_toLp
    have hbMean : (∫ y, b y ∂mu) = 0 := by
      change (∫ y, s y - sMean ∂mu) = 0
      rw [integral_sub hsInt (integrable_const sMean)]
      simpa only [integral_const, probReal_univ, one_smul] using (sub_self sMean)
    have huMean : (∫ y, u y ∂mu) = 0 := by
      rw [integral_congr_ae hu]
      simpa [a, integral_neg] using congrArg Neg.neg hbMean
    have huC : u ∈ closure {w : Lp ℝ 2 mu | ∃ f : E → ℝ,
        ContDiff ℝ 2 f ∧ HasCompactSupport f ∧ (⇑w =ᵐ[mu] L f)} := by
      rw [hclosure]
      exact huMean
    let δ : ℝ := Real.sqrt eps / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨w, ⟨f, hf, hfc, hw⟩, huw⟩ := Metric.mem_closure_iff.mp huC δ hδ
    obtain ⟨g, hg, hgc, hgf⟩ := weighted_laplacian_uniform_smoothing_018492a9 r hr V f
      (hV.of_le le_top) hf hfc δ hδ
    have hgf' : ∀ y : E, |L g y - L f y| ≤ δ := hgf
    let q : Lp ℝ 2 mu := u - w
    have hnorm : ‖q‖ < δ := by
      rw [dist_eq_norm] at huw
      exact huw
    have hLpSq (q : Lp ℝ 2 mu) : (∫ y, (q y) ^ (2 : ℕ) ∂mu) = ‖q‖ ^ (2 : ℕ) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun y => ?_
      change q y ^ (2 : ℕ) = inner ℝ (q y) (q y)
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    have hres : (fun y => (b y + L f y) ^ (2 : ℕ)) =ᵐ[mu]
        (fun y => (q y) ^ (2 : ℕ)) := by
      filter_upwards [Lp.coeFn_sub u w, hu, hw] with y hy hyu hyw
      change (u - w : Lp ℝ 2 mu) y = u y - w y at hy
      rw [hy, hyu, hyw]
      dsimp only [a]
      ring
    have hC2 : (∫ y, (b y + L f y) ^ (2 : ℕ) ∂mu) < δ ^ (2 : ℕ) := by
      rw [integral_congr_ae hres, hLpSq]
      exact (sq_lt_sq₀ (norm_nonneg q) hδ.le).mpr hnorm
    have hC2Int : Integrable (fun y => (b y + L f y) ^ (2 : ℕ)) mu := by
      have hq : MemLp (⇑q : E → ℝ) 2 mu := Lp.memLp q
      have hi := hq.integrable_norm_rpow (by norm_num : (2 : ENNReal) ≠ 0)
        (by simp : (2 : ENNReal) ≠ ⊤)
      have hi' : Integrable (fun y => (q y) ^ (2 : ℕ)) mu := by
        refine hi.congr (Filter.Eventually.of_forall fun y => ?_)
        change ‖q y‖ ^ (2 : ENNReal).toReal = q y ^ (2 : ℕ)
        rw [ENNReal.toReal_ofNat]
        change ‖q y‖ ^ ((2 : ℕ) : ℝ) = q y ^ (2 : ℕ)
        rw [Real.rpow_natCast, Real.norm_eq_abs]
        exact sq_abs (q y)
      exact hi'.congr hres.symm
    have hLapg : Laplacian.laplacian g = fun y : E =>
        ∑ i : Fin r, iteratedFDeriv ℝ 2 g y ![e i, e i] :=
      InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g (EuclideanSpace.basisFun (Fin r) ℝ)
    obtain ⟨hgreen, hbochner⟩ := weighted_laplacian_integrated_identities_75e98f9a r hr V
      (hV.of_le le_top) hInt hZ g hg hgc
    obtain ⟨hcross, _, _⟩ := hgreen b ((hs.of_le le_top).sub contDiff_const)
    have hcross' : Integrable (fun y => b y * L g y) mu := by
      simpa only [L, hLapg] using hcross
    have hLgSq : Integrable (fun y => (L g y) ^ (2 : ℕ)) mu := by
      simpa only [L, hLapg] using hbochner.1
    have hgSq : Integrable (fun y => (b y + L g y) ^ (2 : ℕ)) mu := by
      have hi : Integrable (fun y => (b y ^ (2 : ℕ) + 2 * (b y * L g y)) + L g y ^ (2 : ℕ)) mu :=
        (hbSq.add (hcross'.const_mul 2)).add hLgSq
      refine hi.congr (Filter.Eventually.of_forall fun y => ?_)
      change b y ^ (2 : ℕ) + 2 * (b y * L g y) + L g y ^ (2 : ℕ) = (b y + L g y) ^ (2 : ℕ)
      ring
    have hpoint (y : E) : (b y + L g y) ^ (2 : ℕ) ≤
        2 * (b y + L f y) ^ (2 : ℕ) + 2 * δ ^ (2 : ℕ) := by
      have hdiff : (L g y - L f y) ^ (2 : ℕ) ≤ δ ^ (2 : ℕ) := by
        rw [← sq_abs (L g y - L f y)]
        exact (sq_le_sq₀ (abs_nonneg _) hδ.le).mpr (hgf' y)
      nlinarith [sq_nonneg ((b y + L f y) - (L g y - L f y))]
    have hupper : (∫ y, (b y + L g y) ^ (2 : ℕ) ∂mu) ≤
        2 * (∫ y, (b y + L f y) ^ (2 : ℕ) ∂mu) + 2 * δ ^ (2 : ℕ) := by
      calc
        _ ≤ ∫ y, 2 * (b y + L f y) ^ (2 : ℕ) + 2 * δ ^ (2 : ℕ) ∂mu := by
          apply integral_mono hgSq ((hC2Int.const_mul 2).add (integrable_const _))
          exact hpoint
        _ = _ := by
          rw [integral_add (hC2Int.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
    have hδSq : 4 * δ ^ (2 : ℕ) = eps := by
      dsimp only [δ]
      nlinarith [Real.sq_sqrt heps.le]
    refine ⟨g, hg, hgc, ?_⟩
    rw [hsq g hg hgc]
    change d + (∫ y, (b y + L g y) ^ (2 : ℕ) ∂mu) < d + eps
    linarith
  /- @proof-region region.target-node.session.fb3fdd91097f3649 end -/

end Statlib.Imported

