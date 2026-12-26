import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_2160375090_46f0bbdf_127d1d36
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_38336818_89a5f57a_879d0999
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_431060879_945edc77_23d7d5bd
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ExternalNodes.Node_f023a24134fb4bc6ac36

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe



open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_segment_scalar_bound_d6fb0ceb : ∀ {d p n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (Theta : Set (HKSpace p)) (P : HKSpace p → Measure (HKSpace d))
    (hmodel : ∀ eta : HKSpace p, eta ∈ Theta → HKModelLaw (P eta))
    (phi : HKSpace p → Fin p → HKSpace d → ℝ)
    (hregular : HKRegularScore lam Theta P phi)
    (hmoments : ∀ eta : HKSpace p, eta ∈ Theta →
      HKMatrixIntegrable (P eta) (hkScoreOuter (phi eta)) ∧
      HKMatrixIntegrable (P eta) (hkScoreGram (phi eta)))
    (T : HKSample d n → HKSpace p) (hT : HKEstimatorClass Theta P T)
    (theta h a : HKSpace p)
    (hsegment : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → theta + t • h ∈ Theta)
    (henergy :
      let eta (t : ℝ) : HKSpace p := theta + t • h
      let K (t : ℝ) : Measure (HKSpace d) := P (eta t)
      let q (t : ℝ) (y : HKSpace d) : ℝ := ∑ j : Fin p, h j * phi (eta t) j y
      let dt := volume.restrict (Set.Icc (0 : ℝ) 1)
      ∃ g : ℝ → ℝ, Integrable g dt ∧
        (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ g t) ∧
        (∀ᵐ t ∂dt, hkEnergySq lam (K t) (q t) ≤ ENNReal.ofReal (g t))),
    let eta (t : ℝ) : HKSpace p := theta + t • h
    let K (t : ℝ) : Measure (HKSpace d) := P (eta t)
    let A (t : ℝ) : HKMatrix p :=
      lam • hkVariance (K t) T (eta t) + (1 - lam) • hkSensitivity (K t) T
    let I (t : ℝ) : HKMatrix p := hkInformation lam (K t) (phi (eta t))
    ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      (dotProduct (fun j : Fin p => a j) (fun j : Fin p => h j)) ^ (2 : ℕ) ≤
        dotProduct (fun j : Fin p => a j) (Matrix.mulVec (A t) (fun j : Fin p => a j)) *
          (n : ℝ) *
          dotProduct (fun j : Fin p => h j) (Matrix.mulVec (I t) (fun j : Fin p => h j)) := by
  /- @proof-region region.target-node.session.144f9f4210987e41 begin -/
  intro d p n hn lam hlam0 hlam1 Theta P hmodel phi hregular hmoments T hT theta h a hsegment henergy
  intro eta K A I
  let q (t : ℝ) (y : HKSpace d) : ℝ := ∑ j : Fin p, h j * phi (eta t) j y
  let S := Set.Icc (0 : ℝ) 1
  let U := Set.Ioo (0 : ℝ) 1
  let dt : Measure ℝ := volume.restrict S
  let du : Measure ℝ := volume.restrict U
  let Q (t : ℝ) := hkIIDLaw n (K t)
  let J : HKSample d n → HKSpace (n * d) := fun xs =>
    (EuclideanSpace.equiv (Fin (n * d)) ℝ).symm (fun k : Fin (n * d) =>
      let ij := (finProdFinEquiv (m := n) (n := d)).symm k
      xs ij.1 ij.2)
  let mu (t : ℝ) := Measure.map J (Q t)
  have htheta : theta ∈ Theta := by
    simpa using hsegment 0 (by simp)
  have hK (t : ℝ) (ht : t ∈ S) : HKModelLaw (K t) := hmodel _ (hsegment t ht)
  have hq : HKWeakPotential lam K q := (hregular.2 theta htheta h hsegment).2.1
  obtain ⟨hmu, _, xi, v, hsolves, hxi, hv⟩ :=
    hk_iid_product_curve_89a5f57a hn lam hlam0 hlam1 K hK q hq henergy
  have hmu' (t : ℝ) (ht : t ∈ S) : HKModelLaw (mu t) := hmu t ht
  have hdu : du ≤ dt := Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl
  have hdu_mem : ∀ᵐ t ∂du, t ∈ U := ae_restrict_mem measurableSet_Ioo
  have hsolution : PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.HKFiniteActionSolution lam mu xi v := by
    refine ⟨hsolves.1, hsolves.2.2, hsolves.2.1.1, ?_⟩
    filter_upwards [hsolves.2.1.2, ae_restrict_mem (μ := volume) (s := S) measurableSet_Icc] with t he ht
    have hslice : Measurable (fun x : HKSpace (n * d) => (xi t x, v t x)) :=
      hsolves.1.comp (measurable_const.prodMk measurable_id :
        Measurable (fun x : HKSpace (n * d) => ((⟨t, ht⟩ : S), x)))
    exact ⟨fun _ => hslice.fst.aestronglyMeasurable,
      fun _ => hslice.snd.aestronglyMeasurable, he.1,
      fun eps heps => he.2 (ENNReal.ofReal eps) (ENNReal.ofReal_pos.mpr heps)⟩
  have hcurve : PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.HKAC2 lam mu :=
    hk_ac2_of_finite_action_solution_46f0bbdf lam hlam0 hlam1 mu hmu' xi v hsolution
  let e := finProdFinEquiv (m := n) (n := d)
  let J₀ : HKSample d n ≃ₗ[ℝ] HKSpace (n * d) :=
    { toFun := J
      invFun := fun z i => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun k => z (e (i,k)))
      left_inv := by
        intro x
        funext i
        apply (EuclideanSpace.equiv (Fin d) ℝ).injective
        funext k
        change x (e.symm (e (i,k))).1 (e.symm (e (i,k))).2 = x i k
        rw [e.symm_apply_apply]
      right_inv := by
        intro z
        apply (EuclideanSpace.equiv (Fin (n * d)) ℝ).injective
        funext k
        change z (e (e.symm k)) = z k
        rw [e.apply_symm_apply]
      map_add' := by
        intro x y
        apply (EuclideanSpace.equiv (Fin (n * d)) ℝ).injective
        funext k
        rfl
      map_smul' := by
        intro r x
        apply (EuclideanSpace.equiv (Fin (n * d)) ℝ).injective
        funext k
        rfl }
  let E := J₀.toContinuousLinearEquiv
  have hJE (x : HKSample d n) : E x = J x := rfl
  have hEJ (x : HKSample d n) : E.symm (J x) = x := by rw [← hJE]; simp
  have hJmeas : MeasurableEmbedding J := E.toHomeomorph.measurableEmbedding
  let l : HKSpace p →L[ℝ] ℝ := (∑ j : Fin p, a j • ContinuousLinearMap.proj j).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin p => ℝ)).toContinuousLinearMap
  have hl (z : HKSpace p) : l z = ∑ j : Fin p, a j * z j := by simp [l, PiLp.continuousLinearEquiv]
  let f : HKSpace (n * d) → ℝ := fun z => l (T (E.symm z))
  have hf : LocallyLipschitz f := l.lipschitz.locallyLipschitz.comp
    (hT.1.comp E.symm.toContinuousLinearMap.lipschitz.locallyLipschitz)
  have hmean (t : ℝ) (ht : t ∈ S) : (∫ z, f z ∂mu t) = l (eta t) := by
    rw [show mu t = Measure.map J (Q t) from rfl, hJmeas.integral_map]
    simp only [f, hEJ]
    rw [l.integral_comp_comm (hT.2.1 _ (hsegment t ht)).1,
      (hT.2.1 _ (hsegment t ht)).2.1]
  have hfint (t : ℝ) (ht : t ∈ S) : Integrable f (mu t) := by
    change Integrable f (Measure.map J (Q t))
    apply hJmeas.integrable_map_iff.mpr
    change Integrable (fun x => l (T (E.symm (J x)))) (Q t)
    simpa only [hEJ] using l.integrable_comp (hT.2.1 _ (hsegment t ht)).1
  have htimebound (F : ℝ → ℝ≥0∞) (C : ℝ≥0∞) (hC : C < ∞)
      (hF : ∀ t ∈ S, F t ≤ C) : (∫⁻ t, F t ∂dt) < ∞ := by
    have hb : (∫⁻ t, F t ∂dt) ≤ ∫⁻ _, C ∂dt := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Icc] with t ht
      exact hF t ht
    exact hb.trans_lt (by rw [lintegral_const]; finiteness)
  have hf₁ : LocallyLipschitz (fun _ : HKSpace (n * d) => (1 : ℝ)) := by
    apply LipschitzWith.locallyLipschitz (K := 0)
    intro x y
    simp
  have hconstint (t : ℝ) (ht : t ∈ S) : Integrable (fun _ : HKSpace (n*d) => (1:ℝ)) (mu t) := by
    letI := (hmu' t ht).1
    exact integrable_const 1
  have hconstval : (∫⁻ t, ∫⁻ _ : HKSpace (n*d), ENNReal.ofReal (|(1:ℝ)|^2) ∂mu t ∂dt) < ∞ := by
    apply htimebound _ 1 (by simp)
    intro t ht
    letI := (hmu' t ht).1
    simp [lintegral_const]
  have hconstgrad : (∫⁻ t, ∫⁻ z : HKSpace (n*d), ENNReal.ofReal
      (‖hkGradient (fun _ : HKSpace (n*d) => (1:ℝ)) z‖^2) ∂mu t ∂dt) < ∞ := by
    apply htimebound _ 1 (by simp)
    intro t ht
    have hg (z : HKSpace (n*d)) : hkGradient (fun _ : HKSpace (n*d) => (1:ℝ)) z = 0 := by
      apply (EuclideanSpace.equiv (Fin (n*d)) ℝ).injective
      funext k
      change fderiv ℝ (fun _ : HKSpace (n*d) => (1:ℝ)) z (EuclideanSpace.single k 1) = 0
      simp
    simp [hg]
  have hdiffconst := (PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.paper_768a09fec23f4871b55eb8805e5502f9
    lam hlam0 hlam1 mu hcurve (fun t ht => (hmu' t ht).2.1) xi v hsolution
    _ hf₁ hconstint hconstval hconstgrad).2
  have hdu_le : ae du ≤ ae dt := (Measure.absolutelyContinuous_of_le hdu).ae_le
  have hxi' : ∀ᵐ t ∂du, 0 < lam → ∀ᵐ x ∂Q t, xi t (J x) = ∑ i : Fin n, q t (x i) := by
    by_cases H : 0 < lam
    · filter_upwards [(hxi H).filter_mono hdu_le] with t ht _ using ht
    · exact Filter.Eventually.of_forall (fun _ h => (H h).elim)
  have hv' : ∀ᵐ t ∂du, lam < 1 → ∀ᵐ x ∂Q t, v t (J x) = J (fun i => hkGradient (q t) (x i)) := by
    by_cases H : lam < 1
    · filter_upwards [(hv H).filter_mono hdu_le] with t ht _ using ht
    · exact Filter.Eventually.of_forall (fun _ h => (H h).elim)
  let R (t : ℝ) (x : HKSample d n) := ∑ i : Fin n, q t (x i)
  have hproj (t : ℝ) (ht : t ∈ S) (i : Fin n) : Measure.map (Function.eval i) (Q t) = K t := by
    letI := (hK t ht).1
    simp [Q, hkIIDLaw, Measure.pi_map_eval]
  have hphilip (t : ℝ) (ht : t ∈ S) (j : Fin p) : LocallyLipschitz (phi (eta t) j) :=
    (hregular.1 _ (hsegment t ht) j).1
  have hqint (t : ℝ) (ht : t ∈ S) : Integrable (q t) (K t) := by
    letI := (hK t ht).1
    apply integrable_finset_sum
    intro j _
    have hj : Integrable (fun y => (phi (eta t) j y)^2) (K t) := by
      simpa only [pow_two] using (hmoments _ (hsegment t ht)).1 j j
    apply Integrable.const_mul _
    apply (hj.add (integrable_const 1)).mono' (hphilip t ht j).continuous.measurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun y => by
      change |phi (eta t) j y| ≤ (phi (eta t) j y)^2 + 1
      rw [← sq_abs (phi (eta t) j y)]
      nlinarith [sq_nonneg (|phi (eta t) j y| - 1)])
  have hRint (t : ℝ) (ht : t ∈ S) : Integrable (R t) (Q t) := by
    apply integrable_finset_sum
    intro i _
    have hi : Integrable (q t) (Measure.map (Function.eval i) (Q t)) := by
      rw [hproj t ht i]
      exact hqint t ht
    exact hi.comp_measurable (measurable_pi_apply i)
  have hRmean (t : ℝ) (ht : t ∈ S) : (∫ x, R t x ∂Q t) = (n:ℝ) * ∫ y, q t y ∂K t := by
    have hint (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : Integrable (fun x : HKSample d n => q t (x i)) (Q t) := by
      have hi : Integrable (q t) (Measure.map (Function.eval i) (Q t)) := by
        rw [hproj t ht i]
        exact hqint t ht
      exact hi.comp_measurable (measurable_pi_apply i)
    change (∫ x, (∑ i : Fin n, q t (x i)) ∂Q t) = _
    rw [integral_finset_sum Finset.univ hint]
    have hh (i : Fin n) : (∫ x, q t (x i) ∂Q t) = ∫ y, q t y ∂K t := by
      have hi : AEStronglyMeasurable (q t) (Measure.map (Function.eval i) (Q t)) := by
        rw [hproj t ht i]
        exact (hqint t ht).aestronglyMeasurable
      rw [← integral_map (measurable_pi_apply i).aemeasurable hi, hproj t ht i]
    simp [hh, nsmul_eq_mul]
  have hcenter : ∀ᵐ t ∂du, 0 < lam → (∫ y, q t y ∂K t) = 0 := by
    filter_upwards [hdu_mem, hdiffconst, hxi'] with t ht hd hx H
    have htS : t ∈ S := Set.Ioo_subset_Icc_self ht
    have hd' := hd.2.2
    have hmass (s : ℝ) (hs : s ∈ S) : (∫ _ : HKSpace (n*d), (1:ℝ) ∂mu s) = 1 := by
      letI := (hmu' s hs).1
      simp
    have hzero := ((hasDerivAt_const t (1:ℝ)).hasDerivWithinAt.congr hmass (hmass t htS))
    have heq := (hd'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).unique
      (hzero.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    have heq' : (∫ z, lam * xi t z ∂mu t) = 0 := by simpa using heq
    rw [show mu t = Measure.map J (Q t) from rfl, hJmeas.integral_map,
      integral_congr_ae ((hx H).mono (fun x hx' => congrArg (lam * ·) hx')),
      integral_const_mul, hRmean t htS] at heq'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp heq').resolve_left H.ne')).resolve_left (by exact_mod_cast hn.ne')
  let qa (M : HKMatrix p) : ℝ := dotProduct (fun j => a j) (M.mulVec (fun j => a j))
  have hqa (M : HKMatrix p) : qa M = ∑ j : Fin p, ∑ k : Fin p, (a j * a k) * M j k := by
    unfold qa Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hquad (nu : Measure (HKSample d n)) (M : HKSample d n → HKMatrix p)
      (hm : HKMatrixIntegrable nu M) : Integrable (fun x => qa (M x)) nu ∧
      (∫ x, qa (M x) ∂nu) = qa (hkMatrixMean nu M) := by
    have hh (j k : Fin p) : Integrable (fun x => (a j * a k) * M x j k) nu :=
      (hm j k).const_mul (a j * a k)
    have hh' (j : Fin p) : Integrable (fun x => ∑ k : Fin p, (a j * a k) * M x j k) nu :=
      integrable_finset_sum _ (fun k _ => hh j k)
    simp only [hqa]
    refine ⟨integrable_finset_sum _ (fun j _ => hh' j), ?_⟩
    rw [integral_finset_sum _ (fun j _ => hh' j)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finset_sum _ (fun k _ => hh j k)]
    simp only [integral_const_mul, hkMatrixMean]
  let W (t : ℝ) (x : HKSample d n) : ℝ := l (T x - eta t)
  have hvar_point (t : ℝ) (x : HKSample d n) : qa (hkVarianceIntegrand T (eta t) x) = (W t x)^2 := by
    rw [hqa, show W t x = ∑ j : Fin p, a j * (T x - eta t) j from hl _]
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    change a j * a k * ((T x - eta t) j * (T x - eta t) k) = _
    ring
  have hvarsq (t : ℝ) (ht : t ∈ S) : Integrable (fun x => (W t x)^2) (Q t) ∧
      (∫ x, (W t x)^2 ∂Q t) = qa (hkVariance (K t) T (eta t)) := by
    simpa only [hvar_point] using hquad (Q t) (hkVarianceIntegrand T (eta t))
      (hT.2.1 _ (hsegment t ht)).2.2.1
  have hrad {m : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      [FiniteDimensional ℝ Y] (g : HKSpace m → Y) (hg : LocallyLipschitz g) :
      ∀ᵐ z : HKSpace m ∂volume, DifferentiableAt ℝ g z := by
    have hm (b : ℕ) : ∀ᵐ z : HKSpace m ∂volume, z ∈ Metric.ball (0 : HKSpace m) (b : ℝ) → DifferentiableAt ℝ g z := by
      obtain ⟨c, hc⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (ProperSpace.isCompact_closedBall (0 : HKSpace m) (b : ℝ))
      refine (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp ?_
      filter_upwards [(hc.mono Metric.ball_subset_closedBall).ae_differentiableWithinAt
        (μ := volume) Metric.isOpen_ball.measurableSet,
        ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with z hz hb
      exact hz.differentiableAt (Metric.isOpen_ball.mem_nhds hb)
    filter_upwards [ae_all_iff.mpr hm] with z hz
    obtain ⟨b, hb⟩ := exists_nat_gt (dist z 0)
    exact hz b (Metric.mem_ball.mpr hb)
  have hdiffT (t : ℝ) (ht : t ∈ S) : ∀ᵐ x ∂Q t, DifferentiableAt ℝ T x := by
    have he := hrad (fun z => T (E.symm z))
      (hT.1.comp E.symm.toContinuousLinearMap.lipschitz.locallyLipschitz)
    have he' := he.filter_mono (hmu' t ht).2.1.ae_le
    have he'' := hJmeas.ae_map_iff.mp he'
    filter_upwards [he''] with x hx
    have hd := hx.hasFDerivAt.comp x E.hasFDerivAt
    have hcomp : (fun z => T (E.symm z)) ∘ J = T := by
      funext y
      exact congrArg T (hEJ y)
    rw [hcomp] at hd
    exact hd.differentiableAt
  have hfd (x : HKSample d n) (hx : DifferentiableAt ℝ T x) (w : HKSpace (n*d)) :
      fderiv ℝ f (J x) w = l (fderiv ℝ T x (E.symm w)) := by
    have hd := hx.hasFDerivAt
    rw [← hEJ x] at hd
    have hd' := hd.comp (J x) E.symm.hasFDerivAt
    have hd'' := l.hasFDerivAt.comp (J x) hd'
    have hd''' := congrArg (fun L : HKSpace (n*d) →L[ℝ] ℝ => L w) hd''.fderiv
    simpa only [hEJ, ContinuousLinearMap.comp_apply] using hd'''
  let L (x : HKSample d n) (i : Fin n) := (hkEstimatorJacobian T x i).transpose.mulVec (fun j : Fin p => a j)
  let B (i : Fin n) (k : Fin d) : HKSample d n := fun j => if j = i then EuclideanSpace.single k 1 else 0
  have hJcoord (x : HKSample d n) (i : Fin n) (k : Fin d) : J x (e (i,k)) = x i k := by
    change x (e.symm (e (i,k))).1 (e.symm (e (i,k))).2 = _
    rw [e.symm_apply_apply]
  have hB (i : Fin n) (k : Fin d) : E.symm (EuclideanSpace.single (e (i,k)) 1) = B i k := by
    funext j
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    funext r
    change (EuclideanSpace.single (e (i,k)) 1) (e (j,r)) = (B i k j) r
    by_cases hij : j = i
    · subst j
      simp [B, EuclideanSpace.single_apply, e.injective.eq_iff]
    · have hne : e (j,r) ≠ e (i,k) := fun he => hij (congrArg Prod.fst (e.injective he))
      simp [B, EuclideanSpace.single_apply, hne, hij]
  have hgradcoord (x : HKSample d n) (hx : DifferentiableAt ℝ T x) (i : Fin n) (k : Fin d) :
      hkGradient f (J x) (e (i,k)) = L x i k := by
    change fderiv ℝ f (J x) (EuclideanSpace.single (e (i,k)) 1) = _
    rw [hfd x hx, hB, hl]
    simp only [L, Matrix.mulVec, Matrix.transpose_apply, dotProduct, hkEstimatorJacobian]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hsen_point (x : HKSample d n) : qa (hkSensitivityIntegrand T x) =
      ∑ i : Fin n, ∑ k : Fin d, (L x i k)^2 := by
    have hh (M : Matrix (Fin p) (Fin d) ℝ) : qa (M * M.transpose) =
        ∑ k : Fin d, (M.transpose.mulVec (fun j : Fin p => a j) k)^2 := by
      dsimp only [qa]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct, pow_two]
    simp only [hkSensitivityIntegrand, qa, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl (fun i _ => hh (hkEstimatorJacobian T x i))
  have hgradnorm (x : HKSample d n) (hx : DifferentiableAt ℝ T x) :
      ‖hkGradient f (J x)‖^2 = qa (hkSensitivityIntegrand T x) := by
    rw [EuclideanSpace.norm_sq_eq, hsen_point, ← e.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by
      rw [hgradcoord x hx i k, Real.norm_eq_abs, sq_abs]))
  have hcontqa : Continuous qa := by
    rw [show qa = (fun M : HKMatrix p => ∑ j : Fin p, ∑ k : Fin p, (a j * a k) * M j k) from funext hqa]
    fun_prop
  have hconteta : Continuous eta := continuous_const.add (continuous_id.smul continuous_const)
  have hbound {F : ℝ → ℝ} (hc : ContinuousOn F S) : ∃ C : ℝ, ∀ t ∈ S, F t ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
    exact ⟨C, fun t ht => hC ⟨t, ht, rfl⟩⟩
  have hvalbound (t : ℝ) (ht : t ∈ S) : (∫⁻ z, ENNReal.ofReal (|f z|^2) ∂mu t) ≤
      ENNReal.ofReal (2 * qa (hkVariance (K t) T (eta t)) + 2 * (l (eta t))^2) := by
    letI := (hK t ht).1
    letI : IsProbabilityMeasure (Q t) := by
      dsimp only [Q, hkIIDLaw]
      infer_instance
    rw [show mu t = Measure.map J (Q t) from rfl, hJmeas.lintegral_map]
    have hI := hvarsq t ht
    have hA : Integrable (fun x => 2 * (W t x)^2) (Q t) := hI.1.const_mul 2
    have hB : Integrable (fun _ : HKSample d n => 2 * (l (eta t))^2) (Q t) := integrable_const _
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (2 * (W t x)^2 + 2 * (l (eta t))^2) ∂Q t := by
        apply lintegral_mono
        intro x
        apply ENNReal.ofReal_le_ofReal
        have hw : W t x = l (T x) - l (eta t) := l.map_sub _ _
        simp only [sq_abs, f, hEJ, hw]
        nlinarith [sq_nonneg (l (T x) - 2 * l (eta t))]
      _ = _ := by
        have he := ofReal_integral_eq_lintegral_ofReal (hA.add hB)
          (Filter.Eventually.of_forall (fun x => by change 0 ≤ 2 * (W t x)^2 + 2 * (l (eta t))^2; positivity))
        have hadd : (∫ x, ((fun x : HKSample d n => 2 * (W t x)^2) + (fun _ : HKSample d n => 2 * (l (eta t))^2) : HKSample d n → ℝ) x ∂Q t) =
            (∫ x, 2 * (W t x)^2 ∂Q t) + ∫ _ : HKSample d n, 2 * (l (eta t))^2 ∂Q t := integral_add hA hB
        rw [hadd, integral_const_mul, hI.2] at he
        simpa using he.symm
  have hfsq : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (|f z|^2) ∂mu t ∂dt) < ∞ := by
    have hcV : ContinuousOn (fun t => qa (hkVariance (K t) T (eta t))) S :=
      hcontqa.continuousOn.comp (hT.2.2.1.comp hconteta.continuousOn hsegment) (fun _ _ => Set.mem_univ _)
    have hcl : Continuous (fun t => l (eta t)) := l.continuous.comp hconteta
    obtain ⟨C, hC⟩ := hbound ((continuous_const.continuousOn.mul hcV).add
      (continuous_const.mul (hcl.pow 2)).continuousOn :
      ContinuousOn (fun t => 2 * qa (hkVariance (K t) T (eta t)) + 2 * (l (eta t))^2) S)
    exact htimebound _ (ENNReal.ofReal C) (by simp) (fun t ht =>
      (hvalbound t ht).trans (ENNReal.ofReal_le_ofReal (hC t ht)))
  have hgradslice (t : ℝ) (ht : t ∈ S) :
      (∫⁻ z, ENNReal.ofReal (‖hkGradient f z‖^2) ∂mu t) = ENNReal.ofReal (qa (hkSensitivity (K t) T)) := by
    rw [show mu t = Measure.map J (Q t) from rfl, hJmeas.lintegral_map]
    have hh := hquad (Q t) (hkSensitivityIntegrand T) (hT.2.1 _ (hsegment t ht)).2.2.2
    calc
      _ = ∫⁻ x, ENNReal.ofReal (qa (hkSensitivityIntegrand T x)) ∂Q t :=
        lintegral_congr_ae ((hdiffT t ht).mono (fun x hx => congrArg ENNReal.ofReal (hgradnorm x hx)))
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hh.1 (Filter.Eventually.of_forall (fun x => by
          change 0 ≤ qa (hkSensitivityIntegrand T x)
          rw [hsen_point]
          positivity)), hh.2]
        rfl
  have hgsq : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (‖hkGradient f z‖^2) ∂mu t ∂dt) < ∞ := by
    have hc : ContinuousOn (fun t => qa (hkSensitivity (K t) T)) S :=
      hcontqa.continuousOn.comp (hT.2.2.2.comp hconteta.continuousOn hsegment) (fun _ _ => Set.mem_univ _)
    obtain ⟨C, hC⟩ := hbound hc
    exact htimebound _ (ENNReal.ofReal C) (by simp) (fun t ht =>
      (hgradslice t ht).le.trans (ENNReal.ofReal_le_ofReal (hC t ht)))
  have hdifff := (PaperProofTasks.job_paper_768a09fec23f4871b55eb8805e5502f9.Statlib.Imported.paper_768a09fec23f4871b55eb8805e5502f9
    lam hlam0 hlam1 mu hcurve (fun t ht => (hmu' t ht).2.1) xi v hsolution
    f hf hfint hfsq hgsq).2
  let G (t : ℝ) (y : HKSpace d) := (hkScoreJacobian (phi (eta t)) y).transpose.mulVec (fun j : Fin p => h j)
  have hscoregrad (t : ℝ) (ht : t ∈ S) : ∀ᵐ y ∂K t, ∀ k : Fin d, hkGradient (q t) y k = G t y k := by
    have he (j : Fin p) := (hrad (phi (eta t) j) (hphilip t ht j)).filter_mono (hK t ht).2.1.ae_le
    filter_upwards [ae_all_iff.mpr he] with y hy
    have hd : HasFDerivAt (q t) (∑ j : Fin p, h j • fderiv ℝ (phi (eta t) j) y) y :=
      HasFDerivAt.fun_sum (fun j _ => (hy j).hasFDerivAt.const_mul (h j))
    intro k
    change fderiv ℝ (q t) y (EuclideanSpace.single k 1) = _
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      G, Matrix.mulVec, dotProduct, Matrix.transpose_apply, hkScoreJacobian]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hscoreQ (t : ℝ) (ht : t ∈ S) : ∀ᵐ x ∂Q t, ∀ (i : Fin n) (k : Fin d),
      hkGradient (q t) (x i) k = G t (x i) k := by
    apply ae_all_iff.mpr
    intro i
    have he : ∀ᵐ y ∂Measure.map (Function.eval i) (Q t), ∀ k : Fin d,
        hkGradient (q t) y k = G t y k := by
      rw [hproj t ht i]
      exact hscoregrad t ht
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable he
  have hfd_sum (x : HKSample d n) (hx : DifferentiableAt ℝ T x) (w : HKSpace (n*d)) :
      fderiv ℝ f (J x) w = ∑ i : Fin n, ∑ k : Fin d, L x i k * w (e (i,k)) := by
    have hrepr : (∑ j : Fin (n*d), w j • EuclideanSpace.single j 1) = w := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin (n*d)) ℝ).sum_repr w
    calc
      _ = ∑ j : Fin (n*d), w j * hkGradient f (J x) j := by
        conv_lhs => rw [← hrepr]
        simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
        rfl
      _ = _ := by
        rw [← e.sum_comp, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => by
          rw [hgradcoord x hx, mul_comm]))
  change ∀ᵐ t ∂du, _
  filter_upwards [hdu_mem, hdifff, hxi', hv', hcenter] with t ht hd hx hv_t hc
  have htS : t ∈ S := Set.Ioo_subset_Icc_self ht
  have hd' := hd.2.2
  have hlinear (s : ℝ) (hs : s ∈ S) : (∫ z, f z ∂mu s) = l theta + s * l h := by
    rw [hmean s hs]
    change l (theta + s • h) = _
    rw [l.map_add, l.map_smul, smul_eq_mul]
  have hderiv : HasDerivAt (fun s : ℝ => l theta + s * l h) (l h) t := by
    simpa only [one_mul] using ((hasDerivAt_id t).mul_const (l h)).const_add (l theta)
  have heq := (hd'.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).unique
    ((hderiv.hasDerivWithinAt.congr hlinear (hlinear t htS)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have heq' : (∫ z, (1 - lam) * fderiv ℝ f z (v t z) ∂mu t) + (∫ z, lam * f z * xi t z ∂mu t) = l h := heq
  have htransport : (∫ z, (1 - lam) * fderiv ℝ f z (v t z) ∂mu t) =
      (1 - lam) * (∫ x, (∑ i : Fin n, dotProduct (L x i) (G t (x i))) ∂Q t) := by
    by_cases hlam : lam < 1
    · rw [show mu t = Measure.map J (Q t) from rfl, hJmeas.integral_map, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hv_t hlam, hdiffT t htS, hscoreQ t htS] with x hvx hdx hsx
      congr 1
      rw [hvx, hfd_sum x hdx]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ =>
        congrArg (L x i k * ·) ((hJcoord (fun i => hkGradient (q t) (x i)) i k).trans (hsx i k))))
    · have hz : 1 - lam = 0 := by linarith
      simp [hz]
  have hsource : (∫ z, lam * f z * xi t z ∂mu t) = lam * (∫ x, W t x * R t x ∂Q t) := by
    by_cases hlam : 0 < lam
    · have hsrcint : Integrable (fun x => lam * f (J x) * xi t (J x)) (Q t) := by
        have hi := hd.2.1
        change Integrable (fun z => lam * f z * xi t z) (Measure.map J (Q t)) at hi
        exact hJmeas.integrable_map_iff.mp hi
      have hprodint : Integrable (fun x => l (T x) * R t x) (Q t) := by
        refine (hsrcint.div_const lam).congr ?_
        filter_upwards [hx hlam] with x hxx
        change xi t (J x) = R t x at hxx
        simp only [f, hEJ, hxx]
        field_simp
      have hcentint := (hRint t htS).const_mul (l (eta t))
      have hw (x : HKSample d n) : W t x * R t x = l (T x) * R t x - l (eta t) * R t x := by
        change l (T x - eta t) * R t x = _
        rw [l.map_sub, sub_mul]
      have hwint : (∫ x, W t x * R t x ∂Q t) = ∫ x, l (T x) * R t x ∂Q t := by
        simp only [hw, integral_sub hprodint hcentint, integral_const_mul, hRmean t htS, hc hlam, mul_zero, sub_zero]
      rw [show mu t = Measure.map J (Q t) from rfl, hJmeas.integral_map, hwint, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hx hlam] with x hxx
      change xi t (J x) = R t x at hxx
      simp only [f, hEJ, hxx, mul_assoc]
    · have hz : lam = 0 := by linarith
      simp [hz]
  rw [htransport, hsource, add_comm] at heq'
  have hpair := hk_iid_weighted_pairing_945edc77 hn lam hlam0 hlam1 (K t) (hK t htS).1
    T (eta t) (phi (eta t)) a h hT.1 (hphilip t htS)
    (hT.2.1 _ (hsegment t htS)).2.2.1 (hT.2.1 _ (hsegment t htS)).2.2.2
    (hmoments _ (hsegment t htS)).1 (hmoments _ (hsegment t htS)).2 hc
  have hW (x : HKSample d n) : W t x = ∑ j : Fin p, a j * (T x - eta t) j := hl _
  have hWfun : (fun x => ∑ j : Fin p, a j * (T x - eta t) j) = W t := (funext hW).symm
  have hp : (lam * (∫ x, W t x * R t x ∂Q t) +
    (1 - lam) * (∫ x, (∑ i : Fin n, dotProduct (L x i) (G t (x i))) ∂Q t))^2 ≤
      qa (A t) * (n : ℝ) * dotProduct (fun j : Fin p => h j) ((I t).mulVec (fun j : Fin p => h j)) := by
    simpa only [hW] using hpair
  rw [heq', hl] at hp
  exact hp
  /- @proof-region region.target-node.session.144f9f4210987e41 end -/

end

end Statlib.Imported

