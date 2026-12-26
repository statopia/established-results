import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ExternalNodes.Node_f023a24134fb4bc6ac36
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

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

theorem Theorem_3_13 {d p n : ℕ} (hp : 1 ≤ p) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (Theta : Set (HKSpace p)) (hopen : IsOpen Theta)
    (P : HKSpace p → Measure (HKSpace d))
    (hmodel : ∀ eta : HKSpace p, eta ∈ Theta → HKModelLaw (P eta))
    (phi : HKSpace p → Fin p → HKSpace d → ℝ)
    (hregular : HKRegularScore lam Theta P phi)
    (hcenter : lam = 0 → ∀ eta : HKSpace p, eta ∈ Theta →
      ∀ j : Fin p, (∫ x, phi eta j x ∂(P eta)) = 0)
    (hmoments : ∀ eta : HKSpace p, eta ∈ Theta →
      HKMatrixIntegrable (P eta) (hkScoreOuter (phi eta)) ∧
      HKMatrixIntegrable (P eta) (hkScoreGram (phi eta)))
    (hvalue_cont : ContinuousOn (fun eta : HKSpace p => hkScoreValueMoment (P eta) (phi eta)) Theta)
    (hgradient_cont : ContinuousOn (fun eta : HKSpace p => hkScoreGradientMoment (P eta) (phi eta)) Theta)
    (T : HKSample d n → HKSpace p) (hT : HKEstimatorClass Theta P T)
    (theta : HKSpace p) (htheta : theta ∈ Theta)
    (hinv : IsUnit (hkInformation lam (P theta) (phi theta))) :
    let var := hkVariance (P theta) T theta
    let sen := hkSensitivity (P theta) T
    let I := hkInformation lam (P theta) (phi theta)
    let V := hkV lam (P theta) (phi theta)
    let S := hkS lam (P theta) (phi theta)
    let c : ℝ := 1 / (n : ℝ)
    HKLoewnerLE (c • I⁻¹) (lam • var + (1 - lam) • sen) ∧
      (0 < lam → lam < 1 →
        (HKLoewnerLE var (c • V) → HKLoewnerLE (c • S) sen) ∧
        (HKLoewnerLE sen (c • S) → HKLoewnerLE (c • V) var))
:= by
  /- @proof-region region.root.9b3657aa9ee2 begin -/
  classical
  dsimp only
  let A := hkScoreValueMoment (P theta) (phi theta)
  let B := hkScoreGradientMoment (P theta) (phi theta)
  let I := hkInformation lam (P theta) (phi theta)
  let V := hkV lam (P theta) (phi theta)
  let S := hkS lam (P theta) (phi theta)
  let var := hkVariance (P theta) T theta
  let sen := hkSensitivity (P theta) T
  let c : ℝ := 1 / (n : ℝ)
  change HKLoewnerLE (c • I⁻¹) (lam • var + (1 - lam) • sen) ∧
    (0 < lam → lam < 1 → (HKLoewnerLE var (c • V) → HKLoewnerLE (c • S) sen) ∧
      (HKLoewnerLE sen (c • S) → HKLoewnerLE (c • V) var))
  have hmul : I * I⁻¹ = 1 :=
    Matrix.mul_nonsing_inv I ((Matrix.isUnit_iff_isUnit_det I).mp hinv)
  have hVS : lam • V + (1 - lam) • S = I⁻¹ := by
    calc
      _ = I⁻¹ * (lam • A + (1 - lam) • B) * I⁻¹ := by
        change lam • (I⁻¹ * A * I⁻¹) + (1 - lam) • (I⁻¹ * B * I⁻¹) = _
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul]
      _ = I⁻¹ := by change I⁻¹ * I * I⁻¹ = _; rw [mul_assoc, hmul, mul_one]
  let M : HKMatrix p := lam • var + (1 - lam) • sen
  have hmeanPSD {X : Type} [MeasurableSpace X] (mu : Measure X) (F : X → HKMatrix p)
      (hi : HKMatrixIntegrable mu F) (hs : ∀ x, (F x).PosSemidef) :
      (hkMatrixMean mu F).PosSemidef := by
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · change (hkMatrixMean mu F).conjTranspose = hkMatrixMean mu F
      ext i j
      change (∫ x, F x j i ∂mu) = ∫ x, F x i j ∂mu
      congr 1
      funext x
      exact congrFun (congrFun (show (F x).conjTranspose = F x from (hs x).isHermitian) i) j
    · intro v
      have hrow (i : Fin p) : Integrable (fun x => ∑ j : Fin p, F x i j * v j) mu :=
        integrable_finset_sum _ (fun j _ => (hi i j).mul_const (v j))
      have he : (∫ x, ∑ i : Fin p, v i * (∑ j : Fin p, F x i j * v j) ∂mu) =
          star v ⬝ᵥ (hkMatrixMean mu F).mulVec v := by
        rw [integral_finset_sum _ (fun i _ => (hrow i).const_mul (v i))]
        unfold dotProduct Matrix.mulVec
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul, integral_finset_sum _ (fun j _ => (hi i j).mul_const (v j))]
        change v i * _ = v i * _
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact integral_mul_const (v j) _
      rw [← he]
      exact integral_nonneg (fun x => (hs x).dotProduct_mulVec_nonneg v)
  have hGram {m : ℕ} (D : Matrix (Fin p) (Fin m) ℝ) : (D * D.transpose).PosSemidef := by
    have he : D.conjTranspose = D.transpose := by ext i j; rfl
    rw [← he]
    exact Matrix.posSemidef_self_mul_conjTranspose D
  have hRank (u : Fin p → ℝ) : Matrix.PosSemidef (fun i j => u i * u j) := by
    let D : Matrix (Fin p) (Fin 1) ℝ := fun i _ => u i
    have he : D * D.transpose = ((fun i j => u i * u j) : HKMatrix p) := by
      ext i j
      simp [Matrix.mul_apply, D]
    rw [← he]
    exact hGram D
  have hIp : I.PosSemidef := by
    have hA : A.PosSemidef := hmeanPSD _ _ (hmoments theta htheta).1
      (fun x => hRank (fun j => phi theta j x))
    have hB : B.PosSemidef := hmeanPSD _ _ (hmoments theta htheta).2
      (fun x => hGram (hkScoreJacobian (phi theta) x))
    exact (hA.smul hlam0).add (hB.smul (sub_nonneg.mpr hlam1))
  have hMp : M.PosSemidef := by
    have hv : var.PosSemidef := hmeanPSD _ _ (hT.2.1 theta htheta).2.2.1
      (fun x => hRank (fun j => (T x - theta) j))
    have hs : sen.PosSemidef := hmeanPSD _ _ (hT.2.1 theta htheta).2.2.2 (by
      intro x
      change (∑ i : Fin n, hkEstimatorJacobian T x i * (hkEstimatorJacobian T x i).transpose).PosSemidef
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simpa using (Matrix.PosSemidef.zero (n := Fin p) (R := ℝ))
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        exact (hGram _).add ih)
    exact (hv.smul hlam0).add (hs.smul (sub_nonneg.mpr hlam1))
  have hbilinear (a b : HKSpace p) :
      ((fun j => a j) ⬝ᵥ (fun j => b j)) ^ 2 ≤
        ((fun j => a j) ⬝ᵥ M.mulVec (fun j => a j)) * (n : ℝ) *
          ((fun j => b j) ⬝ᵥ I.mulVec (fun j => b j)) := by
    obtain ⟨r, hr, hrball⟩ := Metric.isOpen_iff.mp hopen theta htheta
    let e : ℝ := r / (‖b‖ + 1)
    have he : 0 < e := div_pos hr (by positivity)
    let h : HKSpace p := e • b
    let eta (t : ℝ) : HKSpace p := theta + t • h
    let K (t : ℝ) := P (eta t)
    let q (t : ℝ) (x : HKSpace d) : ℝ := ∑ j : Fin p, h j * phi (eta t) j x
    let U := Set.Icc (0 : ℝ) 1
    have hseg (t : ℝ) (ht : t ∈ U) : eta t ∈ Theta := by
      apply hrball
      have ht' : 0 ≤ t ∧ t ≤ 1 := ht
      rw [Metric.mem_ball, dist_eq_norm]
      change ‖theta + t • h - theta‖ < r
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1]
      have hb : ‖h‖ = e * ‖b‖ := by
        dsimp [h]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg he.le]
      rw [hb]
      calc
        t * (e * ‖b‖) ≤ 1 * (e * ‖b‖) := mul_le_mul_of_nonneg_right ht'.2 (by positivity)
        _ < r := by
          rw [one_mul]
          have heq : e * (‖b‖ + 1) = r := by dsimp [e]; field_simp
          linarith
    have heta : Continuous eta := by dsimp [eta]; fun_prop
    have hen : ∃ g : ℝ → ℝ, Integrable g (volume.restrict U) ∧
        (∀ t ∈ U, 0 ≤ g t) ∧
        ∀ᵐ t ∂(volume.restrict U), hkEnergySq lam (K t) (q t) ≤ ENNReal.ofReal (g t) := by
      let v : Fin p → ℝ := fun j => h j
      let quad (D : HKMatrix p) : ℝ := v ⬝ᵥ D.mulVec v
      let C (t : ℝ) := hkScoreValueMoment (K t) (phi (eta t))
      let D (t : ℝ) := hkScoreGradientMoment (K t) (phi (eta t))
      let E (t : ℝ) := lam * quad (C t) + (1 - lam) * quad (D t)
      have hC : ContinuousOn C U := hvalue_cont.comp heta.continuousOn hseg
      have hD : ContinuousOn D U := hgradient_cont.comp heta.continuousOn hseg
      have hE : ContinuousOn E U := by unfold E quad dotProduct Matrix.mulVec; fun_prop
      have hEpos (t : ℝ) (ht : t ∈ U) : 0 ≤ E t := by
        have hCp : (C t).PosSemidef := hmeanPSD _ _ (hmoments _ (hseg t ht)).1
          (fun x => hRank (fun j => phi (eta t) j x))
        have hDp : (D t).PosSemidef := hmeanPSD _ _ (hmoments _ (hseg t ht)).2
          (fun x => hGram (hkScoreJacobian (phi (eta t)) x))
        exact add_nonneg (mul_nonneg hlam0 (hCp.dotProduct_mulVec_nonneg v))
          (mul_nonneg (sub_nonneg.mpr hlam1) (hDp.dotProduct_mulVec_nonneg v))
      refine ⟨E, (hE.locallyIntegrableOn measurableSet_Icc).integrableOn_isCompact isCompact_Icc,
        hEpos, ?_⟩
      filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Icc] with t ht
      let F := phi (eta t)
      have hm := hmoments (eta t) (hseg t ht)
      have hmean (N : HKSpace d → HKMatrix p) (hN : HKMatrixIntegrable (K t) N) :
          Integrable (fun x => quad (N x)) (K t) ∧
          (∫ x, quad (N x) ∂(K t)) = quad (hkMatrixMean (K t) N) := by
        have hrow (i : Fin p) : Integrable (fun x => ∑ j : Fin p, N x i j * v j) (K t) :=
          integrable_finset_sum _ (fun j _ => (hN i j).mul_const (v j))
        refine ⟨integrable_finset_sum _ (fun i _ => (hrow i).const_mul (v i)), ?_⟩
        change (∫ x, ∑ i : Fin p, v i * (∑ j : Fin p, N x i j * v j) ∂(K t)) =
          ∑ i : Fin p, v i * (∑ j : Fin p, hkMatrixMean (K t) N i j * v j)
        rw [integral_finset_sum _ (fun i _ => (hrow i).const_mul (v i))]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul, integral_finset_sum _ (fun j _ => (hN i j).mul_const (v j))]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        exact integral_mul_const (v j) _
      have hout (x : HKSpace d) : quad (hkScoreOuter F x) = q t x ^ 2 := by
        change (∑ i : Fin p, v i * (∑ j : Fin p, F i x * F j x * v j)) =
          (∑ j : Fin p, v j * F j x) ^ 2
        rw [pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hdiff (j : Fin p) : ∀ᵐ x : HKSpace d ∂volume, DifferentiableAt ℝ (F j) x := by
        have hloc : LocallyLipschitz (F j) := (hregular.1 _ (hseg t ht) j).1
        have hball (m : ℕ) : ∀ᵐ x : HKSpace d ∂volume,
            x ∈ Metric.ball 0 (m : ℝ) → DifferentiableAt ℝ (F j) x := by
          let s : Set (HKSpace d) := Metric.closedBall 0 (m : ℝ)
          obtain ⟨L, hL⟩ := hloc.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
            (ProperSpace.isCompact_closedBall (0 : HKSpace d) (m : ℝ))
          have hh : ∀ᵐ x ∂(volume.restrict s), DifferentiableWithinAt ℝ (F j) s x :=
            hL.ae_differentiableWithinAt measurableSet_closedBall
          filter_upwards [(ae_restrict_iff' measurableSet_closedBall).mp hh] with x hx
          intro hb
          apply (hx (Metric.ball_subset_closedBall hb)).differentiableAt
          exact Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hb) Metric.ball_subset_closedBall
        filter_upwards [ae_all_iff.mpr hball] with x hx
        obtain ⟨m, hm⟩ := exists_nat_gt (dist x (0 : HKSpace d))
        exact hx m (Metric.mem_ball.mpr hm)
      have hdiff' : ∀ᵐ x ∂(K t), ∀ j : Fin p, DifferentiableAt ℝ (F j) x :=
        (ae_all_iff.mpr hdiff).filter_mono (hmodel (eta t) (hseg t ht)).2.1.ae_le
      have hgrad : ∀ᵐ x ∂(K t), quad (hkScoreGram F x) = ‖hkGradient (q t) x‖ ^ 2 := by
        filter_upwards [hdiff'] with x hx
        have hd : fderiv ℝ (q t) x = ∑ j : Fin p, v j • fderiv ℝ (F j) x := by
          exact (HasFDerivAt.fun_sum (fun j _ => (hx j).hasFDerivAt.const_mul (v j))).fderiv
        have hk (k : Fin d) : (hkScoreJacobian F x).transpose.mulVec v k = hkGradient (q t) x k := by
          change (∑ j : Fin p, fderiv ℝ (F j) x (EuclideanSpace.single k 1) * v j) =
            fderiv ℝ (q t) x (EuclideanSpace.single k 1)
          rw [hd, ContinuousLinearMap.sum_apply]
          apply Finset.sum_congr rfl
          intro j _
          change _ = v j * fderiv ℝ (F j) x (EuclideanSpace.single k 1)
          exact mul_comm _ _
        unfold quad hkScoreGram
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, hk, Real.norm_eq_abs, sq_abs]
        simp only [pow_two]
      let H (x : HKSpace d) := lam * quad (hkScoreOuter F x) + (1 - lam) * quad (hkScoreGram F x)
      have hval := hmean (hkScoreOuter F) hm.1
      have hder := hmean (hkScoreGram F) hm.2
      have hH : Integrable H (K t) := (hval.1.const_mul _).add (hder.1.const_mul _)
      have hHpos : 0 ≤ᶠ[ae (K t)] H := by
        filter_upwards [] with x
        exact add_nonneg (mul_nonneg hlam0 ((hRank (fun j => F j x)).dotProduct_mulVec_nonneg v))
          (mul_nonneg (sub_nonneg.mpr hlam1) ((hGram (hkScoreJacobian F x)).dotProduct_mulVec_nonneg v))
      have hHint : (∫ x, H x ∂(K t)) = E t := by
        unfold H E
        rw [integral_add (hval.1.const_mul _) (hder.1.const_mul _),
          integral_const_mul, integral_const_mul, hval.2, hder.2]
        rfl
      unfold hkEnergySq
      rw [← hHint, ofReal_integral_eq_lintegral_ofReal hH hHpos]
      apply le_of_eq
      apply lintegral_congr_ae
      filter_upwards [hgrad] with x hx
      change ENNReal.ofReal (lam * q t x ^ 2 + (1 - lam) * ‖hkGradient (q t) x‖ ^ 2) = ENNReal.ofReal (H x)
      rw [← hout x, ← hx]
    have hae := hk_segment_scalar_bound_d6fb0ceb hn lam hlam0 hlam1 Theta P hmodel phi
      hregular hmoments T hT theta h a hseg hen
    let Mt (t : ℝ) := lam • hkVariance (K t) T (eta t) + (1 - lam) • hkSensitivity (K t) T
    let It (t : ℝ) := hkInformation lam (K t) (phi (eta t))
    let g (t : ℝ) : ℝ := ((fun j => a j) ⬝ᵥ (Mt t).mulVec (fun j => a j)) * (n : ℝ) *
      ((fun j => h j) ⬝ᵥ (It t).mulVec (fun j => h j))
    let k : ℝ := ((fun j => a j) ⬝ᵥ (fun j => h j)) ^ 2
    change ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), k ≤ g t at hae
    have hMt : ContinuousOn Mt U := (continuousOn_const.smul (hT.2.2.1.comp heta.continuousOn hseg)).add
      (continuousOn_const.smul (hT.2.2.2.comp heta.continuousOn hseg))
    have hIt : ContinuousOn It U := (continuousOn_const.smul (hvalue_cont.comp heta.continuousOn hseg)).add
      (continuousOn_const.smul (hgradient_cont.comp heta.continuousOn hseg))
    have hg : ContinuousOn g U := by
      unfold g dotProduct Matrix.mulVec
      fun_prop
    have hzero : k ≤ g 0 := by
      let W := {t ∈ Set.Ioo (0 : ℝ) 1 | k ≤ g t}
      have hwU : W ⊆ U := fun _ ht => Set.Ioo_subset_Icc_self ht.1
      have hcW : (0 : ℝ) ∈ closure W := by
        apply Metric.mem_closure_iff.mpr
        intro δ hδ
        let v := min δ 1
        have hv : 0 < v := lt_min hδ zero_lt_one
        let μ : Measure ℝ := volume.restrict (Set.Ioo 0 v)
        have hμ : μ ≠ 0 := by
          intro hnz
          have hm : μ Set.univ ≠ 0 := by
            dsimp [μ]
            rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
            exact ENNReal.ofReal_ne_zero_iff.mpr hv
          exact hm (by simp [hnz])
        letI : (ae μ).NeBot := ae_neBot.mpr hμ
        have haw : ∀ᵐ t ∂μ, k ≤ g t := hae.filter_mono
          (ae_mono (Measure.restrict_mono (Set.Ioo_subset_Ioo_right (min_le_right δ 1)) le_rfl))
        obtain ⟨t, ht, htg⟩ := ((ae_restrict_mem measurableSet_Ioo).and haw).exists
        refine ⟨t, ⟨⟨ht.1, ht.2.trans_le (min_le_right δ 1)⟩, htg⟩, ?_⟩
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht.1]
        exact ht.2.trans_le (min_le_left δ 1)
      letI : (nhdsWithin 0 W).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcW
      have h0U : (0 : ℝ) ∈ U := by simp [U]
      exact ge_of_tendsto ((hg.continuousWithinAt h0U).mono_left (nhdsWithin_mono _ hwU))
        (Filter.Eventually.mono self_mem_nhdsWithin (fun _ ht => ht.2))
    have hM0 : Mt 0 = M := by simp [Mt, K, eta, M, var, sen]
    have hI0 : It 0 = I := by simp [It, K, eta, I]
    dsimp only [k, g] at hzero
    rw [hM0, hI0] at hzero
    have hh : (fun j => h j) = e • (fun j => b j) := rfl
    rw [hh, dotProduct_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct] at hzero
    simp only [smul_eq_mul] at hzero
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos he)
    calc
      e ^ 2 * (((fun j => a j) ⬝ᵥ (fun j => b j)) ^ 2) =
          (e * ((fun j => a j) ⬝ᵥ (fun j => b j))) ^ 2 := by ring
      _ ≤ _ := hzero
      _ = _ := by ring
  have hbound : HKLoewnerLE (c • I⁻¹) (lam • var + (1 - lam) • sen) := by
    change (M - c • I⁻¹).PosSemidef
    have hc : 0 ≤ c := by dsimp [c]; positivity
    apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    refine ⟨hMp.isHermitian.sub (hIp.inv.smul hc).isHermitian, ?_⟩
    intro x
    change 0 ≤ x ⬝ᵥ (M - c • I⁻¹).mulVec x
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
    by_cases hx : x = 0
    · subst x
      simp
    let y := I⁻¹ |>.mulVec x
    have hy : I.mulVec y = x := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
    have hyn : y ≠ 0 := by
      intro he
      apply hx
      rw [← hy, he]
      simp
    have hpos : 0 < y ⬝ᵥ I.mulVec y := (hIp.posDef_iff_isUnit.mpr hinv).dotProduct_mulVec_pos hyn
    have hxy : x ⬝ᵥ y = y ⬝ᵥ I.mulVec y := by rw [hy]; exact dotProduct_comm _ _
    have hq := hbilinear ((EuclideanSpace.equiv (Fin p) ℝ).symm x)
      ((EuclideanSpace.equiv (Fin p) ℝ).symm y)
    change (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ M.mulVec x) * (n : ℝ) * (y ⬝ᵥ I.mulVec y) at hq
    rw [← hxy] at hpos hq
    have hcancel : x ⬝ᵥ y ≤ (x ⬝ᵥ M.mulVec x) * (n : ℝ) := by
      apply le_of_mul_le_mul_right _ hpos
      simpa only [pow_two] using hq
    apply sub_nonneg.mpr
    change (1 / (n : ℝ)) * (x ⬝ᵥ y) ≤ x ⬝ᵥ M.mulVec x
    rw [one_div, inv_mul_eq_div]
    exact (div_le_iff₀ (by exact_mod_cast hn)).2 hcancel
  refine ⟨hbound, fun hl hr => ⟨?_, ?_⟩⟩
  · intro hv
    change (sen - c • S).PosSemidef
    have h := hbound.add (hv.smul hl.le)
    have he : (lam • var + (1 - lam) • sen - c • I⁻¹) + lam • (c • V - var) =
        (1 - lam) • (sen - c • S) := by
      rw [← hVS]
      ext i j
      change (lam * var i j + (1 - lam) * sen i j - c * (lam * V i j + (1 - lam) * S i j)) +
        lam * (c * V i j - var i j) = (1 - lam) * (sen i j - c * S i j)
      ring
    rw [he] at h
    simpa only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt hr)), one_smul] using
      h.smul (inv_nonneg.mpr (sub_nonneg.mpr hr.le))
  · intro hs
    change (var - c • V).PosSemidef
    have h := hbound.add (hs.smul (sub_nonneg.mpr hr.le))
    have he : (lam • var + (1 - lam) • sen - c • I⁻¹) + (1 - lam) • (c • S - sen) =
        lam • (var - c • V) := by
      rw [← hVS]
      ext i j
      change (lam * var i j + (1 - lam) * sen i j - c * (lam * V i j + (1 - lam) * S i j)) +
        (1 - lam) * (c * S i j - sen i j) = lam * (var i j - c * V i j)
      ring
    rw [he] at h
    simpa only [smul_smul, inv_mul_cancel₀ hl.ne', one_smul] using h.smul (inv_nonneg.mpr hl.le)
  /- @proof-region region.root.9b3657aa9ee2 end -/

end

end Statlib.Imported

