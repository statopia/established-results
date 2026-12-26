import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology BigOperators

namespace DecorrelatedScore


abbrev Vec (m : ℕ) := Fin m → ℝ

noncomputable def gammaPoint {m : ℕ} (γ : Vec m) : Vec (m + 1) :=
  Fin.cons 0 γ

noncomputable def basisVec {m : ℕ} (i : Fin (m + 1)) : Vec (m + 1) :=
  fun j => if i = j then (1 : ℝ) else 0

noncomputable def vstar {m : ℕ} (w : Vec m) : Vec (m + 1) :=
  Fin.cons 1 (fun j => -w j)

noncomputable def gammaEmbedCLM (m : ℕ) : Vec m →L[ℝ] Vec (m + 1) :=
  ContinuousLinearMap.pi (fun i : Fin (m + 1) =>
    Fin.cases (0 : Vec m →L[ℝ] ℝ) (fun j => ContinuousLinearMap.proj j) i)

lemma gammaEmbedCLM_apply {m : ℕ} (γ : Vec m) : gammaEmbedCLM m γ = gammaPoint γ := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [gammaEmbedCLM, gammaPoint, Fin.cons]

noncomputable def pderiv {m : ℕ} (f : Vec (m + 1) → ℝ) (x : Vec (m + 1))
    (i : Fin (m + 1)) : ℝ :=
  fderiv ℝ f x (basisVec i)

noncomputable def hess {m : ℕ} (f : Vec (m + 1) → ℝ) (x : Vec (m + 1))
    (i j : Fin (m + 1)) : ℝ :=
  fderiv ℝ (fun y => pderiv f y i) x (basisVec j)

lemma pderiv_hasFDerivAt {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Vec (m + 1)) (i : Fin (m + 1)) :
    HasFDerivAt (fun y => pderiv f y i) (fderiv ℝ (fun y => pderiv f y i) x) x := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have happ : ContDiff ℝ 1 (fun y => fderiv ℝ f y (basisVec i)) :=
    hfd.clm_apply contDiff_const
  exact (happ.differentiable (by norm_num) x).hasFDerivAt

lemma fderiv_fderiv_apply_eq_hess {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Vec (m + 1)) (i j : Fin (m + 1)) :
    fderiv ℝ (fderiv ℝ f) x (basisVec j) (basisVec i) = hess f x i j := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hbase : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    (hfd.differentiable (by norm_num) x).hasFDerivAt
  have hconst : HasFDerivAt (fun _ : Vec (m + 1) => basisVec i)
      (0 : Vec (m + 1) →L[ℝ] Vec (m + 1)) x := hasFDerivAt_const _ x
  have hG : HasFDerivAt (fun y => fderiv ℝ f y (basisVec i))
      ((fderiv ℝ (fderiv ℝ f) x).flip (basisVec i)) x := by
    simpa using hbase.clm_apply hconst
  have hGf : fderiv ℝ (fun y => fderiv ℝ f y (basisVec i)) x =
      (fderiv ℝ (fderiv ℝ f) x).flip (basisVec i) := hG.fderiv
  have hPoint := congrArg (fun L : Vec (m + 1) →L[ℝ] ℝ => L (basisVec j)) hGf
  simpa [hess, pderiv] using hPoint.symm

lemma pi_apply_eq_sum_single_real {m : ℕ} (L : Vec (m + 1) →L[ℝ] ℝ) (v : Vec (m + 1)) :
    L v = ∑ i : Fin (m + 1), v i * L (basisVec i) := by
  have h := LinearMap.pi_apply_eq_sum_univ (R := ℝ) (M₂ := ℝ) (ι := Fin (m + 1)) L.toLinearMap v
  simpa [basisVec] using h

lemma fderiv_fderiv_eq_sum {m : ℕ} {f : Vec (m + 1) → ℝ} (_hf : ContDiff ℝ 2 f)
    (x d : Vec (m + 1)) :
    fderiv ℝ (fderiv ℝ f) x d =
      ∑ j : Fin (m + 1), d j • fderiv ℝ (fderiv ℝ f) x (basisVec j) := by
  exact LinearMap.pi_apply_eq_sum_univ (R := ℝ)
    (M₂ := Vec (m + 1) →L[ℝ] ℝ) (ι := Fin (m + 1))
    (fderiv ℝ (fderiv ℝ f) x).toLinearMap d

lemma fderiv_fderiv_eval_eq_sum {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (x d v : Vec (m + 1)) :
    fderiv ℝ (fderiv ℝ f) x d v =
      ∑ i : Fin (m + 1), v i * (∑ j : Fin (m + 1), d j * hess f x i j) := by
  let L : Vec (m + 1) →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ f) x d
  have h1 : L v = ∑ i : Fin (m + 1), v i * L (basisVec i) :=
    pi_apply_eq_sum_single_real L v
  have h2 : ∀ i, L (basisVec i) = ∑ j : Fin (m + 1), d j * hess f x i j := by
    intro i
    have hd := fderiv_fderiv_eq_sum hf x d
    have happ := congrArg (fun M : Vec (m + 1) →L[ℝ] ℝ => M (basisVec i)) hd
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul] at happ
    rw [happ]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [fderiv_fderiv_apply_eq_hess hf x i j]
  calc
    fderiv ℝ (fderiv ℝ f) x d v = L v := rfl
    _ = ∑ i : Fin (m + 1), v i * L (basisVec i) := h1
    _ = ∑ i : Fin (m + 1), v i * (∑ j : Fin (m + 1), d j * hess f x i j) := by
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [h2 i]

lemma gammaLine_hasDerivAt_at {m : ℕ} (γ d : Vec m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gammaPoint (γ + s • d)) (gammaPoint d) t := by
  have hg : HasDerivAt (fun s : ℝ => γ + s • d) d t := by
    have h := (hasDerivAt_const t γ).add ((hasDerivAt_id t).smul_const d)
    convert h using 1
    ext s
    simp
  have hcomp : HasDerivAt (fun s : ℝ => gammaEmbedCLM m (γ + s • d)) (gammaEmbedCLM m d) t :=
    (gammaEmbedCLM m).hasFDerivAt.comp_hasDerivAt t hg
  simpa [Function.comp_def, gammaEmbedCLM_apply] using hcomp

lemma score_line_derivative_at {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (w : Vec m) (γ d : Vec m) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ f (gammaPoint (γ + s • d)) (vstar w))
      (∑ j : Fin m,
        (hess f (gammaPoint (γ + t • d)) 0 j.succ -
          ∑ i : Fin m, w i * hess f (gammaPoint (γ + t • d)) i.succ j.succ) * d j) t := by
  let G : Vec (m + 1) → ℝ := fun x => fderiv ℝ f x (vstar w)
  let x0 : Vec (m + 1) := gammaPoint (γ + t • d)
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hbase : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x0) x0 :=
    (hfd.differentiable (by norm_num) x0).hasFDerivAt
  have hconst : HasFDerivAt (fun _ : Vec (m + 1) => vstar w)
      (0 : Vec (m + 1) →L[ℝ] Vec (m + 1)) x0 := hasFDerivAt_const _ _
  have hG : HasFDerivAt G
      ((fderiv ℝ (fderiv ℝ f) x0).flip (vstar w)) x0 := by
    simpa [G] using hbase.clm_apply hconst
  have hline := gammaLine_hasDerivAt_at γ d t
  have hcomp := hG.comp_hasDerivAt t hline
  -- Simplify the derivative value.
  have hval : ((fderiv ℝ (fderiv ℝ f) x0).flip (vstar w)) (gammaPoint d) =
      ∑ j : Fin m,
        (hess f x0 0 j.succ -
          ∑ i : Fin m, w i * hess f x0 i.succ j.succ) * d j := by
    have hsum := fderiv_fderiv_eval_eq_sum hf x0 (gammaPoint d) (vstar w)
    -- rewrite hsum
    rw [show (fderiv ℝ (fderiv ℝ f) x0).flip (vstar w) (gammaPoint d) =
        fderiv ℝ (fderiv ℝ f) x0 (gammaPoint d) (vstar w) by rfl]
    rw [hsum]
    -- Evaluate gammaPoint d at each i and vstar w at i.
    -- First rewrite sum over i using Fin.sum_univ_succ.
    simp_rw [Fin.sum_univ_succ]
    simp [gammaPoint, vstar]
    have hdouble :
        (∑ x : Fin m, w x * ∑ y : Fin m, d y * hess f x0 x.succ y.succ) =
          ∑ y : Fin m,
            (∑ x : Fin m, w x * hess f x0 x.succ y.succ) * d y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro x _
      ring
    calc
      ∑ x : Fin m, d x * hess f x0 0 x.succ +
          -∑ x : Fin m, w x *
            ∑ y : Fin m, d y * hess f x0 x.succ y.succ
          = (∑ x : Fin m, hess f x0 0 x.succ * d x) -
              ∑ x : Fin m,
                w x * ∑ y : Fin m, d y * hess f x0 x.succ y.succ := by
            rw [← sub_eq_add_neg]
            congr 1
            · refine Finset.sum_congr rfl ?_
              intro x _
              ring
      _ = (∑ y : Fin m, hess f x0 0 y.succ * d y) -
              ∑ y : Fin m,
                (∑ x : Fin m,
                  w x * hess f x0 x.succ y.succ) * d y := by
            rw [hdouble]
      _ = ∑ y : Fin m,
            (hess f x0 0 y.succ -
              ∑ x : Fin m, w x * hess f x0 x.succ y.succ) * d y := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl ?_
            intro y _
            ring
  have hfun : (fun t : ℝ => G (gammaPoint (γ + t • d))) =
      (fun t : ℝ => fderiv ℝ f (gammaPoint (γ + t • d)) (vstar w)) := rfl
  rw [← hfun]
  convert hcomp using 1
  exact hval.symm

lemma score_line_derivative {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (w : Vec m) (γ d : Vec m) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (gammaPoint (γ + t • d)) (vstar w))
      (∑ j : Fin m,
        (hess f (gammaPoint γ) 0 j.succ -
          ∑ i : Fin m, w i * hess f (gammaPoint γ) i.succ j.succ) * d j) 0 := by
  simpa using score_line_derivative_at hf w γ d 0

noncomputable def l1 {m : ℕ} (v : Vec m) : ℝ := ∑ i, |v i|

lemma l1_nonneg {m : ℕ} (v : Vec m) : 0 ≤ l1 v :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (v i))

lemma abs_sum_mul_le_norm_mul_l1 {m : ℕ} (a d : Vec m) :
    |∑ j : Fin m, a j * d j| ≤ ‖a‖ * l1 d := by
  calc
    |∑ j : Fin m, a j * d j| ≤ ∑ j : Fin m, |a j * d j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin m, |a j| * |d j| := by simp [abs_mul]
    _ ≤ ∑ j : Fin m, ‖a‖ * |d j| := by
      refine Finset.sum_le_sum ?_
      intro j _
      exact mul_le_mul_of_nonneg_right (norm_le_pi_norm a j) (abs_nonneg _)
    _ = ‖a‖ * l1 d := by
      rw [l1, Finset.mul_sum]

noncomputable def scoreFun {m : ℕ} (f : Vec (m + 1) → ℝ) (w γ : Vec m) : ℝ :=
  fderiv ℝ f (gammaPoint γ) (vstar w)

lemma score_mvt_bound {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (w γ0 γ1 : Vec m) (η1 η4 : ℝ)
    (h1 : l1 (γ1 - γ0) ≤ η1)
    (h4 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fun j : Fin m =>
          hess f (gammaPoint (γ0 + t • (γ1 - γ0))) 0 j.succ -
            ∑ i : Fin m, w i * hess f (gammaPoint (γ0 + t • (γ1 - γ0))) i.succ j.succ)‖
        ≤ η4) :
    |scoreFun f w γ1 - scoreFun f w γ0| ≤ η4 * η1 := by
  let d : Vec m := γ1 - γ0
  let φ : ℝ → ℝ := fun t => scoreFun f w (γ0 + t • d)
  let φ' : ℝ → ℝ := fun t =>
    ∑ j : Fin m,
      (hess f (gammaPoint (γ0 + t • d)) 0 j.succ -
        ∑ i : Fin m, w i * hess f (gammaPoint (γ0 + t • d)) i.succ j.succ) * d j
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt φ (φ' t) t := by
    intro t _
    simpa [φ, φ', scoreFun, d] using score_line_derivative_at hf w γ0 d t
  have hcont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (score_line_derivative_at hf w γ0 d t).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc_slope⟩ :=
    exists_hasDerivAt_eq_slope φ φ' zero_lt_one hcont hderiv
  have hcIcc : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hφ_eq : scoreFun f w γ1 - scoreFun f w γ0 = φ' c := by
    have h := hc_slope
    have h1' : φ (1 : ℝ) - φ (0 : ℝ) = scoreFun f w γ1 - scoreFun f w γ0 := by
      simp [φ, d]
    rw [h1'] at h
    norm_num at h
    exact h.symm
  let a : Vec m := fun j : Fin m =>
    hess f (gammaPoint (γ0 + c • d)) 0 j.succ -
      ∑ i : Fin m, w i * hess f (gammaPoint (γ0 + c • d)) i.succ j.succ
  have ha_bound : ‖a‖ ≤ η4 := by
    simpa [a, d] using h4 c hcIcc
  have hη4_nonneg : 0 ≤ η4 := le_trans (norm_nonneg a) ha_bound
  calc
    |scoreFun f w γ1 - scoreFun f w γ0| = |φ' c| := by rw [hφ_eq]
    _ = |∑ j : Fin m, a j * d j| := rfl
    _ ≤ ‖a‖ * l1 d := abs_sum_mul_le_norm_mul_l1 a d
    _ ≤ η4 * l1 d := mul_le_mul_of_nonneg_right ha_bound (l1_nonneg d)
    _ ≤ η4 * η1 := mul_le_mul_of_nonneg_left h1 hη4_nonneg



noncomputable def stdNormal : Measure ℝ := gaussianReal 0 1

instance : IsProbabilityMeasure stdNormal := by
  unfold stdNormal
  infer_instance

noncomputable def Phi (t : ℝ) : ℝ := ProbabilityTheory.cdf stdNormal t

lemma Phi_eq_measure (t : ℝ) : Phi t = stdNormal.real (Iic t) := by
  rw [Phi, ProbabilityTheory.cdf_eq_real]

lemma Phi_sub_eq_Ioc {a b : ℝ} (hab : a ≤ b) :
    Phi b - Phi a = stdNormal.real (Ioc a b) := by
  have hm := (ProbabilityTheory.cdf stdNormal).measure_Ioc a b
  have hmeasure : (ProbabilityTheory.cdf stdNormal).measure = stdNormal :=
    ProbabilityTheory.measure_cdf (μ := stdNormal)
  rw [hmeasure] at hm
  rw [Measure.real, hm, ENNReal.toReal_ofReal
    (sub_nonneg.mpr (ProbabilityTheory.monotone_cdf stdNormal hab))]
  rfl

lemma gaussianReal01_real_eq_integral (s : Set ℝ) :
    stdNormal.real s = ∫ x in s, gaussianPDFReal 0 1 x := by
  have h1 := gaussianReal_apply_eq_integral (μ := 0) (v := 1) (by norm_num) s
  have hint : 0 ≤ ∫ x in s, gaussianPDFReal 0 1 x :=
    integral_nonneg (fun x => gaussianPDFReal_nonneg 0 1 x)
  rw [stdNormal, Measure.real, h1, ENNReal.toReal_ofReal hint]

lemma gaussianPDFReal01_le (x : ℝ) :
    gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  unfold gaussianPDFReal
  norm_num
  have hexp : Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ (x - 0) ^ 2 := sq_nonneg _
    nlinarith
  have hinv : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  simpa using mul_le_mul_of_nonneg_left hexp hinv

lemma Phi_lipschitz_diff {a b : ℝ} (hδ : 0 ≤ b - a) :
    Phi b - Phi a ≤ (b - a) * (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hab : a ≤ b := by linarith
  rw [Phi_sub_eq_Ioc hab, gaussianReal01_real_eq_integral]
  let C := (Real.sqrt (2 * Real.pi))⁻¹
  have hf_int : IntegrableOn (fun x => gaussianPDFReal 0 1 x) (Ioc a b) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hg_int : IntegrableOn (fun _ : ℝ => C) (Ioc a b) volume := integrableOn_const (by simp)
  have hmono : ∫ x in Ioc a b, gaussianPDFReal 0 1 x ≤ ∫ _ in Ioc a b, C := by
    refine setIntegral_mono_on (μ := volume) (s := Ioc a b) (f := fun x => gaussianPDFReal 0 1 x)
      (g := fun _ => C) hf_int hg_int measurableSet_Ioc ?_
    intro x _
    exact gaussianPDFReal01_le x
  calc
    ∫ x in Ioc a b, gaussianPDFReal 0 1 x ≤ ∫ _ in Ioc a b, C := hmono
    _ = volume.real (Ioc a b) • C := setIntegral_const C
    _ = (b - a) * C := by
      rw [smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]

lemma Phi_lipschitz {t δ : ℝ} (hδ : 0 ≤ δ) :
    Phi (t + δ) - Phi t ≤ δ * (Real.sqrt (2 * Real.pi))⁻¹ := by
  simpa using Phi_lipschitz_diff (a := t) (b := t + δ) (by linarith)

lemma stdNormal_neg_invariant : stdNormal.map (fun x : ℝ => -x) = stdNormal := by
  simp [stdNormal, gaussianReal_map_neg]

lemma stdNormal_real_Ici_eq_Iic_neg (x : ℝ) :
    stdNormal.real (Ici x) = stdNormal.real (Iic (-x)) := by
  have hpre : (fun z : ℝ => -z) ⁻¹' Iic (-x) = Ici x := by
    ext z
    simp
  rw [← hpre]
  rw [← map_measureReal_apply (μ := stdNormal) (f := fun z : ℝ => -z)]
  · rw [stdNormal_neg_invariant]
  · exact measurable_neg
  · exact measurableSet_Iic

lemma stdNormal_tail_bound (x : ℝ) :
    stdNormal.real {z : ℝ | |z| ≥ x} ≤ 2 * Phi (-x) := by
  have hsub : {z : ℝ | |z| ≥ x} ⊆ Iic (-x) ∪ Ici x := by
    intro z hz
    rw [Set.mem_setOf_eq] at hz
    by_cases hz0 : z ≤ 0
    · left
      rw [abs_of_nonpos hz0] at hz
      change z ≤ -x
      linarith
    · right
      have hz0' : 0 ≤ z := le_of_not_ge hz0
      rw [abs_of_nonneg hz0'] at hz
      change x ≤ z
      linarith
  calc
    stdNormal.real {z : ℝ | |z| ≥ x} ≤ stdNormal.real (Iic (-x) ∪ Ici x) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ stdNormal.real (Iic (-x)) + stdNormal.real (Ici x) := measureReal_union_le _ _
    _ = stdNormal.real (Iic (-x)) + stdNormal.real (Iic (-x)) := by
      rw [stdNormal_real_Ici_eq_Iic_neg]
    _ = 2 * Phi (-x) := by
      rw [Phi_eq_measure]
      ring

lemma stdNormal_tail_tendsto :
    Tendsto (fun x : ℝ => stdNormal.real {z : ℝ | |z| ≥ x}) atTop (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
  have hphi : Tendsto (fun x : ℝ => Phi (-x)) atTop (𝓝 0) := by
    simpa [Phi] using (ProbabilityTheory.tendsto_cdf_atBot stdNormal).comp hneg
  have hbound : Tendsto (fun x : ℝ => 2 * Phi (-x)) atTop (𝓝 0) := by
    simpa using hphi.const_mul (2 : ℝ)
  refine squeeze_zero ?_ ?_ hbound
  · intro x
    exact measureReal_nonneg (μ := stdNormal) (s := {z : ℝ | |z| ≥ x})
  · intro x
    exact stdNormal_tail_bound x


instance stdNormalNoAtoms : NoAtoms stdNormal := by
  refine NoAtoms.mk ?_
  intro x
  have hac : stdNormal ≪ (volume : Measure ℝ) := by
    simpa [stdNormal] using
      ProbabilityTheory.gaussianReal_absolutelyContinuous (μ := (0 : ℝ)) (v := 1) (by norm_num)
  exact hac Real.volume_singleton

lemma stdNormal_real_univ : stdNormal.real Set.univ = 1 := by
  rw [Measure.real_def, measure_univ]
  norm_num

lemma stdNormal_real_singleton (x : ℝ) : stdNormal.real {x} = 0 := by
  rw [Measure.real_def]
  rw [NoAtoms.measure_singleton]
  norm_num

lemma Phi_mono {a b : ℝ} (hab : a ≤ b) : Phi a ≤ Phi b :=
  ProbabilityTheory.monotone_cdf stdNormal hab

lemma Phi_neg_eq_one_sub (x : ℝ) : Phi (-x) = 1 - Phi x := by
  have hIci : stdNormal.real (Ici x) = Phi (-x) := by
    rw [stdNormal_real_Ici_eq_Iic_neg, ← Phi_eq_measure]
  have hIoi : stdNormal.real (Ioi x) = 1 - Phi x := by
    have hcomp : (Iic x)ᶜ = Ioi x := by
      ext z
      simp
    have hc := measureReal_compl (μ := stdNormal) (s := Iic x) measurableSet_Iic
    rw [hcomp] at hc
    rw [hc, stdNormal_real_univ, ← Phi_eq_measure]
  have hIci_eq : stdNormal.real (Ici x) = stdNormal.real (Ioi x) := by
    have hunion : Ici x = Ioi x ∪ ({x} : Set ℝ) := by
      ext z
      constructor
      · intro hz
        have hzx : x ≤ z := by simpa using hz
        rcases lt_or_eq_of_le hzx with hlt | heq
        · exact Or.inl (by simpa using hlt)
        · exact Or.inr heq.symm
      · rintro (hlt | heq)
        · have hxz : x < z := by simpa using hlt
          exact le_of_lt hxz
        · exact le_of_eq heq.symm
    have hdisj : Disjoint (Ioi x) ({x} : Set ℝ) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      have hzx : z = x := by simpa using hz2
      rw [hzx] at hz1
      exact lt_irrefl x hz1
    rw [hunion, measureReal_union (μ := stdNormal) hdisj (measurableSet_singleton x)
      (measure_ne_top stdNormal _) (measure_ne_top stdNormal _)]
    rw [stdNormal_real_singleton]
    ring
  exact hIci.symm.trans (hIci_eq.trans hIoi)

lemma Phi_abs_sub_le (a b : ℝ) :
    |Phi b - Phi a| ≤ |b - a| * (Real.sqrt (2 * Real.pi))⁻¹ := by
  by_cases hab : a ≤ b
  · have hba_nonneg : 0 ≤ b - a := sub_nonneg.mpr hab
    have hPhi_nonneg : 0 ≤ Phi b - Phi a := sub_nonneg.mpr (Phi_mono hab)
    rw [abs_of_nonneg hPhi_nonneg, abs_of_nonneg hba_nonneg]
    exact Phi_lipschitz_diff hba_nonneg
  · have hba : b ≤ a := le_of_not_ge hab
    have hab_nonneg : 0 ≤ a - b := sub_nonneg.mpr hba
    have hPhi_nonneg : 0 ≤ Phi a - Phi b := sub_nonneg.mpr (Phi_mono hba)
    have hdiff : Phi b - Phi a = -(Phi a - Phi b) := by ring
    have hdiff_ab : b - a = -(a - b) := by ring
    rw [hdiff, hdiff_ab, abs_neg, abs_neg, abs_of_nonneg hPhi_nonneg,
      abs_of_nonneg hab_nonneg]
    exact Phi_lipschitz_diff hab_nonneg

lemma exists_two_Phi_neg_small {η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ 2 * Phi (-T) ≤ η := by
  have hneg : Tendsto (fun x : ℝ => -x) atTop atBot := tendsto_neg_atTop_atBot
  have hphi : Tendsto (fun T : ℝ => Phi (-T)) atTop (𝓝 0) := by
    simpa [Phi] using (ProbabilityTheory.tendsto_cdf_atBot stdNormal).comp hneg
  have h2 : Tendsto (fun T : ℝ => 2 * Phi (-T)) atTop (𝓝 0) := by
    simpa using hphi.const_mul (2 : ℝ)
  have hev : ∀ᶠ T : ℝ in atTop, 2 * Phi (-T) < η :=
    h2.eventually (Iio_mem_nhds hη)
  rcases (eventually_atTop.mp hev) with ⟨N, hN⟩
  refine ⟨max N 1, ?_, ?_⟩
  · exact lt_of_lt_of_le zero_lt_one (le_max_right N 1)
  · exact le_of_lt (hN (max N 1) (le_max_left N 1))

lemma prob_real_univ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    @Measure.real Ω _ μ Set.univ = 1 := by
  rw [Measure.real_def, measure_univ]
  norm_num

lemma prob_real_compl {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) (hs : MeasurableSet s) :
    @Measure.real Ω _ μ sᶜ = 1 - @Measure.real Ω _ μ s := by
  have h := @measureReal_compl Ω _ μ s _ hs
  simpa [Measure.real_def, prob_real_univ μ] using h

lemma prob_real_mono {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s t : Set Ω} (h : s ⊆ t) :
    @Measure.real Ω _ μ s ≤ @Measure.real Ω _ μ t :=
  measureReal_mono h (measure_ne_top μ t)

lemma prob_real_union_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s t : Set Ω) :
    @Measure.real Ω _ μ (s ∪ t) ≤
      @Measure.real Ω _ μ s + @Measure.real Ω _ μ t := by
  simpa [Measure.real_def] using measureReal_union_le (μ := μ) s t

lemma prob_real_union_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A B C : Set Ω} {b c : ℝ}
    (hABC : A ⊆ B ∪ C)
    (hB : @Measure.real Ω _ μ B ≤ b) (hC : @Measure.real Ω _ μ C ≤ c) :
    @Measure.real Ω _ μ A ≤ b + c := by
  calc
    @Measure.real Ω _ μ A ≤ @Measure.real Ω _ μ (B ∪ C) :=
      prob_real_mono μ hABC
    _ ≤ @Measure.real Ω _ μ B + @Measure.real Ω _ μ C :=
      prob_real_union_le μ B C
    _ ≤ b + c := add_le_add hB hC

lemma prob_abs_tail_le_of_cdf {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (T ε : ℝ) (hT : 0 < T)
    (hCLT : ∀ t : ℝ, |@Measure.real Ω _ μ {ω | X ω ≤ t} - Phi t| ≤ ε) :
    @Measure.real Ω _ μ {ω | |X ω| ≥ 2 * T} ≤ 2 * Phi (-T) + 2 * ε := by
  have hsub : {ω : Ω | |X ω| ≥ 2 * T} ⊆
      {ω : Ω | X ω ≥ 2 * T} ∪ {ω : Ω | X ω ≤ -2 * T} := by
    intro ω hω
    rw [Set.mem_setOf_eq] at hω
    by_cases hx : 0 ≤ X ω
    · left
      rw [abs_of_nonneg hx] at hω
      exact hω
    · right
      have hx' : X ω ≤ 0 := le_of_not_ge hx
      rw [abs_of_nonpos hx'] at hω
      have hgoal : X ω ≤ -2 * T := by linarith [hω]
      exact hgoal
  have hpos_set : ({ω : Ω | X ω ≥ 2 * T} : Set Ω) = ({ω : Ω | X ω < 2 * T} : Set Ω)ᶜ := by
    ext ω
    simp [not_lt]
  have hmeas_lt : MeasurableSet {ω : Ω | X ω < 2 * T} :=
    hX measurableSet_Iio
  have hpos_eq : @Measure.real Ω _ μ {ω : Ω | X ω ≥ 2 * T} =
      1 - @Measure.real Ω _ μ {ω : Ω | X ω < 2 * T} := by
    rw [hpos_set]
    exact prob_real_compl μ _ hmeas_lt
  have hsub_le : @Measure.real Ω _ μ {ω : Ω | X ω ≤ T} ≤
      @Measure.real Ω _ μ {ω : Ω | X ω < 2 * T} := by
    refine prob_real_mono μ ?_
    intro ω hω
    rw [Set.mem_setOf_eq] at hω ⊢
    linarith
  have hCLT_T := abs_le.mp (hCLT T)
  have hCLT_neg := abs_le.mp (hCLT (-2 * T))
  have hPhi_mono : Phi (-2 * T) ≤ Phi (-T) := by
    refine Phi_mono ?_
    linarith
  have hpos_bound : @Measure.real Ω _ μ {ω : Ω | X ω ≥ 2 * T} ≤ Phi (-T) + ε := by
    have hcomp_bound : 1 - @Measure.real Ω _ μ {ω : Ω | X ω < 2 * T} ≤
        1 - (Phi T - ε) := by
      have hle : Phi T - ε ≤ @Measure.real Ω _ μ {ω : Ω | X ω ≤ T} := by
        linarith
      linarith
    calc
      @Measure.real Ω _ μ {ω : Ω | X ω ≥ 2 * T}
          = 1 - @Measure.real Ω _ μ {ω : Ω | X ω < 2 * T} := hpos_eq
      _ ≤ 1 - (Phi T - ε) := hcomp_bound
      _ = 1 - Phi T + ε := by ring
      _ = Phi (-T) + ε := by rw [Phi_neg_eq_one_sub]
  have hneg_bound : @Measure.real Ω _ μ {ω : Ω | X ω ≤ -2 * T} ≤ Phi (-T) + ε := by
    have hle := hCLT_neg.2
    have h1 : @Measure.real Ω _ μ {ω : Ω | X ω ≤ -2 * T} ≤ Phi (-2 * T) + ε := by
      linarith
    linarith
  calc
    @Measure.real Ω _ μ {ω : Ω | |X ω| ≥ 2 * T}
        ≤ @Measure.real Ω _ μ
            ({ω : Ω | X ω ≥ 2 * T} ∪ {ω : Ω | X ω ≤ -2 * T}) :=
      prob_real_mono μ hsub
    _ ≤ @Measure.real Ω _ μ {ω : Ω | X ω ≥ 2 * T} +
          @Measure.real Ω _ μ {ω : Ω | X ω ≤ -2 * T} :=
      prob_real_union_le μ _ _
    _ ≤ (Phi (-T) + ε) + (Phi (-T) + ε) :=
      add_le_add hpos_bound hneg_bound
    _ = 2 * Phi (-T) + 2 * ε := by ring

noncomputable def matMaxNorm {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (m + 1) =>
    Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (m + 1) => |A i j|))

lemma abs_entry_le_matMaxNorm {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i j : Fin (m + 1)) :
    |A i j| ≤ matMaxNorm A := by
  calc
    |A i j| ≤ Finset.univ.sup' Finset.univ_nonempty
        (fun j' : Fin (m + 1) => |A i j'|) :=
      Finset.le_sup' (fun j' : Fin (m + 1) => |A i j'|) (Finset.mem_univ j)
    _ ≤ matMaxNorm A :=
      Finset.le_sup'
        (fun i' : Fin (m + 1) =>
          Finset.univ.sup' Finset.univ_nonempty (fun j' : Fin (m + 1) => |A i' j'|))
        (Finset.mem_univ i)

lemma matMaxNorm_nonneg {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : 0 ≤ matMaxNorm A :=
  le_trans (abs_nonneg (A 0 0)) (abs_entry_le_matMaxNorm A 0 0)

structure StatModel (n : ℕ) where
  m : ℕ
  Ω : Type
  instMeas : MeasurableSpace Ω
  P : Vec (m + 1) → @Measure Ω instMeas
  prob : ∀ (β : Vec (m + 1)), @IsProbabilityMeasure Ω instMeas (P β)
  ell : Ω → Vec (m + 1) → ℝ
  ell_smooth : ∀ (ω : Ω), ContDiff ℝ 2 (ell ω)
  betaHat : Ω → Vec (m + 1)
  what : Ω → Vec m
  wStar : Vec (m + 1) → Vec m
  IStar : Vec (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  IStar_symm : ∀ (β : Vec (m + 1)) (i j : Fin (m + 1)),
    IStar β i j = IStar β j i
  wStar_spec : ∀ (β : Vec (m + 1)) (j : Fin m),
    ∑ i : Fin m, wStar β i * IStar β i.succ j.succ = IStar β 0 j.succ
  measurable_Sest :
    Measurable (fun ω : Ω =>
      scoreFun (ell ω) (what ω) (fun j : Fin m => betaHat ω j.succ))
  measurable_Sstar : ∀ (β : Vec (m + 1)),
    Measurable (fun ω : Ω =>
      scoreFun (ell ω) (wStar β) (fun j : Fin m => β j.succ))
  measurable_Ihat :
    Measurable (fun ω : Ω =>
      hess (ell ω) (betaHat ω) 0 0 -
        ∑ i : Fin m, what ω i * hess (ell ω) (betaHat ω) i.succ 0)

attribute [instance] StatModel.instMeas StatModel.prob

namespace StatModel

variable {n : ℕ} (M : StatModel n)

noncomputable def gammaOf (β : Vec (M.m + 1)) : Vec M.m := fun j => β j.succ

noncomputable def gammaHat (ω : M.Ω) : Vec M.m := fun j => M.betaHat ω j.succ

noncomputable def gammaV (ω : M.Ω) (β : Vec (M.m + 1)) (v : ℝ) : Vec M.m :=
  fun j => v * (β j.succ) + (1 - v) * M.gammaHat ω j

noncomputable def scoreSigma (ω : M.Ω) (γ : Vec M.m) (w : Vec M.m) : ℝ :=
  scoreFun (M.ell ω) w γ

noncomputable def Sest (ω : M.Ω) : ℝ :=
  M.scoreSigma ω (M.gammaHat ω) (M.what ω)

noncomputable def Sstar (β : Vec (M.m + 1)) (ω : M.Ω) : ℝ :=
  M.scoreSigma ω (M.gammaOf β) (M.wStar β)

noncomputable def Hhat (ω : M.Ω) : Matrix (Fin (M.m + 1)) (Fin (M.m + 1)) ℝ :=
  fun i j => hess (M.ell ω) (M.betaHat ω) i j

noncomputable def Ihat (ω : M.Ω) : ℝ :=
  M.Hhat ω 0 0 - ∑ i : Fin M.m, M.what ω i * M.Hhat ω i.succ 0

noncomputable def IStarQuad (β : Vec (M.m + 1)) : ℝ :=
  M.IStar β 0 0
    - ∑ j : Fin M.m, M.IStar β 0 j.succ * M.wStar β j
    - ∑ i : Fin M.m, M.wStar β i * M.IStar β i.succ 0
    + ∑ i : Fin M.m, ∑ j : Fin M.m,
        M.wStar β i * M.IStar β i.succ j.succ * M.wStar β j

noncomputable def IStarPartial (β : Vec (M.m + 1)) : ℝ := M.IStarQuad β

noncomputable def infoCrossNorm (β : Vec (M.m + 1)) : ℝ :=
  ‖fun j : Fin M.m => M.IStar β 0 j.succ‖

noncomputable def stabilityVec (ω : M.Ω) (β : Vec (M.m + 1)) (v : ℝ) : Vec M.m :=
  fun j : Fin M.m =>
    let x : Vec (M.m + 1) := gammaPoint (M.gammaV ω β v)
    hess (M.ell ω) x 0 j.succ -
      ∑ i : Fin M.m, M.what ω i * hess (M.ell ω) x i.succ j.succ

noncomputable def pr (β : Vec (M.m + 1)) (s : Set M.Ω) : ℝ :=
  @Measure.real M.Ω M.instMeas (M.P β) s

end StatModel

lemma StatModel.IStarQuad_eq_block {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1)) :
    M.IStarQuad β = M.IStar β 0 0 - ∑ i : Fin M.m, M.wStar β i * M.IStar β i.succ 0 := by
  let A := ∑ j : Fin M.m, M.IStar β 0 j.succ * M.wStar β j
  let B := ∑ i : Fin M.m, ∑ j : Fin M.m,
    M.wStar β i * M.IStar β i.succ j.succ * M.wStar β j
  have hAB : A = B := by
    calc
      A = ∑ j : Fin M.m,
          (∑ i : Fin M.m, M.wStar β i * M.IStar β i.succ j.succ) * M.wStar β j := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← M.wStar_spec β j]
      _ = ∑ j : Fin M.m, ∑ i : Fin M.m,
          (M.wStar β i * M.IStar β i.succ j.succ) * M.wStar β j := by
        simp_rw [Finset.sum_mul]
      _ = B := by
        simp only [B]
        rw [Finset.sum_comm]
  unfold StatModel.IStarQuad
  dsimp only [A, B] at hAB
  rw [hAB]
  ring

lemma l1_neg {m : ℕ} (v : Vec m) : l1 (-v) = l1 v := by
  simp [l1]

lemma l1_sub_comm {m : ℕ} (u v : Vec m) : l1 (u - v) = l1 (v - u) := by
  have h : u - v = -(v - u) := by
    ext i
    simp
  rw [h, l1_neg]

lemma scoreFun_eq_pderiv {m : ℕ} (f : Vec (m + 1) → ℝ) (w γ : Vec m) :
    scoreFun f w γ =
      pderiv f (gammaPoint γ) 0 -
        ∑ i : Fin m, w i * pderiv f (gammaPoint γ) i.succ := by
  unfold scoreFun
  rw [pi_apply_eq_sum_single_real]
  rw [Fin.sum_univ_succ]
  simp [vstar, pderiv]
  rw [sub_eq_add_neg]

lemma scoreFun_sub {m : ℕ} (f : Vec (m + 1) → ℝ) (w0 w1 γ : Vec m) :
    scoreFun f w1 γ - scoreFun f w0 γ =
      ∑ j : Fin m, (w0 j - w1 j) * pderiv f (gammaPoint γ) j.succ := by
  rw [scoreFun_eq_pderiv, scoreFun_eq_pderiv]
  have hring :
      (pderiv f (gammaPoint γ) 0 - ∑ j : Fin m, w1 j * pderiv f (gammaPoint γ) j.succ) -
          (pderiv f (gammaPoint γ) 0 -
            ∑ j : Fin m, w0 j * pderiv f (gammaPoint γ) j.succ) =
        (∑ j : Fin m, w0 j * pderiv f (gammaPoint γ) j.succ) -
          ∑ j : Fin m, w1 j * pderiv f (gammaPoint γ) j.succ := by
    ring
  rw [hring]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

lemma abs_dot_le_l1_mul_norm {m : ℕ} (u g : Vec m) :
    |∑ j : Fin m, u j * g j| ≤ l1 u * ‖g‖ := by
  calc
    |∑ j : Fin m, u j * g j| = |∑ j : Fin m, g j * u j| := by
      congr 1
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    _ ≤ ‖g‖ * l1 u := abs_sum_mul_le_norm_mul_l1 g u
    _ = l1 u * ‖g‖ := by ring

lemma norm_le_of_forall_abs_le {m : ℕ} {v : Vec m} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i : Fin m, |v i| ≤ c) : ‖v‖ ≤ c := by
  rw [← dist_zero_right v]
  refine (dist_pi_le_iff hc).2 ?_
  intro i
  simpa [Real.dist_eq] using h i

lemma score_taylor_bound {m : ℕ} {f : Vec (m + 1) → ℝ} (hf : ContDiff ℝ 2 f)
    (w0 w1 γ0 γ1 : Vec m) (η1 η2 η3 η4 : ℝ)
    (h1 : l1 (γ1 - γ0) ≤ η1)
    (h2 : l1 (w1 - w0) ≤ η2)
    (h3 : ‖(fun j : Fin m => pderiv f (gammaPoint γ0) j.succ)‖ ≤ η3)
    (h4 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fun j : Fin m =>
          hess f (gammaPoint (γ0 + t • (γ1 - γ0))) 0 j.succ -
            ∑ i : Fin m, w1 i * hess f (gammaPoint (γ0 + t • (γ1 - γ0))) i.succ j.succ)‖
        ≤ η4) :
    |scoreFun f w1 γ1 - scoreFun f w0 γ0| ≤ η2 * η3 + η1 * η4 := by
  let g : Vec m := fun j : Fin m => pderiv f (gammaPoint γ0) j.succ
  have hη2 : 0 ≤ η2 := le_trans (l1_nonneg (w1 - w0)) h2
  have hsplit :
      scoreFun f w1 γ1 - scoreFun f w0 γ0 =
        (scoreFun f w1 γ1 - scoreFun f w1 γ0) +
          (scoreFun f w1 γ0 - scoreFun f w0 γ0) := by ring
  have hcurv : |scoreFun f w1 γ1 - scoreFun f w1 γ0| ≤ η4 * η1 :=
    score_mvt_bound hf w1 γ0 γ1 η1 η4 h1 h4
  have hlin_eq : scoreFun f w1 γ0 - scoreFun f w0 γ0 =
      ∑ j : Fin m, (w0 j - w1 j) * g j := by
    simpa [g] using scoreFun_sub f w0 w1 γ0
  have hlin_eq' : scoreFun f w1 γ0 - scoreFun f w0 γ0 =
      - ∑ j : Fin m, (w1 j - w0 j) * g j := by
    rw [hlin_eq, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  have hlin : |scoreFun f w1 γ0 - scoreFun f w0 γ0| ≤ η2 * η3 := by
    rw [hlin_eq']
    simp only [abs_neg]
    calc
      |∑ j : Fin m, (w1 j - w0 j) * g j| ≤ l1 (w1 - w0) * ‖g‖ :=
        abs_dot_le_l1_mul_norm (w1 - w0) g
      _ ≤ η2 * ‖g‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg g)
      _ ≤ η2 * η3 := by
        simpa [g] using mul_le_mul_of_nonneg_left h3 hη2
  rw [hsplit]
  calc
    |(scoreFun f w1 γ1 - scoreFun f w1 γ0) +
        (scoreFun f w1 γ0 - scoreFun f w0 γ0)|
        ≤ |scoreFun f w1 γ1 - scoreFun f w1 γ0| +
            |scoreFun f w1 γ0 - scoreFun f w0 γ0| := abs_add_le _ _
    _ ≤ η4 * η1 + η2 * η3 := add_le_add hcurv hlin
    _ = η2 * η3 + η1 * η4 := by ring

namespace StatModel

lemma Sest_measurable {n : ℕ} (M : StatModel n) : Measurable M.Sest := by
  simpa [Sest, scoreSigma, gammaHat] using M.measurable_Sest

lemma Sstar_measurable {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1)) :
    Measurable (M.Sstar β) := by
  simpa [Sstar, scoreSigma, gammaOf] using M.measurable_Sstar β

lemma Ihat_measurable {n : ℕ} (M : StatModel n) : Measurable M.Ihat := by
  simpa [Ihat, Hhat] using M.measurable_Ihat

noncomputable def gradGamma {n : ℕ} (M : StatModel n) (ω : M.Ω)
    (β : Vec (M.m + 1)) : Vec M.m :=
  fun j : Fin M.m => pderiv (M.ell ω) (gammaPoint (M.gammaOf β)) j.succ

noncomputable def F1 {n : ℕ} (M : StatModel n) (eta1 : ℕ → ℝ)
    (β : Vec (M.m + 1)) : Set M.Ω :=
  {ω | l1 (M.gammaHat ω - M.gammaOf β) ≤ eta1 n}

noncomputable def F2 {n : ℕ} (M : StatModel n) (eta2 : ℕ → ℝ)
    (β : Vec (M.m + 1)) : Set M.Ω :=
  {ω | l1 (M.what ω - M.wStar β) ≤ eta2 n}

noncomputable def F3 {n : ℕ} (M : StatModel n) (eta3 : ℕ → ℝ)
    (β : Vec (M.m + 1)) : Set M.Ω :=
  {ω | ‖M.gradGamma ω β‖ ≤ eta3 n}

noncomputable def F4 {n : ℕ} (M : StatModel n) (eta4 : ℕ → ℝ)
    (β : Vec (M.m + 1)) : Set M.Ω :=
  {ω | ∀ v ∈ Icc (0 : ℝ) 1, ‖M.stabilityVec ω β v‖ ≤ eta4 n}

noncomputable def F5 {n : ℕ} (M : StatModel n) (eta5 : ℕ → ℝ)
    (β : Vec (M.m + 1)) : Set M.Ω :=
  {ω | matMaxNorm (fun i j => M.Hhat ω i j - M.IStar β i j) ≤ eta5 n}

noncomputable def Fgood {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 : ℕ → ℝ) (β : Vec (M.m + 1)) : Set M.Ω :=
  {ω | ω ∈ M.F1 eta1 β ∧ ω ∈ M.F2 eta2 β ∧
    ω ∈ M.F3 eta3 β ∧ ω ∈ M.F4 eta4 β}

noncomputable def Fall {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ) (β : Vec (M.m + 1)) : Set M.Ω :=
  {ω | ω ∈ M.F1 eta1 β ∧ ω ∈ M.F2 eta2 β ∧
    ω ∈ M.F3 eta3 β ∧ ω ∈ M.F4 eta4 β ∧ ω ∈ M.F5 eta5 β}

noncomputable def UnEst {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    (ω : M.Ω) : ℝ :=
  Real.sqrt (n : ℝ) * M.Sest ω / Real.sqrt (M.IStarPartial β)

noncomputable def UnStar {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    (ω : M.Ω) : ℝ :=
  Real.sqrt (n : ℝ) * M.Sstar β ω / Real.sqrt (M.IStarPartial β)

noncomputable def normRatio {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    (ω : M.Ω) : ℝ :=
  if 0 < M.Ihat ω then
    Real.sqrt (M.IStarPartial β) / Real.sqrt (M.Ihat ω)
  else 0

noncomputable def Uhat {n : ℕ} (M : StatModel n) (ω : M.Ω) : ℝ :=
  if 0 < M.Ihat ω then
    Real.sqrt (n : ℝ) * M.Sest ω / Real.sqrt (M.Ihat ω)
  else 0

noncomputable def infoErrorBound {n : ℕ} (M : StatModel n)
    (eta2 eta5 : ℕ → ℝ) (β : Vec (M.m + 1)) : ℝ :=
  eta5 n * (1 + l1 (M.wStar β)) + eta2 n * (M.infoCrossNorm β + eta5 n)

lemma UnStar_measurable {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1)) :
    Measurable (M.UnStar β) := by
  unfold UnStar
  exact (measurable_const.mul (M.Sstar_measurable β)).div measurable_const

lemma score_error_on_Fgood {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 : ℕ → ℝ) (β : Vec (M.m + 1)) :
    ∀ ω ∈ M.Fgood eta1 eta2 eta3 eta4 β,
      |M.Sest ω - M.Sstar β ω| ≤ eta2 n * eta3 n + eta1 n * eta4 n := by
  intro ω hω
  rw [Fgood] at hω
  rcases hω with ⟨hF1, hF2, hF3, hF4⟩
  rw [F1] at hF1
  rw [F2] at hF2
  rw [F3] at hF3
  rw [F4] at hF4
  simp only [Set.mem_setOf_eq] at hF1 hF2 hF3 hF4
  have h3 :
      ‖(fun j : Fin M.m =>
        pderiv (M.ell ω) (gammaPoint (M.gammaOf β)) j.succ)‖ ≤ eta3 n := by
    simpa [gradGamma] using hF3
  have h4 : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fun j : Fin M.m =>
          hess (M.ell ω)
              (gammaPoint (M.gammaOf β + t • (M.gammaHat ω - M.gammaOf β))) 0 j.succ -
            ∑ i : Fin M.m, M.what ω i *
              hess (M.ell ω)
                (gammaPoint (M.gammaOf β + t • (M.gammaHat ω - M.gammaOf β))) i.succ j.succ)‖
        ≤ eta4 n := by
    intro t ht
    have hv : (1 - t) ∈ Icc (0 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    have h := hF4 (1 - t) hv
    have hvec : M.gammaV ω β (1 - t) =
        M.gammaOf β + t • (M.gammaHat ω - M.gammaOf β) := by
      ext j
      simp [gammaV, gammaOf, gammaHat]
      ring
    unfold stabilityVec at h
    simp only [hvec] at h
    simpa using h
  have hbound := score_taylor_bound (M.ell_smooth ω) (M.wStar β) (M.what ω)
    (M.gammaOf β) (M.gammaHat ω) (eta1 n) (eta2 n) (eta3 n) (eta4 n)
    hF1 hF2 h3 h4
  simpa [Sest, Sstar, scoreSigma] using hbound

lemma pr_univ {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1)) :
    M.pr β Set.univ = 1 := by
  simp [pr]

lemma pr_mono {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    {s t : Set M.Ω} (h : s ⊆ t) : M.pr β s ≤ M.pr β t := by
  simpa [pr] using prob_real_mono (M.P β) h

lemma pr_union_le {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    (s t : Set M.Ω) : M.pr β (s ∪ t) ≤ M.pr β s + M.pr β t := by
  simpa [pr] using prob_real_union_le (M.P β) s t

lemma pr_union_bound {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    {A B C : Set M.Ω} {b c : ℝ} (hABC : A ⊆ B ∪ C)
    (hB : M.pr β B ≤ b) (hC : M.pr β C ≤ c) :
    M.pr β A ≤ b + c := by
  simpa [pr] using prob_real_union_bound (M.P β) hABC hB hC

lemma Fgood_compl_subset {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 : ℕ → ℝ) (β : Vec (M.m + 1)) :
    (M.Fgood eta1 eta2 eta3 eta4 β)ᶜ ⊆
      (M.F1 eta1 β)ᶜ ∪ ((M.F2 eta2 β)ᶜ ∪
        ((M.F3 eta3 β)ᶜ ∪ (M.F4 eta4 β)ᶜ)) := by
  intro ω hω
  simp only [Fgood, F1, F2, F3, F4, Set.mem_compl_iff, Set.mem_setOf_eq,
    Set.mem_union] at hω ⊢
  tauto

lemma Fall_compl_subset {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ) (β : Vec (M.m + 1)) :
    (M.Fall eta1 eta2 eta3 eta4 eta5 β)ᶜ ⊆
      (M.F1 eta1 β)ᶜ ∪ ((M.F2 eta2 β)ᶜ ∪
        ((M.F3 eta3 β)ᶜ ∪ ((M.F4 eta4 β)ᶜ ∪ (M.F5 eta5 β)ᶜ))) := by
  intro ω hω
  simp only [Fall, F1, F2, F3, F4, F5, Set.mem_compl_iff, Set.mem_setOf_eq,
    Set.mem_union] at hω ⊢
  tauto

lemma pr_Fgood_compl_le {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 : ℕ → ℝ) (β : Vec (M.m + 1)) {e1 e2 e3 e4 : ℝ}
    (h1 : M.pr β (M.F1 eta1 β)ᶜ ≤ e1)
    (h2 : M.pr β (M.F2 eta2 β)ᶜ ≤ e2)
    (h3 : M.pr β (M.F3 eta3 β)ᶜ ≤ e3)
    (h4 : M.pr β (M.F4 eta4 β)ᶜ ≤ e4) :
    M.pr β (M.Fgood eta1 eta2 eta3 eta4 β)ᶜ ≤ e1 + e2 + e3 + e4 := by
  let R1 : Set M.Ω := (M.F2 eta2 β)ᶜ ∪
    ((M.F3 eta3 β)ᶜ ∪ (M.F4 eta4 β)ᶜ)
  let R2 : Set M.Ω := (M.F3 eta3 β)ᶜ ∪ (M.F4 eta4 β)ᶜ
  have hA : M.pr β (M.Fgood eta1 eta2 eta3 eta4 β)ᶜ ≤
      M.pr β ((M.F1 eta1 β)ᶜ ∪ R1) :=
    M.pr_mono β (M.Fgood_compl_subset eta1 eta2 eta3 eta4 β)
  have hB : M.pr β ((M.F1 eta1 β)ᶜ ∪ R1) ≤
      M.pr β (M.F1 eta1 β)ᶜ + M.pr β R1 := M.pr_union_le β _ _
  have hC : M.pr β R1 ≤
      M.pr β (M.F2 eta2 β)ᶜ + M.pr β R2 := M.pr_union_le β _ _
  have hD : M.pr β R2 ≤
      M.pr β (M.F3 eta3 β)ᶜ + M.pr β (M.F4 eta4 β)ᶜ := M.pr_union_le β _ _
  have hR1 : M.pr β R1 ≤
      M.pr β (M.F2 eta2 β)ᶜ +
        (M.pr β (M.F3 eta3 β)ᶜ + M.pr β (M.F4 eta4 β)ᶜ) := by
    exact le_trans hC (add_le_add (le_refl _) hD)
  have hUnion : M.pr β ((M.F1 eta1 β)ᶜ ∪ R1) ≤
      M.pr β (M.F1 eta1 β)ᶜ +
        (M.pr β (M.F2 eta2 β)ᶜ +
          (M.pr β (M.F3 eta3 β)ᶜ + M.pr β (M.F4 eta4 β)ᶜ)) := by
    exact le_trans hB (add_le_add (le_refl _) hR1)
  have hFinal : M.pr β (M.F1 eta1 β)ᶜ +
        (M.pr β (M.F2 eta2 β)ᶜ +
          (M.pr β (M.F3 eta3 β)ᶜ + M.pr β (M.F4 eta4 β)ᶜ)) ≤
      e1 + e2 + e3 + e4 := by
    have ha : M.pr β (M.F1 eta1 β)ᶜ + M.pr β (M.F2 eta2 β)ᶜ ≤ e1 + e2 :=
      add_le_add h1 h2
    have hb : M.pr β (M.F3 eta3 β)ᶜ + M.pr β (M.F4 eta4 β)ᶜ ≤ e3 + e4 :=
      add_le_add h3 h4
    have hc := add_le_add ha hb
    linarith [hc]
  exact le_trans hA (le_trans hUnion hFinal)

lemma pr_Fall_compl_le {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ) (β : Vec (M.m + 1))
    {e1 e2 e3 e4 e5 : ℝ}
    (h1 : M.pr β (M.F1 eta1 β)ᶜ ≤ e1)
    (h2 : M.pr β (M.F2 eta2 β)ᶜ ≤ e2)
    (h3 : M.pr β (M.F3 eta3 β)ᶜ ≤ e3)
    (h4 : M.pr β (M.F4 eta4 β)ᶜ ≤ e4)
    (h5 : M.pr β (M.F5 eta5 β)ᶜ ≤ e5) :
    M.pr β (M.Fall eta1 eta2 eta3 eta4 eta5 β)ᶜ ≤
      e1 + e2 + e3 + e4 + e5 := by
  let R1 : Set M.Ω := (M.F2 eta2 β)ᶜ ∪
    ((M.F3 eta3 β)ᶜ ∪ ((M.F4 eta4 β)ᶜ ∪ (M.F5 eta5 β)ᶜ))
  let R2 : Set M.Ω := (M.F3 eta3 β)ᶜ ∪ ((M.F4 eta4 β)ᶜ ∪ (M.F5 eta5 β)ᶜ)
  let R3 : Set M.Ω := (M.F4 eta4 β)ᶜ ∪ (M.F5 eta5 β)ᶜ
  have hA : M.pr β (M.Fall eta1 eta2 eta3 eta4 eta5 β)ᶜ ≤
      M.pr β ((M.F1 eta1 β)ᶜ ∪ R1) :=
    M.pr_mono β (M.Fall_compl_subset eta1 eta2 eta3 eta4 eta5 β)
  have hB : M.pr β ((M.F1 eta1 β)ᶜ ∪ R1) ≤
      M.pr β (M.F1 eta1 β)ᶜ + M.pr β R1 := M.pr_union_le β _ _
  have hC : M.pr β R1 ≤ M.pr β (M.F2 eta2 β)ᶜ + M.pr β R2 :=
    M.pr_union_le β _ _
  have hD : M.pr β R2 ≤ M.pr β (M.F3 eta3 β)ᶜ + M.pr β R3 :=
    M.pr_union_le β _ _
  have hE : M.pr β R3 ≤
      M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ := M.pr_union_le β _ _
  have hR2 : M.pr β R2 ≤
      M.pr β (M.F3 eta3 β)ᶜ +
        (M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ) :=
    le_trans hD (add_le_add (le_refl _) hE)
  have hR1 : M.pr β R1 ≤
      M.pr β (M.F2 eta2 β)ᶜ +
        (M.pr β (M.F3 eta3 β)ᶜ +
          (M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ)) :=
    le_trans hC (add_le_add (le_refl _) hR2)
  have hUnion : M.pr β ((M.F1 eta1 β)ᶜ ∪ R1) ≤
      M.pr β (M.F1 eta1 β)ᶜ +
        (M.pr β (M.F2 eta2 β)ᶜ +
          (M.pr β (M.F3 eta3 β)ᶜ +
            (M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ))) :=
    le_trans hB (add_le_add (le_refl _) hR1)
  have hFinal : M.pr β (M.F1 eta1 β)ᶜ +
        (M.pr β (M.F2 eta2 β)ᶜ +
          (M.pr β (M.F3 eta3 β)ᶜ +
            (M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ))) ≤
      e1 + e2 + e3 + e4 + e5 := by
    have h12 : M.pr β (M.F1 eta1 β)ᶜ + M.pr β (M.F2 eta2 β)ᶜ ≤ e1 + e2 :=
      add_le_add h1 h2
    have h345 : M.pr β (M.F3 eta3 β)ᶜ +
        (M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ) ≤
        e3 + (e4 + e5) := by
      exact add_le_add h3 (add_le_add h4 h5)
    have hmain : M.pr β (M.F1 eta1 β)ᶜ +
        (M.pr β (M.F2 eta2 β)ᶜ +
          (M.pr β (M.F3 eta3 β)ᶜ +
            (M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ))) =
        (M.pr β (M.F1 eta1 β)ᶜ + M.pr β (M.F2 eta2 β)ᶜ) +
          (M.pr β (M.F3 eta3 β)ᶜ +
            (M.pr β (M.F4 eta4 β)ᶜ + M.pr β (M.F5 eta5 β)ᶜ)) := by ring
    rw [hmain]
    have hsum := add_le_add h12 h345
    linarith [hsum]
  exact le_trans hA (le_trans hUnion hFinal)

lemma UnEst_error_on_Fgood {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 : ℕ → ℝ) (β : Vec (M.m + 1))
    (hη1 : 0 ≤ eta1 n) (hη2 : 0 ≤ eta2 n)
    (hη3 : 0 ≤ eta3 n) (hη4 : 0 ≤ eta4 n)
    (C0 : ℝ) (hC0 : 0 < C0) (hIstar : C0 ≤ M.IStarPartial β) :
    ∀ ω ∈ M.Fgood eta1 eta2 eta3 eta4 β,
      |M.UnEst β ω - M.UnStar β ω| ≤
        Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n) /
          Real.sqrt C0 := by
  intro ω hω
  let e : ℝ := eta2 n * eta3 n + eta1 n * eta4 n
  have he : 0 ≤ e := by
    dsimp [e]
    exact add_nonneg (mul_nonneg hη2 hη3) (mul_nonneg hη1 hη4)
  have hIstar_pos : 0 < M.IStarPartial β := lt_of_lt_of_le hC0 hIstar
  have hsqrt_pos : 0 < Real.sqrt (M.IStarPartial β) := Real.sqrt_pos_of_pos hIstar_pos
  have hsqrtC_pos : 0 < Real.sqrt C0 := Real.sqrt_pos_of_pos hC0
  have hsqrt_le : Real.sqrt C0 ≤ Real.sqrt (M.IStarPartial β) :=
    Real.sqrt_le_sqrt hIstar
  have hscore : |M.Sest ω - M.Sstar β ω| ≤ e := by
    simpa [e] using M.score_error_on_Fgood eta1 eta2 eta3 eta4 β ω hω
  have hdiff : M.UnEst β ω - M.UnStar β ω =
      (Real.sqrt (n : ℝ) / Real.sqrt (M.IStarPartial β)) *
        (M.Sest ω - M.Sstar β ω) := by
    simp [UnEst, UnStar]
    ring
  have hratio_nonneg : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt (M.IStarPartial β) :=
    div_nonneg (Real.sqrt_nonneg _) (le_of_lt hsqrt_pos)
  have hnum_nonneg : 0 ≤ Real.sqrt (n : ℝ) * e :=
    mul_nonneg (Real.sqrt_nonneg _) he
  have hstep : |M.UnEst β ω - M.UnStar β ω| ≤
      Real.sqrt (n : ℝ) * e / Real.sqrt (M.IStarPartial β) := by
    rw [hdiff, abs_mul]
    have habs : |Real.sqrt (n : ℝ) / Real.sqrt (M.IStarPartial β)| =
        Real.sqrt (n : ℝ) / Real.sqrt (M.IStarPartial β) := abs_of_nonneg hratio_nonneg
    calc
      |Real.sqrt (n : ℝ) / Real.sqrt (M.IStarPartial β)| *
          |M.Sest ω - M.Sstar β ω|
          = (Real.sqrt (n : ℝ) / Real.sqrt (M.IStarPartial β)) *
              |M.Sest ω - M.Sstar β ω| := by rw [habs]
      _ ≤ (Real.sqrt (n : ℝ) / Real.sqrt (M.IStarPartial β)) * e :=
        mul_le_mul_of_nonneg_left hscore hratio_nonneg
      _ = Real.sqrt (n : ℝ) * e / Real.sqrt (M.IStarPartial β) := by ring
  have hdiv : Real.sqrt (n : ℝ) * e / Real.sqrt (M.IStarPartial β) ≤
      Real.sqrt (n : ℝ) * e / Real.sqrt C0 := by
    rw [div_le_div_iff₀ hsqrt_pos hsqrtC_pos]
    exact mul_le_mul_of_nonneg_left hsqrt_le hnum_nonneg
  exact le_trans hstep (by simpa [e] using hdiv)

lemma UnEst_cdf_abs_le {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 : ℕ → ℝ) (β : Vec (M.m + 1))
    {q εc δ : ℝ} (hq_nonneg : 0 ≤ q)
    (hq : ∀ ω ∈ M.Fgood eta1 eta2 eta3 eta4 β,
      |M.UnEst β ω - M.UnStar β ω| ≤ q)
    (hbad : M.pr β (M.Fgood eta1 eta2 eta3 eta4 β)ᶜ ≤ δ)
    (hCLT : ∀ s : ℝ,
      |M.pr β {ω | M.UnStar β ω ≤ s} - Phi s| ≤ εc) :
    ∀ t : ℝ,
      |M.pr β {ω | M.UnEst β ω ≤ t} - Phi t| ≤
        εc + δ + q * (Real.sqrt (2 * Real.pi))⁻¹ := by
  intro t
  let E := M.Fgood eta1 eta2 eta3 eta4 β
  have hbadE : M.pr β Eᶜ ≤ δ := hbad
  have hUpperSub : {ω : M.Ω | M.UnEst β ω ≤ t} ⊆
      {ω : M.Ω | M.UnStar β ω ≤ t + q} ∪ Eᶜ := by
    intro ω hω
    by_cases hE : ω ∈ E
    · left
      have hd := hq ω hE
      have hsym : M.UnStar β ω - M.UnEst β ω ≤ q := by
        have h1 : M.UnStar β ω - M.UnEst β ω ≤
            |M.UnStar β ω - M.UnEst β ω| := le_abs_self _
        have h2 : |M.UnStar β ω - M.UnEst β ω| =
            |M.UnEst β ω - M.UnStar β ω| := abs_sub_comm _ _
        linarith
      have hle : M.UnEst β ω ≤ t := hω
      have : M.UnStar β ω ≤ t + q := by linarith
      exact this
    · right
      exact hE
  have hLowerSub : {ω : M.Ω | M.UnStar β ω ≤ t - q} ⊆
      {ω : M.Ω | M.UnEst β ω ≤ t} ∪ Eᶜ := by
    intro ω hω
    by_cases hE : ω ∈ E
    · left
      have hd := hq ω hE
      have hle : M.UnEst β ω - M.UnStar β ω ≤ q :=
        le_trans (le_abs_self _) hd
      have hX : M.UnStar β ω ≤ t - q := hω
      have : M.UnEst β ω ≤ t := by linarith
      exact this
    · right
      exact hE
  have hUpperBound : M.pr β {ω : M.Ω | M.UnEst β ω ≤ t} ≤
      M.pr β {ω : M.Ω | M.UnStar β ω ≤ t + q} + M.pr β Eᶜ :=
    le_trans (M.pr_mono β hUpperSub)
      (M.pr_union_le β {ω : M.Ω | M.UnStar β ω ≤ t + q} Eᶜ)
  have hLowerBound : M.pr β {ω : M.Ω | M.UnStar β ω ≤ t - q} ≤
      M.pr β {ω : M.Ω | M.UnEst β ω ≤ t} + M.pr β Eᶜ :=
    le_trans (M.pr_mono β hLowerSub)
      (M.pr_union_le β {ω : M.Ω | M.UnEst β ω ≤ t} Eᶜ)
  have hCLTpos := abs_le.mp (hCLT (t + q))
  have hCLTneg := abs_le.mp (hCLT (t - q))
  have hprB_le : M.pr β {ω : M.Ω | M.UnStar β ω ≤ t + q} ≤
      Phi (t + q) + εc := by linarith [hCLTpos.2]
  have hprD_ge : Phi (t - q) - εc ≤
      M.pr β {ω : M.Ω | M.UnStar β ω ≤ t - q} := by linarith [hCLTneg.1]
  have hPhiUpper : Phi (t + q) - Phi t ≤ q * (Real.sqrt (2 * Real.pi))⁻¹ := by
    simpa using Phi_lipschitz_diff (a := t) (b := t + q) (by linarith)
  have hPhiLower : Phi t - Phi (t - q) ≤ q * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h := Phi_lipschitz_diff (a := t - q) (b := t) (by linarith)
    linarith
  have hUpper : M.pr β {ω : M.Ω | M.UnEst β ω ≤ t} - Phi t ≤
      εc + δ + q * (Real.sqrt (2 * Real.pi))⁻¹ := by
    linarith [hUpperBound, hprB_le, hbadE, hPhiUpper]
  have hLower : -(εc + δ + q * (Real.sqrt (2 * Real.pi))⁻¹) ≤
      M.pr β {ω : M.Ω | M.UnEst β ω ≤ t} - Phi t := by
    linarith [hLowerBound, hprD_ge, hbadE, hPhiLower]
  rw [abs_le]
  exact ⟨hLower, hUpper⟩

lemma Ihat_sub_IStarPartial_decomp {n : ℕ} (M : StatModel n)
    (β : Vec (M.m + 1)) (ω : M.Ω) :
    M.Ihat ω - M.IStarPartial β =
      (M.Hhat ω 0 0 - M.IStar β 0 0)
        - ∑ i : Fin M.m, (M.what ω i - M.wStar β i) * M.Hhat ω i.succ 0
        - ∑ i : Fin M.m, M.wStar β i *
            (M.Hhat ω i.succ 0 - M.IStar β i.succ 0) := by
  have h1 : (∑ i : Fin M.m,
      (M.what ω i - M.wStar β i) * M.Hhat ω i.succ 0) =
      (∑ i : Fin M.m, M.what ω i * M.Hhat ω i.succ 0) -
        ∑ i : Fin M.m, M.wStar β i * M.Hhat ω i.succ 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  have h2 : (∑ i : Fin M.m, M.wStar β i *
      (M.Hhat ω i.succ 0 - M.IStar β i.succ 0)) =
      (∑ i : Fin M.m, M.wStar β i * M.Hhat ω i.succ 0) -
        ∑ i : Fin M.m, M.wStar β i * M.IStar β i.succ 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    ring
  unfold IStarPartial Ihat
  rw [IStarQuad_eq_block, h1, h2]
  ring

lemma Ihat_error_on_F2F5 {n : ℕ} (M : StatModel n)
    (eta2 eta5 : ℕ → ℝ) (β : Vec (M.m + 1)) :
    ∀ ω ∈ M.F2 eta2 β ∩ M.F5 eta5 β,
      |M.Ihat ω - M.IStarPartial β| ≤ M.infoErrorBound eta2 eta5 β := by
  intro ω hω
  rcases hω with ⟨hF2, hF5⟩
  rw [F2] at hF2
  rw [F5] at hF5
  simp only [Set.mem_setOf_eq] at hF2 hF5
  let D : Matrix (Fin (M.m + 1)) (Fin (M.m + 1)) ℝ :=
    fun i j => M.Hhat ω i j - M.IStar β i j
  have hDmax : matMaxNorm D ≤ eta5 n := by
    simpa [D] using hF5
  have hη2 : 0 ≤ eta2 n := le_trans (l1_nonneg _) hF2
  have hη5 : 0 ≤ eta5 n := le_trans (matMaxNorm_nonneg D) hDmax
  have habs_entry : ∀ i j : Fin (M.m + 1), |D i j| ≤ eta5 n := by
    intro i j
    exact le_trans (abs_entry_le_matMaxNorm D i j) hDmax
  have h00 : |M.Hhat ω 0 0 - M.IStar β 0 0| ≤ eta5 n := habs_entry 0 0
  let rowH : Vec M.m := fun i : Fin M.m => M.Hhat ω i.succ 0
  let rowI : Vec M.m := fun i : Fin M.m => M.IStar β i.succ 0
  let rowD : Vec M.m := fun i : Fin M.m => rowH i - rowI i
  have hrowI_eq : rowI = (fun i : Fin M.m => M.IStar β 0 i.succ) := by
    ext i
    exact M.IStar_symm β i.succ 0
  have hrowI_norm : ‖rowI‖ = M.infoCrossNorm β := by
    rw [hrowI_eq]
    rfl
  have hrowD_entry : ∀ i : Fin M.m, |rowD i| ≤ eta5 n := by
    intro i
    simpa [rowD, rowH, rowI, D] using habs_entry i.succ 0
  have hrowD_norm : ‖rowD‖ ≤ eta5 n :=
    norm_le_of_forall_abs_le hη5 hrowD_entry
  have hrowH_decomp : rowH = rowI + rowD := by
    ext i
    simp [rowI, rowD]
  have hrowH_norm : ‖rowH‖ ≤ M.infoCrossNorm β + eta5 n := by
    calc
      ‖rowH‖ = ‖rowI + rowD‖ := by rw [hrowH_decomp]
      _ ≤ ‖rowI‖ + ‖rowD‖ := norm_add_le _ _
      _ ≤ M.infoCrossNorm β + eta5 n := by
        exact add_le_add (le_of_eq hrowI_norm) hrowD_norm
  have hterm2 : |∑ i : Fin M.m,
      (M.what ω i - M.wStar β i) * rowH i| ≤
      eta2 n * (M.infoCrossNorm β + eta5 n) := by
    calc
      |∑ i : Fin M.m, (M.what ω i - M.wStar β i) * rowH i|
          ≤ l1 (M.what ω - M.wStar β) * ‖rowH‖ :=
        abs_dot_le_l1_mul_norm (M.what ω - M.wStar β) rowH
      _ ≤ eta2 n * ‖rowH‖ := mul_le_mul_of_nonneg_right hF2 (norm_nonneg rowH)
      _ ≤ eta2 n * (M.infoCrossNorm β + eta5 n) :=
        mul_le_mul_of_nonneg_left hrowH_norm hη2
  have hterm3 : |∑ i : Fin M.m, M.wStar β i * rowD i| ≤
      l1 (M.wStar β) * eta5 n := by
    calc
      |∑ i : Fin M.m, M.wStar β i * rowD i|
          ≤ l1 (M.wStar β) * ‖rowD‖ := abs_dot_le_l1_mul_norm (M.wStar β) rowD
      _ ≤ l1 (M.wStar β) * eta5 n :=
        mul_le_mul_of_nonneg_left hrowD_norm (l1_nonneg _)
  have hdecomp := M.Ihat_sub_IStarPartial_decomp β ω
  rw [hdecomp]
  let A : ℝ := M.Hhat ω 0 0 - M.IStar β 0 0
  let B : ℝ := ∑ i : Fin M.m, (M.what ω i - M.wStar β i) * M.Hhat ω i.succ 0
  let C : ℝ := ∑ i : Fin M.m, M.wStar β i *
    (M.Hhat ω i.succ 0 - M.IStar β i.succ 0)
  have hB_eq : B = ∑ i : Fin M.m, (M.what ω i - M.wStar β i) * rowH i := rfl
  have hC_eq : C = ∑ i : Fin M.m, M.wStar β i * rowD i := rfl
  have htri : |A - B - C| ≤ |A| + |B| + |C| := by
    have h_ab : |A - B| ≤ |A| + |B| := by
      simpa [sub_eq_add_neg, abs_neg] using abs_add_le A (-B)
    have h_abc : |(A - B) - C| ≤ |A - B| + |C| := by
      simpa [sub_eq_add_neg] using abs_add_le (A - B) (-C)
    linarith
  have hBC : |A| + |B| + |C| ≤
      eta5 n + eta2 n * (M.infoCrossNorm β + eta5 n) + l1 (M.wStar β) * eta5 n := by
    have hB' : |B| ≤ eta2 n * (M.infoCrossNorm β + eta5 n) := by
      rw [hB_eq]
      exact hterm2
    have hC' : |C| ≤ l1 (M.wStar β) * eta5 n := by
      rw [hC_eq]
      exact hterm3
    have hA' : |A| ≤ eta5 n := by
      simpa [A] using h00
    linarith
  calc
    |A - B - C| ≤ |A| + |B| + |C| := htri
    _ ≤ eta5 n + eta2 n * (M.infoCrossNorm β + eta5 n) +
          l1 (M.wStar β) * eta5 n := hBC
    _ = M.infoErrorBound eta2 eta5 β := by
      simp [infoErrorBound]
      ring

lemma Ihat_ge_and_ratio_on_Fall {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ) (β : Vec (M.m + 1))
    (C0 δ : ℝ) (hC0 : 0 < C0) (hIstar : C0 ≤ M.IStarPartial β)
    (hδ : 0 < δ)
    (hψhalf : M.infoErrorBound eta2 eta5 β ≤ C0 / 2)
    (hψrat : M.infoErrorBound eta2 eta5 β ≤ C0 * δ ^ 2 / 2) :
    ∀ ω ∈ M.Fall eta1 eta2 eta3 eta4 eta5 β,
      (C0 / 2 ≤ M.Ihat ω) ∧ |1 - M.normRatio β ω| ≤ δ ^ 2 / 2 := by
  intro ω hω
  simp only [Fall, Set.mem_setOf_eq] at hω
  rcases hω with ⟨_, hF2, _, _, hF5⟩
  have hdiff := M.Ihat_error_on_F2F5 eta2 eta5 β ω ⟨hF2, hF5⟩
  have hIhat_ge : C0 / 2 ≤ M.Ihat ω := by
    have habs : M.IStarPartial β - M.Ihat ω ≤
        |M.Ihat ω - M.IStarPartial β| := by
      have h := le_abs_self (M.IStarPartial β - M.Ihat ω)
      simpa [abs_sub_comm] using h
    linarith
  have hIhat_pos : 0 < M.Ihat ω :=
    lt_of_lt_of_le (by linarith : 0 < C0 / 2) hIhat_ge
  have hIstar_pos : 0 < M.IStarPartial β := lt_of_lt_of_le hC0 hIstar
  let a : ℝ := Real.sqrt (M.Ihat ω)
  let b : ℝ := Real.sqrt (M.IStarPartial β)
  have ha_pos : 0 < a := Real.sqrt_pos_of_pos hIhat_pos
  have hb_pos : 0 < b := Real.sqrt_pos_of_pos hIstar_pos
  have hsum_pos : 0 < a + b := add_pos ha_pos hb_pos
  have hIhat_nonneg : 0 ≤ M.Ihat ω := le_of_lt hIhat_pos
  have hIstar_nonneg : 0 ≤ M.IStarPartial β := le_of_lt hIstar_pos
  have hfac : a - b = (M.Ihat ω - M.IStarPartial β) / (a + b) := by
    rw [eq_div_iff (ne_of_gt hsum_pos)]
    calc
      (a - b) * (a + b) = a ^ 2 - b ^ 2 := by ring
      _ = M.Ihat ω - M.IStarPartial β := by
        rw [Real.sq_sqrt hIhat_nonneg, Real.sq_sqrt hIstar_nonneg]
  have hratio_eq : 1 - M.normRatio β ω =
      (M.Ihat ω - M.IStarPartial β) / (a * (a + b)) := by
    rw [normRatio, if_pos hIhat_pos]
    have h1 : 1 - b / a = (a - b) / a := by
      field_simp [ne_of_gt ha_pos]
    rw [h1, hfac]
    field_simp [ne_of_gt ha_pos, ne_of_gt hsum_pos]
  have hden_pos : 0 < a * (a + b) := mul_pos ha_pos hsum_pos
  have hhalf_pos : 0 < C0 / 2 := by linarith
  let sc : ℝ := Real.sqrt (C0 / 2)
  have hsc_pos : 0 < sc := Real.sqrt_pos_of_pos hhalf_pos
  have ha_ge : sc ≤ a := Real.sqrt_le_sqrt hIhat_ge
  have hb_ge : sc ≤ b := Real.sqrt_le_sqrt (by linarith : C0 / 2 ≤ M.IStarPartial β)
  have hsum_ge : 2 * sc ≤ a + b := by linarith
  have hden_ge : C0 ≤ a * (a + b) := by
    have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
    have hstep1 : sc * (2 * sc) ≤ a * (2 * sc) :=
      mul_le_mul_of_nonneg_right ha_ge (by positivity)
    have hstep2 : a * (2 * sc) ≤ a * (a + b) :=
      mul_le_mul_of_nonneg_left hsum_ge ha_nonneg
    have hcalc : 2 * sc * sc = C0 := by
      have hsc_sq : sc * sc = C0 / 2 := by
        dsimp [sc]
        rw [← sq]
        exact Real.sq_sqrt (le_of_lt hhalf_pos)
      calc
        2 * sc * sc = 2 * (sc * sc) := by ring
        _ = 2 * (C0 / 2) := by rw [hsc_sq]
        _ = C0 := by ring
    have hstep1' : 2 * sc * sc ≤ a * (2 * sc) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hstep1
    linarith
  have hbound1 : |1 - M.normRatio β ω| ≤
      |M.Ihat ω - M.IStarPartial β| / C0 := by
    rw [hratio_eq, abs_div, abs_of_pos hden_pos, div_le_div_iff₀ hden_pos hC0]
    exact mul_le_mul_of_nonneg_left hden_ge (abs_nonneg _)
  have hbound2 : |M.Ihat ω - M.IStarPartial β| / C0 ≤
      M.infoErrorBound eta2 eta5 β / C0 :=
    div_le_div_of_nonneg_right hdiff (le_of_lt hC0)
  have hbound3 : M.infoErrorBound eta2 eta5 β / C0 ≤ δ ^ 2 / 2 := by
    have h := div_le_div_of_nonneg_right hψrat (le_of_lt hC0)
    have h' : M.infoErrorBound eta2 eta5 β / C0 ≤
        (C0 * δ ^ 2 / 2) / C0 := h
    have hcalc : (C0 * δ ^ 2 / 2) / C0 = δ ^ 2 / 2 := by
      field_simp [ne_of_gt hC0]
    rwa [hcalc] at h'
  exact ⟨hIhat_ge, le_trans hbound1 (le_trans hbound2 hbound3)⟩

lemma Uhat_eq_mul_ratio {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    (ω : M.Ω) (hIhat_pos : 0 < M.Ihat ω)
    (hIstar_pos : 0 < M.IStarPartial β) :
    M.Uhat ω = M.UnEst β ω * M.normRatio β ω := by
  have hIhat_ne : Real.sqrt (M.Ihat ω) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos hIhat_pos)
  have hIstar_ne : Real.sqrt (M.IStarPartial β) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos_of_pos hIstar_pos)
  simp only [Uhat, UnEst, normRatio, if_pos hIhat_pos]
  field_simp [hIhat_ne, hIstar_ne]

lemma UnStar_abs_tail_le {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1))
    {T εc : ℝ} (hT : 0 < T)
    (hCLT : ∀ s : ℝ,
      |M.pr β {ω | M.UnStar β ω ≤ s} - Phi s| ≤ εc) :
    M.pr β {ω | |M.UnStar β ω| ≥ 2 * T} ≤ 2 * Phi (-T) + 2 * εc := by
  have h := prob_abs_tail_le_of_cdf (M.P β) (M.UnStar β)
    (M.UnStar_measurable β) T εc hT (by simpa [pr] using hCLT)
  simpa [pr] using h

lemma Uhat_cdf_abs_le {n : ℕ} (M : StatModel n)
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ) (β : Vec (M.m + 1))
    (C0 T δ q εc bE bF : ℝ)
    (hC0 : 0 < C0) (hIstar : C0 ≤ M.IStarPartial β) (hT : 0 < T)
    (hδ : 0 < δ) (hq_nonneg : 0 ≤ q)
    (hq : ∀ ω ∈ M.Fgood eta1 eta2 eta3 eta4 β,
      |M.UnEst β ω - M.UnStar β ω| ≤ q)
    (hIhat_lower : ∀ ω ∈ M.Fall eta1 eta2 eta3 eta4 eta5 β,
      C0 / 2 ≤ M.Ihat ω)
    (hRatio_lower : ∀ ω ∈ M.Fall eta1 eta2 eta3 eta4 eta5 β,
      |1 - M.normRatio β ω| ≤ δ ^ 2 / 2)
    (hThreshold : 2 * T ≤ δ⁻¹ - q)
    (hEbad : M.pr β (M.Fgood eta1 eta2 eta3 eta4 β)ᶜ ≤ bE)
    (hFbad : M.pr β (M.Fall eta1 eta2 eta3 eta4 eta5 β)ᶜ ≤ bF)
    (hCLT : ∀ s : ℝ,
      |M.pr β {ω | M.UnStar β ω ≤ s} - Phi s| ≤ εc) :
    ∀ t : ℝ,
      |M.pr β {ω | M.Uhat ω ≤ t} - Phi t| ≤
        εc + (δ + q) * (Real.sqrt (2 * Real.pi))⁻¹ + 2 * bE + bF +
          (2 * Phi (-T) + 2 * εc) := by
  let E := M.Fgood eta1 eta2 eta3 eta4 β
  let F := M.Fall eta1 eta2 eta3 eta4 eta5 β
  let BadTail : Set M.Ω := {ω | δ⁻¹ ≤ |M.UnEst β ω|}
  have hEbadE : M.pr β Eᶜ ≤ bE := hEbad
  have hFbadF : M.pr β Fᶜ ≤ bF := hFbad
  have hIstar_pos : 0 < M.IStarPartial β := lt_of_lt_of_le hC0 hIstar
  have hZdiff : ∀ ω : M.Ω, ω ∈ E → ω ∈ F → |M.UnEst β ω| < δ⁻¹ →
      |M.Uhat ω - M.UnEst β ω| < δ := by
    intro ω hE hF hYabs
    have hIhat_ge : C0 / 2 ≤ M.Ihat ω := hIhat_lower ω hF
    have hIpos : 0 < M.Ihat ω :=
      lt_of_lt_of_le (by linarith : 0 < C0 / 2) hIhat_ge
    have hZeq := M.Uhat_eq_mul_ratio β ω hIpos hIstar_pos
    have hdiff : M.Uhat ω - M.UnEst β ω =
        M.UnEst β ω * (M.normRatio β ω - 1) := by
      rw [hZeq]
      ring
    have hratio1 : |M.normRatio β ω - 1| = |1 - M.normRatio β ω| := by
      rw [abs_sub_comm]
    have hle : |M.Uhat ω - M.UnEst β ω| ≤ |M.UnEst β ω| * (δ ^ 2 / 2) := by
      rw [hdiff, abs_mul, hratio1]
      exact mul_le_mul_of_nonneg_left (hRatio_lower ω hF) (abs_nonneg _)
    have htail_lt : |M.UnEst β ω| * (δ ^ 2 / 2) < δ := by
      have h1 : |M.UnEst β ω| * (δ ^ 2 / 2) < δ⁻¹ * (δ ^ 2 / 2) :=
        mul_lt_mul_of_pos_right hYabs (by positivity)
      have hcalc : δ⁻¹ * (δ ^ 2 / 2) = δ / 2 := by
        field_simp [ne_of_gt hδ]
      rw [hcalc] at h1
      linarith
    exact lt_of_le_of_lt hle htail_lt
  have hTailSub : BadTail ⊆ {ω : M.Ω | |M.UnStar β ω| ≥ 2 * T} ∪ Eᶜ := by
    intro ω hω
    by_cases hE : ω ∈ E
    · left
      have hqω := hq ω hE
      have htri : |M.UnEst β ω| ≤ |M.UnStar β ω| + q := by
        have h1 : |M.UnEst β ω| =
            |(M.UnEst β ω - M.UnStar β ω) + M.UnStar β ω| := by
          rw [sub_add_cancel]
        calc
          |M.UnEst β ω| =
              |(M.UnEst β ω - M.UnStar β ω) + M.UnStar β ω| := h1
          _ ≤ |M.UnEst β ω - M.UnStar β ω| + |M.UnStar β ω| := abs_add_le _ _
          _ ≤ q + |M.UnStar β ω| := add_le_add hqω (le_refl _)
          _ = |M.UnStar β ω| + q := by ring
      have hYabs : δ⁻¹ ≤ |M.UnEst β ω| := hω
      have : 2 * T ≤ |M.UnStar β ω| := by linarith
      exact this
    · right
      exact hE
  let Bad : Set M.Ω := Eᶜ ∪ (Fᶜ ∪ BadTail)
  have hBadBound : M.pr β Bad ≤
      2 * bE + bF + (2 * Phi (-T) + 2 * εc) := by
    have hTailBound : M.pr β BadTail ≤ (2 * Phi (-T) + 2 * εc) + bE := by
      have hmono : M.pr β BadTail ≤
          M.pr β ({ω : M.Ω | |M.UnStar β ω| ≥ 2 * T} ∪ Eᶜ) :=
        M.pr_mono β hTailSub
      have hunion := M.pr_union_le β {ω : M.Ω | |M.UnStar β ω| ≥ 2 * T} Eᶜ
      have htail := M.UnStar_abs_tail_le β hT hCLT
      exact le_trans hmono (le_trans hunion (add_le_add htail hEbadE))
    calc
      M.pr β Bad ≤ M.pr β Eᶜ + M.pr β (Fᶜ ∪ BadTail) :=
        M.pr_union_le β Eᶜ (Fᶜ ∪ BadTail)
      _ ≤ M.pr β Eᶜ + (M.pr β Fᶜ + M.pr β BadTail) :=
        add_le_add (le_refl _) (M.pr_union_le β Fᶜ BadTail)
      _ ≤ bE + (bF + ((2 * Phi (-T) + 2 * εc) + bE)) :=
        add_le_add hEbadE (add_le_add hFbadF hTailBound)
      _ = 2 * bE + bF + (2 * Phi (-T) + 2 * εc) := by ring
  intro t
  have hUpperSub : {ω : M.Ω | M.Uhat ω ≤ t} ⊆
      {ω : M.Ω | M.UnStar β ω ≤ t + δ + q} ∪ Bad := by
    intro ω hω
    by_cases hE : ω ∈ E
    · by_cases hF : ω ∈ F
      · by_cases hTail : ω ∈ BadTail
        · exact Or.inr (Or.inr (Or.inr hTail))
        · left
          have hYabs : |M.UnEst β ω| < δ⁻¹ := lt_of_not_ge hTail
          have hZd := hZdiff ω hE hF hYabs
          have hZle : M.Uhat ω ≤ t := hω
          have hYle : M.UnEst β ω ≤ t + δ := by
            have hsub : M.UnEst β ω - M.Uhat ω ≤
                |M.Uhat ω - M.UnEst β ω| := by
              have h := le_abs_self (M.UnEst β ω - M.Uhat ω)
              simpa [abs_sub_comm] using h
            linarith
          have hqω := hq ω hE
          have hXY : M.UnStar β ω - M.UnEst β ω ≤ q := by
            have h1 : M.UnStar β ω - M.UnEst β ω ≤
                |M.UnStar β ω - M.UnEst β ω| := le_abs_self _
            have h2 : |M.UnStar β ω - M.UnEst β ω| =
                |M.UnEst β ω - M.UnStar β ω| := abs_sub_comm _ _
            linarith
          have : M.UnStar β ω ≤ t + δ + q := by linarith
          exact this
      · exact Or.inr (Or.inr (Or.inl hF))
    · exact Or.inr (Or.inl hE)
  have hLowerSub : {ω : M.Ω | M.UnStar β ω ≤ t - δ - q} ⊆
      {ω : M.Ω | M.Uhat ω ≤ t} ∪ Bad := by
    intro ω hω
    by_cases hE : ω ∈ E
    · by_cases hF : ω ∈ F
      · by_cases hTail : ω ∈ BadTail
        · exact Or.inr (Or.inr (Or.inr hTail))
        · left
          have hYabs : |M.UnEst β ω| < δ⁻¹ := lt_of_not_ge hTail
          have hZd := hZdiff ω hE hF hYabs
          have hX : M.UnStar β ω ≤ t - δ - q := hω
          have hqω := hq ω hE
          have hYle : M.UnEst β ω ≤ t - δ := by
            have hYX : M.UnEst β ω - M.UnStar β ω ≤ q :=
              le_trans (le_abs_self _) hqω
            linarith
          have hZY : M.Uhat ω - M.UnEst β ω ≤ δ :=
            le_of_lt (lt_of_le_of_lt (le_abs_self _) hZd)
          have : M.Uhat ω ≤ t := by linarith
          exact this
      · exact Or.inr (Or.inr (Or.inl hF))
    · exact Or.inr (Or.inl hE)
  have hUpperUnion : M.pr β {ω : M.Ω | M.Uhat ω ≤ t} ≤
      M.pr β {ω : M.Ω | M.UnStar β ω ≤ t + δ + q} + M.pr β Bad :=
    le_trans (M.pr_mono β hUpperSub)
      (M.pr_union_le β {ω : M.Ω | M.UnStar β ω ≤ t + δ + q} Bad)
  have hLowerUnion : M.pr β {ω : M.Ω | M.UnStar β ω ≤ t - δ - q} ≤
      M.pr β {ω : M.Ω | M.Uhat ω ≤ t} + M.pr β Bad :=
    le_trans (M.pr_mono β hLowerSub)
      (M.pr_union_le β {ω : M.Ω | M.Uhat ω ≤ t} Bad)
  have hCLTpos := abs_le.mp (hCLT (t + δ + q))
  have hCLTneg := abs_le.mp (hCLT (t - δ - q))
  have hprB_le : M.pr β {ω : M.Ω | M.UnStar β ω ≤ t + δ + q} ≤
      Phi (t + δ + q) + εc := by linarith [hCLTpos.2]
  have hprD_ge : Phi (t - δ - q) - εc ≤
      M.pr β {ω : M.Ω | M.UnStar β ω ≤ t - δ - q} := by linarith [hCLTneg.1]
  have hPhiUpper : Phi (t + δ + q) - Phi t ≤
      (δ + q) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h := Phi_lipschitz_diff (a := t) (b := t + δ + q) (by linarith)
    have harg : (t + δ + q) - t = δ + q := by ring
    rwa [harg] at h
  have hPhiLower : Phi t - Phi (t - δ - q) ≤
      (δ + q) * (Real.sqrt (2 * Real.pi))⁻¹ := by
    have h := Phi_lipschitz_diff (a := t - δ - q) (b := t) (by linarith)
    have harg : t - (t - δ - q) = δ + q := by ring
    rwa [harg] at h
  let tailN : ℝ := 2 * Phi (-T) + 2 * εc
  let total : ℝ := εc + (δ + q) * (Real.sqrt (2 * Real.pi))⁻¹ + 2 * bE + bF + tailN
  have hUpper : M.pr β {ω : M.Ω | M.Uhat ω ≤ t} - Phi t ≤ total := by
    have hbad : M.pr β Bad ≤ 2 * bE + bF + tailN := by
      simpa [tailN] using hBadBound
    linarith [hUpperUnion, hprB_le, hPhiUpper, hbad]
  have hLower : -total ≤ M.pr β {ω : M.Ω | M.Uhat ω ≤ t} - Phi t := by
    have hbad : M.pr β Bad ≤ 2 * bE + bF + tailN := by
      simpa [tailN] using hBadBound
    linarith [hLowerUnion, hprD_ge, hPhiLower, hbad]
  rw [abs_le]
  exact ⟨by simpa [total, tailN] using hLower, by simpa [total, tailN] using hUpper⟩

end StatModel

def Vanishes (a : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n| ≤ ε

structure UniformAssumptions
    (M : (n : ℕ) → StatModel n)
    (Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1)))
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ) where
  eta1_nonneg : ∀ n, 0 ≤ eta1 n
  eta2_nonneg : ∀ n, 0 ≤ eta2 n
  eta3_nonneg : ∀ n, 0 ≤ eta3 n
  eta4_nonneg : ∀ n, 0 ≤ eta4 n
  eta5_nonneg : ∀ n, 0 ≤ eta5 n
  eta1_vanishes : Vanishes eta1
  eta2_vanishes : Vanishes eta2
  eta3_vanishes : Vanishes eta3
  eta4_vanishes : Vanishes eta4
  eta5_vanishes : Vanishes eta5
  null_space : ∀ n (β : Vec ((M n).m + 1)), β ∈ Ω0 n → β 0 = 0
  C0 : ℝ
  C0_pos : 0 < C0
  IStar_lower : ∀ n (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
    C0 ≤ (M n).IStarPartial β
  F1_bad : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).pr β ((M n).F1 eta1 β)ᶜ ≤ ε
  F2_bad : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).pr β ((M n).F2 eta2 β)ᶜ ≤ ε
  F3_bad : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).pr β ((M n).F3 eta3 β)ᶜ ≤ ε
  F4_bad : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).pr β ((M n).F4 eta4 β)ᶜ ≤ ε
  F5_bad : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).pr β ((M n).F5 eta5 β)ᶜ ≤ ε
  CLT : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n → ∀ t : ℝ,
      |(M n).pr β {ω | (M n).UnStar β ω ≤ t} - Phi t| ≤ ε
  rate_wStar_eta5 : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      |l1 ((M n).wStar β) * eta5 n| ≤ ε
  rate_eta2_info : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      |eta2 n * (M n).infoCrossNorm β| ≤ ε
  rate_sqrtn : ∀ ε > 0, ∃ N, ∀ n ≥ N,
    ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      |Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n)| ≤ ε

lemma UniformAssumptions.Fgood_bad_le
    {M : (n : ℕ) → StatModel n}
    {Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1))}
    {eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ}
    (A : UniformAssumptions M Ω0 eta1 eta2 eta3 eta4 eta5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).pr β ((M n).Fgood eta1 eta2 eta3 eta4 β)ᶜ ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨N1, h1⟩ := A.F1_bad (ε / 4) hε4
  obtain ⟨N2, h2⟩ := A.F2_bad (ε / 4) hε4
  obtain ⟨N3, h3⟩ := A.F3_bad (ε / 4) hε4
  obtain ⟨N4, h4⟩ := A.F4_bad (ε / 4) hε4
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  intro n hn β hβ
  have hn1 : N1 ≤ n :=
    le_trans (le_max_left N1 N2)
      (le_trans (le_max_left (max N1 N2) (max N3 N4)) hn)
  have hn2 : N2 ≤ n :=
    le_trans (le_max_right N1 N2)
      (le_trans (le_max_left (max N1 N2) (max N3 N4)) hn)
  have hn3 : N3 ≤ n :=
    le_trans (le_max_left N3 N4)
      (le_trans (le_max_right (max N1 N2) (max N3 N4)) hn)
  have hn4 : N4 ≤ n :=
    le_trans (le_max_right N3 N4)
      (le_trans (le_max_right (max N1 N2) (max N3 N4)) hn)
  have hb1 : (M n).pr β ((M n).F1 eta1 β)ᶜ ≤ ε / 4 := h1 n hn1 β hβ
  have hb2 : (M n).pr β ((M n).F2 eta2 β)ᶜ ≤ ε / 4 := h2 n hn2 β hβ
  have hb3 : (M n).pr β ((M n).F3 eta3 β)ᶜ ≤ ε / 4 := h3 n hn3 β hβ
  have hb4 : (M n).pr β ((M n).F4 eta4 β)ᶜ ≤ ε / 4 := h4 n hn4 β hβ
  have hsum := (M n).pr_Fgood_compl_le eta1 eta2 eta3 eta4 β hb1 hb2 hb3 hb4
  have hcalc : ε / 4 + ε / 4 + ε / 4 + ε / 4 = ε := by ring
  linarith

lemma UniformAssumptions.Fall_bad_le
    {M : (n : ℕ) → StatModel n}
    {Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1))}
    {eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ}
    (A : UniformAssumptions M Ω0 eta1 eta2 eta3 eta4 eta5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).pr β ((M n).Fall eta1 eta2 eta3 eta4 eta5 β)ᶜ ≤ ε := by
  have hε5 : 0 < ε / 5 := by positivity
  obtain ⟨N1, h1⟩ := A.F1_bad (ε / 5) hε5
  obtain ⟨N2, h2⟩ := A.F2_bad (ε / 5) hε5
  obtain ⟨N3, h3⟩ := A.F3_bad (ε / 5) hε5
  obtain ⟨N4, h4⟩ := A.F4_bad (ε / 5) hε5
  obtain ⟨N5, h5⟩ := A.F5_bad (ε / 5) hε5
  refine ⟨max (max (max N1 N2) N3) (max N4 N5), ?_⟩
  intro n hn β hβ
  let N12 := max N1 N2
  let N123 := max N12 N3
  let N1234 := max N123 (max N4 N5)
  have hn1234 : N1234 ≤ n := hn
  have hN123_le : N123 ≤ N1234 := le_max_left N123 (max N4 N5)
  have hN12_le : N12 ≤ N123 := le_max_left N12 N3
  have hn1 : N1 ≤ n :=
    le_trans (le_max_left N1 N2) (le_trans hN12_le (le_trans hN123_le hn1234))
  have hn2 : N2 ≤ n :=
    le_trans (le_max_right N1 N2) (le_trans hN12_le (le_trans hN123_le hn1234))
  have hn3 : N3 ≤ n :=
    le_trans (le_max_right N12 N3) (le_trans hN123_le hn1234)
  have hN45_le : max N4 N5 ≤ N1234 := le_max_right N123 (max N4 N5)
  have hn4 : N4 ≤ n := le_trans (le_max_left N4 N5) (le_trans hN45_le hn1234)
  have hn5 : N5 ≤ n := le_trans (le_max_right N4 N5) (le_trans hN45_le hn1234)
  have hb1 : (M n).pr β ((M n).F1 eta1 β)ᶜ ≤ ε / 5 := h1 n hn1 β hβ
  have hb2 : (M n).pr β ((M n).F2 eta2 β)ᶜ ≤ ε / 5 := h2 n hn2 β hβ
  have hb3 : (M n).pr β ((M n).F3 eta3 β)ᶜ ≤ ε / 5 := h3 n hn3 β hβ
  have hb4 : (M n).pr β ((M n).F4 eta4 β)ᶜ ≤ ε / 5 := h4 n hn4 β hβ
  have hb5 : (M n).pr β ((M n).F5 eta5 β)ᶜ ≤ ε / 5 := h5 n hn5 β hβ
  have hsum := (M n).pr_Fall_compl_le eta1 eta2 eta3 eta4 eta5 β hb1 hb2 hb3 hb4 hb5
  have hcalc : ε / 5 + ε / 5 + ε / 5 + ε / 5 + ε / 5 = ε := by ring
  linarith

lemma UniformAssumptions.qBound_le
    {M : (n : ℕ) → StatModel n}
    {Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1))}
    {eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ}
    (A : UniformAssumptions M Ω0 eta1 eta2 eta3 eta4 eta5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n) /
          Real.sqrt A.C0 ≤ ε := by
  have hsqrtC : 0 < Real.sqrt A.C0 := Real.sqrt_pos_of_pos A.C0_pos
  have hεC : 0 < ε * Real.sqrt A.C0 := mul_pos hε hsqrtC
  obtain ⟨N, hN⟩ := A.rate_sqrtn (ε * Real.sqrt A.C0) hεC
  refine ⟨N, ?_⟩
  intro n hn β hβ
  have hnum_abs := hN n hn β hβ
  have hnum_le : Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n) ≤
      ε * Real.sqrt A.C0 := (abs_le.mp hnum_abs).2
  calc
    Real.sqrt (n : ℝ) * (eta2 n * eta3 n + eta1 n * eta4 n) /
        Real.sqrt A.C0
        ≤ (ε * Real.sqrt A.C0) / Real.sqrt A.C0 :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hsqrtC)
    _ = ε := by field_simp [ne_of_gt hsqrtC]

lemma UniformAssumptions.UnEst_cdf_conv
    {M : (n : ℕ) → StatModel n}
    {Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1))}
    {eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ}
    (A : UniformAssumptions M Ω0 eta1 eta2 eta3 eta4 eta5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n → ∀ t : ℝ,
      |(M n).pr β {ω | (M n).UnEst β ω ≤ t} - Phi t| ≤ ε := by
  let cphi : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hsqrt2pi : 0 < Real.sqrt (2 * Real.pi) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact Real.sqrt_pos_of_pos h2pi
  have hcphi_pos : 0 < cphi := inv_pos.mpr hsqrt2pi
  have hcphi1_pos : 0 < cphi + 1 := by linarith
  have hε4 : 0 < ε / 4 := by positivity
  have hεq : 0 < ε / (4 * (cphi + 1)) := by positivity
  obtain ⟨Nbad, hNbad⟩ := A.Fgood_bad_le hε4
  obtain ⟨Nq, hNq⟩ := A.qBound_le hεq
  obtain ⟨Nclt, hNclt⟩ := A.CLT (ε / 4) hε4
  refine ⟨max (max Nbad Nq) Nclt, ?_⟩
  intro n hn β hβ t
  have hNbad_le : Nbad ≤ n :=
    le_trans (le_max_left Nbad Nq)
      (le_trans (le_max_left (max Nbad Nq) Nclt) hn)
  have hNq_le : Nq ≤ n :=
    le_trans (le_max_right Nbad Nq)
      (le_trans (le_max_left (max Nbad Nq) Nclt) hn)
  have hNclt_le : Nclt ≤ n :=
    le_trans (le_max_right (max Nbad Nq) Nclt) hn
  let q : ℝ := Real.sqrt (n : ℝ) *
    (eta2 n * eta3 n + eta1 n * eta4 n) / Real.sqrt A.C0
  have he_nonneg : 0 ≤ eta2 n * eta3 n + eta1 n * eta4 n :=
    add_nonneg (mul_nonneg (A.eta2_nonneg n) (A.eta3_nonneg n))
      (mul_nonneg (A.eta1_nonneg n) (A.eta4_nonneg n))
  have hsqrtC_pos : 0 < Real.sqrt A.C0 := Real.sqrt_pos_of_pos A.C0_pos
  have hq_nonneg : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) he_nonneg) (le_of_lt hsqrtC_pos)
  have hq_point : ∀ ω ∈ (M n).Fgood eta1 eta2 eta3 eta4 β,
      |(M n).UnEst β ω - (M n).UnStar β ω| ≤ q := by
    intro ω hω
    have h := (M n).UnEst_error_on_Fgood eta1 eta2 eta3 eta4 β
      (A.eta1_nonneg n) (A.eta2_nonneg n) (A.eta3_nonneg n) (A.eta4_nonneg n)
      A.C0 A.C0_pos (A.IStar_lower n β hβ) ω hω
    simpa [q] using h
  have hbad : (M n).pr β ((M n).Fgood eta1 eta2 eta3 eta4 β)ᶜ ≤ ε / 4 :=
    hNbad n hNbad_le β hβ
  have hCLT : ∀ s : ℝ,
      |(M n).pr β {ω | (M n).UnStar β ω ≤ s} - Phi s| ≤ ε / 4 :=
    hNclt n hNclt_le β hβ
  have hbound := (M n).UnEst_cdf_abs_le eta1 eta2 eta3 eta4 β hq_nonneg
    hq_point hbad hCLT t
  have hqle : q ≤ ε / (4 * (cphi + 1)) := by
    simpa [q, cphi] using hNq n hNq_le β hβ
  have hratio : cphi / (cphi + 1) ≤ 1 := by
    rw [div_le_one hcphi1_pos]
    linarith
  have hqC : q * cphi ≤ ε / 4 := by
    calc
      q * cphi ≤ (ε / (4 * (cphi + 1))) * cphi :=
        mul_le_mul_of_nonneg_right hqle (le_of_lt hcphi_pos)
      _ = (ε / 4) * (cphi / (cphi + 1)) := by
        field_simp [ne_of_gt hcphi1_pos]
      _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left hratio (le_of_lt hε4)
      _ = ε / 4 := by ring
  have hbound' : |(M n).pr β {ω | (M n).UnEst β ω ≤ t} - Phi t| ≤
      ε / 4 + ε / 4 + ε / 4 := by
    calc
      |(M n).pr β {ω | (M n).UnEst β ω ≤ t} - Phi t|
          ≤ ε / 4 + ε / 4 + q * cphi := by
        simpa [cphi] using hbound
      _ ≤ ε / 4 + ε / 4 + ε / 4 := by linarith
  linarith

lemma UniformAssumptions.infoErrorBound_le
    {M : (n : ℕ) → StatModel n}
    {Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1))}
    {eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ}
    (A : UniformAssumptions M Ω0 eta1 eta2 eta3 eta4 eta5)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n →
      (M n).infoErrorBound eta2 eta5 β ≤ ε := by
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨N5, hN5⟩ := A.eta5_vanishes (ε / 4) hε4
  obtain ⟨Nw, hNw⟩ := A.rate_wStar_eta5 (ε / 4) hε4
  obtain ⟨Ni, hNi⟩ := A.rate_eta2_info (ε / 4) hε4
  obtain ⟨N2, hN2⟩ := A.eta2_vanishes 1 (by norm_num)
  refine ⟨max (max N5 N2) (max Nw Ni), ?_⟩
  intro n hn β hβ
  have hn5 : N5 ≤ n :=
    le_trans (le_max_left N5 N2)
      (le_trans (le_max_left (max N5 N2) (max Nw Ni)) hn)
  have hn2 : N2 ≤ n :=
    le_trans (le_max_right N5 N2)
      (le_trans (le_max_left (max N5 N2) (max Nw Ni)) hn)
  have hnw : Nw ≤ n :=
    le_trans (le_max_left Nw Ni)
      (le_trans (le_max_right (max N5 N2) (max Nw Ni)) hn)
  have hni : Ni ≤ n :=
    le_trans (le_max_right Nw Ni)
      (le_trans (le_max_right (max N5 N2) (max Nw Ni)) hn)
  have hη5_abs : |eta5 n| ≤ ε / 4 := hN5 n hn5
  have hη5_le : eta5 n ≤ ε / 4 :=
    (abs_of_nonneg (A.eta5_nonneg n)) ▸ hη5_abs
  have hη2_abs1 : |eta2 n| ≤ 1 := hN2 n hn2
  have hη2_le1 : eta2 n ≤ 1 := (abs_of_nonneg (A.eta2_nonneg n)) ▸ hη2_abs1
  have hw_le : eta5 n * l1 ((M n).wStar β) ≤ ε / 4 := by
    have h := hNw n hnw β hβ
    have h' : |l1 ((M n).wStar β) * eta5 n| ≤ ε / 4 := h
    have hle := (abs_le.mp h').2
    linarith [mul_comm (l1 ((M n).wStar β)) (eta5 n)]
  have hi_le : eta2 n * (M n).infoCrossNorm β ≤ ε / 4 :=
    (abs_le.mp (hNi n hni β hβ)).2
  have hprod_le : eta2 n * eta5 n ≤ ε / 4 := by
    calc
      eta2 n * eta5 n ≤ 1 * eta5 n :=
        mul_le_mul_of_nonneg_right hη2_le1 (A.eta5_nonneg n)
      _ = eta5 n := one_mul _
      _ ≤ ε / 4 := hη5_le
  have hinfo : (M n).infoErrorBound eta2 eta5 β =
      eta5 n + eta5 n * l1 ((M n).wStar β) +
        eta2 n * (M n).infoCrossNorm β + eta2 n * eta5 n := by
    simp [StatModel.infoErrorBound]
    ring
  rw [hinfo]
  linarith

theorem theorem_3_14
    (M : (n : ℕ) → StatModel n)
    (Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1)))
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ)
    (A : UniformAssumptions M Ω0 eta1 eta2 eta3 eta4 eta5) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N,
      ∀ (β : Vec ((M n).m + 1)), β ∈ Ω0 n → ∀ t : ℝ,
        |(M n).pr β {ω | (M n).Uhat ω ≤ t} - Phi t| < ε := by
  intro ε hε
  let η : ℝ := ε / 20
  have hη : 0 < η := by dsimp [η]; positivity
  let cphi : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hsqrt2pi : 0 < Real.sqrt (2 * Real.pi) := by
    have h2pi : 0 < 2 * Real.pi := by positivity
    exact Real.sqrt_pos_of_pos h2pi
  have hcphi_pos : 0 < cphi := inv_pos.mpr hsqrt2pi
  have hcphi1_pos : 0 < cphi + 1 := by linarith
  let qTarget : ℝ := η / (2 * (cphi + 1))
  have hqTarget_pos : 0 < qTarget := by dsimp [qTarget]; positivity
  obtain ⟨T, hTpos, hTtail⟩ := exists_two_Phi_neg_small hη
  let δ : ℝ := min (1 / (2 * T + η + 1)) (min 1 qTarget)
  have hden_pos : 0 < 2 * T + η + 1 := by linarith
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by positivity) (lt_min zero_lt_one hqTarget_pos)
  have hδ_le_bound : δ ≤ 1 / (2 * T + η + 1) := min_le_left _ _
  have hδ_le_qTarget : δ ≤ qTarget :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hδC : δ * cphi ≤ η / 2 := by
    have hqTargetC : qTarget * cphi ≤ η / 2 := by
      have hratio : cphi / (cphi + 1) ≤ 1 := by
        rw [div_le_one hcphi1_pos]
        linarith
      calc
        qTarget * cphi = (η / 2) * (cphi / (cphi + 1)) := by
          dsimp [qTarget]
          field_simp [ne_of_gt hcphi1_pos]
        _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = η / 2 := by ring
    exact le_trans (mul_le_mul_of_nonneg_right hδ_le_qTarget (le_of_lt hcphi_pos)) hqTargetC
  have hqTarget_eta : qTarget ≤ η := by
    have hden_ge : 1 ≤ 2 * (cphi + 1) := by linarith [hcphi_pos]
    dsimp [qTarget]
    rw [div_le_iff₀ (by positivity : 0 < 2 * (cphi + 1))]
    nlinarith [hη]
  obtain ⟨NbadE, hNbadE⟩ := A.Fgood_bad_le hη
  obtain ⟨NbadF, hNbadF⟩ := A.Fall_bad_le hη
  obtain ⟨Nclt, hNclt⟩ := A.CLT η hη
  obtain ⟨Nq, hNq⟩ := A.qBound_le hqTarget_pos
  let psiTarget : ℝ := min (A.C0 / 2) (A.C0 * δ ^ 2 / 2)
  have hpsiTarget_pos : 0 < psiTarget := by
    dsimp [psiTarget]
    have hhalf : 0 < A.C0 / 2 := by linarith [A.C0_pos]
    have hrat : 0 < A.C0 * δ ^ 2 / 2 := by
      exact div_pos (mul_pos A.C0_pos (pow_pos hδ_pos 2)) (by norm_num)
    exact lt_min hhalf hrat
  obtain ⟨Npsi, hNpsi⟩ := A.infoErrorBound_le hpsiTarget_pos
  let L : ℕ := max (max NbadE NbadF) Nclt
  let R : ℕ := max Nq Npsi
  refine ⟨max L R, ?_⟩
  intro n hn β hβ t
  have hnL : L ≤ n := le_trans (le_max_left L R) hn
  have hnR : R ≤ n := le_trans (le_max_right L R) hn
  have hn_badE : NbadE ≤ n :=
    le_trans (le_max_left NbadE NbadF)
      (le_trans (le_max_left (max NbadE NbadF) Nclt) hnL)
  have hn_badF : NbadF ≤ n :=
    le_trans (le_max_right NbadE NbadF)
      (le_trans (le_max_left (max NbadE NbadF) Nclt) hnL)
  have hn_clt : Nclt ≤ n :=
    le_trans (le_max_right (max NbadE NbadF) Nclt) hnL
  have hn_q : Nq ≤ n := le_trans (le_max_left Nq Npsi) hnR
  have hn_psi : Npsi ≤ n := le_trans (le_max_right Nq Npsi) hnR
  let Mn := M n
  let qBound : ℝ := Real.sqrt (n : ℝ) *
    (eta2 n * eta3 n + eta1 n * eta4 n) / Real.sqrt A.C0
  have hIstar : A.C0 ≤ Mn.IStarPartial β := A.IStar_lower n β hβ
  have he_nonneg : 0 ≤ eta2 n * eta3 n + eta1 n * eta4 n :=
    add_nonneg (mul_nonneg (A.eta2_nonneg n) (A.eta3_nonneg n))
      (mul_nonneg (A.eta1_nonneg n) (A.eta4_nonneg n))
  have hsqrtC_pos : 0 < Real.sqrt A.C0 := Real.sqrt_pos_of_pos A.C0_pos
  have hq_nonneg : 0 ≤ qBound := by
    dsimp [qBound]
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) he_nonneg) (le_of_lt hsqrtC_pos)
  have hq_le_target : qBound ≤ qTarget := by
    simpa [qBound] using hNq n hn_q β hβ
  have hq_le_eta : qBound ≤ η := le_trans hq_le_target hqTarget_eta
  have hq_point : ∀ ω ∈ Mn.Fgood eta1 eta2 eta3 eta4 β,
      |Mn.UnEst β ω - Mn.UnStar β ω| ≤ qBound := by
    intro ω hω
    have h := Mn.UnEst_error_on_Fgood eta1 eta2 eta3 eta4 β
      (A.eta1_nonneg n) (A.eta2_nonneg n) (A.eta3_nonneg n) (A.eta4_nonneg n)
      A.C0 A.C0_pos hIstar ω hω
    simpa [qBound] using h
  have hψ : Mn.infoErrorBound eta2 eta5 β ≤ psiTarget :=
    hNpsi n hn_psi β hβ
  have hψhalf : Mn.infoErrorBound eta2 eta5 β ≤ A.C0 / 2 :=
    le_trans hψ (min_le_left _ _)
  have hψrat : Mn.infoErrorBound eta2 eta5 β ≤ A.C0 * δ ^ 2 / 2 :=
    le_trans hψ (min_le_right _ _)
  have hFall_ratio := Mn.Ihat_ge_and_ratio_on_Fall eta1 eta2 eta3 eta4 eta5 β
    A.C0 δ A.C0_pos hIstar hδ_pos hψhalf hψrat
  have hIhat_lower : ∀ ω ∈ Mn.Fall eta1 eta2 eta3 eta4 eta5 β,
      A.C0 / 2 ≤ Mn.Ihat ω := fun ω hω => (hFall_ratio ω hω).1
  have hRatio_lower : ∀ ω ∈ Mn.Fall eta1 eta2 eta3 eta4 eta5 β,
      |1 - Mn.normRatio β ω| ≤ δ ^ 2 / 2 := fun ω hω => (hFall_ratio ω hω).2
  have hmul_den : (2 * T + η + 1) * δ ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hδ_le_bound hden_pos.le
    have h2 : (1 / (2 * T + η + 1)) * (2 * T + η + 1) = 1 := by
      field_simp [ne_of_gt hden_pos]
    linarith
  have hden_le_inv : 2 * T + η + 1 ≤ δ⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hδ_pos]
    exact hmul_den
  have hThreshold : 2 * T ≤ δ⁻¹ - qBound := by linarith
  have hqC : qBound * cphi ≤ η / 2 := by
    have h := mul_le_mul_of_nonneg_right hq_le_target (le_of_lt hcphi_pos)
    have hqTargetC : qTarget * cphi ≤ η / 2 := by
      have hratio : cphi / (cphi + 1) ≤ 1 := by
        rw [div_le_one hcphi1_pos]
        linarith
      calc
        qTarget * cphi = (η / 2) * (cphi / (cphi + 1)) := by
          dsimp [qTarget]
          field_simp [ne_of_gt hcphi1_pos]
        _ ≤ (η / 2) * 1 := mul_le_mul_of_nonneg_left hratio (by positivity)
        _ = η / 2 := by ring
    exact le_trans h hqTargetC
  have hdeltaqC : (δ + qBound) * cphi ≤ η := by
    calc
      (δ + qBound) * cphi = δ * cphi + qBound * cphi := by ring
      _ ≤ η / 2 + η / 2 := add_le_add hδC hqC
      _ = η := by ring
  have hEbad : Mn.pr β (Mn.Fgood eta1 eta2 eta3 eta4 β)ᶜ ≤ η :=
    hNbadE n hn_badE β hβ
  have hFbad : Mn.pr β (Mn.Fall eta1 eta2 eta3 eta4 eta5 β)ᶜ ≤ η :=
    hNbadF n hn_badF β hβ
  have hCLT : ∀ s : ℝ,
      |Mn.pr β {ω | Mn.UnStar β ω ≤ s} - Phi s| ≤ η :=
    hNclt n hn_clt β hβ
  have hU := Mn.Uhat_cdf_abs_le eta1 eta2 eta3 eta4 eta5 β
    A.C0 T δ qBound η η η A.C0_pos hIstar hTpos hδ_pos hq_nonneg
    hq_point hIhat_lower hRatio_lower hThreshold hEbad hFbad hCLT t
  have hU_bound : |Mn.pr β {ω | Mn.Uhat ω ≤ t} - Phi t| ≤
      η + η + 2 * η + η + (η + 2 * η) := by
    calc
      |Mn.pr β {ω | Mn.Uhat ω ≤ t} - Phi t|
          ≤ η + (δ + qBound) * cphi + 2 * η + η +
              (2 * Phi (-T) + 2 * η) := by
        simpa [cphi] using hU
      _ ≤ η + η + 2 * η + η + (η + 2 * η) := by
        linarith [hdeltaqC, hTtail]
  have hfinal : η + η + 2 * η + η + (η + 2 * η) < ε := by
    dsimp [η]
    linarith
  exact lt_of_le_of_lt hU_bound hfinal

noncomputable def supOverT {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1)) : ℝ :=
  sSup {r : ℝ | ∃ t : ℝ, r = |M.pr β {ω | M.Uhat ω ≤ t} - Phi t|}

lemma supOverT_nonneg {n : ℕ} (M : StatModel n) (β : Vec (M.m + 1)) :
    0 ≤ supOverT M β := by
  unfold supOverT
  exact Real.sSup_nonneg (by
    rintro r ⟨t, rfl⟩
    exact abs_nonneg _)

noncomputable def supUniformError
    (M : (n : ℕ) → StatModel n)
    (Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1))) (n : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (β : Vec ((M n).m + 1)), β ∈ Ω0 n ∧ r = supOverT (M n) β}

lemma supUniformError_nonneg
    (M : (n : ℕ) → StatModel n)
    (Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1))) (n : ℕ) :
    0 ≤ supUniformError M Ω0 n := by
  unfold supUniformError
  exact Real.sSup_nonneg (by
    rintro r ⟨β, hβ, rfl⟩
    exact supOverT_nonneg (M n) β)

theorem theorem_3_14_sup_tendsto
    (M : (n : ℕ) → StatModel n)
    (Ω0 : (n : ℕ) → Set (Vec ((M n).m + 1)))
    (eta1 eta2 eta3 eta4 eta5 : ℕ → ℝ)
    (A : UniformAssumptions M Ω0 eta1 eta2 eta3 eta4 eta5) :
    Tendsto (fun n => supUniformError M Ω0 n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨N, hN⟩ := theorem_3_14 M Ω0 eta1 eta2 eta3 eta4 eta5 A (ε / 2) hε2
  refine ⟨N, ?_⟩
  intro n hn
  have hsup_le : supUniformError M Ω0 n ≤ ε / 2 := by
    unfold supUniformError
    refine Real.sSup_le ?_ (le_of_lt hε2)
    rintro r ⟨β, hβ, rfl⟩
    unfold supOverT
    refine Real.sSup_le ?_ (le_of_lt hε2)
    rintro x ⟨t, rfl⟩
    exact le_of_lt (hN n hn β hβ t)
  have hnonneg : 0 ≤ supUniformError M Ω0 n := supUniformError_nonneg M Ω0 n
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end DecorrelatedScore

#print axioms DecorrelatedScore.theorem_3_14
#print axioms DecorrelatedScore.theorem_3_14_sup_tendsto
