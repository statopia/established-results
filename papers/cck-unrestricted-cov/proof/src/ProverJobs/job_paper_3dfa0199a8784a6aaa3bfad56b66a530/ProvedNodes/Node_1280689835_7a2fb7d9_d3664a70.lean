import Statlib.StatFoundation.RandomVariable.Gaussian.Slepian
import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1325763312_e46c0c32_70c8b716
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_2901338642_3a6a63c0_4dba5912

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
theorem logistic_gaussian_heat_regular_7a2fb7d9 : ∀ (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ell : ℝ) (hell : 0 < ell)
    (R : Matrix (Fin m) (Fin r) ℝ)
    (hR : ∀ j : Fin m, (∑ k : Fin r, R j k ^ (2 : ℕ)) = 1),
    let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
      Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
    let Omega : Matrix (Fin m) (Fin m) ℝ := R * R.transpose
    let T (t : ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ) :=
      LinearMap.toContinuousLinearMap
        ((Matrix.mulVecLin (Real.sqrt (max t 0) • R)).comp
          (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).toLinearMap)
    let F (x : Fin m → ℝ) : ℝ := (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    let U (t : ℝ) (x : Fin m → ℝ) : ℝ := -(∫ g, F (x + T t g) ∂gamma)
    let e (j : Fin m) : Fin m → ℝ := Pi.single j (1 : ℝ)
    let p (t : ℝ) (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ (U t) x (e j)
    let H (t : ℝ) (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
      fun j k => iteratedFDeriv ℝ 2 (U t) x ![e j, e k]
    let B (t : ℝ) : ℝ :=
      if 0 < t then min ell⁻¹ (Real.sqrt (2 * Real.pi * t))⁻¹ else ell⁻¹
    (∀ t : ℝ, ContDiff ℝ (↑(⊤ : ENat)) (U t)) ∧
      Continuous (fun z : ℝ × (Fin m → ℝ) => p z.1 z.2) ∧
      ContDiffOn ℝ (↑(⊤ : ENat)) (fun z : ℝ × (Fin m → ℝ) => U z.1 z.2)
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ))) ∧
      (∀ (t : ℝ), 0 ≤ t → ∀ (x : Fin m → ℝ) (j : Fin m), p t x j ≤ B t) ∧
      (∀ (t : ℝ), 0 < t → ∀ x : Fin m → ℝ,
        HasDerivAt (fun s : ℝ => U s x) ((1 / 2 : ℝ) * Matrix.trace (Omega * H t x)) t) := by
  /- @proof-region region.target-node.session.04b3d234c9f8e665 begin -/
  intro m r hm hr ell hell R hface gamma Omega T F U e p H B
  let w : (Fin m → ℝ) → Fin m → ℝ :=
    fun z j => F z * (F z * Real.exp (z j / ell)) / ell
  have hp (t : ℝ) (x : Fin m → ℝ) (j : Fin m) :
      p t x j = ∫ g, w (x + T t g) j ∂gamma :=
    ((weighted_face_curvature_e46c0c32 m r hm hr ell hell (T t)) x).1 j |>.1
  have hden (z : Fin m → ℝ) : 1 ≤ 1 + ∑ j : Fin m, Real.exp (z j / ell) := by
    have h : 0 ≤ ∑ j : Fin m, Real.exp (z j / ell) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    linarith
  have hmajor (z : Fin m → ℝ) (j : Fin m) :
      Real.exp (z j / ell) ≤ ∑ k : Fin m, Real.exp (z k / ell) :=
    Finset.single_le_sum (fun k _ => (Real.exp_pos (z k / ell)).le) (Finset.mem_univ j)
  have hw (z : Fin m → ℝ) (j : Fin m) : 0 ≤ w z j ∧ w z j ≤ ell⁻¹ := by
    have hd : 0 < 1 + ∑ k : Fin m, Real.exp (z k / ell) := lt_of_lt_of_le zero_lt_one (hden z)
    have hF0 : 0 ≤ F z := inv_nonneg.mpr hd.le
    have hF1 : F z ≤ 1 := by
      change (1 + ∑ k : Fin m, Real.exp (z k / ell))⁻¹ ≤ 1
      rw [inv_eq_one_div, div_le_iff₀ hd]
      simpa using hden z
    have hpi : F z * Real.exp (z j / ell) ≤ 1 := by
      change (1 + ∑ k : Fin m, Real.exp (z k / ell))⁻¹ * Real.exp (z j / ell) ≤ 1
      rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hd, one_mul]
      linarith [hmajor z j]
    change 0 ≤ F z * (F z * Real.exp (z j / ell)) / ell ∧
      F z * (F z * Real.exp (z j / ell)) / ell ≤ ell⁻¹
    constructor
    · exact div_nonneg (mul_nonneg hF0 (mul_nonneg hF0 (Real.exp_pos _).le)) hell.le
    · rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right
        (mul_le_one₀ hF1 (mul_nonneg hF0 (Real.exp_pos _).le) hpi) hell.le
  have hF : Continuous F := by
    change Continuous (fun z : Fin m → ℝ => (1 + ∑ j : Fin m, Real.exp (z j / ell))⁻¹)
    apply Continuous.inv₀
    · fun_prop
    · intro z
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (hden z))
  have hwc (j : Fin m) : Continuous (fun z => w z j) := by
    change Continuous (fun z : Fin m → ℝ => F z * (F z * Real.exp (z j / ell)) / ell)
    fun_prop
  have hshift (g : EuclideanSpace ℝ (Fin r)) :
      Continuous (fun z : ℝ × (Fin m → ℝ) => z.2 + T z.1 g) := by
    apply continuous_pi
    intro j
    change Continuous (fun z : ℝ × (Fin m → ℝ) =>
      z.2 j + ∑ k : Fin r, (Real.sqrt (max z.1 0) * R j k) * g.ofLp k)
    fun_prop
  have hshiftg (t : ℝ) (x : Fin m → ℝ) :
      Continuous (fun g => x + T t g) := by fun_prop
  let gamma0 := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r
  let toEucl := MeasurableEquiv.toLp 2 (Fin r → ℝ)
  have hgamma : gamma = Measure.map toEucl gamma0 := rfl
  haveI : IsProbabilityMeasure gamma0 :=
    Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.standardPi_probability r
  haveI : IsProbabilityMeasure gamma := by
    rw [hgamma]
    exact Measure.isProbabilityMeasure_map toEucl.measurable.aemeasurable
  have hwint (t : ℝ) (x : Fin m → ℝ) (j : Fin m) :
      Integrable (fun g => w (x + T t g) j) gamma := by
    apply (integrable_const (ell⁻¹ : ℝ)).mono' ((hwc j).comp (hshiftg t x)).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun g => by
      change ‖w (x + T t g) j‖ ≤ ell⁻¹
      rw [Real.norm_eq_abs, abs_of_nonneg (hw _ j).1]
      exact (hw _ j).2
  have hpc : Continuous (fun z : ℝ × (Fin m → ℝ) => p z.1 z.2) := by
    apply continuous_pi
    intro j
    simp only [hp]
    apply MeasureTheory.continuous_of_dominated (bound := fun _ => ell⁻¹)
    · exact fun z => (hwint z.1 z.2 j).aestronglyMeasurable
    · intro z
      exact Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw _ j).1]
        exact (hw _ j).2
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun g => (hwc j).comp (hshift g)
  have hpell (t : ℝ) (x : Fin m → ℝ) (j : Fin m) : p t x j ≤ ell⁻¹ := by
    rw [hp]
    calc
      _ ≤ ∫ _ : EuclideanSpace ℝ (Fin r), ell⁻¹ ∂gamma :=
        integral_mono (hwint t x j) (integrable_const _) fun g => (hw _ j).2
      _ = _ := by simp
  have hFb : ContDiff ℝ (WithTop.some (⊤ : ENat)) F ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ n F x‖ ≤ C :=
    logistic_face_iterated_deriv_bounded_3a6a63c0 m ell hell
  let V : (ℝ × (Fin m → ℝ)) → ℝ :=
    fun z => -(∫ g : Fin r → ℝ, F (z.2 + z.1 • R.mulVec g) ∂gamma0)
  have hUV (t : ℝ) (x : Fin m → ℝ) : U t x = V (Real.sqrt (max t 0), x) := by
    have hmul (g : Fin r → ℝ) : T t (toEucl g) = Real.sqrt (max t 0) • R.mulVec g := by
      funext j
      change (∑ k : Fin r, (Real.sqrt (max t 0) * R j k) * g k) =
        Real.sqrt (max t 0) * ∑ k : Fin r, R j k * g k
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    have hf : Continuous (fun g => F (x + T t g)) := hF.comp (hshiftg t x)
    change -(∫ g, F (x + T t g) ∂gamma) =
      -(∫ g, F (x + Real.sqrt (max t 0) • R.mulVec g) ∂gamma0)
    rw [hgamma, integral_map toEucl.measurable.aemeasurable hf.aestronglyMeasurable]
    simp only [hmul]
  let E := Fin m → ℝ
  let G := Fin r → ℝ
  let Q : G →L[ℝ] E :=
    ({ toFun := R.mulVec
       map_add' := by
         intro a b
         funext j
         change (∑ k : Fin r, R j k * (a k + b k)) =
           (∑ k : Fin r, R j k * a k) + ∑ k : Fin r, R j k * b k
         simp only [mul_add, Finset.sum_add_distrib]
       map_smul' := by
         intro c a
         funext j
         change (∑ k : Fin r, R j k * (c * a k)) = c * ∑ k : Fin r, R j k * a k
         rw [Finset.mul_sum]
         exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _ } : G →ₗ[ℝ] E).toContinuousLinearMap
  let A (g : G) : (ℝ × E) →L[ℝ] E :=
    ContinuousLinearMap.snd ℝ ℝ E + (ContinuousLinearMap.fst ℝ ℝ E).smulRight (Q g)
  have hA (g : G) (z : ℝ × E) : A g z = z.2 + z.1 • R.mulVec g := rfl
  have hAn (g : G) : ‖A g‖ ≤ 1 + ‖Q‖ * ‖g‖ := by
    calc
      ‖A g‖ ≤ ‖ContinuousLinearMap.snd ℝ ℝ E‖ +
          ‖(ContinuousLinearMap.fst ℝ ℝ E).smulRight (Q g)‖ := norm_add_le _ _
      _ ≤ 1 + ‖Q‖ * ‖g‖ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        apply add_le_add (ContinuousLinearMap.norm_snd_le ℝ ℝ E)
        calc
          _ ≤ 1 * ‖Q g‖ := mul_le_mul_of_nonneg_right
            (ContinuousLinearMap.norm_fst_le ℝ ℝ E) (norm_nonneg _)
          _ = ‖Q g‖ := one_mul _
          _ ≤ ‖Q‖ * ‖g‖ := Q.le_opNorm g
  let J (g : G) : (ℝ × E) → ℝ := F ∘ A g
  have hJ (g : G) : ContDiff ℝ (WithTop.some (⊤ : ENat)) (J g) :=
    hFb.1.comp (A g).contDiff
  have hJb (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : G) (z : ℝ × E),
      ‖iteratedFDeriv ℝ n (J g) z‖ ≤ C * (1 + ‖Q‖ * ‖g‖) ^ n := by
    obtain ⟨C, hC, hbd⟩ := hFb.2 n
    refine ⟨C, hC, fun g z => ?_⟩
    have hn : (n : WithTop ENat) ≤ WithTop.some (⊤ : ENat) := by
      change ((n : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
      exact_mod_cast (le_top : (n : ENat) ≤ ⊤)
    change ‖iteratedFDeriv ℝ n (F ∘ A g) z‖ ≤ _
    rw [(A g).iteratedFDeriv_comp_right hFb.1 z hn]
    calc
      _ ≤ ‖iteratedFDeriv ℝ n F (A g z)‖ * ∏ _ : Fin n, ‖A g‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖iteratedFDeriv ℝ n F (A g z)‖ * ‖A g‖ ^ n := by simp
      _ ≤ C * (1 + ‖Q‖ * ‖g‖) ^ n := by
        exact mul_le_mul (hbd _) (pow_le_pow_left₀ (norm_nonneg _) (hAn g) n)
          (pow_nonneg (norm_nonneg _) _) hC
  have hnle (n : ℕ) : (n : WithTop ENat) ≤ WithTop.some (⊤ : ENat) := by
    change ((n : ENat) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat)
    exact_mod_cast (le_top : (n : ENat) ≤ ⊤)
  have hnlt (n : ℕ) : (n : WithTop ENat) < WithTop.some (⊤ : ENat) := by
    change ((n : ENat) : WithTop ENat) < ((⊤ : ENat) : WithTop ENat)
    exact_mod_cast (show (n : ENat) < ⊤ by simp)
  have hAc : Continuous A := by
    change Continuous (fun g : G => ContinuousLinearMap.snd ℝ ℝ E +
      ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E) (Q g))
    fun_prop
  have hJmc (n : ℕ) (z : ℝ × E) :
      Continuous (fun g : G => iteratedFDeriv ℝ n (J g) z) := by
    have hz : Continuous (fun g : G => A g z) := by fun_prop
    have hd := (hFb.1.continuous_iteratedFDeriv (hnle n)).comp hz
    have he (g : G) : iteratedFDeriv ℝ n (J g) z =
        ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin n => ℝ × E) (fun _ : Fin n => E) ℝ (fun _ => A g)
          (iteratedFDeriv ℝ n F (A g z)) :=
      (A g).iteratedFDeriv_comp_right hFb.1 z (hnle n)
    simp only [he]
    have hc : Continuous (fun g : G => fun _ : Fin n => A g) := continuous_pi fun _ => hAc
    change Continuous (fun g : G =>
      ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
        (fun _ : Fin n => ℝ × E) (fun _ : Fin n => E) ℝ (fun _ => A g)
        (iteratedFDeriv ℝ n F (A g z)))
    exact (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
      (fun _ : Fin n => ℝ × E) (fun _ : Fin n => E) ℝ).cont.comp hc |>.clm_apply hd
  have hmoment (n : ℕ) (C : ℝ) (hC : 0 ≤ C) :
      Integrable (fun g : G => C * (1 + ‖Q‖ * ‖g‖) ^ n) gamma0 := by
    have hi : Integrable (fun g : G => (C * (n.factorial : ℝ) * Real.exp 1) *
        Real.exp (‖Q‖ * ‖g‖)) gamma0 :=
      (Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg
        r ‖Q‖ (norm_nonneg _)).const_mul _
    apply hi.mono' (show Continuous (fun g : G => C * (1 + ‖Q‖ * ‖g‖) ^ n) by fun_prop).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun g => by
      have hq : 0 ≤ ‖Q‖ * ‖g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hs : 0 ≤ 1 + ‖Q‖ * ‖g‖ := by linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (pow_nonneg hs _))]
      have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp _ hs n)
      rw [Real.exp_add] at h
      calc
        _ ≤ C * (Real.exp 1 * Real.exp (‖Q‖ * ‖g‖) * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h hC
        _ = _ := by ring
  haveI (n : ℕ) : SecondCountableTopologyEither G
      (ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) ℝ) :=
    secondCountableTopologyEither_of_left _ _
  haveI (n : ℕ) : SecondCountableTopologyEither G
      ((ℝ × E) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) ℝ) :=
    secondCountableTopologyEither_of_left _ _
  have hJi (n : ℕ) (z : ℝ × E) :
      Integrable (fun g : G => iteratedFDeriv ℝ n (J g) z) gamma0 := by
    obtain ⟨C, hC, hb⟩ := hJb n
    exact (hmoment n C hC).mono' (hJmc n z).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => hb g z)
  let W : (ℝ × E) → ℝ := fun z => ∫ g : G, J g z ∂gamma0
  let D (n : ℕ) (z : ℝ × E) := ∫ g : G, iteratedFDeriv ℝ n (J g) z ∂gamma0
  have hDi (n : ℕ) (z : ℝ × E) :
      AEStronglyMeasurable (fun g : G => fderiv ℝ (iteratedFDeriv ℝ n (J g)) z) gamma0 := by
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℝ × E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have he (g : G) : fderiv ℝ (iteratedFDeriv ℝ n (J g)) z =
        L (iteratedFDeriv ℝ (n+1) (J g) z) := congrFun fderiv_iteratedFDeriv z
    simp only [he]
    exact L.continuous.comp_aestronglyMeasurable (hJi (n+1) z).aestronglyMeasurable
  have hDa (n : ℕ) (z : ℝ × E) : HasFDerivAt (D n)
      ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℝ × E) ℝ) (D (n+1) z)) z := by
    obtain ⟨C, hC, hb⟩ := hJb (n+1)
    have ha : HasFDerivAt (D n)
        (∫ g : G, fderiv ℝ (iteratedFDeriv ℝ n (J g)) z ∂gamma0) z := by
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ)
        (F := fun x g => iteratedFDeriv ℝ n (J g) x)
        (F' := fun x g => fderiv ℝ (iteratedFDeriv ℝ n (J g)) x)
        (bound := fun g => C * (1 + ‖Q‖ * ‖g‖) ^ (n+1)) (by simp)
      · exact Filter.Eventually.of_forall fun x => (hJi n x).aestronglyMeasurable
      · exact hJi n z
      · exact hDi n z
      · exact Filter.Eventually.of_forall fun g x _ => by
          rw [norm_fderiv_iteratedFDeriv]
          exact hb g x
      · exact hmoment (n+1) C hC
      · exact Filter.Eventually.of_forall fun g x _ =>
          ((hJ g).differentiable_iteratedFDeriv (hnlt n) x).hasFDerivAt
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℝ × E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
    have he (g : G) : fderiv ℝ (iteratedFDeriv ℝ n (J g)) z =
        L (iteratedFDeriv ℝ (n+1) (J g) z) := congrFun fderiv_iteratedFDeriv z
    simp only [he] at ha
    let M := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℝ × E) ℝ).toContinuousLinearEquiv
    have hi := ContinuousLinearEquiv.integral_comp_comm (μ := gamma0) (𝕜 := ℝ)
      (E := ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => ℝ × E) ℝ)
      (F := (ℝ × E) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => ℝ × E) ℝ) M
      (fun g : G => iteratedFDeriv ℝ (n+1) (J g) z)
    change (∫ g : G, L (iteratedFDeriv ℝ (n+1) (J g) z) ∂gamma0) = L (D (n+1) z) at hi
    rw [hi] at ha
    exact ha
  have hWD (n : ℕ) : iteratedFDeriv ℝ n W = D n := by
    induction n with
    | zero =>
      let L := (continuousMultilinearCurryFin0 ℝ (ℝ × E) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
      funext z
      have hi : Integrable (fun g : G => J g z) gamma0 := by
        let M := (continuousMultilinearCurryFin0 ℝ (ℝ × E) ℝ).toContinuousLinearEquiv.toContinuousLinearMap
        have he (g : G) : M (iteratedFDeriv ℝ 0 (J g) z) = J g z := by
          rw [iteratedFDeriv_zero_eq_comp]
          exact (continuousMultilinearCurryFin0 ℝ (ℝ × E) ℝ).apply_symm_apply _
        simpa only [he] using M.integrable_comp (hJi 0 z)
      change iteratedFDeriv ℝ 0 W z = ∫ g : G, iteratedFDeriv ℝ 0 (J g) z ∂gamma0
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact (L.integral_comp_comm hi).symm
    | succ n ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext z
      change (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℝ × E) ℝ).symm
        (fderiv ℝ (D n) z) = D (n+1) z
      rw [(hDa n z).fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => ℝ × E) ℝ).symm_apply_apply _
  have hW : ContDiff ℝ (WithTop.some (⊤ : ENat)) W := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro n _
    rw [hWD n]
    exact fun z => (hDa n z).differentiableAt
  have hV : ContDiff ℝ (WithTop.some (⊤ : ENat)) V := by
    have he : V = fun z => - W z := by
      funext z
      simp only [V, W, J, Function.comp_apply, hA, G]
    rw [he]
    exact hW.neg
  let b (y : ℝ) : ℝ := (1 + Real.exp (y / ell))⁻¹ *
    ((1 + Real.exp (y / ell))⁻¹ * Real.exp (y / ell)) / ell
  have hbc : Continuous b := by
    have hc : Continuous (fun y : ℝ => (1 + Real.exp (y / ell))⁻¹) := by
      apply Continuous.inv₀
      · fun_prop
      · intro y
        positivity
    change Continuous (fun y : ℝ => (1 + Real.exp (y / ell))⁻¹ *
      ((1 + Real.exp (y / ell))⁻¹ * Real.exp (y / ell)) / ell)
    fun_prop
  have hb0 (y : ℝ) : 0 ≤ b y := by dsimp [b]; positivity
  have hwb (z : Fin m → ℝ) (j : Fin m) : w z j ≤ b (z j) := by
    have hf0 : 0 ≤ F z := inv_nonneg.mpr (zero_le_one.trans (hden z))
    have hf : F z ≤ (1 + Real.exp (z j / ell))⁻¹ := by
      change (1 + ∑ k : Fin m, Real.exp (z k / ell))⁻¹ ≤ (1 + Real.exp (z j / ell))⁻¹
      rw [inv_eq_one_div, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using add_le_add_left (hmajor z j) 1
    change F z * (F z * Real.exp (z j / ell)) / ell ≤ b (z j)
    unfold b
    apply div_le_div_of_nonneg_right _ hell.le
    exact mul_le_mul hf (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
      (mul_nonneg hf0 (Real.exp_pos _).le) (by positivity)
  let L (y : ℝ) := -(1 + Real.exp (y / ell))⁻¹
  have hL (y : ℝ) : HasDerivAt L (b y) y := by
    have h := ((((hasDerivAt_id y).div_const ell).exp).const_add 1).inv (by positivity)
    convert h.neg using 1
    dsimp [b]
    simp only [div_eq_mul_inv, one_mul, neg_mul, neg_neg, ← inv_pow]
    ring
  have hLtop : Filter.Tendsto L Filter.atTop (nhds 0) := by
    have hv : Filter.Tendsto (fun y : ℝ => y / ell) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_div_const hell
    have he : Filter.Tendsto (fun y : ℝ => 1 + Real.exp (y / ell)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Real.tendsto_exp_atTop.comp hv)
    simpa only [L, neg_zero] using he.inv_tendsto_atTop.neg
  have hLbot : Filter.Tendsto L Filter.atBot (nhds (-1)) := by
    have hv : Filter.Tendsto (fun y : ℝ => y / ell) Filter.atBot Filter.atBot :=
      Filter.tendsto_id.atBot_div_const hell
    have he : Filter.Tendsto (fun y : ℝ => 1 + Real.exp (y / ell)) Filter.atBot (nhds 1) := by
      simpa only [add_zero] using (Real.tendsto_exp_atBot.comp hv).const_add 1
    simpa only [L, inv_one] using (he.inv₀ one_ne_zero).neg
  have hbi : Integrable b volume := by
    have hiR : IntegrableOn b (Set.Ioi (0 : ℝ)) volume :=
      integrableOn_Ioi_deriv_of_nonneg' (fun y _ => hL y) (fun y _ => hb0 y) hLtop
    have hiL : IntegrableOn b (Set.Iic (0 : ℝ)) volume := by
      have hi := (integrableOn_exp_mul_Iic (inv_pos.mpr hell) 0).const_mul ell⁻¹
      apply hi.mono' hbc.aestronglyMeasurable
      exact Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb0 y)]
        have hd : 0 < 1 + Real.exp (y / ell) := by positivity
        have h1 : (1 + Real.exp (y / ell))⁻¹ ≤ 1 := by
          rw [inv_eq_one_div, div_le_iff₀ hd, one_mul]
          linarith [Real.exp_pos (y / ell)]
        have h2 : 0 ≤ (1 + Real.exp (y / ell))⁻¹ := inv_nonneg.mpr hd.le
        have h3 : (1 + Real.exp (y / ell))⁻¹ * (1 + Real.exp (y / ell))⁻¹ ≤ 1 :=
          mul_le_one₀ h1 h2 h1
        change b y ≤ ell⁻¹ * Real.exp (ell⁻¹ * y)
        rw [show ell⁻¹ * y = y / ell by rw [div_eq_mul_inv, mul_comm]]
        calc
          b y = ((1 + Real.exp (y / ell))⁻¹ * (1 + Real.exp (y / ell))⁻¹) *
              (ell⁻¹ * Real.exp (y / ell)) := by dsimp [b]; ring
          _ ≤ 1 * (ell⁻¹ * Real.exp (y / ell)) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = _ := one_mul _
    have hu := hiL.union hiR
    simpa [Set.Iic_union_Ioi, IntegrableOn] using hu
  have hbmass : (∫ y : ℝ, b y) = 1 := by
    rw [integral_of_hasDerivAt_of_tendsto hL hbi hLbot hLtop]
    norm_num
  have hproj (t : ℝ) (ht : 0 < t) (j : Fin m) :
      Measure.map (fun g => T t g j) gamma = gaussianReal 0 t.toNNReal := by
    let c (k : Fin r) := Real.sqrt t * R j k
    have he : (fun g => T t g j) ∘ toEucl = fun g => ∑ k : Fin r, c k * g k := by
      funext g
      change (∑ k : Fin r, (Real.sqrt (max t 0) * R j k) * g k) = _
      rw [max_eq_left ht.le]
    have hc : Continuous (fun g => T t g j) := by fun_prop
    rw [hgamma, Measure.map_map hc.measurable toEucl.measurable, he]
    rw [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr c]
    congr 1
    apply NNReal.eq
    push_cast
    rw [Real.coe_toNNReal _ ht.le]
    have hsum : (∑ k : Fin r, (c k) ^ 2) = t * ∑ k : Fin r, R j k ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [show c k = √t * R j k from rfl, mul_pow, Real.sq_sqrt ht.le]
    rw [hsum, hface, mul_one]
  refine ⟨?_, hpc, ?_, ?_, ?_⟩
  · intro t
    have heq : U t = fun x => V (Real.sqrt (max t 0), x) := funext (hUV t)
    rw [heq]
    exact hV.comp (contDiff_const.prodMk contDiff_id)
  · let s := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (Fin m → ℝ))
    have hsqrt : ContDiffOn ℝ (WithTop.some (⊤ : ENat))
        (fun z : ℝ × (Fin m → ℝ) => Real.sqrt z.1) s := by
      apply (contDiff_fst.contDiffOn).sqrt
      intro z hz
      exact ne_of_gt hz.1
    have hcomp : ContDiffOn ℝ (WithTop.some (⊤ : ENat))
        (fun z : ℝ × (Fin m → ℝ) => V (Real.sqrt z.1, z.2)) s :=
      hV.comp_contDiffOn (hsqrt.prodMk contDiff_snd.contDiffOn)
    apply hcomp.congr
    intro z hz
    have ht : 0 < z.1 := hz.1
    simpa only [max_eq_left ht.le] using hUV z.1 z.2
  · intro t ht x j
    by_cases ht' : 0 < t
    · change p t x j ≤ if 0 < t then min ell⁻¹ (Real.sqrt (2 * Real.pi * t))⁻¹ else ell⁻¹
      rw [if_pos ht']
      refine le_min (hpell t x j) ?_
      let M := (Real.sqrt (2 * Real.pi * t))⁻¹
      let k (y : ℝ) := b (x j + y)
      let d := gaussianPDFReal 0 t.toNNReal
      have hk : Continuous k := by dsimp [k]; fun_prop
      have ki : Integrable k volume := hbi.comp_add_left (x j)
      have hd : Continuous d := by
        unfold d
        rw [gaussianPDFReal_def]
        fun_prop
      have hd0 (y : ℝ) : 0 ≤ d y := gaussianPDFReal_nonneg _ _ _
      have hdM (y : ℝ) : d y ≤ M := by
        unfold d M
        rw [gaussianPDFReal_def, Real.coe_toNNReal _ ht'.le]
        apply mul_le_of_le_one_right (by positivity)
        exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
      have hprod (y : ℝ) : d y * k y ≤ M * k y :=
        mul_le_mul_of_nonneg_right (hdM y) (hb0 _)
      have hprodI : Integrable (fun y => d y * k y) volume :=
        ki.bdd_mul hd.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hd0 y)]
          exact hdM y)
      have hvar : t.toNNReal ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr ht')
      have hc : Continuous (fun g => T t g j) := by fun_prop
      have hkBound (y : ℝ) : ‖k y‖ ≤ ell⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb0 _)]
        change b (x j + y) ≤ ell⁻¹
        let a := Real.exp ((x j + y) / ell)
        have ha : 0 < a := Real.exp_pos _
        have hb : 0 < 1 + a := by linarith
        have h1 : (1 + a)⁻¹ ≤ 1 := by
          rw [inv_eq_one_div, div_le_iff₀ hb, one_mul]
          linarith
        have h2 : (1 + a)⁻¹ * a ≤ 1 := by
          rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hb, one_mul]
          linarith
        change (1 + a)⁻¹ * ((1 + a)⁻¹ * a) / ell ≤ ell⁻¹
        rw [show ell⁻¹ = 1 / ell from inv_eq_one_div _]
        exact div_le_div_of_nonneg_right
          (mul_le_one₀ h1 (mul_nonneg (inv_nonneg.mpr hb.le) ha.le) h2) hell.le
      have hkMap : Integrable k (Measure.map (fun g => T t g j) gamma) := by
        rw [hproj t ht' j]
        exact (integrable_const _).mono' hk.aestronglyMeasurable
          (Filter.Eventually.of_forall hkBound)
      have hkGamma := (integrable_map_measure hk.aestronglyMeasurable hc.measurable.aemeasurable).mp hkMap
      rw [hp]
      calc
        _ ≤ ∫ g, k (T t g j) ∂gamma :=
          integral_mono (hwint t x j) hkGamma (fun g => hwb (x + T t g) j)
        _ = ∫ y, k y ∂gaussianReal 0 t.toNNReal := by
          rw [← integral_map hc.measurable.aemeasurable hk.aestronglyMeasurable, hproj t ht' j]
        _ = ∫ y, d y * k y := integral_gaussianReal_eq_integral_smul hvar
        _ ≤ ∫ y, M * k y := integral_mono hprodI (ki.const_mul M) hprod
        _ = M := by rw [integral_const_mul, show (∫ y, k y) = ∫ y, b y from integral_add_left_eq_self b _, hbmass, mul_one]
    · simpa only [B, if_neg ht'] using hpell t x j
  · intro t ht x
    let a := √t
    let u (k : Fin r) : G := Pi.single k (1 : ℝ)
    let col (k : Fin r) : E := Q (u k)
    have hcol (k : Fin r) (j : Fin m) : col k j = R j k := by
      change (∑ i : Fin r, R j i * u k i) = R j k
      classical
      simp [u, Pi.single_apply, mul_ite]
    have hqsum (g : G) : Q g = ∑ k : Fin r, g k • col k := by
      funext j
      change (∑ k : Fin r, R j k * g k) = (∑ k : Fin r, g k • col k) j
      rw [show (∑ k : Fin r, g k • col k) j = ∑ k : Fin r, g k * col k j by
        change (∑ k : Fin r, g k • col k) j = _
        exact Finset.sum_apply j Finset.univ (fun k : Fin r => g k • col k)]
      simp only [hcol, mul_comm]
    have heq (s : ℝ) : U s x = - W (√(max s 0), x) := by
      rw [hUV]
      simp only [V, W, J, Function.comp_apply, hA, G]
    have hsqrt : HasDerivAt (fun s : ℝ => √(max s 0)) (1 / (2 * a)) t := by
      apply (Real.hasDerivAt_sqrt ht.ne').congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with s hs
      have hs' : 0 < s := hs
      rw [max_eq_left hs'.le]
    have hpath : HasDerivAt (fun s : ℝ => (√(max s 0), x)) (1 / (2 * a), 0) t := by
      exact hsqrt.prodMk (hasDerivAt_const t x)
    have htDeriv : HasDerivAt (fun s => U s x)
        (- (fderiv ℝ W (a, x)) (1 / (2 * a), 0)) t := by
      have hd := (hW.differentiable (by norm_num) (√(max t 0), x)).hasFDerivAt
      have hd' := (hd.comp_hasDerivAt t hpath).neg
      have he : (fun s => U s x) = (fun s => -(W ∘ (fun s : ℝ => (√(max s 0), x))) s) :=
        funext heq
      rw [he]
      simpa only [max_eq_left ht.le, a] using hd'
    let z (g : G) := x + a • Q g
    let q (k : Fin r) (g : G) := fderiv ℝ F (z g) (col k)
    let b₂ (k : Fin r) (g : G) := iteratedFDeriv ℝ 2 F (z g) ![col k, col k]
    have hz (g : G) : HasFDerivAt z (a • Q) g :=
      ((a • Q).hasFDerivAt).const_add x
    have hdf : Differentiable ℝ (fderiv ℝ F) := by
      have hd : ContDiff ℝ 1 (fderiv ℝ F) := hFb.1.fderiv_right (by simpa using hnle 2)
      exact hd.differentiable (by norm_num)
    have hqD (k : Fin r) (g : G) : HasFDerivAt (q k)
        ((ContinuousLinearMap.apply ℝ ℝ (col k)).comp
          ((fderiv ℝ (fderiv ℝ F) (z g)).comp (a • Q))) g :=
      (ContinuousLinearMap.apply ℝ ℝ (col k)).hasFDerivAt.comp g
        ((hdf (z g)).hasFDerivAt.comp g (hz g))
    have hqEval (k : Fin r) (g v : G) :
        fderiv ℝ (q k) g v = iteratedFDeriv ℝ 2 F (z g) ![a • Q v, col k] := by
      rw [(hqD k g).fderiv, iteratedFDeriv_two_apply]
      rfl
    obtain ⟨C₂, hC₂, hF₂⟩ := hFb.2 2
    have hqLip (k : Fin r) : LipschitzWith (Real.toNNReal (C₂ * (‖a‖ * ‖Q‖) * ‖col k‖)) (q k) := by
      have hC : 0 ≤ C₂ * (‖a‖ * ‖Q‖) * ‖col k‖ := by positivity
      apply lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (fun g => (hqD k g).differentiableAt)
      intro g
      change ‖fderiv ℝ (q k) g‖ ≤ (Real.toNNReal _ : ℝ)
      rw [Real.coe_toNNReal _ hC]
      apply ContinuousLinearMap.opNorm_le_bound _ hC
      intro v
      rw [hqEval]
      calc
        _ ≤ ‖iteratedFDeriv ℝ 2 F (z g)‖ * ∏ i : Fin 2, ‖(![a • Q v, col k] : Fin 2 → E) i‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 F (z g)‖ * (‖a‖ * ‖Q v‖ * ‖col k‖) := by
          simp [Fin.prod_univ_two, norm_smul]
        _ ≤ C₂ * (‖a‖ * (‖Q‖ * ‖v‖) * ‖col k‖) := by
          gcongr
          · exact hF₂ _
          · exact Q.le_opNorm v
        _ = _ := by ring
    have hstein (k : Fin r) :
        (∫ g : G, q k g * g k ∂gamma0) = ∫ g : G, a * b₂ k g ∂gamma0 := by
      have h := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_integration_by_parts_coord
        k (q k) _ (hqLip k)
      have he (g : G) : lineDeriv ℝ (q k) g (u k) = a * b₂ k g := by
        rw [(hqD k g).hasLineDerivAt (u k) |>.lineDeriv]
        change (fderiv ℝ (fderiv ℝ F) (z g) (a • col k)) (col k) = a * b₂ k g
        rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [show b₂ k g = (fderiv ℝ (fderiv ℝ F) (z g) (col k)) (col k) by
          exact iteratedFDeriv_two_apply F (z g) ![col k, col k]]
      exact h.symm.trans (integral_congr_ae (Filter.Eventually.of_forall he))
    have hAW (g : G) : A g (a, x) = z g := rfl
    have hW1 (v : ℝ × E) : fderiv ℝ W (a, x) v =
        ∫ g : G, fderiv ℝ F (z g) (A g v) ∂gamma0 := by
      have hv : (iteratedFDeriv ℝ 1 W (a, x)) ![v] = fderiv ℝ W (a, x) v :=
        iteratedFDeriv_one_apply ![v]
      rw [← hv, hWD 1]
      change (∫ g : G, iteratedFDeriv ℝ 1 (J g) (a, x) ∂gamma0) ![v] = _
      rw [ContinuousMultilinearMap.integral_apply (hJi 1 (a, x))]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun g => by
        change (iteratedFDeriv ℝ 1 (F ∘ A g) (a, x)) ![v] = _
        rw [(A g).iteratedFDeriv_comp_right hFb.1 (a, x) (hnle 1)]
        change (iteratedFDeriv ℝ 1 F (A g (a, x))) (fun i => A g (![v] i)) = _
        rw [iteratedFDeriv_one_apply, hAW]
        rfl
    let I := ContinuousLinearMap.inr ℝ ℝ E
    have hU2 (v w : E) : iteratedFDeriv ℝ 2 (U t) x ![v, w] =
        -(∫ g : G, iteratedFDeriv ℝ 2 F (z g) ![v, w] ∂gamma0) := by
      have hU' : U t = -(fun y : E => W (I y + (a, 0))) := by
        funext y
        rw [hUV]
        simp only [V, W, J, Function.comp_apply, hA, G, max_eq_left ht.le]
        change -(∫ g : G, F (y + a • R.mulVec g) ∂gamma0) =
          -(∫ g : G, F ((y + 0) + (0 + a) • R.mulVec g) ∂gamma0)
        simp only [add_zero, zero_add]
      let W' (y : ℝ × E) := W (y + (a, 0))
      have hc : ContDiff ℝ (WithTop.some (⊤ : ENat)) W' := by
        have htrans : ContDiff ℝ (WithTop.some (⊤ : ENat)) (fun y : ℝ × E => y + (a, 0)) := by
          fun_prop
        exact hW.comp htrans
      rw [hU', iteratedFDeriv_neg]
      change -(iteratedFDeriv ℝ 2 (W' ∘ I) x) ![v, w] = _
      rw [I.iteratedFDeriv_comp_right hc x (hnle 2)]
      change -(iteratedFDeriv ℝ 2 W' (I x)) (fun i => I (![v, w] i)) = _
      rw [show iteratedFDeriv ℝ 2 W' (I x) = iteratedFDeriv ℝ 2 W (a, x) by
        rw [show iteratedFDeriv ℝ 2 W' (I x) = iteratedFDeriv ℝ 2 W (I x + (a, 0)) from
          iteratedFDeriv_comp_add_right 2 (a, 0) (I x)]
        congr 1
        change (0 + a, x + 0) = (a, x)
        simp only [zero_add, add_zero]]
      rw [hWD 2]
      change -((∫ g : G, iteratedFDeriv ℝ 2 (J g) (a, x) ∂gamma0) (fun i => I (![v, w] i))) = _
      rw [ContinuousMultilinearMap.integral_apply (hJi 2 (a, x))]
      apply congrArg Neg.neg
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun g => by
        change (iteratedFDeriv ℝ 2 (F ∘ A g) (a, x)) (fun i => I (![v, w] i)) = _
        rw [(A g).iteratedFDeriv_comp_right hFb.1 (a, x) (hnle 2)]
        change (iteratedFDeriv ℝ 2 F (A g (a, x))) (fun i => A g (I (![v, w] i))) = _
        rw [hAW]
        congr 1
        funext i
        rw [hA]
        change ![v, w] i + (0 : ℝ) • R.mulVec g = ![v, w] i
        simp only [zero_smul, add_zero]
    have htime : fderiv ℝ W (a, x) (1 / (2 * a), 0) =
        (1 / 2 : ℝ) * ∑ k : Fin r, ∫ g : G, b₂ k g ∂gamma0 := by
      obtain ⟨C, hC, hF1⟩ := hFb.2 1
      have hqi (k : Fin r) : Integrable (fun g : G => q k g * g k) gamma0 := by
        have hg : Continuous (fun g : G => g k) := by dsimp [G]; fun_prop
        have hgi : Integrable (fun g : G => g k) gamma0 := by
          have hi := Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_norm_standardPi_of_nonneg r 1 zero_le_one
          apply hi.mono' hg.aestronglyMeasurable
          exact Filter.Eventually.of_forall fun g => by
            simp only [one_mul]
            calc
              ‖g k‖ ≤ ‖g‖ := norm_le_pi_norm g k
              _ ≤ _ := by simpa using Real.pow_div_factorial_le_exp ‖g‖ (norm_nonneg g) 1
        apply hgi.bdd_mul (c := C * ‖col k‖) (hqLip k).continuous.aestronglyMeasurable
        exact Filter.Eventually.of_forall fun g => by
          change ‖fderiv ℝ F (z g) (col k)‖ ≤ _
          calc
            _ ≤ ‖fderiv ℝ F (z g)‖ * ‖col k‖ := (fderiv ℝ F (z g)).le_opNorm _
            _ ≤ C * ‖col k‖ := mul_le_mul_of_nonneg_right
              (by rw [← norm_iteratedFDeriv_one]; exact hF1 _) (norm_nonneg _)
      rw [hW1]
      have he (g : G) : fderiv ℝ F (z g) (A g (1 / (2 * a), 0)) =
          (1 / (2 * a)) * ∑ k : Fin r, q k g * g k := by
        have ha : A g (1 / (2 * a), 0) = (1 / (2 * a)) • Q g := by
          rw [hA]
          change (0 : E) + (1 / (2 * a)) • Q g = _
          rw [zero_add]
        rw [ha, map_smul, hqsum g, map_sum]
        simp only [map_smul, smul_eq_mul, q, mul_comm (g _) _]
      simp only [he]
      rw [MeasureTheory.integral_const_mul (μ := gamma0) (1 / (2 * a))
        (fun g : G => ∑ k : Fin r, q k g * g k)]
      rw [integral_finset_sum _ (fun k _ => hqi k)]
      have hs (k : Fin r) : (∫ g : G, q k g * g k ∂gamma0) = a * ∫ g : G, b₂ k g ∂gamma0 :=
        (hstein k).trans (MeasureTheory.integral_const_mul (μ := gamma0) a (b₂ k))
      simp only [hs, ← Finset.mul_sum]
      have ha : a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ht)
      field_simp
    have htrace : Matrix.trace (Omega * H t x) =
        ∑ k : Fin r, iteratedFDeriv ℝ 2 (U t) x ![col k, col k] := by
      let M := fderiv ℝ (fderiv ℝ (U t)) x
      have hM (v w : E) : iteratedFDeriv ℝ 2 (U t) x ![v, w] = M v w :=
        iteratedFDeriv_two_apply _ _ _
      have hcolsum (k : Fin r) : col k = ∑ j : Fin m, R j k • e j := by
        funext i
        rw [Finset.sum_apply, hcol]
        classical
        simp [e, Pi.single_apply, mul_ite]
      have hdiag (k : Fin r) : M (col k) (col k) =
          ∑ j : Fin m, ∑ i : Fin m, (R j k * R i k) * M (e j) (e i) := by
        have hleft (v : E) : M (col k) v = ∑ j : Fin m, R j k * M (e j) v := by
          rw [hcolsum k, map_sum]
          simp only [ContinuousLinearMap.sum_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
        have hright (j : Fin m) : M (e j) (col k) = ∑ i : Fin m, R i k * M (e j) (e i) := by
          rw [hcolsum k, map_sum]
          simp only [map_smul, smul_eq_mul]
        simp only [hleft (col k), hright, Finset.mul_sum, mul_assoc]
      have hH (j i : Fin m) : H t x j i = M (e j) (e i) := hM _ _
      rw [Matrix.trace_mul_comm]
      change (∑ j : Fin m, (H t x * Omega) j j) = _
      simp only [Matrix.mul_apply, Omega, Matrix.transpose_apply, hM, hH, hdiag]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k : Fin r => fun j : Fin m => ∑ i : Fin m, (R j k * R i k) * M (e j) (e i))]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      ring
    apply htDeriv.congr_deriv
    rw [htime, htrace]
    rw [← mul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => (hU2 (col k) (col k)).symm
  /- @proof-region region.target-node.session.04b3d234c9f8e665 end -/

end Statlib.Imported

