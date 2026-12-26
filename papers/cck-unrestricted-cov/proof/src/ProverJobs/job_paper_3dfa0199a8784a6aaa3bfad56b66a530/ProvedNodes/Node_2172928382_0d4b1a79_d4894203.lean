import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1282526658_5a658c3e_46550730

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
theorem logistic_gaussian_face_regularity_0d4b1a79 : ∀ (m r : ℕ) (hm : 0 < m) (hr : 0 < r)
    (R : Matrix (Fin m) (Fin r) ℝ)
    (hR : ∀ j : Fin m, (∑ a : Fin r, (R j a) ^ (2 : ℕ)) = 1)
    (ell : ℝ) (hell : 0 < ell),
    let E := Fin m → ℝ
    let e : Fin m → E := fun j => Pi.single j (1 : ℝ)
    let coords : EuclideanSpace ℝ (Fin r) ≃L[ℝ] (Fin r → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)
    let gammaE : Measure (EuclideanSpace ℝ (Fin r)) :=
      Measure.map (fun g : Fin r → ℝ => coords.symm g)
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
    let TE : ℝ → EuclideanSpace ℝ (Fin r) →L[ℝ] E :=
      fun t => Real.sqrt (max t 0) •
        (R.mulVecLin.toContinuousLinearMap.comp coords.toContinuousLinearMap)
    let F : E → ℝ := fun x => (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    let w : Fin m → E → ℝ := fun j x => F x ^ (2 : ℕ) * Real.exp (x j / ell) / ell
    let UE : ℝ → E → ℝ := fun t x => -(∫ g, F (x + TE t g) ∂gammaE)
    let p : ℝ → E → Fin m → ℝ := fun t x j => fderiv ℝ (UE t) x (e j)
    let H : ℝ → E → Fin m → Fin m → ℝ :=
      fun t x j k => fderiv ℝ (fderiv ℝ (UE t)) x (e j) (e k)
    (∀ t : ℝ, ContDiff ℝ 2 (UE t)) ∧
    (∀ j : Fin m, Continuous (fun tx : ℝ × E => p tx.1 tx.2 j)) ∧
    (∀ j k : Fin m, Continuous (fun tx : ℝ × E => H tx.1 tx.2 j k)) ∧
    (∀ (t : ℝ) (x : E) (j : Fin m),
      p t x j = (∫ g, w j (x + TE t g) ∂gammaE) ∧
        0 < p t x j ∧ p t x j ≤ 1 / ell) ∧
    (∀ (t : ℝ) (x : E) (j : Fin m), 0 < t → p t x j ≤ 1 / Real.sqrt t) ∧
    (∀ (t : ℝ) (x y : E) (j : Fin m),
      Real.exp (-3 * ‖x - y‖ / ell) * p t y j ≤ p t x j ∧
        p t x j ≤ Real.exp (3 * ‖x - y‖ / ell) * p t y j) := by
  /- @proof-region region.target-node.session.28d00699b99b660c begin -/
  intro m r hm hr R hR ell hell E e coords gammaE TE F w UE p H
  have hden (x : E) : 0 < 1 + ∑ j : Fin m, Real.exp (x j / ell) := by positivity
  have hFpos (x : E) : 0 < F x := inv_pos.mpr (hden x)
  have hFle (x : E) : F x ≤ 1 := by
    change (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹ ≤ 1
    rw [inv_le_one₀ (hden x)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (Real.exp_pos (x j / ell)).le)
  have hmass (x : E) (j : Fin m) : F x * Real.exp (x j / ell) ≤ 1 := by
    have hterm : Real.exp (x j / ell) ≤ ∑ k : Fin m, Real.exp (x k / ell) :=
      Finset.single_le_sum (fun k _ => (Real.exp_pos (x k / ell)).le) (Finset.mem_univ j)
    change (1 + ∑ k : Fin m, Real.exp (x k / ell))⁻¹ * Real.exp (x j / ell) ≤ 1
    rw [← div_eq_inv_mul, div_le_one (hden x)]
    linarith
  have hwpos (j : Fin m) (x : E) : 0 < w j x := by
    change 0 < F x ^ 2 * Real.exp (x j / ell) / ell
    exact div_pos (mul_pos (pow_pos (hFpos x) _) (Real.exp_pos _)) hell
  have hwle (j : Fin m) (x : E) : w j x ≤ 1 / ell := by
    change F x ^ 2 * Real.exp (x j / ell) / ell ≤ 1 / ell
    apply (div_le_div_iff_of_pos_right hell).2
    rw [pow_two, mul_assoc]
    exact mul_le_one₀ (hFle x) (mul_nonneg (hFpos x).le (Real.exp_pos _).le) (hmass x j)
  let G := EuclideanSpace ℝ (Fin r)
  have hcoords : Continuous (fun g : Fin r → ℝ => coords.symm g) := coords.symm.continuous
  letI : IsProbabilityMeasure gammaE := by
    constructor
    change Measure.map (fun g : Fin r → ℝ => coords.symm g)
      (Measure.pi (fun _ : Fin r => gaussianReal 0 1)) Set.univ = 1
    rw [Measure.map_apply hcoords.measurable MeasurableSet.univ]
    simp
  have hshift (t : ℝ) (x : E) : Continuous (fun g : G => x + TE t g) :=
    continuous_const.add (TE t).continuous
  have hshift' (g : G) : Continuous (fun tx : ℝ × E => tx.2 + TE tx.1 g) := by
    change Continuous (fun tx : ℝ × E => tx.2 + Real.sqrt (max tx.1 0) •
      (R.mulVecLin.toContinuousLinearMap.comp coords.toContinuousLinearMap) g)
    fun_prop
  let A (j : Fin m) : E →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let X (j : Fin m) (x : E) := Real.exp (x j / ell)
  let D (x : E) : ℝ := 1 + ∑ j : Fin m, X j x
  have hX (j : Fin m) : Continuous (X j) := by
    change Continuous (fun x : E => Real.exp (x j / ell))
    exact (Real.continuous_exp.comp ((A j).continuous.div_const ell))
  have hD : Continuous D := continuous_const.add (continuous_finset_sum _ fun j _ => hX j)
  have hFc : Continuous F := hD.inv₀ (fun x => (hden x).ne')
  have hwc (j : Fin m) : Continuous (w j) := ((hFc.pow 2).mul (hX j)).div_const ell
  have hXd (j : Fin m) (x : E) : HasFDerivAt (X j) ((X j x / ell) • A j) x := by
    have h := (((A j).hasFDerivAt (x := x)).const_mul ell⁻¹).exp
    simpa only [div_eq_mul_inv, mul_comm ell⁻¹, smul_smul] using h
  let L (a : Fin m → ℝ) : E →L[ℝ] ℝ := ∑ k : Fin m, a k • A k
  have hLa (a : Fin m → ℝ) (v : E) : L a v = ∑ k : Fin m, a k * v k := by
    simp only [L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
    rfl
  have hLe (a : Fin m → ℝ) (j : Fin m) : L a (e j) = a j := by
    rw [hLa]
    simp [e, Pi.single_apply]
  have hLn (a : Fin m → ℝ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C) :
      ‖L a‖ ≤ (m : ℝ) * C := by
    apply (L a).opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hC)
    intro v
    rw [hLa]
    calc
      ‖∑ k : Fin m, a k * v k‖ ≤ ∑ k : Fin m, ‖a k * v k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin m, C * ‖v‖ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [norm_mul]
        exact mul_le_mul (ha k) (norm_le_pi_norm v k) (norm_nonneg _) hC
      _ = (m : ℝ) * C * ‖v‖ := by simp [mul_assoc]
  have hLc {Y : Type} [TopologicalSpace Y] (a : Y → Fin m → ℝ)
      (ha : ∀ k, Continuous (fun y => a y k)) : Continuous (fun y => L (a y)) :=
    continuous_finset_sum _ fun k _ => (ha k).smul continuous_const
  have hDd (x : E) : HasFDerivAt D (L fun j => X j x / ell) x := by
    have h := HasFDerivAt.sum (u := Finset.univ) (fun j _ => hXd j x)
    simpa only [D, L, Finset.sum_apply] using h.const_add 1
  have hFd (x : E) : HasFDerivAt F (-(L fun j => w j x)) x := by
    have h := (hasDerivAt_inv (hden x).ne').comp_hasFDerivAt x (hDd x)
    have he : (-(D x ^ 2)⁻¹) • L (fun j => X j x / ell) = -(L fun j => w j x) := by
      apply ContinuousLinearMap.ext
      intro v
      change (-(D x ^ 2)⁻¹) * L (fun j => X j x / ell) v = -(L (fun j => w j x) v)
      simp only [hLa, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      change (-(D x ^ 2)⁻¹) * ((X j x / ell) * v j) = -(F x ^ 2 * X j x / ell * v j)
      change (-(D x ^ 2)⁻¹) * ((X j x / ell) * v j) = -((D x)⁻¹ ^ 2 * X j x / ell * v j)
      rw [inv_pow]
      ring
    rwa [he] at h
  let W (j k : Fin m) (x : E) : ℝ :=
    w j x * ((if k = j then 1 else 0) - 2 * (F x * X k x)) / ell
  have hWc (j k : Fin m) : Continuous (W j k) :=
    ((hwc j).mul (continuous_const.sub (continuous_const.mul (hFc.mul (hX k))))).div_const ell
  have hWn (j k : Fin m) (x : E) : ‖W j k x‖ ≤ 3 / ell ^ 2 := by
    have hπ0 : 0 ≤ F x * X k x := mul_nonneg (hFpos x).le (Real.exp_pos _).le
    have hπ1 : F x * X k x ≤ 1 := hmass x k
    have hd : ‖(if k = j then (1 : ℝ) else 0) - 2 * (F x * X k x)‖ ≤ 3 := by
      rw [Real.norm_eq_abs, abs_le]
      split <;> constructor <;> linarith
    change ‖w j x * ((if k = j then (1 : ℝ) else 0) - 2 * (F x * X k x)) / ell‖ ≤ 3 / ell ^ 2
    rw [norm_div, norm_mul, Real.norm_of_nonneg (hwpos j x).le, Real.norm_of_nonneg hell.le]
    calc
      _ ≤ ((1 / ell) * 3) / ell :=
        (div_le_div_iff_of_pos_right hell).2 (mul_le_mul (hwle j x) hd (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hwd (j : Fin m) (x : E) : HasFDerivAt (w j) (L fun k => W j k x) x := by
    have h := ((((hFd x).pow 2).mul (hXd j x)).const_mul ell⁻¹)
    convert h using 1
    · funext y
      change F y ^ 2 * X j y / ell = ell⁻¹ * (F y ^ 2 * X j y)
      ring
    · apply ContinuousLinearMap.ext
      intro v
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.neg_apply, smul_eq_mul, hLa]
      change (∑ k : Fin m, W j k x * v k) =
        ell⁻¹ * (F x ^ 2 * (X j x / ell * v j) +
          X j x * ((2 : ℕ) • F x ^ (2 - 1) * -(∑ k : Fin m, w k x * v k)))
      have he (k : Fin m) : W j k x * v k =
          (if k = j then w j x / ell * v k else 0) +
          (ell⁻¹ * (X j x * (2 * F x * -(w k x * v k)))) := by
        change w j x * ((if k = j then (1 : ℝ) else 0) - 2 * (F x * X k x)) / ell * v k = _
        have hx (i : Fin m) : w i x = F x ^ 2 * X i x / ell := rfl
        simp only [hx]
        split <;> ring
      simp only [he, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hx : w j x = F x ^ 2 * X j x / ell := rfl
      rw [hx]
      norm_num [two_nsmul, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      ring_nf
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
  have hint {f : E → ℝ} (hf : Continuous f) (B : ℝ) (hb : ∀ z, ‖f z‖ ≤ B)
      (t : ℝ) (x : E) : Integrable (fun g : G => f (x + TE t g)) gammaE :=
    (integrable_const B).mono' (hf.comp (hshift t x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g => hb (x + TE t g))
  have hdint (f : E → ℝ) (b : Fin m → E → ℝ) (B C : ℝ) (hC : 0 ≤ C)
      (hf : Continuous f) (hb : ∀ k, Continuous (b k))
      (hfB : ∀ z, ‖f z‖ ≤ B) (hbC : ∀ k z, ‖b k z‖ ≤ C)
      (hd : ∀ z, HasFDerivAt f (L fun k => b k z) z) (t : ℝ) (x : E) :
      HasFDerivAt (fun y : E => ∫ g : G, f (y + TE t g) ∂gammaE)
        (L fun k => ∫ g : G, b k (x + TE t g) ∂gammaE) x := by
    have hc (y : E) : Continuous (fun g : G => L fun k => b k (y + TE t g)) :=
      hLc _ fun k => (hb k).comp (hshift t y)
    have hcB (y : E) (g : G) : ‖L fun k => b k (y + TE t g)‖ ≤ (m : ℝ) * C :=
      hLn _ C hC fun k => hbC k _
    have hi : Integrable (fun g : G => L fun k => b k (x + TE t g)) gammaE :=
      (integrable_const ((m : ℝ) * C)).mono' (hc x).aestronglyMeasurable
        (Filter.Eventually.of_forall (hcB x))
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
      (μ := gammaE) (x₀ := x) (s := Set.univ) (bound := fun _ => (m : ℝ) * C)
      (F := fun (y : E) (g : G) => f (y + TE t g))
      (F' := fun (y : E) (g : G) => L fun k => b k (y + TE t g))
      (by simp) (Filter.Eventually.of_forall fun y => (hf.comp (hshift t y)).aestronglyMeasurable)
      (hint hf B hfB t x) (hc x).aestronglyMeasurable
      (Filter.Eventually.of_forall fun g y _ => hcB y g) (integrable_const _)
      (Filter.Eventually.of_forall fun g y _ => by
        simpa using (hd (y + TE t g)).comp y ((hasFDerivAt_id y).add_const (TE t g)))
    have he : (∫ g : G, (L fun k => b k (x + TE t g)) ∂gammaE) =
        L (fun k => ∫ g : G, b k (x + TE t g) ∂gammaE) := by
      apply ContinuousLinearMap.ext
      intro v
      change (ContinuousLinearMap.apply ℝ ℝ v) (∫ g : G, (L fun k => b k (x + TE t g)) ∂gammaE) = _
      rw [← (ContinuousLinearMap.apply ℝ ℝ v).integral_comp_comm hi]
      change (∫ g : G, (L fun k => b k (x + TE t g)) v ∂gammaE) = _
      simp only [hLa]
      rw [integral_finset_sum Finset.univ (fun k _ => (hint (hb k) C (hbC k) t x).mul_const (v k))]
      simp only [integral_mul_const]
    rwa [he] at h
  have hcint {f : E → ℝ} (hf : Continuous f) (B : ℝ) (hb : ∀ z, ‖f z‖ ≤ B) :
      Continuous (fun tx : ℝ × E => ∫ g : G, f (tx.2 + TE tx.1 g) ∂gammaE) :=
    continuous_of_dominated (bound := fun _ => B)
      (fun tx => (hf.comp (hshift tx.1 tx.2)).aestronglyMeasurable)
      (fun tx => Filter.Eventually.of_forall fun g => hb (tx.2 + TE tx.1 g))
      (integrable_const _) (Filter.Eventually.of_forall fun g => hf.comp (hshift' g))
  let P (t : ℝ) (x : E) (j : Fin m) := ∫ g : G, w j (x + TE t g) ∂gammaE
  let Q (t : ℝ) (x : E) (j k : Fin m) := ∫ g : G, W j k (x + TE t g) ∂gammaE
  have hwN (j : Fin m) (x : E) : ‖w j x‖ ≤ 1 / ell := by
    rw [Real.norm_of_nonneg (hwpos j x).le]
    exact hwle j x
  have hU (t : ℝ) (x : E) : HasFDerivAt (UE t) (L (P t x)) x := by
    have hh (z : E) : HasFDerivAt (fun y : E => -F y) (L fun j => w j z) z := by
      have h := (hFd z).neg
      rw [neg_neg] at h
      exact h
    have h := hdint (fun z => -F z) w 1 (1 / ell) (by positivity) hFc.neg hwc
      (fun z => by simpa only [norm_neg, Real.norm_of_nonneg (hFpos z).le] using hFle z)
      hwN hh t x
    have he : (fun y : E => ∫ g : G, -F (y + TE t g) ∂gammaE) = UE t := by
      funext y
      exact integral_neg (fun g : G => F (y + TE t g))
    rwa [he] at h
  have hPd (t : ℝ) (x : E) (j : Fin m) :
      HasFDerivAt (fun y => P t y j) (L (Q t x j)) x :=
    hdint (w j) (W j) (1 / ell) (3 / ell ^ 2) (by positivity)
      (hwc j) (hWc j) (hwN j) (hWn j) (hwd j) t x
  have hPc (j : Fin m) : Continuous (fun tx : ℝ × E => P tx.1 tx.2 j) :=
    hcint (hwc j) (1 / ell) (hwN j)
  have hQc (j k : Fin m) : Continuous (fun tx : ℝ × E => Q tx.1 tx.2 j k) :=
    hcint (hWc j k) (3 / ell ^ 2) (hWn j k)
  have hp (t : ℝ) (x : E) (j : Fin m) : p t x j = P t x j := by
    change fderiv ℝ (UE t) x (e j) = _
    rw [(hU t x).fderiv, hLe]
  let S (j : Fin m) : ℝ →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.id ℝ ℝ).smulRight (A j)
  have hSa (j : Fin m) (a : ℝ) : S j a = a • A j := by
    rw [show S j a = (ContinuousLinearMap.id ℝ ℝ).smulRight (A j) a from rfl,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
  let U₂ (t : ℝ) (x : E) : E →L[ℝ] (E →L[ℝ] ℝ) :=
    ∑ j : Fin m, (S j).comp (L (Q t x j))
  have hU₂ (t : ℝ) (x : E) : HasFDerivAt (fderiv ℝ (UE t)) (U₂ t x) x := by
    have hh (j : Fin m) : HasFDerivAt (fun y => S j (P t y j))
        ((S j).comp (L (Q t x j))) x :=
      (S j).hasFDerivAt.comp x (hPd t x j)
    have he : fderiv ℝ (UE t) = ∑ j : Fin m, (fun y => S j (P t y j)) := by
      funext y
      rw [(hU t y).fderiv]
      simp only [Finset.sum_apply, hSa, L]
    rw [he]
    exact HasFDerivAt.sum (fun j _ => hh j)
  have hH (t : ℝ) (x : E) (j k : Fin m) : H t x j k = Q t x k j := by
    change fderiv ℝ (fderiv ℝ (UE t)) x (e j) (e k) = _
    rw [(hU₂ t x).fderiv]
    simp only [U₂, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, hSa, hLe,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    change (∑ i : Fin m, Q t x i j * (e k) i) = Q t x k j
    simp [e, Pi.single_apply]
  have hcont (t : ℝ) : ContDiff ℝ 2 (UE t) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv, contDiff_one_iff_fderiv]
    refine ⟨fun x => (hU t x).differentiableAt, by simp, fun x => (hU₂ t x).differentiableAt, ?_⟩
    have he : fderiv ℝ (fderiv ℝ (UE t)) = U₂ t := funext fun x => (hU₂ t x).fderiv
    rw [he]
    apply continuous_finset_sum
    intro j hj
    have ht : Continuous (fun x : E => (t, x)) := continuous_const.prodMk continuous_id
    have hq (k : Fin m) : Continuous (fun x : E => Q t x j k) := by
      let q : ℝ × E → ℝ := fun tx => Q tx.1 tx.2 j k
      have hq' : Continuous q := hQc j k
      exact Continuous.comp (f := fun x : E => (t, x)) (g := q) hq' ht
    have hc : Continuous (fun x : E => L (Q t x j)) := hLc (fun x k => Q t x j k) hq
    exact (continuous_const (y := S j)).clm_comp hc
  have hPint (t : ℝ) (x : E) (j : Fin m) :
      Integrable (fun g : G => w j (x + TE t g)) gammaE := hint (hwc j) _ (hwN j) t x
  refine ⟨hcont, fun j => ?_, fun j k => ?_, ?_, ?_, ?_⟩
  · simpa only [hp] using hPc j
  · simpa only [hH] using hQc k j
  · intro t x j
    refine ⟨hp t x j, ?_, ?_⟩
    · rw [hp]
      change 0 < ∫ g : G, w j (x + TE t g) ∂gammaE
      rw [integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun g => (hwpos j (x + TE t g)).le) (hPint t x j)]
      have hs : Function.support (fun g : G => w j (x + TE t g)) = Set.univ := by
        ext g
        simp [(hwpos j (x + TE t g)).ne']
      change 0 < gammaE (Function.support (fun g : G => w j (x + TE t g)))
      rw [hs, measure_univ]
      exact zero_lt_one
    · rw [hp]
      change (∫ g : G, w j (x + TE t g) ∂gammaE) ≤ 1 / ell
      simpa using integral_mono (hPint t x j) (integrable_const (1 / ell))
        (fun g => hwle j (x + TE t g))
  · intro t x j ht
    let B : Measure (Fin r → ℝ) := Measure.pi (fun _ : Fin r => gaussianReal 0 1)
    let c : Fin r → ℝ := fun a => Real.sqrt t * R j a
    let Y (a : Fin r) (g : Fin r → ℝ) := c a * g a
    let V (a : Fin r) : NNReal := ⟨c a ^ 2, sq_nonneg _⟩
    have hYm (a : Fin r) : Measurable (Y a) := by
      have ha : Measurable (fun g : Fin r → ℝ => g a) := measurable_pi_apply a
      exact ha.const_mul (c a)
    have hYi : iIndepFun Y B :=
      iIndepFun_pi (μ := fun _ : Fin r => gaussianReal 0 1)
        (X := fun a u => c a * u) (fun a => (measurable_id.const_mul (c a)).aemeasurable)
    have hY (a : Fin r) : Measure.map (Y a) B = gaussianReal 0 (V a) := by
      have he : Measure.map (fun g : Fin r → ℝ => g a) B = gaussianReal 0 1 :=
        (measurePreserving_eval (fun _ : Fin r => gaussianReal 0 1) a).map_eq
      change Measure.map ((fun u : ℝ => c a * u) ∘ (fun g : Fin r → ℝ => g a)) B = _
      have ha : Measurable (fun g : Fin r → ℝ => g a) := measurable_pi_apply a
      have hc : Measurable (fun u : ℝ => c a * u) := measurable_id.const_mul (c a)
      rw [← Measure.map_map hc ha, he, gaussianReal_map_const_mul, mul_zero, mul_one]
    have hsum (s : Finset (Fin r)) :
        Measure.map (∑ a ∈ s, Y a) B = gaussianReal 0 (∑ a ∈ s, V a) := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, gaussianReal_zero_var]
        change Measure.map (fun _ : Fin r → ℝ => 0) B = Measure.dirac 0
        rw [Measure.map_const]
        simp [B]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (Y a)]
        simpa only [zero_add, add_comm (∑ k ∈ s, V k)] using
          gaussianReal_add_gaussianReal_of_indepFun
            (hYi.indepFun_finset_sum_of_notMem hYm ha) ih (hY a)
    have hv : (∑ a : Fin r, V a) = Real.toNNReal t := by
      apply NNReal.eq
      rw [NNReal.coe_sum, Real.coe_toNNReal t ht.le]
      change (∑ a : Fin r, (Real.sqrt t * R j a) ^ 2) = t
      simp only [mul_pow, Real.sq_sqrt ht.le, ← Finset.mul_sum, hR j, mul_one]
    let Z (g : G) : ℝ := (TE t g) j
    have hZc : Continuous Z := (A j).continuous.comp (TE t).continuous
    have hZ : Measure.map Z gammaE = gaussianReal 0 (Real.toNNReal t) := by
      change Measure.map Z (Measure.map (fun g : Fin r → ℝ => coords.symm g) B) = _
      rw [Measure.map_map hZc.measurable hcoords.measurable]
      have he : Z ∘ (fun g : Fin r → ℝ => coords.symm g) = ∑ a : Fin r, Y a := by
        funext g
        change Real.sqrt (max t 0) * (R.mulVecLin (coords (coords.symm g))) j = _
        rw [coords.apply_symm_apply, max_eq_left ht.le, Matrix.mulVecLin_apply]
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Y, c, Finset.mul_sum, mul_assoc]
      rw [he, hsum, hv]
    let b (u : ℝ) : ℝ := Real.exp ((x j + u) / ell) /
      (ell * (1 + Real.exp ((x j + u) / ell)) ^ 2)
    have hb : Integrable b (gaussianReal 0 (Real.toNNReal t)) ∧
        (∫ u, b u ∂gaussianReal 0 (Real.toNNReal t)) ≤ 1 / Real.sqrt t :=
      gaussian_scalar_logistic_density_bound_5a658c3e ell (x j) t hell ht
    have hbi : Integrable b (Measure.map Z gammaE) := hZ ▸ hb.1
    rw [hp]
    change (∫ g : G, w j (x + TE t g) ∂gammaE) ≤ 1 / Real.sqrt t
    calc
      _ ≤ ∫ g : G, b (Z g) ∂gammaE := by
        apply integral_mono (hPint t x j) (hbi.comp_measurable hZc.measurable)
        intro g
        let z : E := x + TE t g
        have hden' : 1 + X j z ≤ D z := by
          exact add_le_add le_rfl (Finset.single_le_sum (fun k _ => (Real.exp_pos (z k / ell)).le)
            (Finset.mem_univ j))
        have hpos' : 0 < 1 + X j z := by change 0 < 1 + Real.exp (z j / ell); positivity
        have hf : F z ≤ (1 + X j z)⁻¹ := by
          change (D z)⁻¹ ≤ (1 + X j z)⁻¹
          exact inv_anti₀ hpos' hden'
        have hfs : F z ^ 2 ≤ ((1 + X j z)⁻¹) ^ 2 := by gcongr
        change F z ^ 2 * X j z / ell ≤ X j z / (ell * (1 + X j z) ^ 2)
        calc
          _ ≤ ((1 + X j z)⁻¹) ^ 2 * X j z / ell :=
            (div_le_div_iff_of_pos_right hell).2 (mul_le_mul_of_nonneg_right hfs (Real.exp_pos _).le)
          _ = _ := by simp only [inv_pow, div_eq_mul_inv, mul_inv_rev]; ring
      _ = ∫ u, b u ∂Measure.map Z gammaE :=
        (integral_map hZc.measurable.aemeasurable hbi.aestronglyMeasurable).symm
      _ ≤ _ := by rw [hZ]; exact hb.2
  · have hratio (x y : E) (j : Fin m) :
        w j x ≤ Real.exp (3 * ‖x - y‖ / ell) * w j y := by
      let a : ℝ := ‖x - y‖ / ell
      let q : ℝ := Real.exp a
      have hq : 0 < q := Real.exp_pos _
      have hq1 : 1 ≤ q := by
        change 1 ≤ Real.exp a
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (div_nonneg (norm_nonneg _) hell.le)
      have hx (k : Fin m) : X k x ≤ q * X k y := by
        have hxy : x k - y k ≤ ‖x - y‖ :=
          (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) k)
        change Real.exp (x k / ell) ≤ Real.exp a * Real.exp (y k / ell)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [a]
        have h := (div_le_div_iff_of_pos_right hell).2 hxy
        rw [sub_div] at h
        linarith only [h]
      have hy (k : Fin m) : X k y ≤ q * X k x := by
        have hyx : y k - x k ≤ ‖x - y‖ := by
          have h := norm_le_pi_norm (y - x) k
          rw [norm_sub_rev y x] at h
          exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using h)
        change Real.exp (y k / ell) ≤ Real.exp a * Real.exp (x k / ell)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [a]
        have h := (div_le_div_iff_of_pos_right hell).2 hyx
        rw [sub_div] at h
        linarith only [h]
      have hDy : D y ≤ q * D x := by
        change 1 + ∑ k, X k y ≤ q * (1 + ∑ k, X k x)
        rw [mul_add, mul_one, Finset.mul_sum]
        exact add_le_add hq1 (Finset.sum_le_sum fun k _ => hy k)
      have hFx : F x ≤ q * F y := by
        change (D x)⁻¹ ≤ q * (D y)⁻¹
        rw [← div_eq_mul_inv, ← one_div]
        exact (div_le_div_iff₀ (hden x) (hden y)).2 (by simpa only [one_mul] using hDy)
      have hf2 : F x ^ 2 ≤ (q * F y) ^ 2 := by gcongr
      have hq3 : q ^ 3 = Real.exp (3 * ‖x - y‖ / ell) := by
        change Real.exp a ^ 3 = _
        rw [pow_succ, pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [a]
        ring
      calc
        w j x = F x ^ 2 * X j x / ell := rfl
        _ ≤ (q * F y) ^ 2 * (q * X j y) / ell :=
          (div_le_div_iff_of_pos_right hell).2
            (mul_le_mul hf2 (hx j) (Real.exp_pos _).le (sq_nonneg _))
        _ = q ^ 3 * w j y := by
          change _ = q ^ 3 * (F y ^ 2 * X j y / ell)
          ring
        _ = _ := by rw [hq3]
    have hupper (t : ℝ) (x y : E) (j : Fin m) :
        P t x j ≤ Real.exp (3 * ‖x - y‖ / ell) * P t y j := by
      change (∫ g : G, w j (x + TE t g) ∂gammaE) ≤
        Real.exp (3 * ‖x - y‖ / ell) * (∫ g : G, w j (y + TE t g) ∂gammaE)
      rw [← integral_const_mul]
      apply integral_mono (hPint t x j) ((hPint t y j).const_mul _)
      intro g
      have he : (x + TE t g) - (y + TE t g) = x - y := by abel
      simpa only [he] using hratio (x + TE t g) (y + TE t g) j
    intro t x y j
    rw [hp, hp]
    refine ⟨?_, hupper t x y j⟩
    have h := hupper t y x j
    rw [norm_sub_rev y x] at h
    rw [show -3 * ‖x - y‖ / ell = -(3 * ‖x - y‖ / ell) by ring, Real.exp_neg,
      ← div_eq_inv_mul]
    exact (div_le_iff₀ (Real.exp_pos _)).2 (by simpa only [mul_comm] using h)
  /- @proof-region region.target-node.session.28d00699b99b660c end -/

end Statlib.Imported

