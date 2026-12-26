import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_2000221108_9fcc8b9d_d80b560d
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
theorem weighted_face_curvature_e46c0c32 : ∀ (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r)
    (ell : ℝ) (hell : 0 < ell)
    (T : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ)),
    let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
      Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
    let F (u : Fin m → ℝ) : ℝ := (1 + ∑ k : Fin m, Real.exp (u k / ell))⁻¹
    let pi (u : Fin m → ℝ) (k : Fin m) : ℝ := F u * Real.exp (u k / ell)
    let weight (u : Fin m → ℝ) (j : Fin m) : ℝ := F u * pi u j / ell
    let U (x : Fin m → ℝ) : ℝ := -(∫ y, F (x + T y) ∂gamma)
    let e (j : Fin m) : Fin m → ℝ := Pi.single j (1 : ℝ)
    let p (x : Fin m → ℝ) (j : Fin m) : ℝ := fderiv ℝ U x (e j)
    let q (x : Fin m → ℝ) : ℝ := ∑ j : Fin m, p x j
    let P (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (p x)
    let H (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
      fun j k => iteratedFDeriv ℝ 2 U x ![e j, e k]
    let D2q (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
      fun j k => iteratedFDeriv ℝ 2 q x ![e j, e k]
    let Ip (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := H x * (P x)⁻¹ * H x
    let K (x : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ := (2 : ℝ) • Ip x - D2q x
    let quad (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) : ℝ :=
      ∑ j : Fin m, v j * M.mulVec v j
    ∀ x : Fin m → ℝ,
      (∀ j : Fin m, p x j = (∫ y, weight (x + T y) j ∂gamma) ∧ 0 < p x j) ∧
      (∀ j : Fin m, (∑ k : Fin m, |((P x)⁻¹ * H x) j k|) ≤ 3 / ell) ∧
      (∀ v : Fin m → ℝ, 0 ≤ quad (Ip x) v ∧ quad (Ip x) v ≤ quad (K x) v ∧
        quad (K x) v ≤ (12 / ell ^ (2 : ℕ)) * quad (P x) v) ∧
      (∀ v w : Fin m → ℝ,
        (∑ j : Fin m, |iteratedFDeriv ℝ 2 (fun a => p a j) x ![v, w]|) ≤
          Real.sqrt (quad (K x) v * quad (K x) w)) ∧
      (∀ z : Fin m → ℝ, ‖z‖ ≤ ell / 10000 → ∀ v : Fin m → ℝ,
        quad (K (x + z)) v ≤ 2 * quad (K x) v ∧
        |quad (D2q (x + z) - D2q x) v| ≤ quad (K x) v / 4) ∧
      (∀ (z : Fin m → ℝ) (j : Fin m),
        Real.exp (-(3 * ‖z‖ / ell)) ≤ p (x + z) j / p x j ∧
        p (x + z) j / p x j ≤ Real.exp (3 * ‖z‖ / ell)) := by
  /- @proof-region region.target-node.session.33883e7348a33d2f begin -/
  intro m r hm hr ell hell T gamma F piFace weight U e p q P H Dq2 Ip K quad
  have hden : ∀ x : Fin m → ℝ, 0 < 1 + ∑ j : Fin m, Real.exp (x j / ell) := by
    intro x
    positivity
  have hF : ∀ x, 0 < F x ∧ F x ≤ 1 := by
    intro x
    change 0 < (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹ ∧ _
    constructor
    · exact inv_pos.mpr (hden x)
    · change (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹ ≤ 1
      apply inv_le_one_of_one_le₀
      have hs : 0 ≤ ∑ j : Fin m, Real.exp (x j / ell) := by positivity
      linarith
  have hpi : ∀ x j, 0 < piFace x j := by
    intro x j
    change 0 < F x * Real.exp (x j / ell)
    exact mul_pos (hF x).1 (Real.exp_pos _)
  have hsum : ∀ x, F x + ∑ j, piFace x j = 1 := by
    intro x
    simp only [piFace, ← Finset.mul_sum, ← mul_one_add]
    change (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹ * _ = 1
    exact inv_mul_cancel₀ (hden x).ne'
  have hw : ∀ x j, 0 < weight x j ∧ weight x j ≤ ell⁻¹ := by
    intro x j
    change 0 < F x * piFace x j / ell ∧ F x * piFace x j / ell ≤ ell⁻¹
    have hj : piFace x j ≤ ∑ k, piFace x k := by
      exact Finset.single_le_sum (fun k _ => (hpi x k).le) (Finset.mem_univ j)
    have hj' : piFace x j ≤ 1 := by linarith [(hsum x), (hF x).1]
    refine ⟨div_pos (mul_pos (hF x).1 (hpi x j)) hell, ?_⟩
    rw [← one_div]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (hF x).2 (hpi x j).le hj') hell.le
  have hFcd : ContDiff ℝ ⊤ F := by
    change ContDiff ℝ ⊤ (fun x : Fin m → ℝ => (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹)
    apply ContDiff.inv
    · fun_prop
    · exact fun x => (hden x).ne'
  have hwcd : ∀ j, ContDiff ℝ ⊤ (fun x => weight x j) := by
    intro j
    change ContDiff ℝ ⊤ (fun x : Fin m → ℝ => F x * (F x * Real.exp (x j / ell)) / ell)
    fun_prop
  let A := T
  letI : IsProbabilityMeasure gamma :=
    Measure.isProbabilityMeasure_map (MeasurableEquiv.toLp 2 (Fin r → ℝ)).measurable.aemeasurable
  let M (x : Fin m → ℝ) (j : Fin m) := ∫ g, weight (x + A g) j ∂gamma
  have hwi (x : Fin m → ℝ) (j : Fin m) : Integrable (fun g => weight (x + A g) j) gamma := by
    have hc : Continuous (fun g => weight (x + A g) j) :=
      (hwcd j).continuous.comp (continuous_const.add A.continuous)
    exact Integrable.of_bound hc.aestronglyMeasurable ell⁻¹
      (Filter.Eventually.of_forall fun g => by simpa [Real.norm_eq_abs, abs_of_pos (hw (x + A g) j).1] using (hw (x + A g) j).2)
  have hMpos (x : Fin m → ℝ) (j : Fin m) : 0 < M x j := by
    apply (integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall (fun g => (hw (x + A g) j).1.le)) (hwi x j)).mpr
    have hs : Function.support (fun g => weight (x + A g) j) = Set.univ := by
      ext g
      simp [(hw (x + A g) j).1.ne']
    rw [hs]
    simp
  let J (j : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let B (x : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ℝ := ∑ k, piFace x k • J k
  let S0 (x : Fin m → ℝ) (j : Fin m) := ell⁻¹ • (J j - (2 : ℝ) • B x)
  have hJ (j : Fin m) (v : Fin m → ℝ) : J j v = v j := rfl
  have hB (x v : Fin m → ℝ) : B x v = ∑ k, piFace x k * v k := by
    simp [B, hJ]
  have hS0 (x v : Fin m → ℝ) (j : Fin m) : S0 x j v = (v j - 2 * ∑ k, piFace x k * v k) / ell := by
    simp [S0, hB, hJ, div_eq_mul_inv, mul_comm]
  have hExp (x : Fin m → ℝ) (j : Fin m) :
      HasFDerivAt (fun u : Fin m → ℝ => Real.exp (u j / ell))
        ((Real.exp (x j / ell) / ell) • J j) x := by
    have hd := ((ell⁻¹ • J j) : (Fin m → ℝ) →L[ℝ] ℝ).hasFDerivAt.exp (x := x)
    simpa [hJ, div_eq_mul_inv, smul_smul, mul_comm ell⁻¹] using hd
  have hFd (x : Fin m → ℝ) : HasFDerivAt F ((-(F x / ell)) • B x) x := by
    let d (u : Fin m → ℝ) := 1 + ∑ j : Fin m, Real.exp (u j / ell)
    have hD : HasFDerivAt d (∑ k : Fin m, (Real.exp (x k / ell) / ell) • J k) x := by
      exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun k _ => hExp x k)).const_add 1
    have hd := (hasDerivAt_inv (hden x).ne').hasFDerivAt.comp x hD
    convert hd using 1
    ext v
    have he : F x = (d x)⁻¹ := rfl
    change (-(F x / ell)) * B x v =
      (∑ k : Fin m, (Real.exp (x k / ell) / ell) • J k) v * (-(d x ^ 2)⁻¹)
    simp only [hB, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hJ,
      smul_eq_mul, piFace, he, div_eq_mul_inv, mul_inv_rev, pow_two,
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  let L (x : Fin m → ℝ) (j : Fin m) := ell⁻¹ • (J j - B x)
  have hpid (x : Fin m → ℝ) (j : Fin m) :
      HasFDerivAt (fun u => piFace u j) (piFace x j • L x j) x := by
    have hd := (hFd x).mul (hExp x j)
    have he : piFace x j • L x j =
        F x • ((Real.exp (x j / ell) / ell) • J j) +
        Real.exp (x j / ell) • ((-(F x / ell)) • B x) := by
      ext v
      simp only [L, piFace, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [he]
    exact hd
  have hwd (x : Fin m → ℝ) (j : Fin m) :
      HasFDerivAt (fun u => weight u j) (weight x j • S0 x j) x := by
    have hd := ((hFd x).mul (hpid x j)).const_mul ell⁻¹
    have he : weight x j • S0 x j = ell⁻¹ •
        (F x • (piFace x j • L x j) + piFace x j • ((-(F x / ell)) • B x)) := by
      ext v
      simp only [weight, S0, L, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [he]
    convert hd using 1
    funext u
    change F u * piFace u j / ell = ell⁻¹ * (F u * piFace u j)
    ring
  have hv (v : Fin m → ℝ) (j : Fin m) : |v j| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j
  have hBbound (x v : Fin m → ℝ) : |B x v| ≤ ‖v‖ := by
    rw [hB]
    calc
      |∑ k, piFace x k * v k| ≤ ∑ k, |piFace x k * v k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, piFace x k * ‖v‖ := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_pos (hpi x k)]
        exact mul_le_mul_of_nonneg_left (hv v k) (hpi x k).le
      _ ≤ ‖v‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (norm_nonneg v) (by linarith [hsum x, (hF x).1])
  have hSbound (x v : Fin m → ℝ) (j : Fin m) : |S0 x j v| ≤ (3 / ell) * ‖v‖ := by
    rw [hS0, abs_div, abs_of_pos hell, ← hB]
    apply (div_le_iff₀ hell).2
    calc
      |v j - 2 * B x v| ≤ |v j| + |2 * B x v| := abs_sub _ _
      _ ≤ ‖v‖ + 2 * ‖v‖ := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [hv v j, hBbound x v]
      _ = 3 / ell * ‖v‖ * ell := by field_simp; ring
  have hpicd (j : Fin m) : ContDiff ℝ ⊤ (fun x => piFace x j) := by
    change ContDiff ℝ ⊤ (fun x : Fin m → ℝ => F x * Real.exp (x j / ell))
    fun_prop
  have hBc : Continuous B := by
    unfold B
    have hp' (j : Fin m) := (hpicd j).continuous
    fun_prop
  have hS0c (j : Fin m) : Continuous (fun x => S0 x j) := by
    unfold S0
    fun_prop
  have hconv : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      (f : (Fin m → ℝ) → V) (df : (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] V) (c d : ℝ),
      Continuous f → Continuous df → (∀ u, ‖f u‖ ≤ c) → (∀ u, ‖df u‖ ≤ d) →
      (∀ u, HasFDerivAt f (df u) u) → ∀ x,
      HasFDerivAt (fun u => ∫ g, f (u + A g) ∂gamma) (∫ g, df (x + A g) ∂gamma) x := by
    intro V _ _ _ f df c d hc hdc hf hd hh x
    have hmF (u : Fin m → ℝ) : AEStronglyMeasurable (fun g => f (u + A g)) gamma :=
      (hc.comp (continuous_const.add A.continuous)).aestronglyMeasurable
    have hmD (u : Fin m → ℝ) : AEStronglyMeasurable (fun g => df (u + A g)) gamma :=
      (hdc.comp (continuous_const.add A.continuous)).aestronglyMeasurable
    apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) (bound := fun _ => d)
      Filter.univ_mem (Filter.Eventually.of_forall hmF)
      (Integrable.of_bound (hmF x) c (Filter.Eventually.of_forall fun g => hf (x + A g)))
      (hmD x) (Filter.Eventually.of_forall fun g u _ => hd (u + A g)) (integrable_const d)
    exact Filter.Eventually.of_forall fun g u _ => by
      simpa using (hh (u + A g)).comp u ((hasFDerivAt_id u).add_const (A g))
  have hFn (x : Fin m → ℝ) : ‖F x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos (hF x).1] using (hF x).2
  have hFdn (x : Fin m → ℝ) : ‖(-(F x / ell)) • B x‖ ≤ ell⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hell.le)
    intro v
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos (div_pos (hF x).1 hell)]
    refine mul_le_mul (by simpa only [one_div] using div_le_div_of_nonneg_right (hF x).2 hell.le)
      (hBbound x v) (abs_nonneg _) (inv_nonneg.mpr hell.le)
  have hnegB (u : Fin m → ℝ) : (-(F u / ell)) • B u = -((F u / ell) • B u) := by
    ext v
    simp
  have hUderiv (x : Fin m → ℝ) : HasFDerivAt U (∫ g, (F (x + A g) / ell) • B (x + A g) ∂gamma) x := by
    have hFc := hFcd.continuous
    have hdc : Continuous (fun u : Fin m → ℝ => (-(F u / ell)) • B u) := by fun_prop
    have h := (hconv F (fun u => (-(F u / ell)) • B u) 1 ell⁻¹ hFcd.continuous hdc hFn hFdn hFd x).neg
    rw [← neg_neg (∫ g, (F (x + A g) / ell) • B (x + A g) ∂gamma), ← integral_neg]
    simpa only [U, hnegB, A] using h
  have hUint (x : Fin m → ℝ) : Integrable (fun g => (F (x + A g) / ell) • B (x + A g)) gamma := by
    have hFc := hFcd.continuous
    have hcont : Continuous (fun g => (F (x + A g) / ell) • B (x + A g)) := by fun_prop
    apply Integrable.of_bound hcont.aestronglyMeasurable ell⁻¹
    filter_upwards [] with g
    simpa only [hnegB, norm_neg] using hFdn (x + A g)
  have hpM (x : Fin m → ℝ) (j : Fin m) : p x j = M x j := by
    change fderiv ℝ U x (e j) = _
    rw [(hUderiv x).fderiv, ContinuousLinearMap.integral_apply (hUint x)]
    apply integral_congr_ae
    filter_upwards [] with g
    simp [hB, e, Pi.single_apply, weight, div_eq_mul_inv, mul_comm, mul_assoc]
  let D (u : Fin m → ℝ) (j : Fin m) := weight u j • S0 u j
  have hDc (j : Fin m) : Continuous (fun u => D u j) := by
    have h' := (hwcd j).continuous
    unfold D
    fun_prop
  have hDn (u : Fin m → ℝ) (j : Fin m) : ‖D u j‖ ≤ ell⁻¹ * (3 / ell) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖(weight u j • S0 u j) v‖ ≤ _
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hw u j).1, mul_assoc]
    exact mul_le_mul (hw u j).2 (hSbound u v j) (abs_nonneg _) (by positivity)
  let MD (x : Fin m → ℝ) (j : Fin m) := ∫ g, D (x + A g) j ∂gamma
  have hMd (x : Fin m → ℝ) (j : Fin m) : HasFDerivAt (fun y => M y j) (MD x j) x := by
    apply hconv (fun u => weight u j) (fun u => D u j) ell⁻¹ (ell⁻¹ * (3 / ell))
      (hwcd j).continuous (hDc j) _ (fun u => hDn u j) (fun u => hwd u j) x
    intro u
    simpa only [Real.norm_eq_abs, abs_of_pos (hw u j).1] using (hw u j).2
  have hMDint (x : Fin m → ℝ) (j : Fin m) : Integrable (fun g => D (x + A g) j) gamma :=
    Integrable.of_bound ((hDc j).comp (continuous_const.add A.continuous)).aestronglyMeasurable _
      (Filter.Eventually.of_forall fun g => hDn (x + A g) j)
  have hMDapply (x v : Fin m → ℝ) (j : Fin m) : MD x j v =
      ∫ g, weight (x + A g) j * S0 (x + A g) j v ∂gamma := by
    simp only [MD, ContinuousLinearMap.integral_apply (hMDint x j), D,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
  let DB (u : Fin m → ℝ) : (Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ) :=
    ∑ k, (piFace u k • L u k).smulRight (J k)
  have hDBd (u : Fin m → ℝ) : HasFDerivAt B (DB u) u := by
    apply HasFDerivAt.fun_sum (u := Finset.univ)
    intro k _
    simpa using (hpid u k).smul (hasFDerivAt_const (x := u) (c := J k))
  have hDB (u v w : Fin m → ℝ) : DB u v w =
      ell⁻¹ * ((∑ k, piFace u k * v k * w k) - B u v * B u w) := by
    simp only [DB, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul, hJ]
    simp only [mul_sub, hB u w, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let DS0 (u : Fin m → ℝ) := (-(2 * ell⁻¹) : ℝ) • DB u
  have hDS0d (u : Fin m → ℝ) (j : Fin m) : HasFDerivAt (fun y => S0 y j) (DS0 u) u := by
    have hd := ((hasFDerivAt_const (x := u) (c := J j)).sub ((hDBd u).const_smul (2 : ℝ))).const_smul (ell⁻¹)
    convert hd using 1
    ext v w
    simp [DS0, mul_comm, mul_left_comm, mul_assoc]
  let DD (u : Fin m → ℝ) (j : Fin m) := weight u j • DS0 u + (D u j).smulRight (S0 u j)
  have hDDd (u : Fin m → ℝ) (j : Fin m) : HasFDerivAt (fun y => D y j) (DD u j) u :=
    (hwd u j).smul (hDS0d u j)
  have hDDc (j : Fin m) : Continuous (fun u => DD u j) := by
    have hp' (k : Fin m) := (hpicd k).continuous
    have hw' := (hwcd j).continuous
    let sr := ContinuousLinearMap.smulRightL ℝ (Fin m → ℝ) ((Fin m → ℝ) →L[ℝ] ℝ)
    change Continuous (fun u => weight u j • ((-(2 * ell⁻¹) : ℝ) •
      ∑ k, sr (piFace u k • L u k) (J k)) + sr (D u j) (S0 u j))
    have hLc (k : Fin m) : Continuous (fun u => L u k) := by unfold L; fun_prop
    exact ((hw'.smul (Continuous.const_smul (by
      apply continuous_finset_sum
      intro k _
      exact (sr.continuous.comp ((hp' k).smul (hLc k))).clm_apply continuous_const) _))).add
        ((sr.continuous.comp (hDc j)).clm_apply (hS0c j))
  have hDS0apply (u v w : Fin m → ℝ) : DS0 u v w =
      -(2 / ell ^ (2 : ℕ)) * ((∑ k, piFace u k * v k * w k) - B u v * B u w) := by
    simp only [DS0, ContinuousLinearMap.smul_apply, smul_eq_mul, hDB, div_eq_mul_inv,
      pow_two, mul_inv_rev]
    ring
  have hDDapply (u v w : Fin m → ℝ) (j : Fin m) : DD u j v w =
      weight u j * (S0 u j v * S0 u j w + DS0 u v w) := by
    simp only [DD, D, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hcov (u v w : Fin m → ℝ) : |∑ k, piFace u k * v k * w k| ≤ ‖v‖ * ‖w‖ := by
    calc
      _ ≤ ∑ k, |piFace u k * v k * w k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k, piFace u k * (‖v‖ * ‖w‖) := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_mul, abs_of_pos (hpi u k), mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hv v k) (hv w k) (abs_nonneg _) (norm_nonneg _)) (hpi u k).le
      _ ≤ ‖v‖ * ‖w‖ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) (by linarith [hsum u, (hF u).1])
  have hDS0n (u v w : Fin m → ℝ) : |DS0 u v w| ≤ (4 / ell ^ 2) * (‖v‖ * ‖w‖) := by
    rw [hDS0apply, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 / ell ^ (2 : ℕ))]
    calc
      _ ≤ (2 / ell ^ 2) * (|∑ k, piFace u k * v k * w k| + |B u v * B u w|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ (2 / ell ^ 2) * (‖v‖ * ‖w‖ + ‖v‖ * ‖w‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add (hcov u v w)
          (mul_le_mul (hBbound u v) (hBbound u w) (abs_nonneg _) (norm_nonneg _))) (by positivity)
      _ = _ := by ring
  let d2 := ell⁻¹ * ((3 / ell) * (3 / ell) + 4 / ell ^ (2 : ℕ))
  have hd2 : 0 ≤ d2 := by dsimp [d2]; positivity
  have hDDn (u : Fin m → ℝ) (j : Fin m) : ‖DD u j‖ ≤ d2 := by
    apply ContinuousLinearMap.opNorm_le_bound _ hd2
    intro v
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hd2 (norm_nonneg v))
    intro w
    rw [Real.norm_eq_abs, hDDapply, abs_mul, abs_of_pos (hw u j).1]
    calc
      _ ≤ ell⁻¹ * (|S0 u j v * S0 u j w| + |DS0 u v w|) :=
        mul_le_mul (hw u j).2 (abs_add_le ..) (abs_nonneg _) (by positivity)
      _ ≤ ell⁻¹ * (((3 / ell) * ‖v‖) * ((3 / ell) * ‖w‖) + (4 / ell ^ 2) * (‖v‖ * ‖w‖)) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (hSbound u v j) (hSbound u w j) (abs_nonneg _) (by positivity))
          (hDS0n u v w)) (by positivity)
      _ = _ := by dsimp [d2]; ring
  let MDD (x : Fin m → ℝ) (j : Fin m) := ∫ g, DD (x + A g) j ∂gamma
  have hMDd (x : Fin m → ℝ) (j : Fin m) : HasFDerivAt (fun y => MD y j) (MDD x j) x :=
    hconv (fun y => D y j) (fun y => DD y j) _ d2 (hDc j) (hDDc j)
      (fun y => hDn y j) (fun y => hDDn y j) (fun y => hDDd y j) x
  letI : NormedAddCommGroup ((Fin m → ℝ) →L[ℝ] ((Fin m → ℝ) →L[ℝ] ℝ)) := inferInstance
  have hMDDint (x : Fin m → ℝ) (j : Fin m) : Integrable (fun g : EuclideanSpace ℝ (Fin r) => DD (x + A g) j) gamma := by
    have hc : Continuous (fun g : EuclideanSpace ℝ (Fin r) => DD (x + A g) j) :=
      (hDDc j).comp (continuous_const.add A.continuous)
    exact Integrable.of_bound hc.aestronglyMeasurable d2
      (Filter.Eventually.of_forall fun g => hDDn (x + A g) j)
  have hMDDapply (x v w : Fin m → ℝ) (j : Fin m) : MDD x j v w =
      ∫ g, weight (x + A g) j * (S0 (x + A g) j v * S0 (x + A g) j w + DS0 (x + A g) v w) ∂gamma := by
    change (∫ g, DD (x + A g) j ∂gamma) v w = _
    rw [ContinuousLinearMap.integral_apply (hMDDint x j)]
    have hi : Integrable (fun g => DD (x + A g) j v) gamma := by
      exact (ContinuousLinearMap.apply ℝ ((Fin m → ℝ) →L[ℝ] ℝ) v).integrable_comp (hMDDint x j)
    rw [ContinuousLinearMap.integral_apply hi]
    simp only [hDDapply]
  have hMDf (j : Fin m) : fderiv ℝ (fun x => M x j) = fun x => MD x j :=
    funext fun x => (hMd x j).fderiv
  have hM2f (x : Fin m → ℝ) (j : Fin m) (a : Fin 2 → Fin m → ℝ) :
      iteratedFDeriv ℝ 2 (fun y => M y j) x a = MDD x j (a 0) (a 1) := by
    rw [iteratedFDeriv_two_apply, hMDf, (hMDd x j).fderiv]
  have hMDDc (j : Fin m) : Continuous (fun x => MDD x j) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => d2)
    · exact Filter.Eventually.of_forall fun u => ((hDDc j).comp (continuous_const.add A.continuous)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun u => Filter.Eventually.of_forall fun g => hDDn (u + A g) j
    · exact integrable_const d2
    · exact Filter.Eventually.of_forall fun g =>
        ((hDDc j).comp (continuous_id.add continuous_const)).continuousAt
  have hMcd (j : Fin m) : ContDiff ℝ 2 (fun x => M x j) := by
    have h1 : ContDiff ℝ 1 (fun x => MD x j) := by
      apply contDiff_one_iff_fderiv.mpr
      refine ⟨fun x => (hMDd x j).differentiableAt, ?_⟩
      rw [show fderiv ℝ (fun x => MD x j) = (fun x => MDD x j) from funext fun x => (hMDd x j).fderiv]
      exact hMDDc j
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv, hMDf]
    exact ⟨fun x => (hMd x j).differentiableAt, by simp, h1⟩
  let C (x : Fin m → ℝ) (j : Fin m) (v w : Fin m → ℝ) :=
    -M x j * iteratedFDeriv ℝ 2 (fun y => Real.log (M y j)) x ![v,w]
  let moment (x : Fin m → ℝ) (v : Fin m → ℝ) := ∑ k, piFace x k * v k ^ (2 : ℕ)
  have hmomentc (v : Fin m → ℝ) : Continuous (fun x => moment x v) := by
    have hc (k : Fin m) := (hpicd k).continuous
    unfold moment
    fun_prop
  have hC (j : Fin m) :
      (∀ x v, 0 ≤ C x j v v ∧ C x j v v ≤ (2 / ell ^ (2 : ℕ)) *
          (∫ g, weight (x + A g) j * moment (x + A g) v ∂gamma)) ∧
      (∀ x z v, C (x + z) j v v ≤ Real.exp (5 * ‖z‖ / ell) * C x j v v) := by
    apply logistic_face_weighted_log_hessian_9fcc8b9d m r hm hr ell hell A j
      (fun x => hMpos x j) (hMcd j)
    · intro x v
      change fderiv ℝ (fun y => M y j) x v = ∫ g, weight (x + A g) j *
        ((v j - 2 * ∑ k, piFace (x + A g) k * v k) / ell) ∂gamma
      simp only [(hMd x j).fderiv, hMDapply, hS0]
    · intro x v
      change iteratedFDeriv ℝ 2 (fun y => M y j) x ![v,v] = _
      rw [hM2f]
      change MDD x j v v = _
      rw [hMDDapply]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun g => by
        simp only [hS0, hDS0apply, hB, pow_two, neg_mul, sub_eq_add_neg]
        rfl
  let S (x : Fin m → ℝ) (j : Fin m) := (M x j)⁻¹ • MD x j
  let SD (x : Fin m → ℝ) (j : Fin m) :=
    (M x j)⁻¹ • MDD x j + ((-(M x j ^ 2)⁻¹) • MD x j).smulRight (MD x j)
  have hSd (x : Fin m → ℝ) (j : Fin m) : HasFDerivAt (fun y => S y j) (SD x j) x := by
    have hi := (hasDerivAt_inv (hMpos x j).ne').hasFDerivAt.comp x (hMd x j)
    have he : (ContinuousLinearMap.toSpanSingleton ℝ (-(M x j ^ 2)⁻¹)).comp (MD x j) =
        (-(M x j ^ 2)⁻¹) • MD x j := by
      ext v
      change MD x j v * (-(M x j ^ 2)⁻¹) = (-(M x j ^ 2)⁻¹) * MD x j v
      ring
    rw [he] at hi
    exact hi.smul (hMDd x j)
  have hlogd (x : Fin m → ℝ) (j : Fin m) : HasFDerivAt (fun y => Real.log (M y j)) (S x j) x := by
    have hd := (Real.hasDerivAt_log (hMpos x j).ne').hasFDerivAt.comp x (hMd x j)
    convert hd using 1
    ext v
    change (M x j)⁻¹ * MD x j v = MD x j v * (M x j)⁻¹
    ring
  have hCeq (x v w : Fin m → ℝ) (j : Fin m) :
      C x j v w = M x j * (S x j v * S x j w) - MDD x j v w := by
    have he : fderiv ℝ (fun y => Real.log (M y j)) = fun y => S y j :=
      funext fun y => (hlogd y j).fderiv
    simp only [C, iteratedFDeriv_two_apply, he, (hSd x j).fderiv]
    change -M x j * SD x j v w = _
    simp only [SD, S, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    field_simp [(hMpos x j).ne']
    <;> ring
  have hCSD (x v w : Fin m → ℝ) (j : Fin m) : C x j v w = -M x j * SD x j v w := by
    have he : fderiv ℝ (fun y => Real.log (M y j)) = fun y => S y j :=
      funext fun y => (hlogd y j).fderiv
    simp only [C, iteratedFDeriv_two_apply, he, (hSd x j).fderiv]
    rfl
  have hMDDsymm (x v w : Fin m → ℝ) (j : Fin m) : MDD x j v w = MDD x j w v := by
    rw [hMDDapply, hMDDapply]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => by
      simp only [hDS0apply]
      have he : (∑ k, piFace (x + A g) k * v k * w k) = ∑ k, piFace (x + A g) k * w k * v k := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [he]
      ring
  have hCsymm (x v w : Fin m → ℝ) (j : Fin m) : C x j v w = C x j w v := by
    rw [hCeq, hCeq, hMDDsymm x v w j, mul_comm (S x j v)]
  have hBasis (v : Fin m → ℝ) : (∑ k, v k • e k) = v := by
    funext i
    simp [e, Pi.single_apply, eq_comm]
  have hCLM (f : (Fin m → ℝ) →L[ℝ] ℝ) (v : Fin m → ℝ) :
      f v = ∑ k, v k * f (e k) := by
    conv_lhs => rw [← hBasis v]
    simp only [map_sum, ContinuousLinearMap.map_smul, smul_eq_mul]
  have hUf : fderiv ℝ U = fun x => ∑ j, M x j • J j := by
    funext x
    ext v
    rw [hCLM (fderiv ℝ U x) v]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, hJ, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]; exact congrArg (fun a => a * v j) (hpM x j)
  let E2 (x : Fin m → ℝ) := ∑ j, (MD x j).smulRight (J j)
  have hUfd (x : Fin m → ℝ) : HasFDerivAt (fderiv ℝ U) (E2 x) x := by
    rw [hUf]
    apply HasFDerivAt.fun_sum (u := Finset.univ)
    intro j _
    simpa using (hMd x j).smul (hasFDerivAt_const (x := x) (c := J j))
  have hH (x : Fin m → ℝ) (j k : Fin m) : H x j k = MD x k (e j) := by
    change iteratedFDeriv ℝ 2 U x ![e j,e k] = _
    rw [iteratedFDeriv_two_apply, (hUfd x).fderiv]
    change E2 x (e j) (e k) = _
    simp [E2, hJ, e, Pi.single_apply]
  have hMDsymm (x : Fin m → ℝ) (j k : Fin m) : MD x k (e j) = MD x j (e k) := by
    rw [hMDapply, hMDapply]
    apply integral_congr_ae
    filter_upwards [] with g
    have he (a b : Fin m) : B (x + A g) (e a) = piFace (x + A g) a := by
      simp [hB, e, Pi.single_apply]
    have hs (a b : Fin m) : S0 (x + A g) b (e a) = ((e a) b - 2 * piFace (x + A g) a) / ell := by
      rw [hS0, ← hB, he a b]
    rw [hs, hs]
    by_cases hjk : j = k
    · subst k; rfl
    · simp only [e, Pi.single_apply, if_neg hjk, if_neg (Ne.symm hjk), zero_sub, weight]
      ring
  have hHrow (x : Fin m → ℝ) (j k : Fin m) : H x j k = MD x j (e k) :=
    (hH x j k).trans (hMDsymm x j k)
  have hHsymm (x : Fin m → ℝ) (j k : Fin m) : H x j k = H x k j := by
    rw [hH x j k, hHrow x k j]
  have hqf : fderiv ℝ q = fun x => ∑ j, MD x j := by
    funext x
    have he : q = fun x => ∑ j, M x j := funext fun x => Finset.sum_congr rfl (fun j _ => hpM x j)
    rw [he]
    exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hMd x j)).fderiv
  have hq2 (x : Fin m → ℝ) (a : Fin 2 → Fin m → ℝ) :
      iteratedFDeriv ℝ 2 q x a = ∑ j, MDD x j (a 0) (a 1) := by
    rw [iteratedFDeriv_two_apply, hqf, (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ => hMDd x j)).fderiv]
    simp only [ContinuousLinearMap.sum_apply]
  have hp2 (x : Fin m → ℝ) (j : Fin m) (a : Fin 2 → Fin m → ℝ) :
      iteratedFDeriv ℝ 2 (fun y => p y j) x a = MDD x j (a 0) (a 1) := by
    rw [show (fun y => p y j) = (fun y => M y j) from funext fun y => hpM y j, hM2f]
  have hHM (x v : Fin m → ℝ) (j : Fin m) : (H x).mulVec v j = MD x j v := by
    change (∑ k, H x j k * v k) = _
    rw [hCLM (MD x j) v]
    simp only [hHrow, mul_comm]
  have hPInv (x : Fin m → ℝ) : (P x)⁻¹ = Matrix.diagonal (fun j => (M x j)⁻¹) := by
    change (Matrix.diagonal (p x))⁻¹ = _
    rw [Matrix.inv_diagonal]
    apply congrArg Matrix.diagonal
    funext j
    have hu : IsUnit (p x) := Pi.isUnit_iff.mpr fun k =>
      isUnit_iff_ne_zero.mpr (by rw [hpM]; exact (hMpos x k).ne')
    have he := congrFun (Ring.inverse_mul_cancel (p x) hu) j
    change Ring.inverse (p x) j * p x j = 1 at he
    rw [hpM] at he
    exact (eq_div_iff (hMpos x j).ne').mpr he |>.trans (one_div _)
  let Is (x v : Fin m → ℝ) := ∑ j, M x j * (S x j v) ^ (2 : ℕ)
  let Cr (x v : Fin m → ℝ) := ∑ j, C x j v v
  have hIs (x v : Fin m → ℝ) : quad (Ip x) v = Is x v := by
    change (∑ i, v i * (H x * (P x)⁻¹ * H x).mulVec v i) = _
    simp only [← Matrix.mulVec_mulVec, hPInv]
    change (∑ i, v i * ∑ j, H x i j * (Matrix.diagonal (fun j => (M x j)⁻¹)).mulVec ((H x).mulVec v) j) = _
    simp only [Matrix.mulVec_diagonal, hHM]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    have he : (∑ i, v i * (H x i j * ((M x j)⁻¹ * MD x j v))) =
        (∑ i, H x j i * v i) * ((M x j)⁻¹ * MD x j v) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hHsymm x i j]
      ring
    rw [he]
    change (H x).mulVec v j * ((M x j)⁻¹ * MD x j v) = _
    rw [hHM]
    simp only [S, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [(hMpos x j).ne']
    <;> ring
  have hPq (x v : Fin m → ℝ) : quad (P x) v = ∑ j, M x j * (v j) ^ (2 : ℕ) := by
    change (∑ j, v j * (Matrix.diagonal (p x)).mulVec v j) = _
    simp only [Matrix.mulVec_diagonal, hpM]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hQ2 (x v : Fin m → ℝ) : quad (Dq2 x) v = ∑ j, MDD x j v v := by
    change (∑ i, v i * ∑ k, iteratedFDeriv ℝ 2 q x ![e i,e k] * v k) = _
    simp only [hq2, Matrix.cons_val_zero, Matrix.cons_val_one, Finset.sum_mul, Finset.mul_sum]
    calc
      _ = ∑ j, ∑ k, ∑ i, v i * (MDD x j (e i) (e k) * v k) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [hCLM (MDD x j v) v]
        apply Finset.sum_congr rfl
        intro k _
        have he : MDD x j v (e k) = ∑ i, v i * MDD x j (e i) (e k) := by
          conv_lhs => rw [← hBasis v]
          simp only [map_sum, ContinuousLinearMap.map_smul, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul]
        rw [he, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
  have hQuadSub (B₁ B₂ : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
      quad (B₁ - B₂) v = quad B₁ v - quad B₂ v := by
    simp only [quad, Matrix.sub_mulVec, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hQuadSmul (c : ℝ) (B₁ : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
      quad (c • B₁) v = c * quad B₁ v := by
    simp only [quad, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hQ2IC (x v : Fin m → ℝ) : quad (Dq2 x) v = Is x v - Cr x v := by
    rw [hQ2]
    simp only [Is, Cr, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hCeq, pow_two]; ring
  have hKIC (x v : Fin m → ℝ) : quad (K x) v = Is x v + Cr x v := by
    change quad ((2 : ℝ) • Ip x - Dq2 x) v = _
    rw [hQuadSub, hQuadSmul, hIs, hQ2IC]
    ring
  have hIsnn (x v : Fin m → ℝ) : 0 ≤ Is x v :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hMpos x j).le (sq_nonneg _)
  have hCrnn (x v : Fin m → ℝ) : 0 ≤ Cr x v :=
    Finset.sum_nonneg fun j _ => ((hC j).1 x v).1
  have hMDb (x v : Fin m → ℝ) (j : Fin m) : |MD x j v| ≤ M x j * ((3 / ell) * ‖v‖) := by
    rw [hMDapply]
    calc
      _ ≤ ∫ g, |weight (x + A g) j * S0 (x + A g) j v| ∂gamma := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun g => weight (x + A g) j * S0 (x + A g) j v)
      _ ≤ ∫ g, weight (x + A g) j * ((3 / ell) * ‖v‖) ∂gamma := by
        have hi := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hMDint x j)
        have hi' : Integrable (fun g => weight (x + A g) j * S0 (x + A g) j v) gamma := by
          simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, D, ContinuousLinearMap.smul_apply, smul_eq_mul] using hi
        apply integral_mono hi'.abs ((hwi x j).mul_const _)
        intro g
        change |weight (x + A g) j * S0 (x + A g) j v| ≤ weight (x + A g) j * ((3 / ell) * ‖v‖)
        rw [abs_mul, abs_of_pos (hw _ _).1]
        exact mul_le_mul_of_nonneg_left (hSbound _ v j) (hw _ _).1.le
      _ = _ := integral_mul_const _ _
  have hMScore (x v : Fin m → ℝ) (j : Fin m) : MD x j v = M x j * S x j v := by
    simp only [S, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [(hMpos x j).ne']
  have hScoreb (x v : Fin m → ℝ) (j : Fin m) : |S x j v| ≤ (3 / ell) * ‖v‖ := by
    have hb := hMDb x v j
    rw [hMScore, abs_mul, abs_of_pos (hMpos x j)] at hb
    exact le_of_not_gt fun hn => (not_lt_of_ge hb) (mul_lt_mul_of_pos_left hn (hMpos x j))
  have hrow (x : Fin m → ℝ) (j : Fin m) : (∑ k, |((P x)⁻¹ * H x) j k|) ≤ 3 / ell := by
    simp only [hPInv, Matrix.diagonal_mul, hHrow]
    change (∑ k, |S x j (e k)|) ≤ _
    let v : Fin m → ℝ := fun k => if 0 ≤ S x j (e k) then 1 else -1
    have hv1 : ‖v‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
      intro k
      unfold v
      split <;> simp
    have he : S x j v = ∑ k, |S x j (e k)| := by
      rw [hCLM]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : 0 ≤ S x j (e k)
      · simp [v, hk, abs_of_nonneg hk]
      · simp [v, hk, abs_of_neg (lt_of_not_ge hk)]
    have hs := hScoreb x v j
    rw [he, abs_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)] at hs
    exact hs.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hv1 (by positivity : 0 ≤ 3 / ell))
  have hRatio (x z : Fin m → ℝ) (j : Fin m) :
      Real.exp (-(3 * ‖z‖ / ell)) ≤ M (x + z) j / M x j ∧
      M (x + z) j / M x j ≤ Real.exp (3 * ‖z‖ / ell) := by
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fun u => Real.log (M u j)) (s := Set.univ) (x := x) (y := x + z) (C := 3 / ell)
      (fun u _ => (hlogd u j).differentiableAt) (fun u _ => by
        rw [(hlogd u j).fderiv]
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro v
        simpa only [Real.norm_eq_abs] using hScoreb u v j)
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
    have he : |Real.log (M (x + z) j) - Real.log (M x j)| ≤ 3 * ‖z‖ / ell := by
      simpa only [Real.norm_eq_abs, add_sub_cancel_left, div_mul_eq_mul_div] using hh
    rcases abs_le.mp he with ⟨hl, hu⟩
    simpa only [Real.exp_sub, Real.exp_log (hMpos _ _)] using
      And.intro (Real.exp_le_exp.mpr hl) (Real.exp_le_exp.mpr hu)
  have hCcs (x v w : Fin m → ℝ) (j : Fin m) :
      |C x j v w| ≤ Real.sqrt (C x j v v * C x j w w) := by
    have hd (t : ℝ) : 0 ≤ C x j v v + 2 * t * C x j v w + t ^ 2 * C x j w w := by
      have h := ((hC j).1 x (v + t • w)).1
      have he : C x j (v + t • w) (v + t • w) =
          C x j v v + 2 * t * C x j v w + t ^ 2 * C x j w w := by
        simp only [hCSD, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply, smul_eq_mul]
        have hs := hCsymm x v w j
        rw [hCSD, hCSD] at hs
        have hs' : SD x j v w = SD x j w v := by
          exact mul_left_cancel₀ (neg_ne_zero.mpr (hMpos x j).ne') hs
        rw [hs']
        ring
      rwa [he] at h
    have hv0 := ((hC j).1 x v).1
    have hw0 := ((hC j).1 x w).1
    apply (Real.le_sqrt (abs_nonneg _) (mul_nonneg hv0 hw0)).2
    rw [sq_abs]
    by_cases hwz : C x j w w = 0
    · by_cases hbz : C x j v w = 0
      · simp [hwz, hbz]
      · have ht := hd (-(C x j v v + 1) / (2 * C x j v w))
        rw [hwz, mul_zero, add_zero] at ht
        have he : 2 * (-(C x j v v + 1) / (2 * C x j v w)) * C x j v w = -(C x j v v + 1) := by
          field_simp [hbz]
        rw [he] at ht
        linarith
    · have ht := hd (-C x j v w / C x j w w)
      have he : (C x j v v + 2 * (-C x j v w / C x j w w) * C x j v w +
          (-C x j v w / C x j w w) ^ 2 * C x j w w) * C x j w w =
          C x j v v * C x j w w - C x j v w ^ 2 := by
        field_simp [hwz]
        <;> ring
      linarith [mul_nonneg ht hw0]
  have hMomentnn (u v : Fin m → ℝ) : 0 ≤ moment u v :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hpi u k).le (sq_nonneg _)
  have hMomentnorm (u v : Fin m → ℝ) : moment u v ≤ ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ k, piFace u k * ‖v‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        apply mul_le_mul_of_nonneg_left _ (hpi u k).le
        rw [← sq_abs (v k)]
        exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2 (hv v k)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (by linarith [hsum u, (hF u).1])
  have hBsq (u v : Fin m → ℝ) : (B u v) ^ 2 ≤ moment u v := by
    let a (k : Fin m) := Real.sqrt (piFace u k)
    let b (k : Fin m) := a k * v k
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have ha : (∑ k, a k ^ 2) = ∑ k, piFace u k := by
      exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hpi u k).le
    have hb : (∑ k, b k ^ 2) = moment u v := by
      exact Finset.sum_congr rfl fun k _ => by simp only [b, a, mul_pow, Real.sq_sqrt (hpi u k).le]
    have hab : (∑ k, a k * b k) = B u v := by
      rw [hB]
      apply Finset.sum_congr rfl
      intro k _
      change a k * (a k * v k) = _
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hpi u k).le]
    rw [ha, hb, hab] at h
    exact h.trans (mul_le_of_le_one_left (hMomentnn u v) (by linarith [hsum u, (hF u).1]))
  have hMomentInt (x v : Fin m → ℝ) (j : Fin m) :
      Integrable (fun g => weight (x + A g) j * moment (x + A g) v) gamma := by
    have hc : Continuous (fun g => weight (x + A g) j * moment (x + A g) v) :=
      ((hwcd j).continuous.mul (hmomentc v)).comp (continuous_const.add A.continuous)
    apply Integrable.of_bound hc.aestronglyMeasurable (ell⁻¹ * ‖v‖ ^ 2)
    exact Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw _ _).1.le (hMomentnn _ _))]
      exact mul_le_mul (hw _ _).2 (hMomentnorm _ _) (hMomentnn _ _) (inv_nonneg.mpr hell.le)
  have hCnorm (x v : Fin m → ℝ) (j : Fin m) : C x j v v ≤ (2 / ell ^ 2) * (M x j * ‖v‖ ^ 2) := by
    apply ((hC j).1 x v).2.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show M x j * ‖v‖ ^ 2 = ∫ g, weight (x + A g) j * ‖v‖ ^ 2 ∂gamma from (integral_mul_const _ _).symm]
    apply integral_mono (hMomentInt x v j) ((hwi x j).mul_const _)
    intro g
    exact mul_le_mul_of_nonneg_left (hMomentnorm _ _) (hw _ _).1.le
  let AV (x v : Fin m → ℝ) (j : Fin m) := ∫ g, weight (x + A g) j * moment (x + A g) v ∂gamma
  have hIsFace (x v : Fin m → ℝ) (j : Fin m) :
      M x j * (S x j v) ^ 2 ≤ (2 / ell ^ 2) * (M x j * (v j) ^ 2 + 4 * AV x v j) := by
    let s := S x j v
    let u (g : EuclideanSpace ℝ (Fin r)) := x + A g
    have hSsq (g : EuclideanSpace ℝ (Fin r)) : (S0 (u g) j v) ^ 2 ≤
        (2 / ell ^ 2) * ((v j) ^ 2 + 4 * moment (u g) v) := by
      rw [hS0, ← hB, div_pow]
      apply (div_le_iff₀ (sq_pos_of_pos hell)).2
      have he : (2 / ell ^ 2) * (v j ^ 2 + 4 * moment (u g) v) * ell ^ 2 =
          2 * (v j ^ 2 + 4 * moment (u g) v) := by field_simp
      rw [he]
      nlinarith only [hBsq (u g) v, sq_nonneg (v j + 2 * B (u g) v)]
    have h1 : Integrable (fun g => weight (u g) j * S0 (u g) j v) gamma := by
      have hi := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hMDint x j)
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply, D,
        ContinuousLinearMap.smul_apply, smul_eq_mul] using hi
    have h2 := (hwi x j).mul_const (s ^ 2 + (2 / ell ^ 2) * (v j) ^ 2)
    have h3 := (hMomentInt x v j).const_mul ((2 / ell ^ 2) * 4)
    have hh := integral_mono (h1.const_mul (2 * s)) (h2.add h3) (fun g => by
      change (2 * s) * (weight (u g) j * S0 (u g) j v) ≤
        weight (u g) j * (s ^ 2 + (2 / ell ^ 2) * (v j) ^ 2) +
          ((2 / ell ^ 2) * 4) * (weight (u g) j * moment (u g) v)
      have he : 2 * s * S0 (u g) j v ≤ s ^ 2 + (2 / ell ^ 2) * ((v j) ^ 2 + 4 * moment (u g) v) := by
        nlinarith only [hSsq g, sq_nonneg (s - S0 (u g) j v)]
      have hg := mul_le_mul_of_nonneg_left he (hw (u g) j).1.le
      linarith only [show _ from hg])
    simp only [Pi.add_apply] at hh
    rw [integral_add h2 h3, integral_const_mul, integral_mul_const, integral_const_mul] at hh
    change (2 * s) * (∫ g, weight (x + A g) j * S0 (x + A g) j v ∂gamma) ≤
      M x j * (s ^ 2 + (2 / ell ^ 2) * v j ^ 2) + (2 / ell ^ 2 * 4) * AV x v j at hh
    rw [← hMDapply, hMScore] at hh
    change M x j * s ^ 2 ≤ _
    linarith only [hh]
  have hAVsum (x v : Fin m → ℝ) : (∑ j, AV x v j) ≤ quad (P x) v := by
    rw [hPq]
    change (∑ j, ∫ g, weight (x + A g) j * moment (x + A g) v ∂gamma) ≤ _
    rw [← integral_finset_sum Finset.univ (fun j _ => hMomentInt x v j)]
    have he : (∑ j, M x j * (v j)^2) = ∫ g, ∑ j, weight (x + A g) j * (v j)^2 ∂gamma := by
      rw [integral_finset_sum Finset.univ (fun j _ => (hwi x j).mul_const _)]
      exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm
    rw [he]
    apply integral_mono (integrable_finset_sum _ (fun j _ => hMomentInt x v j))
      (integrable_finset_sum _ (fun j _ => (hwi x j).mul_const _))
    intro g
    let u := x + A g
    change (∑ j, weight u j * moment u v) ≤ ∑ j, weight u j * v j ^ 2
    simp only [moment, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro k _
    simp only [← Finset.sum_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [Finset.sum_mul]
    change (∑ j, (F u * piFace u j / ell) * piFace u k) ≤ F u * piFace u k / ell
    have he : (∑ j, (F u * piFace u j / ell) * piFace u k) =
        (F u * piFace u k / ell) * ∑ j, piFace u j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [he]
    exact mul_le_of_le_one_right (hw u k).1.le (by linarith [hsum u, (hF u).1])
  intro x
  refine ⟨?_, hrow x, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨?_, hpM x j ▸ hMpos x j⟩
    exact hpM x j
  · intro v
    rw [hIs, hKIC]
    refine ⟨hIsnn x v, le_add_of_nonneg_right (hCrnn x v), ?_⟩
    have hi : Is x v ≤ (2 / ell ^ 2) * (quad (P x) v + 4 * ∑ j, AV x v j) := by
      rw [hPq]
      simpa only [Finset.mul_sum, Finset.sum_add_distrib, mul_add] using
        (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hIsFace x v j)
    have hc : Cr x v ≤ (2 / ell ^ 2) * ∑ j, AV x v j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => ((hC j).1 x v).2
    have ha := mul_le_mul_of_nonneg_left (hAVsum x v) (show 0 ≤ 2 / ell ^ (2 : ℕ) by positivity)
    linear_combination hi + hc + 5 * ha
  · intro v w
    rw [hKIC, hKIC]
    let a (v : Fin m → ℝ) (j : Fin m) := Real.sqrt (M x j) * |S x j v|
    let b (v : Fin m → ℝ) (j : Fin m) := Real.sqrt (C x j v v)
    have ha (v : Fin m → ℝ) : (∑ j, a v j ^ 2) = Is x v := by
      apply Finset.sum_congr rfl
      intro j _
      simp [a, mul_pow, Real.sq_sqrt (hMpos x j).le, sq_abs]
    have hb (v : Fin m → ℝ) : (∑ j, b v j ^ 2) = Cr x v := by
      apply Finset.sum_congr rfl
      intro j _
      exact Real.sq_sqrt ((hC j).1 x v).1
    calc
      _ ≤ ∑ j, (a v j * a w j + b v j * b w j) := by
        apply Finset.sum_le_sum
        intro j _
        rw [hp2]
        change |MDD x j v w| ≤ _
        rw [show MDD x j v w = M x j * (S x j v * S x j w) - C x j v w by linarith [hCeq x v w j]]
        have hc := hCcs x v w j
        rw [Real.sqrt_mul ((hC j).1 x v).1] at hc
        have he : |M x j * (S x j v * S x j w)| = a v j * a w j := by
          simp only [a, abs_mul, abs_of_pos (hMpos x j)]
          have hs := Real.sq_sqrt (hMpos x j).le
          linear_combination -( |S x j v| * |S x j w|) * hs
        exact (abs_sub _ _).trans (by rw [he]; exact add_le_add_right hc _)
      _ ≤ Real.sqrt (Is x v) * Real.sqrt (Is x w) + Real.sqrt (Cr x v) * Real.sqrt (Cr x w) := by
        rw [Finset.sum_add_distrib]
        apply add_le_add
        · simpa only [ha] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (a v) (a w)
        · simpa only [hb] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (b v) (b w)
      _ ≤ _ := by
        have hl := add_nonneg (mul_nonneg (Real.sqrt_nonneg (Is x v)) (Real.sqrt_nonneg (Is x w)))
          (mul_nonneg (Real.sqrt_nonneg (Cr x v)) (Real.sqrt_nonneg (Cr x w)))
        have hr' := mul_nonneg (add_nonneg (hIsnn x v) (hCrnn x v)) (add_nonneg (hIsnn x w) (hCrnn x w))
        apply (Real.le_sqrt hl hr').mpr
        have h := sq_nonneg (Real.sqrt (Is x v) * Real.sqrt (Cr x w) - Real.sqrt (Cr x v) * Real.sqrt (Is x w))
        rw [show (Real.sqrt (Is x v) * Real.sqrt (Is x w) + Real.sqrt (Cr x v) * Real.sqrt (Cr x w)) ^ 2 =
          (Real.sqrt (Is x v) ^ 2 + Real.sqrt (Cr x v) ^ 2) * (Real.sqrt (Is x w) ^ 2 + Real.sqrt (Cr x w) ^ 2) -
            (Real.sqrt (Is x v) * Real.sqrt (Cr x w) - Real.sqrt (Cr x v) * Real.sqrt (Is x w)) ^ 2 by ring]
        simp only [Real.sq_sqrt (hIsnn x v), Real.sq_sqrt (hIsnn x w), Real.sq_sqrt (hCrnn x v), Real.sq_sqrt (hCrnn x w)]
        linarith
  · intro z hz v
    have hSmall (d : Fin m → ℝ) (hd : ‖d‖ ≤ ell / 10000) (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ 5) :
        Real.exp (c * ‖d‖ / ell) ≤ 101 / 100 := by
      have ha : c * ‖d‖ / ell ≤ (1 : ℝ) / 1000 := by
        apply (div_le_iff₀ hell).2
        have hcd := mul_le_mul hc' hd (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)
        linarith only [hcd, hell]
      calc
        _ ≤ Real.exp (1 / 1000) := Real.exp_le_exp.mpr ha
        _ ≤ 1 / (1 - (1 : ℝ) / 1000) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
        _ ≤ _ := by norm_num
    have hMC (d : Fin m → ℝ) (hd : ‖d‖ ≤ ell / 10000) (j : Fin m) :
        M (x + d) j ≤ (101 / 100) * M x j ∧ M x j ≤ (101 / 100) * M (x + d) j := by
      constructor
      · apply (div_le_iff₀ (hMpos x j)).1
        exact (hRatio x d j).2.trans (hSmall d hd 3 (by norm_num) (by norm_num))
      · apply (div_le_iff₀ (hMpos (x + d) j)).1
        have hh := (hRatio (x + d) (-d) j).2
        rw [add_neg_cancel_right, norm_neg] at hh
        exact hh.trans (hSmall d hd 3 (by norm_num) (by norm_num))
    have hCC (d : Fin m → ℝ) (hd : ‖d‖ ≤ ell / 10000) (j : Fin m) :
        C (x + d) j v v ≤ (101 / 100) * C x j v v ∧ C x j v v ≤ (101 / 100) * C (x + d) j v v := by
      constructor
      · exact ((hC j).2 x d v).trans (mul_le_mul_of_nonneg_right (hSmall d hd 5 (by norm_num) le_rfl) ((hC j).1 x v).1)
      · have hh := (hC j).2 (x + d) (-d) v
        rw [add_neg_cancel_right, norm_neg] at hh
        exact hh.trans (mul_le_mul_of_nonneg_right (hSmall d hd 5 (by norm_num) le_rfl) ((hC j).1 (x + d) v).1)
    have hCdiff (j : Fin m) : |C (x + z) j v v - C x j v v| ≤ C x j v v / 8 := by
      obtain ⟨ha, hb⟩ := hCC z hz j
      exact abs_le.mpr ⟨by linarith only [hb, ((hC j).1 x v).1], by linarith only [ha, ((hC j).1 x v).1]⟩
    have hCrdiff : |Cr (x + z) v - Cr x v| ≤ Cr x v / 8 := by
      simp only [Cr, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j, |C (x + z) j v v - C x j v v| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, C x j v v / 8 := Finset.sum_le_sum fun j _ => hCdiff j
        _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul]
    have hScoreDiff (j : Fin m) : M x j * (S (x + z) j v - S x j v) ^ 2 ≤ C x j v v / 1000000 := by
      let k := Real.sqrt (C x j v v / M x j) / 1000
      have hk : 0 ≤ k := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
      have hksq : k ^ 2 = (C x j v v / M x j) / 1000000 := by
        rw [show k = Real.sqrt (C x j v v / M x j) / 1000 from rfl, div_pow,
          Real.sq_sqrt (div_nonneg ((hC j).1 x v).1 (hMpos x j).le)]
        norm_num
      let y (t : ℝ) := x + t • z
      let f (t : ℝ) := S (y t) j v
      have hfd (t : ℝ) : HasDerivAt f (SD (y t) j z v) t := by
        have hl := ((hasDerivAt_id t).smul_const z).const_add x
        have hh := (hSd (y t) j).comp_hasDerivAt t hl
        simpa only [one_smul, ContinuousLinearMap.apply_apply] using
          (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t hh
      have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : ‖deriv f t‖ ≤ k := by
        rw [(hfd t).deriv, Real.norm_eq_abs]
        apply (sq_le_sq₀ (abs_nonneg _) hk).1
        rw [sq_abs, hksq]
        have ht' : ‖t • z‖ ≤ ell / 10000 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
        have hm := (hMC (t • z) ht' j).2
        have hc := (hCC (t • z) ht' j).1
        change M x j ≤ (101 / 100) * M (y t) j at hm
        change C (y t) j v v ≤ (101 / 100) * C x j v v at hc
        have hc0 := ((hC j).1 (y t) v).1
        have hx0 := ((hC j).1 x v).1
        have hb : C (y t) j v v * M x j ≤ 2 * C x j v v * M (y t) j := by
          calc
            _ ≤ ((101 / 100) * C x j v v) * ((101 / 100) * M (y t) j) :=
              mul_le_mul hc hm (hMpos x j).le (mul_nonneg (by norm_num) hx0)
            _ ≤ _ := by nlinarith only [mul_nonneg hx0 (hMpos (y t) j).le]
        have hn : C (y t) j z z ≤ M (y t) j / 50000000 := by
          have hzsq := (sq_le_sq₀ (norm_nonneg z) (div_nonneg hell.le (by norm_num))).2 hz
          calc
            _ ≤ (2 / ell ^ 2) * (M (y t) j * ‖z‖ ^ 2) := hCnorm (y t) z j
            _ ≤ (2 / ell ^ 2) * (M (y t) j * (ell / 10000) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzsq (hMpos (y t) j).le) (by positivity)
            _ = _ := by field_simp; ring
        have hcs := (Real.le_sqrt (abs_nonneg _) (mul_nonneg ((hC j).1 (y t) z).1 hc0)).1 (hCcs (y t) z v j)
        rw [sq_abs, hCSD] at hcs
        have hprod := mul_le_mul_of_nonneg_right hn hc0
        have hprod' : (M (y t) j * SD (y t) j z v) ^ 2 ≤
            (M (y t) j / 50000000) * C (y t) j v v := by
          calc
            _ = (-M (y t) j * SD (y t) j z v) ^ 2 := by ring
            _ ≤ _ := hcs.trans hprod
        have he : (SD (y t) j z v) ^ 2 * M (y t) j ≤ C (y t) j v v / 50000000 := by
          apply le_of_not_gt
          intro hbad
          have hh := mul_lt_mul_of_pos_left hbad (hMpos (y t) j)
          nlinarith only [hh, hprod']
        rw [div_right_comm]
        apply (le_div_iff₀ (hMpos x j)).mpr
        have hf' : (SD (y t) j z v) ^ 2 * M x j ≤ 2 * C x j v v / 50000000 := by
          apply le_of_not_gt
          intro hbad
          have hh := mul_lt_mul_of_pos_right hbad (hMpos (y t) j)
          have h1 := mul_le_mul_of_nonneg_right he (hMpos x j).le
          nlinarith only [hh, h1, hb]
        nlinarith only [hf', hx0]
      have hh := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
        (f := f) (C := k) (fun t _ => (hfd t).differentiableAt) hbound
        (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
      have hh' : |S (x + z) j v - S x j v| ≤ k := by
        simpa only [f, y, one_smul, zero_smul, add_zero, sub_zero, norm_one, mul_one, Real.norm_eq_abs] using hh
      have hs := (sq_le_sq₀ (abs_nonneg _) hk).2 hh'
      rw [sq_abs, hksq] at hs
      calc
        _ ≤ M x j * (C x j v v / M x j / 1000000) := mul_le_mul_of_nonneg_left hs (hMpos x j).le
        _ = _ := by field_simp [(hMpos x j).ne']
    have hIdiffFace (j : Fin m) : |M (x + z) j * (S (x + z) j v) ^ 2 - M x j * (S x j v) ^ 2| ≤
        (M x j * (S x j v) ^ 2 + C x j v v) / 8 := by
      let a := S x j v
      let d := S (x + z) j v - a
      let m₀ := M x j
      let m₁ := M (x + z) j
      let c := C x j v v
      have hm₀ : 0 ≤ m₀ := (hMpos x j).le
      have hm₁ : 0 ≤ m₁ := (hMpos (x + z) j).le
      have hc : 0 ≤ c := ((hC j).1 x v).1
      obtain ⟨hup, hlo⟩ := hMC z hz j
      change m₁ ≤ 101 / 100 * m₀ at hup
      change m₀ ≤ 101 / 100 * m₁ at hlo
      have hmd : |m₁ - m₀| ≤ m₀ / 100 := by
        apply abs_le.mpr
        constructor <;> linarith only [hup, hlo, hm₀]
      have hd : m₀ * d ^ 2 ≤ c / 1000000 := hScoreDiff j
      have hcross : |2 * a * d| ≤ a ^ 2 / 20 + 20 * d ^ 2 := by
        apply abs_le.mpr
        constructor <;> nlinarith only [sq_nonneg (a + 20 * d), sq_nonneg (a - 20 * d)]
      have hsd : |(a + d) ^ 2 - a ^ 2| ≤ a ^ 2 / 20 + 21 * d ^ 2 := by
        rw [show (a + d) ^ 2 - a ^ 2 = 2 * a * d + d ^ 2 by ring]
        exact (abs_add_le _ _).trans (by rw [abs_of_nonneg (sq_nonneg d)]; linarith only [hcross])
      have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
      have hd0 : 0 ≤ d ^ 2 := sq_nonneg d
      have hh : S (x + z) j v = a + d := by dsimp [d]; ring
      change |m₁ * (S (x + z) j v) ^ 2 - m₀ * a ^ 2| ≤ (m₀ * a ^ 2 + c) / 8
      rw [hh, show m₁ * (a + d) ^ 2 - m₀ * a ^ 2 =
        (m₁ - m₀) * a ^ 2 + m₁ * ((a + d) ^ 2 - a ^ 2) by ring]
      calc
        _ ≤ |(m₁ - m₀) * a ^ 2| + |m₁ * ((a + d) ^ 2 - a ^ 2)| := abs_add_le _ _
        _ ≤ (m₀ / 100) * a ^ 2 + (101 / 100 * m₀) * (a ^ 2 / 20 + 21 * d ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hm₁]
          exact add_le_add (mul_le_mul_of_nonneg_right hmd ha0)
            (mul_le_mul hup hsd (abs_nonneg _) (mul_nonneg (by norm_num) hm₀))
        _ ≤ _ := by nlinarith only [hd, hc, mul_nonneg hm₀ ha0]
    have hIdiff : |Is (x + z) v - Is x v| ≤ (Is x v + Cr x v) / 8 := by
      simp only [Is, Cr, ← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ j, |M (x + z) j * (S (x + z) j v) ^ 2 - M x j * (S x j v) ^ 2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, (M x j * (S x j v) ^ 2 + C x j v v) / 8 := Finset.sum_le_sum fun j _ => hIdiffFace j
        _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
    rw [hKIC, hKIC, hQuadSub, hQ2IC, hQ2IC]
    obtain ⟨hil, hiu⟩ := abs_le.mp hIdiff
    obtain ⟨hcl, hcu⟩ := abs_le.mp hCrdiff
    have hi0 := hIsnn x v
    have hc0 := hCrnn x v
    refine ⟨by linarith only [hiu, hcu, hi0, hc0], abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith only [hil, hcu, hi0]
    · linarith only [hiu, hcl, hi0]
  · intro z j
    simpa only [hpM] using hRatio x z j
  /- @proof-region region.target-node.session.33883e7348a33d2f end -/

end Statlib.Imported

