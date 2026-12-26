import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3458732376_f8dd6507_46b94c4d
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
theorem logistic_face_weighted_log_hessian_9fcc8b9d : ∀ (m r : ℕ) (hm : 1 ≤ m) (hr : 1 ≤ r) (ell : ℝ) (hell : 0 < ell)
    (T : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin m → ℝ)) (j : Fin m),
    let gamma : Measure (EuclideanSpace ℝ (Fin r)) :=
      Measure.map (MeasurableEquiv.toLp 2 (Fin r → ℝ))
        (Measure.pi (fun _ : Fin r => gaussianReal 0 1))
    let F (u : Fin m → ℝ) : ℝ := (1 + ∑ k : Fin m, Real.exp (u k / ell))⁻¹
    let pi (u : Fin m → ℝ) (k : Fin m) : ℝ := F u * Real.exp (u k / ell)
    let w (u : Fin m → ℝ) : ℝ := F u * pi u j / ell
    let M (x : Fin m → ℝ) : ℝ := ∫ y, w (x + T y) ∂gamma
    let B (u v b : Fin m → ℝ) : ℝ :=
      (2 / ell ^ (2 : ℕ)) * ((∑ k : Fin m, pi u k * v k * b k) -
        (∑ k : Fin m, pi u k * v k) * (∑ k : Fin m, pi u k * b k))
    let psi (u v : Fin m → ℝ) : ℝ :=
      (v j - 2 * (∑ k : Fin m, pi u k * v k)) / ell
    let C (x v : Fin m → ℝ) : ℝ :=
      -(M x) * iteratedFDeriv ℝ 2 (fun a => Real.log (M a)) x ![v, v]
    (∀ x : Fin m → ℝ, 0 < M x) →
    ContDiff ℝ 2 M →
    (∀ x v : Fin m → ℝ,
      fderiv ℝ M x v = ∫ y, w (x + T y) * psi (x + T y) v ∂gamma) →
    (∀ x v : Fin m → ℝ,
      iteratedFDeriv ℝ 2 M x ![v, v] =
        ∫ y, w (x + T y) * (psi (x + T y) v ^ (2 : ℕ) - B (x + T y) v v) ∂gamma) →
    (∀ x v : Fin m → ℝ, 0 ≤ C x v ∧
      C x v ≤ (2 / ell ^ (2 : ℕ)) *
        (∫ y, w (x + T y) * (∑ k : Fin m, pi (x + T y) k * v k ^ (2 : ℕ)) ∂gamma)) ∧
    (∀ x z v : Fin m → ℝ, C (x + z) v ≤ Real.exp (5 * ‖z‖ / ell) * C x v) := by
  /- @proof-region region.target-node.session.af3733152aba7ea7 begin -/
  intro m r hm hr ell hell T j gamma F pi w M B psi C hM hMd hM₁ hM₂
  have hFpos (u : Fin m → ℝ) : 0 < F u := by
    dsimp [F]
    positivity
  have hpi0 (u : Fin m → ℝ) (k : Fin m) : 0 ≤ pi u k :=
    mul_nonneg (hFpos u).le (Real.exp_pos _).le
  have hmass (u : Fin m → ℝ) : F u + (∑ k : Fin m, pi u k) = 1 := by
    change F u + (∑ k : Fin m, F u * Real.exp (u k / ell)) = 1
    rw [← Finset.mul_sum, ← mul_one (F u)]
    simp only [mul_one]
    calc
      F u + F u * (∑ k : Fin m, Real.exp (u k / ell)) =
          F u * (1 + ∑ k : Fin m, Real.exp (u k / ell)) := by rw [mul_add, mul_one]
      _ = 1 := ?_ 
    change (1 + ∑ k : Fin m, Real.exp (u k / ell))⁻¹ * _ = 1
    apply inv_mul_cancel₀
    positivity
  have hw0 (u : Fin m → ℝ) : 0 ≤ w u :=
    div_nonneg (mul_nonneg (hFpos u).le (hpi0 u j)) hell.le
  let Q (u a : Fin m → ℝ) (t : ℝ) : ℝ :=
    F u * t ^ 2 + ∑ k : Fin m, pi u k * (a k - t) ^ 2
  let mean (u a : Fin m → ℝ) : ℝ := ∑ k : Fin m, pi u k * a k
  have hQ0 (u a : Fin m → ℝ) (t : ℝ) : 0 ≤ Q u a t :=
    add_nonneg (mul_nonneg (hFpos u).le (sq_nonneg _))
      (Finset.sum_nonneg fun k _ => mul_nonneg (hpi0 u k) (sq_nonneg _))
  have hQeq (u a : Fin m → ℝ) (t : ℝ) :
      Q u a t = (∑ k : Fin m, pi u k * (a k)^2) - mean u a ^ 2 + (t - mean u a)^2 := by
    have he (k : Fin m) : pi u k * (a k - t)^2 =
        pi u k * (a k)^2 - (2*t)*(pi u k * a k) + t^2 * pi u k := by ring
    have hh := congrArg (fun s : ℝ => t ^ 2 * s) (hmass u)
    dsimp [Q, mean]
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp at hh
    linear_combination hh
  have hBmin (u a : Fin m → ℝ) : B u a a = (2 / ell ^ 2) * Q u a (mean u a) := by
    rw [hQeq, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    dsimp [B, mean]
    simp only [pow_two, mul_assoc]
  have hB0 (u a : Fin m → ℝ) : 0 ≤ B u a a := by
    rw [hBmin]
    exact mul_nonneg (by positivity) (hQ0 _ _ _)
  have hBbound (u a : Fin m → ℝ) (t : ℝ) : B u a a ≤ (2 / ell ^ 2) * Q u a t := by
    rw [hBmin, hQeq u a (mean u a), hQeq u a t]
    simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  have hBupper (u a : Fin m → ℝ) : B u a a ≤
      (2 / ell ^ 2) * ∑ k : Fin m, pi u k * (a k)^2 := by
    simpa [Q] using hBbound u a 0
  let S (z : Fin m → ℝ) := ‖z‖ / ell
  have hS0 (z) : 0 ≤ S z := div_nonneg (norm_nonneg _) hell.le
  have hExp (u z : Fin m → ℝ) (k : Fin m) :
      Real.exp (-S z) * Real.exp (u k / ell) ≤ Real.exp ((u + z) k / ell) ∧
      Real.exp ((u + z) k / ell) ≤ Real.exp (S z) * Real.exp (u k / ell) := by
    have hk := norm_le_pi_norm z k
    rw [Real.norm_eq_abs] at hk
    obtain ⟨hl, hu⟩ := abs_le.mp hk
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, Real.exp_le_exp]
    change - (‖z‖ / ell) + u k / ell ≤ (u k + z k) / ell ∧
      (u k + z k) / ell ≤ ‖z‖ / ell + u k / ell
    rw [← neg_div, ← add_div, ← add_div]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hell.le,
      div_le_div_of_nonneg_right (by linarith) hell.le⟩
  have hFshift (u z : Fin m → ℝ) : F (u + z) ≤ Real.exp (S z) * F u := by
    let D (a : Fin m → ℝ) := 1 + ∑ k : Fin m, Real.exp (a k / ell)
    have hD (a : Fin m → ℝ) : 0 < D a := by dsimp [D]; positivity
    have h := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin m))) => (hExp u z k).1)
    rw [← Finset.mul_sum] at h
    have hb : Real.exp (-S z) * D u ≤ D (u + z) := by
      dsimp [D]
      rw [mul_add, mul_one]
      exact add_le_add (by rw [← Real.exp_zero, Real.exp_le_exp]; linarith [hS0 z]) h
    have hi := (inv_le_inv₀ (hD (u+z)) (mul_pos (Real.exp_pos _) (hD u))).2 hb
    rw [mul_inv, ← Real.exp_neg, neg_neg] at hi
    exact hi
  have hPshift (u z : Fin m → ℝ) (k : Fin m) : pi (u + z) k ≤ Real.exp (2 * S z) * pi u k := by
    change F (u + z) * Real.exp ((u+z) k / ell) ≤ Real.exp (2 * S z) * (F u * Real.exp (u k / ell))
    calc
      _ ≤ (Real.exp (S z) * F u) * (Real.exp (S z) * Real.exp (u k / ell)) :=
        mul_le_mul (hFshift u z) (hExp u z k).2 (Real.exp_nonneg _) (by positivity)
      _ = _ := by rw [two_mul, Real.exp_add]; ring
  have hwshift (u z : Fin m → ℝ) : w (u + z) ≤ Real.exp (3 * S z) * w u := by
    change F (u+z) * pi (u+z) j / ell ≤ Real.exp (3*S z) * (F u * pi u j / ell)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hell.le
    calc
      F (u+z) * pi (u+z) j ≤ (Real.exp (S z) * F u) * (Real.exp (2*S z) * pi u j) :=
        mul_le_mul (hFshift u z) (hPshift u z j) (hpi0 _ _) (by positivity)
      _ = Real.exp (3 * S z) * (F u * pi u j) := by
        rw [show 3 * S z = S z + 2 * S z by ring, Real.exp_add]; ring
  have hBshift (u z a : Fin m → ℝ) : B (u+z) a a ≤ Real.exp (2*S z) * B u a a := by
    have hFb : F (u+z) ≤ Real.exp (2*S z) * F u := by
      refine (hFshift u z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hFpos u).le)
      linarith [hS0 z]
    calc
      B (u+z) a a ≤ (2 / ell ^ 2) * Q (u+z) a (mean u a) := hBbound _ _ _
      _ ≤ (2 / ell ^ 2) * (Real.exp (2*S z) * Q u a (mean u a)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        dsimp only [Q]
        rw [mul_add, Finset.mul_sum]
        exact add_le_add (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hFb (sq_nonneg (mean u a)))
          (Finset.sum_le_sum fun k _ => by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hPshift u z k) (sq_nonneg (a k - mean u a)))
      _ = _ := by rw [hBmin u a]; ring
  have hpisum (u) : (∑ k : Fin m, pi u k) ≤ 1 := by linarith [hmass u, hFpos u]
  have hFle (u) : F u ≤ 1 := by
    have : 0 ≤ ∑ k : Fin m, pi u k := Finset.sum_nonneg fun k _ => hpi0 u k
    linarith [hmass u]
  have hPile (u) (k : Fin m) : pi u k ≤ 1 := by
    refine le_trans ?_ (hpisum u)
    apply Finset.single_le_sum (f := fun l => pi u l) (fun l _ => hpi0 u l) (Finset.mem_univ k)
  have hwpos (u) : 0 < w u :=
    div_pos (mul_pos (hFpos u) (mul_pos (hFpos u) (Real.exp_pos _))) hell
  have hwle (u) : w u ≤ ell⁻¹ := by
    change F u * pi u j / ell ≤ ell⁻¹
    rw [← one_div]
    exact div_le_div_of_nonneg_right (mul_le_one₀ (hFle u) (hpi0 u j) (hPile u j)) hell.le
  have hmeanBound (u v) : |mean u v| ≤ ‖v‖ := calc
    |mean u v| ≤ ∑ k : Fin m, |pi u k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin m, pi u k * ‖v‖ := Finset.sum_le_sum fun k _ => by
      rw [abs_mul, abs_of_nonneg (hpi0 u k), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (hpi0 u k)
    _ ≤ ‖v‖ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hpisum u)
  have hpsiBound (u v) : |psi u v| ≤ (|v j| + 2 * ‖v‖) / ell := by
    change |(v j - 2 * mean u v) / ell| ≤ _
    rw [abs_div, abs_of_pos hell]
    refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) hell.le
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hmeanBound u v]
  have hDiagBound (u v : Fin m → ℝ) : (∑ k : Fin m, pi u k * (v k)^2) ≤ ‖v‖^2 := calc
    _ ≤ ∑ k : Fin m, pi u k * ‖v‖^2 := Finset.sum_le_sum fun k _ => by
      have hk := norm_le_pi_norm v k
      rw [Real.norm_eq_abs] at hk
      refine mul_le_mul_of_nonneg_left ?_ (hpi0 u k)
      nlinarith [abs_nonneg (v k), sq_abs (v k), mul_nonneg (sub_nonneg.mpr hk) (add_nonneg (abs_nonneg (v k)) (norm_nonneg v))]
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_of_le_one_left (sq_nonneg _) (hpisum u)
  have hBBound (u v) : |B u v v| ≤ (2 / ell ^ 2) * ‖v‖^2 := by
    rw [abs_of_nonneg (hB0 u v)]
    exact (hBupper u v).trans (mul_le_mul_of_nonneg_left (hDiagBound u v) (by positivity))
  let D (u : Fin m → ℝ) := 1 + ∑ k : Fin m, Real.exp (u k / ell)
  have hDpos (u) : 0 < D u := by dsimp [D]; positivity
  have hDdiff : ContDiff ℝ ⊤ D := by dsimp [D]; fun_prop
  have hFdiff : ContDiff ℝ ⊤ F := by
    change ContDiff ℝ ⊤ (fun u => (D u)⁻¹)
    exact hDdiff.inv (fun u => (hDpos u).ne')
  have hPidiff (k) : ContDiff ℝ ⊤ (fun u => pi u k) := by dsimp [pi]; fun_prop
  have hwdiff : ContDiff ℝ ⊤ w := by
    have hj := hPidiff j
    dsimp [w]
    fun_prop
  have hpsidiff (v) : ContDiff ℝ ⊤ (fun u => psi u v) := by dsimp [psi]; fun_prop
  have hBdiff (v a) : ContDiff ℝ ⊤ (fun u => B u v a) := by dsimp [B]; fun_prop
  have hSecond {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (g : X → ℝ) (hg : ContDiff ℝ 2 g) (u a b : X) :
      iteratedFDeriv ℝ 2 g u ![a,b] = fderiv ℝ (fun x => fderiv ℝ g x b) u a := by
    have hd := (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) u
    have hh := ((ContinuousLinearMap.apply ℝ ℝ) b).hasFDerivAt.comp u hd.hasFDerivAt
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show fderiv ℝ (fun x => fderiv ℝ g x b) u =
      ((ContinuousLinearMap.apply ℝ ℝ) b).comp (fderiv ℝ (fderiv ℝ g) u) from hh.fderiv]
    rfl
  have hLogM (x v) : fderiv ℝ (fun u => Real.log (M u)) x v = (M x)⁻¹ * fderiv ℝ M x v := by
    have hd := (hMd.differentiable (by norm_num) x).hasFDerivAt.log (hM x).ne'
    rw [hd.fderiv, ContinuousLinearMap.smul_apply]
    rfl
  have hCformula (x v) : C x v = (fderiv ℝ M x v)^2 / M x -
      iteratedFDeriv ℝ 2 M x ![v,v] := by
    have hLd := hMd.log (fun u => (hM u).ne')
    change -M x * iteratedFDeriv ℝ 2 (fun u => Real.log (M u)) x _ = _
    rw [hSecond _ hLd, hSecond _ hMd]
    have hfun : (fun u => fderiv ℝ (fun u => Real.log (M u)) u v) =
        (fun u => (M u)⁻¹ * fderiv ℝ M u v) := funext fun u => hLogM u v
    rw [hfun]
    have h1 := (hasDerivAt_inv (hM x).ne').comp_hasFDerivAt x (hMd.differentiable (by norm_num) x).hasFDerivAt
    have h2 : DifferentiableAt ℝ (fun u => fderiv ℝ M u v) x :=
      ((hMd.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
        (show ContDiff ℝ 1 (fun u : Fin m → ℝ => (u,v)) by fun_prop)).differentiable (by norm_num) x
    have hh := h1.mul h2.hasFDerivAt
    rw [show fderiv ℝ (fun u => (M u)⁻¹ * fderiv ℝ M u v) x = _ from hh.fderiv]
    simp only [Function.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp [(hM x).ne']
    <;> ring
  let P (k : Fin m) : (Fin m → ℝ) →L[ℝ] ℝ := ell⁻¹ • ContinuousLinearMap.proj k
  have hP (k : Fin m) (a : Fin m → ℝ) : P k a = a k / ell := by
    simp only [P, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  let Ed (u : Fin m → ℝ) (k : Fin m) := Real.exp (u k / ell) • P k
  have hEd (u : Fin m → ℝ) (k : Fin m) :
      HasFDerivAt (fun a : Fin m → ℝ => Real.exp (a k / ell)) (Ed u k) u := by
    simpa only [hP, Ed] using (P k).hasFDerivAt.exp (x := u)
  let Dd (u : Fin m → ℝ) := ∑ k : Fin m, Ed u k
  have hDd (u : Fin m → ℝ) : HasFDerivAt D (Dd u) u := by
    have hs := (HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun k _ => hEd u k).const_add 1
    simpa only [Finset.sum_apply, D, Dd] using hs
  have hDdEval (u a : Fin m → ℝ) : F u * Dd u a = mean u a / ell := by
    simp only [Dd, Ed, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hP,
      mean, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, pi]
    apply Finset.sum_congr rfl
    intro k _
    ring
  let Fd (u : Fin m → ℝ) := -(D u ^ 2)⁻¹ • Dd u
  have hFd (u : Fin m → ℝ) : HasFDerivAt F (Fd u) u :=
    (hasDerivAt_inv (hDpos u).ne').comp_hasFDerivAt u (hDd u)
  have hFdEval (u a : Fin m → ℝ) : Fd u a = -F u * (mean u a / ell) := by
    simp only [Fd, ContinuousLinearMap.smul_apply, smul_eq_mul]
    rw [← hDdEval u a]
    change -(D u ^ 2)⁻¹ * Dd u a = - (D u)⁻¹ * ((D u)⁻¹ * Dd u a)
    field_simp [(hDpos u).ne']
  let Pid (u : Fin m → ℝ) (k : Fin m) := F u • Ed u k + Real.exp (u k / ell) • Fd u
  have hPid (u : Fin m → ℝ) (k : Fin m) : HasFDerivAt (fun a => pi a k) (Pid u k) u :=
    (hFd u).fun_mul (hEd u k)
  have hPidEval (u a : Fin m → ℝ) (k : Fin m) : Pid u k a = pi u k * ((a k - mean u a) / ell) := by
    simp only [Pid, Ed, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hP, hFdEval, pi]
    ring
  have hScore (u v a : Fin m → ℝ) : fderiv ℝ (fun u => psi u v) u a = -B u v a := by
    have hs := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin m))) fun k _ => (hPid u k).mul_const (v k)
    have hd := ((hasFDerivAt_const (v j) u).sub (hs.const_mul 2)).mul_const ell⁻¹
    have he : HasFDerivAt (fun u => psi u v)
        (ell⁻¹ • (0 - (2 : ℝ) • ∑ k : Fin m, v k • Pid u k)) u := by
      simpa only [psi, div_eq_mul_inv, Finset.sum_apply, Pi.sub_apply] using hd
    rw [he.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul, hPidEval]
    have hsum : (∑ k : Fin m, v k * (pi u k * ((a k - mean u a) / ell))) =
        ((∑ k : Fin m, pi u k * v k * a k) - mean u v * mean u a) / ell := by
      have he (k : Fin m) : v k * (pi u k * ((a k - mean u a) / ell)) =
          (pi u k * v k * a k - (pi u k * v k) * mean u a) * ell⁻¹ := by ring
      simp only [he, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rfl
    rw [hsum]
    change ell⁻¹ * (0 - 2 * (((∑ k : Fin m, pi u k * v k * a k) - mean u v * mean u a) / ell)) = _
    dsimp only [B, mean]
    ring
  have hLogW (u a : Fin m → ℝ) : fderiv ℝ (fun u => Real.log (w u)) u a = psi u a := by
    have hform : (fun u => Real.log (w u)) =
        (fun u => (Real.log (D u) * (-2) + P j u) - Real.log ell) := by
      funext x
      have hpi : 0 < pi x j := mul_pos (hFpos x) (Real.exp_pos _)
      change Real.log (F x * pi x j / ell) = _
      rw [Real.log_div (mul_pos (hFpos x) hpi).ne' hell.ne', Real.log_mul (hFpos x).ne' hpi.ne']
      change Real.log (F x) + Real.log (F x * Real.exp (x j / ell)) - Real.log ell = _
      rw [Real.log_mul (hFpos x).ne' (Real.exp_pos _).ne', Real.log_exp, hP]
      change Real.log ((D x)⁻¹) + (Real.log ((D x)⁻¹) + x j / ell) - Real.log ell = _
      rw [Real.log_inv]
      ring
    rw [hform]
    have h := ((((hDd u).log (hDpos u).ne').mul_const (-2)).add (P j).hasFDerivAt).add_const (-Real.log ell)
    rw [show fderiv ℝ (fun u => (Real.log (D u) * (-2) + P j u) - Real.log ell) u = _ from h.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hP]
    change -2 * (F u * Dd u a) + a j / ell = (a j - 2 * mean u a) / ell
    rw [hDdEval]
    ring
  let E := EuclideanSpace ℝ (Fin r)
  let U (x : Fin m → ℝ) (y : E) := x + T y
  let W (x : Fin m → ℝ) (y : E) := w (U x y)
  let V (x : Fin m → ℝ) (y : E) := ‖y‖ ^ 2 / 2 - Real.log (W x y)
  let score (x v : Fin m → ℝ) (y : E) := psi (U x y) v
  let diag (x v : Fin m → ℝ) (y : E) := B (U x y) v v
  have hU (x) : ContDiff ℝ ⊤ (U x) := by dsimp only [U]; fun_prop
  have hW (x) : ContDiff ℝ ⊤ (W x) := hwdiff.comp (hU x)
  have hLogW' (x) : ContDiff ℝ ⊤ (fun y => Real.log (W x y)) :=
    (hW x).log (fun y => (hwpos (U x y)).ne')
  have hNorm : ContDiff ℝ ⊤ (fun y : E => ‖y‖ ^ 2 / 2) := by
    have hn := ContDiff.norm_sq ℝ (show ContDiff ℝ ⊤ (fun y : E => y) by fun_prop)
    fun_prop
  have hV (x) : ContDiff ℝ ⊤ (V x) := hNorm.sub (hLogW' x)
  have hscore (x v) : ContDiff ℝ ⊤ (score x v) := (hpsidiff v).comp (hU x)
  have hdiag (x v) : Continuous (diag x v) := ((hBdiff v v).comp (hU x)).continuous
  have hUd (x) (y : E) : HasFDerivAt (U x) T y := T.hasFDerivAt.const_add x
  have hVL (x) (y a : E) : fderiv ℝ (V x) y a = inner ℝ y a - score x (T a) y := by
    have hl := ((hwdiff.log (fun u => (hwpos u).ne')).differentiable (by simp) (U x y)).hasFDerivAt
    have hc := hl.comp y (hUd x y)
    have hn := (hasFDerivAt_id y).norm_sq.mul_const (2 : ℝ)⁻¹
    have h : HasFDerivAt (V x)
        ((2 : ℝ)⁻¹ • ((2 : ℕ) • ((innerSL ℝ) y).comp (ContinuousLinearMap.id ℝ E)) -
          (fderiv ℝ (fun u => Real.log (w u)) (U x y)).comp T) y := by
      simpa only [V, W, div_eq_mul_inv, id, Function.comp_apply, Pi.sub_apply] using hn.sub hc
    rw [h.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply, hLogW, two_nsmul,
      ContinuousLinearMap.add_apply]
    dsimp only [score]
    ring
  have hSL (x v) (y a : E) : fderiv ℝ (score x v) y a = -B (U x y) v (T a) := by
    have h := ((hpsidiff v).differentiable (by simp) (U x y)).hasFDerivAt.comp y (hUd x y)
    rw [show fderiv ℝ (score x v) y = _ from h.fderiv, ContinuousLinearMap.comp_apply, hScore]
  have hVH (x) (y a : E) : iteratedFDeriv ℝ 2 (V x) y ![a,a] =
      ‖a‖^2 + B (U x y) (T a) (T a) := by
    rw [hSecond _ ((hV x).of_le (by simp)), show (fun u => fderiv ℝ (V x) u a) =
      (fun u : E => inner ℝ u a - score x (T a) u) from funext fun u => hVL x u a]
    have hi : HasFDerivAt (fun u : E => inner ℝ u a) ((innerSL ℝ) a) y := by
      simpa only [innerSL_apply_apply, real_inner_comm] using ((innerSL ℝ) a).hasFDerivAt (x := y)
    have hs := ((hscore x (T a)).differentiable (by simp) y).hasFDerivAt
    rw [show fderiv ℝ (fun u : E => inner ℝ u a - score x (T a) u) y = _ from (hi.sub hs).fderiv]
    rw [ContinuousLinearMap.sub_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hSL, sub_neg_eq_add]
  have hBadd (u v a : Fin m → ℝ) : B u (v + a) (v + a) = B u v v + 2 * B u v a + B u a a := by
    have hlin (k : Fin m) : pi u k * (v + a) k = pi u k * v k + pi u k * a k := by
      change pi u k * (v k + a k) = _
      ring
    have hquad (k : Fin m) : pi u k * (v + a) k * (v + a) k =
        pi u k * v k * v k + 2 * (pi u k * v k * a k) + pi u k * a k * a k := by
      change pi u k * (v k + a k) * (v k + a k) = _
      ring
    dsimp only [B]
    simp only [hquad, Finset.sum_add_distrib]
    simp only [hlin, Finset.sum_add_distrib]
    rw [← Finset.mul_sum]
    ring
  let e : Fin r → E := EuclideanSpace.basisFun (Fin r) ℝ
  let HS (f : E → ℝ) (y : E) := ∑ i : Fin r, ∑ k : Fin r,
    (iteratedFDeriv ℝ 2 f y ![e i,e k]) ^ 2
  let G (f : E → ℝ) (y : E) := ‖gradient f y‖^2 + HS f y
  let K (x v : Fin m → ℝ) (f : E → ℝ) (y : E) :=
    W x y * (B (U x y) (v + T (gradient f y)) (v + T (gradient f y)) + G f y)
  let J (x v : Fin m → ℝ) (f : E → ℝ) := ∫ y, K x v f y ∂gamma
  have hG0 (f y) : 0 ≤ G f y :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
  have hK0 (x v f y) : 0 ≤ K x v f y :=
    mul_nonneg (hw0 _) (add_nonneg (hB0 _ _) (hG0 _ _))
  have hKshift (x z v f y) : K (x+z) v f y ≤ Real.exp (5*S z) * K x v f y := by
    let a := v + T (gradient f y)
    have hUeq : U (x + z) y = U x y + z := by dsimp only [U]; abel
    have hGle : G f y ≤ Real.exp (2*S z) * G f y := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (Real.one_le_exp (by linarith [hS0 z] : 0 ≤ 2*S z)) (hG0 f y)
    dsimp only [K, W]
    rw [hUeq]
    change w (U x y + z) * (B (U x y + z) a a + G f y) ≤ _
    calc
      _ ≤ (Real.exp (3*S z) * w (U x y)) * (Real.exp (2*S z) * (B (U x y) a a + G f y)) := by
        rw [mul_add (Real.exp (2*S z))]
        exact mul_le_mul (hwshift _ _)
          (add_le_add (hBshift _ _ _) hGle) (add_nonneg (hB0 _ _) (hG0 _ _)) (mul_nonneg (Real.exp_nonneg _) (hw0 _))
      _ = _ := by
        rw [show 5*S z = 3*S z + 2*S z by ring, Real.exp_add]
        ring
  have hKform (x v) (f : E → ℝ) (y : E) : K x v f y = W x y *
      (diag x v y - 2 * inner ℝ (gradient (score x v) y) (gradient f y) +
        iteratedFDeriv ℝ 2 (V x) y ![gradient f y, gradient f y] + HS f y) := by
    dsimp only [K, diag, G]
    rw [inner_gradient_left ((hscore x v).differentiable (by simp) y), hSL, hVH, hBadd]
    ring
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity [Real.pi_pos]
  let g : E → ℝ := fun y => c^r * Real.exp (-(‖y‖ ^ 2 / 2))
  have hg0 (y : E) : 0 ≤ g y := by dsimp only [g]; positivity
  have hgcont : Continuous g := by dsimp only [g]; fun_prop
  have hexpV (x) (y : E) : Real.exp (-V x y) = W x y * Real.exp (-(‖y‖ ^ 2 / 2)) := by
    dsimp only [V]
    rw [show -(‖y‖ ^ 2 / 2 - Real.log (W x y)) = Real.log (W x y) + -(‖y‖ ^ 2 / 2) by ring,
      Real.exp_add, Real.exp_log (hwpos (U x y))]
  have hgp (z : Fin r → ℝ) : (∏ i : Fin r, gaussianPDFReal 0 1 (z i)) =
      g ((MeasurableEquiv.toLp 2 (Fin r → ℝ)) z) := by
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change c^r * (∏ i : Fin r, Real.exp (-(z i)^2 / 2)) = _
    rw [← Real.exp_sum]
    congr 2
    dsimp only [g]
    rw [EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin r, -(z i)^2 / 2) = -((∑ i : Fin r, ‖z i‖^2) / 2)
    simp only [Real.norm_eq_abs, sq_abs, neg_div, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  let LpEquiv := MeasurableEquiv.toLp 2 (Fin r → ℝ)
  let p : ℝ → ℝ := gaussianPDFReal 0 1
  have hp (x : ℝ) : 0 ≤ p x := gaussianPDFReal_nonneg 0 1 x
  have hPiDensity : Measure.pi (fun _ : Fin r => gaussianReal 0 1) =
      (volume : Measure (Fin r → ℝ)).withDensity (fun z => ENNReal.ofReal (∏ i : Fin r, p (z i))) := by
    apply Measure.pi_eq
    intro s hs
    have hset : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i)
    rw [withDensity_apply _ hset]
    change (∫⁻ z, ENNReal.ofReal (∏ i : Fin r, p (z i)) ∂(Measure.pi (fun _ : Fin r => (volume : Measure ℝ))).restrict (Set.univ.pi s)) = _
    rw [Measure.restrict_pi_pi]
    have hi : ∀ i : Fin r, Integrable p (volume.restrict (s i)) :=
      fun _ => (integrable_gaussianPDFReal 0 1).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi)
      (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun i _ => hp (z i))]
    rw [integral_fintype_prod_eq_prod]
    have hcoord (i : Fin r) : ENNReal.ofReal (∫ t in s i, p t) = gaussianReal 0 1 (s i) := by
      rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0), withDensity_apply _ (hs i),
        ofReal_integral_eq_lintegral_ofReal (hi i) (Filter.Eventually.of_forall hp)]
      rfl
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg hp)]
    exact Finset.prod_congr rfl (fun i _ => hcoord i)
  have hGamma : gamma = (volume : Measure E).withDensity (fun y => ENNReal.ofReal (g y)) := by
    change Measure.map LpEquiv _ = _
    rw [hPiDensity]
    ext s hs
    rw [Measure.map_apply LpEquiv.measurable hs, withDensity_apply _ (LpEquiv.measurable hs), withDensity_apply _ hs]
    have hmapp : MeasurePreserving LpEquiv (volume : Measure (Fin r → ℝ)) (volume : Measure E) :=
      PiLp.volume_preserving_toLp (Fin r)
    have hmapp' := hmapp.restrict_preimage hs
    rw [← hmapp'.map_eq, lintegral_map (hgcont.measurable.ennreal_ofReal) LpEquiv.measurable]
    exact lintegral_congr (fun a => congrArg ENNReal.ofReal (hgp a))
  letI : IsProbabilityMeasure gamma := Measure.isProbabilityMeasure_map LpEquiv.measurable.aemeasurable
  have hbdInt {f : E → ℝ} (hf : Continuous f) (b : ℝ) (hb : ∀ y, |f y| ≤ b) : Integrable f gamma :=
    Integrable.of_bound hf.aestronglyMeasurable b (Filter.Eventually.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb y)
  have hWi (x) : Integrable (W x) gamma :=
    hbdInt (hW x).continuous ell⁻¹ (fun y => by rw [abs_of_pos (hwpos (U x y))]; exact hwle _)
  have hGammaIntegral (f : E → ℝ) : (∫ y, f y ∂gamma) = ∫ y, g y * f y := by
    rw [hGamma, integral_withDensity_eq_integral_toReal_smul hgcont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hg0 _), smul_eq_mul]
  have hEg (x) (y : E) : c^r * Real.exp (-V x y) = g y * W x y := by rw [hexpV]; dsimp only [g]; ring
  have hIntV (x) : Integrable (fun y => Real.exp (-V x y)) (volume : Measure E) := by
    have hi := hWi x
    rw [hGamma, integrable_withDensity_iff hgcont.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    have he := hi.const_mul (c^r)⁻¹
    refine he.congr (Filter.Eventually.of_forall fun y => ?_)
    change (c^r)⁻¹ * (W x y * (ENNReal.ofReal (g y)).toReal) = Real.exp (-V x y)
    rw [ENNReal.toReal_ofReal (hg0 _), mul_comm (W x y), ← hEg, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hc.ne'), one_mul]
  let Z (x : Fin m → ℝ) := ∫ y : E, Real.exp (-V x y)
  have hMZ (x) : M x = c^r * Z x := by
    change (∫ y, W x y ∂gamma) = _
    rw [hGammaIntegral, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hEg x y).symm)
  have hZ (x) : 0 < Z x := by
    have hh := hM x
    rw [hMZ] at hh
    exact pos_of_mul_pos_right hh (pow_nonneg hc.le r)
  let μ (x : Fin m → ℝ) : Measure E := volume.withDensity (fun y : E => ENNReal.ofReal ((Z x)⁻¹ * Real.exp (-V x y)))
  have hμ (x) : μ x = gamma.withDensity (fun y : E => ENNReal.ofReal ((M x)⁻¹ * W x y)) := by
    rw [hGamma]
    have hmW : Measurable (fun y : E => ENNReal.ofReal ((M x)⁻¹ * W x y)) :=
      (continuous_const.mul (hW x).continuous).measurable.ennreal_ofReal
    rw [← withDensity_mul volume hgcont.measurable.ennreal_ofReal hmW]
    dsimp only [μ]
    congr 1
    funext y
    change ENNReal.ofReal ((Z x)⁻¹ * Real.exp (-V x y)) = ENNReal.ofReal (g y) * ENNReal.ofReal ((M x)⁻¹ * W x y)
    rw [← ENNReal.ofReal_mul (hg0 y)]
    congr 1
    rw [mul_left_comm, ← hEg, hMZ]
    field_simp [(hZ x).ne', hc.ne']
  have hμInt (x) (f : E → ℝ) : M x * (∫ y, f y ∂μ x) = ∫ y, W x y * f y ∂gamma := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul
      ((continuous_const.mul (hW x).continuous).measurable.ennreal_ofReal)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
      change M x * ((ENNReal.ofReal ((M x)⁻¹ * W x y)).toReal • f y) = W x y * f y
      rw [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (hM x).le) (hw0 _)), smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hM x).ne', one_mul])
  let sMean (x v : Fin m → ℝ) := ∫ y, score x v y ∂μ x
  let d (x v : Fin m → ℝ) := (∫ y, diag x v y ∂μ x) - ∫ y, (score x v y - sMean x v)^2 ∂μ x
  have hsi (x v) : Integrable (fun y => W x y * score x v y) gamma := by
    have hh := (hWi x).bdd_mul (c := (|v j| + 2 * ‖v‖) / ell) (hscore x v).continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hpsiBound (U x y) v))
    exact hh.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hs2i (x v) : Integrable (fun y => W x y * (score x v y)^2) gamma := by
    let b := (|v j| + 2 * ‖v‖) / ell
    have hh : Integrable (fun y => (score x v y)^2 * W x y) gamma := by
      refine (hWi x).bdd_mul (c := b^2) ((hscore x v).continuous.pow 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have hb : |score x v y| ≤ b := hpsiBound _ _
      nlinarith [abs_nonneg (score x v y), mul_nonneg (sub_nonneg.mpr hb)
        (add_nonneg (abs_nonneg (score x v y)) ((abs_nonneg _).trans hb))]
    exact hh.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hAi (x v) : Integrable (fun y => W x y * diag x v y) gamma := by
    have hh := (hWi x).bdd_mul (hdiag x v).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hBBound (U x y) v))
    exact hh.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hCeq (x v) : C x v = M x * d x v := by
    let b := sMean x v
    have hb : M x * b = fderiv ℝ M x v := (hμInt x (score x v)).trans (hM₁ x v).symm
    have h2 : iteratedFDeriv ℝ 2 M x ![v,v] =
        (∫ y, W x y * (score x v y)^2 ∂gamma) - ∫ y, W x y * diag x v y ∂gamma := by
      rw [← integral_sub (hs2i x v) (hAi x v), hM₂]
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_sub _ _ _)
    have hv : (∫ y, W x y * (score x v y - b)^2 ∂gamma) =
        (∫ y, W x y * (score x v y)^2 ∂gamma) - 2*b*(fderiv ℝ M x v) + b^2 * M x := by
      calc
        _ = ∫ y, (W x y * (score x v y)^2 - (2*b)*(W x y * score x v y)) + b^2 * W x y ∂gamma :=
          integral_congr_ae (Filter.Eventually.of_forall fun y => by show W x y * (score x v y - b)^2 = _; ring)
        _ = _ := by
          have hd : Integrable (fun y => W x y * (score x v y)^2 - (2*b)*(W x y * score x v y)) gamma :=
            (hs2i x v).sub ((hsi x v).const_mul (2*b))
          rw [integral_add hd ((hWi x).const_mul (b^2)),
            integral_sub (hs2i x v) ((hsi x v).const_mul (2*b)), integral_const_mul, integral_const_mul, hM₁ x v]
    rw [hCformula, h2]
    change _ = M x * ((∫ y, diag x v y ∂μ x) - ∫ y, (score x v y - b)^2 ∂μ x)
    rw [mul_sub, hμInt, hμInt, hv, ← hb]
    field_simp [(hM x).ne']
    <;> ring
  let Jμ (x v : Fin m → ℝ) (f : E → ℝ) :=
    ∫ y, (diag x v y - 2 * inner ℝ (gradient (score x v) y) (gradient f y) +
      iteratedFDeriv ℝ 2 (V x) y ![gradient f y, gradient f y] + HS f y) ∂μ x
  have hJμ (x v) (f : E → ℝ) : M x * Jμ x v f = J x v f := by
    dsimp only [Jμ, J]
    rw [hμInt]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hKform x v f y).symm)
  let smooth : WithTop ENat := ((⊤ : ENat) : WithTop ENat)
  have hvar (x v) : (∀ f : E → ℝ, ContDiff ℝ smooth f → HasCompactSupport f → C x v ≤ J x v f) ∧
      (∀ eps : ℝ, 0 < eps → ∃ f : E → ℝ, ContDiff ℝ smooth f ∧ HasCompactSupport f ∧ J x v f < C x v + eps) := by
    have hv := tilted_dirichlet_square_completion_f8dd6507 r hr (V x) (hV x) (hIntV x) (hZ x)
      (score x v) (hscore x v) ⟨_, fun y => hpsiBound (U x y) v⟩
      (diag x v) (hdiag x v) ⟨_, fun y => hBBound (U x y) v⟩
    change (∀ f : E → ℝ, ContDiff ℝ smooth f → HasCompactSupport f → d x v ≤ Jμ x v f) ∧
      (∀ eps : ℝ, 0 < eps → ∃ f : E → ℝ, ContDiff ℝ smooth f ∧ HasCompactSupport f ∧ Jμ x v f < d x v + eps) at hv
    constructor
    · intro f hf hfc
      rw [hCeq, ← hJμ]
      exact mul_le_mul_of_nonneg_left (hv.1 f hf hfc) (hM x).le
    · intro eps heps
      obtain ⟨f, hf, hfc, hlt⟩ := hv.2 (eps / M x) (div_pos heps (hM x))
      refine ⟨f, hf, hfc, ?_⟩
      rw [← hJμ, hCeq]
      calc
        M x * Jμ x v f < M x * (d x v + eps / M x) := mul_lt_mul_of_pos_left hlt (hM x)
        _ = M x * d x v + eps := by
          rw [mul_add, div_eq_mul_inv, mul_comm eps, ← mul_assoc, mul_inv_cancel₀ (hM x).ne', one_mul]
  have hCnonneg (x v) : 0 ≤ C x v := by
    refine le_of_forall_pos_le_add fun eps heps => ?_
    obtain ⟨f, _, _, hf⟩ := (hvar x v).2 eps heps
    exact (integral_nonneg (hK0 x v f)).trans hf.le
  have hzeroGrad (y : E) : gradient (fun _ : E => (0 : ℝ)) y = 0 := by
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun _ : E => (0 : ℝ)) y) = 0
    have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).fderiv
    rw [h0, map_zero]
  have hzeroH (y a b : E) : iteratedFDeriv ℝ 2 (fun _ : E => (0 : ℝ)) y ![a,b] = 0 := by
    rw [iteratedFDeriv_two_apply]
    have h0 : fderiv ℝ (fun _ : E => (0 : ℝ)) = 0 := fderiv_const 0
    rw [h0]
    change fderiv ℝ (fun _ : E => (0 : E →L[ℝ] ℝ)) y _ _ = 0
    rw [(hasFDerivAt_const (𝕜 := ℝ) (0 : E →L[ℝ] ℝ) y).fderiv]
    rfl
  have hJ0 (x v) : J x v (fun _ => 0) = ∫ y, W x y * diag x v y ∂gamma := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [K, G, HS, diag]
    simp only [hzeroGrad, hzeroH, map_zero, add_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
  have hsumC (f : Fin m → E → ℝ) (hf : ∀ k, Continuous (f k)) (s : Finset (Fin m)) :
      Continuous (fun y => ∑ k ∈ s, f k y) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
    | insert k s hk ih => simpa [hk] using (hf k).add ih
  have hupper (x v) : C x v ≤ (2 / ell^2) *
      (∫ y, W x y * (∑ k : Fin m, pi (U x y) k * (v k)^2) ∂gamma) := by
    have hfc : HasCompactSupport (fun _ : E => (0 : ℝ)) := by simp [HasCompactSupport, tsupport]
    have hh := (hvar x v).1 (fun _ => 0) (by fun_prop) hfc
    rw [hJ0] at hh
    refine hh.trans ?_
    let p₂ (y : E) := ∑ k : Fin m, pi (U x y) k * (v k)^2
    have hp₂ : Continuous p₂ := by
      have hpiC (k : Fin m) : Continuous (fun y => pi (U x y) k) := (hPidiff k).continuous.comp (hU x).continuous
      exact hsumC (fun k y => pi (U x y) k * (v k)^2)
        (fun k => (hpiC k).mul continuous_const) Finset.univ
    have hp₂0 (y : E) : 0 ≤ p₂ y := Finset.sum_nonneg fun k _ => mul_nonneg (hpi0 _ _) (sq_nonneg _)
    have hp₂i : Integrable (fun y => W x y * p₂ y) gamma := by
      have hi := (hWi x).bdd_mul (c := ‖v‖^2) hp₂.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hp₂0 y)]
          exact hDiagBound (U x y) v)
      exact hi.congr (Filter.Eventually.of_forall fun y => mul_comm _ _)
    change _ ≤ (2 / ell^2) * ∫ y, W x y * p₂ y ∂gamma
    rw [← integral_const_mul]
    refine integral_mono (hAi x v) (hp₂i.const_mul _) (fun y => ?_)
    change W x y * B (U x y) v v ≤ (2 / ell^2) * (W x y * p₂ y)
    rw [mul_left_comm (2 / ell^2) (W x y) (p₂ y)]
    exact mul_le_mul_of_nonneg_left (hBupper (U x y) v) (hw0 _)
  have hKi (x v : Fin m → ℝ) (f : E → ℝ) (hf : ContDiff ℝ smooth f)
      (hfc : HasCompactSupport f) : Integrable (K x v f) gamma := by
    have hgC : Continuous (gradient f) := by
      change Continuous ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ f)
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hf.continuous_fderiv (by simp [smooth]))
    have hdC : Continuous (iteratedFDeriv ℝ 2 f) :=
      hf.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop (le_refl smooth) 2)
    have hHterm (i k : Fin r) : Continuous (fun y => (iteratedFDeriv ℝ 2 f y ![e i,e k])^2) :=
      ((ContinuousMultilinearMap.uniformContinuous_eval_const ![e i,e k]).continuous.comp hdC).pow 2
    have hHC : Continuous (HS f) := by
      dsimp only [HS]
      have hh := hHterm
      fun_prop
    let a (y : E) := v + T (gradient f y)
    have ha : Continuous a := by dsimp only [a]; fun_prop
    have hak (k : Fin m) : Continuous (fun y => a y k) := by fun_prop
    have hpk (k : Fin m) : Continuous (fun y => pi (U x y) k) := (hPidiff k).continuous.comp (hU x).continuous
    have hsum₁ : Continuous (fun y => ∑ k : Fin m, pi (U x y) k * a y k) :=
      hsumC _ (fun k => (hpk k).mul (hak k)) Finset.univ
    have hsum₂ : Continuous (fun y => ∑ k : Fin m, pi (U x y) k * a y k * a y k) :=
      hsumC _ (fun k => ((hpk k).mul (hak k)).mul (hak k)) Finset.univ
    have hBa : Continuous (fun y => B (U x y) (a y) (a y)) :=
      continuous_const.mul (hsum₂.sub (hsum₁.mul hsum₁))
    have hKC : Continuous (K x v f) :=
      (hW x).continuous.mul (hBa.add ((hgC.norm.pow 2).add hHC))
    let delta (y : E) := K x v f y - W x y * diag x v y
    have hdeltac : Continuous delta := hKC.sub ((hW x).continuous.mul (hdiag x v))
    let t := tsupport (fderiv ℝ f) ∪ tsupport (iteratedFDeriv ℝ 2 f)
    have ht : IsCompact t := (hfc.fderiv ℝ).union (hfc.iteratedFDeriv 2)
    have htclosed : IsClosed t := by
      change IsClosed (closure (Function.support (fderiv ℝ f)) ∪ closure (Function.support (iteratedFDeriv ℝ 2 f)))
      exact isClosed_closure.union isClosed_closure
    have hsub : Function.support delta ⊆ t := by
      intro y hy
      by_contra hyt
      have hdf : fderiv ℝ f y = 0 := by
        by_contra hn
        exact hyt (Or.inl (subset_closure hn))
      have hHf : iteratedFDeriv ℝ 2 f y = 0 := by
        by_contra hn
        exact hyt (Or.inr (subset_closure hn))
      have hg : gradient f y = 0 := by
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y) = 0
        rw [hdf, map_zero]
      apply hy
      dsimp only [delta, K, G, HS, diag]
      simp only [hg, hHf, map_zero, add_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
        Finset.sum_const_zero, ContinuousMultilinearMap.zero_apply, sub_self]
    have hdc : HasCompactSupport delta := ht.of_isClosed_subset isClosed_closure (closure_minimal hsub htclosed)
    have hh := (hdeltac.integrable_of_hasCompactSupport hdc (μ := gamma)).add (hAi x v)
    exact hh.congr (Filter.Eventually.of_forall fun y => by
      change (K x v f y - W x y * diag x v y) + W x y * diag x v y = K x v f y
      ring)
  refine ⟨fun x v => ⟨hCnonneg x v, hupper x v⟩, ?_⟩
  intro x z v
  let R := Real.exp (5*S z)
  have hR : 0 < R := Real.exp_pos _
  rw [show 5 * ‖z‖ / ell = 5 * S z by dsimp only [S]; ring]
  change C (x+z) v ≤ R * C x v
  refine le_of_forall_pos_le_add fun eps heps => ?_
  obtain ⟨f, hf, hfc, hsmall⟩ := (hvar x v).2 (eps / R) (div_pos heps hR)
  have hcomp : J (x+z) v f ≤ R * J x v f := by
    dsimp only [J]
    rw [← integral_const_mul]
    exact integral_mono (hKi (x+z) v f hf hfc) ((hKi x v f hf hfc).const_mul R) (hKshift x z v f)
  calc
    C (x+z) v ≤ J (x+z) v f := (hvar (x+z) v).1 f hf hfc
    _ ≤ R * J x v f := hcomp
    _ ≤ R * (C x v + eps / R) := mul_le_mul_of_nonneg_left hsmall.le hR.le
    _ = R * C x v + eps := by
      have he : R * (eps / R) = eps := by
        rw [div_eq_mul_inv, mul_comm eps, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      rw [mul_add, he]
  /- @proof-region region.target-node.session.af3733152aba7ea7 end -/

end Statlib.Imported

