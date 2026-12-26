import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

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
theorem displaced_score_local_drift_bound_d7d8145d : ∀ (m : ℕ) (q : (Fin m → ℝ) → ℝ)
    (Ip K : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (Y : (Fin m → ℝ) → (Fin m → ℝ))
    (J : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (delta rho : ℝ) (hq : ContDiff ℝ 2 q) (hY : Differentiable ℝ Y),
    let e : Fin m → (Fin m → ℝ) := fun j => Pi.single j (1 : ℝ)
    let quad : Matrix (Fin m) (Fin m) ℝ → (Fin m → ℝ) → ℝ :=
      fun A v => dotProduct v (A.mulVec v)
    let V0 : (Fin m → ℝ) → (Fin m → ℝ) := fun y j => fderiv ℝ q y (e j)
    let hess : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ) → ℝ :=
      fun y v w => fderiv ℝ (fderiv ℝ q) y v w
    let D2 : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ :=
      fun y j k => hess y (e j) (e k)
    (∀ (x : Fin m → ℝ) (j k : Fin m), J x j k = fderiv ℝ Y x (e k) j) →
    (∀ y : Fin m → ℝ, K y = (2 : ℝ) • Ip y - D2 y) →
    (∀ y v : Fin m → ℝ, 0 ≤ quad (K y) v) →
    (∀ x v : Fin m → ℝ,
      quad (K (Y x)) ((J x - 1).mulVec v) ≤ quad (K (Y x)) v / 16384) →
    (∀ y v w : Fin m → ℝ,
      |hess y v w| ≤ Real.sqrt (quad (K y) v * quad (K y) w)) →
    (∀ x x' : Fin m → ℝ, ‖x' - x‖ ≤ 4 * delta → ‖Y x' - Y x‖ ≤ rho) →
    (∀ y z v : Fin m → ℝ, ‖z‖ ≤ rho →
      quad (K (y + z)) v ≤ 2 * quad (K y) v) →
    (∀ y z v : Fin m → ℝ, ‖z‖ ≤ rho →
      |quad (D2 (y + z) - D2 y) v| ≤ quad (K y) v / 4) →
    ∀ x x' v : Fin m → ℝ, ‖x' - x‖ ≤ 4 * delta →
      dotProduct v (fderiv ℝ (V0 ∘ Y) x' v) ≤
        quad ((2 : ℝ) • Ip (Y x) - ((1 : ℝ) / 2) • K (Y x)) v := by
  /- @proof-region region.target-node.session.ebbe8ab1aac79d93 begin -/
  classical
  intro m q Ip K Y J delta rho hq hY e quad V0 hess D2
  intro hJ hK hnon hjerr hmix hclose hnear hdiff x x' v hx
  have hexpand (u : Fin m → ℝ) : (∑ j, u j • e j) = u := by
    ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [e]
    · intro j _ hji
      simp [e, Ne.symm hji]
    · simp
  have hsecond (y u w : Fin m → ℝ) :
      hess y u w = ∑ j, w j * hess y u (e j) := by
    change fderiv ℝ (fderiv ℝ q) y u w = _
    conv_lhs => rw [← hexpand w]
    simp [hess, map_sum, map_smul]
  have hfirst (y u w : Fin m → ℝ) :
      hess y u w = ∑ j, u j * hess y (e j) w := by
    change (fderiv ℝ (fderiv ℝ q) y).flip w u = _
    conv_lhs => rw [← hexpand u]
    simp [hess, map_sum, map_smul, ContinuousLinearMap.flip_apply]
  have hdiag (y : Fin m → ℝ) : hess y v v = quad (D2 y) v := by
    rw [hfirst y v v]
    change (∑ j, v j * hess y (e j) v) = ∑ j, v j * ∑ k, hess y (e j) (e k) * v k
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    rw [hsecond]
    exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
  have hJv : fderiv ℝ Y x' v = (J x').mulVec v := by
    ext i
    change fderiv ℝ Y x' v i = ∑ j, J x' i j * v j
    conv_lhs => rw [← hexpand v]
    simp only [map_sum, map_smul]
    simp [hJ, mul_comm, Finset.sum_apply]
  have hq' : Differentiable ℝ (fderiv ℝ q) := by
    have h : ContDiff ℝ 1 (fderiv ℝ q) := hq.fderiv_right (by norm_num)
    exact h.differentiable (by norm_num)
  have hV (y : Fin m → ℝ) : HasFDerivAt V0
      (ContinuousLinearMap.pi (fun j => (fderiv ℝ (fderiv ℝ q) y).flip (e j))) y := by
    apply hasFDerivAt_pi.mpr
    intro j
    have hc : HasFDerivAt (fun _ : Fin m → ℝ => e j)
        (0 : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) y := by fun_prop
    simpa [V0] using (hq' y).hasFDerivAt.clm_apply hc
  have hcontract : dotProduct v (fderiv ℝ (V0 ∘ Y) x' v) =
      hess (Y x') ((J x').mulVec v) v := by
    rw [((hV (Y x')).comp x' (hY x').hasFDerivAt).fderiv]
    rw [hsecond]
    change (∑ j, v j * hess (Y x') (fderiv ℝ Y x' v) (e j)) = _
    rw [hJv]
  let w := (J x' - 1).mulVec v
  have hsplit : (J x').mulVec v = v + w := by
    dsimp [w]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_comm v, sub_add_cancel]
  have hsplit' : hess (Y x') ((J x').mulVec v) v =
      quad (D2 (Y x')) v + hess (Y x') w v := by
    rw [hsplit, ← hdiag]
    change (fderiv ℝ (fderiv ℝ q) (Y x')).flip v (v + w) =
      (fderiv ℝ (fderiv ℝ q) (Y x')).flip v v + (fderiv ℝ (fderiv ℝ q) (Y x')).flip v w
    exact map_add _ _ _
  have hnon' := hnon (Y x') v
  have hm : hess (Y x') w v ≤ quad (K (Y x')) v / 128 := by
    calc
      hess (Y x') w v ≤ |hess (Y x') w v| := le_abs_self _
      _ ≤ Real.sqrt (quad (K (Y x')) w * quad (K (Y x')) v) := hmix _ _ _
      _ ≤ quad (K (Y x')) v / 128 := by
        apply (Real.sqrt_le_left (by positivity)).mpr
        calc
          _ ≤ (quad (K (Y x')) v / 16384) * quad (K (Y x')) v :=
            mul_le_mul_of_nonneg_right (hjerr x' v) hnon'
          _ = _ := by ring
  have hadd : Y x + (Y x' - Y x) = Y x' := by abel
  have hknear := hnear (Y x) (Y x' - Y x) v (hclose x x' hx)
  have hdnear := hdiff (Y x) (Y x' - Y x) v (hclose x x' hx)
  rw [hadd] at hknear hdnear
  have qsub (A B : Matrix (Fin m) (Fin m) ℝ) :
      quad (A - B) v = quad A v - quad B v := by
    simp only [quad, Matrix.sub_mulVec, dotProduct_sub]
  have qsmul (a : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
      quad (a • A) v = a * quad A v := by
    simp [quad, Matrix.smul_mulVec, dotProduct_smul]
  rw [qsub] at hdnear
  have hd := (abs_le.mp hdnear).2
  have hbase := congrArg (fun A => quad A v) (hK (Y x))
  change quad (K (Y x)) v = quad ((2 : ℝ) • Ip (Y x) - D2 (Y x)) v at hbase
  rw [qsub, qsmul] at hbase
  rw [hcontract, hsplit', qsub, qsmul, qsmul]
  linarith [hnon (Y x) v]
  /- @proof-region region.target-node.session.ebbe8ab1aac79d93 end -/

end Statlib.Imported

