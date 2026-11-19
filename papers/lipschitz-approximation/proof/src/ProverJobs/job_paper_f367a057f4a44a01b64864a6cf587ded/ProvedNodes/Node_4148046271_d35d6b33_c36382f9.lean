import Lean
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Vocabulary
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.Base
import ProverJobs.job_paper_f367a057f4a44a01b64864a6cf587ded.ProvedNodes.Node_728112388_4997a1bc_92c55b76

namespace PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded

open scoped BigOperators
open Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ReluNet then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ReluNet))
open _root_.PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet

open scoped BigOperators
open Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_4148046271_d35d6b33 : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : ReluNet d D w)
    (hD : 1 ≤ D) (hwout : w (D + 1) = 1)
    (Γ : ℝ) (hΓ : 0 < Γ) (hBal : Θ.Balanced Γ)
    (a : ℝ) (ha : 0 ≤ a),
    ∀ J : Finset (Fin (w D)), J ∈ Θ.levelIdx ⟨D, Nat.lt_succ_self D⟩ →
      opNorm (block2 (w 0) (w D)
          (fun j => Θ.W ⟨D, Nat.lt_succ_self D⟩
            (Fin.cast hwout.symm ⟨0, Nat.one_pos⟩) j) a J)
        ≤ Real.sqrt (1 + a * Γ) := by
  /- @proof-region region.target-node.session.e4012cad3a82c6f9 begin -/
  intro d D w Θ hD hwout Γ hΓ hBal a ha J hJ
  set i0 : Fin (w (D + 1)) := Fin.cast hwout.symm ⟨0, Nat.one_pos⟩
  have hbal : Θ.ssnpFactor ⟨D, Nat.lt_succ_self D⟩ ≤ Real.sqrt Γ := hBal.2.1
  have hext := statopia_math_node_728112388_4997a1bc (Θ.W ⟨D, Nat.lt_succ_self D⟩)
    (Θ.b ⟨D, Nat.lt_succ_self D⟩) (Θ.levelIdx ⟨D, Nat.lt_succ_self D⟩)
  have hIota : ({i0} : Finset (Fin (w (D + 1))))
      ∈ Iota (Θ.W ⟨D, Nat.lt_succ_self D⟩) (Θ.b ⟨D, Nat.lt_succ_self D⟩) := by
    intro i hi j hj hij
    simp only [Finset.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  have hrow1 := hext.2.2.2.2 ({i0} : Finset (Fin (w (D + 1)))) hIota J hJ
  have hbal' : ssnp (Θ.W ⟨D, Nat.lt_succ_self D⟩) (Θ.b ⟨D, Nat.lt_succ_self D⟩)
      (Θ.levelIdx ⟨D, Nat.lt_succ_self D⟩) ≤ Real.sqrt Γ := hbal
  have hrow : opNorm ((Θ.W ⟨D, Nat.lt_succ_self D⟩).submatrix
      (Subtype.val : ↥({i0} : Finset (Fin (w (D + 1)))) → Fin (w (D + 1)))
      (Subtype.val : ↥J → Fin (w D))) ≤ Real.sqrt Γ := le_trans hrow1 hbal'
  have hCS : ∀ (h : ↥J → ℝ),
      (∑ j : ↥J, Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (j : Fin (w D)) * h j) ^ 2
        ≤ Γ * ∑ j : ↥J, (h j) ^ 2 := by
    intro h
    let R : Matrix ↥({i0} : Finset (Fin (w (D + 1)))) ↥J ℝ :=
      (Θ.W ⟨D, Nat.lt_succ_self D⟩).submatrix
        (Subtype.val : ↥({i0} : Finset (Fin (w (D + 1)))) → Fin (w (D + 1)))
        (Subtype.val : ↥J → Fin (w D))
    have hrowR : opNorm R ≤ Real.sqrt Γ := hrow
    have hkey : ‖WithLp.toLp 2 (R.mulVec h)‖ ≤ Real.sqrt Γ * ‖WithLp.toLp 2 h‖ := by
      have hfx : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R)) (WithLp.toLp 2 h)
          = WithLp.toLp 2 (R.mulVec h) := Matrix.toEuclideanLin_apply_piLp_toLp R h
      have h3 := ContinuousLinearMap.le_opNorm
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R)) (WithLp.toLp 2 h)
      have h4 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R)‖ ≤ Real.sqrt Γ := hrowR
      rw [hfx] at h3
      calc ‖WithLp.toLp 2 (R.mulVec h)‖
          ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin R)‖ * ‖WithLp.toLp 2 h‖ := h3
        _ ≤ Real.sqrt Γ * ‖WithLp.toLp 2 h‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    let c0 : ↥({i0} : Finset (Fin (w (D + 1)))) := ⟨i0, Finset.mem_singleton_self i0⟩
    have hsub : Subsingleton ↥({i0} : Finset (Fin (w (D + 1)))) :=
      ⟨fun p q => Subtype.ext (by
        rw [Finset.mem_singleton.mp p.2, Finset.mem_singleton.mp q.2])⟩
    have hsingle : (∑ i : ↥({i0} : Finset (Fin (w (D + 1)))), ((R.mulVec h) i) ^ 2)
        = ((R.mulVec h) c0) ^ 2 := by
      rw [Finset.sum_eq_single c0]
      · intro b _ hb; exact absurd (hsub.elim b c0) hb
      · intro hc; exact absurd (Finset.mem_univ c0) hc
    have hnormL : ‖WithLp.toLp 2 (R.mulVec h)‖ ^ 2
        = (∑ j : ↥J, Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (j : Fin (w D)) * h j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      rw [hsingle]
      have hval : (R.mulVec h) c0
          = ∑ j : ↥J, Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (j : Fin (w D)) * h j := by
        show (∑ j : ↥J, R c0 j * h j) = ∑ j : ↥J, Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (j : Fin (w D)) * h j
        apply Finset.sum_congr rfl
        intro j _
        rfl
      rw [hval]
    have hnormR : (Real.sqrt Γ * ‖WithLp.toLp 2 h‖) ^ 2 = Γ * ∑ j : ↥J, (h j) ^ 2 := by
      have hsqΓ : (Real.sqrt Γ) ^ 2 = Γ := by rw [pow_two, Real.mul_self_sqrt (le_of_lt hΓ)]
      rw [mul_pow, hsqΓ, EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
    have hsq : ‖WithLp.toLp 2 (R.mulVec h)‖ ^ 2 ≤ (Real.sqrt Γ * ‖WithLp.toLp 2 h‖) ^ 2 := by
      simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) hkey
    rw [hnormL, hnormR] at hsq
    exact hsq
  set A : Matrix (Fin 1 ⊕ Fin (w 0)) ((Fin 1 ⊕ Fin (w 0)) ⊕ ↥J) ℝ :=
    block2 (w 0) (w D) (fun j => Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 j) a J with hA
  show ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ Real.sqrt (1 + a * Γ)
  refine (ContinuousLinearMap.opNorm_le_iff (Real.sqrt_nonneg _)).mpr ?_
  intro v
  have hT : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)) v
      = WithLp.toLp 2 (A.mulVec v.ofLp) := Matrix.toEuclideanLin_apply A v
  rw [hT]
  have hc : 0 ≤ 1 + a * Γ := by positivity
  have hsq : ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ^ 2 ≤ (1 + a * Γ) * ‖v‖ ^ 2 := by
    let s : ℝ := v.ofLp (Sum.inl (Sum.inl (0 : Fin 1)))
    let S : ℝ := ∑ j : ↥J, Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (↑j) * v.ofLp (Sum.inr j)
    let Q : ℝ := ∑ j : ↥J, (v.ofLp (Sum.inr j)) ^ 2
    let X : ℝ := ∑ i : Fin (w 0), (v.ofLp (Sum.inl (Sum.inr i))) ^ 2
    have hentryS : (A.mulVec v.ofLp) (Sum.inl (0 : Fin 1)) = s + Real.sqrt a * S := by
      rw [hA]
      show (∑ c, block2 (w 0) (w D) (fun j => Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 j) a J (Sum.inl (0 : Fin 1)) c * v.ofLp c) = s + Real.sqrt a * S
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
      simp only [block2, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      have hfac1 : (∑ x : ↥J, Real.sqrt a * Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (↑x) * v.ofLp (Sum.inr x))
          = ∑ x : ↥J, Real.sqrt a * (Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (↑x) * v.ofLp (Sum.inr x)) :=
        Finset.sum_congr rfl (fun x _ => by ring)
      have hfac2 : (∑ x : ↥J, Real.sqrt a * (Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (↑x) * v.ofLp (Sum.inr x))) = Real.sqrt a * S := by
        rw [show S = ∑ x : ↥J, Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 (↑x) * v.ofLp (Sum.inr x) from rfl, Finset.mul_sum]
      rw [hfac1, hfac2]
    have hentryX : ∀ i : Fin (w 0), (A.mulVec v.ofLp) (Sum.inr i) = v.ofLp (Sum.inl (Sum.inr i)) := by
      intro i
      rw [hA]
      show (∑ c, block2 (w 0) (w D) (fun j => Θ.W ⟨D, Nat.lt_succ_self D⟩ i0 j) a J (Sum.inr i) c * v.ofLp c) = v.ofLp (Sum.inl (Sum.inr i))
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [block2, zero_mul, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single i (by intro b _ hb; simp [Ne.symm hb]) (by intro hc; exact absurd (Finset.mem_univ i) hc)]
      simp
    have hTnorm : ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ^ 2 = (s + Real.sqrt a * S) ^ 2 + X := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      rw [Fintype.sum_sum_type, Fin.sum_univ_one]
      rw [hentryS]
      have hx : (∑ i : Fin (w 0), ((A.mulVec v.ofLp) (Sum.inr i)) ^ 2)
          = ∑ i : Fin (w 0), (v.ofLp (Sum.inl (Sum.inr i))) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hentryX i]
      rw [hx]
    have hVnorm : ‖v‖ ^ 2 = s ^ 2 + X + Q := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fin.sum_univ_one]
    have hscalar : (s + Real.sqrt a * S) ^ 2 ≤ (1 + a * Γ) * (s ^ 2 + Q) := by
      have hSQ : S ^ 2 ≤ Γ * Q := hCS (fun j => v.ofLp (Sum.inr j))
      have hQnn : 0 ≤ Q := Finset.sum_nonneg (fun j _ => sq_nonneg (v.ofLp (Sum.inr j)))
      have h1 : |S| ≤ Real.sqrt Γ * Real.sqrt Q := by
        have h := Real.sqrt_le_sqrt hSQ
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (le_of_lt hΓ) Q] at h
      have h2 : |s + Real.sqrt a * S| ≤ |s| + Real.sqrt a * |S| := by
        calc |s + Real.sqrt a * S| ≤ |s| + |Real.sqrt a * S| := abs_add_le _ _
          _ = |s| + Real.sqrt a * |S| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg a)]
      have hstep : Real.sqrt a * |S| ≤ Real.sqrt (a * Γ) * Real.sqrt Q := by
        calc Real.sqrt a * |S| ≤ Real.sqrt a * (Real.sqrt Γ * Real.sqrt Q) :=
              mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg a)
          _ = Real.sqrt (a * Γ) * Real.sqrt Q := by rw [← mul_assoc, ← Real.sqrt_mul ha]
      have h3 : |s + Real.sqrt a * S| ≤ |s| + Real.sqrt (a * Γ) * Real.sqrt Q := by
        calc |s + Real.sqrt a * S| ≤ |s| + Real.sqrt a * |S| := h2
          _ ≤ |s| + Real.sqrt (a * Γ) * Real.sqrt Q := by linarith [hstep]
      have h5 : (s + Real.sqrt a * S) ^ 2 ≤ (|s| + Real.sqrt (a * Γ) * Real.sqrt Q) ^ 2 := by
        have hm := mul_self_le_mul_self (abs_nonneg (s + Real.sqrt a * S)) h3
        rw [← sq_abs (s + Real.sqrt a * S)]
        simpa only [pow_two] using hm
      have hp : Real.sqrt (a * Γ) * Real.sqrt (a * Γ) = a * Γ := Real.mul_self_sqrt (mul_nonneg ha hΓ.le)
      have ht : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQnn
      have h4 : (|s| + Real.sqrt (a * Γ) * Real.sqrt Q) ^ 2 ≤ (1 + a * Γ) * (s ^ 2 + Q) := by
        nlinarith [sq_nonneg (Real.sqrt Q - Real.sqrt (a * Γ) * |s|), hp, ht, sq_abs s]
      exact le_trans h5 h4
    have hXnn : 0 ≤ X := Finset.sum_nonneg (fun i _ => sq_nonneg (v.ofLp (Sum.inl (Sum.inr i))))
    have hXle : X ≤ (1 + a * Γ) * X := by
      have hc1 : (1 : ℝ) ≤ 1 + a * Γ := by linarith [mul_nonneg ha hΓ.le]
      calc X = 1 * X := by ring
        _ ≤ (1 + a * Γ) * X := mul_le_mul_of_nonneg_right hc1 hXnn
    rw [hTnorm, hVnorm]
    calc (s + Real.sqrt a * S) ^ 2 + X
        ≤ (1 + a * Γ) * (s ^ 2 + Q) + (1 + a * Γ) * X := by linarith [hscalar, hXle]
      _ = (1 + a * Γ) * (s ^ 2 + X + Q) := by ring
  have h2 : ‖WithLp.toLp 2 (A.mulVec v.ofLp)‖ ≤ Real.sqrt (1 + a * Γ) * ‖v‖ := by
    have h3 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg _)] at h3
    exact h3
  exact h2
  /- @proof-region region.target-node.session.e4012cad3a82c6f9 end -/

end Statlib.Imported

