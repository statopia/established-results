import Lean
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Vocabulary
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.Base
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ProvedNodes.Node_3783263315_c4ab019c_655af4cd
import ProverJobs.job_paper_77ab50c3588e49a89da73da905e7ef98.ProvedNodes.Node_4175367853_610b460a_29c4c948

namespace PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_77ab50c3588e49a89da73da905e7ef98.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_design_kernel_projector_law_1129770d : ∀ (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (nu : ℝ) (hnuPos : 0 < nu) (hnuLe : nu ≤ 1)
    (hDim : (p : ℝ) * nu < (n : ℝ)),
    let gamma : Measure (LassoDesign n p) :=
      Measure.pi (fun _ : Fin n =>
        Measure.pi (fun _ : Fin p => gaussianReal 0 ((n : ℝ≥0)⁻¹)))
    ∃ F : LassoDesign n p → LassoDesign p p,
      Measurable F ∧
      (∀ᵐ X : LassoDesign n p ∂gamma,
        (F X).transpose = F X ∧
        F X * F X = F X ∧
        (F X).rank = Nat.floor ((p : ℝ) * (1 - nu))) ∧
      (∀ Q : LassoDesign p p, Q.transpose * Q = 1 →
        Measure.map (fun P : LassoDesign p p => Q * P * Q.transpose)
          (Measure.map F gamma) = Measure.map F gamma) ∧
      (∀ (X : LassoDesign n p) (v : LassoVec p),
        X.mulVec v = 0 → (F X).mulVec v = v) := by
  /- @proof-region region.target-node.session.c92726658e7e1adc begin -/
  classical
  intro n p hn hp nu hnuPos hnuLe hDim gamma
  let k := Nat.floor ((p : ℝ) * (1 - nu))
  let r := p - k
  have hz : 0 ≤ (p : ℝ) * (1 - nu) := mul_nonneg (by positivity) (sub_nonneg.mpr hnuLe)
  have hkLow : (k : ℝ) ≤ (p : ℝ) * (1 - nu) := Nat.floor_le hz
  have hkHigh : (p : ℝ) * (1 - nu) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk : k ≤ p := by
    have hpn : 0 ≤ (p : ℝ) * nu := by positivity
    have h : (k : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast h
  have hrp : r ≤ p := by dsimp [r]; omega
  have hrn : r ≤ n := by
    have h : (p : ℝ) < (k : ℝ) + (n : ℝ) + 1 := by linarith
    have hh : (p : ℝ) < ((k + n + 1 : ℕ) : ℝ) := by exact_mod_cast h
    have hh' : p < k + n + 1 := by exact_mod_cast hh
    dsimp [r]
    omega
  have hkr : p - r = k := by dsimp [r]; omega
  let A (X : LassoDesign n p) : LassoDesign r p := X.submatrix (Fin.castLE hrn) id
  let G (X : LassoDesign n p) : LassoDesign r r := A X * (A X).transpose
  let F (X : LassoDesign n p) : LassoDesign p p :=
    if (G X).det ≠ 0 then 1 - (A X).transpose * (G X)⁻¹ * A X else 1
  have hAker (X : LassoDesign n p) (v : LassoVec p) (h : X.mulVec v = 0) :
      (A X).mulVec v = 0 := by
    funext i
    exact congrFun h (Fin.castLE hrn i)
  have hAc : Continuous A := (continuous_id : Continuous (id : LassoDesign n p → _)).matrix_submatrix _ _
  have hGc : Continuous G := hAc.matrix_mul hAc.matrix_transpose
  have hMeas : Measurable F := by
    have hd : Measurable (fun X => (G X).det) := hGc.matrix_det.measurable
    have hm : Measurable (fun X => (G X)⁻¹) := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv]
      exact hd.inv.smul hGc.matrix_adjugate.measurable
    have hmul {a b c : ℕ} {U : LassoDesign n p → LassoDesign a b}
        {V : LassoDesign n p → LassoDesign b c} (hU : Measurable U) (hV : Measurable V) :
        Measurable (fun X => U X * V X) := by
      apply measurable_pi_iff.mpr
      intro i
      apply measurable_pi_iff.mpr
      intro j
      change Measurable (fun X => ∑ l : Fin b, U X i l * V X l j)
      have hu i l : Measurable (fun X => U X i l) :=
        measurable_pi_iff.mp (measurable_pi_iff.mp hU i) l
      have hv l j : Measurable (fun X => V X l j) :=
        measurable_pi_iff.mp (measurable_pi_iff.mp hV l) j
      fun_prop
    apply Measurable.ite
    · exact (isClosed_singleton.measurableSet.preimage hd).compl
    · exact measurable_const.sub (hmul (hmul hAc.matrix_transpose.measurable hm) hAc.measurable)
    · exact measurable_const
  have hFull : ∀ᵐ X : LassoDesign n p ∂gamma, (G X).det ≠ 0 := by
    have hs : 0 < ((n : ℝ≥0)⁻¹) := by positivity
    exact ae_gaussian_first_rows_gram_det_ne_zero_610b460a n p r hrn hrp _ hs
  have hProjection (X : LassoDesign n p) (h : (G X).det ≠ 0) :
      (F X).transpose = F X ∧ F X * F X = F X ∧ (F X).rank = k := by
    have hunit : IsUnit (G X).det := isUnit_iff_ne_zero.mpr h
    have hInv : G X * (G X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hunit
    have hGs : (G X).transpose = G X := by simp [G, Matrix.transpose_mul]
    have hF : F X = 1 - (A X).transpose * (G X)⁻¹ * A X := if_pos h
    have hAF : A X * F X = 0 := by
      rw [hF, Matrix.mul_sub, show A X * (1 : LassoDesign p p) = A X by simp,
        ← Matrix.mul_assoc (A X) ((A X).transpose * (G X)⁻¹) (A X),
        ← Matrix.mul_assoc (A X) (A X).transpose ((G X)⁻¹)]
      change A X - G X * (G X)⁻¹ * A X = 0
      simp [hInv]
    refine ⟨?_, ?_, ?_⟩
    · rw [hF, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hGs, Matrix.mul_assoc]
      simp
    · calc
        F X * F X = (1 - (A X).transpose * (G X)⁻¹ * A X) * F X :=
          congrArg (fun M : LassoDesign p p => M * F X) hF
        _ = F X := by rw [Matrix.sub_mul, one_mul,
          Matrix.mul_assoc ((A X).transpose * (G X)⁻¹) (A X) (F X), hAF]
                      simp
    · have hSurj : Function.Surjective (A X).mulVecLin := by
        intro v
        refine ⟨((A X).transpose * (G X)⁻¹).mulVec v, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        change (G X * (G X)⁻¹).mulVec v = v
        rw [hInv, Matrix.one_mulVec]
      have hRange : (F X).mulVecLin.range = (A X).mulVecLin.ker := by
        ext v
        constructor
        · rintro ⟨w, rfl⟩
          change (A X).mulVec ((F X).mulVec w) = 0
          rw [Matrix.mulVec_mulVec, hAF]
          simp
        · intro hv
          change (A X).mulVec v = 0 at hv
          refine ⟨v, ?_⟩
          simp only [Matrix.mulVecLin_apply, hF, Matrix.sub_mulVec, Matrix.one_mulVec,
            ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
      have hdim := LinearMap.finrank_range_add_finrank_ker (A X).mulVecLin
      rw [LinearMap.range_eq_top.mpr hSurj] at hdim
      have hdim' : r + Module.finrank ℝ ↥(A X).mulVecLin.ker = p := by
        simpa [Module.finrank_pi] using hdim
      have hdim'' : Module.finrank ℝ ↥(A X).mulVecLin.ker = k := by omega
      change Module.finrank ℝ ↥(F X).mulVecLin.range = k
      rw [hRange, hdim'']
  have hLaw (Q : LassoDesign p p) (hQ : Q.transpose * Q = 1) :
      Measure.map (fun P : LassoDesign p p => Q * P * Q.transpose)
        (Measure.map F gamma) = Measure.map F gamma := by
    let T (X : LassoDesign n p) := X * Q.transpose
    let C (P : LassoDesign p p) := Q * P * Q.transpose
    have hT : Measurable T := (continuous_id.matrix_mul continuous_const).measurable
    have hC : Measurable C :=
      ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
    have hMap : Measure.map T gamma = gamma :=
      gaussian_design_map_mul_transpose_orthogonal_c4ab019c n p _ (by positivity) Q hQ
    have hQQ : Q * Q.transpose = 1 := Matrix.mul_eq_one_comm.mp hQ
    have hEq : C ∘ F = F ∘ T := by
      funext X
      have ha : A (T X) = A X * Q.transpose := by
        ext i j
        rfl
      have hg : G (T X) = G X := by
        change A (T X) * (A (T X)).transpose = A X * (A X).transpose
        rw [ha, Matrix.transpose_mul, Matrix.transpose_transpose]
        simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Q.transpose Q, hQ, Matrix.one_mul]
      change Q * F X * Q.transpose = F (T X)
      by_cases h : (G X).det ≠ 0
      · simp only [F, hg, if_pos h, ha, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQ, Matrix.mul_assoc]
      · simp only [F, hg, if_neg h, Matrix.mul_one, hQQ]
    change Measure.map C (Measure.map F gamma) = Measure.map F gamma
    rw [Measure.map_map hC hMeas, hEq, ← Measure.map_map hMeas hT, hMap]
  refine ⟨F, hMeas, hFull.mono hProjection, hLaw, ?_⟩
  intro X v hv
  by_cases h : (G X).det ≠ 0
  · simp only [F, if_pos h, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hAker X v hv, Matrix.mulVec_zero, sub_zero]
  · simp only [F, if_neg h, Matrix.one_mulVec]
  /- @proof-region region.target-node.session.c92726658e7e1adc end -/

end

end Statlib.Imported

