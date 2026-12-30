import Lean
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Vocabulary
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Base
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.ProvedNodes.Node_113628615_13cac656_03feb0c1
import ProverJobs.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.ProvedNodes.Node_3245745486_5b9b5ee3_fd4ffcbe

namespace PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4f45153e_ad9c_406b_b04c_192af0c12dcc.Statlib.Imported
open scoped BigOperators ComplexOrder
open scoped Matrix.Norms.L2Operator

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem width_distance_dual_343744ca : ∀ {d : ℕ} (hd : 0 < d)
    (F : WidthMatrix d) (hF : F.IsHermitian)
    (V : Submodule ℝ (WidthMatrix d))
    (hV : ∀ G : WidthMatrix d, G ∈ V → G.IsHermitian),
    let S : Submodule ℝ (WidthMatrix d) := selfAdjoint.submodule ℝ (WidthMatrix d)
    let traceNorm : S → ℝ := fun H =>
      ∑ i : Fin d, |(show (H : WidthMatrix d).IsHermitian from H.property).eigenvalues i|
    widthOperatorDistance F V =
      sSup ((fun H : S => |widthTracePairing F (H : WidthMatrix d)|) ''
        {H : S | traceNorm H ≤ 1 ∧
          ∀ G : WidthMatrix d, G ∈ V → widthTracePairing G (H : WidthMatrix d) = 0}) := by
  /- @proof-region region.target-node.session.c5b87b3b3f1ab5d7 begin -/
  classical
  intro d hd F hF V hV
  dsimp only
  let S := selfAdjoint.submodule ℝ (WidthMatrix d)
  let trN : S → ℝ := fun H => ∑ i : Fin d,
    |(show (H : WidthMatrix d).IsHermitian from H.property).eigenvalues i|
  let opN : WidthMatrix d → ℝ := fun A =>
    ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) A‖
  let D : Set ℝ := (fun G => opN (F - G)) '' (V : Set (WidthMatrix d))
  let U : Set ℝ := (fun H : S => |widthTracePairing F (H : WidthMatrix d)|) ''
    {H : S | trN H ≤ 1 ∧
      ∀ G : WidthMatrix d, G ∈ V → widthTracePairing G (H : WidthMatrix d) = 0}
  change sInf D = sSup U
  obtain ⟨_, hRep, hPair⟩ := statopia_math_node_3245745486_5b9b5ee3 d hd
  have hDne : D.Nonempty := ⟨_, ⟨0, V.zero_mem, rfl⟩⟩
  have hDbdd : BddBelow D := by
    refine ⟨0, ?_⟩
    rintro x ⟨G, hG, rfl⟩
    exact norm_nonneg _
  have hbound : ∀ x ∈ U, ∀ y ∈ D, x ≤ y := by
    rintro x ⟨H, ⟨hH, hAnn⟩, rfl⟩ y ⟨G, hG, rfl⟩
    let A : S := ⟨F - G, hF.sub (hV G hG)⟩
    have hp : widthTracePairing (F - G) (H : WidthMatrix d) =
        widthTracePairing F (H : WidthMatrix d) := by
      have hzero := hAnn G hG
      unfold widthTracePairing at hzero ⊢
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re, hzero, sub_zero]
    calc
      |widthTracePairing F (H : WidthMatrix d)| =
          |widthTracePairing (F - G) (H : WidthMatrix d)| := by rw [hp]
      _ ≤ opN (F - G) * trN H := hPair A H
      _ ≤ opN (F - G) := mul_le_of_le_one_right (norm_nonneg _) hH
  have hUbdd : BddAbove U := by
    obtain ⟨y, hy⟩ := hDne
    exact ⟨y, fun _ hx => hbound _ hx y hy⟩
  have hUzero : 0 ∈ U := by
    have hzeroEig :
        (show ((0 : S) : WidthMatrix d).IsHermitian from (0 : S).property).eigenvalues = 0 :=
      (Matrix.IsHermitian.eigenvalues_eq_zero_iff _).2 rfl
    have hzeroTr : trN 0 = 0 := by
      dsimp only [trN]
      rw [hzeroEig]
      simp
    refine ⟨0, ⟨hzeroTr.le.trans zero_le_one, ?_⟩, ?_⟩
    · intro G _
      simp [widthTracePairing]
    · simp [widthTracePairing]
  have hUne : U.Nonempty := ⟨0, hUzero⟩
  apply le_antisymm
  · let W : Submodule ℝ S := V.comap S.subtype
    let f : S := ⟨F, hF⟩
    let q : S →ₗ[ℝ] S ⧸ W := W.mkQ
    haveI : IsClosed (W : Set S) := W.closed_of_finiteDimensional
    have hqnorm : ‖q f‖ = sInf D := by
      have hq : ‖q f‖ = sInf ((fun w : S => ‖f + w‖) '' (W : Set S)) :=
        quotient_norm_mk_eq W.toAddSubgroup f
      rw [hq]
      congr 1
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        have hwV : (w : WidthMatrix d) ∈ V := hw
        refine ⟨-(w : WidthMatrix d), V.neg_mem hwV, ?_⟩
        simp only [opN, Matrix.l2_opNorm_toEuclideanCLM, sub_neg_eq_add]
        rfl
      · rintro ⟨G, hG, rfl⟩
        let w : S := ⟨-G, (hV G hG).neg⟩
        have hw : w ∈ W := V.neg_mem hG
        refine ⟨w, hw, ?_⟩
        simp only [opN, Matrix.l2_opNorm_toEuclideanCLM, sub_eq_add_neg]
        rfl
    by_cases hz : q f = 0
    · have hfW : f ∈ W := (Submodule.Quotient.mk_eq_zero W).1 hz
      have hfV : F ∈ V := hfW
      have hDzero : 0 ∈ D := by
        refine ⟨F, hfV, ?_⟩
        change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ) (F - F)‖ = 0
        rw [sub_self, Matrix.l2_opNorm_toEuclideanCLM]
        exact norm_zero
      exact (csInf_le hDbdd hDzero).trans (le_csSup hUbdd hUzero)
    · obtain ⟨ell, hellN, hellf⟩ := exists_dual_vector ℝ (q f) hz
      let phi : S →ₗ[ℝ] ℝ := ell.toLinearMap.comp q
      have hphiN : ‖phi.toContinuousLinearMap‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro A
        change ‖ell (q A)‖ ≤ 1 * ‖A‖
        calc
          ‖ell (q A)‖ ≤ ‖ell‖ * ‖q A‖ := ell.le_opNorm _
          _ ≤ 1 * ‖A‖ := by
            rw [hellN, one_mul, one_mul]
            exact Submodule.Quotient.norm_mk_le W A
      obtain ⟨H, hH, hHN, _⟩ := hRep phi
      have hAdmissible : H ∈ {H : S | trN H ≤ 1 ∧
          ∀ G : WidthMatrix d, G ∈ V → widthTracePairing G (H : WidthMatrix d) = 0} := by
        refine ⟨hHN.symm.trans_le hphiN, ?_⟩
        intro G hG
        let g : S := ⟨G, hV G hG⟩
        have hg0 : q g = 0 := (Submodule.Quotient.mk_eq_zero W).2 hG
        calc
          widthTracePairing G (H : WidthMatrix d) = phi g := (hH g).symm
          _ = 0 := by change ell (q g) = 0; rw [hg0, map_zero]
      have hpF : widthTracePairing F (H : WidthMatrix d) = ‖q f‖ :=
        (hH f).symm.trans hellf
      calc
        sInf D = ‖q f‖ := hqnorm.symm
        _ = |widthTracePairing F (H : WidthMatrix d)| := by
          rw [hpF]
          exact (abs_of_nonneg (norm_nonneg (q f))).symm
        _ ≤ sSup U := le_csSup hUbdd ⟨H, hAdmissible, rfl⟩
  · exact csSup_le hUne (fun x hx => le_csInf hDne (hbound x hx))
  /- @proof-region region.target-node.session.c5b87b3b3f1ab5d7 end -/

end Statlib.Imported

