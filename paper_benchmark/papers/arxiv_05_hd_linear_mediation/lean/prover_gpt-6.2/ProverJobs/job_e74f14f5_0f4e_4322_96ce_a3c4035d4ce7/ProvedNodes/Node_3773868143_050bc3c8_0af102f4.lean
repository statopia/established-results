import Lean
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Vocabulary
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Base
import ProverJobs.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.ExternalNodes.Node_f73a504db8e9454db3de

namespace PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31
open Mediation31

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Mediation31 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Mediation31))
open _root_.PaperProofTasks.job_e74f14f5_0f4e_4322_96ce_a3c4035d4ce7.Statlib.Imported.Mediation31

set_option autoImplicit false in
theorem wishart_k_spectral_bridge_050bc3c8 : ∀ (kappa : ℝ) (hkappa : 0 < kappa),
    ∃ phi : BoundedContinuousFunction NNReal ℝ,
      (∀ x : NNReal, phi x = (x : ℝ) / ((x : ℝ) + kappa) ^ (2 : ℕ)) ∧
      (∀ (n p : ℕ) (L : Matrix (Fin n) (Fin p) ℝ),
        let S := _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.sampleCovariance L
        let G := (S + kappa • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
        _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.spectralFunction phi L = G * S * G) ∧
      (∀ (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ), S.PosSemidef →
        let G := (S + kappa • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) (G * S * G)‖ ≤ (4 * kappa)⁻¹) := by
  /- @proof-region region.target-node.session.17c9ccc7dfdd6442 begin -/
  intro kappa hkappa
  have hb (x : ℝ) (hx : 0 ≤ x) : ‖x / (x + kappa) ^ (2 : ℕ)‖ ≤ (4 * kappa)⁻¹ := by
    have hd : 0 < (x + kappa) ^ (2 : ℕ) := pow_pos (by linarith) _
    have hc : 0 < 4 * kappa := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hx hd.le), inv_eq_one_div]
    apply (div_le_div_iff₀ hd hc).2
    nlinarith [sq_nonneg (x - kappa)]
  let phi : BoundedContinuousFunction NNReal ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x : NNReal => (x : ℝ) / ((x : ℝ) + kappa) ^ (2 : ℕ))
      (by
        apply continuous_subtype_val.div ((continuous_subtype_val.add continuous_const).pow 2)
        intro x
        exact pow_ne_zero _ (ne_of_gt (add_pos_of_nonneg_of_pos x.property hkappa)))
      ((4 * kappa)⁻¹) (fun x => hb x x.property)
  have hphi (x : NNReal) : phi x = (x : ℝ) / ((x : ℝ) + kappa) ^ (2 : ℕ) := rfl
  have hdiag (p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosSemidef) :
      let G := (S + kappa • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹
      G * S * G =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hS.isHermitian.eigenvectorUnitary
          (Matrix.diagonal (fun i => hS.isHermitian.eigenvalues i /
            (hS.isHermitian.eigenvalues i + kappa) ^ (2 : ℕ))) := by
    dsimp only
    let E := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) hS.isHermitian.eigenvectorUnitary
    let l := hS.isHermitian.eigenvalues
    have hs : S = E (Matrix.diagonal l) := hS.isHermitian.spectral_theorem
    have hshift : S + kappa • (1 : Matrix (Fin p) (Fin p) ℝ) =
        E (Matrix.diagonal (fun i => l i + kappa)) := by
      calc
        _ = E (Matrix.diagonal l) + kappa • E (1 : Matrix (Fin p) (Fin p) ℝ) := by rw [hs, map_one]
        _ = E (Matrix.diagonal l + kappa • (1 : Matrix (Fin p) (Fin p) ℝ)) := by rw [map_add, map_smul]
        _ = _ := by
          rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_add]
          congr 2
          funext i
          change l i + kappa * 1 = l i + kappa
          rw [mul_one]
    have hne (i : Fin p) : l i + kappa ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (hS.eigenvalues_nonneg i) hkappa)
    have hg : (S + kappa • (1 : Matrix (Fin p) (Fin p) ℝ))⁻¹ =
        E (Matrix.diagonal (fun i => (l i + kappa)⁻¹)) := by
      apply Matrix.inv_eq_left_inv
      rw [hshift, ← map_mul, Matrix.diagonal_mul_diagonal]
      simp only [inv_mul_cancel₀ (hne _), Matrix.diagonal_one, map_one]
    calc
      _ = E (Matrix.diagonal (fun i => (l i + kappa)⁻¹)) * E (Matrix.diagonal l) *
          E (Matrix.diagonal (fun i => (l i + kappa)⁻¹)) := by rw [hg, ← hs]
      _ = E (Matrix.diagonal (fun i => l i / (l i + kappa) ^ (2 : ℕ))) := by
        rw [← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 2
        funext i
        field_simp [hne i]
        <;> ring
  refine ⟨phi, hphi, ?_, ?_⟩
  · intro n p L
    let S := _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.sampleCovariance L
    have hS : S.PosSemidef := by
      simpa only [S, _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.sampleCovariance,
        Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_conjTranspose_mul_self L).smul
          (a := (n : ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg n))
    let f := _root_.PaperProofTasks.job_paper_a4a7bcc5340e4e499c8f263cf64a53f0.Statlib.Imported.WishartD5.extendNonneg phi
    change hS.isHermitian.cfc f = (S + kappa • 1)⁻¹ * S * (S + kappa • 1)⁻¹
    rw [hdiag p S hS]
    unfold Matrix.IsHermitian.cfc
    congr 2
    funext i
    change phi ⟨max (hS.isHermitian.eigenvalues i) 0, le_max_right _ _⟩ = _
    rw [hphi]
    change max (hS.isHermitian.eigenvalues i) 0 / (max (hS.isHermitian.eigenvalues i) 0 + kappa) ^ 2 = _
    rw [max_eq_left (hS.eigenvalues_nonneg i)]
  · intro p S hS
    exact open scoped Matrix.Norms.L2Operator in by
      dsimp only
      rw [hdiag p S hS, Matrix.l2_opNorm_toEuclideanCLM]
      let U := hS.isHermitian.eigenvectorUnitary
      let d : Fin p → ℝ := fun i => hS.isHermitian.eigenvalues i /
        (hS.isHermitian.eigenvalues i + kappa) ^ (2 : ℕ)
      change ‖Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) U (Matrix.diagonal d)‖ ≤ _
      have hC : 0 ≤ (4 * kappa)⁻¹ := by positivity
      have hd : ‖Matrix.diagonal d‖ ≤ (4 * kappa)⁻¹ := by
        rw [Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg hC).2 (fun i => hb _ (hS.eigenvalues_nonneg i))
      have hOne : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).2 (fun _ => norm_one.le)
      have hu : ‖(U : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
        have hh := Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix (Fin p) (Fin p) ℝ)
        rw [← Matrix.star_eq_conjTranspose, Unitary.coe_star_mul_self U] at hh
        nlinarith [norm_nonneg (U : Matrix (Fin p) (Fin p) ℝ)]
      have hus : ‖star (U : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
        rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
        exact hu
      rw [Unitary.conjStarAlgAut_apply]
      calc
        _ ≤ ‖(U : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d‖ * ‖star (U : Matrix (Fin p) (Fin p) ℝ)‖ := norm_mul_le _ _
        _ ≤ ‖(U : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal d‖ := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hus (norm_nonneg _)
        _ ≤ ‖(U : Matrix (Fin p) (Fin p) ℝ)‖ * ‖Matrix.diagonal d‖ := norm_mul_le _ _
        _ ≤ ‖Matrix.diagonal d‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ ≤ (4 * kappa)⁻¹ := hd
  /- @proof-region region.target-node.session.17c9ccc7dfdd6442 end -/

end Statlib.Imported

