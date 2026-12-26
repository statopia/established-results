import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_2441295383_987d8996_88ee6da9
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.ProvedNodes.Node_4389967_c29b3cef_b716fbcd

namespace PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21
open Theorem21

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Theorem21 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Theorem21))
open _root_.PaperProofTasks.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Statlib.Imported.Theorem21

set_option autoImplicit false in
theorem measurable_ordered_basis_e3052390 : ∀ (n : ℕ) (hn : 1 ≤ n),
    ∃ (D : Matrix (Fin n) (Fin n) ℝ → (Fin n → ℝ))
      (Q : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ),
      Measurable D ∧ Measurable Q ∧
        ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm → OrderedEigenbasis B (D B) (Q B) := by
  /- @proof-region region.target-node.session.c3c7a4c73a3054d3 begin -/
  classical
  intro n hn
  let M := Matrix (Fin n) (Fin n) ℝ
  let S : M → M := fun B i j => (B i j + B j i) / 2
  have hS (B : M) : (S B).IsSymm := by
    change (S B)ᵀ = S B
    ext i j
    change (B j i + B i j) / 2 = (B i j + B j i) / 2
    rw [add_comm]
  have hSid (B : M) (hB : B.IsSymm) : S B = B := by
    ext i j
    change (B i j + B j i) / 2 = B i j
    have hij : B j i = B i j := congrArg (fun A : M => A i j) hB
    rw [hij]
    ring
  let X := {B : M // B.IsSymm}
  let L (B : X) (j : Fin n) : ℝ :=
    (Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm B.property).eigenvalues₀
      (Fin.cast (Fintype.card_fin n).symm j)
  have hentry (i j : Fin n) : Continuous (fun B : M => B i j) :=
    (continuous_apply j).comp (continuous_apply i)
  have hSc : Continuous S := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact ((hentry i j).add (hentry j i)).div_const 2
  let s : M → X := fun B => ⟨S B, hS B⟩
  have hsc : Continuous s := hSc.subtype_mk hS
  have hL : Continuous L := by
    apply continuous_pi
    intro j
    apply continuous_iff_seqContinuous.mpr
    intro u B hu
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun k => dist_nonneg)
    · intro k
      change dist (L (u k) j) (L B j) ≤ ‖(u k : M) - (B : M)‖
      rw [dist_eq_norm, Real.norm_eq_abs]
      exact statopia_math_node_2441295383_987d8996 n hn (u k) B
        (u k).property B.property j
    · apply Statlib.StatFoundation.Convergence.tendsto_matrix_l2_opNorm_sub_zero_of_forall_entries_real
      intro i l
      exact ((hentry i l).comp continuous_subtype_val).continuousAt.tendsto.comp hu
  have htrans : Continuous (fun A : M => Aᵀ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact hentry j i
  have hdiag : Continuous (Matrix.diagonal : (Fin n → ℝ) → M) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    by_cases hij : i = j
    · simpa only [Matrix.diagonal_apply, hij, if_true] using
        (continuous_apply i : Continuous (fun v : Fin n → ℝ => v i))
    · simpa only [Matrix.diagonal_apply, hij, if_false] using
        (continuous_const : Continuous (fun _ : Fin n → ℝ => (0 : ℝ)))
  let R : Set (X × M) := {p | p.2ᵀ * p.2 = 1 ∧ (p.1 : M) =
    p.2 * Matrix.diagonal (L p.1) * p.2ᵀ}
  have hR : IsClosed R := by
    have hcQ : Continuous (fun p : X × M => p.2ᵀ) := htrans.comp continuous_snd
    have hcL : Continuous (fun p : X × M => Matrix.diagonal (L p.1)) :=
      hdiag.comp (hL.comp continuous_fst)
    exact (isClosed_eq (hcQ.mul continuous_snd) continuous_const).inter
      (isClosed_eq (continuous_subtype_val.comp continuous_fst)
        ((continuous_snd.mul hcL).mul hcQ))
  have hbox (Q : M) (hQ : Qᵀ * Q = 1) (i j : Fin n) : Q i j ∈ Set.Icc (-1 : ℝ) 1 := by
    have hsum : (∑ k : Fin n, Q k j * Q k j) = 1 := by
      have hh := congrArg (fun A : M => A j j) hQ
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using hh
    have hterm : Q i j * Q i j ≤ ∑ k : Fin n, Q k j * Q k j :=
      Finset.single_le_sum (f := fun k : Fin n => Q k j * Q k j)
        (fun k _ => mul_self_nonneg (Q k j)) (Finset.mem_univ i)
    rw [hsum] at hterm
    rw [Set.mem_Icc]
    constructor <;> nlinarith
  have hF (x : X) : ∃ Q : M, (∀ i j : Fin n, Q i j ∈ Set.Icc (-1 : ℝ) 1) ∧ (x, Q) ∈ R := by
    let h := Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm x.property
    let U : M := h.eigenvectorUnitary
    have hUo : Uᵀ * U = 1 := by
      have hh := Unitary.star_mul_self_of_mem h.eigenvectorUnitary.property
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
        using hh
    have hUd : (x : M) = U * Matrix.diagonal h.eigenvalues * Uᵀ := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
        Function.id_comp] using h.spectral_theorem
    let e₀ : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (by simp)
    let e : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e₀
    have hLx (j : Fin n) : h.eigenvalues (e j) = L x j := by
      unfold Matrix.IsHermitian.eigenvalues
      change h.eigenvalues₀ (e₀.symm (e₀ (Fin.cast (Fintype.card_fin n).symm j))) =
        h.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm j)
      rw [e₀.symm_apply_apply]
    let Q : M := fun i j => U i (e j)
    have hQ : Qᵀ * Q = 1 := by
      ext i j
      have hh := congrArg (fun A : M => A (e i) (e j)) hUo
      change (∑ k : Fin n, U k (e i) * U k (e j)) = (1 : M) (e i) (e j) at hh
      change (∑ k : Fin n, U k (e i) * U k (e j)) = (1 : M) i j
      rw [hh, Matrix.one_apply (i := e i) (j := e j), Matrix.one_apply (i := i) (j := j)]
      have heq : e i = e j ↔ i = j := ⟨fun hij => e.injective hij, congrArg e⟩
      simp only [heq]
    refine ⟨Q, hbox Q hQ, hQ, ?_⟩
    change (x : M) = Q * Matrix.diagonal (L x) * Qᵀ
    calc
      (x : M) = U * Matrix.diagonal h.eigenvalues * Uᵀ := hUd
      _ = Q * Matrix.diagonal (L x) * Qᵀ := by
        ext i j
        have hUi (k : Fin n) : (U * Matrix.diagonal h.eigenvalues) i k =
            U i k * h.eigenvalues k := Matrix.mul_diagonal h.eigenvalues U i k
        have hQi (k : Fin n) : (Q * Matrix.diagonal (L x)) i k =
            Q i k * L x k := Matrix.mul_diagonal (L x) Q i k
        simp only [Matrix.mul_apply (M := U * Matrix.diagonal h.eigenvalues),
          Matrix.mul_apply (M := Q * Matrix.diagonal (L x)), Matrix.transpose_apply, hUi, hQi]
        simp only [Q, ← hLx]
        exact (e.sum_comp (fun k => (U i k * h.eigenvalues k) * U j k)).symm
  obtain ⟨q, hq, hqR⟩ := measurable_section_fin_matrix_closed_box_c29b3cef n R hR hF
  refine ⟨L ∘ s, q ∘ s, hL.measurable.comp hsc.measurable, hq.comp hsc.measurable, ?_⟩
  intro B hB
  have hsB : s B = (⟨B, hB⟩ : X) := Subtype.ext (hSid B hB)
  change OrderedEigenbasis B (L (s B)) (q (s B))
  rw [hsB]
  let x : X := ⟨B, hB⟩
  have hp := (hqR x).2
  change (q x)ᵀ * q x = 1 ∧ B = q x * Matrix.diagonal (L x) * (q x)ᵀ at hp
  refine ⟨?_, hp.1, hp.2⟩
  intro i j hij
  exact (Statlib.HighDim.CovarianceMatrix.real_isHermitian_of_isSymm hB).eigenvalues₀_antitone
    ((Fin.cast_le_cast _).mpr hij)
  /- @proof-region region.target-node.session.c3c7a4c73a3054d3 end -/

end Statlib.Imported

