import Lean
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Vocabulary
import ProverJobs.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Base

import Mathlib.Analysis.Matrix.Spectrum

namespace PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb
open Filter MeasureTheory ProbabilityTheory Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_139ef45a_aa41_4f44_b04d_ba523bb9e2bb.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_683227645_e633a192 : ∀ (n : ℕ) (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (i : Fin n),
    let rank : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
    |(hA.add hB).eigenvalues₀ rank - hA.eigenvalues₀ rank| ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B‖ := by
  /- @proof-region region.external.1203279b73bb88ff36ed9def81c3c6b3 begin -/
  classical
  intro n hn A B hA hB i
  dsimp only
  let r : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm i
  change |(hA.add hB).eigenvalues₀ r - hA.eigenvalues₀ r| ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B‖
  let V := EuclideanSpace ℂ (Fin n)
  have intersection (S T : Submodule ℂ V)
      (h : Module.finrank ℂ V < Module.finrank ℂ S + Module.finrank ℂ T) :
      ∃ x : V, x ≠ 0 ∧ x ∈ S ∧ x ∈ T := by
    by_contra hnz
    have he : S ⊓ T = ⊥ := by
      apply le_antisymm _ bot_le
      intro x hx
      change x = 0
      by_contra hx0
      exact hnz ⟨x, hx0, hx.1, hx.2⟩
    have hd := Submodule.finrank_sup_add_finrank_inf_eq S T
    rw [he] at hd
    have hb := Submodule.finrank_mono (show S ⊔ T ≤ ⊤ from le_top)
    simp at hd hb
    omega
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  let J := Fin (Fintype.card (Fin n))
  let symm (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) :=
    Matrix.isHermitian_iff_isSymmetric.mp hM
  let dim : Module.finrank ℂ V = Fintype.card (Fin n) := finrank_euclideanSpace
  let basis (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) : OrthonormalBasis J ℂ V :=
    (symm M hM).eigenvectorBasis dim
  have eig (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (j : J) :
      L M (basis M hM j) = (hM.eigenvalues₀ j : ℂ) • basis M hM j := by
    change (↑(L M) : V →ₗ[ℂ] V) _ = _
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact (symm M hM).apply_eigenvectorBasis dim j
  let part (b : OrthonormalBasis J ℂ V) (s : Finset J) : Submodule ℂ V :=
    Submodule.span ℂ (Set.range (fun j : s => b (j : J)))
  have indep (b : OrthonormalBasis J ℂ V) (s : Finset J) :
      LinearIndependent ℂ (fun j : s => b (j : J)) :=
    b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
  let partBasis (b : OrthonormalBasis J ℂ V) (s : Finset J) : Module.Basis s ℂ (part b s) :=
    Module.Basis.span (indep b s)
  have partDim (b : OrthonormalBasis J ℂ V) (s : Finset J) :
      Module.finrank ℂ (part b s) = s.card := by
    rw [Module.finrank_eq_card_basis (partBasis b s), Fintype.card_coe]
  have expansion (b : OrthonormalBasis J ℂ V) (s : Finset J) (x : V) (hx : x ∈ part b s) :
      ∃ a : s → ℂ, (∑ j : s, a j • b (j : J)) = x := by
    let u : part b s := ⟨x, hx⟩
    let bs := partBasis b s
    refine ⟨fun j => bs.repr u j, ?_⟩
    have he := congrArg (fun z : part b s => (z : V)) (bs.sum_repr u)
    change (↑(∑ j : s, bs.repr u j • bs j) : V) = x at he
    simp only [Submodule.coe_sum, Submodule.coe_smul] at he
    have hbs (j : s) : (↑(bs j) : V) = b (j : J) := Module.Basis.span_apply (indep b s) j
    simpa only [hbs] using he
  have weighted (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
      (s : Finset J) (x : V) (hx : x ∈ part (basis M hM) s) :
      ∃ w : s → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = ‖x‖ ^ 2 ∧
        (inner ℂ x (L M x)).re = ∑ j : s, hM.eigenvalues₀ (j : J) * w j := by
    obtain ⟨a, ha⟩ := expansion (basis M hM) s x hx
    let v : s → V := fun j => basis M hM (j : J)
    have ho : Orthonormal ℂ v :=
      (basis M hM).orthonormal.comp Subtype.val Subtype.val_injective
    change (∑ j : s, a j • v j) = x at ha
    have hL : L M x = ∑ j : s, (a j * (hM.eigenvalues₀ (j : J) : ℂ)) • v j := by
      rw [← ha, map_sum (L M)]
      have hv (j : s) : L M (v j) = (hM.eigenvalues₀ (j : J) : ℂ) • v j := eig M hM j
      simp only [map_smul (L M), hv, smul_smul]
    refine ⟨fun j => Complex.normSq (a j), fun j => Complex.normSq_nonneg _, ?_, ?_⟩
    · have hs : inner ℂ x x = ∑ j : s, (starRingEnd ℂ) (a j) * a j := by
        rw [← ha, ho.inner_sum]
      have hterm (j : s) : (starRingEnd ℂ) (a j) * a j = (Complex.normSq (a j) : ℂ) :=
        (mul_comm _ _).trans (Complex.mul_conj _)
      rw [inner_self_eq_norm_sq_to_K] at hs
      change (‖x‖ : ℂ) ^ 2 = _ at hs
      rw [← Complex.ofReal_pow] at hs
      simpa only [hterm, Complex.re_sum, Complex.ofReal_re] using
        (congrArg Complex.re hs).symm
    · have hs : inner ℂ x (L M x) =
          ∑ j : s, (starRingEnd ℂ) (a j) * (a j * (hM.eigenvalues₀ (j : J) : ℂ)) := by
        calc
          _ = inner ℂ (∑ j : s, a j • v j)
              (∑ j : s, (a j * (hM.eigenvalues₀ (j : J) : ℂ)) • v j) := by rw [ha, hL]
          _ = _ := ho.inner_sum _ _ Finset.univ
      have hterm (j : s) : (starRingEnd ℂ) (a j) * (a j * (hM.eigenvalues₀ (j : J) : ℂ)) =
          ((hM.eigenvalues₀ (j : J) * Complex.normSq (a j) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, ← Complex.mul_conj]
        ring
      simpa only [hterm, Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re hs
  have upper (X Y : Matrix (Fin n) (Fin n) ℂ) (hX : X.IsHermitian) (hY : Y.IsHermitian) :
      hY.eigenvalues₀ r - hX.eigenvalues₀ r ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Y - X)‖ := by
    let S := part (basis X hX) (Finset.Ici r)
    let T := part (basis Y hY) (Finset.Iic r)
    have hdim : Module.finrank ℂ V < Module.finrank ℂ S + Module.finrank ℂ T := by
      change Module.finrank ℂ V < Module.finrank ℂ (part (basis X hX) (Finset.Ici r)) +
        Module.finrank ℂ (part (basis Y hY) (Finset.Iic r))
      rw [dim, partDim, partDim, Fin.card_Ici, Fin.card_Iic]
      have hr := r.isLt
      omega
    obtain ⟨x, hx, hxS, hxT⟩ := intersection S T hdim
    obtain ⟨wx, hwx, hxnorm, hqx⟩ := weighted X hX (Finset.Ici r) x hxS
    obtain ⟨wy, hwy, hynorm, hqy⟩ := weighted Y hY (Finset.Iic r) x hxT
    have hxle : (inner ℂ x (L X x)).re ≤ hX.eigenvalues₀ r * ‖x‖ ^ 2 := by
      rw [hqx, ← hxnorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (hX.eigenvalues₀_antitone (Finset.mem_Ici.mp j.property)) (hwx j)
    have hyle : hY.eigenvalues₀ r * ‖x‖ ^ 2 ≤ (inner ℂ x (L Y x)).re := by
      rw [hqy, ← hynorm, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (hY.eigenvalues₀_antitone (Finset.mem_Iic.mp j.property)) (hwy j)
    have hdiff : (inner ℂ x (L (Y - X) x)).re =
        (inner ℂ x (L Y x)).re - (inner ℂ x (L X x)).re := by
      rw [map_sub L, ContinuousLinearMap.sub_apply, inner_sub_right, Complex.sub_re]
    have hop : (inner ℂ x (L (Y - X) x)).re ≤ ‖L (Y - X)‖ * ‖x‖ ^ 2 := by
      calc
        _ ≤ ‖inner ℂ x (L (Y - X) x)‖ := Complex.re_le_norm _
        _ ≤ ‖x‖ * ‖L (Y - X) x‖ := norm_inner_le_norm x _
        _ ≤ ‖x‖ * (‖L (Y - X)‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left ((L (Y - X)).le_opNorm x) (norm_nonneg x)
        _ = _ := by ring
    change _ ≤ ‖L (Y - X)‖
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hx))
    rw [sub_mul]
    linarith only [hxle, hyle, hop, hdiff]
  rw [abs_sub_le_iff]
  constructor
  · have hu := upper A (A + B) hA (hA.add hB)
    rwa [add_sub_cancel_left] at hu
  · have hu := upper (A + B) A (hA.add hB) hA
    have hh : A - (A + B) = -B := by abel
    change _ ≤ ‖L (A - (A + B))‖ at hu
    rwa [hh, map_neg L, norm_neg] at hu
  /- @proof-region region.external.1203279b73bb88ff36ed9def81c3c6b3 end -/

end Statlib.Imported

