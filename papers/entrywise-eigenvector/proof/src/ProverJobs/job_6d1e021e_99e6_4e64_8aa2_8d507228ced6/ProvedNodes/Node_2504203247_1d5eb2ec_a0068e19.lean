import Lean
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Vocabulary
import ProverJobs.job_6d1e021e_99e6_4e64_8aa2_8d507228ced6.Base

import Statlib.HighDim.MatrixAnalysis.SingularValueProperties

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
theorem statopia_math_node_2504203247_1d5eb2ec : ∀ {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n)
    (X Y : Matrix (Fin n) (Fin r) ℝ)
    (hX : Xᵀ * X = 1) (hY : Yᵀ * Y = 1)
    (theta : Fin r → ℝ) (hOrdered : Monotone theta)
    (hRange : ∀ i : Fin r, theta i ∈ Set.Icc (0 : ℝ) (Real.pi / 2))
    (hCanonical :
      ∃ U V : Matrix (Fin n) (Fin r) ℝ,
        Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
        ∀ i : Fin r,
          U.col i ∈ Set.range X.mulVec ∧ V.col i ∈ Set.range Y.mulVec ∧
          dotProduct (U.col i) (V.col i) = Real.cos (theta i) ∧
          ∀ (x y : Fin n → ℝ),
            x ∈ Set.range X.mulVec → y ∈ Set.range Y.mulVec →
            rowNorm x = 1 → rowNorm y = 1 →
            (∀ j : Fin r, j < i → dotProduct x (U.col j) = 0) →
            (∀ j : Fin r, j < i → dotProduct y (V.col j) = 0) →
            dotProduct x y ≤ dotProduct (U.col i) (V.col i)),
    ∀ i : Fin (min r r),
      Statlib.HighDim.MatrixAnalysis.singularValues (Xᵀ * Y) i =
        Real.cos (theta (Fin.cast (min_self r) i)) := by
  /- @proof-region region.external.335799ebbcddfb874a9a9c6ff40f4d2b begin -/
  intro n r hr hrn X Y hX hY theta hOrdered hRange hCanonical
  obtain ⟨U, V, hU, hV, hmax⟩ := hCanonical
  have hdot : ∀ (M : Matrix (Fin n) (Fin r) ℝ), Mᵀ * M = 1 →
      ∀ i j, dotProduct (M.col i) (M.col j) = if i = j then 1 else 0 := by
    intro M hM i j
    have h := congrArg (fun N : Matrix (Fin r) (Fin r) ℝ => N i j) hM
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.col, dotProduct] using h
  have hnorm : ∀ x : Fin n → ℝ, dotProduct x x = 1 → rowNorm x = 1 := by
    intro x hx
    have he : (∑ j : Fin n, x j ^ 2) = 1 := by simpa [dotProduct, pow_two] using hx
    simp [rowNorm, he]
  have hcos : ∀ i, 0 ≤ Real.cos (theta i) := by
    intro i
    apply Real.cos_nonneg_of_mem_Icc
    exact ⟨by linarith [(hRange i).1, Real.pi_pos], (hRange i).2⟩
  have hscalar : ∀ c d : ℝ, 0 ≤ c →
      (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → a*c + b*d ≤ c) → d = 0 := by
    intro c d hc h
    by_contra hd
    let s := Real.sqrt (c ^ 2 + d ^ 2)
    have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
    have he : (c / s) ^ 2 + (d / s) ^ 2 = 1 := by
      field_simp [hs.ne']
      linarith only [hs2]
    have hh := h (c / s) (d / s) he
    have hh' : (c ^ 2 + d ^ 2) / s ≤ c := by convert hh using 1 <;> ring
    have hb := (div_le_iff₀ hs).mp hh'
    rw [← hs2] at hb
    have hsc : s ≤ c := by
      by_contra hn
      have := mul_pos hs (sub_pos.mpr (lt_of_not_ge hn))
      nlinarith
    have := mul_nonneg (sub_nonneg.mpr hsc) (show 0 ≤ c + s by positivity)
    nlinarith [sq_pos_of_ne_zero hd]
  have hunit : ∀ (M : Matrix (Fin n) (Fin r) ℝ), Mᵀ * M = 1 →
      ∀ i, rowNorm (M.col i) = 1 := by
    intro M hM i
    apply hnorm
    simpa using hdot M hM i i
  have hmix : ∀ (M : Matrix (Fin n) (Fin r) ℝ), Mᵀ * M = 1 →
      ∀ i j : Fin r, i < j → ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      rowNorm (a • M.col i + b • M.col j) = 1 ∧
        ∀ k : Fin r, k < i → dotProduct (a • M.col i + b • M.col j) (M.col k) = 0 := by
    intro M hM i j hij a b hab
    constructor
    · apply hnorm
      simpa [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        hdot M hM, hij.ne, hij.ne', pow_two] using hab
    · intro k hk
      simp [add_dotProduct, smul_dotProduct, hdot M hM, hk.ne', (hk.trans hij).ne']
  have hmem : ∀ (M : Matrix (Fin n) (Fin r) ℝ) (u v : Fin n → ℝ),
      u ∈ Set.range M.mulVec → v ∈ Set.range M.mulVec → ∀ a b : ℝ,
        a • u + b • v ∈ Set.range M.mulVec := by
    intro M u v hu hv a b
    obtain ⟨p, rfl⟩ := hu
    obtain ⟨q, rfl⟩ := hv
    exact ⟨a • p + b • q, by rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]⟩
  have hoff1 : ∀ i j : Fin r, i < j → dotProduct (U.col j) (V.col i) = 0 := by
    intro i j hij
    apply hscalar (Real.cos (theta i)) _ (hcos i)
    intro a b hab
    obtain ⟨hn, ho⟩ := hmix U hU i j hij a b hab
    have hb := (hmax i).2.2.2 (a • U.col i + b • U.col j) (V.col i)
      (hmem X _ _ (hmax i).1 (hmax j).1 a b) (hmax i).2.1 hn (hunit V hV i) ho
      (by intro k hk; simp [hdot V hV, hk.ne'])
    simpa [add_dotProduct, smul_dotProduct, (hmax i).2.2.1] using hb
  have hoff2 : ∀ i j : Fin r, i < j → dotProduct (U.col i) (V.col j) = 0 := by
    intro i j hij
    apply hscalar (Real.cos (theta i)) _ (hcos i)
    intro a b hab
    obtain ⟨hn, ho⟩ := hmix V hV i j hij a b hab
    have hb := (hmax i).2.2.2 (U.col i) (a • V.col i + b • V.col j)
      (hmax i).1 (hmem Y _ _ (hmax i).2.1 (hmax j).2.1 a b) (hunit U hU i) hn
      (by intro k hk; simp [hdot U hU, hk.ne']) ho
    simpa [dotProduct_add, dotProduct_smul, (hmax i).2.2.1] using hb
  have hdiag : Uᵀ * V = Matrix.diagonal (fun i => Real.cos (theta i)) := by
    ext i j
    change dotProduct (U.col i) (V.col j) = _
    rcases lt_trichotomy i j with h | rfl | h
    · simpa [Matrix.diagonal_apply, h.ne] using hoff2 i j h
    · simpa using (hmax i).2.2.1
    · simpa [Matrix.diagonal_apply, h.ne'] using hoff1 j i h
  have hproj : ∀ (T M : Matrix (Fin n) (Fin r) ℝ), Tᵀ * T = 1 →
      (∀ i, M.col i ∈ Set.range T.mulVec) → T * (Tᵀ * M) = M := by
    intro T M hT hM
    ext k i
    obtain ⟨a, ha⟩ := hM i
    have he : (T * (Tᵀ * M)).col i = M.col i := by
      change T.mulVec ((Tᵀ).mulVec (M.col i)) = M.col i
      rw [← ha, Matrix.mulVec_mulVec a, hT, Matrix.one_mulVec]
    exact congrFun he k
  let P := Xᵀ * U
  let Q := Yᵀ * V
  have hp : X * P = U := hproj X U hX (fun i => (hmax i).1)
  have hq : Y * Q = V := hproj Y V hY (fun i => (hmax i).2.1)
  have horth : ∀ (T M : Matrix (Fin n) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ),
      Tᵀ * T = 1 → Mᵀ * M = 1 → T * B = M → Bᵀ * B = 1 := by
    intro T M B hT hM hb
    rw [← hb, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ T B, hT, one_mul] at hM
    exact hM
  have hp' : Pᵀ * P = 1 := horth X U P hX hU hp
  have hq' : Qᵀ * Q = 1 := horth Y V Q hY hV hq
  have hp'' : P * Pᵀ = 1 := mul_eq_one_comm.mp hp'
  have hq'' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hq'
  let D : Matrix (Fin r) (Fin r) ℝ := Matrix.diagonal (fun i => Real.cos (theta i))
  have hD : Pᵀ * (Xᵀ * Y) * Q = D := by
    calc
      _ = (X * P)ᵀ * (Y * Q) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Uᵀ * V := by rw [hp, hq]
      _ = D := hdiag
  have hC : Xᵀ * Y = P * D * Qᵀ := by
    have he := congrArg (fun B : Matrix (Fin r) (Fin r) ℝ => P * B * Qᵀ) hD
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc Q Qᵀ, hq'', Matrix.mul_one,
      ← Matrix.mul_assoc P Pᵀ, hp'', one_mul] using he
  have hanti : Antitone (fun i : Fin r => Real.cos (theta i)) := by
    have hh : ∀ i, theta i ∈ Set.Icc (0 : ℝ) Real.pi := fun i =>
      ⟨(hRange i).1, by linarith [(hRange i).2, Real.pi_pos]⟩
    intro i j hij
    exact Real.strictAntiOn_cos.antitoneOn (hh i) (hh j) (hOrdered hij)
  let C := Xᵀ * Y
  let g : Fin r → ℝ := fun i => Real.cos (theta i) * Real.cos (theta i)
  have hDt : Dᵀ = D := by
    ext i j
    change D j i = D i j
    by_cases hij : i = j
    · subst j; rfl
    · simp [D, hij, Ne.symm hij]
  have hgram : Cᵀ * C = Q * (Matrix.diagonal g) * Qᵀ := by
    change (Xᵀ * Y)ᵀ * (Xᵀ * Y) = _
    rw [hC]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDt]
    have he : D * D = Matrix.diagonal g := Matrix.diagonal_mul_diagonal _ _
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ P, hp', one_mul,
      ← Matrix.mul_assoc D D, he]
  have hchar : (Cᵀ * C).charpoly = (Matrix.diagonal g).charpoly := by
    rw [hgram, Matrix.charpoly_mul_comm (Q * Matrix.diagonal g) Qᵀ,
      ← Matrix.mul_assoc, hq', one_mul]
  have hg : Antitone g := by
    intro i j hij
    exact mul_le_mul (hanti hij) (hanti hij) (hcos j) (hcos i)
  have hH : (Cᵀ * C).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self C
  have hroots : (Cᵀ * C).charpoly.roots = Finset.univ.val.map g := by
    rw [hchar, Matrix.charpoly_diagonal]
    have he := Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map g)
    rw [Multiset.map_map] at he
    rw [Finset.prod_map_val] at he
    exact he
  have hlist : List.ofFn hH.eigenvalues₀ = List.ofFn g := by
    have he := hH.sort_roots_charpoly_eq_eigenvalues₀
    rw [hroots, Multiset.map_map] at he
    have hrg : (RCLike.re : ℝ → ℝ) ∘ g = g := funext fun _ => RCLike.re_to_real
    rw [hrg, Fin.univ_val_map] at he
    rw [← he]
    let l := List.ofFn g
    let rel : ℝ → ℝ → Prop := fun x y => x ≥ y
    change ((l : Multiset ℝ).sort rel) = l
    apply List.Perm.eq_of_pairwise (fun a b _ _ hab hba => le_antisymm hba hab)
    · exact Multiset.pairwise_sort _ _
    · exact List.sortedGE_iff_pairwise.mp (List.sortedGE_ofFn_iff.mpr hg)
    · exact Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)
  have heig : ∀ k : Fin (Fintype.card (Fin r)),
      hH.eigenvalues₀ k = g (Fin.cast (Fintype.card_fin r) k) := by
    intro k
    have he := congrArg (fun l : List ℝ => l[(k : ℕ)]?) hlist
    have hk : (k : ℕ) < r := (Fin.cast (Fintype.card_fin r) k).isLt
    simpa [hk, List.getElem_ofFn] using he
  intro i
  rw [Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary]
  unfold Statlib.HighDim.Vocabulary.singularValues
  change Real.sqrt (hH.eigenvalues₀ _) = _
  rw [heig]
  have hidx : Fin.cast (Fintype.card_fin r)
      (Fin.cast (Fintype.card_fin r).symm (Fin.castLE (min_le_right r r) i)) =
      Fin.cast (min_self r) i := Fin.ext rfl
  rw [hidx]
  exact Real.sqrt_mul_self (hcos _)
  /- @proof-region region.external.335799ebbcddfb874a9a9c6ff40f4d2b end -/

end Statlib.Imported

