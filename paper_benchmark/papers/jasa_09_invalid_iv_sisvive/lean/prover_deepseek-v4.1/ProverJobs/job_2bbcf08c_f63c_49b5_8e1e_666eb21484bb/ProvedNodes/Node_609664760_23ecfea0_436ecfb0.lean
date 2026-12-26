import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Vocabulary
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base

namespace PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem lasso_cone_bound_23ecfea0 : ∀ (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (M : Matrix (Fin n) (Fin L) ℝ)
    (y eps : Fin n → ℝ)
    (alphaStar alphaHat : Fin L → ℝ)
    (lam r : ℝ) (hlam : 0 < lam) (hr : 1 < r)
    (s : ℕ) (hs_pos : 1 ≤ s) (hs_le : s ≤ L)
    (h_model : y = M.mulVec alphaStar + eps)
    (h_sparse : supportCard alphaStar ≤ s)
    (h_noise : r * ‖(M.transpose).mulVec eps‖ ≤ lam)
    (h_min : ∀ alpha : Fin L → ℝ,
      (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alphaHat) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq (y - M.mulVec alpha) +
          lam * Statlib.HighDim.Vocabulary.l1Norm alpha)
    (S : Finset (Fin L))
    (hS_card : S.card = s)
    (hS_top : ∀ j : Fin L, j ∉ S → ∀ i : Fin L, i ∈ S →
      |(alphaHat - alphaStar) j| ≤ |(alphaHat - alphaStar) i|),
    Statlib.HighDim.Vocabulary.l1Norm
        (fun j : Fin L => if j ∈ S then 0 else (alphaHat - alphaStar) j) ≤
      (r + 1) / (r - 1) *
        Statlib.HighDim.Vocabulary.l1Norm
          (fun j : Fin L => if j ∈ S then (alphaHat - alphaStar) j else 0) := by
  /- @proof-region region.target-node.session.0b269fed24511251 begin -/
  intro n L hn hL M y eps alphaStar alphaHat lam r hlam hr s hs_pos hs_le h_model h_sparse h_noise h_min S hS_card hS_top
  let h : Fin L → ℝ := fun j => alphaHat j - alphaStar j
  let hplus : Fin L → ℝ := fun j => if j ∈ S then h j else 0
  let hminus : Fin L → ℝ := fun j => if j ∈ S then 0 else h j
  have h_mulVec_h : M.mulVec h = M.mulVec alphaHat - M.mulVec alphaStar := by
    simpa [h] using Matrix.mulVec_sub M alphaHat alphaStar
  have h_epsHat : y - M.mulVec alphaHat = eps - M.mulVec h := by
    rw [h_model, h_mulVec_h]
    abel
  have h_epsStar : y - M.mulVec alphaStar = eps := by
    rw [h_model]
    abel
  have hopt0 := h_min alphaStar
  rw [h_epsHat, h_epsStar] at hopt0
  have hopt : (1 / 2 : ℝ) *
      (Statlib.HighDim.Vocabulary.l2NormSq (eps - M.mulVec h) -
        Statlib.HighDim.Vocabulary.l2NormSq eps) ≤
      lam * (Statlib.HighDim.Vocabulary.l1Norm alphaStar -
        Statlib.HighDim.Vocabulary.l1Norm alphaHat) := by
    linarith
  let b : ℝ := ‖(M.transpose).mulVec eps‖
  have h_left : -b * Statlib.HighDim.Vocabulary.l1Norm h ≤
      (1 / 2 : ℝ) *
        (Statlib.HighDim.Vocabulary.l2NormSq (eps - M.mulVec h) -
          Statlib.HighDim.Vocabulary.l2NormSq eps) := by
    let v : Fin n → ℝ := M.mulVec h
    let q : Fin L → ℝ := (M.transpose).mulVec eps
    have h_vec : Matrix.vecMul eps M = q := by
      ext j
      simp [q, Matrix.vecMul, Matrix.mulVec, Matrix.transpose, dotProduct, mul_comm]
    have h_coord : ∀ j : Fin L, |q j| ≤ b := by
      intro j
      have hj : ‖q j‖ ≤ ‖q‖ := norm_le_pi_norm q j
      simpa [b, q, Real.norm_eq_abs] using hj
    have h_dual_abs : |dotProduct eps v| ≤
        b * Statlib.HighDim.Vocabulary.l1Norm h := by
      have hv : dotProduct eps v = dotProduct q h := by
        rw [Matrix.dotProduct_mulVec, h_vec]
      rw [hv]
      calc
        |dotProduct q h| ≤ ∑ j : Fin L, |q j * h j| := by
          simp only [dotProduct]
          exact Finset.abs_sum_le_sum_abs (fun j : Fin L => q j * h j) Finset.univ
        _ = ∑ j : Fin L, |h j| * |q j| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, mul_comm]
        _ ≤ ∑ j : Fin L, |h j| * b := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (h_coord j) (abs_nonneg _)
        _ = b * ∑ j : Fin L, |h j| := by
          rw [← Finset.sum_mul, mul_comm]
        _ = b * Statlib.HighDim.Vocabulary.l1Norm h := by
          simp only [Statlib.HighDim.Vocabulary.l1Norm]
    have h_l2_nonneg : 0 ≤ Statlib.HighDim.Vocabulary.l2NormSq v := by
      simp only [Statlib.HighDim.Vocabulary.l2NormSq]
      exact Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
    have h_l2_expand : Statlib.HighDim.Vocabulary.l2NormSq (eps - v) -
        Statlib.HighDim.Vocabulary.l2NormSq eps =
        -2 * dotProduct eps v + Statlib.HighDim.Vocabulary.l2NormSq v := by
      simp only [Statlib.HighDim.Vocabulary.l2NormSq, dotProduct]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.sub_apply]
      ring
    have h_half_expand : (1 / 2 : ℝ) *
        (Statlib.HighDim.Vocabulary.l2NormSq (eps - v) -
          Statlib.HighDim.Vocabulary.l2NormSq eps) =
        -dotProduct eps v + (1 / 2 : ℝ) *
          Statlib.HighDim.Vocabulary.l2NormSq v := by
      rw [h_l2_expand]
      ring
    have h_neg_abs : -b * Statlib.HighDim.Vocabulary.l1Norm h ≤
        -|dotProduct eps v| := by
      linarith [h_dual_abs]
    have h_neg_dot : -|dotProduct eps v| ≤ -dotProduct eps v := by
      have hle : dotProduct eps v ≤ |dotProduct eps v| := le_abs_self _
      linarith
    have h_extra : 0 ≤ (1 / 2 : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq v := by
      nlinarith [h_l2_nonneg]
    rw [show eps - M.mulVec h = eps - v from rfl, h_half_expand]
    linarith
  have h_right : Statlib.HighDim.Vocabulary.l1Norm alphaStar -
      Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
      Statlib.HighDim.Vocabulary.l1Norm hplus -
        Statlib.HighDim.Vocabulary.l1Norm hminus := by
    classical
    let U : Finset (Fin L) := Finset.univ
    let A : Finset (Fin L) := Finset.univ.filter (fun j => alphaStar j ≠ 0)
    let f : Fin L → ℝ := fun j => |h j|
    have hA_card_le_S : A.card ≤ S.card := by
      simpa [supportCard, A, hS_card] using h_sparse
    have hA_out : ∀ j : Fin L, j ∉ A → alphaStar j = 0 := by
      intro j hj
      by_contra hne
      exact hj (by simp [A, hne])
    have h_sum_A_coord : ∑ j∈A, |alphaStar j| - ∑ j∈A, |alphaHat j| ≤
        ∑ j∈A, f j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum
      intro j _
      have htri := abs_sub_abs_le_abs_sub (alphaStar j) (alphaHat j)
      simpa [f, h, abs_sub_comm] using htri
    have h_out_A_eq : ∑ j∈U \ A, |alphaHat j| = ∑ j∈U \ A, f j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjnot : j ∉ A := (Finset.mem_sdiff.mp hj).2
      have hstar0 := hA_out j hjnot
      have hh : h j = alphaHat j := by simp [h, hstar0]
      simp [f, hh]
    have hL1star : Statlib.HighDim.Vocabulary.l1Norm alphaStar =
        ∑ j∈A, |alphaStar j| := by
      simp only [Statlib.HighDim.Vocabulary.l1Norm]
      symm
      refine Finset.sum_subset (Finset.subset_univ A) ?_
      intro j _ hjA
      simp [hA_out j hjA]
    have hL1hat : Statlib.HighDim.Vocabulary.l1Norm alphaHat =
        ∑ j∈U \ A, |alphaHat j| + ∑ j∈A, |alphaHat j| := by
      simp only [Statlib.HighDim.Vocabulary.l1Norm]
      symm
      exact Finset.sum_sdiff (s₁ := A) (s₂ := U)
        (f := fun j => |alphaHat j|) (Finset.subset_univ A)
    have h_stepA : Statlib.HighDim.Vocabulary.l1Norm alphaStar -
        Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
        ∑ j∈A, f j - ∑ j∈U \ A, f j := by
      rw [hL1star, hL1hat]
      linarith [h_sum_A_coord, h_out_A_eq]
    let X : Finset (Fin L) := A \ S
    let Y : Finset (Fin L) := S \ A
    have hXY_card : X.card ≤ Y.card := by
      have hX : X.card + (A ∩ S).card = A.card := by
        simpa [X] using Finset.card_sdiff_add_card_inter A S
      have hY : Y.card + (A ∩ S).card = S.card := by
        have hcard := Finset.card_sdiff_add_card_inter S A
        simpa [Y, Finset.inter_comm] using hcard
      omega
    have hxy : ∀ x ∈ X, ∀ y ∈ Y, f x ≤ f y := by
      intro x hx y hy
      have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
      have hyS : y ∈ S := (Finset.mem_sdiff.mp hy).1
      simpa [f, h] using hS_top x hxS y hyS
    have h_XY_sum : ∑ x∈X, f x ≤ ∑ y∈Y, f y := by
      by_cases hYc : Y.card = 0
      · have hXc : X.card = 0 := by omega
        have hYe : Y = ∅ := Finset.card_eq_zero.mp hYc
        have hXe : X = ∅ := Finset.card_eq_zero.mp hXc
        simp [hXe, hYe]
      · have hYposNat : 0 < Y.card := Nat.pos_of_ne_zero hYc
        have hYpos : (0 : ℝ) < (Y.card : ℝ) := by exact_mod_cast hYposNat
        have h_bound_each : ∀ x ∈ X, (Y.card : ℝ) * f x ≤ ∑ y∈Y, f y := by
          intro x hx
          have hsumle := Finset.sum_le_sum (s := Y) (fun y hy => hxy x hx y hy)
          simpa [Finset.sum_const, nsmul_eq_mul] using hsumle
        have h_agg : (Y.card : ℝ) * (∑ x∈X, f x) ≤
            (X.card : ℝ) * (∑ y∈Y, f y) := by
          calc
            (Y.card : ℝ) * (∑ x∈X, f x) = ∑ x∈X, (Y.card : ℝ) * f x := by
              rw [Finset.mul_sum]
            _ ≤ ∑ _x∈X, ∑ y∈Y, f y := by
              apply Finset.sum_le_sum
              intro x hx
              exact h_bound_each x hx
            _ = (X.card : ℝ) * (∑ y∈Y, f y) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        have hYsum_nonneg : 0 ≤ ∑ y∈Y, f y := by
          exact Finset.sum_nonneg (fun y _ => abs_nonneg _)
        have hcardR : (X.card : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hXY_card
        have h_agg2 : (X.card : ℝ) * (∑ y∈Y, f y) ≤
            (Y.card : ℝ) * (∑ y∈Y, f y) :=
          mul_le_mul_of_nonneg_right hcardR hYsum_nonneg
        by_contra hnot
        have hlt : (∑ y∈Y, f y) < ∑ x∈X, f x := lt_of_not_ge hnot
        have hmul : (Y.card : ℝ) * (∑ y∈Y, f y) <
            (Y.card : ℝ) * (∑ x∈X, f x) :=
          mul_lt_mul_of_pos_left hlt hYpos
        linarith
    have h_sumA_le_S : ∑ j∈A, f j ≤ ∑ j∈S, f j := by
      have hAdec : ∑ j∈X, f j + ∑ j∈A ∩ S, f j = ∑ j∈A, f j := by
        have hsum := Finset.sum_sdiff (s₁ := A ∩ S) (s₂ := A) (f := f)
          (by intro j hj; exact (Finset.mem_inter.mp hj).1)
        have hd : A \ (A ∩ S) = X := by ext j; simp [X]
        rwa [hd] at hsum
      have hSdec : ∑ j∈Y, f j + ∑ j∈A ∩ S, f j = ∑ j∈S, f j := by
        have hsum := Finset.sum_sdiff (s₁ := A ∩ S) (s₂ := S) (f := f)
          (by intro j hj; exact (Finset.mem_inter.mp hj).2)
        have hd : S \ (A ∩ S) = Y := by ext j; simp [Y]
        rwa [hd] at hsum
      linarith
    have h_sum_stepB : ∑ j∈A, f j - ∑ j∈U \ A, f j ≤
        ∑ j∈S, f j - ∑ j∈U \ S, f j := by
      have hUA : ∑ j∈U \ A, f j + ∑ j∈A, f j = ∑ j∈U, f j :=
        Finset.sum_sdiff (s₁ := A) (s₂ := U) (f := f) (Finset.subset_univ A)
      have hUS : ∑ j∈U \ S, f j + ∑ j∈S, f j = ∑ j∈U, f j :=
        Finset.sum_sdiff (s₁ := S) (s₂ := U) (f := f) (Finset.subset_univ S)
      linarith
    have h_l1plus : Statlib.HighDim.Vocabulary.l1Norm hplus = ∑ j∈S, f j := by
      calc
        Statlib.HighDim.Vocabulary.l1Norm hplus = ∑ j : Fin L, |hplus j| := by
          simp only [Statlib.HighDim.Vocabulary.l1Norm]
        _ = ∑ j : Fin L, if j ∈ S then f j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ S <;> simp [hplus, f, hj]
        _ = ∑ j∈Finset.univ ∩ S, f j := by rw [Finset.sum_ite_mem]
        _ = ∑ j∈S, f j := by simp
    have h_l1minus : Statlib.HighDim.Vocabulary.l1Norm hminus =
        ∑ j∈U \ S, f j := by
      calc
        Statlib.HighDim.Vocabulary.l1Norm hminus = ∑ j : Fin L, |hminus j| := by
          simp only [Statlib.HighDim.Vocabulary.l1Norm]
        _ = ∑ j : Fin L, if j ∈ (Finset.univ \ S) then f j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ S
          · have hnot : j ∉ Finset.univ \ S := by simp [hj]
            simp [hminus, f, hj, hnot]
          · have hmem : j ∈ Finset.univ \ S := by simp [hj]
            simp [hminus, f, hj, hmem]
        _ = ∑ j∈Finset.univ ∩ (Finset.univ \ S), f j := by
          rw [Finset.sum_ite_mem]
        _ = ∑ j∈U \ S, f j := by simp [U]
    calc
      Statlib.HighDim.Vocabulary.l1Norm alphaStar -
          Statlib.HighDim.Vocabulary.l1Norm alphaHat ≤
          ∑ j∈A, f j - ∑ j∈U \ A, f j := h_stepA
      _ ≤ ∑ j∈S, f j - ∑ j∈U \ S, f j := h_sum_stepB
      _ = Statlib.HighDim.Vocabulary.l1Norm hplus -
          Statlib.HighDim.Vocabulary.l1Norm hminus := by rw [h_l1plus, h_l1minus]
  have h_split : Statlib.HighDim.Vocabulary.l1Norm h =
      Statlib.HighDim.Vocabulary.l1Norm hplus +
        Statlib.HighDim.Vocabulary.l1Norm hminus := by
    simp only [Statlib.HighDim.Vocabulary.l1Norm, h, hplus, hminus]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S <;> simp [hj]
  have h_combine0 : -b * Statlib.HighDim.Vocabulary.l1Norm h ≤
      lam * (Statlib.HighDim.Vocabulary.l1Norm hplus -
        Statlib.HighDim.Vocabulary.l1Norm hminus) := by
    refine le_trans h_left ?_
    refine le_trans hopt ?_
    exact mul_le_mul_of_nonneg_left h_right (le_of_lt hlam)
  have h_combine : -b * (Statlib.HighDim.Vocabulary.l1Norm hplus +
        Statlib.HighDim.Vocabulary.l1Norm hminus) ≤
      lam * (Statlib.HighDim.Vocabulary.l1Norm hplus -
        Statlib.HighDim.Vocabulary.l1Norm hminus) := by
    rwa [h_split] at h_combine0
  have h_key : (lam - b) * Statlib.HighDim.Vocabulary.l1Norm hminus ≤
      (lam + b) * Statlib.HighDim.Vocabulary.l1Norm hplus := by
    linarith
  have h_b_nonneg : 0 ≤ b := norm_nonneg _
  have h_r_pos : 0 < r := by linarith
  have h_rb : r * b ≤ lam := h_noise
  have h_lam_sub_pos : 0 < lam - b := by
    have hb_le : b ≤ lam / r := by
      rw [le_div_iff₀ h_r_pos]
      nlinarith [h_rb]
    have hdiv_lt : lam / r < lam := by
      rw [div_lt_iff₀ h_r_pos]
      nlinarith [hlam, hr]
    linarith
  have h_ratio : (lam + b) / (lam - b) ≤ (r + 1) / (r - 1) := by
    have hden2 : 0 < r - 1 := by linarith
    have hcross : (lam + b) * (r - 1) ≤ (r + 1) * (lam - b) := by
      nlinarith [h_rb]
    have hle1 : lam + b ≤ ((r + 1) * (lam - b)) / (r - 1) := by
      rw [le_div_iff₀ hden2]
      exact hcross
    have hle2 : lam + b ≤ ((r + 1) / (r - 1)) * (lam - b) := by
      refine le_trans hle1 (le_of_eq ?_)
      ring
    exact (div_le_iff₀ h_lam_sub_pos).mpr hle2
  have h_P_nonneg : 0 ≤ Statlib.HighDim.Vocabulary.l1Norm hplus := by
    simp only [Statlib.HighDim.Vocabulary.l1Norm]
    exact Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have h_div : Statlib.HighDim.Vocabulary.l1Norm hminus ≤
      ((lam + b) / (lam - b)) * Statlib.HighDim.Vocabulary.l1Norm hplus := by
    calc
      Statlib.HighDim.Vocabulary.l1Norm hminus ≤
          ((lam + b) * Statlib.HighDim.Vocabulary.l1Norm hplus) / (lam - b) :=
        (le_div_iff₀ h_lam_sub_pos).mpr (by simpa [mul_comm] using h_key)
      _ = ((lam + b) / (lam - b)) * Statlib.HighDim.Vocabulary.l1Norm hplus := by
        ring
  calc
    Statlib.HighDim.Vocabulary.l1Norm hminus ≤
        ((lam + b) / (lam - b)) * Statlib.HighDim.Vocabulary.l1Norm hplus := h_div
    _ ≤ ((r + 1) / (r - 1)) * Statlib.HighDim.Vocabulary.l1Norm hplus :=
      mul_le_mul_of_nonneg_right h_ratio h_P_nonneg
  /- @proof-region region.target-node.session.0b269fed24511251 end -/

end Statlib.Imported

