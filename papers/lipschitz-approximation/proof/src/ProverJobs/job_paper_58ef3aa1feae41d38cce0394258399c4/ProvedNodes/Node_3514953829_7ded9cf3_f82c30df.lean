import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_154337137_0d6ae6e6_db7eaefe
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_392879283_d56da29a_62cf53a6

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_3514953829_7ded9cf3 : ∀ (n : ℕ) (c t h : ℝ)
    (M alpha beta : Fin n → ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hab : ∀ k, alpha k < beta k) (hM : ∀ k, 0 ≤ M k),
    ∃ (Theta : SSNN) (hdepth : Theta.depth = 2) (h0 : Theta.dim 0 = n + 2)
      (h3 : Theta.dim 3 = n + 2) (hout : Theta.dim (Theta.depth + 1) = n + 2),
      (∀ j, j ≤ 3 → Theta.dim j ≤ 2 * n + 4) ∧
      (∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
        (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
        (fun i : Fin (n + 2) =>
          Theta.eval (fun j : Fin (Theta.dim 0) =>
            @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (Fin.cast h0 j))
            (Fin.cast hout.symm i)) =
        @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
          (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) ∧
      SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := by
  /- @proof-region region.target-node.session.e925560c2d3f326f begin -/
  intro n c t h M alpha beta hc hh hab hM
  classical
  have hcast : ∀ {m : ℕ} (e : m = m) (i : Fin m), Fin.cast e i = i := by
    intro m e i
    exact Fin.ext rfl
  have hsum_id : ∀ {m : ℕ} (v : Fin m → ℝ) (i : Fin m),
      (∑ q : Fin m, (if i = q then (1 : ℝ) else 0) * v q) = v i := by
    intro m v i
    refine (Finset.sum_eq_single i ?_ ?_).trans (by simp)
    · intro q _ hq
      have h1 : ¬ (i = q) := fun h => hq h.symm
      simp [h1]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hnonneg : ∀ (H y : ℝ) (z : Fin n → ℝ), 0 ≤ H → y ∈ Set.Icc (0 : ℝ) 1 →
      (∀ k, z k ∈ Set.Icc (0 : ℝ) 1) →
      ∀ i : Fin (n + 2),
        0 ≤ (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) i := by
    intro H y z hH hy hz i
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa only [Fin.cons_zero] using hH
    · refine Fin.cases ?_ (fun j => ?_) k
      · simpa only [Fin.cons_succ, Fin.cons_zero] using hy.1
      · simpa only [Fin.cons_succ] using (hz j).1
  by_cases hdeg : c = 0 ∧ ∀ k, M k = 0
  · obtain ⟨hc0, hM0⟩ := hdeg
    let D : ℕ → ℕ := fun _ => n + 2
    let W : (j : ℕ) → Matrix (Fin (D (j + 1))) (Fin (D j)) ℝ := fun j i q => if i = q then 1 else 0
    let b : (j : ℕ) → Fin (D (j + 1)) → ℝ := fun j _ => 0
    let Θ : SSNN := ⟨2, D, W, b⟩
    refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro j _
      show n + 2 ≤ 2 * n + 4
      omega
    · intro H y z hH hy hz
      have hev : Θ.eval (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z))
            = (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) := by
        have hx := hnonneg H y z hH hy hz
        have hsum : ∀ (j : ℕ) (i : Fin (Θ.dim (j + 1))) (v : Fin (Θ.dim j) → ℝ),
            (∑ q : Fin (Θ.dim j), Θ.weight j i q * v q) = v i := by
          intro j i v
          exact hsum_id v i
        have hbias : ∀ (j : ℕ) (i : Fin (Θ.dim (j + 1))), Θ.bias j i = 0 := by
          intro j i
          rfl
        have hall : ∀ j : ℕ, Θ.evalAux j (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z))
            = (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
              (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) := by
          intro j
          induction j with
          | zero => rfl
          | succ k ih =>
            funext i
            simp only [SSNN.evalAux, ih, hsum k i, hbias k i, add_zero]
            by_cases hk : k < Θ.depth
            · simp only [if_pos hk]
              exact le_antisymm (max_le (le_refl _) (hx i)) (le_max_left _ 0)
            · simp only [if_neg hk]
        exact hall (Θ.depth + 1)
      have hq : c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0 = 0 := by
        rw [hc0, Finset.sum_eq_zero (fun k _ => by rw [hM0 k, zero_mul])]
        simp
      have hmH : max H 0 = H := le_antisymm (max_le (le_refl H) hH) (le_max_left H 0)
      funext i
      simp only [hcast, hev, hq, hmH]
    · have hsqrt : Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) = 1 := by
        simp [hc0, hM0]
      rw [hsqrt]
      have hW : ∀ (j : ℕ) (i : Fin (Θ.dim (j + 1))) (c : Fin (Θ.dim j)),
          Θ.weight j i c = if i = c then (1 : ℝ) else 0 := fun j i c => rfl
      have hid : ∀ (j : ℕ) (I : Finset (Fin (Θ.dim (j + 1)))) (J : Finset (Fin (Θ.dim j))),
          submatrixNorm (Θ.weight j) I J ≤ 1 := by
        intro j I J
        refine statopia_math_node_154337137_0d6ae6e6 (Θ.dim (j + 1)) (Θ.dim j) (Θ.weight j)
          ?_ ?_ ?_ I J
        · intro i c
          by_cases h : i = c
          · exact Or.inr (by rw [hW j i c, if_pos h])
          · exact Or.inl (by rw [hW j i c, if_neg h])
        · intro i c c' hc hc'
          have h1 : i = c := by
            by_contra h
            exact hc (by rw [hW j i c, if_neg h])
          have h2 : i = c' := by
            by_contra h
            exact hc' (by rw [hW j i c', if_neg h])
          exact h1.symm.trans h2
        · intro c i i' hi hi'
          have h1 : i = c := by
            by_contra h
            exact hi (by rw [hW j i c, if_neg h])
          have h2 : i' = c := by
            by_contra h
            exact hi' (by rw [hW j i' c, if_neg h])
          exact h1.trans h2.symm
      have hfac : ∀ j, ssnpFactor Θ j ≤ 1 := by
        intro j
        refine Real.sSup_le ?_ (by norm_num)
        rintro x ⟨I, J, hI, hJ, rfl⟩
        exact hid j I J
      rw [SSNN.splitNormProduct]
      refine Finset.prod_le_one ?_ ?_
      · intro j _
        refine Real.sSup_nonneg ?_
        rintro x ⟨I, J, hI, hJ, rfl⟩
        by_cases hne : I.Nonempty ∧ J.Nonempty
        · rw [submatrixNorm, if_pos hne]
          exact norm_nonneg _
        · rw [submatrixNorm, if_neg hne]
      · intro j _
        exact hfac j
  · let s : ℝ := Real.sqrt (1 / 2)
    let Ms : ℝ := Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2)
    let K : ℝ := c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k)
    let D : ℕ → ℕ := fun j =>
      match j with
      | 0 => n + 2
      | 1 => 2 * n + 4
      | 2 => n + 4
      | _ => n + 2
    let src0 : Fin (D 1) → Fin (D 0) := fun i =>
      if h : i.val < n + 2 then ⟨i.val, h⟩
      else if i.val < n + 4 then ⟨1, by show (1 : ℕ) < n + 2; omega⟩
      else ⟨i.val - (n + 2), by
        have hi : i.val < 2 * n + 4 := i.isLt
        show i.val - (n + 2) < n + 2
        omega⟩
    let coef0 : Fin (D 1) → ℝ := fun i =>
      if i.val < n + 2 then 1
      else if i.val = n + 2 then Ms
      else if i.val = n + 3 then -Ms
      else -Ms
    let b0 : Fin (D 1) → ℝ := fun i =>
      if h : i.val < n + 2 then 0
      else if h : i.val = n + 2 then -(Ms * t)
      else if h : i.val = n + 3 then Ms * t
      else Ms * beta ⟨i.val - (n + 4), by
        have hi : i.val < 2 * n + 4 := i.isLt
        show i.val - (n + 4) < n
        omega⟩
    let W0 : Matrix (Fin (D 1)) (Fin (D 0)) ℝ := fun i q =>
      if q = src0 i then coef0 i else 0
    let W1 : Matrix (Fin (D 2)) (Fin (D 1)) ℝ := fun i q =>
      if i.val = 0 then
        ((if q.val = 0 then s else 0)
         - (if q.val = n + 2 then s * c / Ms else 0)
         - (if q.val = n + 3 then s * c / Ms else 0)
         - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
      else if i.val = 1 then
        ((if q.val = 0 then s else 0)
         + (if q.val = n + 2 then s * c / Ms else 0)
         + (if q.val = n + 3 then s * c / Ms else 0)
         + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
      else if i.val = 2 then
        (-(if q.val = 0 then s else 0)
         - (if q.val = n + 2 then s * c / Ms else 0)
         - (if q.val = n + 3 then s * c / Ms else 0)
         - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
      else if i.val = 3 then (if q.val = 1 then 1 else 0)
      else (if q.val = 2 + (i.val - 4) then 1 else 0)
    let b1 : Fin (D 2) → ℝ := fun i =>
      if i.val = 0 then s * (c * (h / 2) + K)
      else if i.val = 1 then -(s * (c * (h / 2)))
      else if i.val = 2 then s * (c * (h / 2))
      else 0
    let W2 : Matrix (Fin (D 3)) (Fin (D 2)) ℝ := fun i q =>
      if i.val = 0 then
        (s * (if q.val = 0 then 1 else 0) + s * (if q.val = 1 then 1 else 0)
          + s * (if q.val = 2 then 1 else 0))
      else if i.val = 1 then (if q.val = 3 then 1 else 0)
      else (if q.val = (i.val - 2) + 4 then 1 else 0)
    let b2 : Fin (D 3) → ℝ := fun i => if i.val = 0 then -(K / 2) else 0
    let Θ : SSNN := ⟨2, D,
      fun j => match j with
        | 0 => W0
        | 1 => W1
        | 2 => W2
        | _ => 0,
      fun j => match j with
        | 0 => b0
        | 1 => b1
        | 2 => b2
        | _ => 0⟩
    refine ⟨Θ, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro j hj
      interval_cases j
      · show n + 2 ≤ 2 * n + 4
        omega
      · show 2 * n + 4 ≤ 2 * n + 4
        omega
      · show n + 4 ≤ 2 * n + 4
        omega
      · show n + 2 ≤ 2 * n + 4
        omega
    · intro H y z hH hy hz
      have hs2 : s * s = 1 / 2 := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        simpa [s, pow_two] using h
      have hMs2 : Ms * Ms = c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 from by positivity)
        simpa [Ms, pow_two] using h
      have hpos : 0 < c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
        have hnn : 0 ≤ ∑ k : Fin n, (M k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg _)
        rcases lt_or_eq_of_le
          (show (0 : ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 by positivity) with h | h
        · exact h
        · exfalso
          apply hdeg
          refine ⟨?_, ?_⟩
          · have hc2 : c ^ 2 = 0 := by nlinarith [sq_nonneg c]
            exact sq_eq_zero_iff.mp hc2
          · intro k
            have hmem : (M k) ^ 2 ≤ ∑ j : Fin n, (M j) ^ 2 :=
              Finset.single_le_sum (fun j _ => sq_nonneg (M j)) (Finset.mem_univ k)
            have hk : (M k) ^ 2 = 0 := by nlinarith
            exact sq_eq_zero_iff.mp hk
      have hMs : 0 < Ms := by
        have hnn : 0 ≤ Ms := by
          show 0 ≤ Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2)
          exact Real.sqrt_nonneg _
        have hne : Ms ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hMs2
          linarith
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      have hK : 0 ≤ K := by
        have h1 : 0 ≤ c * (|t| + 1) := mul_nonneg hc (by positivity)
        have h2 : 0 ≤ ∑ k : Fin n, M k * max 0 (beta k) :=
          Finset.sum_nonneg (fun k _ => mul_nonneg (hM k) (le_max_left 0 (beta k)))
        show 0 ≤ c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k)
        linarith
      set x : Fin (n + 2) → ℝ := @Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
        (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) with hx
      have hcol : ∀ {m : ℕ} (v : Fin m → ℝ) (s0 : Fin m) (cc : ℝ),
          (∑ q : Fin m, (if q = s0 then cc else 0) * v q) = cc * v s0 := by
        intro m v s0 cc
        refine (Finset.sum_eq_single s0 ?_ ?_).trans ?_
        · intro q _ hq
          rw [if_neg hq, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
        · simp
      have hx0 : x ⟨0, by omega⟩ = H := by
        rw [hx]
        exact Fin.cons_zero _ _
      have hx1 : x (⟨1, by omega⟩ : Fin (n + 2)) = y := by
        rw [hx]
        exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (0 : Fin (n + 1))).trans
          (@Fin.cons_zero n (fun _ : Fin (n + 1) => ℝ) y z)
      have hxk : ∀ k : Fin n, x (⟨k.val + 2, by omega⟩ : Fin (n + 2)) = z k := by
        intro k
        rw [hx]
        exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ) H
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) k.succ).trans
          (@Fin.cons_succ n (fun _ : Fin (n + 1) => ℝ) y z k)
      have hL0 : ∀ (i : Fin (Θ.dim 1)),
          Θ.evalAux 1 x i = max (coef0 i * x (src0 i) + b0 i) 0 := by
        intro i
        have hstep : Θ.evalAux 1 x i
            = max ((∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) + Θ.bias 0 i) 0 := rfl
        have h2 : (∑ q : Fin (Θ.dim 0), Θ.weight 0 i q * x q) = coef0 i * x (src0 i) :=
          hcol x (src0 i) (coef0 i)
        rw [hstep, h2]
      have hH1 : Θ.evalAux 1 x (⟨0, by omega⟩ : Fin (2 * n + 4)) = H := by
        rw [hL0]
        have hs : src0 (⟨0, by omega⟩ : Fin (2 * n + 4)) = (⟨0, by omega⟩ : Fin (n + 2)) := by
          dsimp only [src0]
          exact dif_pos (by omega : (0 : ℕ) < n + 2)
        have hc : coef0 (⟨0, by omega⟩ : Fin (2 * n + 4)) = 1 := by
          dsimp only [coef0]
          exact if_pos (by omega : (0 : ℕ) < n + 2)
        have hb : b0 (⟨0, by omega⟩ : Fin (2 * n + 4)) = 0 := by
          dsimp only [b0]
          exact dif_pos (by omega : (0 : ℕ) < n + 2)
        rw [hs, hc, hb, hx0, one_mul, add_zero]
        exact le_antisymm (max_le (le_refl H) hH) (le_max_left H 0)
      have hmulmax : ∀ (a b : ℝ), 0 ≤ a → a * max b 0 = max (a * b) 0 := by
        intro a b ha
        rcases le_total 0 b with hb | hb
        · have h1 : max b 0 = b := le_antisymm (max_le (le_refl b) hb) (le_max_left b 0)
          have h2 : max (a * b) 0 = a * b :=
            le_antisymm (max_le (le_refl (a * b)) (mul_nonneg ha hb)) (le_max_left (a * b) 0)
          rw [h1, h2]
        · have h1 : max b 0 = 0 := le_antisymm (max_le hb (le_refl 0)) (le_max_right b 0)
          have h2 : max (a * b) 0 = 0 :=
            le_antisymm (max_le (mul_nonpos_of_nonneg_of_nonpos ha hb) (le_refl 0))
              (le_max_right (a * b) 0)
          rw [h1, h2, mul_zero]
      have hY1 : Θ.evalAux 1 x (⟨1, by omega⟩ : Fin (2 * n + 4)) = y := by
        rw [hL0]
        have hs : src0 (⟨1, by omega⟩ : Fin (2 * n + 4)) = (⟨1, by omega⟩ : Fin (n + 2)) := by
          dsimp only [src0]
          exact dif_pos (by omega : (1 : ℕ) < n + 2)
        have hc : coef0 (⟨1, by omega⟩ : Fin (2 * n + 4)) = 1 := by
          dsimp only [coef0]
          exact if_pos (by omega : (1 : ℕ) < n + 2)
        have hb : b0 (⟨1, by omega⟩ : Fin (2 * n + 4)) = 0 := by
          dsimp only [b0]
          exact dif_pos (by omega : (1 : ℕ) < n + 2)
        rw [hs, hc, hb, hx1, one_mul, add_zero]
        exact le_antisymm (max_le (le_refl y) hy.1) (le_max_left y 0)
      have hZ : ∀ k : Fin n,
          Θ.evalAux 1 x (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) = z k := by
        intro k
        rw [hL0]
        have hs : src0 (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4))
            = (⟨k.val + 2, by omega⟩ : Fin (n + 2)) := by
          dsimp only [src0]
          exact dif_pos (by omega : k.val + 2 < n + 2)
        have hc : coef0 (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) = 1 := by
          dsimp only [coef0]
          exact if_pos (by omega : k.val + 2 < n + 2)
        have hb : b0 (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) = 0 := by
          dsimp only [b0]
          exact dif_pos (by omega : k.val + 2 < n + 2)
        rw [hs, hc, hb, hxk k, one_mul, add_zero]
        exact le_antisymm (max_le (le_refl (z k)) (hz k).1) (le_max_left (z k) 0)
      have hUp : Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = Ms * max (y - t) 0 := by
        rw [hL0]
        have hs : src0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = (⟨1, by omega⟩ : Fin (n + 2)) := by
          dsimp only [src0]
          rw [dif_neg (by omega : ¬ ((n + 2 : ℕ) < n + 2)),
            if_pos (by omega : (n + 2 : ℕ) < n + 4)]
        have hc : coef0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = Ms := by
          dsimp only [coef0]
          rw [if_neg (by omega : ¬ ((n + 2 : ℕ) < n + 2)), if_pos rfl]
        have hb : b0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = -(Ms * t) := by
          dsimp only [b0]
          rw [dif_neg (by omega : ¬ ((n + 2 : ℕ) < n + 2)), dif_pos rfl]
        rw [hs, hc, hb, hx1]
        have he : Ms * y + -(Ms * t) = Ms * (y - t) := by ring
        rw [he, ← hmulmax Ms (y - t) hMs.le]
      have hUm : Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = Ms * max (t - y) 0 := by
        rw [hL0]
        have hs : src0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = (⟨1, by omega⟩ : Fin (n + 2)) := by
          dsimp only [src0]
          rw [dif_neg (by omega : ¬ ((n + 3 : ℕ) < n + 2)),
            if_pos (by omega : (n + 3 : ℕ) < n + 4)]
        have hc : coef0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = -Ms := by
          dsimp only [coef0]
          rw [if_neg (by omega : ¬ ((n + 3 : ℕ) < n + 2)),
            if_neg (by omega : ¬ ((n + 3 : ℕ) = n + 2)), if_pos rfl]
        have hb : b0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = Ms * t := by
          dsimp only [b0]
          rw [dif_neg (by omega : ¬ ((n + 3 : ℕ) < n + 2)),
            dif_neg (by omega : ¬ ((n + 3 : ℕ) = n + 2)), dif_pos rfl]
        rw [hs, hc, hb, hx1]
        have he : -Ms * y + Ms * t = Ms * (t - y) := by ring
        rw [he, ← hmulmax Ms (t - y) hMs.le]
      have hV : ∀ k : Fin n,
          Θ.evalAux 1 x (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4))
            = Ms * max (beta k - z k) 0 := by
        intro k
        rw [hL0]
        have hs : src0 (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4))
            = (⟨k.val + 2, by omega⟩ : Fin (n + 2)) := by
          dsimp only [src0]
          rw [dif_neg (by omega : ¬ (n + 4 + k.val < n + 2)),
            if_neg (by omega : ¬ (n + 4 + k.val < n + 4))]
          refine Fin.ext ?_
          show n + 4 + k.val - (n + 2) = k.val + 2
          omega
        have hc : coef0 (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4)) = -Ms := by
          dsimp only [coef0]
          rw [if_neg (by omega : ¬ (n + 4 + k.val < n + 2)),
            if_neg (by omega : ¬ (n + 4 + k.val = n + 2)),
            if_neg (by omega : ¬ (n + 4 + k.val = n + 3))]
        have hb : b0 (⟨n + 4 + k.val, by omega⟩ : Fin (2 * n + 4)) = Ms * beta k := by
          dsimp only [b0]
          rw [dif_neg (by omega : ¬ (n + 4 + k.val < n + 2)),
            dif_neg (by omega : ¬ (n + 4 + k.val = n + 2)),
            dif_neg (by omega : ¬ (n + 4 + k.val = n + 3))]
          rw [show (⟨n + 4 + k.val - (n + 4), by omega⟩ : Fin n) = k from by
            refine Fin.ext ?_
            show n + 4 + k.val - (n + 4) = k.val
            omega]
        rw [hs, hc, hb, hxk k]
        have he : -Ms * z k + Ms * beta k = Ms * (beta k - z k) := by ring
        rw [he, ← hmulmax Ms (beta k - z k) hMs.le]
      let qbar : ℝ := c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0
      have hspos : 0 ≤ s := by
        show 0 ≤ Real.sqrt (1 / 2)
        exact Real.sqrt_nonneg _
      have habsty : |y - t| ≤ 1 + |t| := by
        have h3 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        refine abs_le.mpr ⟨?_, ?_⟩
        · linarith [le_abs_self t, neg_abs_le y, h3]
        · linarith [neg_abs_le t, le_abs_self y, h3]
      have hsum_le : (∑ k : Fin n, M k * max (beta k - z k) 0) ≤
          ∑ k : Fin n, M k * max 0 (beta k) :=
        Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left
          (max_le (le_trans (by linarith [(hz k).1]) (le_max_right 0 (beta k)))
            (le_max_left 0 (beta k))) (hM k))
      have hHqK : 0 ≤ H + qbar + K := by
        have hX : 0 ≤ h / 2 - |y - t| + (|t| + 1) := by linarith
        have hm := mul_nonneg hc hX
        have hcq : -c * (|t| + 1) ≤ c * (h / 2 - |y - t|) := by nlinarith [hm]
        show 0 ≤ H + (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0)
          + (c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k))
        linarith
      have hdim1 : Θ.dim 1 = 2 * n + 4 := rfl
      have hL1 : ∀ (i : Fin (n + 4)),
          Θ.evalAux 2 x i
            = max ((∑ q : Fin (2 * n + 4), W1 i q * Θ.evalAux 1 x q) + b1 i) 0 := by
        intro i
        have hstep : Θ.evalAux 2 x i
            = max ((∑ q : Fin (Θ.dim 1), Θ.weight 1 i q * Θ.evalAux 1 x q) + Θ.bias 1 i) 0 := rfl
        exact hstep
      have hcolv : ∀ {m : ℕ} (v : Fin m → ℝ) (c0 : ℕ) (hc0 : c0 < m) (cc : ℝ),
          (∑ q : Fin m, (if q.val = c0 then cc else 0) * v q) = cc * v ⟨c0, hc0⟩ := by
        intro m v c0 hc0 cc
        refine (Finset.sum_eq_single (⟨c0, hc0⟩ : Fin m) ?_ ?_).trans ?_
        · intro q _ hq
          have hqc : q.val ≠ c0 := by
            intro h
            exact hq (Fin.ext (by simpa using h))
          rw [if_neg hqc, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
        · simp
      have hcolvk : ∀ {m : ℕ} (v : Fin m → ℝ) (f : Fin n → ℕ) (hf : ∀ k, f k < m)
          (g : Fin n → ℝ),
          (∑ q : Fin m, (∑ k : Fin n, (if q.val = f k then g k else 0)) * v q)
            = ∑ k : Fin n, g k * v ⟨f k, hf k⟩ := by
        intro m v f hf g
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => hcolv v (f k) (hf k) (g k))
      have hYp : Θ.evalAux 2 x (⟨3, by omega⟩ : Fin (n + 4)) = y := by
        rw [hL1]
        have hW : ∀ q : Fin (2 * n + 4), W1 (⟨3, by omega⟩ : Fin (n + 4)) q
            = (if q.val = 1 then (1 : ℝ) else 0) := by
          intro q
          dsimp only [W1]
          rw [if_neg (by omega : ¬ ((3 : ℕ) = 0)), if_neg (by omega : ¬ ((3 : ℕ) = 1)),
            if_neg (by omega : ¬ ((3 : ℕ) = 2)), if_pos rfl]
        have hb : b1 (⟨3, by omega⟩ : Fin (n + 4)) = 0 := by
          dsimp only [b1]
          rw [if_neg (by omega : ¬ ((3 : ℕ) = 0)), if_neg (by omega : ¬ ((3 : ℕ) = 1)),
            if_neg (by omega : ¬ ((3 : ℕ) = 2))]
        have hsum : (∑ q : Fin (2 * n + 4),
            W1 (⟨3, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
            = Θ.evalAux 1 x (⟨1, by omega⟩ : Fin (2 * n + 4)) := by
          rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
            hcolv (Θ.evalAux 1 x) 1 (by rw [hdim1]; omega) 1, one_mul]
        rw [hsum, hb, hY1, add_zero]
        exact le_antisymm (max_le (le_refl y) hy.1) (le_max_left y 0)
      have hZp : ∀ k : Fin n,
          Θ.evalAux 2 x (⟨4 + k.val, by omega⟩ : Fin (n + 4)) = z k := by
        intro k
        rw [hL1]
        have hW : ∀ q : Fin (2 * n + 4), W1 (⟨4 + k.val, by omega⟩ : Fin (n + 4)) q
            = (if q.val = k.val + 2 then (1 : ℝ) else 0) := by
          intro q
          dsimp only [W1]
          rw [if_neg (by omega : ¬ (4 + k.val = 0)), if_neg (by omega : ¬ (4 + k.val = 1)),
            if_neg (by omega : ¬ (4 + k.val = 2)), if_neg (by omega : ¬ (4 + k.val = 3))]
          rw [show (4 + k.val) - 4 = k.val from by omega]
          rw [show 2 + k.val = k.val + 2 from by omega]
        have hb : b1 (⟨4 + k.val, by omega⟩ : Fin (n + 4)) = 0 := by
          dsimp only [b1]
          rw [if_neg (by omega : ¬ (4 + k.val = 0)), if_neg (by omega : ¬ (4 + k.val = 1)),
            if_neg (by omega : ¬ (4 + k.val = 2))]
        have hsum : (∑ q : Fin (2 * n + 4),
            W1 (⟨4 + k.val, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
            = Θ.evalAux 1 x (⟨k.val + 2, by omega⟩ : Fin (2 * n + 4)) := by
          rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
            hcolv (Θ.evalAux 1 x) (k.val + 2) (by rw [hdim1]; omega) 1, one_mul]
        rw [hsum, hb, hZ k, add_zero]
        exact le_antisymm (max_le (le_refl (z k)) (hz k).1) (le_max_left (z k) 0)
      have habsform : ∀ a : ℝ, max a 0 + max (-a) 0 = |a| := by
        intro a
        rcases le_total 0 a with ha | ha
        · have h1 : max a 0 = a := le_antisymm (max_le (le_refl a) ha) (le_max_left a 0)
          have h2 : max (-a) 0 = 0 :=
            le_antisymm (max_le (by linarith) (le_refl 0)) (le_max_right (-a) 0)
          rw [h1, h2, add_zero, abs_of_nonneg ha]
        · have h1 : max a 0 = 0 := le_antisymm (max_le ha (le_refl 0)) (le_max_right a 0)
          have h2 : max (-a) 0 = -a :=
            le_antisymm (max_le (le_refl (-a)) (by linarith)) (le_max_left (-a) 0)
          rw [h1, h2, zero_add, abs_of_nonpos ha]
      have hUU : Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
          + Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = Ms * |y - t| := by
        rw [hUp, hUm]
        have h1 : max (y - t) 0 + max (t - y) 0 = |y - t| := by
          have h := habsform (y - t)
          rwa [show -(y - t) = t - y from by ring] at h
        have h2 : Ms * max (y - t) 0 + Ms * max (t - y) 0
            = Ms * (max (y - t) 0 + max (t - y) 0) := by ring
        rw [h2, h1]
      have hcancel : ∀ (a A : ℝ), (a / Ms) * (Ms * A) = a * A := by
        intro a A
        rw [← mul_assoc, div_mul_cancel₀ a (ne_of_gt hMs)]
      have hrow1 : ∀ q : Fin (2 * n + 4),
          W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q
          = ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
              + (if q.val = n + 3 then s * c / Ms else 0)
              + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
            * Θ.evalAux 1 x q := by
        intro q
        dsimp only [W1]
        rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
      have hsum1 : (∑ q : Fin (2 * n + 4), W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
          = s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
        rw [Finset.sum_congr rfl (fun q _ => hrow1 q)]
        simp only [add_mul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hcolv (Θ.evalAux 1 x) 0 (by omega) s,
          hcolv (Θ.evalAux 1 x) (n + 2) (by omega) (s * c / Ms),
          hcolv (Θ.evalAux 1 x) (n + 3) (by omega) (s * c / Ms),
          hcolvk (Θ.evalAux 1 x) (fun k => n + 4 + k.val)
            (fun k => by show n + 4 + k.val < 2 * n + 4; omega)
            (fun k => s * M k / Ms)]
        rw [Finset.sum_congr rfl (fun k _ => by rw [hV k]), hH1]
        have hupd : s * H + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
            + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
            = s * H + s * c * |y - t| := by
          have h1 : s * H + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
              + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
              = s * H + ((s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
                + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))) := by ring
          rw [h1, ← mul_add, hUU, hcancel (s * c) (|y - t|)]
        have hst : (∑ k : Fin n, (s * M k / Ms) * (Ms * max (beta k - z k) 0))
            = s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by rw [hcancel (s * M k)]; ring)
        rw [hupd, hst]
      have hB2 : Θ.evalAux 2 x (⟨1, by omega⟩ : Fin (n + 4)) = s * max (H - qbar) 0 := by
        rw [hL1]
        have hb : b1 (⟨1, by omega⟩ : Fin (n + 4)) = -(s * (c * (h / 2))) := by
          dsimp only [b1]
          rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
        rw [hsum1, hb]
        have harith : s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0
            + -(s * (c * (h / 2))) = s * (H - qbar) := by
          show s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0
              + -(s * (c * (h / 2)))
            = s * (H - (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
          ring
        rw [harith, ← hmulmax s (H - qbar) hspos]
      have hrow0 : ∀ q : Fin (2 * n + 4),
          W1 (⟨0, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q
          = ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
              - (if q.val = n + 3 then s * c / Ms else 0)
              - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
            * Θ.evalAux 1 x q := by
        intro q
        dsimp only [W1]
        rw [if_pos rfl]
      have hsum0 : (∑ q : Fin (2 * n + 4), W1 (⟨0, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
          = s * H - s * c * |y - t| - s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
        rw [Finset.sum_congr rfl (fun q _ => hrow0 q)]
        simp only [sub_mul]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          hcolv (Θ.evalAux 1 x) 0 (by omega) s,
          hcolv (Θ.evalAux 1 x) (n + 2) (by omega) (s * c / Ms),
          hcolv (Θ.evalAux 1 x) (n + 3) (by omega) (s * c / Ms),
          hcolvk (Θ.evalAux 1 x) (fun k => n + 4 + k.val)
            (fun k => by show n + 4 + k.val < 2 * n + 4; omega)
            (fun k => s * M k / Ms)]
        rw [Finset.sum_congr rfl (fun k _ => by rw [hV k]), hH1]
        have hupd : s * H - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
            - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
            = s * H - s * c * |y - t| := by
          have h1 : s * H - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
              - (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
              = s * H - ((s * c / Ms) * Θ.evalAux 1 x (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
                + (s * c / Ms) * Θ.evalAux 1 x (⟨n + 3, by omega⟩ : Fin (2 * n + 4))) := by ring
          rw [h1, ← mul_add, hUU, hcancel (s * c) (|y - t|)]
        have hst : (∑ k : Fin n, (s * M k / Ms) * (Ms * max (beta k - z k) 0))
            = s * ∑ k : Fin n, M k * max (beta k - z k) 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun k _ => by rw [hcancel (s * M k)]; ring)
        rw [hupd, hst]
      have hB1 : Θ.evalAux 2 x (⟨0, by omega⟩ : Fin (n + 4)) = s * (H + qbar + K) := by
        rw [hL1]
        have hb : b1 (⟨0, by omega⟩ : Fin (n + 4)) = s * (c * (h / 2) + K) := by
          dsimp only [b1]
          rw [if_pos rfl]
        rw [hsum0, hb]
        have harith : s * H - s * c * |y - t| - s * ∑ k : Fin n, M k * max (beta k - z k) 0
            + s * (c * (h / 2) + K) = s * (H + qbar + K) := by
          show s * H - s * c * |y - t| - s * ∑ k : Fin n, M k * max (beta k - z k) 0
              + s * (c * (h / 2) + K)
            = s * (H + (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0)
              + (c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k)))
          ring
        rw [harith]
        exact le_antisymm (max_le (le_refl _) (mul_nonneg hspos hHqK)) (le_max_left _ 0)
      have hrow2 : ∀ q : Fin (2 * n + 4),
          W1 (⟨2, by omega⟩ : Fin (n + 4)) q = -W1 (⟨1, by omega⟩ : Fin (n + 4)) q := by
        intro q
        dsimp only [W1]
        rw [if_neg (by omega : ¬ ((2 : ℕ) = 0)), if_neg (by omega : ¬ ((2 : ℕ) = 1)),
          if_pos rfl, if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
        ring
      have hsum2 : (∑ q : Fin (2 * n + 4), W1 (⟨2, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
          = -(∑ q : Fin (2 * n + 4),
              W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q) := by
        rw [show (∑ q : Fin (2 * n + 4), W1 (⟨2, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q)
            = ∑ q : Fin (2 * n + 4),
                -(W1 (⟨1, by omega⟩ : Fin (n + 4)) q * Θ.evalAux 1 x q) from
          Finset.sum_congr rfl (fun q _ => by rw [hrow2 q]; ring)]
        rw [Finset.sum_neg_distrib]
      have hB3 : Θ.evalAux 2 x (⟨2, by omega⟩ : Fin (n + 4)) = s * max (qbar - H) 0 := by
        rw [hL1]
        have hb : b1 (⟨2, by omega⟩ : Fin (n + 4)) = s * (c * (h / 2)) := by
          dsimp only [b1]
          rw [if_neg (by omega : ¬ ((2 : ℕ) = 0)), if_neg (by omega : ¬ ((2 : ℕ) = 1)),
            if_pos rfl]
        rw [hsum2, hsum1, hb]
        have harith : -(s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0)
            + s * (c * (h / 2)) = s * (qbar - H) := by
          show -(s * H + s * c * |y - t| + s * ∑ k : Fin n, M k * max (beta k - z k) 0)
              + s * (c * (h / 2))
            = s * ((c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0) - H)
          ring
        rw [harith, ← hmulmax s (qbar - H) hspos]
      have hdim2 : Θ.dim 2 = n + 4 := rfl
      have hL2 : ∀ (i : Fin (n + 2)),
          Θ.evalAux 3 x i
            = (∑ q : Fin (n + 4), W2 i q * Θ.evalAux 2 x q) + b2 i := by
        intro i
        have hstep : Θ.evalAux 3 x i
            = (∑ q : Fin (Θ.dim 2), Θ.weight 2 i q * Θ.evalAux 2 x q) + Θ.bias 2 i := rfl
        exact hstep
      have hmaxabs : ∀ a b : ℝ, (a + b) / 2 + |a - b| / 2 = max a b := by
        intro a b
        rcases le_total b a with h | h
        · have h1 : max a b = a := le_antisymm (max_le (le_refl a) h) (le_max_left a b)
          have h2 : |a - b| = a - b := abs_of_nonneg (by linarith)
          rw [h1, h2]
          ring
        · have h1 : max a b = b := le_antisymm (max_le h (le_refl b)) (le_max_right a b)
          have h2 : |a - b| = -(a - b) := abs_of_nonpos (by linarith)
          rw [h1, h2]
          ring
      have hout1 : Θ.evalAux 3 x (⟨1, by omega⟩ : Fin (n + 2)) = y := by
        rw [hL2]
        have hW : ∀ q : Fin (n + 4), W2 (⟨1, by omega⟩ : Fin (n + 2)) q
            = (if q.val = 3 then (1 : ℝ) else 0) := by
          intro q
          dsimp only [W2]
          rw [if_neg (by omega : ¬ ((1 : ℕ) = 0)), if_pos rfl]
        have hb : b2 (⟨1, by omega⟩ : Fin (n + 2)) = 0 := by
          dsimp only [b2]
          rw [if_neg (by omega : ¬ ((1 : ℕ) = 0))]
        have hsum : (∑ q : Fin (n + 4), W2 (⟨1, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q)
            = Θ.evalAux 2 x (⟨3, by omega⟩ : Fin (n + 4)) := by
          rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
            hcolv (Θ.evalAux 2 x) 3 (by rw [hdim2]; omega) 1, one_mul]
        rw [hsum, hb, hYp, add_zero]
      have houtk : ∀ k : Fin n,
          Θ.evalAux 3 x (⟨k.val + 2, by omega⟩ : Fin (n + 2)) = z k := by
        intro k
        rw [hL2]
        have hW : ∀ q : Fin (n + 4), W2 (⟨k.val + 2, by omega⟩ : Fin (n + 2)) q
            = (if q.val = 4 + k.val then (1 : ℝ) else 0) := by
          intro q
          dsimp only [W2]
          rw [if_neg (by omega : ¬ (k.val + 2 = 0)), if_neg (by omega : ¬ (k.val + 2 = 1))]
          rw [show (k.val + 2) - 2 + 4 = 4 + k.val from by omega]
        have hb : b2 (⟨k.val + 2, by omega⟩ : Fin (n + 2)) = 0 := by
          dsimp only [b2]
          rw [if_neg (by omega : ¬ (k.val + 2 = 0))]
        have hsum : (∑ q : Fin (n + 4),
            W2 (⟨k.val + 2, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q)
            = Θ.evalAux 2 x (⟨4 + k.val, by omega⟩ : Fin (n + 4)) := by
          rw [Finset.sum_congr rfl (fun q _ => by rw [hW q]),
            hcolv (Θ.evalAux 2 x) (4 + k.val) (by rw [hdim2]; omega) 1, one_mul]
        rw [hsum, hb, hZp k, add_zero]
      have hrowW2 : ∀ q : Fin (n + 4),
          W2 (⟨0, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q
          = ((if q.val = 0 then s else 0) + (if q.val = 1 then s else 0)
              + (if q.val = 2 then s else 0)) * Θ.evalAux 2 x q := by
        intro q
        dsimp only [W2]
        rw [if_pos rfl]
        congr 1
        by_cases h0 : q.val = 0 <;> by_cases h1 : q.val = 1 <;> by_cases h2 : q.val = 2 <;>
          simp [h0, h1, h2]
      have hout0 : Θ.evalAux 3 x (⟨0, by omega⟩ : Fin (n + 2))
          = max H (c * max 0 (h / 2 - |y - t|)
              - ∑ k : Fin n, M k * max (beta k - z k) 0) := by
        rw [hL2]
        have hb : b2 (⟨0, by omega⟩ : Fin (n + 2)) = -(K / 2) := by
          dsimp only [b2]
          rw [if_pos rfl]
        have hsum : (∑ q : Fin (n + 4), W2 (⟨0, by omega⟩ : Fin (n + 2)) q * Θ.evalAux 2 x q)
            = s * Θ.evalAux 2 x (⟨0, by omega⟩ : Fin (n + 4))
              + s * Θ.evalAux 2 x (⟨1, by omega⟩ : Fin (n + 4))
              + s * Θ.evalAux 2 x (⟨2, by omega⟩ : Fin (n + 4)) := by
          rw [Finset.sum_congr rfl (fun q _ => hrowW2 q)]
          simp only [add_mul]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            hcolv (Θ.evalAux 2 x) 0 (by rw [hdim2]; omega) s,
            hcolv (Θ.evalAux 2 x) 1 (by rw [hdim2]; omega) s,
            hcolv (Θ.evalAux 2 x) 2 (by rw [hdim2]; omega) s]
        rw [hsum, hb, hB1, hB2, hB3]
        have eabs : max (H - qbar) 0 + max (qbar - H) 0 = |H - qbar| := by
          have h := habsform (H - qbar)
          rwa [show -(H - qbar) = qbar - H from by ring] at h
        have key : s * (s * (H + qbar + K)) + s * (s * max (H - qbar) 0)
            + s * (s * max (qbar - H) 0) + -(K / 2) = max H qbar := by
          have h1 : s * (s * (H + qbar + K)) = (1 / 2) * (H + qbar + K) := by
            rw [← mul_assoc, hs2]
          have h2 : s * (s * max (H - qbar) 0) = (1 / 2) * max (H - qbar) 0 := by
            rw [← mul_assoc, hs2]
          have h3 : s * (s * max (qbar - H) 0) = (1 / 2) * max (qbar - H) 0 := by
            rw [← mul_assoc, hs2]
          rw [h1, h2, h3]
          rw [show (1 / 2) * (H + qbar + K) + (1 / 2) * max (H - qbar) 0
                + (1 / 2) * max (qbar - H) 0 + -(K / 2)
              = (1 / 2) * (H + qbar + K)
                + ((1 / 2) * max (H - qbar) 0 + (1 / 2) * max (qbar - H) 0)
                + -(K / 2) from by ring]
          rw [show (1 / 2) * max (H - qbar) 0 + (1 / 2) * max (qbar - H) 0
              = (1 / 2) * |H - qbar| from by rw [← mul_add, eabs]]
          rw [← hmaxabs H qbar]
          ring
        rw [key]
        show max H (c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0)
          = max H (c * max 0 (h / 2 - |y - t|)
              - ∑ k : Fin n, M k * max (beta k - z k) 0)
        rcases le_total 0 (h / 2 - |y - t|) with hτ | hτ
        · have h1 : max 0 (h / 2 - |y - t|) = h / 2 - |y - t| :=
            le_antisymm (max_le hτ (le_refl (h / 2 - |y - t|))) (le_max_right 0 _)
          rw [h1]
        · have h1 : max 0 (h / 2 - |y - t|) = 0 :=
            le_antisymm (max_le (le_refl 0) hτ) (le_max_left 0 _)
          rw [h1, mul_zero, zero_sub]
          have hτc : c * (h / 2 - |y - t|) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc hτ
          have hS : 0 ≤ ∑ k : Fin n, M k * max (beta k - z k) 0 :=
            Finset.sum_nonneg (fun k _ => mul_nonneg (hM k) (le_max_right _ 0))
          have hq1 : c * (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0 ≤ H := by
            linarith
          have hm1 : max H (c * (h / 2 - |y - t|)
              - ∑ k : Fin n, M k * max (beta k - z k) 0) = H :=
            le_antisymm (max_le (le_refl H) hq1) (le_max_left H _)
          have hm2 : max H (-∑ k : Fin n, M k * max (beta k - z k) 0) = H :=
            le_antisymm (max_le (le_refl H) (by linarith)) (le_max_left H _)
          rw [hm1, hm2]
      funext i
      simp only [hcast]
      show Θ.evalAux 3 x i = (@Fin.cons (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
        (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
        (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)) i
      refine Fin.cases ?_ (fun j => ?_) i
      · refine hout0.trans ?_
        exact (@Fin.cons_zero (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
          (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
          (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z)).symm
      · refine Fin.cases ?_ (fun k => ?_) j
        · refine hout1.trans ?_
          refine (@Fin.cons_zero n (fun _ : Fin (n + 1) => ℝ) y z).symm.trans ?_
          exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
            (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
            (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) (0 : Fin (n + 1))).symm
        · refine (houtk k).trans ?_
          refine (@Fin.cons_succ n (fun _ : Fin (n + 1) => ℝ) y z k).symm.trans ?_
          exact (@Fin.cons_succ (n + 1) (fun _ : Fin ((n + 1) + 1) => ℝ)
            (max H (c * max 0 (h / 2 - |y - t|) - ∑ k : Fin n, M k * max (beta k - z k) 0))
            (@Fin.cons n (fun _ : Fin (n + 1) => ℝ) y z) k.succ).symm
    · refine statopia_math_node_392879283_d56da29a n c t h M alpha beta hc hh hM hdeg Θ s Ms K
        rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
      · intro i q
        simp only [hcast]
        dsimp only [Θ, W0, src0, coef0]
        rfl
      · intro i
        simp only [hcast]
        dsimp only [Θ, b0]
      · intro i q
        simp only [hcast]
        dsimp only [Θ, W1]
      · intro i
        simp only [hcast]
        dsimp only [Θ, b1]
      · intro i q
        simp only [hcast]
        dsimp only [Θ, W2]
      · intro i
        simp only [hcast]
        dsimp only [Θ, b2]
  /- @proof-region region.target-node.session.e925560c2d3f326f end -/

end
end Statlib.Imported

