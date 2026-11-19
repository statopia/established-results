import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_531190464_06763d63_1163a247
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_92df20b4f917458da66b
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_b1ab1b162d0249eeb48d
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ExternalNodes.Node_973268f8a33841f6bb4e

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207




open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
open PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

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
theorem statopia_math_node_3421482201_5d36318c : (∀ (c t h : ℝ) (hc : 0 ≤ c) (hh : 0 < h),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h3 : Θ.dim 3 = 2)
      (hout : Θ.dim (Θ.depth + 1) = 2),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
      (∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
        (fun i : Fin 2 =>
            Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
              (Fin.cast hout.symm i)) =
          fun i : Fin 2 =>
            if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + c ^ 2)) ∧
(∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2) (hd0 : n + 2 = Theta.dim 0) (hd1 : 2 * n + 4 = Theta.dim 1)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ) else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 ≤ Real.sqrt (1 + Ms ^ 2)) ∧
(∀ (n : ℕ) (c h : ℝ) (M : Fin n → ℝ)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2)) (hdepth : Theta.depth = 2)
    (hd1 : 2 * n + 4 = Theta.dim 1) (hd2 : n + 4 = Theta.dim 2)
    (hd3 : n + 2 = Theta.dim 3)
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2)) else 0)
    (hW2 : ∀ (i : Fin (n + 2)) (q : Fin (n + 4)),
      Theta.weight 2 (Fin.cast hd3 i) (Fin.cast hd2 q) =
        if i.val = 0 then
          (s * (if q.val = 0 then (1 : ℝ) else 0) + s * (if q.val = 1 then 1 else 0)
            + s * (if q.val = 2 then 1 else 0))
        else if i.val = 1 then (if q.val = 3 then (1 : ℝ) else 0)
        else (if q.val = (i.val - 2) + 4 then (1 : ℝ) else 0))
    (J : Finset (Fin (Theta.dim 2))) (hJ : J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 2) (y : ↥J → ℝ),
    ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
        (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2 ≤
      ∑ j : ↥J, (y j) ^ 2) ∧
(∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ)
    (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2)
    (hd0 : n + 2 = Theta.dim 0)
    (hd1 : 2 * n + 4 = Theta.dim 1)
    (hd2 : n + 4 = Theta.dim 2)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ)
              else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n))
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0)
            + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2))
        else 0),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 ≤ 1) := by
  /- @proof-region region.target-node.session.0c425061253476f1 begin -/
  have native_cross_statopia_math_node_1077073016_1a861ee7 : ∀ (I J : Finset (Fin 4))
    (hI : ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I))
    (hJ : ¬ ((2 : Fin 4) ∈ J ∧ (3 : Fin 4) ∈ J)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      (!![Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         Real.sqrt (1 / 2), 0, Real.sqrt (1 / 2), Real.sqrt (1 / 2);
         -Real.sqrt (1 / 2), 0, -Real.sqrt (1 / 2), -Real.sqrt (1 / 2);
         0, 1, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) I J ≤ 1 := statopia_math_node_531190464_06763d63.2.2.2.2.2.1
  have native_cross_statopia_math_node_3345600802_ddfd03e1 : ∀ (J : Finset (Fin 4))
    (hJ : ¬ ((1 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
      (!![Real.sqrt (1 / 2), Real.sqrt (1 / 2), Real.sqrt (1 / 2), 0;
         0, 0, 0, 1] : Matrix (Fin 2) (Fin 4) ℝ)
      (Finset.univ : Finset (Fin 2)) J ≤ 1 := statopia_math_node_531190464_06763d63.2.2.2.2.2.2.1
  have native_cross_statopia_math_node_3737643317_d6e359a6 : ∀ (c : ℝ) (hc : 0 ≤ c) (I : Finset (Fin 4))
    (hI : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (!![1, 0; 0, 1; 0, c; 0, -c] : Matrix (Fin 4) (Fin 2) ℝ) I Finset.univ ≤
      Real.sqrt (1 + c ^ 2) := statopia_math_node_531190464_06763d63.2.2.2.2.2.2.2
  have native_cross_statopia_math_node_3314998463_8a59d416 : ∀ (c t h : ℝ) (hc : 0 ≤ c) (hh : 0 < h),
    ∃ (Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (hdepth : Θ.depth = 2) (h0 : Θ.dim 0 = 2) (h3 : Θ.dim 3 = 2)
      (hout : Θ.dim (Θ.depth + 1) = 2),
      (∀ j, j ≤ 3 → Θ.dim j ≤ 5) ∧
      (∀ (H z : ℝ), 0 ≤ H → z ∈ Set.Icc (0 : ℝ) 1 →
        (fun i : Fin 2 =>
            Θ.eval (fun j : Fin (Θ.dim 0) => if (j : ℕ) = 0 then H else z)
              (Fin.cast hout.symm i)) =
          fun i : Fin 2 =>
            if (i : ℕ) = 0 then max H (c * max 0 (h / 2 - |z - t|)) else z) ∧
      PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct Θ ≤ Real.sqrt (1 + c ^ 2) := by
    intro c t h hc hh
    set s : ℝ := Real.sqrt (1 / 2) with hs_def
    set K : ℝ := c * (|t| + 1) with hK_def
    let W0 : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, 1; 0, c; 0, -c]
    let b0 : Fin 4 → ℝ := ![0, 0, -(c * t), c * t]
    let W1 : Matrix (Fin 4) (Fin 4) ℝ := !![s, 0, -s, -s; s, 0, s, s; -s, 0, -s, -s; 0, 1, 0, 0]
    let b1 : Fin 4 → ℝ := ![s * (c * h / 2 + K), -(s * (c * h / 2)), s * (c * h / 2), 0]
    let W2 : Matrix (Fin 2) (Fin 4) ℝ := !![s, s, s, 0; 0, 0, 0, 1]
    let b2 : Fin 2 → ℝ := ![-K / 2, 0]
    let Θ : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN :=
      { depth := 2
        dim := fun j => match j with | 0 => 2 | 1 => 4 | 2 => 4 | _ => 2
        weight := fun j => match j with | 0 => W0 | 1 => W1 | 2 => W2 | _ => 0
        bias := fun j => match j with | 0 => b0 | 1 => b1 | 2 => b2 | _ => 0 }
    have hout : Θ.dim (Θ.depth + 1) = 2 := rfl
    refine ⟨Θ, rfl, rfl, rfl, hout, ?_, ?_, ?_⟩
    · intro j hj
      interval_cases j
      · show (2 : ℕ) ≤ 5
        norm_num
      · show (4 : ℕ) ≤ 5
        norm_num
      · show (4 : ℕ) ≤ 5
        norm_num
      · show (2 : ℕ) ≤ 5
        norm_num
    · intro H z hH hz
      have hz0 : 0 ≤ z := hz.1
      have hz1 : z ≤ 1 := hz.2
      set x : Fin (Θ.dim 0) → ℝ := fun j => if (j : ℕ) = 0 then H else z with hx_def
      have hx0 : x 0 = H := by simp [hx_def]
      have hx1 : x 1 = z := by simp [hx_def]
      have hs2 : s * s = 1 / 2 := by
        have h : s ^ 2 = 1 / 2 := by
          rw [hs_def]
          exact Real.sq_sqrt (by norm_num)
        rwa [pow_two] at h
      have hs_nonneg : 0 ≤ s := by
        rw [hs_def]; positivity
      have hmax : ∀ a : ℝ, max a 0 + max (-a) 0 = |a| := by
        intro a
        rcases lt_trichotomy a 0 with h | h | h
        · have h1 : max a 0 = 0 := by rw [max_def, if_pos (le_of_lt h)]
          have h2 : max (-a) 0 = -a := by rw [max_def, if_neg (by linarith : ¬ -a ≤ 0)]
          rw [h1, h2, abs_of_neg h]; ring
        · subst h; simp
        · have h1 : max a 0 = a := by rw [max_def, if_neg (by linarith : ¬ a ≤ 0)]
          have h2 : max (-a) 0 = 0 := by rw [max_def, if_pos (by linarith : -a ≤ 0)]
          rw [h1, h2, abs_of_pos h]; ring
      have hmaxabs : ∀ a b : ℝ, max a b = (a + b) / 2 + |a - b| / 2 := by
        intro a b
        rcases lt_trichotomy a b with h | h | h
        · rw [max_def, if_pos (le_of_lt h), abs_of_nonpos (by linarith : a - b ≤ 0)]; ring
        · subst h; rw [max_self, sub_self, abs_zero]; ring
        · rw [max_def, if_neg (by linarith : ¬ a ≤ b), abs_of_nonneg (by linarith : 0 ≤ a - b)]
          ring
      let p3 : ℝ := max (c * z - c * t) 0
      let p4 : ℝ := max (-(c * z) + c * t) 0
      let q : ℝ := c * (h / 2) - (p3 + p4)
      have hp34 : p3 + p4 = c * |z - t| := by
        have h1 : p3 + p4 = |c * z - c * t| := by
          dsimp only [p3, p4]
          have h2 : -(c * z - c * t) = -(c * z) + c * t := by ring
          rw [← h2]
          exact hmax (c * z - c * t)
        rw [h1, show c * z - c * t = c * (z - t) by ring, abs_mul, abs_of_nonneg hc]
      have hq : q = c * (h / 2 - |z - t|) := by
        dsimp only [q]
        rw [hp34]; ring
      have hqK : p3 + p4 ≤ K := by
        rw [hp34, hK_def]
        refine mul_le_mul_of_nonneg_left ?_ hc
        have h1 : |z - t| ≤ |z| + |t| := by
          have h2 : z - t = z + -t := by ring
          rw [h2]
          calc |z + -t| ≤ |z| + |(-t)| := abs_add_le _ _
            _ = |z| + |t| := by rw [abs_neg]
        have h3 : |z| ≤ 1 := by rw [abs_of_nonneg hz0]; exact hz1
        linarith
      have hHqK : 0 ≤ H + q + K := by
        have h4 : 0 ≤ c * (h / 2) := mul_nonneg hc (by linarith)
        have h5 : q = c * (h / 2) - (p3 + p4) := rfl
        rw [h5]; linarith
      set u1 : ℝ := s * (H + q + K) with hu1
      set u2 : ℝ := max (s * (H - q)) 0 with hu2
      set u3 : ℝ := max (s * (q - H)) 0 with hu3
      have step1 : ∀ i : Fin 4, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 x i = max ((∑ q' : Fin 2, W0 i q' * x q') + b0 i) 0 := by
        intro i; rfl
      have hy1 : ∀ i : Fin 4, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 x i = ![H, z, p3, p4] i := by
        intro i
        rw [step1 i]
        fin_cases i <;>
          (simp [W0, b0, hx0, hx1, Fin.sum_univ_two, hH, hz0, p3, p4] <;> try rfl <;>
            try (congr 1; ring))
      have step2 : ∀ i : Fin 4, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x i
          = max ((∑ q' : Fin 4, W1 i q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 x q') + b1 i) 0 := by
        intro i; rfl
      have step2' : ∀ i : Fin 4, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x i
          = max ((∑ q' : Fin 4, W1 i q' * ![H, z, p3, p4] q') + b1 i) 0 := by
        intro i
        rw [step2 i]
        rw [show (∑ q' : Fin 4, W1 i q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 1 x q')
            = (∑ q' : Fin 4, W1 i q' * ![H, z, p3, p4] q') from by
          refine Finset.sum_congr rfl (fun q' _ => ?_)
          rw [hy1 q']]
      have e0 : (∑ q' : Fin 4, W1 0 q' * ![H, z, p3, p4] q') + b1 0 = s * (H + q + K) := by
        simp [W1, b1, Fin.sum_univ_four, q] <;> ring
      have e1 : (∑ q' : Fin 4, W1 1 q' * ![H, z, p3, p4] q') + b1 1 = s * (H - q) := by
        simp [W1, b1, Fin.sum_univ_four, q] <;> ring
      have e2 : (∑ q' : Fin 4, W1 2 q' * ![H, z, p3, p4] q') + b1 2 = s * (q - H) := by
        simp [W1, b1, Fin.sum_univ_four, q] <;> ring
      have e3 : (∑ q' : Fin 4, W1 3 q' * ![H, z, p3, p4] q') + b1 3 = z := by
        simp [W1, b1, Fin.sum_univ_four] <;> ring
      have y2_0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x 0 = u1 := by
        rw [step2' 0, e0, ← hu1]
        exact max_eq_left (by rw [hu1]; exact mul_nonneg hs_nonneg hHqK)
      have y2_1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x 1 = u2 := by
        rw [step2' 1, e1, ← hu2]
      have y2_2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x 2 = u3 := by
        rw [step2' 2, e2, ← hu3]
      have y2_3 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x 3 = z := by
        rw [step2' 3, e3, max_eq_left hz0]
      have h1u : s * u1 = (H + q + K) / 2 := by
        rw [hu1, show s * (s * (H + q + K)) = (s * s) * (H + q + K) by ring, hs2]
        ring
      have h2u : u2 + u3 = s * |H - q| := by
        rw [hu2, hu3]
        have hr : s * (q - H) = -(s * (H - q)) := by ring
        rw [hr, hmax (s * (H - q)), abs_mul, abs_of_nonneg hs_nonneg]
      have h3u : s * (u2 + u3) = |H - q| / 2 := by
        rw [h2u, show s * (s * |H - q|) = (s * s) * |H - q| by ring, hs2]
        ring
      have key : s * u1 + s * u2 + s * u3 - K / 2 = max H q := by
        have e : s * u1 + s * u2 + s * u3 - K / 2 = s * u1 + s * (u2 + u3) - K / 2 := by
          ring
        rw [e, h1u, h3u, hmaxabs H q]
        ring
      have f0 : (∑ q' : Fin 4, W2 0 q' * ![u1, u2, u3, z] q') + b2 0
          = s * u1 + s * u2 + s * u3 - K / 2 := by
        simp [W2, b2, Fin.sum_univ_four] <;> ring
      have f1 : (∑ q' : Fin 4, W2 1 q' * ![u1, u2, u3, z] q') + b2 1 = z := by
        simp [W2, b2, Fin.sum_univ_four] <;> ring
      have y3_0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 3 x 0 = max H q := by
        have h0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 3 x 0 = (∑ q' : Fin 4, W2 0 q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x q') + b2 0 := rfl
        rw [h0]
        rw [show (∑ q' : Fin 4, W2 0 q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x q')
            = (∑ q' : Fin 4, W2 0 q' * ![u1, u2, u3, z] q') from by
          refine Finset.sum_congr rfl (fun q' _ => ?_)
          fin_cases q' <;> simp [y2_0, y2_1, y2_2, y2_3]]
        rw [f0, key]
      have y3_1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 3 x 1 = z := by
        have h0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 3 x 1 = (∑ q' : Fin 4, W2 1 q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x q') + b2 1 := rfl
        rw [h0]
        rw [show (∑ q' : Fin 4, W2 1 q' * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 2 x q')
            = (∑ q' : Fin 4, W2 1 q' * ![u1, u2, u3, z] q') from by
          refine Finset.sum_congr rfl (fun q' _ => ?_)
          fin_cases q' <;> simp [y2_0, y2_1, y2_2, y2_3]]
        rw [f1]
      have hmulmax : ∀ τ : ℝ, c * max 0 τ = max 0 (c * τ) := by
        intro τ
        rcases le_total 0 τ with h | h
        · rw [max_eq_right h, max_eq_right (mul_nonneg hc h)]
        · rcases eq_or_lt_of_le hc with hc' | hc'
          · rw [← hc']; simp
          · have hcτ : c * τ ≤ 0 := by
              simpa using mul_le_mul_of_nonneg_left h hc
            rw [max_eq_left h, max_eq_left hcτ]
            ring
      have hfin : max H q = max H (c * max 0 (h / 2 - |z - t|)) := by
        rw [hq, hmulmax (h / 2 - |z - t|), ← max_assoc, max_eq_left hH]
      funext i
      fin_cases i
      · show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 3 x 0 = max H (c * max 0 (h / 2 - |z - t|))
        rw [y3_0, hfin]
      · show PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.evalAux Θ 3 x 1 = z
        rw [y3_1]
    · have hsub_nonneg : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
          (J : Finset (Fin q)), 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm W I J := by
        intro p q W I J
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
        split_ifs with h
        · exact norm_nonneg _
        · exact le_refl 0
      have hfac_nonneg : ∀ j : ℕ, 0 ≤ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j := by
        intro j
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
        refine Real.sSup_nonneg ?_
        rintro x ⟨I, J, hI, hJ, rfl⟩
        exact hsub_nonneg _ I J
      have hfac0 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 0 ≤ Real.sqrt (1 + c ^ 2) := by
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
        refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
        rintro v ⟨I, J, hI, hJ, rfl⟩
        have hJuniv : J = Finset.univ := hJ
        rw [hJuniv]
        have hnot : ¬ ((2 : Fin 4) ∈ I ∧ (3 : Fin 4) ∈ I) := by
          rintro ⟨h2, h3⟩
          have hneg : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 0 2 = -PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 0 3 := by
            refine Prod.ext ?_ ?_
            · funext q
              fin_cases q <;> simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, W0]
            · simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, b0]
          have h23 : (2 : Fin 4) ≠ 3 := by decide
          exact (hI 2 h2 3 h3 h23) hneg
        exact native_cross_statopia_math_node_3737643317_d6e359a6 c hc I hnot
      have hfac1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 1 ≤ 1 := by
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
        refine Real.sSup_le ?_ zero_le_one
        rintro v ⟨I, J, hI, hJ, rfl⟩
        have hnotI : ¬ ((1 : Fin 4) ∈ I ∧ (2 : Fin 4) ∈ I) := by
          rintro ⟨h1, h2⟩
          have hneg : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 1 1 = -PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 1 2 := by
            refine Prod.ext ?_ ?_
            · funext q
              fin_cases q <;> simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, W1]
            · simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, b1]
          have h12 : (1 : Fin 4) ≠ 2 := by decide
          exact (hI 1 h1 2 h2 h12) hneg
        have hnotJ : ¬ ((2 : Fin 4) ∈ J ∧ (3 : Fin 4) ∈ J) := by
          rintro ⟨h2, h3⟩
          have hneg : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 0 2 = -PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 0 3 := by
            refine Prod.ext ?_ ?_
            · funext q
              fin_cases q <;> simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, W0]
            · simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, b0]
          have h23 : (2 : Fin 4) ≠ 3 := by decide
          exact (hJ 2 h2 3 h3 h23) hneg
        exact native_cross_statopia_math_node_1077073016_1a861ee7 I J hnotI hnotJ
      have hfac2 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 2 ≤ 1 := by
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
        refine Real.sSup_le ?_ zero_le_one
        rintro v ⟨I, J, hI, hJ, rfl⟩
        have hIuniv : I = Finset.univ := hI
        rw [hIuniv]
        have hnotJ : ¬ ((1 : Fin 4) ∈ J ∧ (2 : Fin 4) ∈ J) := by
          rintro ⟨h1, h2⟩
          have hneg : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 1 1 = -PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Θ 1 2 := by
            refine Prod.ext ?_ ?_
            · funext q
              fin_cases q <;> simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, W1]
            · simp [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair, Θ, b1]
          have h12 : (1 : Fin 4) ≠ 2 := by decide
          exact (hJ 1 h1 2 h2 h12) hneg
        exact native_cross_statopia_math_node_3345600802_ddfd03e1 J hnotJ
      have hpe : ∏ j ∈ Finset.range 3, PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ j
          = PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 2 := by
        rw [show (3 : ℕ) = 0 + 1 + 1 + 1 by norm_num]
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
          Finset.prod_range_zero]
        ring
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.splitNormProduct, show Θ.depth + 1 = 3 from rfl, hpe]
      calc PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 0 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 1 * PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Θ 2
          ≤ Real.sqrt (1 + c ^ 2) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul hfac0 hfac1 (hfac_nonneg 1) (Real.sqrt_nonneg _))
              hfac2 (hfac_nonneg 2) ?_
            exact mul_nonneg (Real.sqrt_nonneg _) zero_le_one
        _ = Real.sqrt (1 + c ^ 2) := by ring
  have native_cross_statopia_math_node_2731678451_1cc6629d : ∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ) (hc : 0 ≤ c) (hh : 0 < h)
    (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2) (hd0 : n + 2 = Theta.dim 0) (hd1 : 2 * n + 4 = Theta.dim 1)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ) else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n)),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 0 ≤ Real.sqrt (1 + Ms ^ 2) := by
    intro n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hW0 hb0
    let σ : Fin (2 * n + 4) → Fin (n + 2) := fun i =>
      if hh1 : i.val < n + 2 then ⟨i.val, hh1⟩
      else if hh2 : i.val < n + 4 then ⟨1, by omega⟩
      else ⟨i.val - (n + 2), by have hi := i.isLt; omega⟩
    let γ : Fin (2 * n + 4) → ℝ := fun i =>
      if i.val < n + 2 then 1 else if i.val = n + 2 then Ms else if i.val = n + 3 then -Ms else -Ms
    have hrow : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
        Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) = if q = σ i then γ i else 0 := by
      intro i q
      simpa only [σ, γ] using hW0 i q
    apply Real.sSup_le _ (Real.sqrt_nonneg _)
    rintro d ⟨I, J, hI, hJ, rfl⟩
    have hJu : J = Finset.univ := by simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet] using hJ
    rw [hJu]
    have hIadm : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 0 i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 0 j) := by
      simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hdepth] using hI
    have hune : (Finset.univ : Finset (Fin (Theta.dim 0))).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm
    by_cases hIn : I.Nonempty
    · rw [if_pos ⟨hIn, hune⟩]
      have hsum : ∀ v : ↥(Finset.univ : Finset (Fin (Theta.dim 0))) → ℝ,
          ∑ i : ↥I, (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), Theta.weight 0 ↑i ↑j * v j) ^ 2
            ≤ (1 + Ms ^ 2) * ∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), (v j) ^ 2 := by
        intro v
        have hrt0 : ∀ a : Fin (Theta.dim 0), Fin.cast hd0 (Fin.cast hd0.symm a) = a :=
          fun a => Fin.ext (by simp)
        have hrt0' : ∀ a : Fin (n + 2), Fin.cast hd0.symm (Fin.cast hd0 a) = a :=
          fun a => Fin.ext (by simp)
        have hrt1 : ∀ a : Fin (Theta.dim 1), Fin.cast hd1 (Fin.cast hd1.symm a) = a :=
          fun a => Fin.ext (by simp)
        set W₀ : Fin (Theta.dim 0) → ℝ := fun j => v ⟨j, Finset.mem_univ j⟩ with hW₀
        have hcoe : ∀ f : (↥(Finset.univ : Finset (Fin (Theta.dim 0)))) → ℝ,
            (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), f j)
              = ∑ j : Fin (Theta.dim 0), f ⟨j, Finset.mem_univ j⟩ := by
          intro f
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach (Finset.univ : Finset (Fin (Theta.dim 0)))
            (fun j => f ⟨j, Finset.mem_univ j⟩)
        have hentry : ∀ (i : ↥I) (j : Fin (Theta.dim 0)),
            Theta.weight 0 (↑i) j
              = if j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))
                  then γ (Fin.cast hd1.symm (↑i)) else 0 := by
          intro i j
          have h1 := hrow (Fin.cast hd1.symm (↑i)) (Fin.cast hd0.symm j)
          rw [hrt1 (↑i), hrt0 j] at h1
          rw [h1]
          have hiff : ((Fin.cast hd0.symm j) = σ (Fin.cast hd1.symm (↑i)))
              ↔ (j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) := by
            constructor
            · intro h; rw [← hrt0 j, h]
            · intro h; rw [h]; exact hrt0' _
          simp only [hiff]
        have hrowsum : ∀ i : ↥I,
            (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), Theta.weight 0 (↑i) (↑j) * v j)
              = γ (Fin.cast hd1.symm (↑i)) * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) := by
          intro i
          rw [hcoe (fun j => Theta.weight 0 (↑i) (↑j) * v j)]
          have hstep : ∀ j : Fin (Theta.dim 0),
              Theta.weight 0 (↑i) j * v ⟨j, Finset.mem_univ j⟩
                = if j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))
                    then γ (Fin.cast hd1.symm (↑i)) * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i))))
                    else 0 := by
            intro j
            rw [hentry i j]
            by_cases h : j = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))
            · rw [if_pos h, if_pos h, h]
            · rw [if_neg h, if_neg h, zero_mul]
          rw [Finset.sum_congr rfl (fun j _ => hstep j)]
          rw [Finset.sum_ite_eq']
          simp
        have hgoal1 : (∑ i : ↥I,
              (∑ j : ↥(Finset.univ : Finset (Fin (Theta.dim 0))), Theta.weight 0 (↑i) (↑j) * v j) ^ 2)
            = ∑ i : ↥I,
                γ (Fin.cast hd1.symm (↑i)) ^ 2
                  * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hrowsum i]; ring
        have hkval : ∀ i : ↥I, (Fin.cast hd1.symm (↑i) : Fin (2 * n + 4)).val = (↑i : Fin (Theta.dim 1)).val :=
          fun i => by simp
        have hc2 : Fin.cast hd1 (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
            = (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) := Fin.ext (by simp)
        have hc3 : Fin.cast hd1 (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
            = (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) := Fin.ext (by simp)
        have hσ2 : σ (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = ⟨1, by omega⟩ := by
          have e1 : ¬ ((⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
          have e2 : (⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val < n + 4 := by simp
          simp only [σ]
          rw [dif_neg e1, dif_pos e2]
        have hσ3 : σ (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = ⟨1, by omega⟩ := by
          have e1 : ¬ ((⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
          have e2 : (⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val < n + 4 := by simp
          simp only [σ]
          rw [dif_neg e1, dif_pos e2]
        have hγ2 : γ (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) = Ms := by
          simp only [γ]
          simp
        have hγ3 : γ (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) = -Ms := by
          simp only [γ]
          simp
        have hb2 : Theta.bias 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) = -(Ms * t) := by
          have e1 : ¬ ((⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
          have e2 : (⟨n + 2, by omega⟩ : Fin (2 * n + 4)).val = n + 2 := by simp
          rw [← hc2, hb0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)), dif_neg e1, dif_pos e2]
        have hb3 : Theta.bias 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) = Ms * t := by
          have e1 : ¬ ((⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val < n + 2) := by simp
          have e2 : ¬ ((⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val = n + 2) := by simp
          have e3 : (⟨n + 3, by omega⟩ : Fin (2 * n + 4)).val = n + 3 := by simp
          rw [← hc3, hb0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)), dif_neg e1, dif_neg e2, dif_pos e3]
        have hw2 : ∀ q : Fin (Theta.dim 0),
            Theta.weight 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) q
              = if Fin.cast hd0.symm q = (⟨1, by omega⟩ : Fin (n + 2)) then Ms else 0 := by
          intro q
          have h1 := hrow (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) (Fin.cast hd0.symm q)
          rw [hc2, hrt0 q, hσ2, hγ2] at h1
          exact h1
        have hw3 : ∀ q : Fin (Theta.dim 0),
            Theta.weight 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) q
              = if Fin.cast hd0.symm q = (⟨1, by omega⟩ : Fin (n + 2)) then -Ms else 0 := by
          intro q
          have h1 := hrow (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) (Fin.cast hd0.symm q)
          rw [hc3, hrt0 q, hσ3, hγ3] at h1
          exact h1
        have hexcl : ¬ ((⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) ∈ I
            ∧ (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) ∈ I) := by
          rintro ⟨h2, h3⟩
          refine hIadm _ h2 _ h3 (by simp) ?_
          have hw : (fun q => Theta.weight 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) q)
              = -(fun q => Theta.weight 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) q) := by
            funext q
            change Theta.weight 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) q
              = -Theta.weight 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) q
            rw [hw2 q, hw3 q]
            by_cases hq : Fin.cast hd0.symm q = (⟨1, by omega⟩ : Fin (n + 2))
            · rw [if_pos hq, if_pos hq]; ring
            · rw [if_neg hq, if_neg hq]; ring
          have hb : Theta.bias 0 (⟨n + 2, by omega⟩ : Fin (Theta.dim 1))
              = -(Theta.bias 0 (⟨n + 3, by omega⟩ : Fin (Theta.dim 1))) := by
            rw [hb2, hb3]
          simpa only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair] using Prod.ext hw hb
  
        have hγL : ∀ i : ↥I, (↑i : Fin (Theta.dim 1)).val < n + 2 →
            γ (Fin.cast hd1.symm (↑i)) ^ 2 = 1 := by
          intro i hi
          simp only [γ]
          rw [hkval i, if_pos hi]
          ring
        have hγH : ∀ i : ↥I, ¬ (↑i : Fin (Theta.dim 1)).val < n + 2 →
            γ (Fin.cast hd1.symm (↑i)) ^ 2 = Ms ^ 2 := by
          intro i hi
          simp only [γ]
          rw [hkval i, if_neg hi]
          split_ifs <;> ring
        have hcolval : ∀ (kk : Fin (2 * n + 4)), kk.val < n + 2 → (σ kk).val = kk.val := by
          intro kk hkk
          simp only [σ]
          rw [dif_pos hkk]
        have hcolL : ∀ i : ↥I, (↑i : Fin (Theta.dim 1)).val < n + 2 →
            (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))).val = (↑i : Fin (Theta.dim 1)).val := by
          intro i hi
          have h1 : (σ (Fin.cast hd1.symm (↑i))).val = (↑i : Fin (Theta.dim 1)).val := by
            rw [hcolval (Fin.cast hd1.symm (↑i)) (by rw [hkval i]; exact hi), hkval i]
          simpa using h1
        have hcol4 : ∀ (kk : Fin (2 * n + 4)), ¬ kk.val < n + 2 →
            (σ kk).val = if kk.val < n + 4 then 1 else kk.val - (n + 2) := by
          intro kk hkk
          simp only [σ]
          rw [dif_neg hkk]
          by_cases h4 : kk.val < n + 4
          · rw [dif_pos h4, if_pos h4]
          · rw [dif_neg h4, if_neg h4]
        have hcolH : ∀ i : ↥I, ¬ (↑i : Fin (Theta.dim 1)).val < n + 2 →
            (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))).val
              = if (↑i : Fin (Theta.dim 1)).val < n + 4 then 1
                else (↑i : Fin (Theta.dim 1)).val - (n + 2) := by
          intro i hi
          have h1 : (σ (Fin.cast hd1.symm (↑i))).val
              = if (Fin.cast hd1.symm (↑i)).val < n + 4 then 1
                else (Fin.cast hd1.symm (↑i)).val - (n + 2) :=
            hcol4 _ (by rw [hkval i]; exact hi)
          rw [hkval i] at h1
          simpa using h1
        have hInjL : ∀ a ∈ (Finset.univ.filter (fun i : ↥I => (↑i : Fin (Theta.dim 1)).val < n + 2)),
            ∀ b ∈ (Finset.univ.filter (fun i : ↥I => (↑i : Fin (Theta.dim 1)).val < n + 2)),
            Fin.cast hd0 (σ (Fin.cast hd1.symm (↑a))) = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑b))) →
              a = b := by
          intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 := hcolL a ha
          have h2 := hcolL b hb
          rw [hab] at h1
          rw [h1] at h2
          exact Subtype.ext (Fin.ext h2)
        have hInjH : ∀ a ∈ (Finset.univ.filter (fun i : ↥I => ¬ (↑i : Fin (Theta.dim 1)).val < n + 2)),
            ∀ b ∈ (Finset.univ.filter (fun i : ↥I => ¬ (↑i : Fin (Theta.dim 1)).val < n + 2)),
            Fin.cast hd0 (σ (Fin.cast hd1.symm (↑a))) = Fin.cast hd0 (σ (Fin.cast hd1.symm (↑b))) →
              a = b := by
          intro a ha b hb hab
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have h1 := hcolH a ha
          have h2 := hcolH b hb
          rw [hab] at h1
          have hsa := (a : Fin (Theta.dim 1)).isLt
          have hsb := (b : Fin (Theta.dim 1)).isLt
          by_cases h4a : (↑a : Fin (Theta.dim 1)).val < n + 4
          · by_cases h4b : (↑b : Fin (Theta.dim 1)).val < n + 4
            · have ea : (↑a : Fin (Theta.dim 1)).val = n + 2 ∨ (↑a : Fin (Theta.dim 1)).val = n + 3 := by
                omega
              have eb : (↑b : Fin (Theta.dim 1)).val = n + 2 ∨ (↑b : Fin (Theta.dim 1)).val = n + 3 := by
                omega
              rcases ea with ea | ea <;> rcases eb with eb | eb
              · exact Subtype.ext (Fin.ext (by omega))
              · exfalso
                have m2 : (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                  have e : (↑a : Fin (Theta.dim 1)) = ⟨n + 2, by omega⟩ := Fin.ext (by omega)
                  rw [← e]; exact a.property
                have m3 : (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                  have e : (↑b : Fin (Theta.dim 1)) = ⟨n + 3, by omega⟩ := Fin.ext (by omega)
                  rw [← e]; exact b.property
                exact hexcl ⟨m2, m3⟩
              · exfalso
                have m2 : (⟨n + 2, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                  have e : (↑b : Fin (Theta.dim 1)) = ⟨n + 2, by omega⟩ := Fin.ext (by omega)
                  rw [← e]; exact b.property
                have m3 : (⟨n + 3, by omega⟩ : Fin (Theta.dim 1)) ∈ I := by
                  have e : (↑a : Fin (Theta.dim 1)) = ⟨n + 3, by omega⟩ := Fin.ext (by omega)
                  rw [← e]; exact a.property
                exact hexcl ⟨m2, m3⟩
              · exact Subtype.ext (Fin.ext (by omega))
            · rw [if_pos h4a] at h1
              rw [if_neg h4b] at h2
              rw [h1] at h2
              omega
          · by_cases h4b : (↑b : Fin (Theta.dim 1)).val < n + 4
            · rw [if_neg h4a] at h1
              rw [if_pos h4b] at h2
              rw [h1] at h2
              omega
            · rw [if_neg h4a] at h1
              rw [if_neg h4b] at h2
              rw [h1] at h2
              exact Subtype.ext (Fin.ext (by omega))
        have hsplit : (∑ i : ↥I,
                γ (Fin.cast hd1.symm (↑i)) ^ 2
                  * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
            = (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2
                  then W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0)
              + (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2 then 0
                  else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases hp : (↑i : Fin (Theta.dim 1)).val < n + 2
          · rw [if_pos hp, if_pos hp, hγL i hp]
            ring
          · rw [if_neg hp, if_neg hp, hγH i hp]
            ring
        have hlow : (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2
                  then W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0)
            ≤ ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 := by
          rw [← Finset.sum_filter]
          rw [← Finset.sum_image (f := fun j : Fin (Theta.dim 0) => W₀ j ^ 2) hInjL]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => sq_nonneg (W₀ j))
        have hhigh : (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2 then 0
                  else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
            ≤ Ms ^ 2 * ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 := by
          have hswap : ∀ i : ↥I, (if (↑i : Fin (Theta.dim 1)).val < n + 2 then (0 : ℝ)
                else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
              = if ¬ ((↑i : Fin (Theta.dim 1)).val < n + 2)
                then Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0 := by
            intro i
            by_cases h : (↑i : Fin (Theta.dim 1)).val < n + 2
            · rw [if_pos h, if_neg (fun hn => hn h)]
            · rw [if_neg h, if_pos h]
          rw [Finset.sum_congr rfl (fun i _ => hswap i)]
          rw [← Finset.sum_filter (s := (Finset.univ : Finset ↥I))
            (p := fun i : ↥I => ¬ ((↑i : Fin (Theta.dim 1)).val < n + 2))
            (f := fun i : ↥I => Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)]
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Ms)
          rw [← Finset.sum_image (f := fun j : Fin (Theta.dim 0) => W₀ j ^ 2) hInjH]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun j _ _ => sq_nonneg (W₀ j))
        rw [hgoal1, hcoe (fun j => (v j) ^ 2)]
        rw [hsplit]
        calc (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2
                  then W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2 else 0)
              + (∑ i : ↥I, if (↑i : Fin (Theta.dim 1)).val < n + 2 then 0
                  else Ms ^ 2 * W₀ (Fin.cast hd0 (σ (Fin.cast hd1.symm (↑i)))) ^ 2)
            ≤ (∑ j : Fin (Theta.dim 0), W₀ j ^ 2) + Ms ^ 2 * ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 :=
              add_le_add hlow hhigh
          _ = (1 + Ms ^ 2) * ∑ j : Fin (Theta.dim 0), W₀ j ^ 2 := by ring
      have hS : ∀ x : EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin (Theta.dim 0))),
          ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥(Finset.univ : Finset (Fin (Theta.dim 0)))) => Theta.weight 0 ↑i ↑j)) x‖
            ≤ Real.sqrt (1 + Ms ^ 2) * ‖x‖ := by
        intro x
        set A : Matrix ↥I ↥(Finset.univ : Finset (Fin (Theta.dim 0))) ℝ :=
          fun i j => Theta.weight 0 ↑i ↑j with hA
        have hsq : ∀ r : ℝ, ‖r‖ ^ 2 = r ^ 2 := fun r => by
          rw [Real.norm_eq_abs, pow_two, pow_two, abs_mul_abs_self]
        have hnormx : ‖x‖ ^ 2 = ∑ j, (x.ofLp j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl (fun j _ => hsq (x.ofLp j))
        have hnormAx : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 = ∑ i : ↥I, (∑ j, A i j * x.ofLp j) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Matrix.ofLp_toEuclideanLin_apply]
          exact hsq _
        have hbnd : ∑ i : ↥I, (∑ j, A i j * x.ofLp j) ^ 2 ≤ (1 + Ms ^ 2) * ∑ j, (x.ofLp j) ^ 2 := by
          simpa only [hA] using hsum x.ofLp
        have hkeysq : ‖(Matrix.toEuclideanLin A) x‖ ^ 2 ≤ (1 + Ms ^ 2) * ‖x‖ ^ 2 := by
          rw [hnormAx, hnormx]
          exact hbnd
        calc ‖(Matrix.toEuclideanLin A) x‖
            = Real.sqrt (‖(Matrix.toEuclideanLin A) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((1 + Ms ^ 2) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hkeysq
          _ = Real.sqrt (1 + Ms ^ 2) * Real.sqrt (‖x‖ ^ 2) := by
                rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 1 + Ms ^ 2)]
          _ = Real.sqrt (1 + Ms ^ 2) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
      unfold PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm
      apply ContinuousLinearMap.opNorm_le_bound
      · positivity
      · intro x
        simp only [LinearMap.coe_toContinuousLinearMap']
        exact hS x
    · rw [if_neg (fun h => hIn h.1)]
      exact Real.sqrt_nonneg _
  have native_cross_statopia_math_node_3295828213_248db081 : ∀ (n : ℕ) (c h : ℝ) (M : Fin n → ℝ)
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ) (hs : s = Real.sqrt (1 / 2)) (hdepth : Theta.depth = 2)
    (hd1 : 2 * n + 4 = Theta.dim 1) (hd2 : n + 4 = Theta.dim 2)
    (hd3 : n + 2 = Theta.dim 3)
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0) + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0) - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - ∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2)) else 0)
    (hW2 : ∀ (i : Fin (n + 2)) (q : Fin (n + 4)),
      Theta.weight 2 (Fin.cast hd3 i) (Fin.cast hd2 q) =
        if i.val = 0 then
          (s * (if q.val = 0 then (1 : ℝ) else 0) + s * (if q.val = 1 then 1 else 0)
            + s * (if q.val = 2 then 1 else 0))
        else if i.val = 1 then (if q.val = 3 then (1 : ℝ) else 0)
        else (if q.val = (i.val - 2) + 4 then (1 : ℝ) else 0))
    (J : Finset (Fin (Theta.dim 2))) (hJ : J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 2) (y : ↥J → ℝ),
    ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
        (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2 ≤
      ∑ j : ↥J, (y j) ^ 2 := by
    intro n c h M Theta s Ms K hs hdepth hd1 hd2 hd3 hW1 hb1 hW2 J hJ y
    have hd_ne : ¬ (1 = Theta.depth) := by omega
    have hJc : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 i ≠ -PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 j := by
      have h := hJ
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hdepth, if_neg (by norm_num : ¬(1 = 2)), Set.mem_setOf_eq] at h
      exact h
    have h1v : (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4)).val = 1 := rfl
    have h2v : (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4)).val = 2 := rfl
    have hrow_eq :
        PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) =
          -PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) := by
      have hw :
          (fun q => Theta.weight 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) q) =
            -(fun q => Theta.weight 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) q) := by
        funext q
        show Theta.weight 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) q =
          -Theta.weight 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) q
        have hq : Fin.cast hd1 (Fin.cast hd1.symm q) = q := Fin.ext rfl
        have e1 := hW1 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4)) (Fin.cast hd1.symm q)
        have e2 := hW1 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4)) (Fin.cast hd1.symm q)
        rw [hq] at e1 e2
        rw [e1, e2, h1v, h2v]
        rw [if_neg (by norm_num : ¬((1:ℕ) = 0)), if_pos (by norm_num : ((1:ℕ) = 1)),
          if_neg (by norm_num : ¬((2:ℕ) = 0)), if_neg (by norm_num : ¬((2:ℕ) = 1)),
          if_pos (by norm_num : ((2:ℕ) = 2))]
        ring
      have hb :
          Theta.bias 1 (Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) =
            -Theta.bias 1 (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) := by
        have e1 := hb1 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))
        have e2 := hb1 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))
        rw [e1, e2, h1v, h2v]
        rw [if_neg (by norm_num : ¬((1:ℕ) = 0)), if_pos (by norm_num : ((1:ℕ) = 1)),
          if_neg (by norm_num : ¬((2:ℕ) = 0)), if_neg (by norm_num : ¬((2:ℕ) = 1)),
          if_pos (by norm_num : ((2:ℕ) = 2))]
      simp only [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair]
      rw [hw, hb]
      rfl
    have hne : Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4)) ≠
        Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4)) := by
      intro h
      exact absurd (show (1:ℕ) = 2 from congrArg Fin.val ((Fin.cast_inj hd2).mp h)) (by norm_num)
    have hnotboth : ¬ ((Fin.cast hd2 (⟨1, (by omega : 1 < n + 4)⟩ : Fin (n + 4))) ∈ J ∧
        (Fin.cast hd2 (⟨2, (by omega : 2 < n + 4)⟩ : Fin (n + 4))) ∈ J) := by
      rintro ⟨h1, h2⟩
      exact hJc _ h1 _ h2 hne hrow_eq
    let u : Fin (n + 4) → ℝ :=
      fun c => if h : Fin.cast hd2 c ∈ J then y ⟨Fin.cast hd2 c, h⟩ else 0
    have sum_single : ∀ (c : ℕ) (hc : c < n + 4),
        ∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1:ℝ) else 0) * y j = u ⟨c, hc⟩ := by
      intro c hc
      show ∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1:ℝ) else 0) * y j
          = (if h : (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))) ∈ J
              then y ⟨Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)), h⟩ else 0)
      have hval : (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))).val = c := rfl
      by_cases hcJ : (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))) ∈ J
      · rw [dif_pos hcJ]
        have key : (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1:ℝ) else 0) * y j)
            = (if (Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4))).val = c then (1:ℝ) else 0)
              * y ⟨Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)), hcJ⟩ := by
          refine Finset.sum_eq_single (⟨Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)), hcJ⟩ : ↥J) ?_ ?_
          · intro b _ hb
            rw [if_neg (fun hbc : (↑b : Fin (Theta.dim 2)).val = c =>
              hb (Subtype.ext (Fin.ext (by rw [hbc, hval])))), zero_mul]
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
        rw [key, if_pos hval]
        simp
      · rw [dif_neg hcJ]
        refine Finset.sum_eq_zero ?_
        intro j _
        rw [if_neg (fun hjc : (↑j : Fin (Theta.dim 2)).val = c =>
          hcJ (by
            have hje : (↑j : Fin (Theta.dim 2)) = Fin.cast hd2 (⟨c, hc⟩ : Fin (n + 4)) :=
              Fin.ext (by rw [hjc, hval])
            rw [← hje]
            exact j.2)), zero_mul]
    have hu_sum : ∑ c : Fin (n + 4), (u c)^2 = ∑ j : ↥J, (y j)^2 := by
      have h1 : ∑ c : Fin (n + 4), (u c)^2
          = ∑ a : Fin (Theta.dim 2), (if h : a ∈ J then y ⟨a, h⟩ else 0)^2 := by
        rw [← Equiv.sum_comp (finCongr hd2.symm) (fun c : Fin (n + 4) => (u c)^2)]
        apply Finset.sum_congr rfl
        intro a _
        rfl
      rw [h1]
      have h2 : ∑ a : Fin (Theta.dim 2), (if h : a ∈ J then y ⟨a, h⟩ else 0)^2
          = ∑ a ∈ J, (if h : a ∈ J then y ⟨a, h⟩ else 0)^2 := by
        have hzero : ∀ x ∈ (Finset.univ : Finset (Fin (Theta.dim 2))), x ∉ J →
            (if h : x ∈ J then y ⟨x, h⟩ else 0)^2 = 0 := by
          intro x _ hx
          rw [dif_neg hx]
          ring
        exact (Finset.sum_subset (fun x _ => Finset.mem_univ x) hzero).symm
      rw [h2]
      have h3 : ∑ a ∈ J, (if h : a ∈ J then y ⟨a, h⟩ else 0)^2 = ∑ j : ↥J, (y j)^2 := by
        rw [← Finset.sum_attach J (fun a => (if h : a ∈ J then y ⟨a, h⟩ else 0)^2),
          Finset.univ_eq_attach]
        apply Finset.sum_congr rfl
        intro x _
        rw [dif_pos x.2]
      rw [h3]
    let g : Fin (n + 2) → ℝ := fun i => ∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
    have hW2r : ∀ (i : Fin (n + 2)) (j : ↥J),
        Theta.weight 2 (Fin.cast hd3 i) (↑j) =
          (if i.val = 0 then (s * (if (↑j : Fin (Theta.dim 2)).val = 0 then (1:ℝ) else 0)
              + s * (if (↑j : Fin (Theta.dim 2)).val = 1 then (1:ℝ) else 0)
              + s * (if (↑j : Fin (Theta.dim 2)).val = 2 then (1:ℝ) else 0))
          else if i.val = 1 then (if (↑j : Fin (Theta.dim 2)).val = 3 then (1:ℝ) else 0)
          else (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1:ℝ) else 0)) := by
      intro i j
      have hq : Fin.cast hd2 (Fin.cast hd2.symm (↑j : Fin (Theta.dim 2))) = ↑j := Fin.ext rfl
      have e := hW2 i (Fin.cast hd2.symm (↑j : Fin (Theta.dim 2)))
      rw [hq] at e
      exact e
    have row0 : g 0 = s * u ⟨0, by omega⟩ + s * u ⟨1, by omega⟩ + s * u ⟨2, by omega⟩ := by
      show (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 (0 : Fin (n + 2))) (↑j) * y j)
          = s * u ⟨0, by omega⟩ + s * u ⟨1, by omega⟩ + s * u ⟨2, by omega⟩
      have h00 : (0 : Fin (n + 2)).val = 0 := rfl
      have step : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 (0 : Fin (n + 2))) (↑j) * y j
          = s * ((if (↑j : Fin (Theta.dim 2)).val = 0 then (1:ℝ) else 0) * y j)
            + s * ((if (↑j : Fin (Theta.dim 2)).val = 1 then (1:ℝ) else 0) * y j)
            + s * ((if (↑j : Fin (Theta.dim 2)).val = 2 then (1:ℝ) else 0) * y j) := by
        intro j
        rw [hW2r, if_pos h00]
        ring
      rw [Finset.sum_congr rfl (fun j _ => step j), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        sum_single 0 (by omega), sum_single 1 (by omega), sum_single 2 (by omega)]
    have row1 : g ((0 : Fin (n + 1)).succ) = u ⟨3, by omega⟩ := by
      show (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 ((0 : Fin (n + 1)).succ)) (↑j) * y j)
          = u ⟨3, by omega⟩
      have h11 : ((0 : Fin (n + 1)).succ : Fin (n + 2)).val = 1 := rfl
      have h10 : ¬ (((0 : Fin (n + 1)).succ : Fin (n + 2)).val = 0) := by rw [h11]; omega
      have step : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 ((0 : Fin (n + 1)).succ)) (↑j) * y j
          = (if (↑j : Fin (Theta.dim 2)).val = 3 then (1:ℝ) else 0) * y j := by
        intro j
        rw [hW2r, if_neg h10, if_pos h11]
      rw [Finset.sum_congr rfl (fun j _ => step j), sum_single 3 (by omega)]
    have rowk : ∀ k : Fin n, g (k.succ.succ) = u ⟨k.val + 4, by omega⟩ := by
      intro k
      show (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 (k.succ.succ)) (↑j) * y j) = u ⟨k.val + 4, by omega⟩
      have hk : (k.succ.succ : Fin (n + 2)).val = k.val + 2 := rfl
      have hk0 : ¬ ((k.succ.succ : Fin (n + 2)).val = 0) := by rw [hk]; omega
      have hk1 : ¬ ((k.succ.succ : Fin (n + 2)).val = 1) := by rw [hk]; omega
      have hk2 : (k.succ.succ : Fin (n + 2)).val - 2 + 4 = k.val + 4 := by rw [hk]; omega
      have step : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 (k.succ.succ)) (↑j) * y j
          = (if (↑j : Fin (Theta.dim 2)).val = k.val + 4 then (1:ℝ) else 0) * y j := by
        intro j
        rw [hW2r, if_neg hk0, if_neg hk1, hk2]
      rw [Finset.sum_congr rfl (fun j _ => step j), sum_single (k.val + 4) (by omega)]
    have hu12 : u ⟨1, by omega⟩ * u ⟨2, by omega⟩ = 0 := by
      show (if h : Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)) ∈ J
              then y ⟨Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)), h⟩ else 0)
          * (if h : Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)) ∈ J
              then y ⟨Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)), h⟩ else 0) = 0
      by_cases h1 : Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)) ∈ J
      · by_cases h2 : Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)) ∈ J
        · exact absurd ⟨h1, h2⟩ hnotboth
        · rw [dif_pos h1, dif_neg h2, mul_zero]
      · rw [dif_neg h1, zero_mul]
    have key : (s * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩))^2
        ≤ u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2 := by
      have hs2 : s ^ 2 = 1 / 2 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
      have h1 : (s * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩))^2
          = (1/2) * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩)^2 := by
        rw [mul_pow, hs2]
      rw [h1]
      have e : 2 * (u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2)
          - (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩)^2
          = (u ⟨0, by omega⟩ - u ⟨1, by omega⟩ - u ⟨2, by omega⟩)^2
            - 4 * (u ⟨1, by omega⟩ * u ⟨2, by omega⟩) := by ring
      nlinarith [sq_nonneg (u ⟨0, by omega⟩ - u ⟨1, by omega⟩ - u ⟨2, by omega⟩), hu12, e]
    have houter : ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
          (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2
        = ∑ i : Fin (n + 2), (g i)^2 := by
      rw [Finset.univ_eq_attach]
      have hsa : (∑ i ∈ (Finset.univ : Finset (Fin (Theta.dim (2 + 1)))).attach,
            (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2)
          = ∑ i ∈ (Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
              (∑ j : ↥J, Theta.weight 2 i (↑j) * y j) ^ 2 :=
        Finset.sum_attach (Finset.univ : Finset (Fin (Theta.dim (2 + 1))))
          (fun z => (∑ j : ↥J, Theta.weight 2 z (↑j) * y j) ^ 2)
      rw [hsa]
      exact (Equiv.sum_comp (finCongr hd3) (fun z : Fin (Theta.dim (2 + 1)) =>
          (∑ j : ↥J, Theta.weight 2 z (↑j) * y j) ^ 2)).symm
    have hsplit : ∑ i : Fin (n + 2), (g i)^2
        = (g 0)^2 + (g ((0 : Fin (n + 1)).succ))^2 + ∑ k : Fin n, (g (k.succ.succ))^2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      ring
    have huc : ∑ c : Fin (n + 4), (u c)^2
        = (u ⟨0, by omega⟩)^2 + (u ⟨1, by omega⟩)^2 + (u ⟨2, by omega⟩)^2
          + (u ⟨3, by omega⟩)^2 + ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have e0 : (0 : Fin (n + 4)) = (⟨0, by omega⟩ : Fin (n + 4)) := Fin.ext rfl
      have e1 : (Fin.succ (0 : Fin (n + 3)) : Fin (n + 4)) = (⟨1, by omega⟩ : Fin (n + 4)) :=
        Fin.ext rfl
      have e2 : (Fin.succ (Fin.succ (0 : Fin (n + 2))) : Fin (n + 4)) =
          (⟨2, by omega⟩ : Fin (n + 4)) := Fin.ext rfl
      have e3 : (Fin.succ (Fin.succ (Fin.succ (0 : Fin (n + 1)))) : Fin (n + 4)) =
          (⟨3, by omega⟩ : Fin (n + 4)) := Fin.ext rfl
      have esum : (∑ x : Fin n, (u (Fin.succ (Fin.succ (Fin.succ (Fin.succ x)))))^2)
          = ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := by
        apply Finset.sum_congr rfl
        intro x _
        rw [show (Fin.succ (Fin.succ (Fin.succ (Fin.succ x))) : Fin (n + 4)) =
          (⟨x.val + 4, by omega⟩ : Fin (n + 4)) from Fin.ext rfl]
      rw [e0, e1, e2, e3, esum]
      ring
    have hbound : (g 0)^2 + (g ((0 : Fin (n + 1)).succ))^2 + ∑ k : Fin n, (g (k.succ.succ))^2
        ≤ (u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2)
          + (u ⟨3, by omega⟩)^2 + ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := by
      have h0 : (g 0)^2 ≤ u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2 := by
        have hfac : g 0 = s * (u ⟨0, by omega⟩ + u ⟨1, by omega⟩ + u ⟨2, by omega⟩) := by
          rw [row0]; ring
        rw [hfac]
        exact key
      have h1 : (g ((0 : Fin (n + 1)).succ))^2 = (u ⟨3, by omega⟩)^2 := by rw [row1]
      exact add_le_add (add_le_add h0 (le_of_eq h1))
        (Finset.sum_le_sum (fun k _ => le_of_eq (by rw [rowk k])))
    calc ∑ i : ↥(Finset.univ : Finset (Fin (Theta.dim (2 + 1)))),
          (∑ j : ↥J, Theta.weight 2 (↑i) (↑j) * y j) ^ 2
        = ∑ i : Fin (n + 2), (g i)^2 := houter
      _ = (g 0)^2 + (g ((0 : Fin (n + 1)).succ))^2 + ∑ k : Fin n, (g (k.succ.succ))^2 := hsplit
      _ ≤ (u ⟨0, by omega⟩^2 + u ⟨1, by omega⟩^2 + u ⟨2, by omega⟩^2)
            + (u ⟨3, by omega⟩)^2 + ∑ k : Fin n, (u ⟨k.val + 4, by omega⟩)^2 := hbound
      _ = ∑ c : Fin (n + 4), (u c)^2 := huc.symm
      _ = ∑ j : ↥J, (y j)^2 := hu_sum
  have native_cross_statopia_math_node_679077374_5a703882 : ∀ (n : ℕ) (c t h : ℝ) (M beta : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN) (s Ms K : ℝ)
    (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hdepth : Theta.depth = 2)
    (hd0 : n + 2 = Theta.dim 0)
    (hd1 : 2 * n + 4 = Theta.dim 1)
    (hd2 : n + 4 = Theta.dim 2)
    (hW0 : ∀ (i : Fin (2 * n + 4)) (q : Fin (n + 2)),
      Theta.weight 0 (Fin.cast hd1 i) (Fin.cast hd0 q) =
        if q = (if hh1 : i.val < n + 2 then (⟨i.val, hh1⟩ : Fin (n + 2))
                else if hh2 : i.val < n + 4 then (⟨1, by omega⟩ : Fin (n + 2))
                else (⟨i.val - (n + 2), by have hi := i.isLt; omega⟩ : Fin (n + 2)))
        then (if i.val < n + 2 then (1 : ℝ)
              else if i.val = n + 2 then Ms
              else if i.val = n + 3 then -Ms else -Ms)
        else 0)
    (hb0 : ∀ (i : Fin (2 * n + 4)),
      Theta.bias 0 (Fin.cast hd1 i) =
        if hh1 : i.val < n + 2 then (0 : ℝ)
        else if hh2 : i.val = n + 2 then -(Ms * t)
        else if hh3 : i.val = n + 3 then Ms * t
        else Ms * beta (⟨i.val - (n + 4), by have hi := i.isLt; omega⟩ : Fin n))
    (hW1 : ∀ (i : Fin (n + 4)) (q : Fin (2 * n + 4)),
      Theta.weight 1 (Fin.cast hd2 i) (Fin.cast hd1 q) =
        if i.val = 0 then
          ((if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 1 then
          ((if q.val = 0 then s else 0)
            + (if q.val = n + 2 then s * c / Ms else 0)
            + (if q.val = n + 3 then s * c / Ms else 0)
            + (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 2 then
          (-(if q.val = 0 then s else 0)
            - (if q.val = n + 2 then s * c / Ms else 0)
            - (if q.val = n + 3 then s * c / Ms else 0)
            - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
        else if i.val = 3 then (if q.val = 1 then (1 : ℝ) else 0)
        else (if q.val = 2 + (i.val - 4) then (1 : ℝ) else 0))
    (hb1 : ∀ (i : Fin (n + 4)),
      Theta.bias 1 (Fin.cast hd2 i) =
        if i.val = 0 then s * (c * (h / 2) + K)
        else if i.val = 1 then -(s * (c * (h / 2)))
        else if i.val = 2 then s * (c * (h / 2))
        else 0),
    PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor Theta 1 ≤ 1 := by
    intro n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hd2 hW0 hb0 hW1 hb1
    have hs2 : s ^ 2 = 1 / 2 := by rw [hs]; exact Real.sq_sqrt (by norm_num)
    have hSnn : 0 ≤ ∑ k : Fin n, (M k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
    have hrad : 0 < c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
      rcases lt_or_eq_of_le (show (0:ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 by nlinarith [sq_nonneg c]) with hg | hg
      · exact hg
      · exfalso
        apply hnd
        have hS0 : ∑ k : Fin n, (M k) ^ 2 = 0 := by nlinarith
        refine ⟨?_, fun k => ?_⟩
        · have hc0 : c ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp hc0
        · have hle : (M k) ^ 2 ≤ ∑ j : Fin n, (M j) ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (M j)) (Finset.mem_univ k)
          have hk0 : (M k) ^ 2 = 0 := by nlinarith
          exact sq_eq_zero_iff.mp hk0
    have hMs2 : Ms ^ 2 = c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
      rw [hMs]; exact Real.sq_sqrt hrad.le
    have hMs_pos : 0 < Ms := by rw [hMs]; exact Real.sqrt_pos.mpr hrad
    have hMs_ne : Ms ≠ 0 := ne_of_gt hMs_pos
    have mem_adm2 : ∀ I : Finset (Fin (Theta.dim 2)), I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 2 →
        ∀ i ∈ I, ∀ j ∈ I, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 j) := by
      intro I hI
      simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hdepth] using hI
    have mem_adm1 : ∀ J : Finset (Fin (Theta.dim 1)), J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 1 →
        ∀ i ∈ J, ∀ j ∈ J, i ≠ j → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 0 i ≠ -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 0 j) := by
      intro J hJ
      simpa [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet, hdepth] using hJ
    have hsq_abs : ∀ z : ℝ, ‖z‖ ^ 2 = z ^ 2 := by
      intro z; rw [Real.norm_eq_abs]; exact sq_abs z
    have hrow : ∀ (p : Fin (Theta.dim 2)) (q : Fin (Theta.dim 1)),
        Theta.weight 1 p q =
          (if p.val = 0 then
            ((if q.val = 0 then (s : ℝ) else 0) - (if q.val = n + 2 then s * c / Ms else 0)
              - (if q.val = n + 3 then s * c / Ms else 0)
              - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
          else if p.val = 1 then
            ((if q.val = 0 then (s : ℝ) else 0) + (if q.val = n + 2 then s * c / Ms else 0)
              + (if q.val = n + 3 then s * c / Ms else 0)
              + (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
          else if p.val = 2 then
            (-(if q.val = 0 then (s : ℝ) else 0) - (if q.val = n + 2 then s * c / Ms else 0)
              - (if q.val = n + 3 then s * c / Ms else 0)
              - (∑ k : Fin n, (if q.val = n + 4 + k.val then s * M k / Ms else 0)))
          else if p.val = 3 then (if q.val = 1 then (1:ℝ) else 0)
          else (if q.val = 2 + (p.val - 4) then (1:ℝ) else 0)) := by
      intro p q
      have hp : Fin.cast hd2 (Fin.cast hd2.symm p) = p := Fin.ext rfl
      have hq : Fin.cast hd1 (Fin.cast hd1.symm q) = q := Fin.ext rfl
      have h := hW1 (Fin.cast hd2.symm p) (Fin.cast hd1.symm q)
      rw [hp, hq] at h
      simpa using h
  
    have hmain : ∀ (I : Finset (Fin (Theta.dim 2))) (J : Finset (Fin (Theta.dim 1))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 2 → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 1 → ∀ y : ↥J → ℝ,
        ∑ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2 ≤ ∑ j : ↥J, (y j) ^ 2 := by
      intro I J hI hJ y
      classical
      set Z : ℕ → ℝ := fun m => ∑ j : ↥J, if (j : Fin (Theta.dim 1)).val = m then y j else 0 with hZ
      have hZ' : ∀ m, Z m = ∑ j : ↥J, if (j : Fin (Theta.dim 1)).val = m then y j else 0 := fun m => rfl
      have hmul_ite : ∀ (m : ℕ) (a : ℝ),
          ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then a else 0) * y j = a * Z m := by
        intro m a
        rw [hZ']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : (j : Fin (Theta.dim 1)).val = m
        · simp [h]
        · simp [h]
      have hrow4 : ∀ (g : Fin n → ℝ),
          ∑ j : ↥J, (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then g k else 0)) * y j
            = ∑ k : Fin n, g k * Z (n + 4 + k.val) := by
        intro g
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun k _ => hmul_ite (n + 4 + k.val) (g k))
      have hcomboSub : ∀ (r0 r2 r3 : ℝ) (rc : Fin n → ℝ),
          ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
              - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
            = r0 * Z 0 - r2 * Z (n + 2) - r3 * Z (n + 3) - ∑ k : Fin n, rc k * Z (n + 4 + k.val) := by
        intro r0 r2 r3 rc
        have step : ∀ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
              - (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
              - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
            = ((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0) * y j)
              - ((if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0) * y j)
              - ((if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0) * y j)
              - ((∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0)) * y j) := by
          intro j; ring
        simp only [step]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          hmul_ite 0 r0, hmul_ite (n + 2) r2, hmul_ite (n + 3) r3, hrow4 rc]
      have hcomboAdd : ∀ (r0 r2 r3 : ℝ) (rc : Fin n → ℝ),
          ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
              + (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
              + (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
              + (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
            = r0 * Z 0 + r2 * Z (n + 2) + r3 * Z (n + 3) + ∑ k : Fin n, rc k * Z (n + 4 + k.val) := by
        intro r0 r2 r3 rc
        have step : ∀ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0)
              + (if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0)
              + (if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0)
              + (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0))) * y j)
            = ((if (j : Fin (Theta.dim 1)).val = 0 then r0 else 0) * y j)
              + ((if (j : Fin (Theta.dim 1)).val = n + 2 then r2 else 0) * y j)
              + ((if (j : Fin (Theta.dim 1)).val = n + 3 then r3 else 0) * y j)
              + ((∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then rc k else 0)) * y j) := by
          intro j; ring
        simp only [step]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
          hmul_ite 0 r0, hmul_ite (n + 2) r2, hmul_ite (n + 3) r3, hrow4 rc]
      have hZsq : ∀ m : ℕ, (Z m) ^ 2 = ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0) := by
        intro m
        have hatmost : ∀ i i' : ↥J, (if (i : Fin (Theta.dim 1)).val = m then y i else 0) ≠ 0 →
            (if (i' : Fin (Theta.dim 1)).val = m then y i' else 0) ≠ 0 → i = i' := by
          intro i i' hi hi'
          have h1 : (i : Fin (Theta.dim 1)).val = m := by
            by_contra h; exact hi (if_neg h)
          have h2 : (i' : Fin (Theta.dim 1)).val = m := by
            by_contra h; exact hi' (if_neg h)
          exact Subtype.ext (Fin.ext (h1.trans h2.symm))
        rw [hZ']
        by_cases hex : ∃ i : ↥J, (if (i : Fin (Theta.dim 1)).val = m then y i else 0) ≠ 0
        · obtain ⟨i₀, hi₀⟩ := hex
          have hi₀' : (i₀ : Fin (Theta.dim 1)).val = m := by
            by_contra h; exact hi₀ (if_neg h)
          have h1 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then y j else 0))
              = (if (i₀ : Fin (Theta.dim 1)).val = m then y i₀ else 0) := by
            refine Finset.sum_eq_single i₀ ?_ ?_
            · intro b _ hb
              by_contra hne
              exact hb (hatmost b i₀ hne hi₀)
            · intro h; exact absurd (Finset.mem_univ i₀) h
          have h2 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0))
              = (if (i₀ : Fin (Theta.dim 1)).val = m then (y i₀) ^ 2 else 0) := by
            refine Finset.sum_eq_single i₀ ?_ ?_
            · intro b _ hb
              have hbj : (if (b : Fin (Theta.dim 1)).val = m then y b else 0) = 0 := by
                by_contra hne; exact hb (hatmost b i₀ hne hi₀)
              by_cases hbm : (b : Fin (Theta.dim 1)).val = m
              · have hyb : y b = 0 := by rw [if_pos hbm] at hbj; exact hbj
                rw [if_pos hbm, hyb]; ring
              · rw [if_neg hbm]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [h1, h2, hi₀']; simp
        · push_neg at hex
          have h1 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then y j else 0)) = 0 :=
            Finset.sum_eq_zero (fun j _ => hex j)
          have h2 : (∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0)) = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            by_cases hjm : (j : Fin (Theta.dim 1)).val = m
            · have hyj : y j = 0 := by have := hex j; rw [if_pos hjm] at this; exact this
              rw [if_pos hjm, hyj]; ring
            · rw [if_neg hjm]
          rw [h1, h2]; ring
      have HZ : ∀ S : Finset ℕ, (∑ m ∈ S, (Z m) ^ 2) ≤ ∑ j : ↥J, (y j) ^ 2 := by
        intro S
        simp only [hZsq]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum (fun j _ => ?_)
        by_cases hmem : (j : Fin (Theta.dim 1)).val ∈ S
        · have hsingle : (∑ m ∈ S, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0))
              = (y j) ^ 2 := by
            have e1 : (∑ m ∈ S, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0))
                = ∑ m ∈ S, (if m = (j : Fin (Theta.dim 1)).val then (y j) ^ 2 else 0) :=
              Finset.sum_congr rfl (fun m _ => by
                by_cases h : (j : Fin (Theta.dim 1)).val = m
                · rw [if_pos h, if_pos h.symm]
                · rw [if_neg h, if_neg (fun hh => h hh.symm)])
            rw [e1, Finset.sum_ite_eq', if_pos hmem]
          rw [hsingle]
        · have hzero : (∑ m ∈ S, (if (j : Fin (Theta.dim 1)).val = m then (y j) ^ 2 else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro m hm
            have hne : ¬ ((j : Fin (Theta.dim 1)).val = m) := by
              intro hcon
              apply hmem
              rw [hcon]
              exact hm
            rw [if_neg hne]
          rw [hzero]; exact sq_nonneg _
      set Cn : ℝ := c * Z (n + 2) + c * Z (n + 3) + ∑ k : Fin n, M k * Z (n + 4 + k.val) with hCn
      have hsum_scale : (∑ k : Fin n, (s * M k / Ms) * Z (n + 4 + k.val))
          = (s / Ms) * (∑ k : Fin n, M k * Z (n + 4 + k.val)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k _ => by ring)
      have hr0 : ∀ p : Fin (Theta.dim 2), p.val = 0 →
          ∑ j : ↥J, Theta.weight 1 p ↑j * y j = s * Z 0 - (s / Ms) * Cn := by
        intro p hp
        have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
            = ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then (s:ℝ) else 0)
                - (if (j : Fin (Theta.dim 1)).val = n + 2 then s * c / Ms else 0)
                - (if (j : Fin (Theta.dim 1)).val = n + 3 then s * c / Ms else 0)
                - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then s * M k / Ms else 0))) * y j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hrow p ↑j]
          simp [hp]
        rw [hstep, hcomboSub s (s * c / Ms) (s * c / Ms) (fun k => s * M k / Ms), hsum_scale, hCn]
        ring
      have hr1 : ∀ p : Fin (Theta.dim 2), p.val = 1 →
          ∑ j : ↥J, Theta.weight 1 p ↑j * y j = s * Z 0 + (s / Ms) * Cn := by
        intro p hp
        have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
            = ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then (s:ℝ) else 0)
                + (if (j : Fin (Theta.dim 1)).val = n + 2 then s * c / Ms else 0)
                + (if (j : Fin (Theta.dim 1)).val = n + 3 then s * c / Ms else 0)
                + (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then s * M k / Ms else 0))) * y j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hrow p ↑j]
          simp [hp]
        rw [hstep, hcomboAdd s (s * c / Ms) (s * c / Ms) (fun k => s * M k / Ms), hsum_scale, hCn]
        ring
      have hr2 : ∀ p : Fin (Theta.dim 2), p.val = 2 →
          ∑ j : ↥J, Theta.weight 1 p ↑j * y j = -(s * Z 0) - (s / Ms) * Cn := by
        intro p hp
        have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
            = ∑ j : ↥J, (((if (j : Fin (Theta.dim 1)).val = 0 then (-s:ℝ) else 0)
                - (if (j : Fin (Theta.dim 1)).val = n + 2 then s * c / Ms else 0)
                - (if (j : Fin (Theta.dim 1)).val = n + 3 then s * c / Ms else 0)
                - (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then s * M k / Ms else 0))) * y j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hrow p ↑j]
          simp only [hp]
          by_cases hc : (j : Fin (Theta.dim 1)).val = 0
          · simp [hc]
          · simp [hc]
        rw [hstep, hcomboSub (-s) (s * c / Ms) (s * c / Ms) (fun k => s * M k / Ms), hsum_scale, hCn]
        ring
      have hr3 : ∀ p : Fin (Theta.dim 2), p.val = 3 →
          ∑ j : ↥J, Theta.weight 1 p ↑j * y j = Z 1 := by
        intro p hp
        have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
            = ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = 1 then (1:ℝ) else 0) * y j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hrow p ↑j]
          simp [hp]
        rw [hstep, hmul_ite 1 1]
        ring
      have hr4 : ∀ p : Fin (Theta.dim 2), 4 ≤ p.val →
          ∑ j : ↥J, Theta.weight 1 p ↑j * y j = Z (2 + (p.val - 4)) := by
        intro p hp
        have hstep : (∑ j : ↥J, Theta.weight 1 p ↑j * y j)
            = ∑ j : ↥J, (if (j : Fin (Theta.dim 1)).val = 2 + (p.val - 4) then (1:ℝ) else 0) * y j := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hrow p ↑j]
          simp [show ¬ (p.val = 0) by omega, show ¬ (p.val = 1) by omega,
            show ¬ (p.val = 2) by omega, show ¬ (p.val = 3) by omega]
        rw [hstep, hmul_ite (2 + (p.val - 4)) 1]
        ring
      let i2 : Fin (2 * n + 4) := ⟨n + 2, by omega⟩
      let i3 : Fin (2 * n + 4) := ⟨n + 3, by omega⟩
      have hi2 : i2.val = n + 2 := rfl
      have hi3 : i3.val = n + 3 := rfl
      let c1 : Fin (n + 2) := ⟨1, by omega⟩
      have hw2' : ∀ q : Fin (n + 2),
          Theta.weight 0 (Fin.cast hd1 i2) (Fin.cast hd0 q) = (if q = c1 then Ms else 0) := by
        intro q
        rw [hW0 i2 q]
        rw [dif_neg (by omega : ¬ (i2.val < n + 2))]
        rw [dif_pos (by omega : i2.val < n + 4)]
        rw [if_neg (by omega : ¬ (i2.val < n + 2))]
        rw [if_pos (by omega : i2.val = n + 2)]
      have hw3' : ∀ q : Fin (n + 2),
          Theta.weight 0 (Fin.cast hd1 i3) (Fin.cast hd0 q) = (if q = c1 then -Ms else 0) := by
        intro q
        rw [hW0 i3 q]
        rw [dif_neg (by omega : ¬ (i3.val < n + 2))]
        rw [dif_pos (by omega : i3.val < n + 4)]
        rw [if_neg (by omega : ¬ (i3.val < n + 2))]
        rw [if_neg (by omega : ¬ (i3.val = n + 2))]
        rw [if_pos (by omega : i3.val = n + 3)]
      have hb2 : Theta.bias 0 (Fin.cast hd1 i2) = -(Ms * t) := by
        rw [hb0 i2]
        rw [dif_neg (by omega : ¬ (i2.val < n + 2))]
        rw [dif_pos (by omega : i2.val = n + 2)]
      have hb3 : Theta.bias 0 (Fin.cast hd1 i3) = Ms * t := by
        rw [hb0 i3]
        rw [dif_neg (by omega : ¬ (i3.val < n + 2))]
        rw [dif_neg (by omega : ¬ (i3.val = n + 2))]
        rw [dif_pos (by omega : i3.val = n + 3)]
      have hpair : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 0 (Fin.cast hd1 i2) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 0 (Fin.cast hd1 i3)) := by
        refine Prod.ext ?_ ?_
        · show (fun q => Theta.weight 0 (Fin.cast hd1 i2) q) = -(fun q => Theta.weight 0 (Fin.cast hd1 i3) q)
          funext q
          show Theta.weight 0 (Fin.cast hd1 i2) q = -(Theta.weight 0 (Fin.cast hd1 i3) q)
          have hq : Fin.cast hd0 (Fin.cast hd0.symm q) = q := Fin.ext rfl
          rw [← hq, hw2' (Fin.cast hd0.symm q), hw3' (Fin.cast hd0.symm q)]
          by_cases hc : (Fin.cast hd0.symm q) = c1
          · simp [hc]
          · simp [hc]
        · show Theta.bias 0 (Fin.cast hd1 i2) = -(Theta.bias 0 (Fin.cast hd1 i3))
          rw [hb2, hb3]
      have hexcl : ¬ (Fin.cast hd1 i2 ∈ J ∧ Fin.cast hd1 i3 ∈ J) := by
        rintro ⟨hm2, hm3⟩
        refine mem_adm1 J hJ (Fin.cast hd1 i2) hm2 (Fin.cast hd1 i3) hm3 ?_ hpair
        intro h
        have hii : i2 = i3 := (Fin.cast_inj hd1).mp h
        have hv : i2.val = i3.val := by rw [hii]
        rw [hi2, hi3] at hv
        omega
      have hZzero : ∀ m : ℕ, (∀ j : ↥J, (j : Fin (Theta.dim 1)).val ≠ m) → Z m = 0 := by
        intro m hm
        rw [hZ']
        exact Finset.sum_eq_zero (fun j _ => if_neg (hm j))
      have hprod : Z (n + 2) * Z (n + 3) = 0 := by
        by_cases h2 : Fin.cast hd1 i2 ∈ J
        · have h3 : Fin.cast hd1 i3 ∉ J := fun h => hexcl ⟨h2, h⟩
          have hz3 : Z (n + 3) = 0 := hZzero (n + 3) (fun j hj => by
            have e : (j : Fin (Theta.dim 1)) = Fin.cast hd1 i3 := Fin.ext (by rw [hj]; rfl)
            exact h3 (by rw [← e]; exact j.2))
          rw [hz3, mul_zero]
        · have hz2 : Z (n + 2) = 0 := hZzero (n + 2) (fun j hj => by
            have e : (j : Fin (Theta.dim 1)) = Fin.cast hd1 i2 := Fin.ext (by rw [hj]; rfl)
            exact h2 (by rw [← e]; exact j.2))
          rw [hz2, zero_mul]
      have hsqadd : ∀ a b : ℝ, a * b = 0 → (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
        intro a b hab
        have h : (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
        rw [h, hab]; ring
      have hcs2 : ∀ (al wv sv tv uv : ℝ), 0 ≤ tv → sv ^ 2 ≤ tv * uv → 0 ≤ uv →
          (al * wv + sv) ^ 2 ≤ (al ^ 2 + tv) * (wv ^ 2 + uv) := by
        intro al wv sv tv uv htv hsv huv
        have e : tv * (al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv)
            = (al * sv - tv * wv) ^ 2 + al ^ 2 * (tv * uv - sv ^ 2) := by ring
        have e2 : (al ^ 2 + tv) * (wv ^ 2 + uv) - (al * wv + sv) ^ 2
            = (al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv) + (tv * uv - sv ^ 2) := by ring
        have hX : 0 ≤ al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv := by
          rcases lt_or_eq_of_le htv with htp | ht0
          · have h2 : 0 ≤ al ^ 2 * (tv * uv - sv ^ 2) := by
              apply mul_nonneg (sq_nonneg al); linarith [hsv]
            have h3 : 0 ≤ tv * (al ^ 2 * uv + tv * wv ^ 2 - 2 * al * wv * sv) := by
              rw [e]
              have h1 : 0 ≤ (al * sv - tv * wv) ^ 2 := sq_nonneg _
              linarith [h1, h2]
            by_contra hneg
            push_neg at hneg
            have h4 := mul_neg_of_pos_of_neg htp hneg
            linarith [h3, h4]
          · have ht0' : tv = 0 := ht0.symm
            have hsv0 : sv ^ 2 ≤ 0 := by rw [ht0'] at hsv; linarith [hsv]
            have hsvz : sv = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg sv])
            rw [ht0', hsvz]
            have h5 : 0 ≤ al ^ 2 * uv := mul_nonneg (sq_nonneg al) huv
            linarith [h5]
        linarith [hX, hsv, e2]
      set KK : ℝ := (Z (n + 2)) ^ 2 + (Z (n + 3)) ^ 2 + ∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2 with hKK
      have hCsq : Cn ^ 2 ≤ Ms ^ 2 * KK := by
        have hTU0 : (∑ k : Fin n, M k * Z (n + 4 + k.val)) ^ 2
            ≤ (∑ k : Fin n, (M k) ^ 2) * (∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have hTn0 : 0 ≤ ∑ k : Fin n, (M k) ^ 2 :=
          Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
        have hUn0 : 0 ≤ ∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2 :=
          Finset.sum_nonneg (fun k _ => sq_nonneg (Z (n + 4 + k.val)))
        have hWsq : (Z (n + 2)) ^ 2 + (Z (n + 3)) ^ 2 = (Z (n + 2) + Z (n + 3)) ^ 2 :=
          (hsqadd (Z (n + 2)) (Z (n + 3)) hprod).symm
        have hCnEq : Cn = c * (Z (n + 2) + Z (n + 3)) + ∑ k : Fin n, M k * Z (n + 4 + k.val) := by
          rw [hCn]; ring
        rw [hCnEq, hKK, hMs2, hWsq]
        exact hcs2 c (Z (n + 2) + Z (n + 3)) (∑ k : Fin n, M k * Z (n + 4 + k.val))
          (∑ k : Fin n, (M k) ^ 2) (∑ k : Fin n, (Z (n + 4 + k.val)) ^ 2) hTn0 hTU0 hUn0
      let p0 : Fin (Theta.dim 2) := ⟨0, by omega⟩
      let p1 : Fin (Theta.dim 2) := ⟨1, by omega⟩
      have hp0 : p0.val = 0 := rfl
      have hp1 : p1.val = 1 := rfl
      have e0 : (∑ j : ↥J, Theta.weight 1 p0 ↑j * y j) = s * Z 0 - (s / Ms) * Cn := hr0 p0 hp0
      have e1 : (∑ j : ↥J, Theta.weight 1 p1 ↑j * y j) = s * Z 0 + (s / Ms) * Cn := hr1 p1 hp1
      have h2s : 2 * s ^ 2 = 1 := by rw [hs2]; norm_num
      have hL1 : ∀ a b : ℝ, (a - b) ^ 2 + (a + b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by
        intro a b; ring
      have hL2 : ∀ z : ℝ, 2 * (s * z) ^ 2 = z ^ 2 := by
        intro z
        have e : 2 * (s * z) ^ 2 = (2 * s ^ 2) * z ^ 2 := by ring
        rw [e, h2s, one_mul]
      have hL3 : ∀ (b c : ℝ), c ≠ 0 → 2 * ((s / c) * b) ^ 2 = 2 * s ^ 2 * (b ^ 2 / c ^ 2) := by
        intro b c hc
        field_simp
      have hMs2pos : (0 : ℝ) < Ms ^ 2 := pow_pos hMs_pos 2
      have hdiv : Cn ^ 2 / Ms ^ 2 ≤ KK := by
        rw [div_le_iff₀ hMs2pos, mul_comm]
        exact hCsq
      have hcore : (∑ j : ↥J, Theta.weight 1 p0 ↑j * y j) ^ 2
          + (∑ j : ↥J, Theta.weight 1 p1 ↑j * y j) ^ 2 ≤ Z 0 ^ 2 + KK := by
        rw [e0, e1, hL1 (s * Z 0) ((s / Ms) * Cn)]
        rw [hL2 (Z 0), hL3 Cn Ms hMs_ne]
        rw [show (2:ℝ) * s ^ 2 * (Cn ^ 2 / Ms ^ 2) = Cn ^ 2 / Ms ^ 2 by rw [h2s, one_mul]]
        linarith [hdiv]
      have hatmost : ∀ (ι : Type) [Fintype ι] (g : ι → ℕ) (c : ℝ), 0 ≤ c →
          (∀ a b : ι, g a = g b → a = b) → ∀ m : ℕ, (∑ i : ι, (if g i = m then c else 0)) ≤ c := by
        intro ι _ g c hc hinj m
        by_cases hex : ∃ i : ι, g i = m
        · obtain ⟨i₀, hi₀⟩ := hex
          have es : (∑ i : ι, (if g i = m then c else 0)) = (if g i₀ = m then c else 0) := by
            refine Finset.sum_eq_single i₀ ?_ ?_
            · intro b _ hb
              exact if_neg (fun h => hb (hinj b i₀ (h.trans hi₀.symm)))
            · intro h; exact absurd (Finset.mem_univ i₀) h
          rw [es, if_pos hi₀]
        · push_neg at hex
          have es : (∑ i : ι, (if g i = m then c else 0)) = 0 :=
            Finset.sum_eq_zero (fun i _ => if_neg (hex i))
          rw [es]; exact hc
      let s1 : Fin (n + 4) := ⟨1, by omega⟩
      let s2 : Fin (n + 4) := ⟨2, by omega⟩
      have hpair1 : PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 (Fin.cast hd2 s1) = -(PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.rowPair Theta 1 (Fin.cast hd2 s2)) := by
        refine Prod.ext ?_ ?_
        · show (fun q => Theta.weight 1 (Fin.cast hd2 s1) q)
            = -(fun q => Theta.weight 1 (Fin.cast hd2 s2) q)
          funext q
          show Theta.weight 1 (Fin.cast hd2 s1) q = -(Theta.weight 1 (Fin.cast hd2 s2) q)
          rw [hrow (Fin.cast hd2 s1) q, hrow (Fin.cast hd2 s2) q]
          rw [show (Fin.cast hd2 s1).val = 1 from rfl, show (Fin.cast hd2 s2).val = 2 from rfl]
          simp <;> ring
        · show Theta.bias 1 (Fin.cast hd2 s1) = -(Theta.bias 1 (Fin.cast hd2 s2))
          rw [hb1 s1, hb1 s2]
          rw [show s1.val = 1 from rfl, show s2.val = 2 from rfl]
          simp
      have hexcl2 : ¬ (Fin.cast hd2 s1 ∈ I ∧ Fin.cast hd2 s2 ∈ I) := by
        rintro ⟨h1, h2⟩
        refine mem_adm2 I hI (Fin.cast hd2 s1) h1 (Fin.cast hd2 s2) h2 ?_ hpair1
        intro h
        have hss : s1 = s2 := (Fin.cast_inj hd2).mp h
        have hv : s1.val = s2.val := by rw [hss]
        rw [show s1.val = 1 from rfl, show s2.val = 2 from rfl] at hv
        omega
      have hZK : Z 0 ^ 2 + KK
          = ∑ j : ↥J, ((if (j : Fin (Theta.dim 1)).val = 0 then (y j) ^ 2 else 0)
              + ((if (j : Fin (Theta.dim 1)).val = n + 2 then (y j) ^ 2 else 0)
              + ((if (j : Fin (Theta.dim 1)).val = n + 3 then (y j) ^ 2 else 0)
              + ∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then (y j) ^ 2 else 0)))) := by
        rw [hKK]
        simp only [hZsq]
        rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        rw [← Finset.sum_add_distrib]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      have hpt : ∀ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2 ≤
          (if (↑i : Fin (Theta.dim 2)).val = 0
              then (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 else 0)
          + ((if (↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2
              then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)
            + (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
              then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0)) := by
        intro i
        by_cases h4 : (↑i : Fin (Theta.dim 2)).val < 4
        · have hv : (↑i : Fin (Theta.dim 2)).val = 0 ∨ (↑i : Fin (Theta.dim 2)).val = 1
              ∨ (↑i : Fin (Theta.dim 2)).val = 2 ∨ (↑i : Fin (Theta.dim 2)).val = 3 := by omega
          rcases hv with h | h | h | h
          · have i1 : ¬ ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
            have i2 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
            rw [if_pos h, if_neg i1, if_neg i2, hr0 (↑i) h, e0]
            linarith
          · have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
            have i2 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
            rw [if_neg i0,
              if_pos (by omega : (↑i : Fin (Theta.dim 2)).val = 1
                ∨ (↑i : Fin (Theta.dim 2)).val = 2),
              if_neg i2, hr1 (↑i) h, e1]
            linarith
          · have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
            have i2 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
            rw [if_neg i0,
              if_pos (by omega : (↑i : Fin (Theta.dim 2)).val = 1
                ∨ (↑i : Fin (Theta.dim 2)).val = 2),
              if_neg i2, hr2 (↑i) h, e1]
            have hsq : (-(s * Z 0) - (s / Ms) * Cn) ^ 2 = (s * Z 0 + (s / Ms) * Cn) ^ 2 := by ring
            rw [hsq]
            linarith
          · have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
            have i12 : ¬ ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
            rw [if_neg i0, if_neg i12,
              if_pos (by omega : 3 ≤ (↑i : Fin (Theta.dim 2)).val), hr3 (↑i) h]
            rw [h, show (3:ℕ) - 2 = 1 from rfl]
            linarith
        · push_neg at h4
          have i0 : ¬ ((↑i : Fin (Theta.dim 2)).val = 0) := by omega
          have i12 : ¬ ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
          rw [if_neg i0, if_neg i12,
            if_pos (by omega : 3 ≤ (↑i : Fin (Theta.dim 2)).val), hr4 (↑i) h4]
          have hz : 2 + ((↑i : Fin (Theta.dim 2)).val - 4) = (↑i : Fin (Theta.dim 2)).val - 2 := by omega
          rw [hz]
          linarith
      have hinjI : ∀ a b : ↥I, (↑a : Fin (Theta.dim 2)).val = (↑b : Fin (Theta.dim 2)).val → a = b :=
        fun a b h => Subtype.ext (Fin.ext h)
      have hval1 : ∀ x : ↥I, (↑x : Fin (Theta.dim 2)).val = 1 →
          (↑x : Fin (Theta.dim 2)) = Fin.cast hd2 s1 :=
        fun x h => Fin.ext (by rw [h]; rfl)
      have hval2 : ∀ x : ↥I, (↑x : Fin (Theta.dim 2)).val = 2 →
          (↑x : Fin (Theta.dim 2)) = Fin.cast hd2 s2 :=
        fun x h => Fin.ext (by rw [h]; rfl)
      have hsumA : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 0
          then (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 else 0))
          ≤ (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 :=
        hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val)
          ((∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2) (sq_nonneg _) hinjI 0
      have hsumB : (∑ i : ↥I,
          (if ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2)
            then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
          ≤ (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 := by
        have hstep : (∑ i : ↥I,
            (if ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2)
              then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
            = (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 1
                then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
              + (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 2
                then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          by_cases ha : (↑i : Fin (Theta.dim 2)).val = 1
          · have hb : ¬ ((↑i : Fin (Theta.dim 2)).val = 2) := by omega
            rw [if_pos (Or.inl ha), if_pos ha, if_neg hb, add_zero]
          · by_cases hb : (↑i : Fin (Theta.dim 2)).val = 2
            · rw [if_pos (Or.inr hb), if_neg ha, if_pos hb, zero_add]
            · have hab : ¬ ((↑i : Fin (Theta.dim 2)).val = 1
                  ∨ (↑i : Fin (Theta.dim 2)).val = 2) := by omega
              rw [if_neg hab, if_neg ha, if_neg hb, add_zero]
        have h1 : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 1
            then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
            ≤ (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 :=
          hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val)
            ((∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2) (sq_nonneg _) hinjI 1
        have h2 : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 2
            then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0))
            ≤ (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 :=
          hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val)
            ((∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2) (sq_nonneg _) hinjI 2
        rw [hstep]
        by_cases hA : Fin.cast hd2 s1 ∈ I
        · have hB : Fin.cast hd2 s2 ∉ I := fun h => hexcl2 ⟨hA, h⟩
          have hz : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 2
              then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            have hne : ¬ ((↑i : Fin (Theta.dim 2)).val = 2) := by
              intro hcon
              exact hB (by rw [← hval2 i hcon]; exact i.2)
            rw [if_neg hne]
          rw [hz, add_zero]; exact h1
        · have hz : (∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = 1
              then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)) = 0 := by
            refine Finset.sum_eq_zero (fun i _ => ?_)
            have hne : ¬ ((↑i : Fin (Theta.dim 2)).val = 1) := by
              intro hcon
              exact hA (by rw [← hval1 i hcon]; exact i.2)
            rw [if_neg hne]
          rw [hz, zero_add]; exact h2
      have hzeroK : ∀ (m : ℕ) (cc : ℝ), (∀ k : Fin n, m ≠ n + 4 + k.val) →
          (∑ k : Fin n, (if m = n + 4 + k.val then cc else 0)) = 0 := by
        intro m cc hm
        exact Finset.sum_eq_zero (fun k _ => if_neg (hm k))
      have hindk : ∀ a b : Fin n, n + 4 + a.val = n + 4 + b.val → a = b :=
        fun a b h => Fin.ext (by omega)
      have hsumk : ∀ (m : ℕ) (cc : ℝ), 0 ≤ cc →
          (∑ k : Fin n, (if m = n + 4 + k.val then cc else 0)) ≤ cc := by
        intro m cc hc0
        have e : (∑ k : Fin n, (if m = n + 4 + k.val then cc else 0))
            = ∑ k : Fin n, (if n + 4 + k.val = m then cc else 0) :=
          Finset.sum_congr rfl (fun k _ => by
            by_cases h : m = n + 4 + k.val
            · rw [if_pos h, if_pos h.symm]
            · rw [if_neg h, if_neg (fun hh => h hh.symm)])
        rw [e]
        exact hatmost (Fin n) (fun k => n + 4 + k.val) cc hc0 hindk m
      have hzeroH : ∀ j : ↥J, (∀ i : ↥I, ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val
            ∧ (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2)) →
          (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
              then (y j) ^ 2 else 0) else 0)) = 0 := by
        intro j hj
        refine Finset.sum_eq_zero (fun i _ => ?_)
        by_cases h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val
        · rw [if_pos h3, if_neg (fun he => hj i ⟨h3, he⟩)]
        · rw [if_neg h3]
      have hhigh : ∀ j : ↥J, (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
              then (y j) ^ 2 else 0) else 0)) ≤ (y j) ^ 2 := by
        intro j
        have hc0 : (0:ℝ) ≤ (y j) ^ 2 := sq_nonneg _
        have hb : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
              then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                then (y j) ^ 2 else 0) else 0))
            ≤ ∑ i : ↥I, (if (↑i : Fin (Theta.dim 2)).val = (↑j : Fin (Theta.dim 1)).val + 2
                then (y j) ^ 2 else 0) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          by_cases h : (↑i : Fin (Theta.dim 2)).val = (↑j : Fin (Theta.dim 1)).val + 2
          · by_cases hvj : (↑j : Fin (Theta.dim 1)).val = 0
            · have h3 : ¬ (3 ≤ (↑i : Fin (Theta.dim 2)).val) := by omega
              rw [if_pos h, if_neg h3]
              exact hc0
            · have h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val := by omega
              have he : (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2 := by omega
              rw [if_pos h, if_pos h3, if_pos he]
          · rw [if_neg h]
            by_cases h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val
            · have hlt : ¬ ((↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2) := by
                intro hh
                exact h (by omega)
              rw [if_pos h3, if_neg hlt]
            · rw [if_neg h3]
        exact le_trans hb (hatmost ↥I (fun i => (↑i : Fin (Theta.dim 2)).val) ((y j) ^ 2)
          hc0 hinjI ((↑j : Fin (Theta.dim 1)).val + 2))
      have hShigh : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0))
          = ∑ i : ↥I, ∑ j : ↥J, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
            then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
              then (y j) ^ 2 else 0) else 0) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases h3 : 3 ≤ (↑i : Fin (Theta.dim 2)).val
        · rw [if_pos h3, hZsq ((↑i : Fin (Theta.dim 2)).val - 2)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [if_pos h3]
        · rw [if_neg h3]
          exact (Finset.sum_eq_zero (fun j _ => if_neg h3)).symm
      have hpj : ∀ j : ↥J,
          ((if (j : Fin (Theta.dim 1)).val = 0 then (y j) ^ 2 else 0)
              + ((if (j : Fin (Theta.dim 1)).val = n + 2 then (y j) ^ 2 else 0)
              + ((if (j : Fin (Theta.dim 1)).val = n + 3 then (y j) ^ 2 else 0)
              + ∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val then (y j) ^ 2 else 0))))
            + (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
              then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                then (y j) ^ 2 else 0) else 0))
          ≤ (y j) ^ 2 := by
        intro j
        by_cases hA0 : (j : Fin (Theta.dim 1)).val = 0
        · have hA2 : ¬ ((j : Fin (Theta.dim 1)).val = n + 2) := by omega
          have hA3 : ¬ ((j : Fin (Theta.dim 1)).val = n + 3) := by omega
          have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
            intro k hk; omega
          have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
              then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                then (y j) ^ 2 else 0) else 0)) = 0 := by
            refine hzeroH j (fun i hcon => ?_)
            have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
              have h := (↑i : Fin (Theta.dim 2)).isLt; omega
            omega
          rw [if_pos hA0, if_neg hA2, if_neg hA3,
            hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4, hH]
          linarith
        · by_cases hA2 : (j : Fin (Theta.dim 1)).val = n + 2
          · have hA3 : ¬ ((j : Fin (Theta.dim 1)).val = n + 3) := by omega
            have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
              intro k hk; omega
            have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
                then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                  then (y j) ^ 2 else 0) else 0)) = 0 := by
              refine hzeroH j (fun i hcon => ?_)
              have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
                have h := (↑i : Fin (Theta.dim 2)).isLt; omega
              omega
            rw [if_neg hA0, if_pos hA2, if_neg hA3,
              hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4, hH]
            linarith
          · by_cases hA3 : (j : Fin (Theta.dim 1)).val = n + 3
            · have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
                intro k hk; omega
              have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
                  then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                    then (y j) ^ 2 else 0) else 0)) = 0 := by
                refine hzeroH j (fun i hcon => ?_)
                have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
                  have h := (↑i : Fin (Theta.dim 2)).isLt; omega
                omega
              rw [if_neg hA0, if_neg hA2, if_pos hA3,
                hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4, hH]
              linarith
            · by_cases hA4 : n + 4 ≤ (j : Fin (Theta.dim 1)).val
              · have hS : (∑ k : Fin n, (if (j : Fin (Theta.dim 1)).val = n + 4 + k.val
                    then (y j) ^ 2 else 0)) ≤ (y j) ^ 2 :=
                  hsumk ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) (sq_nonneg _)
                have hH : (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
                    then (if (↑j : Fin (Theta.dim 1)).val = (↑i : Fin (Theta.dim 2)).val - 2
                      then (y j) ^ 2 else 0) else 0)) = 0 := by
                  refine hzeroH j (fun i hcon => ?_)
                  have hi : (↑i : Fin (Theta.dim 2)).val < n + 4 := by
                    have h := (↑i : Fin (Theta.dim 2)).isLt; omega
                  omega
                rw [if_neg hA0, if_neg hA2, if_neg hA3, hH]
                linarith
              · have h4 : ∀ k : Fin n, (j : Fin (Theta.dim 1)).val ≠ n + 4 + k.val := by
                  intro k hk; omega
                have hH := hhigh j
                rw [if_neg hA0, if_neg hA2, if_neg hA3,
                  hzeroK ((j : Fin (Theta.dim 1)).val) ((y j) ^ 2) h4]
                linarith
      have hP : (∑ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2)
          ≤ Z 0 ^ 2 + KK + ∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
              then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0) := by
        have hA : (∑ i : ↥I, (∑ j : ↥J, Theta.weight 1 (↑i) (↑j) * y j) ^ 2)
            ≤ ∑ i : ↥I, (((if (↑i : Fin (Theta.dim 2)).val = 0
                then (∑ j : ↥J, Theta.weight 1 p0 (↑j) * y j) ^ 2 else 0)
              + ((if ((↑i : Fin (Theta.dim 2)).val = 1 ∨ (↑i : Fin (Theta.dim 2)).val = 2)
                then (∑ j : ↥J, Theta.weight 1 p1 (↑j) * y j) ^ 2 else 0)
                + (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
                  then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0)))) :=
          Finset.sum_le_sum (fun i _ => hpt i)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hA
        linarith [hA, hsumA, hsumB, hcore]
      have hQ : Z 0 ^ 2 + KK + (∑ i : ↥I, (if 3 ≤ (↑i : Fin (Theta.dim 2)).val
              then (Z ((↑i : Fin (Theta.dim 2)).val - 2)) ^ 2 else 0))
          ≤ ∑ j : ↥J, (y j) ^ 2 := by
        rw [hZK]
        rw [hShigh]
        rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun j _ => hpj j)
      linarith [hP, hQ]
    have hsub : ∀ (I : Finset (Fin (Theta.dim 2))) (J : Finset (Fin (Theta.dim 1))),
        I ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 2 → J ∈ PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.admSet Theta 1 → PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm (Theta.weight 1) I J ≤ 1 := by
      intro I J hI hJ
      rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.submatrixNorm]
      by_cases hne : I.Nonempty ∧ J.Nonempty
      · rw [if_pos hne]
        rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.matOpNorm]
        rw [ContinuousLinearMap.opNorm_le_iff (by norm_num : (0:ℝ) ≤ 1)]
        intro x
        have hxle : ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖ ≤ ‖x‖ := by
          have hsq : ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            simp only [Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec, hsq_abs]
            exact hmain I J hI hJ x.ofLp
          calc ‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖
              = Real.sqrt (‖(Matrix.toEuclideanLin (fun (i : ↥I) (j : ↥J) => Theta.weight 1 (↑i) (↑j))) x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt hsq
            _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)
        simpa using hxle
      · rw [if_neg hne]; norm_num
    rw [PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN.ssnpFactor]
    apply Real.sSup_le
    · rintro x ⟨I, J, hI, hJ, hx⟩
      rw [hx]
      exact hsub I J hI hJ
    · norm_num
  exact ⟨native_cross_statopia_math_node_3314998463_8a59d416,native_cross_statopia_math_node_2731678451_1cc6629d,native_cross_statopia_math_node_3295828213_248db081,native_cross_statopia_math_node_679077374_5a703882⟩
  /- @proof-region region.target-node.session.0c425061253476f1 end -/

end

end Statlib.Imported

