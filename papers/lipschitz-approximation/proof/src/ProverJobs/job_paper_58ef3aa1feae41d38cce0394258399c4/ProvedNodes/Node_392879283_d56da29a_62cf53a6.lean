import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_154337137_0d6ae6e6_db7eaefe
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2731678451_1cc6629d_50cfeaf2
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3295828213_248db081_fb838089
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_679077374_5a703882_8b4655b0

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
theorem statopia_math_node_392879283_d56da29a : ∀ (n : ℕ) (c t h : ℝ) (M alpha beta : Fin n → ℝ)
    (hc : 0 ≤ c) (hh : 0 < h) (hM : ∀ k : Fin n, 0 ≤ M k)
    (hnd : ¬ (c = 0 ∧ ∀ k : Fin n, M k = 0))
    (Theta : SSNN) (s Ms K : ℝ)
    (hs : s = Real.sqrt (1 / 2))
    (hMs : Ms = Real.sqrt (c ^ 2 + ∑ k : Fin n, (M k) ^ 2))
    (hK : K = c * (|t| + 1) + ∑ k : Fin n, M k * max 0 (beta k))
    (hdepth : Theta.depth = 2)
    (hd0 : n + 2 = Theta.dim 0)
    (hd1 : 2 * n + 4 = Theta.dim 1)
    (hd2 : n + 4 = Theta.dim 2)
    (hd3 : n + 2 = Theta.dim 3)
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
    (hb2 : ∀ (i : Fin (n + 2)),
      Theta.bias 2 (Fin.cast hd3 i) = (if i.val = 0 then -(K / 2) else 0)),
    SSNN.splitNormProduct Theta ≤ Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := by
  /- @proof-region region.target-node.session.e8a58082e45ea0b8 begin -/
  intro n c t h M alpha beta hc hh hM hnd Theta s Ms K hs hMs hK hdepth hd0 hd1 hd2 hd3 hW0 hb0 hW1 hb1 hW2 hb2
  have hs2 : s ^ 2 = 1 / 2 := by rw [hs, Real.sq_sqrt (by norm_num)]
  have hMsq : Ms ^ 2 = c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
    rw [hMs, Real.sq_sqrt (by positivity)]
  have hMsq2 : 0 < c ^ 2 + ∑ k : Fin n, (M k) ^ 2 := by
    have hSnn : 0 ≤ ∑ k : Fin n, (M k) ^ 2 := Finset.sum_nonneg (fun k _ => sq_nonneg (M k))
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ c ^ 2 + ∑ k : Fin n, (M k) ^ 2 by positivity) with h | h
    · exfalso
      apply hnd
      have hc2 : c ^ 2 = 0 := by linarith [sq_nonneg c]
      have hS0 : ∑ k : Fin n, (M k) ^ 2 = 0 := by linarith
      refine ⟨?_, ?_⟩
      · have hcc : c * c = 0 := by rw [← pow_two]; exact hc2
        exact mul_self_eq_zero.mp hcc
      · intro k
        have hle : (M k) ^ 2 ≤ ∑ i : Fin n, (M i) ^ 2 := by
          have h1 : (∑ i : Fin n, (if i = k then (M i) ^ 2 else 0)) ≤ ∑ i : Fin n, (M i) ^ 2 :=
            Finset.sum_le_sum (fun i _ => by
              split_ifs with hh
              · simp
              · positivity)
          have h2 : (∑ i : Fin n, (if i = k then (M i) ^ 2 else 0)) = (M k) ^ 2 := by
            rw [Finset.sum_ite_eq']
            simp
          rwa [h2] at h1
        have h0 : (M k) ^ 2 = 0 := by linarith [hle, hS0, sq_nonneg (M k)]
        have hcc : M k * M k = 0 := by rw [← pow_two]; exact h0
        exact mul_self_eq_zero.mp hcc
    · exact h
  have hMs_nonneg : 0 ≤ Ms := by
    rw [hMs]; exact Real.sqrt_nonneg _
  have hMs_ne : Ms ≠ 0 := by
    intro h0
    have hzero : c ^ 2 + ∑ k : Fin n, (M k) ^ 2 = 0 := by
      rw [← hMsq, h0]; ring
    linarith
  have hMs_pos : 0 < Ms := lt_of_le_of_ne hMs_nonneg (Ne.symm hMs_ne)
  have hsub_nn : ∀ {p q : ℕ} (W : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p)) (J : Finset (Fin q)),
      0 ≤ submatrixNorm W I J := by
    intro p q W I J
    simp only [submatrixNorm]
    split_ifs with h
    · simp only [matOpNorm]; exact norm_nonneg _
    · exact le_rfl
  have hf_nn : ∀ j, 0 ≤ ssnpFactor Theta j := by
    intro j
    rw [ssnpFactor]
    apply Real.sSup_nonneg
    rintro x ⟨I, J, hI, hJ, rfl⟩
    exact hsub_nn _ I J
  have hsum_attach : ∀ {k : ℕ} (sq : Finset (Fin k)) (F : Fin k → ℝ),
      (∑ x : ↥sq, F ↑x) = ∑ x ∈ sq, F x := by
    intro k sq F
    simpa using Finset.sum_attach sq F
  have sum_cast : ∀ {k l : ℕ} (h : k = l) (G : Fin l → ℝ),
      (∑ i : Fin k, G (Fin.cast h i)) = ∑ i : Fin l, G i := by
    intro k l h G
    refine Finset.sum_bij (fun (a : Fin k) (_ : a ∈ Finset.univ) => Fin.cast h a) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_univ _
    · intro a _ b _ hab
      exact (Fin.cast_inj h).mp hab
    · intro b _
      exact ⟨Fin.cast h.symm b, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _
      rfl
  have sum_single : ∀ {k : ℕ} (J : Finset (Fin k)) (y : ↥J → ℝ) (c : ℕ) (hc : c < k),
      (∑ j : ↥J, (if (↑j : Fin k).val = c then (1 : ℝ) else 0) * y j)
        = if h : (⟨c, hc⟩ : Fin k) ∈ J then y ⟨⟨c, hc⟩, h⟩ else 0 := by
    intro k J y c hc
    by_cases hmem : (⟨c, hc⟩ : Fin k) ∈ J
    · rw [dif_pos hmem]
      have hcongr : ∀ j : ↥J, (if (↑j : Fin k).val = c then (1 : ℝ) else 0) * y j
          = (if j = (⟨⟨c, hc⟩, hmem⟩ : ↥J) then y j else 0) := by
        intro j
        by_cases hj : j = (⟨⟨c, hc⟩, hmem⟩ : ↥J)
        · have hA : (↑(⟨⟨c, hc⟩, hmem⟩ : ↥J) : Fin k).val = c := rfl
          have hB : (⟨⟨c, hc⟩, hmem⟩ : ↥J) = (⟨⟨c, hc⟩, hmem⟩ : ↥J) := rfl
          rw [hj, if_pos hA, if_pos hB, one_mul]
        · have hval : (↑j : Fin k).val ≠ c := by
            intro he
            have hfin : (↑j : Fin k) = (⟨c, hc⟩ : Fin k) := by
              apply Fin.ext
              exact he
            exact hj (Subtype.ext hfin)
          rw [if_neg hj, if_neg hval, zero_mul]
      calc (∑ j : ↥J, (if (↑j : Fin k).val = c then (1 : ℝ) else 0) * y j)
          = (∑ j : ↥J, (if j = (⟨⟨c, hc⟩, hmem⟩ : ↥J) then y j else 0)) :=
            Finset.sum_congr rfl (fun j _ => hcongr j)
        _ = y (⟨⟨c, hc⟩, hmem⟩ : ↥J) := by
            rw [Finset.sum_ite_eq' Finset.univ (⟨⟨c, hc⟩, hmem⟩ : ↥J) y]
            simp
    · rw [dif_neg hmem]
      refine Finset.sum_eq_zero ?_
      intro b _
      have hval : (↑b : Fin k).val ≠ c := by
        intro he
        have hfin : (↑b : Fin k) = (⟨c, hc⟩ : Fin k) := by
          apply Fin.ext
          exact he
        exact hmem (hfin ▸ b.2)
      rw [if_neg hval, zero_mul]
  have hrow12w : ∀ q : Fin (Theta.dim 1),
      Theta.weight 1 (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4))) q
        = -(Theta.weight 1 (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4))) q) := by
    intro q
    obtain ⟨q', rfl⟩ : ∃ q' : Fin (2 * n + 4), Fin.cast hd1 q' = q :=
      ⟨Fin.cast hd1.symm q, Fin.ext rfl⟩
    have h1 := hW1 (⟨1, by omega⟩ : Fin (n + 4)) q'
    have h2 := hW1 (⟨2, by omega⟩ : Fin (n + 4)) q'
    rw [show (⟨1, by omega⟩ : Fin (n + 4)).val = 1 from rfl] at h1
    rw [show (⟨2, by omega⟩ : Fin (n + 4)).val = 2 from rfl] at h2
    rw [if_neg (by norm_num : ¬ ((1 : ℕ) = 0)), if_pos (by norm_num : (1 : ℕ) = 1)] at h1
    rw [if_neg (by norm_num : ¬ ((2 : ℕ) = 0)), if_neg (by norm_num : ¬ ((2 : ℕ) = 1)),
      if_pos (by norm_num : (2 : ℕ) = 2)] at h2
    rw [h1, h2]
    ring
  have hrow12b : Theta.bias 1 (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)))
      = -(Theta.bias 1 (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)))) := by
    have h1 := hb1 (⟨1, by omega⟩ : Fin (n + 4))
    have h2 := hb1 (⟨2, by omega⟩ : Fin (n + 4))
    rw [show (⟨1, by omega⟩ : Fin (n + 4)).val = 1 from rfl] at h1
    rw [show (⟨2, by omega⟩ : Fin (n + 4)).val = 2 from rfl] at h2
    rw [if_neg (by norm_num : ¬ ((1 : ℕ) = 0)), if_pos (by norm_num : (1 : ℕ) = 1)] at h1
    rw [if_neg (by norm_num : ¬ ((2 : ℕ) = 0)), if_neg (by norm_num : ¬ ((2 : ℕ) = 1)),
      if_pos (by norm_num : (2 : ℕ) = 2)] at h2
    rw [h1, h2]
  have hrow12 : rowPair Theta 1 (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)))
      = -(rowPair Theta 1 (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4)))) := by
    refine Prod.ext ?_ ?_
    · funext q
      simpa only [rowPair] using hrow12w q
    · simpa only [rowPair] using hrow12b
  have hexcl12 : ∀ J : Finset (Fin (Theta.dim 2)), J ∈ admSet Theta 2 →
      ¬ ((Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4))) ∈ J ∧
          (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4))) ∈ J) := by
    intro J hJ hcon
    have hJ' : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → rowPair Theta 1 i ≠ -(rowPair Theta 1 j) := by
      simpa [admSet, hdepth] using hJ
    have hne : (Fin.cast hd2 (⟨1, by omega⟩ : Fin (n + 4)))
        ≠ (Fin.cast hd2 (⟨2, by omega⟩ : Fin (n + 4))) := by
      intro h
      have h' : (⟨1, by omega⟩ : Fin (n + 4)) = (⟨2, by omega⟩ : Fin (n + 4)) :=
        (Fin.cast_inj hd2).mp h
      have h2 : (1 : ℕ) = 2 := congrArg Fin.val h'
      omega
    exact hJ' _ hcon.1 _ hcon.2 hne hrow12
  have hrow0w : ∀ q : Fin (Theta.dim 0),
      Theta.weight 0 (Fin.cast hd1 (⟨n + 2, by omega⟩ : Fin (2 * n + 4))) q
        = -(Theta.weight 0 (Fin.cast hd1 (⟨n + 3, by omega⟩ : Fin (2 * n + 4))) q) := by
    intro q
    obtain ⟨q', rfl⟩ : ∃ q' : Fin (n + 2), Fin.cast hd0 q' = q :=
      ⟨Fin.cast hd0.symm q, Fin.ext rfl⟩
    have h1 := hW0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)) q'
    have h2 := hW0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)) q'
    rw [dif_neg (by omega : ¬ ((n + 2) < n + 2)), dif_pos (by omega : (n + 2) < n + 4),
      if_neg (by omega : ¬ ((n + 2) < n + 2)), if_pos (by rfl : (n + 2) = (n + 2))] at h1
    rw [dif_neg (by omega : ¬ ((n + 3) < n + 2)), dif_pos (by omega : (n + 3) < n + 4),
      if_neg (by omega : ¬ ((n + 3) < n + 2)), if_neg (by omega : ¬ ((n + 3) = n + 2)),
      if_pos (by rfl : (n + 3) = (n + 3))] at h2
    rw [h1, h2]
    split_ifs <;> ring
  have hrow0b : Theta.bias 0 (Fin.cast hd1 (⟨n + 2, by omega⟩ : Fin (2 * n + 4)))
      = -(Theta.bias 0 (Fin.cast hd1 (⟨n + 3, by omega⟩ : Fin (2 * n + 4)))) := by
    have h1 := hb0 (⟨n + 2, by omega⟩ : Fin (2 * n + 4))
    have h2 := hb0 (⟨n + 3, by omega⟩ : Fin (2 * n + 4))
    rw [dif_neg (by omega : ¬ ((n + 2) < n + 2)), dif_pos (by rfl : (n + 2) = (n + 2))] at h1
    rw [dif_neg (by omega : ¬ ((n + 3) < n + 2)), dif_neg (by omega : ¬ ((n + 3) = n + 2)),
      dif_pos (by rfl : (n + 3) = (n + 3))] at h2
    rw [h1, h2]
  have matOpNorm_le_of_rowsum : ∀ {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
      (A : Matrix m n ℝ) (C : ℝ), 0 ≤ C →
      (∀ y : n → ℝ, ∑ i, (∑ j, A i j * y j) ^ 2 ≤ C ^ 2 * ∑ j, (y j) ^ 2) →
      matOpNorm A ≤ C := by
    intro m n _ _ _ A C hC h
    rw [matOpNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ hC ?_
    intro x
    rw [LinearMap.coe_toContinuousLinearMap']
    set y : EuclideanSpace ℝ m := (Matrix.toEuclideanLin A) x with hydef
    have hy : y.ofLp = A.mulVec x.ofLp := Matrix.ofLp_toEuclideanLin_apply A x
    have hy2 : ‖y‖ ^ 2 = ∑ i : m, (A.mulVec x.ofLp i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hy]
      simp [Real.norm_eq_abs, sq_abs]
    have hx2 : ‖x‖ ^ 2 = ∑ j : n, (x.ofLp j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have h3 : ∑ i : m, (A.mulVec x.ofLp i) ^ 2 ≤ C ^ 2 * ∑ j : n, (x.ofLp j) ^ 2 := by
      have hmv : ∀ i : m, A.mulVec x.ofLp i = ∑ j : n, A i j * x.ofLp j := fun i => rfl
      simpa only [hmv] using h x.ofLp
    have h4 : ‖y‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
      rw [hy2, mul_pow, hx2]
      exact h3
    have hb : 0 ≤ C * ‖x‖ := mul_nonneg hC (norm_nonneg x)
    have e1 : ‖y‖ = Real.sqrt (‖y‖ * ‖y‖) := (Real.sqrt_mul_self (norm_nonneg y)).symm
    have e2 : C * ‖x‖ = Real.sqrt ((C * ‖x‖) * (C * ‖x‖)) := (Real.sqrt_mul_self hb).symm
    rw [e1, e2]
    rw [← pow_two, ← pow_two]
    exact Real.sqrt_le_sqrt h4
  have hf0 : ssnpFactor Theta 0 ≤ Real.sqrt (1 + Ms ^ 2) :=
    statopia_math_node_2731678451_1cc6629d n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hW0 hb0
  have hf1 : ssnpFactor Theta 1 ≤ 1 :=
    statopia_math_node_679077374_5a703882 n c t h M beta hc hh hM hnd Theta s Ms K hs hMs hdepth hd0 hd1 hd2 hW0 hb0 hW1 hb1
  have hf2 : ssnpFactor Theta 2 ≤ 1 := by
    rw [ssnpFactor]
    refine Real.sSup_le ?_ (by norm_num)
    rintro x ⟨I, J, hI, hJ, rfl⟩
    have hIu : I = Finset.univ := by
      simpa [admSet, hdepth] using hI
    rw [hIu, submatrixNorm]
    split_ifs with hne
    · have hrow0 : ∀ (i : Fin (Theta.dim (2 + 1))) (j : ↥J), i.val = 0 →
          Theta.weight 2 i (↑j)
            = s * (if (↑j : Fin (Theta.dim 2)).val = 0 then (1 : ℝ) else 0)
              + s * (if (↑j : Fin (Theta.dim 2)).val = 1 then 1 else 0)
              + s * (if (↑j : Fin (Theta.dim 2)).val = 2 then 1 else 0) := by
        intro i j hi
        have hcast1 : Fin.cast hd3 (Fin.cast hd3.symm i) = i := Fin.ext rfl
        have hcast2 : Fin.cast hd2 (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))) = (↑j : Fin (Theta.dim 2)) := Fin.ext rfl
        have hv1 : (Fin.cast hd3.symm i).val = i.val := rfl
        have hv2 : (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))).val = (↑j : Fin (Theta.dim 2)).val := rfl
        have h := hW2 (Fin.cast hd3.symm i) (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2))))
        rw [hcast1, hcast2] at h
        simp only [hv1, hv2, hi] at h
        simpa using h
      have hrow1 : ∀ (i : Fin (Theta.dim (2 + 1))) (j : ↥J), i.val = 1 →
          Theta.weight 2 i (↑j)
            = (if (↑j : Fin (Theta.dim 2)).val = 3 then (1 : ℝ) else 0) := by
        intro i j hi
        have hcast1 : Fin.cast hd3 (Fin.cast hd3.symm i) = i := Fin.ext rfl
        have hcast2 : Fin.cast hd2 (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))) = (↑j : Fin (Theta.dim 2)) := Fin.ext rfl
        have hv1 : (Fin.cast hd3.symm i).val = i.val := rfl
        have hv2 : (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))).val = (↑j : Fin (Theta.dim 2)).val := rfl
        have h := hW2 (Fin.cast hd3.symm i) (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2))))
        rw [hcast1, hcast2] at h
        simp only [hv1, hv2, hi] at h
        simpa using h
      have hrowk : ∀ (i : Fin (Theta.dim (2 + 1))) (j : ↥J), 2 ≤ i.val →
          Theta.weight 2 i (↑j)
            = (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1 : ℝ) else 0) := by
        intro i j hi
        have hcast1 : Fin.cast hd3 (Fin.cast hd3.symm i) = i := Fin.ext rfl
        have hcast2 : Fin.cast hd2 (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))) = (↑j : Fin (Theta.dim 2)) := Fin.ext rfl
        have hv1 : (Fin.cast hd3.symm i).val = i.val := rfl
        have hv2 : (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2)))).val = (↑j : Fin (Theta.dim 2)).val := rfl
        have h := hW2 (Fin.cast hd3.symm i) (Fin.cast hd2.symm ((↑j : Fin (Theta.dim 2))))
        rw [hcast1, hcast2] at h
        simp only [hv1, hv2] at h
        rw [if_neg (by omega : ¬ (i.val = 0)), if_neg (by omega : ¬ (i.val = 1))] at h
        simpa using h
      refine matOpNorm_le_of_rowsum _ 1 (by norm_num) ?_
      intro y
      simp only [one_pow, one_mul]
      have hA : ∀ (c : ℕ) (hc : c < Theta.dim 2),
          (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = c then (1 : ℝ) else 0) * y j)
            = if h : (⟨c, hc⟩ : Fin (Theta.dim 2)) ∈ J then y ⟨⟨c, hc⟩, h⟩ else 0 :=
        fun c hc => sum_single J y c hc
      have hrow0sum : ∀ (i : Fin (n + 2)), i.val = 0 →
          (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j)
            = s * (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 0 then (1 : ℝ) else 0) * y j)
              + s * (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 1 then (1 : ℝ) else 0) * y j)
              + s * (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 2 then (1 : ℝ) else 0) * y j) := by
        intro i hi
        have h1 : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
            = (s * ((if (↑j : Fin (Theta.dim 2)).val = 0 then (1 : ℝ) else 0) * y j)
                + s * ((if (↑j : Fin (Theta.dim 2)).val = 1 then (1 : ℝ) else 0) * y j)
                + s * ((if (↑j : Fin (Theta.dim 2)).val = 2 then (1 : ℝ) else 0) * y j)) := by
          intro j
          rw [hrow0 (Fin.cast hd3 i) j hi]
          ring
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hrow1sum : ∀ (i : Fin (n + 2)), i.val = 1 →
          (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j)
            = (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = 3 then (1 : ℝ) else 0) * y j) := by
        intro i hi
        have h1 : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
            = (if (↑j : Fin (Theta.dim 2)).val = 3 then (1 : ℝ) else 0) * y j := by
          intro j
          rw [hrow1 (Fin.cast hd3 i) j hi]
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
      have hrowksum : ∀ (i : Fin (n + 2)), 2 ≤ i.val →
          (∑ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j)
            = (∑ j : ↥J, (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1 : ℝ) else 0) * y j) := by
        intro i hi
        have h1 : ∀ j : ↥J, Theta.weight 2 (Fin.cast hd3 i) (↑j) * y j
            = (if (↑j : Fin (Theta.dim 2)).val = (i.val - 2) + 4 then (1 : ℝ) else 0) * y j := by
          intro j
          have hv : (Fin.cast hd3 i).val = i.val := rfl
          rw [hrowk (Fin.cast hd3 i) j hi, hv]
        rw [Finset.sum_congr rfl (fun j _ => h1 j)]
      exact statopia_math_node_3295828213_248db081 n c h M Theta s Ms K hs hdepth hd1 hd2 hd3 hW1 hb1 hW2 J hJ y
    · norm_num
  have hprod3 : splitNormProduct Theta
      = ssnpFactor Theta 0 * ssnpFactor Theta 1 * ssnpFactor Theta 2 := by
    unfold splitNormProduct
    rw [hdepth, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
    simp only [Finset.prod_range_zero]
    ring
  have hsqrt : Real.sqrt (1 + Ms ^ 2) = Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := by
    congr 1
    rw [hMsq]; ring
  have hmul1 : ssnpFactor Theta 0 * ssnpFactor Theta 1 ≤ Real.sqrt (1 + Ms ^ 2) * 1 :=
    mul_le_mul hf0 hf1 (hf_nn 1) (Real.sqrt_nonneg _)
  have hmul2 : ssnpFactor Theta 0 * ssnpFactor Theta 1 * ssnpFactor Theta 2
      ≤ Real.sqrt (1 + Ms ^ 2) * 1 * 1 :=
    mul_le_mul hmul1 hf2 (hf_nn 2) (by positivity)
  rw [hprod3]
  calc ssnpFactor Theta 0 * ssnpFactor Theta 1 * ssnpFactor Theta 2
      ≤ Real.sqrt (1 + Ms ^ 2) * 1 * 1 := hmul2
    _ = Real.sqrt (1 + Ms ^ 2) := by ring
    _ = Real.sqrt (1 + c ^ 2 + ∑ k : Fin n, (M k) ^ 2) := hsqrt
  /- @proof-region region.target-node.session.e8a58082e45ea0b8 end -/

end
end Statlib.Imported

