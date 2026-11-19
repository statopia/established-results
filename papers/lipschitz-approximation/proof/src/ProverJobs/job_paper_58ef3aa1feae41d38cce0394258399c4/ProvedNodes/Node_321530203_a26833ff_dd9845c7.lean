import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_1704191734_1da17f98_a88e538c
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_223618666_151d41a5_b8f943a8
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2458608351_cad156b5_8552d85d
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3011003211_c5c63797_b2b6191e
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3894018995_d717a934_35cb3374
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4216339630_c544ce9f_1dd90f91



import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3041829729_77390682_6f28469e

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
theorem statopia_math_node_321530203_a26833ff : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f)
    (ell : Fin d → ℕ) (D : ℕ) (hD : 1 ≤ D) (hA : 0 < dStar f ell),
    let G : ℝ :=
      (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
          Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2)) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d)
    ∃ (Theta' : SSNN) (hin : Theta'.dim 0 = d)
      (hout : Theta'.dim (Theta'.depth + 1) = 1),
      Theta'.depth = Dscan d ell + md d * Dd d D ∧
        (∀ j : ℕ, j ≤ Theta'.depth + 1 → Theta'.dim j ≤ Wd d) ∧
        SSNN.splitNormProduct Theta' ≤ G ∧
        0 < G ∧
        (∀ x : Fin d → ℝ, x ∈ unitCube d →
          |Theta'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm 0) -
              Delta f ell x| ≤
            9 * (2 : ℝ) ^ d * ((2.1 : ℝ) ^ (md d) - 1) * dStar f ell *
              (2 : ℝ) ^ (-(2 * (D : ℤ)))) ∧
        InSSNNClass d (DlD d ell D) (Wd d) G
          (fun x => Theta'.eval (fun k => x (Fin.cast hin k)) (Fin.cast hout.symm 0)) := by
  /- @proof-region region.target-node.session.c530b7a528481998 begin -/
  intro d hd s hs f hf ℓ D hD hA
  dsimp only
  have hGpos : (0 : ℝ) < Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
      Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) *
      (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) := by
    have h1 : (0 : ℝ) < Real.rpow 2 ((d : ℝ) - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < max 1 (2 * (2 : ℝ) ^ d) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have h4 : (0 : ℝ) < 6 * Real.sqrt (2 * Real.exp 1) := by positivity
    refine mul_pos (mul_pos (mul_pos h1 h2) ?_) (pow_pos h4 _)
    positivity
  let Yr : Fin d → Fin 2 → ℕ → ℝ → ℝ := fun k gamma m t =>
    Nat.rec (0 : ℝ)
      (fun n ih =>
        if hn : n < levK ℓ k then
          (if n % 2 = (gamma : ℕ) then
            max ih ((mesh ℓ k).rpow (1 / 2) *
              (mesh ℓ k / 2 - max (t - nodeCoord ℓ k ⟨n, hn⟩ DiffSign.zero) 0 -
                max (nodeCoord ℓ k ⟨n, hn⟩ DiffSign.zero - t) 0))
          else ih)
        else ih) m
  let Y : Fin d → Fin 2 → (Fin d → ℝ) → ℝ := fun k gamma x => Yr k gamma (levK ℓ k) (x k)
  have hYrec0 : ∀ (k : Fin d) (gamma : Fin 2) (t : ℝ), Yr k gamma 0 t = 0 := by
    intro k gamma t
    rfl
  have hYrecstep : ∀ (k : Fin d) (n : Fin (levK ℓ k)) (gamma : Fin 2) (t : ℝ),
      Yr k gamma ((n : ℕ) + 1) t =
        if (n : ℕ) % 2 = (gamma : ℕ) then
          max (Yr k gamma (n : ℕ) t)
            ((mesh ℓ k).rpow (1 / 2) *
              (mesh ℓ k / 2 - max (t - nodeCoord ℓ k n DiffSign.zero) 0 -
                max (nodeCoord ℓ k n DiffSign.zero - t) 0))
        else Yr k gamma (n : ℕ) t := by
    intro k n gamma t
    dsimp only [Yr]
    rw [dif_pos n.isLt]
  have hmeshpos : ∀ k : Fin d, 0 < mesh ℓ k := by
    intro k
    unfold mesh levK
    positivity
  have hrpow : ∀ k : Fin d,
      Real.rpow (mesh ℓ k) (3 / 2) / 2 = Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k / 2 := by
    intro k
    have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    have h1 : Real.rpow (mesh ℓ k) (1 / 2 + 1) = Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k := by
      have h' := Real.rpow_add (hmeshpos k) (1 / 2) (1 : ℝ)
      simpa using h'
    rw [h32, h1]
  have hKpos : ∀ k : Fin d, 1 ≤ levK ℓ k := by
    intro k
    have h : 0 < 2 ^ ℓ k := Nat.pow_pos (by norm_num : (0 : ℕ) < 2)
    unfold levK
    omega
  have hy1 : ∀ (k : Fin d), k ∈ coordTail d → ∀ (gamma : Fin 2) (x : Fin d → ℝ),
      x ∈ unitCube d → 0 ≤ Y k gamma x ∧ Y k gamma x ≤ Real.rpow (mesh ℓ k) (3 / 2) / 2 := by
    intro k hk gamma x hx
    have hchild := statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
      (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
    obtain ⟨-, hbd, -, -⟩ := hchild
    have h2 : ((⟨levK ℓ k - 1, by have := hKpos k; omega⟩ : Fin (levK ℓ k)) : ℕ) + 1 = levK ℓ k := by
      show levK ℓ k - 1 + 1 = levK ℓ k
      exact Nat.sub_add_cancel (hKpos k)
    have h1 : 0 ≤ Yr k gamma (levK ℓ k) (x k) ∧
        Yr k gamma (levK ℓ k) (x k) ≤ Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k / 2 := by
      have h := hbd (⟨levK ℓ k - 1, by have := hKpos k; omega⟩ : Fin (levK ℓ k)) gamma (x k)
      rwa [h2] at h
    change 0 ≤ Yr k gamma (levK ℓ k) (x k) ∧
      Yr k gamma (levK ℓ k) (x k) ≤ Real.rpow (mesh ℓ k) (3 / 2) / 2
    exact ⟨h1.1, by rw [hrpow k]; exact h1.2⟩
  have hy2 : ∀ (k : Fin d), k ∈ coordTail d → ∀ (a : Fin (levK ℓ k)) (x : Fin d → ℝ),
      (a : ℝ) * mesh ℓ k < x k →
        x k < ((a : ℝ) + 1) * mesh ℓ k →
          Y k ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ x =
              Real.rpow (mesh ℓ k) (1 / 2) * tent ℓ k a (x k) ∧
            Y k ⟨1 - (a : ℕ) % 2,
              (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ x = 0 := by
    intro k hk a x hlo hhi
    have hchild := statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
      (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
    obtain ⟨-, -, hint, -⟩ := hchild
    constructor
    · have h := hint a ⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ (x k) hlo hhi
      have hidx : (((⟨(a : ℕ) % 2, Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2)⟩ : Fin 2)) : ℕ)
          = (a : ℕ) % 2 := rfl
      rw [if_pos hidx] at h
      simpa only [Y] using h
    · have h := hint a ⟨1 - (a : ℕ) % 2,
          (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ (x k) hlo hhi
      have hidx : ¬ ((a : ℕ) % 2 = ((⟨1 - (a : ℕ) % 2,
          (by have h := Nat.mod_lt (a : ℕ) (by norm_num : 0 < 2); omega)⟩ : Fin 2) : ℕ)) := by
        show ¬ ((a : ℕ) % 2 = 1 - (a : ℕ) % 2)
        omega
      rw [if_neg hidx] at h
      simpa only [Y] using h
  have hy3 : ∀ (k : Fin d), k ∈ coordTail d → ∀ (gamma : Fin 2) (b : ℕ), b ≤ levK ℓ k →
      ∀ x : Fin d → ℝ, x k = (b : ℝ) * mesh ℓ k → Y k gamma x = 0 := by
    intro k hk gamma b hb x hx
    have hchild := statopia_math_node_223618666_151d41a5 d hd ℓ k (Yr k)
      (fun gam t => hYrec0 k gam t) (fun n gam t => hYrecstep k n gam t)
    obtain ⟨-, -, -, hzero⟩ := hchild
    have hz := hzero gamma b hb
    simpa only [Y, hx] using hz
  obtain ⟨P, N, Θs, hΘs_depth, hΘs_in, hΘs_out, e, hΘs_w, hΘs_snp, he_evals, he_Y, he_x,
    hPNbd, hAB, hidx, hDeltaEq⟩ :=
    statopia_math_node_3011003211_c5c63797 d hd s hs f hf ℓ Y hy1 hy2 hy3 hA
  obtain ⟨φ, hφ_class, hφ_err⟩ := statopia_math_node_2458608351_cad156b5 d hd D hD
  obtain ⟨Θφ, hφ_depth, hφ_in, hφ_out, hφ_w, hφ_snp, hφ_eval⟩ := hφ_class
  let i0 : Fin d := ⟨0, by omega⟩
  have hTI : Fintype.card {k : Fin d // k ≠ i0} = d - 1 := by
    rw [Fintype.card_subtype, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ i0)]
    simp
  have hEta : Fintype.card ((k : {k : Fin d // k ≠ i0}) → Fin 2) = 2 ^ (d - 1) := by
    simp [hTI]
  have hOpt : Fintype.card (Option {k : Fin d // k ≠ i0}) = d := by
    rw [Fintype.card_option, hTI]
    omega
  have hcopy : Fintype.card (((k : {k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) = 2 ^ d := by
    rw [Fintype.card_prod, hEta, Fintype.card_fin, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ d)]
  have hrows : Fintype.card ((((k : {k : Fin d // k ≠ i0}) → Fin 2) × Fin 2) ×
      Option {k : Fin d // k ≠ i0}) = 2 ^ d * d := by
    rw [Fintype.card_prod, hcopy, hOpt]
  obtain ⟨idx, Nmat, hNmat_spec, hNR_bd, hGscan_bd⟩ := hidx
  have hmd : 1 ≤ md d := by
    have h2 : 2 ≤ 2 ^ md d := le_trans hd (Nat.le_pow_clog (by norm_num) d)
    cases hc : md d with
    | zero => rw [hc] at h2; norm_num at h2
    | succ n => omega
  have hDd : 1 ≤ Dd d D := by unfold Dd; omega
  let Rmat : Matrix (Fin 1) (Fin (2 ^ d)) ℝ :=
    fun _ cop => dStar f ℓ * (if ((idx cop).2 : ℕ) = 0 then 1 else -1)
  let M : Matrix (Fin (2 ^ d * d)) (Fin (Θs.dim (Θs.depth + 1))) ℝ :=
    fun i j => Nmat i (Fin.cast hΘs_out j)
  obtain ⟨ΘsN, hΘsN_depth, hΘsN_in, hΘsN_mid, hΘsN_out, hΘsN_outq, hΘsN_eval, hΘsN_snp⟩ :=
    statopia_math_node_4216339630_c544ce9f Θs (2 ^ d * d) M
      (fun _ : Fin (2 ^ d * d) => (0 : ℝ))
  have hd1 : 1 ≤ d := by omega
  have hWd1 : d ≤ Wd d := by
    have h1 : 1 ≤ 10 * 2 ^ d := Nat.mul_pos (by norm_num) (pow_pos (by norm_num) d)
    calc d = d * 1 := (Nat.mul_one d).symm
      _ ≤ d * (10 * 2 ^ d) := Nat.mul_le_mul_left d h1
      _ = Wd d := by rw [Wd]; ring
  have hWd2 : 2 ^ d + 4 * d - 1 ≤ Wd d := by
    have h2d : 1 ≤ 2 ^ d := pow_pos (by norm_num : (0 : ℕ) < 2) d
    have hle : 2 ^ d + 4 * d ≤ Wd d := by
      have ha : 2 ^ d ≤ d * 2 ^ d := by
        calc 2 ^ d = 1 * 2 ^ d := (one_mul _).symm
          _ ≤ d * 2 ^ d := Nat.mul_le_mul_right _ hd1
      have hb : 4 * d ≤ 4 * d * 2 ^ d := by
        calc 4 * d = 4 * d * 1 := (Nat.mul_one _).symm
          _ ≤ 4 * d * 2 ^ d := Nat.mul_le_mul_left _ h2d
      have heq : d * 2 ^ d + 4 * d * 2 ^ d = 5 * (d * 2 ^ d) := by ring
      have h5 : 5 * (d * 2 ^ d) ≤ 10 * d * 2 ^ d := by
        calc 5 * (d * 2 ^ d) ≤ 10 * (d * 2 ^ d) :=
              Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 10)
          _ = 10 * d * 2 ^ d := by ring
      calc 2 ^ d + 4 * d ≤ d * 2 ^ d + 4 * d * 2 ^ d := Nat.add_le_add ha hb
        _ = 5 * (d * 2 ^ d) := heq
        _ ≤ 10 * d * 2 ^ d := h5
        _ = Wd d := by rw [Wd]
    exact le_trans (Nat.sub_le (2 ^ d + 4 * d) 1) hle
  have hWd3 : 2 ^ d * d ≤ Wd d := by
    have h1 : d ≤ 10 * d := by
      calc d = d * 1 := (Nat.mul_one d).symm
        _ ≤ d * 10 := Nat.mul_le_mul_left d (by norm_num)
        _ = 10 * d := Nat.mul_comm _ _
    have h : d * 2 ^ d ≤ 10 * d * 2 ^ d := Nat.mul_le_mul_right (2 ^ d) h1
    calc 2 ^ d * d = d * 2 ^ d := Nat.mul_comm _ _
      _ ≤ 10 * d * 2 ^ d := h
      _ = Wd d := by rw [Wd]
  have hWd0 : 1 ≤ Wd d := le_trans hd1 hWd1
  have hΘsN_w : ∀ j : ℕ, j ≤ ΘsN.depth + 1 → ΘsN.dim j ≤ Wd d := by
    intro j hj
    have hj' : j ≤ Θs.depth + 1 := by rw [← hΘsN_depth]; exact hj
    have hout' : ΘsN.dim (Θs.depth + 1) = 2 ^ d * d := by
      rw [← hΘsN_depth]; exact hΘsN_out
    rcases Nat.eq_or_lt_of_le hj' with heq | hlt
    · rw [heq, hout']
      exact hWd3
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, hΘsN_in, hΘs_in]
        exact hWd1
      · rw [hΘsN_mid j (by omega) (by omega)]
        exact le_trans (hΘs_w j (by omega)) hWd2
  obtain ⟨PiNet, hP_depth, hP_dim, hP_snp, hP_eval⟩ :=
    statopia_math_node_1704191734_1da17f98 (2 ^ d) (md d * Dd d D) d
      (pow_pos (by norm_num : (0 : ℕ) < 2) d) (Nat.mul_pos hmd hDd) (by omega)
      Θφ hφ_depth hφ_in
  have hP_in : PiNet.dim 0 = 2 ^ d * d := by
    rw [hP_dim 0 (Nat.zero_le _), hφ_in]
  have hP_out : PiNet.dim (PiNet.depth + 1) = 2 ^ d := by
    rw [hP_depth, hP_dim (md d * Dd d D + 1) (le_refl _), ← hφ_depth, hφ_out, mul_one]
  have hP_w : ∀ j : ℕ, j ≤ PiNet.depth + 1 → PiNet.dim j ≤ Wd d := by
    intro j hj
    have hj' : j ≤ md d * Dd d D + 1 := by rw [← hP_depth]; exact hj
    rw [hP_dim j hj']
    calc 2 ^ d * Θφ.dim j ≤ 2 ^ d * (10 * d) :=
          Nat.mul_le_mul_left _ (hφ_w j (by rw [hφ_depth]; exact hj'))
      _ = Wd d := by rw [Wd]; ring
  have hP_snpG : SSNN.splitNormProduct PiNet ≤ (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) :=
    le_trans hP_snp hφ_snp
  have hP1 : 1 ≤ PiNet.depth := by rw [hP_depth]; exact Nat.mul_pos hmd hDd
  have hcomp : PiNet.dim 0 = ΘsN.dim (ΘsN.depth + 1) := by rw [hP_in, hΘsN_out]
  obtain ⟨Θc, hΘc_in, hΘc_out, hΘc_depth, hΘc_dim1, hΘc_dim2, hΘc_eval, hΘc_snp⟩ :=
    statopia_math_node_3894018995_d717a934 ΘsN PiNet hP1 hcomp
  have hΘc_w : ∀ j : ℕ, j ≤ Θc.depth + 1 → Θc.dim j ≤ Wd d := by
    intro j hj
    have hjd : j ≤ ΘsN.depth + PiNet.depth + 1 := by rw [hΘc_depth] at hj; exact hj
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, hΘc_in, hΘsN_in, hΘs_in]
      exact hWd1
    · by_cases hle : j ≤ ΘsN.depth
      · rw [hΘc_dim1 j (by omega) hle]
        exact hΘsN_w j (by omega)
      · have hjeq : j = ΘsN.depth + (j - ΘsN.depth) := by omega
        have hj1 : 1 ≤ j - ΘsN.depth := by omega
        have hj2 : j - ΘsN.depth ≤ PiNet.depth + 1 := by omega
        rw [hjeq, hΘc_dim2 (j - ΘsN.depth) hj1 hj2]
        exact hP_w (j - ΘsN.depth) hj2
  let M2 : Matrix (Fin 1) (Fin (Θc.dim (Θc.depth + 1))) ℝ :=
    fun i j => Rmat i (Fin.cast hP_out (Fin.cast hΘc_out j))
  obtain ⟨Θ', hΘ'_depth, hΘ'_in, hΘ'_mid, hΘ'_out, hΘ'_out1, hΘ'_eval, hΘ'_snp⟩ :=
    statopia_math_node_4216339630_c544ce9f Θc 1 M2 (fun _ : Fin 1 => (0 : ℝ))
  have hΘ'd : Θ'.depth = Dscan d ℓ + md d * Dd d D := by
    rw [hΘ'_depth, hΘc_depth, hΘsN_depth, hΘs_depth, hP_depth]
  have hΘ'dim0 : Θ'.dim 0 = d := by
    rw [hΘ'_in, hΘc_in, hΘsN_in, hΘs_in]
  have hΘ'w : ∀ j : ℕ, j ≤ Θ'.depth + 1 → Θ'.dim j ≤ Wd d := by
    intro j hj
    have hj' : j ≤ Θc.depth + 1 := by rw [hΘ'_depth] at hj; exact hj
    have hout' : Θ'.dim (Θc.depth + 1) = 1 := by rw [← hΘ'_depth]; exact hΘ'_out
    rcases Nat.eq_or_lt_of_le hj' with heq | hlt
    · rw [heq, hout']
      exact hWd0
    · rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0, hΘ'_in, hΘc_in, hΘsN_in, hΘs_in]
        exact hWd1
      · rw [hΘ'_mid j (by omega) (by omega)]
        exact hΘc_w j (by omega)
  have hΘ'snpG : SSNN.splitNormProduct Θ' ≤
      Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
        Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) := by
    have hSNP : ∀ (Θ : SSNN), 0 ≤ SSNN.splitNormProduct Θ := by
      intro Θ
      refine Finset.prod_nonneg ?_
      intro j hj
      refine Real.sSup_nonneg ?_
      rintro c ⟨I, J, hI, hJ, rfl⟩
      unfold SSNN.submatrixNorm
      split_ifs with h
      · exact norm_nonneg _
      · exact le_refl 0
    have hC : (0 : ℝ) ≤ (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) := by positivity
    have hG' : SSNN.splitNormProduct Θs * SSNN.matOpNorm M * SSNN.matOpNorm M2 ≤
        Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
          Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) := by
      have hcast : ∀ {q n m : ℕ} (h : n = m) (A : Matrix (Fin q) (Fin m) ℝ),
          SSNN.matOpNorm (fun (i : Fin q) (j : Fin n) => A i (Fin.cast h j)) =
            SSNN.matOpNorm A := by
        intro q n m h A
        obtain rfl := h
        rfl
      have hMtr : SSNN.matOpNorm M = SSNN.matOpNorm Nmat := hcast hΘs_out Nmat
      have hM2tr : SSNN.matOpNorm M2 = SSNN.matOpNorm Rmat :=
        hcast (hΘc_out.trans hP_out) Rmat
      rw [hMtr, hM2tr]
      exact hGscan_bd
    have h1 : SSNN.splitNormProduct Θ' ≤
        (SSNN.splitNormProduct ΘsN * SSNN.splitNormProduct PiNet) * SSNN.matOpNorm M2 := by
      calc SSNN.splitNormProduct Θ' ≤ SSNN.splitNormProduct Θc * SSNN.matOpNorm M2 := hΘ'_snp
        _ ≤ (SSNN.splitNormProduct ΘsN * SSNN.splitNormProduct PiNet) * SSNN.matOpNorm M2 :=
            mul_le_mul_of_nonneg_right hΘc_snp (norm_nonneg _)
    have h2 : (SSNN.splitNormProduct ΘsN * SSNN.splitNormProduct PiNet) * SSNN.matOpNorm M2 ≤
        ((SSNN.splitNormProduct Θs * SSNN.matOpNorm M) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d)) * SSNN.matOpNorm M2 := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_mul hΘsN_snp hP_snpG (hSNP PiNet)
        (mul_nonneg (hSNP Θs) (norm_nonneg _))
    have h3 : ((SSNN.splitNormProduct Θs * SSNN.matOpNorm M) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d)) * SSNN.matOpNorm M2 =
        (SSNN.splitNormProduct Θs * SSNN.matOpNorm M * SSNN.matOpNorm M2) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) := by ring
    have h4 : (SSNN.splitNormProduct Θs * SSNN.matOpNorm M * SSNN.matOpNorm M2) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) ≤
        (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
          Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2)) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) :=
      mul_le_mul_of_nonneg_right hG' hC
    calc SSNN.splitNormProduct Θ' ≤
          (SSNN.splitNormProduct ΘsN * SSNN.splitNormProduct PiNet) * SSNN.matOpNorm M2 := h1
      _ ≤ ((SSNN.splitNormProduct Θs * SSNN.matOpNorm M) *
            (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d)) * SSNN.matOpNorm M2 := h2
      _ = (SSNN.splitNormProduct Θs * SSNN.matOpNorm M * SSNN.matOpNorm M2) *
            (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) := h3
      _ ≤ (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
            Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2)) *
            (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d) := h4
  have hΘ'err : ∀ x : Fin d → ℝ, x ∈ unitCube d →
      |Θ'.eval (fun k => x (Fin.cast hΘ'dim0 k)) (Fin.cast hΘ'_out.symm 0) - Delta f ℓ x| ≤
        9 * (2 : ℝ) ^ d * ((2.1 : ℝ) ^ (md d) - 1) * dStar f ℓ *
          (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
    intro x hx
    have hdc' : ΘsN.dim 0 = d := hΘsN_in.trans hΘs_in
    have hdc : Θc.dim 0 = d := hΘc_in.trans hdc'
    have hstep1 : Θ'.eval (fun k => x (Fin.cast hΘ'dim0 k)) (Fin.cast hΘ'_out.symm 0) =
        ∑ j : Fin (Θc.dim (Θc.depth + 1)),
          M2 0 j * Θc.eval (fun k : Fin (Θc.dim 0) => x (Fin.cast hdc k)) j := by
      have h := hΘ'_eval (fun k : Fin (Θc.dim 0) => x (Fin.cast hdc k)) 0
      simpa using h
    have hstep2 : ∀ j : Fin (Θc.dim (Θc.depth + 1)),
        Θc.eval (fun k : Fin (Θc.dim 0) => x (Fin.cast hdc k)) j =
          PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hΘc_out j) := by
      intro j
      have h := hΘc_eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) j
      simpa using h
    have hstep3 : ∀ j : Fin (Θc.dim (Θc.depth + 1)),
        M2 0 j = Rmat 0 (Fin.cast hP_out (Fin.cast hΘc_out j)) := fun j => rfl
    have hstep : Θ'.eval (fun k => x (Fin.cast hΘ'dim0 k)) (Fin.cast hΘ'_out.symm 0) =
        ∑ j : Fin (Θc.dim (Θc.depth + 1)),
          Rmat 0 (Fin.cast hP_out (Fin.cast hΘc_out j)) *
            PiNet.eval (fun k : Fin (PiNet.dim 0) =>
              ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
              (Fin.cast hΘc_out j) := by
      rw [hstep1]
      exact Finset.sum_congr rfl (fun j _ => by rw [hstep3 j, hstep2 j])
    have hsumcast : ∀ {n m : ℕ} (h : n = m) (f : Fin m → ℝ),
        ∑ j : Fin n, f (Fin.cast h j) = ∑ i : Fin m, f i := by
      intro n m h f
      obtain rfl := h
      simp
    have hstepA : Θ'.eval (fun k => x (Fin.cast hΘ'dim0 k)) (Fin.cast hΘ'_out.symm 0) =
        ∑ cop : Fin (2 ^ d),
          Rmat 0 cop * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm cop) := by
      rw [hstep]
      have key := hsumcast (hΘc_out.trans hP_out)
        (fun cop : Fin (2 ^ d) =>
          Rmat 0 cop * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm cop))
      simpa using key
    rw [hstepA, hDeltaEq x hx]
    have hS1 : (∑ cop : Fin (2 ^ d),
          Rmat 0 cop * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm cop)) =
        ∑ q : ((k : {k : Fin d // k ≠ i0}) → Fin 2) × Fin 2,
          Rmat 0 (idx.symm q) * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm (idx.symm q)) := by
      rw [← Equiv.sum_comp idx.symm
        (fun cop : Fin (2 ^ d) =>
          Rmat 0 cop * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm cop))]
    have hS2 : (∑ q : ((k : {k : Fin d // k ≠ i0}) → Fin 2) × Fin 2,
          Rmat 0 (idx.symm q) * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm (idx.symm q))) =
        ∑ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2), ∑ sigma : Fin 2,
          Rmat 0 (idx.symm (xi, sigma)) * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm (idx.symm (xi, sigma))) := by
      rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [hS1, hS2]
    have hR : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2),
        Rmat 0 (idx.symm (xi, sigma)) =
          dStar f ℓ * (if (sigma : ℕ) = 0 then 1 else -1) := by
      intro xi sigma
      simp only [Rmat, Equiv.apply_symm_apply]
    have hRsum : (∑ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2), ∑ sigma : Fin 2,
          Rmat 0 (idx.symm (xi, sigma)) * PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm (idx.symm (xi, sigma)))) =
        ∑ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2), ∑ sigma : Fin 2,
          (dStar f ℓ * (if (sigma : ℕ) = 0 then 1 else -1)) *
            PiNet.eval (fun k : Fin (PiNet.dim 0) =>
              ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm (idx.symm (xi, sigma))) := by
      refine Finset.sum_congr rfl (fun xi _ => Finset.sum_congr rfl (fun sigma _ => ?_))
      rw [hR xi sigma]
    rw [hRsum]
    have hfincons : ∀ (hh : 2 ^ d * Θφ.dim (Θφ.depth + 1) = PiNet.dim (PiNet.depth + 1))
        (c : Fin (2 ^ d)),
        Fin.cast hh (finProdFinEquiv (c, Fin.cast hφ_out.symm 0)) = Fin.cast hP_out.symm c := by
      intro hh c
      exact Fin.ext (by simp [hφ_out])
    have hPhi : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2),
        PiNet.eval (fun k : Fin (PiNet.dim 0) =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
          (Fin.cast hP_out.symm (idx.symm (xi, sigma))) =
        φ (fun j : Fin d =>
            ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
              (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j))))) := by
      intro xi sigma
      let x' : Fin (2 ^ d * d) → ℝ := fun s =>
        ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
          (Fin.cast hcomp (Fin.cast hP_in.symm s))
      have h := hP_eval x' (idx.symm (xi, sigma)) (Fin.cast hφ_out.symm 0)
      rw [hfincons _ (idx.symm (xi, sigma))] at h
      rw [← hφ_eval (fun j : Fin d => x' (finProdFinEquiv (idx.symm (xi, sigma), j)))] at h
      simpa [x'] using h
    have hPhiSum : (∑ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2), ∑ sigma : Fin 2,
          (dStar f ℓ * (if (sigma : ℕ) = 0 then 1 else -1)) *
            PiNet.eval (fun k : Fin (PiNet.dim 0) =>
              ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp k))
            (Fin.cast hP_out.symm (idx.symm (xi, sigma)))) =
        ∑ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2), ∑ sigma : Fin 2,
          (dStar f ℓ * (if (sigma : ℕ) = 0 then 1 else -1)) *
            φ (fun j : Fin d =>
              ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
                (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j))))) := by
      refine Finset.sum_congr rfl (fun xi _ => Finset.sum_congr rfl (fun sigma _ => ?_))
      rw [hPhi xi sigma]
    rw [hPhiSum]
    let Ef : Fin (Θs.dim (Θs.depth + 1)) → ℝ :=
      Θs.eval (fun k : Fin (Θs.dim 0) => x (Fin.cast hΘs_in k))
    have hx0 : ∀ (ss : Fin (2 ^ d * d)),
        ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm ss)) =
          ∑ c : Fin (2 ^ d + 3 * d - 2),
            Nmat ss c * Ef (Fin.cast hΘs_out.symm c) := by
      intro ss
      have h := hΘsN_eval (fun k : Fin (Θs.dim 0) => x (Fin.cast hΘs_in k)) ss
      have h2 : ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm ss)) =
          ∑ j' : Fin (Θs.dim (Θs.depth + 1)),
            Nmat ss (Fin.cast hΘs_out j') * Ef j' := by
        simpa [M, Ef] using h
      rw [h2]
      exact hsumcast hΘs_out (fun c : Fin (2 ^ d + 3 * d - 2) =>
        Nmat ss c * Ef (Fin.cast hΘs_out.symm c))
    have hcol : ∀ (ss : Fin (2 ^ d * d)) (i : Fin (2 ^ d + 3 * d - 2)) (v : ℝ),
        (∀ c, Nmat ss c = (if c = i then v else 0)) →
        ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm ss)) =
          v * Ef (Fin.cast hΘs_out.symm i) := by
      intro ss i v hv
      rw [hx0 ss]
      have hz : ∀ c : Fin (2 ^ d + 3 * d - 2), Nmat ss c * Ef (Fin.cast hΘs_out.symm c) =
          (if c = i then v * Ef (Fin.cast hΘs_out.symm c) else 0) := by
        intro c
        rw [hv c]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl (fun c _ => hz c)]
      rw [Finset.sum_ite_eq']
      simp
    have hslot0 : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2),
        ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), i0)))) =
          Ef (Fin.cast hΘs_out.symm (e.symm (Sum.inl (xi, sigma)))) / dStar f ℓ := by
      intro xi sigma
      have hv : ∀ c, Nmat (finProdFinEquiv (idx.symm (xi, sigma), i0)) c =
          (if c = e.symm (Sum.inl (idx (idx.symm (xi, sigma)))) then (dStar f ℓ)⁻¹ else 0) := by
        intro c
        have hp : finProdFinEquiv.symm (finProdFinEquiv (idx.symm (xi, sigma), i0)) =
            (idx.symm (xi, sigma), i0) := Equiv.symm_apply_apply _ _
        rw [hNmat_spec (finProdFinEquiv (idx.symm (xi, sigma), i0)) c, hp]
        rw [dif_pos (show (((i0 : Fin d)) : ℕ) = 0 from rfl)]
      rw [hcol (finProdFinEquiv (idx.symm (xi, sigma), i0))
        (e.symm (Sum.inl (idx (idx.symm (xi, sigma))))) (dStar f ℓ)⁻¹ hv]
      rw [Equiv.apply_symm_apply, div_eq_inv_mul]
    have hmeshpos : ∀ k : Fin d, 0 < mesh ℓ k := by
      intro k
      unfold mesh levK
      positivity
    have hrpow : ∀ k : Fin d,
        Real.rpow (mesh ℓ k) (3 / 2) / 2 = Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k / 2 := by
      intro k
      have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
      have h1 : Real.rpow (mesh ℓ k) (1 / 2 + 1) = Real.rpow (mesh ℓ k) (1 / 2) * mesh ℓ k := by
        have h' := Real.rpow_add (hmeshpos k) (1 / 2) (1 : ℝ)
        simpa using h'
      rw [h32, h1]
    have hslotk : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2)
        (k : {k : Fin d // k ≠ i0}),
        ΘsN.eval (fun j : Fin (ΘsN.dim 0) => x (Fin.cast hdc' j))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), k.1)))) =
          Ef (Fin.cast hΘs_out.symm
              (e.symm (Sum.inr (Sum.inl (k, (idx (idx.symm (xi, sigma))).1 k))))) *
            (Real.rpow (mesh ℓ k.1) (3 / 2) / 2)⁻¹ := by
      intro xi sigma k
      have hv : ∀ c, Nmat (finProdFinEquiv (idx.symm (xi, sigma), k.1)) c =
          (if c = e.symm (Sum.inr (Sum.inl (k, (idx (idx.symm (xi, sigma))).1 k)))
            then (Real.rpow (mesh ℓ k.1) (3 / 2) / 2)⁻¹ else 0) := by
        intro c
        have hp : finProdFinEquiv.symm (finProdFinEquiv (idx.symm (xi, sigma), k.1)) =
            (idx.symm (xi, sigma), k.1) := Equiv.symm_apply_apply _ _
        have h0 : ¬ (((k.1 : Fin d)) : ℕ) = 0 := by
          intro hh
          exact k.2 (Fin.ext (by simpa using hh))
        rw [hNmat_spec (finProdFinEquiv (idx.symm (xi, sigma), k.1)) c, hp]
        rw [dif_neg h0]
      rw [hcol (finProdFinEquiv (idx.symm (xi, sigma), k.1))
        (e.symm (Sum.inr (Sum.inl (k, (idx (idx.symm (xi, sigma))).1 k))))
        ((Real.rpow (mesh ℓ k.1) (3 / 2) / 2)⁻¹) hv]
      ring
    have hKpos : ∀ k : Fin d, 1 ≤ levK ℓ k := by
      intro k
      have h : 0 < 2 ^ ℓ k := Nat.pow_pos (by norm_num : (0 : ℕ) < 2)
      unfold levK
      omega
    have hEfY : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2)
        (k : {k : Fin d // k ≠ i0}),
        Ef (Fin.cast hΘs_out.symm
            (e.symm (Sum.inr (Sum.inl (k, (idx (idx.symm (xi, sigma))).1 k))))) =
          Y (k : Fin d) (xi k) x := by
      intro xi sigma k
      have hidx : idx (idx.symm (xi, sigma)) = (xi, sigma) := Equiv.apply_symm_apply _ _
      simp only [Ef]
      rw [he_Y x hx k ((idx (idx.symm (xi, sigma))).1 k)]
      rw [hidx]
    have hslicek : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2)
        (k : {k : Fin d // k ≠ i0}),
        ΘsN.eval (fun j : Fin (ΘsN.dim 0) => x (Fin.cast hdc' j))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), k.1)))) =
          Y (k : Fin d) (xi k) x / (Real.rpow (mesh ℓ k.1) (3 / 2) / 2) := by
      intro xi sigma k
      rw [hslotk xi sigma k, hEfY xi sigma k]
      ring
    have hprodTI : ∀ (g : Fin d → ℝ),
        (∏ j ∈ Finset.univ.erase (i0 : Fin d), g j) =
          ∏ k : {k : Fin d // k ≠ i0}, g k.1 := by
      intro g
      refine Finset.prod_bij
        (fun (a : Fin d) (ha : a ∈ Finset.univ.erase i0) => ⟨a, ?_⟩) ?_ ?_ ?_ ?_
      · exact (Finset.mem_erase.mp ha).1
      · intro a ha
        exact Finset.mem_univ _
      · intro a₁ a₂ ha₁ ha₂ heq
        exact congrArg Subtype.val heq
      · intro k _
        exact ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩
      · intro a ha
        rfl
    have hsliceval : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2) (j : Fin d),
        ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j)))) =
          if h : j = i0 then Ef (Fin.cast hΘs_out.symm (e.symm (Sum.inl (xi, sigma)))) / dStar f ℓ
          else Y j (xi ⟨j, fun hh => h hh⟩) x / (Real.rpow (mesh ℓ j) (3 / 2) / 2) := by
      intro xi sigma j
      by_cases h : j = i0
      · rw [dif_pos h, h]
        exact hslot0 xi sigma
      · rw [dif_neg h]
        exact hslicek xi sigma ⟨j, h⟩
    have hprod : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2),
        (∏ j : Fin d, ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j))))) =
          Ef (Fin.cast hΘs_out.symm (e.symm (Sum.inl (xi, sigma)))) / dStar f ℓ *
            ∏ k : {k : Fin d // k ≠ i0},
              (Y (k : Fin d) (xi k) x / (Real.rpow (mesh ℓ k.1) (3 / 2) / 2)) := by
      intro xi sigma
      have hsplit : (∏ j : Fin d, ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j))))) =
          ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), i0)))) *
          ∏ j ∈ Finset.univ.erase i0, ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j)))) := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ i0)]
        rw [Finset.prod_insert (by simp)]
      rw [hsplit, hslot0 xi sigma]
      congr 1
      rw [hprodTI (fun j : Fin d => ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j)))))]
      exact Finset.prod_congr rfl (fun k _ => hslicek xi sigma k)
    have hslicefun : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2),
        (fun j : Fin d => ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
            (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j)))))
          ∈ unitCube d := by
      intro xi sigma j
      simp only [hsliceval xi sigma j]
      by_cases h : j = i0
      · rw [dif_pos h]
        rcases hPNbd x hx xi with ⟨hb1, hb2, hb3, hb4⟩
        have hE := he_evals x hx xi sigma
        by_cases hs : (sigma : ℕ) = 0
        · simp only [if_pos hs] at hE
          simp only [Ef, hE]
          exact ⟨div_nonneg hb1 (le_of_lt hA), (div_le_one hA).mpr hb2⟩
        · simp only [if_neg hs] at hE
          simp only [Ef, hE]
          exact ⟨div_nonneg hb3 (le_of_lt hA), (div_le_one hA).mpr hb4⟩
      · rw [dif_neg h]
        have hmem : j ∈ coordTail d := by
          rw [coordTail, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | hpos
          · exact absurd (Fin.ext (by simpa [i0] using h0)) h
          · exact hpos
        have hb := hy1 j hmem (xi ⟨j, h⟩) x hx
        have hB : 0 < Real.rpow (mesh ℓ j) (3 / 2) / 2 :=
          div_pos (Real.rpow_pos_of_pos (hmeshpos j) (3 / 2 : ℝ)) (by norm_num)
        exact ⟨div_nonneg hb.1 (le_of_lt hB), (div_le_one hB).mpr hb.2⟩
    have hTerm : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)) (sigma : Fin 2),
        |φ (fun j : Fin d => ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
              (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j)))))
          - Ef (Fin.cast hΘs_out.symm (e.symm (Sum.inl (xi, sigma)))) / dStar f ℓ *
            ∏ k : {k : Fin d // k ≠ i0},
              (Y (k : Fin d) (xi k) x / (Real.rpow (mesh ℓ k.1) (3 / 2) / 2))| ≤
          9 * ((2.1 : ℝ) ^ (md d) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
      intro xi sigma
      have hp := hprod xi sigma
      have h1 := hφ_err (fun j : Fin d => ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
              (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j)))))
        (hslicefun xi sigma)
      simp only [hp] at h1
      exact h1
    have hfac : ∀ (A u v : ℝ), A * u - A * v = A * (u - v) := by
      intro A u v
      ring
    have hgen : ∀ (a b X Y e : ℝ), |a - X| ≤ e → |b - Y| ≤ e → |(a - b) - (X - Y)| ≤ 2 * e := by
      intro a b X Y e h1 h2
      have h3 : |(a - X) - (b - Y)| ≤ |a - X| + |b - Y| := by
        rw [sub_eq_add_neg, ← abs_neg (b - Y)]
        exact abs_add_le _ _
      have h4 : (a - b) - (X - Y) = (a - X) - (b - Y) := by ring
      rw [h4]
      linarith
    have hSig : ∀ (xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2)),
        (∑ sigma : Fin 2, (dStar f ℓ * (if (sigma : ℕ) = 0 then 1 else -1)) *
          φ (fun j : Fin d => ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j)))))) =
          dStar f ℓ *
            (φ (fun j : Fin d => ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, (0 : Fin 2)), j)))))
              - φ (fun j : Fin d => ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k)) (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, (1 : Fin 2)), j)))))) := by
      intro xi
      rw [Fin.sum_univ_two,
        if_pos (show (((0 : Fin 2)) : ℕ) = 0 from rfl),
        if_neg (show ¬ (((1 : Fin 2)) : ℕ) = 0 from by decide)]
      ring
    have hcard : ((Finset.univ : Finset ((k : {k : Fin d // k ≠ i0}) → Fin 2)).card : ℝ) =
        (2 : ℝ) ^ (d - 1) := by
      rw [Finset.card_univ, hEta, Nat.cast_pow, Nat.cast_ofNat]
    let sl : ((k : {k : Fin d // k ≠ i0}) → Fin 2) → Fin 2 → (Fin d → ℝ) := fun xi sigma j =>
      ΘsN.eval (fun k : Fin (ΘsN.dim 0) => x (Fin.cast hdc' k))
        (Fin.cast hcomp (Fin.cast hP_in.symm (finProdFinEquiv (idx.symm (xi, sigma), j))))
    let pr : ((k : {k : Fin d // k ≠ i0}) → Fin 2) → ℝ := fun xi =>
      ∏ k : {k : Fin d // k ≠ i0},
        (Y (k : Fin d) (xi k) x / (Real.rpow (mesh ℓ k.1) (3 / 2) / 2))
    have hper : ∀ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2),
        |φ (sl xi 0) - (P x xi / dStar f ℓ) * pr xi| ≤
          9 * ((2.1 : ℝ) ^ (md d) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
      intro xi
      have h := hTerm xi (0 : Fin 2)
      have hE := he_evals x hx xi (0 : Fin 2)
      rw [if_pos (show (((0 : Fin 2)) : ℕ) = 0 from rfl)] at hE
      simp only [Ef] at h
      rw [hE] at h
      exact h
    have hper1 : ∀ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2),
        |φ (sl xi 1) - (N x xi / dStar f ℓ) * pr xi| ≤
          9 * ((2.1 : ℝ) ^ (md d) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
      intro xi
      have h := hTerm xi (1 : Fin 2)
      have hE := he_evals x hx xi (1 : Fin 2)
      rw [if_neg (show ¬ (((1 : Fin 2)) : ℕ) = 0 from by decide)] at hE
      simp only [Ef] at h
      rw [hE] at h
      exact h
    have hmain : |∑ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2),
          (dStar f ℓ * (φ (sl xi 0) - φ (sl xi 1)) -
            dStar f ℓ * ((P x xi / dStar f ℓ) * pr xi - (N x xi / dStar f ℓ) * pr xi))| ≤
        9 * (2 : ℝ) ^ d * ((2.1 : ℝ) ^ (md d) - 1) * dStar f ℓ *
          (2 : ℝ) ^ (-(2 * (D : ℤ))) := by
      refine le_trans (Finset.abs_sum_le_sum_abs
        (fun xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2) =>
          dStar f ℓ * (φ (sl xi 0) - φ (sl xi 1)) -
            dStar f ℓ * ((P x xi / dStar f ℓ) * pr xi - (N x xi / dStar f ℓ) * pr xi))
        Finset.univ) ?_
      have hstep2 : (∑ xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2),
            |dStar f ℓ * (φ (sl xi 0) - φ (sl xi 1)) -
              dStar f ℓ * ((P x xi / dStar f ℓ) * pr xi - (N x xi / dStar f ℓ) * pr xi)|) ≤
          ∑ _xi : ((k : {k : Fin d // k ≠ i0}) → Fin 2),
            dStar f ℓ * (2 * (9 * ((2.1 : ℝ) ^ (md d) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))))) := by
        refine Finset.sum_le_sum (fun xi _ => ?_)
        calc |dStar f ℓ * (φ (sl xi 0) - φ (sl xi 1)) -
              dStar f ℓ * ((P x xi / dStar f ℓ) * pr xi - (N x xi / dStar f ℓ) * pr xi)|
            = dStar f ℓ * |(φ (sl xi 0) - φ (sl xi 1)) -
                ((P x xi / dStar f ℓ) * pr xi - (N x xi / dStar f ℓ) * pr xi)| := by
              rw [← mul_sub, abs_mul, abs_of_pos hA]
          _ ≤ dStar f ℓ * (2 * (9 * ((2.1 : ℝ) ^ (md d) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))))) :=
              mul_le_mul_of_nonneg_left (hgen _ _ _ _ _ (hper xi) (hper1 xi)) (le_of_lt hA)
      refine le_trans hstep2 ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      refine le_of_eq ?_
      have hp : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
        rw [← pow_succ, Nat.sub_add_cancel hd1]
      linear_combination
        (dStar f ℓ * (9 * ((2.1 : ℝ) ^ (md d) - 1) * (2 : ℝ) ^ (-(2 * (D : ℤ))))) * hp
    simp only [hSig]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact hmain
  have hΘ'cls : InSSNNClass d (DlD d ℓ D) (Wd d)
      (Real.rpow 2 ((d : ℝ) - 1 / 2) * max 1 (2 * (2 : ℝ) ^ d) *
        Real.exp (((d : ℝ) - 1) / 2 + (3 * (d : ℝ) + 1) * ((2 : ℝ) ^ d) ^ 2 / 2) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ (md d))
      (fun x => Θ'.eval (fun k => x (Fin.cast hΘ'dim0 k)) (Fin.cast hΘ'_out.symm 0)) :=
    ⟨Θ', hΘ'd, hΘ'dim0, hΘ'_out, hΘ'w, hΘ'snpG, fun x => rfl⟩
  exact ⟨Θ', hΘ'dim0, hΘ'_out, hΘ'd, hΘ'w, hΘ'snpG, hGpos, hΘ'err, hΘ'cls⟩
  /- @proof-region region.target-node.session.c530b7a528481998 end -/

end
end Statlib.Imported

