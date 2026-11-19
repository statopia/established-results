import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_2396825819_ee738d60_97b0e6a1
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_5365807_c0e2245b_634ba3cc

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
theorem statopia_math_node_3138200936_2e5f59b2 : ∀ (d : ℕ) (hd : 2 ≤ d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s)
    (f : (Fin d → ℝ) → ℝ) (hf : InHolderBall d s f) (ℓ : Fin d → ℕ),
    (let zeta : ℝ := (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ));
      let C0 : ℝ := (2 : ℝ) ^ d;
      let i0 : Fin d := ⟨0, by omega⟩;
      let theta : Fin d → Fin d → ℝ :=
        fun r k => if k = r then 3 / 2 + zeta else 1 / 2 + zeta;
      (∀ r : Fin d,
          (∀ k : Fin d, theta r k ∈ Set.Icc (0 : ℝ) 2) ∧
          (∑ k : Fin d, theta r k) = (d : ℝ) / 2 + 1 + (d : ℝ) * zeta ∧
          (d : ℝ) / 2 + 1 + (d : ℝ) * zeta < s) ∧
      (∀ (a : (k : Fin d) → Fin (levK ℓ k)) (r : Fin d),
          |dCoeff f ℓ a| ≤
            C0 * (mesh ℓ r) ^ (3 / 2 + zeta) *
              ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 / 2 + zeta)) ∧
      (∀ r : Fin d,
          (∑ a : ((k : Fin d) → Fin (levK ℓ k)),
              (dCoeff f ℓ a) ^ (2 : ℕ) / (mesh ℓ r) ^ (2 : ℕ)) ≤
            C0 ^ (2 : ℕ) * ∏ k : Fin d, (mesh ℓ k) ^ (2 * zeta) ∧
          C0 ^ (2 : ℕ) * ∏ k : Fin d, (mesh ℓ k) ^ (2 * zeta) ≤ C0 ^ (2 : ℕ)) ∧
      dStar f ℓ ≤ C0 ∧
      (∀ r : Fin d, 0 < (r : ℕ) →
          (∏ k ∈ coordTail d, (levK ℓ k : ℝ)) * (dStar f ℓ) ^ (2 : ℕ) /
              (mesh ℓ r) ^ (2 : ℕ) ≤
            C0 ^ (2 : ℕ) * (mesh ℓ i0) ^ (1 + 2 * zeta) *
              ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) ∧
          C0 ^ (2 : ℕ) * (mesh ℓ i0) ^ (1 + 2 * zeta) *
              ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) ≤ C0 ^ (2 : ℕ))) := by
  /- @proof-region region.target-node.session.8c900355a0c81109 begin -/
  intro d hd s hs f hf ℓ
  dsimp only
  set zeta : ℝ := (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) with hzeta
  have hdR : (0 : ℝ) < (d : ℝ) := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hzeta_pos : 0 < zeta := by
    rw [hzeta]
    have hXpos : (0 : ℝ) < (s - (d : ℝ) / 2 - 1) / (d : ℝ) := div_pos (by linarith) hdR
    exact mul_pos (by norm_num) (lt_min (by norm_num) hXpos)
  have hzeta_le_quarter : zeta ≤ 1 / 4 := by
    rw [hzeta]
    have hle : min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) ≤ 1 / 2 := min_le_left _ _
    calc (1 / 2) * min (1 / 2) ((s - (d : ℝ) / 2 - 1) / (d : ℝ))
        ≤ (1 / 2) * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = 1 / 4 := by norm_num
  have hzeta_le_halfX : zeta ≤ (1 / 2) * ((s - (d : ℝ) / 2 - 1) / (d : ℝ)) := by
    rw [hzeta]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have hd_zeta_le : (d : ℝ) * zeta ≤ (s - (d : ℝ) / 2 - 1) / 2 := by
    have hh := mul_le_mul_of_nonneg_left hzeta_le_halfX (le_of_lt hdR)
    have heq : (d : ℝ) * (1 / 2 * ((s - (d : ℝ) / 2 - 1) / (d : ℝ)))
        = (s - (d : ℝ) / 2 - 1) / 2 := by
      field_simp
    linarith [hh, heq]
  have hmesh : ∀ k : Fin d, 0 < mesh ℓ k ∧ mesh ℓ k ≤ 1 := by
    intro k
    have hpos : 0 < levK ℓ k := by unfold levK; positivity
    have hKpos : (0 : ℝ) < ((levK ℓ k : ℕ) : ℝ) := by exact_mod_cast hpos
    have h1 : (1 : ℕ) ≤ levK ℓ k := by omega
    refine ⟨?_, ?_⟩
    · unfold mesh; exact inv_pos.mpr hKpos
    · unfold mesh
      rw [inv_le_one₀ hKpos]
      exact_mod_cast h1
  have hcell : ∀ (a : (k : Fin d) → Fin (levK ℓ k)) (r : Fin d),
      |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
          ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by
    intro a r
    set beta : Fin d → ℝ :=
      (fun k => if k = r then (3 : ℝ) / 2 + zeta else (1 : ℝ) / 2 + zeta) with hbeta_def
    have hnonneg : ∀ k, 0 ≤ beta k := by
      intro k
      rw [hbeta_def]
      by_cases hk : k = r
      · simp only [if_pos hk]; linarith [hzeta_pos]
      · simp only [if_neg hk]; linarith [hzeta_pos]
    have hle2 : ∀ k, beta k ≤ 2 := by
      intro k
      rw [hbeta_def]
      by_cases hk : k = r
      · simp only [if_pos hk]; linarith [hzeta_le_quarter]
      · simp only [if_neg hk]; linarith [hzeta_le_quarter]
    have hsum : (∑ k, beta k) < s := by
      have hterm : ∀ k : Fin d,
          beta k = ((1 : ℝ) / 2 + zeta) + (if k = r then 1 else 0) := by
        intro k
        rw [hbeta_def]
        by_cases hk : k = r
        · simp only [if_pos hk]; ring
        · simp only [if_neg hk]; ring
      have h1 : (∑ k : Fin d, ((1 : ℝ) / 2 + zeta)) = (d : ℝ) * (1 / 2 + zeta) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (∑ k : Fin d, (if k = r then (1 : ℝ) else 0)) = 1 := by
        have hs1 := Finset.sum_eq_single (s := Finset.univ)
          (f := fun k : Fin d => (if k = r then (1 : ℝ) else 0)) r
          (by intro b _ hb; simp [hb])
          (by intro h; exact (h (Finset.mem_univ r)).elim)
        simpa using hs1
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, h1, h2]
      have hgoal_eq : (d : ℝ) * (1 / 2 + zeta) + 1 = (d : ℝ) / 2 + 1 + (d : ℝ) * zeta := by
        ring
      rw [hgoal_eq]
      have key : (d : ℝ) / 2 + 1 + (d : ℝ) * zeta ≤ (d : ℝ) / 4 + 1 / 2 + s / 2 := by
        linarith [hd_zeta_le]
      have key2 : (d : ℝ) / 4 + 1 / 2 + s / 2 < s := by linarith [hs]
      linarith [key, key2]
    have hbound :=
      statopia_math_node_5365807_c0e2245b d (by omega) s (by linarith) f hf ℓ beta
        hnonneg hle2 hsum a
    have hgr : (mesh ℓ r) ^ (beta r) = (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) := by
      rw [hbeta_def]; simp
    have herase :
        (Finset.univ.erase r).prod (fun k => (mesh ℓ k) ^ (beta k)) =
          ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [hbeta_def]
      simp only [if_neg (Finset.mem_erase.mp hk).1]
    have hsplit : (∏ k : Fin d, (mesh ℓ k) ^ (beta k))
        = (mesh ℓ r) ^ (beta r) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (beta k) := by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ r)]
      rw [Finset.prod_insert (Finset.notMem_erase r Finset.univ)]
    have hprod : (∏ k : Fin d, (mesh ℓ k) ^ (beta k))
        = (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by
      rw [hsplit, hgr, herase]
    calc |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * (∏ k : Fin d, (mesh ℓ k) ^ (beta k)) := hbound
      _ = (2 : ℝ) ^ d * ((mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) := by rw [hprod]
      _ = (2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by rw [mul_assoc]

  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = r
      · rw [if_pos hk]; exact ⟨by linarith, by linarith⟩
      · rw [if_neg hk]; exact ⟨by linarith, by linarith⟩
    · have hterm : ∀ k : Fin d,
          (if k = r then (3 : ℝ) / 2 + zeta else (1 : ℝ) / 2 + zeta)
            = ((1 : ℝ) / 2 + zeta) + (if k = r then 1 else 0) := by
        intro k
        by_cases hk : k = r
        · simp only [if_pos hk]; ring
        · simp only [if_neg hk]; ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib]
      have h1 : (∑ k : Fin d, ((1 : ℝ) / 2 + zeta)) = (d : ℝ) * (1 / 2 + zeta) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (∑ k : Fin d, (if k = r then (1 : ℝ) else 0)) = 1 := by
        have hs1 := Finset.sum_eq_single (s := Finset.univ)
          (f := fun k : Fin d => (if k = r then (1 : ℝ) else 0)) r
          (by intro b _ hb; simp [hb])
          (by intro h; exact (h (Finset.mem_univ r)).elim)
        simpa using hs1
      rw [h1, h2]; ring
    · have key : (d : ℝ) / 2 + 1 + (d : ℝ) * zeta ≤ (d : ℝ) / 4 + 1 / 2 + s / 2 := by
        linarith [hd_zeta_le]
      have key2 : (d : ℝ) / 4 + 1 / 2 + s / 2 < s := by linarith [hs]
      linarith [key, key2]
  · intro a r
    set beta : Fin d → ℝ :=
      (fun k => if k = r then (3 : ℝ) / 2 + zeta else (1 : ℝ) / 2 + zeta) with hbeta_def
    have hnonneg : ∀ k, 0 ≤ beta k := by
      intro k
      rw [hbeta_def]
      by_cases hk : k = r
      · simp only [if_pos hk]; linarith [hzeta_pos]
      · simp only [if_neg hk]; linarith [hzeta_pos]
    have hle2 : ∀ k, beta k ≤ 2 := by
      intro k
      rw [hbeta_def]
      by_cases hk : k = r
      · simp only [if_pos hk]; linarith [hzeta_le_quarter]
      · simp only [if_neg hk]; linarith [hzeta_le_quarter]
    have hsum : (∑ k, beta k) < s := by
      have hterm : ∀ k : Fin d,
          beta k = ((1 : ℝ) / 2 + zeta) + (if k = r then 1 else 0) := by
        intro k
        rw [hbeta_def]
        by_cases hk : k = r
        · simp only [if_pos hk]; ring
        · simp only [if_neg hk]; ring
      have h1 : (∑ k : Fin d, ((1 : ℝ) / 2 + zeta)) = (d : ℝ) * (1 / 2 + zeta) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (∑ k : Fin d, (if k = r then (1 : ℝ) else 0)) = 1 := by
        have hs1 := Finset.sum_eq_single (s := Finset.univ)
          (f := fun k : Fin d => (if k = r then (1 : ℝ) else 0)) r
          (by intro b _ hb; simp [hb])
          (by intro h; exact (h (Finset.mem_univ r)).elim)
        simpa using hs1
      rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, h1, h2]
      have hgoal_eq : (d : ℝ) * (1 / 2 + zeta) + 1 = (d : ℝ) / 2 + 1 + (d : ℝ) * zeta := by
        ring
      rw [hgoal_eq]
      have key : (d : ℝ) / 2 + 1 + (d : ℝ) * zeta ≤ (d : ℝ) / 4 + 1 / 2 + s / 2 := by
        linarith [hd_zeta_le]
      have key2 : (d : ℝ) / 4 + 1 / 2 + s / 2 < s := by linarith [hs]
      linarith [key, key2]
    have hbound :=
      statopia_math_node_5365807_c0e2245b d (by omega) s (by linarith) f hf ℓ beta
        hnonneg hle2 hsum a
    have hgr : (mesh ℓ r) ^ (beta r) = (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) := by
      rw [hbeta_def]; simp
    have herase :
        (Finset.univ.erase r).prod (fun k => (mesh ℓ k) ^ (beta k)) =
          ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [hbeta_def]
      simp only [if_neg (Finset.mem_erase.mp hk).1]
    have hsplit : (∏ k : Fin d, (mesh ℓ k) ^ (beta k))
        = (mesh ℓ r) ^ (beta r) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (beta k) := by
      conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ r)]
      rw [Finset.prod_insert (Finset.notMem_erase r Finset.univ)]
    have hprod : (∏ k : Fin d, (mesh ℓ k) ^ (beta k))
        = (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by
      rw [hsplit, hgr, herase]
    calc |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * (∏ k : Fin d, (mesh ℓ k) ^ (beta k)) := hbound
      _ = (2 : ℝ) ^ d * ((mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) := by rw [hprod]
      _ = (2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by rw [mul_assoc]
  · intro r
    constructor
    · have hadd_r : (mesh ℓ r) ^ (1 + 2 * zeta) * (mesh ℓ r) ^ 2 = (mesh ℓ r) ^ (3 + 2 * zeta) := by
        have hne : (mesh ℓ r) ≠ 0 := ne_of_gt (hmesh r).1
        rw [pow_two, ← mul_assoc, ← Real.rpow_add_one hne (1 + 2 * zeta), ← Real.rpow_add_one hne ((1 + 2 * zeta) + 1), show (1 : ℝ) + 2 * zeta + 1 + 1 = 3 + 2 * zeta by ring]
      have hsq_r : ((mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta)) ^ 2 = (mesh ℓ r) ^ (3 + 2 * zeta) := by
        rw [pow_two, ← Real.rpow_add (hmesh r).1 ((3 : ℝ) / 2 + zeta) ((3 : ℝ) / 2 + zeta),
          show ((3 : ℝ) / 2 + zeta) + ((3 : ℝ) / 2 + zeta) = 3 + 2 * zeta by ring]
      have hsq_Pr :
          (∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 =
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        rw [pow_two, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro k _
        rw [← Real.rpow_add (hmesh k).1 ((1 : ℝ) / 2 + zeta) ((1 : ℝ) / 2 + zeta),
          show ((1 : ℝ) / 2 + zeta) + ((1 : ℝ) / 2 + zeta) = 1 + 2 * zeta by ring]
      have hP_split : (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) =
          (mesh ℓ r) ^ (1 + 2 * zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ r)]
        rw [Finset.prod_insert (Finset.notMem_erase r Finset.univ)]
      have hA2 : ((2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 =
          ((2 : ℝ) ^ d) ^ 2 * (mesh ℓ r) ^ (3 + 2 * zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        rw [mul_pow, mul_pow, hsq_r, hsq_Pr]
      have hP_expand : ((2 : ℝ) ^ d) ^ 2 * (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) *
            (mesh ℓ r) ^ 2 =
          ((2 : ℝ) ^ d) ^ 2 * (mesh ℓ r) ^ (3 + 2 * zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        rw [hP_split]
        rw [show ((2 : ℝ) ^ d) ^ 2 *
              ((mesh ℓ r) ^ (1 + 2 * zeta) *
                ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta)) * (mesh ℓ r) ^ 2 =
            ((2 : ℝ) ^ d) ^ 2 * ((mesh ℓ r) ^ (1 + 2 * zeta) * (mesh ℓ r) ^ 2) *
              ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) by ring]
        rw [hadd_r]
      have hA2_final : ((2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 =
          (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) *
            (mesh ℓ r) ^ 2 := by
        rw [hA2, ← hP_expand]
      have hcell_sq : ∀ a,
          |dCoeff f ℓ a| ^ 2 / (mesh ℓ r) ^ 2 ≤
            ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        intro a
        have hr2pos : (0 : ℝ) < (mesh ℓ r) ^ 2 := by rw [pow_two]; exact mul_pos (hmesh r).1 (hmesh r).1
        have hA_nn : 0 ≤ (2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) :=
          mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt (hmesh r).1) _))
            (Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hmesh k).1) _))
        have hsq1 : |dCoeff f ℓ a| ^ 2 ≤
            ((2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
              ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 := by
          have h := mul_le_mul (hcell a r) (hcell a r) (abs_nonneg (dCoeff f ℓ a)) hA_nn
          simpa only [pow_two] using h
        have hbound : |dCoeff f ℓ a| ^ 2 ≤
            (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) * (mesh ℓ r) ^ 2 :=
          hsq1.trans_eq hA2_final
        rw [div_eq_mul_inv]
        calc |dCoeff f ℓ a| ^ 2 * ((mesh ℓ r) ^ 2)⁻¹
            ≤ ((((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) *
                  (mesh ℓ r) ^ 2) * ((mesh ℓ r) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr (le_of_lt hr2pos))
          _ = ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta) := by
              rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hr2pos), mul_one]
      have hsum_le :
          (∑ a : (k : Fin d) → Fin (levK ℓ k), |dCoeff f ℓ a| ^ 2 / (mesh ℓ r) ^ 2) ≤
            ∑ a : (k : Fin d) → Fin (levK ℓ k),
              ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta) :=
        Finset.sum_le_sum (fun a _ => hcell_sq a)
      have hsum_step :
          (∑ a : (k : Fin d) → Fin (levK ℓ k),
              ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) =
            ((Fintype.card ((k : Fin d) → Fin (levK ℓ k)) : ℕ) : ℝ) *
              (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard : ((Fintype.card ((k : Fin d) → Fin (levK ℓ k)) : ℕ) : ℝ) =
          ∏ k : Fin d, (mesh ℓ k)⁻¹ := by
        rw [Fintype.card_pi]
        simp only [Fintype.card_fin]
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro k _
        unfold mesh
        rw [inv_inv]
      have hcombine :
          (∏ k : Fin d, (mesh ℓ k)⁻¹) * (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) =
            ∏ k : Fin d, (mesh ℓ k) ^ (2 * zeta) := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro k _
        have hne : (mesh ℓ k) ≠ 0 := ne_of_gt (hmesh k).1
        rw [show (1 : ℝ) + 2 * zeta = 2 * zeta + 1 by ring, Real.rpow_add_one hne (2 * zeta),
          ← mul_assoc, mul_comm ((mesh ℓ k)⁻¹) ((mesh ℓ k) ^ (2 * zeta)), mul_assoc,
          inv_mul_cancel₀ hne, mul_one]
      calc (∑ a : (k : Fin d) → Fin (levK ℓ k), (dCoeff f ℓ a) ^ 2 / (mesh ℓ r) ^ 2)
          = (∑ a : (k : Fin d) → Fin (levK ℓ k), |dCoeff f ℓ a| ^ 2 / (mesh ℓ r) ^ 2) := by
              apply Finset.sum_congr rfl
              intro a _
              rw [sq_abs (dCoeff f ℓ a)]
        _ ≤ ∑ a : (k : Fin d) → Fin (levK ℓ k),
              ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta) := hsum_le
        _ = ((Fintype.card ((k : Fin d) → Fin (levK ℓ k)) : ℕ) : ℝ) *
              (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) := hsum_step
        _ = (∏ k : Fin d, (mesh ℓ k)⁻¹) *
              (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) := by rw [hcard]
        _ = ((2 : ℝ) ^ d) ^ 2 * ((∏ k : Fin d, (mesh ℓ k)⁻¹) *
              ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) := by ring
        _ = ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (2 * zeta) := by rw [hcombine]
    · have hP_le : ∏ k : Fin d, (mesh ℓ k) ^ (2 * zeta) ≤ 1 := by
        apply Finset.prod_le_one
        · intro k _; exact Real.rpow_nonneg (le_of_lt (hmesh k).1) _
        · intro k _
          exact Real.rpow_le_one (le_of_lt (hmesh k).1) (hmesh k).2 (by linarith [hzeta_pos])
      calc ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (2 * zeta) ≤ ((2 : ℝ) ^ d) ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hP_le (by positivity)
        _ = ((2 : ℝ) ^ d) ^ 2 := by ring
  · haveI hne : Nonempty ((k : Fin d) → Fin (levK ℓ k)) :=
      ⟨fun k => ⟨0, by unfold levK; positivity⟩⟩
    let r0 : Fin d := ⟨0, by omega⟩
    unfold dStar
    apply ciSup_le
    intro a
    have hA : (mesh ℓ r0) ^ ((3 : ℝ) / 2 + zeta) ≤ 1 :=
      Real.rpow_le_one (le_of_lt (hmesh r0).1) (hmesh r0).2 (by linarith [hzeta_pos])
    have hB : ∏ k ∈ Finset.univ.erase r0, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) ≤ 1 := by
      apply Finset.prod_le_one
      · intro k _; exact Real.rpow_nonneg (le_of_lt (hmesh k).1) _
      · intro k _; exact Real.rpow_le_one (le_of_lt (hmesh k).1) (hmesh k).2 (by linarith [hzeta_pos])
    have h1 : (2 : ℝ) ^ d * (mesh ℓ r0) ^ ((3 : ℝ) / 2 + zeta) ≤ (2 : ℝ) ^ d * 1 :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h2 : (2 : ℝ) ^ d * (mesh ℓ r0) ^ ((3 : ℝ) / 2 + zeta) *
        ∏ k ∈ Finset.univ.erase r0, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) ≤ ((2 : ℝ) ^ d * 1) * 1 :=
      mul_le_mul h1 hB (Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hmesh k).1) _))
        (by positivity)
    calc |dCoeff f ℓ a| ≤ (2 : ℝ) ^ d * (mesh ℓ r0) ^ ((3 : ℝ) / 2 + zeta) *
          ∏ k ∈ Finset.univ.erase r0, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := hcell a r0
      _ ≤ (2 : ℝ) ^ d := by
          calc (2 : ℝ) ^ d * (mesh ℓ r0) ^ ((3 : ℝ) / 2 + zeta) *
                ∏ k ∈ Finset.univ.erase r0, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) ≤ ((2 : ℝ) ^ d * 1) * 1 := h2
            _ = (2 : ℝ) ^ d := by ring
  · intro r _
    constructor
    · haveI hne : Nonempty ((k : Fin d) → Fin (levK ℓ k)) :=
        ⟨fun k => ⟨0, by unfold levK; positivity⟩⟩
      have hadd_r : (mesh ℓ r) ^ (1 + 2 * zeta) * (mesh ℓ r) ^ 2 = (mesh ℓ r) ^ (3 + 2 * zeta) := by
        have hne2 : (mesh ℓ r) ≠ 0 := ne_of_gt (hmesh r).1
        rw [pow_two, ← mul_assoc, ← Real.rpow_add_one hne2 (1 + 2 * zeta), ← Real.rpow_add_one hne2 ((1 + 2 * zeta) + 1), show (1 : ℝ) + 2 * zeta + 1 + 1 = 3 + 2 * zeta by ring]
      have hsq_r : ((mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta)) ^ 2 = (mesh ℓ r) ^ (3 + 2 * zeta) := by
        rw [pow_two, ← Real.rpow_add (hmesh r).1 ((3 : ℝ) / 2 + zeta) ((3 : ℝ) / 2 + zeta),
          show ((3 : ℝ) / 2 + zeta) + ((3 : ℝ) / 2 + zeta) = 3 + 2 * zeta by ring]
      have hsq_Pr : (∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 =
          ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        rw [pow_two, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro k _
        rw [← Real.rpow_add (hmesh k).1 ((1 : ℝ) / 2 + zeta) ((1 : ℝ) / 2 + zeta),
          show ((1 : ℝ) / 2 + zeta) + ((1 : ℝ) / 2 + zeta) = 1 + 2 * zeta by ring]
      have hP_split : (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) =
          (mesh ℓ r) ^ (1 + 2 * zeta) * ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ r)]
        rw [Finset.prod_insert (Finset.notMem_erase r Finset.univ)]
      have hA2 : ((2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 =
          ((2 : ℝ) ^ d) ^ 2 * (mesh ℓ r) ^ (3 + 2 * zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        rw [mul_pow, mul_pow, hsq_r, hsq_Pr]
      have hP_expand : ((2 : ℝ) ^ d) ^ 2 * (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) *
            (mesh ℓ r) ^ 2 =
          ((2 : ℝ) ^ d) ^ 2 * (mesh ℓ r) ^ (3 + 2 * zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        rw [hP_split]
        rw [show ((2 : ℝ) ^ d) ^ 2 *
              ((mesh ℓ r) ^ (1 + 2 * zeta) *
                ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta)) * (mesh ℓ r) ^ 2 =
            ((2 : ℝ) ^ d) ^ 2 * ((mesh ℓ r) ^ (1 + 2 * zeta) * (mesh ℓ r) ^ 2) *
              ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ (1 + 2 * zeta) by ring]
        rw [hadd_r]
      have hA2_final : ((2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
            ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 =
          (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) *
            (mesh ℓ r) ^ 2 := by
        rw [hA2, ← hP_expand]
      have hdStar_le : dStar f ℓ ≤ (2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
          ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) := by
        unfold dStar
        exact ciSup_le (fun a => hcell a r)
      have hdstar_nn : 0 ≤ dStar f ℓ := by
        have hbdd : BddAbove (Set.range (fun a : (k : Fin d) → Fin (levK ℓ k) => |dCoeff f ℓ a|)) :=
          ⟨(2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
              ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta),
            by rintro x ⟨a, rfl⟩; exact hcell a r⟩
        unfold dStar
        let a0 : (k : Fin d) → Fin (levK ℓ k) := Classical.arbitrary _
        exact le_trans (abs_nonneg (dCoeff f ℓ a0)) (le_ciSup hbdd a0)
      have hr2pos : (0 : ℝ) < (mesh ℓ r) ^ 2 := by rw [pow_two]; exact mul_pos (hmesh r).1 (hmesh r).1
      have hA_nn : 0 ≤ (2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
          ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta) :=
        mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (le_of_lt (hmesh r).1) _))
          (Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hmesh k).1) _))
      have hdStar_sq : (dStar f ℓ) ^ 2 / (mesh ℓ r) ^ 2 ≤
          ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        have hsq1 : (dStar f ℓ) ^ 2 ≤
            ((2 : ℝ) ^ d * (mesh ℓ r) ^ ((3 : ℝ) / 2 + zeta) *
              ∏ k ∈ Finset.univ.erase r, (mesh ℓ k) ^ ((1 : ℝ) / 2 + zeta)) ^ 2 := by
          have h := mul_le_mul hdStar_le hdStar_le hdstar_nn hA_nn
          simpa only [pow_two] using h
        have hbound : (dStar f ℓ) ^ 2 ≤
            (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) * (mesh ℓ r) ^ 2 :=
          hsq1.trans_eq hA2_final
        rw [div_eq_mul_inv]
        calc (dStar f ℓ) ^ 2 * ((mesh ℓ r) ^ 2)⁻¹
            ≤ ((((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) *
                  (mesh ℓ r) ^ 2) * ((mesh ℓ r) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr (le_of_lt hr2pos))
          _ = ((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta) := by
              rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hr2pos), mul_one]
      have hcoord : coordTail d = Finset.univ.erase (⟨0, by omega⟩ : Fin d) := by
        ext k
        rw [Finset.mem_erase]
        simp only [coordTail, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro hk
          refine ⟨?_, trivial⟩
          intro h
          have hk0 : (k : ℕ) = 0 := by simp [h]
          omega
        · rintro ⟨hk, _⟩
          have h0 : (k : ℕ) ≠ 0 := by
            intro h
            exact hk (Fin.ext (by simpa using h))
          omega
      have hN_eq : ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) = ∏ k ∈ coordTail d, (mesh ℓ k)⁻¹ := by
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro k _
        unfold mesh
        rw [inv_inv]
      have hN_nonneg : 0 ≤ ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) := by positivity
      have hP_split_io : (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) =
          (mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) *
            ∏ k ∈ coordTail d, (mesh ℓ k) ^ (1 + 2 * zeta) := by
        rw [hcoord]
        conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
        rw [Finset.prod_insert (Finset.notMem_erase (⟨0, by omega⟩ : Fin d) Finset.univ)]
      have hper : ∏ k ∈ coordTail d, ((mesh ℓ k)⁻¹ * (mesh ℓ k) ^ (1 + 2 * zeta)) =
          ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) := by
        apply Finset.prod_congr rfl
        intro k _
        have hne2 : (mesh ℓ k) ≠ 0 := ne_of_gt (hmesh k).1
        rw [show (1 : ℝ) + 2 * zeta = 2 * zeta + 1 by ring, Real.rpow_add_one hne2 (2 * zeta),
          ← mul_assoc, mul_comm ((mesh ℓ k)⁻¹) ((mesh ℓ k) ^ (2 * zeta)), mul_assoc,
          inv_mul_cancel₀ hne2, mul_one]
      have hNP : ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) *
            (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) =
          (mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) *
            ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) := by
        rw [hN_eq, hP_split_io]
        rw [show (∏ k ∈ coordTail d, (mesh ℓ k)⁻¹) *
              ((mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) *
                ∏ k ∈ coordTail d, (mesh ℓ k) ^ (1 + 2 * zeta)) =
            (mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) *
              ((∏ k ∈ coordTail d, (mesh ℓ k)⁻¹) *
                ∏ k ∈ coordTail d, (mesh ℓ k) ^ (1 + 2 * zeta)) by ring]
        rw [← Finset.prod_mul_distrib, hper]
      calc (∏ k ∈ coordTail d, (levK ℓ k : ℝ)) * (dStar f ℓ) ^ 2 / (mesh ℓ r) ^ 2
          = ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) * (dStar f ℓ) ^ 2 / (mesh ℓ r) ^ 2 := by
              rw [← Nat.cast_prod]
        _ = ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) *
              ((dStar f ℓ) ^ 2 / (mesh ℓ r) ^ 2) := by rw [mul_div_assoc]
        _ ≤ ((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) *
              (((2 : ℝ) ^ d) ^ 2 * ∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta)) :=
              mul_le_mul_of_nonneg_left hdStar_sq hN_nonneg
        _ = ((2 : ℝ) ^ d) ^ 2 *
              (((∏ k ∈ coordTail d, levK ℓ k : ℕ) : ℝ) *
                (∏ k : Fin d, (mesh ℓ k) ^ (1 + 2 * zeta))) := by ring
        _ = ((2 : ℝ) ^ d) ^ 2 * ((mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) *
              ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta)) := by rw [hNP]
        _ = ((2 : ℝ) ^ d) ^ 2 * (mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) *
              ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) := by ring
    · have hAi : (mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) ≤ 1 :=
        Real.rpow_le_one (le_of_lt (hmesh (⟨0, by omega⟩ : Fin d)).1)
          (hmesh (⟨0, by omega⟩ : Fin d)).2 (by linarith [hzeta_pos])
      have hQ : ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) ≤ 1 := by
        apply Finset.prod_le_one
        · intro k _; exact Real.rpow_nonneg (le_of_lt (hmesh k).1) _
        · intro k _
          exact Real.rpow_le_one (le_of_lt (hmesh k).1) (hmesh k).2 (by linarith [hzeta_pos])
      have hQ_nn : 0 ≤ ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) :=
        Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hmesh k).1) _)
      calc ((2 : ℝ) ^ d) ^ 2 * (mesh ℓ ⟨0, by omega⟩) ^ (1 + 2 * zeta) *
            ∏ k ∈ coordTail d, (mesh ℓ k) ^ (2 * zeta) ≤ ((2 : ℝ) ^ d) ^ 2 * 1 * 1 := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left hAi (by positivity)
            · exact hQ
            · exact hQ_nn
            · positivity
        _ = ((2 : ℝ) ^ d) ^ 2 := by ring
  /- @proof-region region.target-node.session.8c900355a0c81109 end -/

end
end Statlib.Imported

