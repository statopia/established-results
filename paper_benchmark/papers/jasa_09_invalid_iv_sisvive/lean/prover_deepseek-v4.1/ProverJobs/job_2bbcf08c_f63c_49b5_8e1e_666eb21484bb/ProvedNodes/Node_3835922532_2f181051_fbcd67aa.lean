import Lean
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Vocabulary
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.Base
import ProverJobs.job_2bbcf08c_f63c_49b5_8e1e_666eb21484bb.ExternalNodes.Node_4e38c0b212aeaf238af1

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
theorem sparse_polytope_nuisance_estimate_2f181051 : ∀ (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (B : Matrix (Fin n) (Fin L) ℝ)
    (s : ℕ) (hs_pos : 1 ≤ s) (hs_le : s ≤ L)
    (h hPlus hMinus : Fin L → ℝ)
    (h_decomp : h = hPlus + hMinus)
    (h_top : ∃ S : Finset (Fin L),
      S.card = s ∧
      (∀ j, j ∈ S → hPlus j = h j ∧ hMinus j = 0) ∧
      (∀ j, j ∉ S → hPlus j = 0 ∧ hMinus j = h j) ∧
      (∀ j, j ∈ S → ∀ k, k ∉ S → |h k| ≤ |h j|))
    (h_cone : Statlib.HighDim.Vocabulary.l1Norm hMinus ≤
      2 * Statlib.HighDim.Vocabulary.l1Norm hPlus),
    Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec h)) ≤
      Real.sqrt (5 * ripUpper B (2 * s)) *
        Real.sqrt (Statlib.HighDim.Vocabulary.l2NormSq hPlus) := by
  /- @proof-region region.target-node.session.8084309937823d8d begin -/
  intro n L hn hL B s hs_pos hs_le h hPlus hMinus h_decomp h_top h_cone
  rcases h_top with ⟨S, hScard, hPlus_on, hPlus_off, hTopOrder⟩
  have l2NormSq_nonneg : ∀ {m : ℕ} (v : Fin m → ℝ),
      0 ≤ Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro m v
    rw [Statlib.HighDim.Vocabulary.l2NormSq]
    exact Finset.sum_nonneg (fun j _ => sq_nonneg (v j))
  have l2NormSq_pos : ∀ {m : ℕ} (v : Fin m → ℝ), v ≠ 0 →
      0 < Statlib.HighDim.Vocabulary.l2NormSq v := by
    intro m v hv
    rw [Statlib.HighDim.Vocabulary.l2NormSq]
    apply Finset.sum_pos'
    · intro j _
      exact sq_nonneg (v j)
    · have hex : ∃ j : Fin m, v j ≠ 0 := by
        by_contra h
        push_neg at h
        exact hv (funext h)
      rcases hex with ⟨j, hj⟩
      exact ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hj⟩
  let C : ℝ := ∑ i : Fin n, ∑ j : Fin L, B i j ^ 2
  have hBdd : BddAbove (ripSet B (2 * s)) := by
    refine ⟨C, ?_⟩
    intro r hr
    simp only [ripSet, Set.mem_setOf_eq] at hr
    rcases hr with ⟨a, ha, hsupp, rfl⟩
    have hden : 0 < Statlib.HighDim.Vocabulary.l2NormSq a :=
      l2NormSq_pos a ha
    have hCauchy : ∀ k : Fin n,
        (∑ j : Fin L, B k j * a j) ^ 2 ≤
          (∑ j : Fin L, B k j ^ 2) * Statlib.HighDim.Vocabulary.l2NormSq a := by
      intro k
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin L => B k j) (fun j : Fin L => a j)
      simpa [Statlib.HighDim.Vocabulary.l2NormSq] using hcs
    have hmat : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec a) ≤
        C * Statlib.HighDim.Vocabulary.l2NormSq a := by
      rw [Statlib.HighDim.CovarianceMatrix.matrix_mulVec_l2NormSq_eq_sum_row_dot_sq]
      calc
        (∑ k : Fin n, (∑ j : Fin L, B k j * a j) ^ 2)
            ≤ ∑ k : Fin n,
              (∑ j : Fin L, B k j ^ 2) * Statlib.HighDim.Vocabulary.l2NormSq a :=
                Finset.sum_le_sum (fun k _ => hCauchy k)
        _ = C * Statlib.HighDim.Vocabulary.l2NormSq a := by
              rw [Finset.sum_mul]
    exact (div_le_iff₀ hden).mpr hmat
  have hRip : ∀ w : Fin L → ℝ, w ≠ 0 → supportCard w ≤ 2 * s →
      Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec w) ≤
        ripUpper B (2 * s) * Statlib.HighDim.Vocabulary.l2NormSq w := by
    intro w hw hsupp
    have hmem : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec w) /
        Statlib.HighDim.Vocabulary.l2NormSq w ∈ ripSet B (2 * s) :=
      ⟨w, hw, hsupp, rfl⟩
    have hle := ConditionallyCompleteLattice.le_csSup (ripSet B (2 * s))
      (Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec w) /
        Statlib.HighDim.Vocabulary.l2NormSq w) hBdd hmem
    have hle' : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec w) /
        Statlib.HighDim.Vocabulary.l2NormSq w ≤ ripUpper B (2 * s) := by
      simpa [ripUpper] using hle
    exact (div_le_iff₀ (l2NormSq_pos w hw)).mp hle'
  have hRipNonneg : 0 ≤ ripUpper B (2 * s) := by
    let j0 : Fin L := ⟨0, hL⟩
    let a : Fin L → ℝ := fun j => if j = j0 then 1 else 0
    have ha : a ≠ 0 := by
      intro h
      have h1 := congrFun h j0
      simp [a] at h1
    have hsub : Finset.univ.filter (fun j : Fin L => a j ≠ 0) ⊆ {j0} := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj_eq : j = j0 := by
        by_contra hne
        exact hj (by simp [a, hne])
      simpa using hj_eq
    have hsupp1 : supportCard a ≤ 1 := by
      rw [supportCard]
      calc
        (Finset.univ.filter (fun j : Fin L => a j ≠ 0)).card
            ≤ ({j0} : Finset (Fin L)).card := Finset.card_le_card hsub
        _ = 1 := by simp
    have hsupp : supportCard a ≤ 2 * s := by
      have h2s : 1 ≤ 2 * s := by omega
      exact le_trans hsupp1 h2s
    have hmem : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec a) /
        Statlib.HighDim.Vocabulary.l2NormSq a ∈ ripSet B (2 * s) :=
      ⟨a, ha, hsupp, rfl⟩
    have hle := ConditionallyCompleteLattice.le_csSup (ripSet B (2 * s))
      (Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec a) /
        Statlib.HighDim.Vocabulary.l2NormSq a) hBdd hmem
    have hratio_nonneg : 0 ≤ Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec a) /
        Statlib.HighDim.Vocabulary.l2NormSq a :=
      div_nonneg (l2NormSq_nonneg (B.mulVec a)) (le_of_lt (l2NormSq_pos a ha))
    have hle' : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec a) /
        Statlib.HighDim.Vocabulary.l2NormSq a ≤ ripUpper B (2 * s) := by
      simpa [ripUpper] using hle
    linarith
  by_cases hMinus_zero : hMinus = 0
  · have h_eq : h = hPlus := by
      rw [h_decomp, hMinus_zero]
      simp
    have hSuppPlus : supportCard hPlus ≤ s := by
      rw [supportCard]
      calc
        (Finset.univ.filter (fun j : Fin L => hPlus j ≠ 0)).card
            ≤ S.card := by
              apply Finset.card_le_card
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              by_contra hjS
              exact hj (hPlus_off j hjS).1
        _ = s := hScard
    have hSuppPlus2 : supportCard hPlus ≤ 2 * s := by
      exact le_trans hSuppPlus (by omega)
    have hl2 : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec h) ≤
        5 * ripUpper B (2 * s) * Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
      by_cases hPlus_zero : hPlus = 0
      · have hBh : B.mulVec h = 0 := by
          rw [h_eq, hPlus_zero]
          simp
        rw [hBh, hPlus_zero]
        simp [Statlib.HighDim.Vocabulary.l2NormSq]
      · have hleRip := hRip hPlus hPlus_zero hSuppPlus2
        have hleRip' : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec h) ≤
            ripUpper B (2 * s) * Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
          simpa [h_eq] using hleRip
        have hδle : ripUpper B (2 * s) ≤ 5 * ripUpper B (2 * s) := by
          linarith
        have hmul : ripUpper B (2 * s) * Statlib.HighDim.Vocabulary.l2NormSq hPlus ≤
            5 * ripUpper B (2 * s) * Statlib.HighDim.Vocabulary.l2NormSq hPlus :=
          mul_le_mul_of_nonneg_right hδle (l2NormSq_nonneg hPlus)
        exact le_trans hleRip' hmul
    have h5δ : 0 ≤ 5 * ripUpper B (2 * s) := by linarith
    have hsqrt := Real.sqrt_le_sqrt hl2
    simpa [Real.sqrt_mul h5δ] using hsqrt
  · let alpha : ℝ := max ‖hMinus‖
      (Statlib.HighDim.Vocabulary.l1Norm hMinus / (s : ℝ))
    have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    have hAlphaPos : 0 < alpha := by
      exact lt_of_lt_of_le (norm_pos_iff.mpr hMinus_zero) (le_max_left _ _)
    have hAlphaNorm : ‖hMinus‖ ≤ alpha := le_max_left _ _
    have hAlphaL1 : Statlib.HighDim.Vocabulary.l1Norm hMinus ≤ (s : ℝ) * alpha := by
      have hdiv : Statlib.HighDim.Vocabulary.l1Norm hMinus / (s : ℝ) ≤ alpha :=
        le_max_right _ _
      simpa [mul_comm] using (div_le_iff₀ hsR).mp hdiv
    have hExt := ext_cai_t_t_and_zhang_a_2014_sparse_representation_4e38c0b2
      L alpha hAlphaPos s hs_pos hMinus
      ⟨hAlphaNorm, by simpa [Statlib.HighDim.Vocabulary.l1Norm] using hAlphaL1⟩
    rcases hExt.1 with ⟨N, c, u, hNpos, hcnonneg, hsumc, huProps, huRep⟩
    have l1Norm_nonneg : ∀ {m : ℕ} (v : Fin m → ℝ),
        0 ≤ Statlib.HighDim.Vocabulary.l1Norm v := by
      intro m v
      rw [Statlib.HighDim.Vocabulary.l1Norm]
      exact Finset.sum_nonneg (fun j _ => abs_nonneg (v j))
    have h_l1_plus_S : Statlib.HighDim.Vocabulary.l1Norm hPlus =
        ∑ k ∈ S, |h k| := by
      rw [Statlib.HighDim.Vocabulary.l1Norm]
      calc
        (∑ j : Fin L, |hPlus j|) = ∑ k ∈ S, |hPlus k| := by
          symm
          apply Finset.sum_subset (Finset.subset_univ S)
          intro j _ hjS
          simp [(hPlus_off j hjS).1]
        _ = ∑ k ∈ S, |h k| := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [(hPlus_on k hk).1]
    have h_coord_minus : ∀ j : Fin L, |hMinus j| ≤
        Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ) := by
      intro j
      by_cases hjS : j ∈ S
      · have hj0 : hMinus j = 0 := (hPlus_on j hjS).2
        rw [hj0, abs_zero]
        exact div_nonneg (l1Norm_nonneg hPlus) (le_of_lt hsR)
      · have hjminus : hMinus j = h j := (hPlus_off j hjS).2
        rw [hjminus]
        have hsum_le : ∑ k ∈ S, |h j| ≤ ∑ k ∈ S, |h k| := by
          apply Finset.sum_le_sum
          intro k hk
          exact hTopOrder k hk j hjS
        have hs_abs_le : (s : ℝ) * |h j| ≤ ∑ k ∈ S, |h k| := by
          calc
            (s : ℝ) * |h j| = ∑ _k ∈ S, |h j| := by
              rw [Finset.sum_const, hScard, nsmul_eq_mul]
            _ ≤ ∑ k ∈ S, |h k| := hsum_le
        have hle_div : |h j| ≤ (∑ k ∈ S, |h k|) / (s : ℝ) := by
          exact (le_div_iff₀ hsR).mpr (by simpa [mul_comm] using hs_abs_le)
        simpa [h_l1_plus_S] using hle_div
    have hNormMinus : ‖hMinus‖ ≤
        Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg
        (div_nonneg (l1Norm_nonneg hPlus) (le_of_lt hsR))]
      intro j
      simpa [Real.norm_eq_abs] using h_coord_minus j
    have hAlphaBound : alpha ≤
        2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ) := by
      apply max_le
      · calc
          ‖hMinus‖ ≤ Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ) :=
            hNormMinus
          _ ≤ 2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ) :=
            div_le_div_of_nonneg_right
              (by linarith [l1Norm_nonneg hPlus]) (le_of_lt hsR)
      · exact div_le_div_of_nonneg_right h_cone (le_of_lt hsR)
    have l2_le_norm_l1 : ∀ {m : ℕ} (v : Fin m → ℝ),
        Statlib.HighDim.Vocabulary.l2NormSq v ≤
          ‖v‖ * Statlib.HighDim.Vocabulary.l1Norm v := by
      intro m v
      rw [Statlib.HighDim.Vocabulary.l2NormSq,
        Statlib.HighDim.Vocabulary.l1Norm]
      calc
        ∑ j : Fin m, v j ^ 2 = ∑ j : Fin m, |v j| * |v j| := by
          apply Finset.sum_congr rfl
          intro j _
          rw [sq, abs_mul_abs_self]
        _ ≤ ∑ j : Fin m, ‖v‖ * |v j| := by
          apply Finset.sum_le_sum
          intro j _
          have hcoord : |v j| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
          exact mul_le_mul_of_nonneg_right hcoord (abs_nonneg (v j))
        _ = ‖v‖ * ∑ j : Fin m, |v j| := by
          rw [Finset.mul_sum]
    have hl1Plus_sq : (Statlib.HighDim.Vocabulary.l1Norm hPlus) ^ 2 ≤
        (s : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
      have hsum_abs : (∑ k ∈ S, |hPlus k|) =
          Statlib.HighDim.Vocabulary.l1Norm hPlus := by
        rw [h_l1_plus_S]
        apply Finset.sum_congr rfl
        intro k hk
        rw [(hPlus_on k hk).1]
      have hsq := sq_sum_le_card_mul_sum_sq (s := S)
        (f := fun k => |hPlus k|)
      have hcard : (S.card : ℝ) = (s : ℝ) := by exact_mod_cast hScard
      have hsum_sq_eq : (∑ k ∈ S, |hPlus k| ^ 2) =
          ∑ k ∈ S, hPlus k ^ 2 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [sq_abs]
      have hS_le : (∑ k ∈ S, hPlus k ^ 2) ≤
          Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
        simpa [Statlib.HighDim.Vocabulary.l2NormSq] using
          Statlib.HighDim.Vocabulary.support_l2_le_l2NormSq hPlus S
      calc
        (Statlib.HighDim.Vocabulary.l1Norm hPlus) ^ 2 =
            (∑ k ∈ S, |hPlus k|) ^ 2 := by rw [hsum_abs]
        _ ≤ (S.card : ℝ) * ∑ k ∈ S, |hPlus k| ^ 2 := hsq
        _ = (s : ℝ) * ∑ k ∈ S, hPlus k ^ 2 := by
          rw [hcard, hsum_sq_eq]
        _ ≤ (s : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq hPlus :=
          mul_le_mul_of_nonneg_left hS_le (Nat.cast_nonneg s)
    have hA_nonneg : 0 ≤ 2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ) :=
      div_nonneg (by linarith [l1Norm_nonneg hPlus]) (le_of_lt hsR)
    have hu_l2 : ∀ i : Fin N,
        Statlib.HighDim.Vocabulary.l2NormSq (u i) ≤
          4 * Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
      intro i
      have hsum_i := (huProps i).2.2.1
      have hnorm_i := (huProps i).2.2.2
      have hnorm_bound : ‖u i‖ ≤
          2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ) :=
        le_trans hnorm_i hAlphaBound
      have hl1_eq : Statlib.HighDim.Vocabulary.l1Norm (u i) =
          Statlib.HighDim.Vocabulary.l1Norm hMinus := by
        rw [Statlib.HighDim.Vocabulary.l1Norm,
          Statlib.HighDim.Vocabulary.l1Norm]
        exact hsum_i
      have hl1_bound : Statlib.HighDim.Vocabulary.l1Norm (u i) ≤
          2 * Statlib.HighDim.Vocabulary.l1Norm hPlus := by
        rw [hl1_eq]
        exact h_cone
      have hraw : Statlib.HighDim.Vocabulary.l2NormSq (u i) ≤
          (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ)) *
            (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus) := by
        calc
          Statlib.HighDim.Vocabulary.l2NormSq (u i) ≤
              ‖u i‖ * Statlib.HighDim.Vocabulary.l1Norm (u i) :=
            l2_le_norm_l1 (u i)
          _ ≤ (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ)) *
              Statlib.HighDim.Vocabulary.l1Norm (u i) :=
            mul_le_mul_of_nonneg_right hnorm_bound (l1Norm_nonneg (u i))
          _ ≤ (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ)) *
              (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus) :=
            mul_le_mul_of_nonneg_left hl1_bound hA_nonneg
      have hraw_eq : (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ)) *
          (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus) =
          4 * ((Statlib.HighDim.Vocabulary.l1Norm hPlus) ^ 2) / (s : ℝ) := by
        ring
      have hdiv_bound : 4 * ((Statlib.HighDim.Vocabulary.l1Norm hPlus) ^ 2) /
          (s : ℝ) ≤ 4 * Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
        rw [div_le_iff₀ hsR]
        calc
          4 * ((Statlib.HighDim.Vocabulary.l1Norm hPlus) ^ 2)
              ≤ 4 * ((s : ℝ) * Statlib.HighDim.Vocabulary.l2NormSq hPlus) :=
                mul_le_mul_of_nonneg_left hl1Plus_sq (by norm_num)
          _ = (4 * Statlib.HighDim.Vocabulary.l2NormSq hPlus) * (s : ℝ) := by
                ring
      calc
        Statlib.HighDim.Vocabulary.l2NormSq (u i) ≤
            (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus / (s : ℝ)) *
              (2 * Statlib.HighDim.Vocabulary.l1Norm hPlus) := hraw
        _ = 4 * ((Statlib.HighDim.Vocabulary.l1Norm hPlus) ^ 2) / (s : ℝ) :=
            hraw_eq
        _ ≤ 4 * Statlib.HighDim.Vocabulary.l2NormSq hPlus := hdiv_bound
    have hW_l2 : ∀ i : Fin N,
        Statlib.HighDim.Vocabulary.l2NormSq (hPlus + u i) ≤
          5 * Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
      intro i
      have hsep : Statlib.HighDim.Vocabulary.l2NormSq (hPlus + u i) =
          Statlib.HighDim.Vocabulary.l2NormSq hPlus +
            Statlib.HighDim.Vocabulary.l2NormSq (u i) := by
        rw [Statlib.HighDim.Vocabulary.l2NormSq,
          Statlib.HighDim.Vocabulary.l2NormSq,
          Statlib.HighDim.Vocabulary.l2NormSq,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        have hcross : hPlus j * u i j = 0 := by
          by_cases hjS : j ∈ S
          · have hu0 : u i j = 0 := by
              by_contra hu_ne
              exact (huProps i).2.1 j hu_ne (hPlus_on j hjS).2
            simp [hu0]
          · have hp0 : hPlus j = 0 := (hPlus_off j hjS).1
            simp [hp0]
        calc
          (hPlus j + u i j) ^ 2 =
              hPlus j ^ 2 + (u i j) ^ 2 + 2 * (hPlus j * u i j) := by
            ring
          _ = hPlus j ^ 2 + (u i j) ^ 2 := by
            rw [hcross]
            ring
      rw [hsep]
      linarith [hu_l2 i]
    have hW_supp : ∀ i : Fin N, supportCard (hPlus + u i) ≤ 2 * s := by
      intro i
      let U := Finset.univ.filter (fun j : Fin L => u i j ≠ 0)
      have hUcard : U.card ≤ s := by
        simpa [U, supportCard] using (huProps i).1
      have hsub : Finset.univ.filter
          (fun j : Fin L => (hPlus + u i) j ≠ 0) ⊆ S ∪ U := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_union]
        by_cases hjS : j ∈ S
        · exact Or.inl hjS
        · right
          have hmemU : j ∈ U := by
            simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
            intro huj
            have hp0 : hPlus j = 0 := (hPlus_off j hjS).1
            exact hj (by simp [hp0, huj])
          exact hmemU
      rw [supportCard]
      calc
        (Finset.univ.filter
            (fun j : Fin L => (hPlus + u i) j ≠ 0)).card
            ≤ (S ∪ U).card := Finset.card_le_card hsub
        _ ≤ S.card + U.card := Finset.card_union_le S U
        _ ≤ s + s := add_le_add (le_of_eq hScard) hUcard
        _ = 2 * s := by omega
    have hK_nonneg : 0 ≤ 5 * ripUpper B (2 * s) *
        Statlib.HighDim.Vocabulary.l2NormSq hPlus :=
      mul_nonneg (by linarith) (l2NormSq_nonneg hPlus)
    have hBw : ∀ i : Fin N,
        Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec (hPlus + u i)) ≤
          5 * ripUpper B (2 * s) *
            Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
      intro i
      by_cases hw : hPlus + u i = 0
      · rw [hw]
        have hzero : Statlib.HighDim.Vocabulary.l2NormSq
            (B.mulVec (0 : Fin L → ℝ)) = 0 := by
          simp [Statlib.HighDim.Vocabulary.l2NormSq]
        rw [hzero]
        exact hK_nonneg
      · have hleRip := hRip (hPlus + u i) hw (hW_supp i)
        calc
          Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec (hPlus + u i)) ≤
              ripUpper B (2 * s) *
                Statlib.HighDim.Vocabulary.l2NormSq (hPlus + u i) := hleRip
          _ ≤ ripUpper B (2 * s) *
                (5 * Statlib.HighDim.Vocabulary.l2NormSq hPlus) :=
              mul_le_mul_of_nonneg_left (hW_l2 i) hRipNonneg
          _ = 5 * ripUpper B (2 * s) *
                Statlib.HighDim.Vocabulary.l2NormSq hPlus := by ring
    have hRepComb : h =
        ∑ i : Fin N, c i • (hPlus + u i) := by
      have hsum_smul : (∑ i : Fin N, c i) • hPlus =
          ∑ i : Fin N, c i • hPlus := by
        simpa using (Finset.sum_smul (s := Finset.univ)
          (f := c) (x := hPlus))
      have hPlus_eq : hPlus = ∑ i : Fin N, c i • hPlus := by
        rw [← hsum_smul, hsumc, one_smul]
      calc
        h = hPlus + hMinus := h_decomp
        _ = hPlus + ∑ i : Fin N, c i • u i := by rw [huRep]
        _ = (∑ i : Fin N, c i • hPlus) +
              ∑ i : Fin N, c i • u i := by
              conv_lhs => rw [hPlus_eq]
        _ = ∑ i : Fin N, (c i • hPlus + c i • u i) := by
              rw [← Finset.sum_add_distrib]
        _ = ∑ i : Fin N, c i • (hPlus + u i) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [smul_add]
    have hBhSum : B.mulVec h =
        ∑ i : Fin N, c i • B.mulVec (hPlus + u i) := by
      rw [hRepComb]
      calc
        B.mulVec (∑ i : Fin N, c i • (hPlus + u i)) =
            ∑ i : Fin N, B.mulVec (c i • (hPlus + u i)) := by
              simpa using Matrix.mulVec_sum B Finset.univ
                (fun i : Fin N => c i • (hPlus + u i))
        _ = ∑ i : Fin N, c i • B.mulVec (hPlus + u i) := by
              apply Finset.sum_congr rfl
              intro i _
              exact Matrix.mulVec_smul B (c i) (hPlus + u i)
    have hWeightedCauchy : ∀ y : Fin N → ℝ,
        (∑ i : Fin N, c i * y i) ^ 2 ≤
          ∑ i : Fin N, c i * (y i) ^ 2 := by
      intro y
      let r : Fin N → ℝ := fun i => Real.sqrt (c i)
      have hr2 : ∀ i : Fin N, r i ^ 2 = c i := by
        intro i
        exact Real.sq_sqrt (hcnonneg i)
      have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin N => r i) (fun i : Fin N => r i * y i)
      have hleft : (∑ i ∈ Finset.univ, r i * (r i * y i)) =
          ∑ i : Fin N, c i * y i := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          r i * (r i * y i) = (r i ^ 2) * y i := by ring
          _ = c i * y i := by rw [hr2 i]
      have hf2 : (∑ i ∈ Finset.univ, r i ^ 2) = 1 := by
        calc
          (∑ i ∈ Finset.univ, r i ^ 2) = ∑ i : Fin N, c i := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hr2 i]
          _ = 1 := hsumc
      have hg2 : (∑ i ∈ Finset.univ, (r i * y i) ^ 2) =
          ∑ i : Fin N, c i * (y i) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (r i * y i) ^ 2 = (r i ^ 2) * (y i ^ 2) := by ring
          _ = c i * (y i ^ 2) := by rw [hr2 i]
      rw [hleft, hf2, hg2] at hcauchy
      simpa using hcauchy
    have hl2Conv :
        Statlib.HighDim.Vocabulary.l2NormSq
            (∑ i : Fin N, c i • B.mulVec (hPlus + u i)) ≤
          ∑ i : Fin N, c i *
            Statlib.HighDim.Vocabulary.l2NormSq
              (B.mulVec (hPlus + u i)) := by
      rw [Statlib.HighDim.Vocabulary.l2NormSq]
      calc
        (∑ k : Fin n,
            ((∑ i : Fin N, c i • B.mulVec (hPlus + u i)) k) ^ 2)
            = ∑ k : Fin n,
              (∑ i : Fin N,
                c i * (B.mulVec (hPlus + u i)) k) ^ 2 := by
              apply Finset.sum_congr rfl
              intro k _
              congr 1
              rw [Finset.sum_apply]
              apply Finset.sum_congr rfl
              intro i _
              simp
        _ ≤ ∑ k : Fin n,
              ∑ i : Fin N,
                c i * ((B.mulVec (hPlus + u i)) k) ^ 2 := by
              apply Finset.sum_le_sum
              intro k _
              exact hWeightedCauchy
                (fun i : Fin N => (B.mulVec (hPlus + u i)) k)
        _ = ∑ i : Fin N, c i *
              Statlib.HighDim.Vocabulary.l2NormSq
                (B.mulVec (hPlus + u i)) := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro i _
              rw [Statlib.HighDim.Vocabulary.l2NormSq, Finset.mul_sum]
    have hweighted_bound :
        (∑ i : Fin N, c i *
            Statlib.HighDim.Vocabulary.l2NormSq
              (B.mulVec (hPlus + u i))) ≤
          5 * ripUpper B (2 * s) *
            Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
      calc
        (∑ i : Fin N, c i *
            Statlib.HighDim.Vocabulary.l2NormSq
              (B.mulVec (hPlus + u i)))
            ≤ ∑ i : Fin N, c i *
              (5 * ripUpper B (2 * s) *
                Statlib.HighDim.Vocabulary.l2NormSq hPlus) := by
              apply Finset.sum_le_sum
              intro i _
              exact mul_le_mul_of_nonneg_left (hBw i) (hcnonneg i)
        _ = (∑ i : Fin N, c i) *
              (5 * ripUpper B (2 * s) *
                Statlib.HighDim.Vocabulary.l2NormSq hPlus) := by
              rw [Finset.sum_mul]
        _ = 5 * ripUpper B (2 * s) *
              Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
              rw [hsumc, one_mul]
    have hl2final : Statlib.HighDim.Vocabulary.l2NormSq (B.mulVec h) ≤
        5 * ripUpper B (2 * s) *
          Statlib.HighDim.Vocabulary.l2NormSq hPlus := by
      rw [hBhSum]
      exact le_trans hl2Conv hweighted_bound
    have h5δ : 0 ≤ 5 * ripUpper B (2 * s) := by
      linarith [hRipNonneg]
    have hsqrt := Real.sqrt_le_sqrt hl2final
    simpa [Real.sqrt_mul h5δ] using hsqrt
  /- @proof-region region.target-node.session.8084309937823d8d end -/

end Statlib.Imported

