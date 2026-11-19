import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_1774825358_0002c808 : ∀ (d : ℕ) (hd : 1 ≤ d)
    (f : (Fin d → ℝ) → ℝ) (A : Finset (Fin d)) (hA : A.Nonempty)
    (lev : Fin d → ℕ) (eps : (k : Fin d) → Fin 2) (x : Fin d → ℝ)
    (hx : x ∈ unitCube d),
    DLambda d A lev f (epsVal eps) x = tentExpansion d A lev f (epsVal eps) x := by
  /- @proof-region region.target-node.session.c2d14e91932bc785 begin -/
  intro d hd f A hA lev eps x hx
  classical
  have hpsi0 : ∀ r : ℝ, 1 ≤ |r| → max (1 - |r|) 0 = 0 := by
    intro r hr
    exact max_eq_right (by linarith)
  have hpsiA : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → max (1 - |r|) 0 = 1 - r := by
    intro r h0 h1
    rw [abs_of_nonneg h0]
    exact max_eq_left (by linarith)
  have hpsiB : ∀ r : ℝ, -1 ≤ r → r ≤ 0 → max (1 - |r|) 0 = 1 + r := by
    intro r h0 h1
    rw [abs_of_nonpos h1]
    have hmax : max (1 - -r) 0 = 1 - -r := max_eq_left (by linarith)
    rw [hmax]
    ring
  have hcell : ∀ (K : ℕ) (hK : 0 < K) (Φ : ℕ → ℝ) (a : ℕ) (ha : a < K) (s : ℝ),
      0 ≤ s → s ≤ 1 →
      (∑ τ : Fin (K + 1), Φ τ.val * max (1 - |((a : ℝ) + s) - (τ : ℝ)|) 0)
        = (1 - s) * Φ a + s * Φ (a + 1) := by
    intro K hK Φ a ha s hs0 hs1
    have h1 : (⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (K + 1)) ∈ (Finset.univ : Finset (Fin (K + 1))) :=
      Finset.mem_univ _
    have h2 : (⟨a + 1, Nat.succ_lt_succ ha⟩ : Fin (K + 1)) ∈
        (Finset.univ.erase ⟨a, Nat.lt_succ_of_lt ha⟩) := by
      rw [Finset.mem_erase]
      exact ⟨by simp, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ h2]
    have hz : (((Finset.univ.erase ⟨a, Nat.lt_succ_of_lt ha⟩).erase
        ⟨a + 1, Nat.succ_lt_succ ha⟩).sum
        (fun τ : Fin (K + 1) => Φ τ.val * max (1 - |((a : ℝ) + s) - (τ : ℝ)|) 0)) = 0 := by
      refine Finset.sum_eq_zero (fun τ hτ => ?_)
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hτ
      obtain ⟨hne2, hne1⟩ := hτ
      have hva : τ.val ≠ a := by
        intro h
        exact hne1 (Fin.ext h)
      have hvb : τ.val ≠ a + 1 := by
        intro h
        exact hne2 (Fin.ext h)
      have hbig : (1 : ℝ) ≤ |((a : ℝ) + s) - (τ : ℝ)| := by
        rcases lt_trichotomy τ.val a with hlt | heq | hgt
        · have hle : (τ.val : ℝ) + 1 ≤ (a : ℝ) := by
            have hlt' : τ.val + 1 ≤ a := hlt
            exact_mod_cast hlt'
          rw [abs_of_nonneg (by linarith)]
          linarith
        · exact absurd heq hva
        · have hge : (a : ℝ) + 2 ≤ (τ.val : ℝ) := by
            have h2' : a + 1 < τ.val := by omega
            have hge' : (a : ℝ) + 1 + 1 ≤ (τ.val : ℝ) := by exact_mod_cast h2'
            linarith
          rw [abs_of_nonpos (by linarith)]
          linarith
      rw [hpsi0 _ hbig, mul_zero]
    rw [hz, add_zero]
    have ef1 : Φ (((⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (K + 1)) : ℕ)) = Φ a := rfl
    have ef2 : Φ (((⟨a + 1, Nat.succ_lt_succ ha⟩ : Fin (K + 1)) : ℕ)) = Φ (a + 1) := rfl
    have e1 : max (1 - |((a : ℝ) + s) - (((⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (K + 1)) : ℕ) : ℝ)|) 0
        = 1 - s := by
      rw [show (((⟨a, Nat.lt_succ_of_lt ha⟩ : Fin (K + 1)) : ℕ) : ℝ) = (a : ℝ) by simp]
      have hs : ((a : ℝ) + s) - (a : ℝ) = s := by ring
      rw [hs]
      exact hpsiA s hs0 hs1
    have e2 : max (1 - |((a : ℝ) + s) - (((⟨a + 1, Nat.succ_lt_succ ha⟩ : Fin (K + 1)) : ℕ) : ℝ)|) 0
        = s := by
      rw [show (((⟨a + 1, Nat.succ_lt_succ ha⟩ : Fin (K + 1)) : ℕ) : ℝ) = (a : ℝ) + 1 by simp]
      have hs : ((a : ℝ) + s) - ((a : ℝ) + 1) = s - 1 := by ring
      rw [hs]
      have hb := hpsiB (s - 1) (by linarith) (by linarith)
      linarith
    rw [ef1, ef2, e1, e2]
    ring


  have oneD : ∀ (l : ℕ) (φ : ℝ → ℝ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∑ τ : Fin (2 ^ (l + 1) + 1), φ ((τ : ℝ) / (2 : ℝ) ^ (l + 1)) *
          max (1 - |((2 : ℝ) ^ (l + 1)) * t - (τ : ℝ)|) 0)
        - (∑ τ : Fin (2 ^ l + 1), φ ((τ : ℝ) / (2 : ℝ) ^ l) *
          max (1 - |((2 : ℝ) ^ l) * t - (τ : ℝ)|) 0)
        = ∑ a : Fin (2 ^ l), (2 / hScale l) *
            (∑ ν : Fin 3, weightStep ν *
              φ (dyadicMid l a.val + shiftStep ν * (hScale l / 2))) *
            tentV l a.val t := by
    intro l φ t ht0 ht1
    have hpow : (0 : ℝ) < (2 : ℝ) ^ l := by positivity
    have hpos : 0 < hScale l := by rw [hScale]; positivity
    have hne : hScale l ≠ 0 := ne_of_gt hpos
    set S : Finset ℕ := (Finset.range (2 ^ l)).filter (fun n => (n : ℝ) ≤ ((2 : ℝ) ^ l) * t) with hS
    have h0mem : 0 ∈ S := by
      rw [hS]
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (pow_pos (by norm_num : (0 : ℕ) < 2) l), ?_⟩
      simp only [Nat.cast_zero]
      exact mul_nonneg hpow.le ht0
    have hSne : S.Nonempty := ⟨0, h0mem⟩
    set a : ℕ := S.max' hSne with hadef
    have hamem : a ∈ S := by rw [hadef]; exact Finset.max'_mem S hSne
    have hamem' : a ∈ (Finset.range (2 ^ l)).filter
        (fun n : ℕ => (n : ℝ) ≤ ((2 : ℝ) ^ l) * t) := hS ▸ hamem
    have haK : a < 2 ^ l := Finset.mem_range.mp (Finset.mem_filter.mp hamem').1
    have haKt : (a : ℝ) ≤ ((2 : ℝ) ^ l) * t := (Finset.mem_filter.mp hamem').2
    set s : ℝ := ((2 : ℝ) ^ l) * t - (a : ℝ) with hsdef
    have hs0 : 0 ≤ s := by rw [hsdef]; linarith
    have hKt1 : ((2 : ℝ) ^ l) * t ≤ (a : ℝ) + 1 := by
      by_contra hcon
      push_neg at hcon
      have hmem : a + 1 ∈ S := by
        rw [hS]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have h2 : ((2 : ℝ) ^ l) * t ≤ (2 : ℝ) ^ l := by
            have h3 := mul_le_mul_of_nonneg_left ht1 hpow.le
            simpa using h3
          have h1 : ((a : ℝ) + 1) < (2 : ℝ) ^ l := by linarith
          exact_mod_cast h1
        · show ((a + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ l) * t
          push_cast
          linarith
      have hle : a + 1 ≤ S.max' hSne := Finset.le_max' S (a + 1) hmem
      rw [hadef] at hle
      omega
    have hs1 : s ≤ 1 := by rw [hsdef]; linarith
    have hKt : ((2 : ℝ) ^ l) * t = (a : ℝ) + s := by rw [hsdef]; ring
    have htval : t = ((a : ℝ) + s) * hScale l := by
      rw [hScale, ← hKt]
      field_simp
      try ring
    have hw0 : weightStep (0 : Fin 3) = -1 / 2 := by simp [weightStep]
    have hw1 : weightStep (1 : Fin 3) = 1 := by simp [weightStep]
    have hw2 : weightStep (2 : Fin 3) = -1 / 2 := by simp [weightStep]
    have hsh0 : shiftStep (0 : Fin 3) = -1 := by simp [shiftStep]
    have hsh1 : shiftStep (1 : Fin 3) = 0 := by simp [shiftStep]
    have hsh2 : shiftStep (2 : Fin 3) = 1 := by simp [shiftStep]
    have hp0 : dyadicMid l a + shiftStep (0 : Fin 3) * (hScale l / 2) = (a : ℝ) * hScale l := by
      rw [hsh0]; unfold dyadicMid; ring
    have hp1 : dyadicMid l a + shiftStep (1 : Fin 3) * (hScale l / 2) = ((a : ℝ) + 1 / 2) * hScale l := by
      rw [hsh1]; unfold dyadicMid; ring
    have hp2 : dyadicMid l a + shiftStep (2 : Fin 3) * (hScale l / 2) = ((a : ℝ) + 1) * hScale l := by
      rw [hsh2]; unfold dyadicMid; ring
    have hD : (∑ ν : Fin 3, weightStep ν * φ (dyadicMid l a + shiftStep ν * (hScale l / 2)))
        = -(1 / 2) * φ ((a : ℝ) * hScale l) + φ (((a : ℝ) + 1 / 2) * hScale l) -
          (1 / 2) * φ (((a : ℝ) + 1) * hScale l) := by
      rw [Fin.sum_univ_three]
      simp only [hw0, hw1, hw2, hp0, hp1, hp2]
      ring
    have e1 : ((a : ℝ) / (2 : ℝ) ^ l) = (a : ℝ) * hScale l := by rw [hScale]; ring
    have e2 : (((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) = ((a : ℝ) + 1) * hScale l := by
      rw [hScale]; push_cast; ring
    have hp2' : (2 : ℝ) ^ (l + 1) = 2 * (2 : ℝ) ^ l := by rw [pow_succ]; ring
    have e3 : (((2 * a : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) = (a : ℝ) * hScale l := by
      rw [hScale, hp2']; push_cast; field_simp; try ring
    have e4 : (((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) = ((a : ℝ) + 1 / 2) * hScale l := by
      rw [hScale, hp2']; push_cast; field_simp; try ring
    have hcoarse : (∑ τ : Fin (2 ^ l + 1), φ ((τ : ℝ) / (2 : ℝ) ^ l) *
        max (1 - |((2 : ℝ) ^ l) * t - (τ : ℝ)|) 0)
        = (1 - s) * φ ((a : ℝ) / (2 : ℝ) ^ l) + s * φ (((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ l) := by
      rw [hKt]
      exact hcell (2 ^ l) (pow_pos (by norm_num : (0 : ℕ) < 2) l)
        (fun m => φ ((m : ℝ) / (2 : ℝ) ^ l)) a haK s hs0 hs1
    have ht1' : t - (a : ℝ) * hScale l = s * hScale l := by rw [htval]; ring
    have ht2' : t - dyadicMid l a = (s - 1 / 2) * hScale l := by
      rw [htval]; unfold dyadicMid; ring
    have ht3' : t - ((a : ℝ) + 1) * hScale l = (s - 1) * hScale l := by rw [htval]; ring
    have htentzero : ∀ b : Fin (2 ^ l), b ≠ (⟨a, haK⟩ : Fin (2 ^ l)) → tentV l b.val t = 0 := by
      intro b hb
      have hbv : b.val ≠ a := fun h => hb (Fin.ext h)
      have hx1 : t - (b.val : ℝ) * hScale l = (((a : ℝ) - b.val) + s) * hScale l := by
        rw [htval]; ring
      have hx2 : t - dyadicMid l b.val = (((a : ℝ) - b.val) + s - 1 / 2) * hScale l := by
        rw [htval]; unfold dyadicMid; ring
      have hx3 : t - ((b.val : ℝ) + 1) * hScale l = (((a : ℝ) - b.val) - 1 + s) * hScale l := by
        rw [htval]; ring
      rcases lt_trichotomy b.val a with hlt | heq | hgt
      · have hge : (1 : ℝ) ≤ (a : ℝ) - b.val := by
          have hc : (b.val : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (show b.val + 1 ≤ a from hlt)
          linarith
        unfold tentV
        rw [hx1, hx2, hx3]
        have hA : (0 : ℝ) ≤ ((a : ℝ) - b.val) + s := by linarith
        have hB : (0 : ℝ) ≤ ((a : ℝ) - b.val) + s - 1 / 2 := by linarith
        have hC : (0 : ℝ) ≤ ((a : ℝ) - b.val) - 1 + s := by linarith
        rw [max_eq_left (mul_nonneg hA hpos.le), max_eq_left (mul_nonneg hB hpos.le),
          max_eq_left (mul_nonneg hC hpos.le)]
        ring
      · exact absurd heq hbv
      · have hle : (a : ℝ) + 1 ≤ (b.val : ℝ) := by exact_mod_cast (show a + 1 ≤ b.val from hgt)
        unfold tentV
        rw [hx1, hx2, hx3]
        have hA : ((a : ℝ) - b.val) + s ≤ 0 := by linarith
        have hB : ((a : ℝ) - b.val) + s - 1 / 2 ≤ 0 := by linarith
        have hC : ((a : ℝ) - b.val) - 1 + s ≤ 0 := by linarith
        rw [max_eq_right (mul_nonpos_of_nonpos_of_nonneg hA hpos.le),
          max_eq_right (mul_nonpos_of_nonpos_of_nonneg hB hpos.le),
          max_eq_right (mul_nonpos_of_nonpos_of_nonneg hC hpos.le)]
        ring
    have hsingle : (∑ a' : Fin (2 ^ l), (2 / hScale l) *
        (∑ ν : Fin 3, weightStep ν *
          φ (dyadicMid l a'.val + shiftStep ν * (hScale l / 2))) * tentV l a'.val t)
        = (2 / hScale l) * (∑ ν : Fin 3, weightStep ν *
            φ (dyadicMid l a + shiftStep ν * (hScale l / 2))) * tentV l a t := by
      refine Finset.sum_eq_single (⟨a, haK⟩ : Fin (2 ^ l)) ?_ ?_
      · intro b _ hb
        rw [htentzero b hb]
        ring
      · intro h
        exact absurd (Finset.mem_univ (⟨a, haK⟩ : Fin (2 ^ l))) h
    rcases le_total s (1 / 2) with hsc | hsc
    · have hfine : (∑ τ : Fin (2 ^ (l + 1) + 1), φ ((τ : ℝ) / (2 : ℝ) ^ (l + 1)) *
          max (1 - |((2 : ℝ) ^ (l + 1)) * t - (τ : ℝ)|) 0)
          = (1 - 2 * s) * φ (((2 * a : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) +
            (2 * s) * φ (((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) := by
        have hval : ((2 : ℝ) ^ (l + 1)) * t = ((2 * a : ℕ) : ℝ) + 2 * s := by
          rw [hp2', mul_assoc, hKt]
          push_cast
          ring
        rw [hval]
        have ha2 : 2 * a < 2 ^ (l + 1) := by
          have h1 : 2 * a < 2 * 2 ^ l := Nat.mul_lt_mul_of_pos_left haK (by norm_num)
          rw [pow_succ, mul_comm (2 ^ l) 2]
          exact h1
        exact hcell (2 ^ (l + 1)) (pow_pos (by norm_num : (0 : ℕ) < 2) (l + 1))
          (fun m => φ ((m : ℝ) / (2 : ℝ) ^ (l + 1))) (2 * a) ha2 (2 * s) (by linarith) (by linarith)
      have htent : tentV l a t = s * hScale l := by
        unfold tentV
        rw [ht1', ht2', ht3', max_eq_left (mul_nonneg hs0 hpos.le),
          max_eq_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le),
          max_eq_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)]
        ring
      have hRHS : (∑ a' : Fin (2 ^ l), (2 / hScale l) *
          (∑ ν : Fin 3, weightStep ν *
            φ (dyadicMid l a'.val + shiftStep ν * (hScale l / 2))) * tentV l a'.val t)
          = (2 / hScale l) * (-(1 / 2) * φ ((a : ℝ) * hScale l) +
              φ (((a : ℝ) + 1 / 2) * hScale l) - (1 / 2) * φ (((a : ℝ) + 1) * hScale l)) *
            (s * hScale l) := by
        rw [hsingle, hD, htent]
      rw [hRHS, hfine, hcoarse, e3, e4, e1, e2]
      field_simp
      try ring
    · have hfine : (∑ τ : Fin (2 ^ (l + 1) + 1), φ ((τ : ℝ) / (2 : ℝ) ^ (l + 1)) *
          max (1 - |((2 : ℝ) ^ (l + 1)) * t - (τ : ℝ)|) 0)
          = (1 - (2 * s - 1)) * φ (((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) +
            (2 * s - 1) * φ (((2 * a + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) := by
        have hval : ((2 : ℝ) ^ (l + 1)) * t = ((2 * a + 1 : ℕ) : ℝ) + (2 * s - 1) := by
          rw [hp2', mul_assoc, hKt]
          push_cast
          ring
        rw [hval]
        have ha3 : 2 * a + 1 < 2 ^ (l + 1) := by
          have h1 : 2 * (a + 1) ≤ 2 ^ l * 2 := by
            have h2 : a + 1 ≤ 2 ^ l := Nat.succ_le_of_lt haK
            calc 2 * (a + 1) = (a + 1) * 2 := by ring
              _ ≤ 2 ^ l * 2 := Nat.mul_le_mul_right 2 h2
          rw [pow_succ]
          omega
        exact hcell (2 ^ (l + 1)) (pow_pos (by norm_num : (0 : ℕ) < 2) (l + 1))
          (fun m => φ ((m : ℝ) / (2 : ℝ) ^ (l + 1))) (2 * a + 1) ha3 (2 * s - 1)
          (by linarith) (by linarith)
      have htent : tentV l a t = (1 - s) * hScale l := by
        unfold tentV
        rw [ht1', ht2', ht3', max_eq_left (mul_nonneg hs0 hpos.le),
          max_eq_left (mul_nonneg (by linarith) hpos.le),
          max_eq_right (mul_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)]
        ring
      have e5 : (((2 * a + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (l + 1)) = ((a : ℝ) + 1) * hScale l := by
        rw [hScale, hp2']; push_cast; field_simp; try ring
      have hRHS : (∑ a' : Fin (2 ^ l), (2 / hScale l) *
          (∑ ν : Fin 3, weightStep ν *
            φ (dyadicMid l a'.val + shiftStep ν * (hScale l / 2))) * tentV l a'.val t)
          = (2 / hScale l) * (-(1 / 2) * φ ((a : ℝ) * hScale l) +
              φ (((a : ℝ) + 1 / 2) * hScale l) - (1 / 2) * φ (((a : ℝ) + 1) * hScale l)) *
            ((1 - s) * hScale l) := by
        rw [hsingle, hD, htent]
      rw [hRHS, hfine, hcoarse, e4, e5, e1, e2]
      field_simp
      try ring
  have hstep : ∀ (g : (Fin d → ℝ) → ℝ) (k : Fin d) (l : ℕ) (y : Fin d → ℝ),
      0 ≤ y k → y k ≤ 1 →
      deltaCoord d k l g y =
        ∑ a : Fin (2 ^ l), (2 / hScale l) *
          (∑ ν : Fin 3, weightStep ν *
            g (Function.update y k (dyadicMid l a.val + shiftStep ν * (hScale l / 2)))) *
          tentV l a.val (y k) := by
    intro g k l y h0 h1
    unfold deltaCoord interpCoord
    exact oneD l (fun z => g (Function.update y k z)) (y k) h0 h1
  have hempty : ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      tentExpansion d (∅ : Finset (Fin d)) lev g y y = g y := by
    intro g y
    have hterm : ∀ a : (k : Fin d) → Fin (2 ^ levEff d (∅ : Finset (Fin d)) lev k),
        ((2 : ℝ) ^ (∅ : Finset (Fin d)).card *
            mixedCenterDiff d (∅ : Finset (Fin d)) lev g y (fun k => (a k).val)) /
            (∏ k ∈ (∅ : Finset (Fin d)), hScale (lev k)) *
          (∏ k ∈ (∅ : Finset (Fin d)), tentV (lev k) (a k).val (y k))
        = mixedCenterDiff d (∅ : Finset (Fin d)) lev g y (fun k => (a k).val) := by
      intro a
      simp
    have hlev : ∀ k : Fin d, levEff d (∅ : Finset (Fin d)) lev k = 0 := by
      intro k
      rw [levEff]
      simp
    have hmcd : mixedCenterDiff d (∅ : Finset (Fin d)) lev g y (fun k => 0) = g y := by
      unfold mixedCenterDiff
      have hprod : ∀ ν : (k : Fin d) → Fin 3,
          (∏ k : Fin d,
              if k ∈ (∅ : Finset (Fin d)) then weightStep (ν k)
              else if ν k = 0 then (1 : ℝ) else 0)
            = ∏ k : Fin d, (if ν k = 0 then (1 : ℝ) else 0) := by
        intro ν
        exact Finset.prod_congr rfl (fun k _ => by rw [if_neg (by simp)])
      have harg : ∀ ν : (k : Fin d) → Fin 3,
          (fun k : Fin d =>
              if k ∈ (∅ : Finset (Fin d)) then
                dyadicMid (lev k) ((fun _ => 0) k) + shiftStep (ν k) * (hScale (lev k) / 2)
              else y k) = y := by
        intro ν
        funext k
        rw [if_neg (by simp)]
      have h0 : ∀ ν ∈ (Finset.univ : Finset ((k : Fin d) → Fin 3)), ν ≠ 0 →
          (∏ k : Fin d, (if ν k = 0 then (1 : ℝ) else 0)) * g y = 0 := by
        intro ν _ hν
        have hex : ∃ k, ν k ≠ 0 := by
          by_contra h
          push_neg at h
          exact hν (funext h)
        obtain ⟨k, hk⟩ := hex
        have hz : (if ν k = 0 then (1 : ℝ) else 0) = 0 := if_neg hk
        rw [Finset.prod_eq_zero_iff.mpr ⟨k, Finset.mem_univ k, hz⟩, zero_mul]
      have h1 : (0 : (k : Fin d) → Fin 3) ∉ (Finset.univ : Finset ((k : Fin d) → Fin 3)) →
          (∏ k : Fin d, (if (0 : (k : Fin d) → Fin 3) k = 0 then (1 : ℝ) else 0)) * g y = 0 := by
        intro h
        exact absurd (Finset.mem_univ (0 : (k : Fin d) → Fin 3)) h
      simp only [hprod, harg]
      rw [Finset.sum_eq_single (0 : (k : Fin d) → Fin 3) h0 h1]
      simp
    have huniq : Unique ((k : Fin d) → Fin (2 ^ levEff d (∅ : Finset (Fin d)) lev k)) :=
      ⟨⟨fun k => ⟨0, by rw [hlev k]; exact Nat.one_pos⟩⟩,
        fun f => funext fun k => Fin.ext (by
          have hlt : (f k).val < 1 := by
            calc (f k).val < 2 ^ levEff d (∅ : Finset (Fin d)) lev k := (f k).isLt
              _ = 1 := by rw [hlev k]; simp
          show (f k).val = 0
          omega)⟩
    haveI := huniq
    calc tentExpansion d (∅ : Finset (Fin d)) lev g y y
        = ∑ a : (k : Fin d) → Fin (2 ^ levEff d (∅ : Finset (Fin d)) lev k),
            mixedCenterDiff d (∅ : Finset (Fin d)) lev g y (fun k => (a k).val) := by
          unfold tentExpansion
          exact Finset.sum_congr rfl (fun a _ => hterm a)
      _ = g y := by
          rw [Finset.univ_unique]
          simpa using hmcd
  have hupd_ne : ∀ (z : Fin d → ℝ) (i j : Fin d) (c : ℝ), i ≠ j →
      Function.update z j c i = z i := by
    intro z i j c hij
    simp [Function.update, hij]
  have hupd_comm : ∀ (z : Fin d → ℝ) (i j : Fin d) (p q : ℝ), i ≠ j →
      Function.update (Function.update z j p) i q = Function.update (Function.update z i q) j p := by
    intro z i j p q hij
    funext t
    by_cases hti : t = i
    · subst hti
      simp [Function.update, hij]
    · by_cases htj : t = j
      · subst htj
        simp [Function.update, hti]
      · simp [Function.update, hti, htj]
  have hIC : ∀ (j k : Fin d) (jj kk : ℕ), j ≠ k → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      interpCoord d jj j (fun y' => interpCoord d kk k g y') y
        = interpCoord d kk k (fun y' => interpCoord d jj j g y') y := by
    intro j k jj kk hjk g y
    unfold interpCoord
    simp only []
    have hk' : ∀ (τ : Fin (2 ^ jj + 1)),
        Function.update y j ((τ : ℝ) / (2 : ℝ) ^ jj) k = y k :=
      fun τ => hupd_ne y k j _ hjk.symm
    have hj' : ∀ (τ : Fin (2 ^ kk + 1)),
        Function.update y k ((τ : ℝ) / (2 : ℝ) ^ kk) j = y j :=
      fun τ => hupd_ne y j k _ hjk
    have hswap : ∀ (τ : Fin (2 ^ jj + 1)) (τ' : Fin (2 ^ kk + 1)),
        Function.update (Function.update y j ((τ : ℝ) / (2 : ℝ) ^ jj)) k ((τ' : ℝ) / (2 : ℝ) ^ kk)
          = Function.update (Function.update y k ((τ' : ℝ) / (2 : ℝ) ^ kk)) j ((τ : ℝ) / (2 : ℝ) ^ jj) :=
      fun τ τ' => hupd_comm y k j _ _ hjk.symm
    simp only [hk', hj', hswap]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun τ' _ => Finset.sum_congr rfl (fun τ _ => ?_))
    ring
  have hlinfun : ∀ (j : Fin d) (jj : ℕ) (P Q : (Fin d → ℝ) → ℝ),
      interpCoord d jj j (fun y' => P y' - Q y')
        = fun y => interpCoord d jj j P y - interpCoord d jj j Q y := by
    intro j jj P Q
    funext y
    unfold interpCoord
    simp only []
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    ring
  have hcommDelta : ∀ (j k : Fin d), j ≠ k → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      deltaCoord d j (lev j) (fun y' => deltaCoord d k (lev k) g y') y
        = deltaCoord d k (lev k) (fun y' => deltaCoord d j (lev j) g y') y := by
    intro j k hjk g y
    unfold deltaCoord
    rw [hlinfun j (lev j + 1), hlinfun j (lev j), hlinfun k (lev k + 1), hlinfun k (lev k)]
    simp only []
    rw [hIC j k (lev j + 1) (lev k + 1) hjk g y, hIC j k (lev j + 1) (lev k) hjk g y,
      hIC j k (lev j) (lev k + 1) hjk g y, hIC j k (lev j) (lev k) hjk g y]
    ring
  have hfoldcongr : ∀ (L : List (Fin d)) (B C : Finset (Fin d)) (g : (Fin d → ℝ) → ℝ),
      (∀ j ∈ L, (j ∈ B ↔ j ∈ C)) →
      L.foldl (fun (h : (Fin d → ℝ) → ℝ) (j : Fin d) =>
          if j ∈ B then deltaCoord d j (lev j) h else h) g
        = L.foldl (fun (h : (Fin d → ℝ) → ℝ) (j : Fin d) =>
          if j ∈ C then deltaCoord d j (lev j) h else h) g := by
    intro L
    induction L with
    | nil => intro B C g _; rfl
    | cons a0 L ihL =>
        intro B C g hmem
        rw [List.foldl_cons, List.foldl_cons]
        skip
        have hjc : a0 ∈ B ↔ a0 ∈ C := hmem a0 (by simp)
        have hacc : (if a0 ∈ B then deltaCoord d a0 (lev a0) g else g)
            = (if a0 ∈ C then deltaCoord d a0 (lev a0) g else g) := by
          by_cases hB : a0 ∈ B
          · rw [if_pos hB, if_pos (hjc.mp hB)]
          · rw [if_neg hB, if_neg (fun h => hB (hjc.mpr h))]
        rw [hacc]
        exact ihL B C _ (fun j' hj' => hmem j' (by simp [hj']))
  have hfoldcmp : ∀ (L : List (Fin d)) (k : Fin d) (B : Finset (Fin d)),
      L.Nodup → k ∈ L → k ∉ B → ∀ (g : (Fin d → ℝ) → ℝ),
      L.foldl (fun (h : (Fin d → ℝ) → ℝ) (j : Fin d) =>
          if j ∈ insert k B then deltaCoord d j (lev j) h else h) g
        = L.foldl (fun (h : (Fin d → ℝ) → ℝ) (j : Fin d) =>
          if j ∈ B then deltaCoord d j (lev j) h else h) (deltaCoord d k (lev k) g) := by
    intro L
    induction L with
    | nil => intro k B hnd hk; exact absurd hk (by simp)
    | cons a0 L ihL =>
        intro k B hnd hk hkB g
        obtain ⟨ha0L, hnd'⟩ := List.nodup_cons.mp hnd
        rw [List.foldl_cons, List.foldl_cons]
        by_cases hjk : a0 = k
        · rw [← hjk]
          have hmem : ∀ j' ∈ L, (j' ∈ insert a0 B ↔ j' ∈ B) := by
            intro j' hj'
            have hj'a : j' ≠ a0 := fun h => ha0L (h ▸ hj')
            constructor
            · intro h
              rcases Finset.mem_insert.mp h with h1 | h1
              · exact absurd h1 hj'a
              · exact h1
            · exact fun h => Finset.mem_insert_of_mem h
          rw [if_pos (Finset.mem_insert_self a0 B),
            if_neg (fun h => hkB (hjk ▸ h))]
          exact hfoldcongr L (insert a0 B) B _ hmem
        · have hkL : k ∈ L := by
            rcases List.mem_cons.mp hk with h | h
            · exact absurd h.symm hjk
            · exact h
          have hmemj : (a0 ∈ insert k B ↔ a0 ∈ B) := by
            constructor
            · intro h
              rcases Finset.mem_insert.mp h with h1 | h1
              · exact absurd h1 hjk
              · exact h1
            · exact fun h => Finset.mem_insert_of_mem h
          have haccB : (if a0 ∈ insert k B then deltaCoord d a0 (lev a0) g else g)
              = (if a0 ∈ B then deltaCoord d a0 (lev a0) g else g) := by
            by_cases hB : a0 ∈ B
            · rw [if_pos (hmemj.mpr hB), if_pos hB]
            · rw [if_neg (fun h => hB (hmemj.mp h)), if_neg hB]
          rw [haccB]
          rw [ihL k B hnd' hkL hkB]
          have hacc2 : (deltaCoord d k (lev k)
                (if a0 ∈ B then deltaCoord d a0 (lev a0) g else g))
              = (if a0 ∈ B then deltaCoord d a0 (lev a0) (deltaCoord d k (lev k) g)
                  else deltaCoord d k (lev k) g) := by
            by_cases hB : a0 ∈ B
            · rw [if_pos hB, if_pos hB]
              exact funext fun y => (hcommDelta a0 k hjk g y).symm
            · rw [if_neg hB, if_neg hB]
          rw [hacc2]
  have hfold : ∀ (B : Finset (Fin d)) (hBA : B ⊆ A) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      (∀ k ∈ B, 0 ≤ y k ∧ y k ≤ 1) →
      ((List.finRange d).foldl (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          if k ∈ B then deltaCoord d k (lev k) h else h) g) y =
        tentExpansion d B lev g y y := by
    intro B
    refine Finset.induction ?_ ?_ B
    · intro hBA g y hcond
      have hfoldid : ∀ (L : List (Fin d)) (h : (Fin d → ℝ) → ℝ),
          L.foldl (fun (g : (Fin d → ℝ) → ℝ) (k : Fin d) =>
            if k ∈ (∅ : Finset (Fin d)) then deltaCoord d k (lev k) g else g) h = h := by
        intro L
        induction L with
        | nil => intro h; rfl
        | cons k L ihL =>
            intro h
            rw [List.foldl_cons, ihL]
            simp
      rw [hfoldid]
      exact (hempty g y).symm
    · intro a s ha ih hBA g y hcond
      have hupd_same : ∀ (z : (j : Fin d) → Fin 3) (k : Fin d),
          Function.update z k (z k) = z := by
        intro z k
        funext j
        by_cases hj : j = k
        · subst hj
          simp [Function.update]
        · simp [Function.update, hj]
      have hsumNu : ∀ (k : Fin d) (F : ((j : Fin d) → Fin 3) → ℝ),
          (∑ ν : (j : Fin d) → Fin 3, F ν)
            = ∑ ν : (j : Fin d) → Fin 3, ∑ v : Fin 3,
                (if ν k = 0 then F (Function.update ν k v) else 0) := by
        intro k F
        have hA : ∀ v : Fin 3,
            (∑ ν : (j : Fin d) → Fin 3,
                (if ν k = 0 then F (Function.update ν k v) else 0))
              = ∑ ν' : (j : Fin d) → Fin 3, (if ν' k = v then F ν' else 0) := by
          intro v
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun ν _ => Function.update ν k v) ?_ ?_ ?_ ?_
          · intro ν hν
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν ⊢
            simp [Function.update]
          · intro ν₁ h₁ ν₂ h₂ heq
            have heq' : Function.update ν₁ k v = Function.update ν₂ k v := heq
            funext j
            by_cases hj : j = k
            · subst hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
              rw [h₁, h₂]
            · have e1 : Function.update ν₁ k v j = ν₁ j := by simp [Function.update, hj]
              have e2 : Function.update ν₂ k v j = ν₂ j := by simp [Function.update, hj]
              rw [← e1, congrFun heq' j, e2]
          · intro ν' hν'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hν'
            refine ⟨Function.update ν' k 0, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simp [Function.update]
            · funext j
              by_cases hj : j = k
              · subst hj
                simpa [Function.update] using hν'.symm
              · simp [Function.update, hj]
          · intro ν hν
            rfl
        have hstep1 : (∑ v : Fin 3, ∑ ν : (j : Fin d) → Fin 3,
              (if ν k = 0 then F (Function.update ν k v) else 0))
            = ∑ v : Fin 3, ∑ ν' : (j : Fin d) → Fin 3, (if ν' k = v then F ν' else 0) :=
          Finset.sum_congr rfl (fun v _ => hA v)
        rw [Finset.sum_comm, hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun ν' _ => ?_)
        rw [Finset.sum_eq_single (ν' k)]
        · simp
        · intro v _ hv
          rw [if_neg (fun h : ν' k = v => hv h.symm)]
        · intro h
          exact absurd (Finset.mem_univ (ν' k)) h
      have hvalbij : ∀ (γ : Fin d → ℕ) (F : (Fin d → ℕ) → ℝ),
          (∑ a : (j : Fin d) → Fin (2 ^ γ j), F (fun j => (a j).val))
            = ∑ u ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ γ j)), F u := by
        intro γ F
        refine Finset.sum_bij (fun a _ => fun j => (a j).val) ?_ ?_ ?_ ?_
        · intro a _
          rw [Fintype.mem_piFinset]
          intro j
          rw [Finset.mem_range]
          exact (a j).isLt
        · intro a₁ _ a₂ _ heq
          funext j
          exact Fin.ext (congrFun heq j)
        · intro u hu
          rw [Fintype.mem_piFinset] at hu
          exact ⟨fun j => ⟨u j, Finset.mem_range.mp (hu j)⟩, Finset.mem_univ _, rfl⟩
        · intro a _
          rfl
      have hsubst : ∀ (k : Fin d) (B : Finset (Fin d)), k ∉ B →
          ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (u : Fin d → ℕ), 0 ≤ y k → y k ≤ 1 →
          mixedCenterDiff d B lev (fun y' => deltaCoord d k (lev k) g y') y u
            = (2 / hScale (lev k)) *
              ∑ c : Fin (2 ^ lev k), (∑ w : Fin 3, weightStep w *
                mixedCenterDiff d B lev g
                  (Function.update y k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2))) u)
                * tentV (lev k) c.val (y k) := by
        intro k B hkB g y u h0 h1
        have hexp : ∀ ν : (j : Fin d) → Fin 3,
            deltaCoord d k (lev k) g
                (fun j : Fin d => if j ∈ B then
                  dyadicMid (lev j) (u j) + shiftStep (ν j) * (hScale (lev j) / 2) else y j)
              = ∑ c : Fin (2 ^ lev k), (2 / hScale (lev k)) *
                  (∑ w : Fin 3, weightStep w * g (Function.update
                    (fun j : Fin d => if j ∈ B then
                      dyadicMid (lev j) (u j) + shiftStep (ν j) * (hScale (lev j) / 2) else y j)
                    k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2)))) *
                  tentV (lev k) c.val (y k) := by
          intro ν
          have hk : (if k ∈ B then
              dyadicMid (lev k) (u k) + shiftStep (ν k) * (hScale (lev k) / 2) else y k) = y k := by
            rw [if_neg hkB]
          have h0' : 0 ≤ (if k ∈ B then
              dyadicMid (lev k) (u k) + shiftStep (ν k) * (hScale (lev k) / 2) else y k) := by
            rw [hk]; exact h0
          have h1' : (if k ∈ B then
              dyadicMid (lev k) (u k) + shiftStep (ν k) * (hScale (lev k) / 2) else y k) ≤ 1 := by
            rw [hk]; exact h1
          rw [hstep g k (lev k) _ h0' h1', hk]
        have step1 : mixedCenterDiff d B lev (fun y' => deltaCoord d k (lev k) g y') y u
            = ∑ ν : (j : Fin d) → Fin 3,
                (∏ j : Fin d, if j ∈ B then weightStep (ν j) else if ν j = 0 then (1 : ℝ) else 0) *
                (∑ c : Fin (2 ^ lev k), (2 / hScale (lev k)) *
                  (∑ w : Fin 3, weightStep w * g (Function.update
                    (fun j : Fin d => if j ∈ B then
                      dyadicMid (lev j) (u j) + shiftStep (ν j) * (hScale (lev j) / 2) else y j)
                    k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2)))) *
                  tentV (lev k) c.val (y k)) := by
          unfold mixedCenterDiff
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          simp only []
          rw [hexp ν]
        have hM : ∀ (w : Fin 3) (c : Fin (2 ^ lev k)),
            mixedCenterDiff d B lev g
                (Function.update y k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2))) u
              = ∑ ν : (j : Fin d) → Fin 3,
                  (∏ j : Fin d, if j ∈ B then weightStep (ν j) else if ν j = 0 then (1 : ℝ) else 0) *
                  g (Function.update (fun j : Fin d => if j ∈ B then
                      dyadicMid (lev j) (u j) + shiftStep (ν j) * (hScale (lev j) / 2) else y j)
                    k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2))) := by
          intro w c
          unfold mixedCenterDiff
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          congr 1
          congr 1
          funext j
          by_cases hjk : j = k
          · simp [Function.update, hjk, hkB]
          · by_cases hjB : j ∈ B
            · simp [Function.update, hjk, hjB]
            · simp [Function.update, hjk, hjB]
        rw [step1]
        have hSW : ∀ (c : Fin (2 ^ lev k)),
            (∑ w : Fin 3, weightStep w * mixedCenterDiff d B lev g
                (Function.update y k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2))) u)
              = ∑ ν : (j : Fin d) → Fin 3,
                  (∏ j : Fin d, if j ∈ B then weightStep (ν j) else if ν j = 0 then (1 : ℝ) else 0) *
                  (∑ w : Fin 3, weightStep w * g (Function.update (fun j : Fin d => if j ∈ B then
                      dyadicMid (lev j) (u j) + shiftStep (ν j) * (hScale (lev j) / 2) else y j)
                    k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2)))) := by
          intro c
          simp only [hM]
          simp only [Finset.mul_sum]
          conv_lhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun ν _ =>
            Finset.sum_congr rfl (fun w _ => by ring))
        simp only [hSW]
        have hgen : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (W : ι → ℝ)
            (S : ι → κ → ℝ) (t : κ → ℝ) (k : ℝ),
            (∑ i, W i * ∑ j, k * S i j * t j) = k * ∑ j, (∑ i, W i * S i j) * t j := by
          intro ι κ _ _ W S t k
          have h1 : (∑ i, W i * ∑ j, k * S i j * t j)
              = ∑ i, ∑ j, W i * (k * S i j * t j) :=
            Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])
          rw [h1, Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hgen]
      have hjoin : ∀ (k : Fin d) (B : Finset (Fin d)), k ∉ B →
            ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (u : Fin d → ℕ) (c : Fin (2 ^ lev k)),
              mixedCenterDiff d (insert k B) lev g y (Function.update u k c.val)
                = ∑ w : Fin 3, weightStep w *
                    mixedCenterDiff d B lev g
                      (Function.update y k (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2))) u := by
          intro k B hkB g y u c
          have hpt : ∀ (ν : (j : Fin d) → Fin 3) (w : Fin 3),
              (fun j : Fin d => if j ∈ insert k B then
                  dyadicMid (lev j) ((Function.update u k c.val) j) +
                    shiftStep ((Function.update ν k w) j) * (hScale (lev j) / 2)
                else y j)
              = (fun j : Fin d => if j ∈ B then
                  dyadicMid (lev j) (u j) + shiftStep (ν j) * (hScale (lev j) / 2)
                else (Function.update y k
                  (dyadicMid (lev k) c.val + shiftStep w * (hScale (lev k) / 2))) j) := by
            intro ν w
            funext j
            by_cases hjk : j = k
            · simp [Function.update, hjk, hkB]
            · by_cases hjB : j ∈ B
              · rw [if_pos (Finset.mem_insert_of_mem hjB), if_pos hjB]
                simp [Function.update, hjk]
              · rw [if_neg (fun h => hjB (by
                    rcases Finset.mem_insert.mp h with h1 | h1
                    · exact absurd h1 hjk
                    · exact h1)), if_neg hjB]
                simp [Function.update, hjk]
          have hprod : ∀ (ν : (j : Fin d) → Fin 3) (w : Fin 3), ν k = 0 →
              (∏ j : Fin d, if j ∈ insert k B then weightStep ((Function.update ν k w) j)
                else if (Function.update ν k w) j = 0 then (1 : ℝ) else 0)
                = weightStep w * (∏ j : Fin d, if j ∈ B then weightStep (ν j)
                  else if ν j = 0 then (1 : ℝ) else 0) := by
            intro ν w hν
            have hkP : (if k ∈ insert k B then weightStep ((Function.update ν k w) k)
                else if (Function.update ν k w) k = 0 then (1 : ℝ) else 0) = weightStep w := by
              rw [if_pos (Finset.mem_insert_self k B)]
              simp [Function.update]
            have hkQ : (if k ∈ B then weightStep (ν k) else if ν k = 0 then (1 : ℝ) else 0) = 1 := by
              rw [if_neg hkB, if_pos hν]
            rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
                (fun j : Fin d => if j ∈ insert k B then weightStep ((Function.update ν k w) j)
                  else if (Function.update ν k w) j = 0 then (1 : ℝ) else 0) (Finset.mem_univ k),
              ← Finset.mul_prod_erase (Finset.univ : Finset (Fin d))
                (fun j : Fin d => if j ∈ B then weightStep (ν j) else if ν j = 0 then (1 : ℝ) else 0)
                (Finset.mem_univ k),
              hkP, hkQ, one_mul]
            congr 1
            refine Finset.prod_congr rfl (fun j hj => ?_)
            rw [Finset.mem_erase] at hj
            obtain ⟨hjk, hmem⟩ := hj
            rw [Function.update_apply, if_neg hjk]
            by_cases hjB : j ∈ B
            · rw [if_pos (Finset.mem_insert_of_mem hjB), if_pos hjB]
            · rw [if_neg (fun h => hjB (by
                  rcases Finset.mem_insert.mp h with h1 | h1
                  · exact absurd h1 hjk
                  · exact h1)), if_neg hjB]
          unfold mixedCenterDiff
          rw [hsumNu k]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun w _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun ν _ => ?_)
          by_cases hν : ν k = 0
          · rw [if_pos hν, hprod ν w hν, hpt ν w]
            ring
          · rw [if_neg hν]
            have hz : (∏ j : Fin d, if j ∈ B then weightStep (ν j)
                else if ν j = 0 then (1 : ℝ) else 0) = 0 := by
              refine Finset.prod_eq_zero_iff.mpr ⟨k, Finset.mem_univ k, ?_⟩
              rw [if_neg hkB, if_neg hν]
            rw [hz]
            ring
      have hsplit : ∀ (γB γI : Fin d → ℕ) (kk : Fin d),
          (∀ j : Fin d, j ≠ kk → γI j = γB j) → γB kk = 0 → ∀ (F : (Fin d → ℕ) → ℝ),
          (∑ v ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ γI j)), F v)
            = ∑ u ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ γB j)),
                ∑ c ∈ Finset.range (2 ^ γI kk), F (Function.update u kk c) := by
        intro γB γI kk hik h0k F
        have hfib : ∀ c ∈ Finset.range (2 ^ γI kk),
            (∑ u ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ γB j)),
                F (Function.update u kk c))
              = ∑ v ∈ (Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ γI j))).filter
                  (fun v => v kk = c), F v := by
          intro c hc
          rw [Finset.mem_range] at hc
          refine Finset.sum_bij (fun u _ => Function.update u kk c) ?_ ?_ ?_ ?_
          · intro u hu
            rw [Finset.mem_filter, Fintype.mem_piFinset]
            refine ⟨?_, ?_⟩
            · rw [Fintype.mem_piFinset] at hu
              intro j
              rw [Finset.mem_range]
              by_cases hjk : j = kk
              · rw [hjk]
                show (Function.update u kk c) kk < 2 ^ γI kk
                rw [Function.update_apply, if_pos rfl]
                exact hc
              · show (Function.update u kk c) j < 2 ^ γI j
                rw [Function.update_apply, if_neg hjk, hik j hjk]
                exact Finset.mem_range.mp (hu j)
            · show (Function.update u kk c) kk = c
              rw [Function.update_apply, if_pos rfl]
          · intro u1 hu1 u2 hu2 heq
            rw [Fintype.mem_piFinset] at hu1 hu2
            funext j
            by_cases hjk : j = kk
            · rw [hjk]
              have e1 : u1 kk = 0 := by
                have h := Finset.mem_range.mp (hu1 kk)
                rw [h0k, pow_zero] at h
                omega
              have e2 : u2 kk = 0 := by
                have h := Finset.mem_range.mp (hu2 kk)
                rw [h0k, pow_zero] at h
                omega
              rw [e1, e2]
            · have h := congrFun heq j
              simpa [Function.update, hjk] using h
          · intro v hv
            rw [Finset.mem_filter, Fintype.mem_piFinset] at hv
            obtain ⟨hvU, hvk⟩ := hv
            refine ⟨Function.update v kk 0, ?_, ?_⟩
            · rw [Fintype.mem_piFinset]
              intro j
              rw [Finset.mem_range]
              by_cases hjk : j = kk
              · rw [hjk, Function.update_apply, if_pos rfl, h0k, pow_zero]
                omega
              · rw [Function.update_apply, if_neg hjk, ← hik j hjk]
                exact Finset.mem_range.mp (hvU j)
            · funext j
              by_cases hjk : j = kk
              · rw [hjk]
                show (Function.update (Function.update v kk 0) kk c) kk = v kk
                rw [Function.update_apply, if_pos rfl, hvk]
              · show (Function.update (Function.update v kk 0) kk c) j = v j
                simp [Function.update, hjk]
          · intro u hu
            rfl
        have hpart : (∑ c ∈ Finset.range (2 ^ γI kk),
            ∑ v ∈ (Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ γI j))).filter
              (fun v => v kk = c), F v)
            = ∑ v ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ γI j)), F v := by
          simp only [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun v hv => ?_)
          rw [Finset.sum_eq_single (v kk)]
          · simp
          · intro c hc hne
            rw [if_neg (fun h : v kk = c => hne h.symm)]
          · intro h
            exact absurd (Fintype.mem_piFinset.mp hv kk) h
        rw [Finset.sum_comm]
        exact hpart.symm.trans (Finset.sum_congr rfl (fun c hc => (hfib c hc).symm))





      have hpeel : ∀ (k : Fin d) (B : Finset (Fin d)), k ∉ B →
          ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
            (∀ j ∈ B, 0 ≤ y j ∧ y j ≤ 1) → 0 ≤ y k → y k ≤ 1 →
            tentExpansion d B lev (deltaCoord d k (lev k) g) y y =
              tentExpansion d (insert k B) lev g y y := by
        intro k B hkB g y hcube h0 h1
        have hlev0 : levEff d B lev k = 0 := by
          unfold levEff
          rw [if_neg hkB]
        have hlevK : levEff d (insert k B) lev k = lev k := by
          unfold levEff
          rw [if_pos (Finset.mem_insert_self k B)]
        have hlevI : ∀ j : Fin d, j ≠ k →
            levEff d (insert k B) lev j = levEff d B lev j := by
          intro j hjk
          unfold levEff
          by_cases hjB : j ∈ B
          · rw [if_pos (Finset.mem_insert_of_mem hjB), if_pos hjB]
          · rw [if_neg (fun h => hjB (by
                rcases Finset.mem_insert.mp h with h1 | h1
                · exact absurd h1 hjk
                · exact h1)), if_neg hjB]
        have hL : tentExpansion d B lev (deltaCoord d k (lev k) g) y y
            = ∑ u ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ levEff d B lev j)),
                ((2 : ℝ) ^ B.card * mixedCenterDiff d B lev (deltaCoord d k (lev k) g) y u) /
                  (∏ j ∈ B, hScale (lev j)) * (∏ j ∈ B, tentV (lev j) (u j) (y j)) := by
          unfold tentExpansion
          exact hvalbij (levEff d B lev) (fun u =>
            ((2 : ℝ) ^ B.card * mixedCenterDiff d B lev (deltaCoord d k (lev k) g) y u) /
              (∏ j ∈ B, hScale (lev j)) * (∏ j ∈ B, tentV (lev j) (u j) (y j)))
        have hR : tentExpansion d (insert k B) lev g y y
            = ∑ u ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ levEff d B lev j)),
                ∑ c ∈ Finset.range (2 ^ lev k),
                  ((2 : ℝ) ^ (insert k B).card *
                      mixedCenterDiff d (insert k B) lev g y (Function.update u k c)) /
                    (∏ j ∈ insert k B, hScale (lev j)) *
                    (∏ j ∈ insert k B, tentV (lev j) ((Function.update u k c) j) (y j)) := by
          have h1 : tentExpansion d (insert k B) lev g y y
              = ∑ v ∈ Fintype.piFinset
                    (fun j : Fin d => Finset.range (2 ^ levEff d (insert k B) lev j)),
                  ((2 : ℝ) ^ (insert k B).card * mixedCenterDiff d (insert k B) lev g y v) /
                    (∏ j ∈ insert k B, hScale (lev j)) *
                    (∏ j ∈ insert k B, tentV (lev j) (v j) (y j)) := by
            unfold tentExpansion
            exact hvalbij (levEff d (insert k B) lev) (fun v =>
              ((2 : ℝ) ^ (insert k B).card * mixedCenterDiff d (insert k B) lev g y v) /
                (∏ j ∈ insert k B, hScale (lev j)) *
                (∏ j ∈ insert k B, tentV (lev j) (v j) (y j)))
          refine h1.trans ?_
          have h2 := hsplit (levEff d B lev) (levEff d (insert k B) lev) k hlevI hlev0
            (fun v => ((2 : ℝ) ^ (insert k B).card * mixedCenterDiff d (insert k B) lev g y v) /
              (∏ j ∈ insert k B, hScale (lev j)) *
              (∏ j ∈ insert k B, tentV (lev j) (v j) (y j)))
          rw [hlevK] at h2
          exact h2
        have hper : ∀ u ∈ Fintype.piFinset (fun j : Fin d => Finset.range (2 ^ levEff d B lev j)),
            ((2 : ℝ) ^ B.card * mixedCenterDiff d B lev (deltaCoord d k (lev k) g) y u) /
                (∏ j ∈ B, hScale (lev j)) * (∏ j ∈ B, tentV (lev j) (u j) (y j))
              = ∑ c : Fin (2 ^ lev k),
                  ((2 : ℝ) ^ (insert k B).card *
                      mixedCenterDiff d (insert k B) lev g y (Function.update u k (c : ℕ))) /
                    (∏ j ∈ insert k B, hScale (lev j)) *
                    (∏ j ∈ insert k B, tentV (lev j) ((Function.update u k (c : ℕ)) j) (y j)) := by
          intro u hu
          have hhne : hScale (lev k) ≠ 0 := by
            rw [hScale]; positivity
          have hPne : (∏ j ∈ B, hScale (lev j)) ≠ 0 := by
            have hpos : (0 : ℝ) < ∏ j ∈ B, hScale (lev j) := by
              refine Finset.prod_pos (fun j hj => ?_)
              rw [hScale]; positivity
            exact ne_of_gt hpos
          have hcard1 : (insert k B).card = B.card + 1 := by
            have h1 : ((insert k B).erase k).card + 1 = (insert k B).card :=
              Finset.card_erase_add_one (Finset.mem_insert_self k B)
            rw [Finset.erase_insert hkB] at h1
            omega
          have hcardI : (2 : ℝ) ^ (insert k B).card = 2 * (2 : ℝ) ^ B.card := by
            rw [hcard1, pow_succ]
            ring
          have hprodH : (∏ j ∈ insert k B, hScale (lev j))
              = hScale (lev k) * (∏ j ∈ B, hScale (lev j)) :=
            Finset.prod_insert hkB
          have hprodc : ∀ c : Fin (2 ^ lev k),
              (∏ j ∈ insert k B, tentV (lev j) ((Function.update u k (c : ℕ)) j) (y j))
                = tentV (lev k) (c : ℕ) (y k) * (∏ j ∈ B, tentV (lev j) (u j) (y j)) := by
            intro c
            rw [Finset.prod_insert hkB]
            have hk : (Function.update u k (c : ℕ)) k = (c : ℕ) := by
              rw [Function.update_apply, if_pos rfl]
            rw [hk]
            congr 1
            refine Finset.prod_congr rfl (fun j hj => ?_)
            have hjk : j ≠ k := fun h => hkB (h ▸ hj)
            rw [Function.update_apply, if_neg hjk]
          have hsub_u : mixedCenterDiff d B lev (deltaCoord d k (lev k) g) y u
              = (2 / hScale (lev k)) *
                ∑ c : Fin (2 ^ lev k), (∑ w : Fin 3, weightStep w *
                  mixedCenterDiff d B lev g
                    (Function.update y k
                      (dyadicMid (lev k) (c : ℕ) + shiftStep w * (hScale (lev k) / 2))) u)
                  * tentV (lev k) (c : ℕ) (y k) :=
            hsubst k B hkB g y u h0 h1
          rw [hsub_u]
          simp only [hjoin k B hkB g y u, hcardI, hprodH, hprodc]
          have hcgen : ∀ (a h P S T Q : ℝ), h ≠ 0 → P ≠ 0 →
              ((2 * a) * S) / (h * P) * (T * Q) = ((a * (2 / h)) * S / P) * (T * Q) := by
            intro a h P S T Q hh hP
            field_simp
          have hstep : ∀ c : Fin (2 ^ lev k),
              ((2 * (2 : ℝ) ^ B.card) * (∑ w : Fin 3, weightStep w * mixedCenterDiff d B lev g
                  (Function.update y k
                    (dyadicMid (lev k) (c : ℕ) + shiftStep w * (hScale (lev k) / 2))) u)) /
                (hScale (lev k) * (∏ j ∈ B, hScale (lev j))) *
                (tentV (lev k) (c : ℕ) (y k) * (∏ j ∈ B, tentV (lev j) (u j) (y j)))
              = ((2 : ℝ) ^ B.card * (2 / hScale (lev k)) *
                  (∑ w : Fin 3, weightStep w * mixedCenterDiff d B lev g
                    (Function.update y k
                      (dyadicMid (lev k) (c : ℕ) + shiftStep w * (hScale (lev k) / 2))) u) /
                  (∏ j ∈ B, hScale (lev j))) *
                (tentV (lev k) (c : ℕ) (y k) * (∏ j ∈ B, tentV (lev j) (u j) (y j))) := by
            intro c
            exact hcgen _ _ _ _ _ _ hhne hPne
          rw [Finset.sum_congr rfl (fun c (_ : c ∈ Finset.univ) => hstep c)]
          have hgen2 : ∀ {ι : Type} [Fintype ι] (a b P Q : ℝ) (S T : ι → ℝ),
              (∑ c, (a * b) * S c / P * (T c * Q)) = a * (b * ∑ c, S c * T c) / P * Q := by
            intro ι _ a b P Q S T
            have hs : (∑ c, (a * b) * S c / P * (T c * Q))
                = ∑ c, (a * (b * (S c * T c)) / P) * Q :=
              Finset.sum_congr rfl (fun c _ => by ring_nf)
            rw [hs]
            simp only [div_eq_mul_inv]
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
          exact (hgen2 ((2 : ℝ) ^ B.card) (2 / hScale (lev k))
            (∏ j ∈ B, hScale (lev j)) (∏ j ∈ B, tentV (lev j) (u j) (y j))
            (fun c : Fin (2 ^ lev k) => ∑ w : Fin 3, weightStep w * mixedCenterDiff d B lev g
              (Function.update y k
                (dyadicMid (lev k) (c : ℕ) + shiftStep w * (hScale (lev k) / 2))) u)
            (fun c : Fin (2 ^ lev k) => tentV (lev k) (c : ℕ) (y k))).symm
        refine hL.trans ?_
        refine (Finset.sum_congr rfl (fun u hu => hper u hu)).trans ?_
        rw [hR]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        exact Fin.sum_univ_eq_sum_range (fun c : ℕ =>
          ((2 : ℝ) ^ (insert k B).card *
              mixedCenterDiff d (insert k B) lev g y (Function.update u k c)) /
            (∏ j ∈ insert k B, hScale (lev j)) *
            (∏ j ∈ insert k B, tentV (lev j) ((Function.update u k c) j) (y j))) (2 ^ lev k)
      rw [hfoldcmp (List.finRange d) a s (List.nodup_finRange d) (by simp) ha g]
      rw [ih (fun k hk => hBA (Finset.mem_insert_of_mem hk)) (deltaCoord d a (lev a) g) y
        (fun k hk => hcond k (Finset.mem_insert_of_mem hk))]
      exact hpeel a s ha g y (fun k hk => hcond k (Finset.mem_insert_of_mem hk))
        (hcond a (Finset.mem_insert_self a s)).1 (hcond a (Finset.mem_insert_self a s)).2
  have hsub : tentExpansion d A lev f (fun k => if k ∈ A then x k else epsVal eps k)
      (fun k => if k ∈ A then x k else epsVal eps k) =
      tentExpansion d A lev f (epsVal eps) x := by
    set L : Fin d → ℝ := fun k => if k ∈ A then x k else epsVal eps k with hL
    have hLoff : ∀ k : Fin d, k ∉ A → L k = epsVal eps k := by
      intro k hk
      rw [hL]
      simp [hk]
    have hLon : ∀ k : Fin d, k ∈ A → L k = x k := by
      intro k hk
      rw [hL]
      simp [hk]
    unfold tentExpansion
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have h1 : mixedCenterDiff d A lev f L (fun k => (a k).val) =
        mixedCenterDiff d A lev f (epsVal eps) (fun k => (a k).val) := by
      unfold mixedCenterDiff
      refine Finset.sum_congr rfl (fun ν _ => ?_)
      have hfun : ∀ (b : Fin d → ℕ),
          (fun k : Fin d => if k ∈ A then
              dyadicMid (lev k) (b k) + shiftStep (ν k) * (hScale (lev k) / 2) else L k) =
          (fun k : Fin d => if k ∈ A then
              dyadicMid (lev k) (b k) + shiftStep (ν k) * (hScale (lev k) / 2) else epsVal eps k) := by
        intro b
        funext k
        by_cases hk : k ∈ A
        · simp only [hk, if_true]
        · rw [if_neg hk, if_neg hk, hLoff k hk]
      rw [hfun]
    have h2 : (∏ k ∈ A, tentV (lev k) (a k).val (L k)) =
        (∏ k ∈ A, tentV (lev k) (a k).val (x k)) := by
      refine Finset.prod_congr rfl (fun k hk => ?_)
      rw [hLon k hk]
    rw [h1, h2]
  have hy : ∀ k ∈ A, 0 ≤ (fun k : Fin d => if k ∈ A then x k else epsVal eps k) k ∧
      (fun k : Fin d => if k ∈ A then x k else epsVal eps k) k ≤ 1 := by
    intro k hk
    simp only [hk, if_true]
    exact ⟨(Set.mem_Icc.mp hx).1 k, (Set.mem_Icc.mp hx).2 k⟩
  exact (hfold A (subset_refl A) f _ hy).trans hsub
  /- @proof-region region.target-node.session.c2d14e91932bc785 end -/

end

end Statlib.Imported

