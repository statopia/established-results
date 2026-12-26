import Lean
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Vocabulary
import ProverJobs.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Base

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman

namespace PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_16eda4be_78ce_4d74_9cb2_5e36fc046be7.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

set_option autoImplicit false in
theorem statopia_math_node_1675110150_78327e92 : ∀ (L s : ℕ) (hL : 0 < L) (hsPos : 1 ≤ s) (hsLe : s ≤ L)
    (x : Fin L → ℝ),
    ∃ (N : ℕ) (w : Fin N → ℝ) (v : Fin N → Fin L → ℝ),
      0 < N ∧
      (∀ i : Fin N, 0 ≤ w i) ∧
      (∑ i : Fin N, w i) = 1 ∧
      x = (∑ i : Fin N, w i • v i) ∧
      (∀ i : Fin N,
        (sisVIVESupport (v i)).card ≤ s ∧
        sisVIVESupport (v i) ⊆ sisVIVESupport x ∧
        sisVIVEL1 (v i) = sisVIVEL1 x ∧
        ‖v i‖ ≤ max ‖x‖ (sisVIVEL1 x / (s : ℝ))) := by
  /- @proof-region region.external.30a963cdc23ea4a1cfd7559989650bad begin -/
  classical
  intro L s hL hsPos hsLe x
  let a := max ‖x‖ (sisVIVEL1 x / (s : ℝ))
  let m := sisVIVEL1 x
  have ha : 0 ≤ a := (norm_nonneg x).trans (le_max_left _ _)
  have hsR : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hma : m ≤ (s : ℝ) * a := by
    have h : m / (s : ℝ) ≤ a := le_max_right _ _
    have := (div_le_iff₀ hsR).mp h
    rwa [mul_comm] at this
  let P : Set (Fin L → ℝ) := {u | (∀ j, 0 ≤ u j ∧ u j ≤ a) ∧
    (∀ j, x j = 0 → u j = 0) ∧ (∑ j, u j) = m}
  let G : Set (Fin L → ℝ) := {u | u ∈ P ∧ (sisVIVESupport u).card ≤ s}
  let I (u : Fin L → ℝ) := Finset.univ.filter (fun j => 0 < u j ∧ u j < a)
  have hI (u : Fin L → ℝ) (j : Fin L) : j ∈ I u ↔ 0 < u j ∧ u j < a := by
    simp [I]
  have hS (u : Fin L → ℝ) (j : Fin L) : j ∈ sisVIVESupport u ↔ u j ≠ 0 := by
    simp [sisVIVESupport]
  have hsmall (u : Fin L → ℝ) (hu : u ∈ P)
      (hone : ∀ i ∈ I u, ∀ j ∈ I u, i = j) : u ∈ G := by
    obtain ⟨hb, hzero, hsum⟩ := hu
    refine ⟨⟨hb, hzero, hsum⟩, ?_⟩
    let S := sisVIVESupport u
    change S.card ≤ s
    have hsat (T : Finset (Fin L)) (hTS : T ⊆ S) (hTI : ∀ j ∈ T, j ∉ I u) :
        ∑ j ∈ T, u j = (T.card : ℝ) * a := by
      calc
        ∑ j ∈ T, u j = ∑ _j ∈ T, a := by
          apply Finset.sum_congr rfl
          intro j hj
          have hp : 0 < u j := lt_of_le_of_ne (hb j).1 ((hS u j).mp (hTS hj)).symm
          by_contra hne
          exact hTI j hj ((hI u j).mpr ⟨hp, lt_of_le_of_ne (hb j).2 hne⟩)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle (T : Finset (Fin L)) : ∑ j ∈ T, u j ≤ m := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j _ => Finset.mem_univ j)
        (fun j _ _ => (hb j).1)
    by_cases hap : 0 < a
    · by_contra hn
      have hlt : s < S.card := by omega
      by_cases hex : ∃ i, i ∈ I u
      · obtain ⟨i, hi⟩ := hex
        have hip := ((hI u i).mp hi).1
        have hiS : i ∈ S := (hS u i).mpr (ne_of_gt hip)
        have hc : s ≤ (S.erase i).card := by rw [Finset.card_erase_of_mem hiS]; omega
        have hcomp := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ ((S.erase i).card : ℝ) by
          exact_mod_cast hc) ha
        have he := Finset.sum_erase_add S u hiS
        rw [hsat (S.erase i) (Finset.erase_subset _ _) (fun j hj hjI =>
          (Finset.mem_erase.mp hj).1 (hone j hjI i hi))] at he
        have := hle S
        linarith
      · have hcomp := mul_lt_mul_of_pos_right (show (s : ℝ) < (S.card : ℝ) by
          exact_mod_cast hlt) hap
        have he := hsat S (fun _ hj => hj) (fun j hj hjI => hex ⟨j, hjI⟩)
        have := hle S
        linarith
    · have haz : a = 0 := le_antisymm (le_of_not_gt hap) ha
      have hSe : S = ∅ := by
        ext j
        have hj : u j = 0 := le_antisymm (haz ▸ (hb j).2) (hb j).1
        simp [S, hS, hj]
      simp [hSe]
  have hsplit (u : Fin L → ℝ) (hu : u ∈ P) (i j : Fin L)
      (hi : i ∈ I u) (hj : j ∈ I u) (hij : i ≠ j) :
      ∃ p q : Fin L → ℝ, ∃ c d : ℝ, p ∈ P ∧ q ∈ P ∧
        (I p).card < (I u).card ∧ (I q).card < (I u).card ∧
        0 ≤ c ∧ 0 ≤ d ∧ c + d = 1 ∧ c • p + d • q = u := by
    obtain ⟨hb, hzero, hsum⟩ := hu
    let D (b c k : Fin L) : ℝ := (if k = b then 1 else 0) - (if k = c then 1 else 0)
    let δ (b c : Fin L) := min (a - u b) (u c)
    let step (b c : Fin L) (k : Fin L) := u k + δ b c * D b c k
    have hδ (b c : Fin L) (hbi : b ∈ I u) (hci : c ∈ I u) : 0 < δ b c := by
      exact lt_min (by have := ((hI u b).mp hbi).2; linarith) ((hI u c).mp hci).1
    have hstep (b c : Fin L) (hbi : b ∈ I u) (hci : c ∈ I u) (hbc : b ≠ c) :
        step b c ∈ P ∧ (I (step b c)).card < (I u).card := by
      let t := δ b c
      let p := step b c
      have ht : 0 ≤ t := (hδ b c hbi hci).le
      have ht₁ : t ≤ a - u b := min_le_left _ _
      have ht₂ : t ≤ u c := min_le_right _ _
      have hpb : p b = u b + t := by simp [p, step, t, D, hbc]
      have hpc : p c = u c - t := by simp [p, step, t, D, hbc.symm, sub_eq_add_neg]
      have hpk (k : Fin L) (hkb : k ≠ b) (hkc : k ≠ c) : p k = u k := by
        simp [p, step, D, hkb, hkc]
      change p ∈ P ∧ (I p).card < (I u).card
      constructor
      · refine ⟨?_, ?_, ?_⟩
        · intro k
          by_cases hkb : k = b
          · subst k
            rw [hpb]
            have := (hb b).1
            constructor <;> linarith
          · by_cases hkc : k = c
            · subst k
              rw [hpc]
              have := (hb c).2
              constructor <;> linarith
            · rw [hpk k hkb hkc]
              exact hb k
        · intro k hk
          have hkz := hzero k hk
          have hki : k ∉ I u := fun h => (ne_of_gt ((hI u k).mp h).1) hkz
          exact (hpk k (fun h => hki (h ▸ hbi)) (fun h => hki (h ▸ hci))).trans hkz
        · change (∑ k : Fin L, (u k + t * D b c k)) = m
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
          simp [D, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      · apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        constructor
        · intro k hk
          by_cases hkb : k = b
          · exact hkb.symm ▸ hbi
          · by_cases hkc : k = c
            · exact hkc.symm ▸ hci
            · rw [hI, ← hpk k hkb hkc]
              exact (hI p k).mp hk
        · intro heq
          rcases le_total (a - u b) (u c) with h | h
          · have htb : t = a - u b := min_eq_left h
            have hpbi := ((hI p b).mp (heq.symm ▸ hbi)).2
            linarith
          · have htc : t = u c := min_eq_right h
            have hpci := ((hI p c).mp (heq.symm ▸ hci)).1
            linarith
    obtain ⟨hp, hpc⟩ := hstep i j hi hj hij
    obtain ⟨hq, hqc⟩ := hstep j i hj hi hij.symm
    let T := δ i j + δ j i
    have hT : 0 < T := add_pos (hδ i j hi hj) (hδ j i hj hi)
    refine ⟨step i j, step j i, δ j i / T, δ i j / T, hp, hq, hpc, hqc,
      div_nonneg (hδ j i hj hi).le hT.le, div_nonneg (hδ i j hi hj).le hT.le, ?_, ?_⟩
    · field_simp [ne_of_gt hT]
      change δ j i + δ i j = δ i j + δ j i
      ring
    · funext k
      change δ j i / T * (u k + δ i j * D i j k) +
        δ i j / T * (u k + δ j i * D j i k) = u k
      have hflip : D j i k = -D i j k := by dsimp [D]; ring
      rw [hflip]
      field_simp [ne_of_gt hT]
      dsimp only [T]
      ring
  have hd (n : ℕ) (u : Fin L → ℝ) (hn : (I u).card = n) (hu : u ∈ P) :
      u ∈ convexHull ℝ G := by
    induction n using Nat.strong_induction_on generalizing u with
    | h n ih =>
      by_cases hone : ∀ i ∈ I u, ∀ j ∈ I u, i = j
      · exact subset_convexHull ℝ G (hsmall u hu hone)
      · push_neg at hone
        obtain ⟨i, hi, j, hj, hij⟩ := hone
        obtain ⟨p, q, c, d, hp, hq, hpc, hqc, hc, hd, hcd, heq⟩ := hsplit u hu i j hi hj hij
        have hpG := ih _ (hpc.trans_eq hn) p rfl hp
        have hqG := ih _ (hqc.trans_eq hn) q rfl hq
        rw [← heq]
        exact convex_convexHull ℝ G hpG hqG hc hd hcd
  let z : Fin L → ℝ := fun j => |x j|
  have hz : z ∈ P := by
    refine ⟨fun j => ⟨abs_nonneg _, ?_⟩, ?_, rfl⟩
    · have hxnorm := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp (le_refl ‖x‖) j
      exact (by simpa only [Real.norm_eq_abs] using hxnorm : |x j| ≤ ‖x‖).trans
        (le_max_left _ _)
    · intro j hj
      simp [z, hj]
  have hzG := hd _ z rfl hz
  obtain ⟨ι, hι, w, u, hw, hw1, huG, hwu⟩ := mem_convexHull_iff_exists_fintype.mp hzG
  letI : Fintype ι := hι
  let N := Fintype.card ι
  let e : Fin N ≃ ι := (Fintype.equivFin ι).symm
  have hN : 0 < N := Fintype.card_pos_iff.mpr (by
    by_contra hn
    letI : IsEmpty ι := ⟨fun i => hn ⟨i⟩⟩
    simp at hw1)
  let f (j : Fin L) : ℝ := if x j < 0 then -1 else 1
  let v (k : Fin N) (j : Fin L) := f j * u (e k) j
  have habs (j : Fin L) (t : ℝ) (ht : 0 ≤ t) : |f j * t| = t := by
    by_cases h : x j < 0 <;> simp [f, h, abs_of_nonneg ht]
  have hr (j : Fin L) : f j * z j = x j := by
    by_cases h : x j < 0
    · simp [f, z, h, abs_of_neg h]
    · simp [f, z, h, abs_of_nonneg (le_of_not_gt h)]
  have hcomb : (∑ k : Fin N, w (e k) • u (e k)) = z :=
    (e.sum_comp (fun k => w k • u k)).trans hwu
  refine ⟨N, fun k => w (e k), v, hN, fun k => hw (e k),
    (e.sum_comp w).trans hw1, ?_, ?_⟩
  · funext j
    have hj := congrFun hcomb j
    rw [Finset.sum_apply] at hj ⊢
    calc
      x j = f j * z j := (hr j).symm
      _ = f j * (∑ k : Fin N, w (e k) * u (e k) j) := by rw [← hj]; rfl
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        change f j * (w (e k) * u (e k) j) = w (e k) * (f j * u (e k) j)
        ring
  · intro k
    obtain ⟨⟨hb, hzero, hsum⟩, hc⟩ := huG (e k)
    have hvabs (j : Fin L) : |v k j| = u (e k) j := habs j _ (hb j).1
    have hvs : sisVIVESupport (v k) = sisVIVESupport (u (e k)) := by
      ext j
      rw [hS, hS, ← abs_ne_zero (a := v k j), hvabs]
    refine ⟨hvs ▸ hc, ?_, ?_, ?_⟩
    · rw [hvs]
      intro j hj
      exact (hS x j).mpr (fun hx => (hS (u (e k)) j).mp hj (hzero j hx))
    · simpa only [sisVIVEL1, hvabs] using hsum
    · apply (pi_norm_le_iff_of_nonneg ha).mpr
      intro j
      rw [Real.norm_eq_abs, hvabs]
      exact (hb j).2
  /- @proof-region region.external.30a963cdc23ea4a1cfd7559989650bad end -/

end Statlib.Imported

