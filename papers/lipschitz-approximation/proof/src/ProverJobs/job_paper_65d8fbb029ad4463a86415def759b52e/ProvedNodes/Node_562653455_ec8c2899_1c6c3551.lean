import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_1517503582_c9f86add_0f61a6f2
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_160751472_efab9295_a79b848b
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3032003639_d84ac981_252a0dd1
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3189191686_2727283d_7ea5972e
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3353083403_2932e544_476602db

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e





open scoped BigOperators Topology
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_562653455_ec8c2899 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ) (hs : 0 < s) (B : ℝ) (hB : 0 ≤ B)
    (f : (Fin d → ℝ) → ℝ) (hf : Statlib.Imported.IntermediateMixed.MemHolderWithin d s B f)
    (h : Fin d → ℝ) (hh : ∀ k : Fin d, 0 < h k ∧ h k ≤ 1)
    (x0 : Fin d → ℝ) (hx0 : ∀ k : Fin d, h k / 2 ≤ x0 k ∧ x0 k ≤ 1 - h k / 2)
    (gamma : Fin d → ℝ) (hgamma : ∀ k : Fin d, 0 ≤ gamma k ∧ gamma k ≤ 2)
    (hgammas : (∑ k : Fin d, gamma k) < s)
    (hfrac : (Finset.univ.filter (fun k : Fin d => 0 < gamma k ∧ gamma k < 2)).card ≤ 1),
    |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k) := by
  /- @proof-region region.target-node.session.f0b25f636416818a begin -/
  intro d hd s hs B hB f hf h hh x0 hx0 gamma hgamma hgammas hfrac
  classical
  have hfrac_uniq : ∀ k l : Fin d, 0 < gamma k → gamma k < 2 → 0 < gamma l → gamma l < 2 → k = l := by
    set F : Finset (Fin d) :=
      Finset.univ.filter (fun k : Fin d => 0 < gamma k ∧ gamma k < 2) with hF
    have hF1 : F.card ≤ 1 := by
      rw [hF]
      exact hfrac
    intro k l hk1 hk2 hl1 hl2
    by_contra hne
    have hkF : k ∈ F := by
      rw [hF]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hk1, hk2⟩
    have hlF : l ∈ F := by
      rw [hF]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hl1, hl2⟩
    have hsub : insert k ({l} : Finset (Fin d)) ⊆ F := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hkF
      · simp only [Finset.mem_singleton] at hx'
        rw [hx']
        exact hlF
    have hcard : (insert k ({l} : Finset (Fin d))).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
    have hle : (insert k ({l} : Finset (Fin d))).card ≤ F.card := Finset.card_le_card hsub
    omega

  obtain ⟨hC1, -, hcube, -, hcorner, -, -, -⟩ :=
    statopia_math_node_3353083403_2932e544 d hd s hs B hB f h hh x0 hx0 gamma
  set S : Finset (Fin d) := Finset.univ.filter (fun k => gamma k = 2) with hS
  set J : Finset (Fin d) := Finset.univ.filter (fun k => gamma k ≠ 2) with hJ
  have hmemS : ∀ k : Fin d, k ∈ S ↔ gamma k = 2 := by intro k; rw [hS]; simp
  have hmemJ : ∀ k : Fin d, k ∈ J ↔ gamma k ≠ 2 := by intro k; rw [hJ]; simp
  have hSJ : Disjoint S J := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact (hmemJ k).1 hk' ((hmemS k).1 hk)
  have hunion : S ∪ J = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_univ, hmemS k, hmemJ k]
    tauto
  set M : ℝ := (2 : ℝ) ^ d * B * ∏ k ∈ J, (h k) ^ (gamma k) with hM
  have hMnonneg : 0 ≤ M := by
    rw [hM]
    have h1 : (0 : ℝ) ≤ ∏ k ∈ J, (h k) ^ (gamma k) :=
      Finset.prod_nonneg (fun k _ => Real.rpow_nonneg (le_of_lt (hh k).1) _)
    exact mul_nonneg (mul_nonneg (by positivity) hB) h1
  have hSsum : (∑ k ∈ S, gamma k) = ((2 * S.card : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun k hk => (hmemS k).1 hk)]
    simp only [Finset.sum_const, nsmul_eq_mul]
    push_cast
    ring
  have hScard : ((2 * S.card : ℕ) : ℝ) < s := by
    rw [← hSsum]
    exact lt_of_le_of_lt
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun k _ _ => (hgamma k).1)) hgammas
  have hN : 2 * S.card ≤ Statlib.Imported.IntermediateMixed.smoothOrder s := by
    have h1 : ((2 * S.card : ℕ) : ℝ) < (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) + 1 := by
      have h2 : s ≤ (Statlib.Imported.IntermediateMixed.smoothOrder s : ℝ) + 1 := hC1.2.2
      linarith
    have h2 : ((2 * S.card : ℕ) : ℝ) < ((Statlib.Imported.IntermediateMixed.smoothOrder s + 1 : ℕ) : ℝ) := by
      push_cast
      push_cast at h1
      linarith
    have h3 : 2 * S.card < Statlib.Imported.IntermediateMixed.smoothOrder s + 1 := by exact_mod_cast h2
    omega
  have hfN : ContDiffOn ℝ (((2 * S.card : ℕ) : ℕ∞) : WithTop ℕ∞) f (Statlib.Imported.IntermediateMixed.unitCube d) := by
    have hle1 : ((2 * S.card : ℕ) : ℕ∞) ≤ ((Statlib.Imported.IntermediateMixed.smoothOrder s : ℕ) : ℕ∞) := by
      exact_mod_cast hN
    exact hf.1.of_le (WithTop.coe_le_coe.2 hle1)
  have hg1 : ∀ x ∈ ({x0} : Set (Fin d → ℝ)), ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S ∪ J → |y k - x k| ≤ |h k| / 2) →
      (∀ k : Fin d, k ∉ S ∪ J → y k = x k) → y ∈ Statlib.Imported.IntermediateMixed.unitCube d := by
    intro x hx y hy _
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine hcube y ?_
    intro k
    have hk : k ∈ S ∪ J := by rw [hunion]; exact Finset.mem_univ k
    have h1 := hy k hk
    rwa [abs_of_pos (hh k).1] at h1
  have hg2 : ∀ x ∈ ({x0} : Set (Fin d → ℝ)), ∀ y : Fin d → ℝ,
      (∀ k : Fin d, k ∈ S → |y k - x k| ≤ |h k| / 2) →
      (∀ k : Fin d, k ∉ S → y k = x k) →
      |Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList
          (fun z : Fin d → ℝ =>
            Statlib.Imported.IntermediateMixed.mixedPartialWithin d (fun k : Fin d => if k ∈ S then (2 : ℕ) else 0) f z) y| ≤ M := by
    intro x hx y hy hoff
    rw [Set.mem_singleton_iff] at hx
    subst hx
    have hcrude : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ) (base : Fin d → ℝ) (C : ℝ),
        l.Nodup →
        (∀ z : Fin d → ℝ, (∀ k, k ∈ l → |z k - base k| ≤ h k / 2) →
          (∀ k, k ∉ l → z k = base k) → |g z| ≤ C) →
        |Statlib.Imported.IntermediateMixed.iterHolderDelta h l g base| ≤ 2 ^ l.length * C := by
      intro l
      induction l with
      | nil =>
          intro g base C _ hC
          have h0 : |g base| ≤ C := hC base (by simp) (by simp)
          simpa using h0
      | cons j l ih =>
          intro g base C hnd hC
          obtain ⟨hj, hlnd⟩ := List.nodup_cons.mp hnd
          have hincl : ∀ (base' : Fin d → ℝ), (∀ k, k ≠ j → base' k = base k) →
              |base' j - base j| ≤ h j / 2 →
              (∀ z : Fin d → ℝ, (∀ k, k ∈ l → |z k - base' k| ≤ h k / 2) →
                (∀ k, k ∉ l → z k = base' k) → |g z| ≤ C) := by
            intro base' hoff' hjb z hz hzo
            refine hC z ?_ ?_
            · intro k hk
              rcases List.mem_cons.mp hk with h_eq | hk'
              · rw [h_eq]
                have h1 : z j = base' j := hzo j hj
                rw [h1]
                exact hjb
              · have hkj : k ≠ j := by rintro rfl; exact hj hk'
                have hzk := hz k hk'
                rwa [hoff' k hkj] at hzk
            · intro k hk
              have hkj : k ≠ j := by rintro rfl; exact hk (by simp)
              have hkl : k ∉ l := by intro h; exact hk (by simp [h])
              rw [hzo k hkl, hoff' k hkj]
          set s : Fin d → ℝ := (h j / 2) • (Pi.single j (1 : ℝ) : Fin d → ℝ) with hs
          have hs0 : ∀ k, k ≠ j → s k = 0 := by
            intro k hk; simp [hs, Pi.single_eq_of_ne hk]
          have hsj : s j = h j / 2 := by simp [hs]
          have hhpos : 0 < h j / 2 := by have := (hh j).1; linarith
          have h0 := ih g base C hlnd
            (hincl base (fun k _ => rfl) (by rw [sub_self, abs_zero]; linarith [hhpos]))
          have hm := ih g (base - s) C hlnd (hincl (base - s)
            (fun k hk => by simp [Pi.sub_apply, hs0 k hk])
            (by have h1 : (base - s) j - base j = -(h j / 2) := by
                  simp [Pi.sub_apply, hsj]
                rw [h1, abs_neg, abs_of_pos hhpos]))
          have hp := ih g (base + s) C hlnd (hincl (base + s)
            (fun k hk => by simp [Pi.add_apply, hs0 k hk])
            (by have h1 : (base + s) j - base j = h j / 2 := by
                  simp [Pi.add_apply, hsj]
                rw [h1, abs_of_pos hhpos]))
          have hunfold : Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) base
              = Statlib.Imported.IntermediateMixed.iterHolderDelta h l g base - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l g (base - s)
                - (1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l g (base + s) := by
            simp [Statlib.Imported.IntermediateMixed.holderDelta, hs]
          have htri : ∀ A B Cc : ℝ, |A - B - Cc| ≤ |A| + |B| + |Cc| := by
            intro A B Cc
            rw [show A - B - Cc = A + -B + -Cc by ring]
            calc |A + -B + -Cc| ≤ |A + -B| + |-Cc| := abs_add_le _ _
              _ ≤ (|A| + |-B|) + |-Cc| := by
                  have h2 := abs_add_le A (-B)
                  linarith
              _ = |A| + |B| + |Cc| := by rw [abs_neg, abs_neg]
          have hb := htri (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g base)
            ((1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l g (base - s))
            ((1 / 2) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l g (base + s))
          have hB1 : |(1 / 2 : ℝ) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l g (base - s)|
              ≤ (1 / 2) * (2 ^ l.length * C) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul_of_nonneg_left hm (by norm_num)
          have hB2 : |(1 / 2 : ℝ) * Statlib.Imported.IntermediateMixed.iterHolderDelta h l g (base + s)|
              ≤ (1 / 2) * (2 ^ l.length * C) := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            exact mul_le_mul_of_nonneg_left hp (by norm_num)
          have hgoal : |Statlib.Imported.IntermediateMixed.iterHolderDelta h (j :: l) g base|
              ≤ 2 ^ l.length * C + (1 / 2) * (2 ^ l.length * C)
                + (1 / 2) * (2 ^ l.length * C) := by
            have hiter : Statlib.Imported.IntermediateMixed.iterHolderDelta h (j :: l) g base
                = Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.iterHolderDelta h l g) base := rfl
            rw [hiter, hunfold]
            linarith [hb, h0, hB1, hB2]
          have hpow : 2 ^ l.length * C + (1 / 2) * (2 ^ l.length * C)
                + (1 / 2) * (2 ^ l.length * C) = 2 ^ (l.length + 1) * C := by
            rw [pow_succ]; ring
          exact hgoal.trans_eq hpow
    let w : Fin d → ℕ := fun k => if k ∈ S then 2 else 0
    have hwS : ∀ k : Fin d, k ∈ S → w k = 2 := by
      intro k hk
      show (if k ∈ S then (2 : ℕ) else 0) = 2
      rw [if_pos hk]
    have hwJ : ∀ k : Fin d, k ∉ S → w k = 0 := by
      intro k hk
      show (if k ∈ S then (2 : ℕ) else 0) = 0
      rw [if_neg hk]
    have hw_sum : (∑ k : Fin d, (w k : ℝ)) = ∑ k ∈ S, gamma k := by
      have h1 : (∑ k ∈ S, (w k : ℝ)) = ∑ k : Fin d, (w k : ℝ) := by
        refine Finset.sum_subset (Finset.subset_univ S) ?_
        intro k _ hk
        rw [hwJ k hk]
        simp
      rw [← h1]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [hwS k hk, (hmemS k).1 hk]
      norm_num
    have hw_sum_lt : (∑ k : Fin d, (w k : ℝ)) < s := by
      rw [hw_sum]
      exact lt_of_le_of_lt
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun k _ _ => (hgamma k).1)) hgammas
    have hwNat : (∑ k : Fin d, w k) ≤ Statlib.Imported.IntermediateMixed.smoothOrder s := by
      have hcast : ((∑ k : Fin d, w k : ℕ) : ℝ) = (∑ k : Fin d, (w k : ℝ)) := by
        push_cast
        ring
      have h1 : ((∑ k : Fin d, w k : ℕ) : ℝ) < ((Statlib.Imported.IntermediateMixed.smoothOrder s + 1 : ℕ) : ℝ) := by
        rw [hcast]
        push_cast
        linarith [hC1.2.2, hw_sum_lt]
      have h2 : (∑ k : Fin d, w k) < Statlib.Imported.IntermediateMixed.smoothOrder s + 1 := by exact_mod_cast h1
      omega
    have hpoint : ∀ z : Fin d → ℝ, (∀ k : Fin d, |z k - x k| ≤ h k / 2) →
        |Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z| ≤ B := by
      intro z hz
      exact hf.2.1 w hwNat z (hcube z hz)
    have hD2 : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ) (pt : Fin d → ℝ), l.Nodup →
        Statlib.Imported.IntermediateMixed.iterHolderDelta h l u pt = Statlib.Imported.IntermediateMixed.iterHolderDelta h l.toFinset.toList u pt :=
      (statopia_math_node_3032003639_d84ac981 d hd h).2.1
    have hDcomm : ∀ (j k : Fin d) (u : (Fin d → ℝ) → ℝ),
        Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.holderDelta h k u) = Statlib.Imported.IntermediateMixed.holderDelta h k (Statlib.Imported.IntermediateMixed.holderDelta h j u) :=
      (statopia_math_node_3032003639_d84ac981 d hd h).2.2.2.2.2.2.2.1
    by_cases hfc : ∃ l : Fin d, 0 < gamma l ∧ gamma l < 2
    · obtain ⟨ell, hq_pos, hq_lt⟩ := hfc
      have hellS : ell ∉ S := by
        intro h
        have h2 : gamma ell = 2 := (hmemS ell).1 h
        linarith
      have hellJ : ell ∈ J := (hmemJ ell).2 (by intro hge; linarith)
      have hzero : ∀ k ∈ J.erase ell, gamma k = 0 := by
        intro k hk
        have hkJ : k ∈ J := Finset.mem_of_mem_erase hk
        have hkne : k ≠ ell := Finset.ne_of_mem_erase hk
        have hkne2 : gamma k ≠ 2 := (hmemJ k).1 hkJ
        rcases lt_or_eq_of_le (hgamma k).1 with hlt | heq
        · exact absurd (hfrac_uniq k ell hlt (lt_of_le_of_ne (hgamma k).2 hkne2) hq_pos hq_lt) hkne
        · exact heq.symm
      have hprodJ : (∏ k ∈ J, (h k) ^ (gamma k)) = (h ell) ^ (gamma ell) := by
        rw [← Finset.insert_erase hellJ]
        rw [Finset.prod_insert (Finset.notMem_erase ell J)]
        have h1 : (∏ k ∈ J.erase ell, (h k) ^ (gamma k)) = 1 := by
          refine Finset.prod_eq_one ?_
          intro k hk
          rw [hzero k hk]
          simp
        rw [h1, mul_one]
      have hst : ∀ z : Fin d → ℝ,
          (∀ k : Fin d, k ∈ (J.erase ell).toList → |z k - y k| ≤ h k / 2) →
          (∀ k : Fin d, k ∉ (J.erase ell).toList → z k = y k) →
          |Statlib.Imported.IntermediateMixed.holderDelta h ell (fun z' => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z') z|
            ≤ B * (h ell) ^ (gamma ell) := by
        intro z hz hzo
        have hzell : z ell = x ell := by
          have h1 : ell ∉ (J.erase ell).toList := by simp
          rw [hzo ell h1, hoff ell hellS]
        have hyz : ∀ k : Fin d, |z k - x k| ≤ h k / 2 := by
          intro k
          by_cases hk : k ∈ J.erase ell
          · have h1 : k ∈ (J.erase ell).toList := by simpa using hk
            have hzk := hz k h1
            have hyk : y k = x k :=
              hoff k (fun hge => (hmemJ k).1 (Finset.mem_of_mem_erase hk) ((hmemS k).1 hge))
            rwa [hyk] at hzk
          · have h1 : k ∉ (J.erase ell).toList := by simpa using hk
            rw [hzo k h1]
            by_cases hkS : k ∈ S
            · have h2 := hy k hkS
              rwa [abs_of_pos (hh k).1] at h2
            · rw [hoff k hkS, sub_self, abs_zero]
              linarith [(hh k).1]
        have hyell : h ell / 2 ≤ z ell ∧ z ell ≤ 1 - h ell / 2 := by
          rw [hzell]
          exact hx0 ell
        have hws : (∑ k : Fin d, (w k : ℝ)) + gamma ell < s := by
          rw [hw_sum]
          have hins : (∑ k ∈ S, gamma k) + gamma ell = ∑ k ∈ insert ell S, gamma k := by
            rw [Finset.sum_insert hellS]; ring
          rw [hins]
          exact lt_of_le_of_lt
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert ell S))
              (fun k _ _ => (hgamma k).1)) hgammas
        exact statopia_math_node_3189191686_2727283d d hd s hs B hB f hf h hh x hx0
          w ell (gamma ell) hq_pos hq_lt hws z hyz hyell
      have hc := hcrude (J.erase ell).toList
        (fun z => Statlib.Imported.IntermediateMixed.holderDelta h ell (fun z' => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z') z) y
        (B * (h ell) ^ (gamma ell)) (J.erase ell).nodup_toList hst
      have hnodup : (ell :: (J.erase ell).toList).Nodup := by
        rw [List.nodup_cons]
        refine ⟨?_, (J.erase ell).nodup_toList⟩
        intro hmem
        simp at hmem
      have htofinset : (ell :: (J.erase ell).toList).toFinset = J := by
        simp [Finset.insert_erase hellJ]
      have hlist : Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList (fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z) y
          = Statlib.Imported.IntermediateMixed.iterHolderDelta h (ell :: (J.erase ell).toList)
              (fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z) y := by
        rw [hD2 (ell :: (J.erase ell).toList) _ y hnodup, htofinset]
      have hcomm : ∀ (l : List (Fin d)) (u : (Fin d → ℝ) → ℝ),
          Statlib.Imported.IntermediateMixed.holderDelta h ell (Statlib.Imported.IntermediateMixed.iterHolderDelta h l u) = Statlib.Imported.IntermediateMixed.iterHolderDelta h l (Statlib.Imported.IntermediateMixed.holderDelta h ell u) := by
        intro l
        induction l with
        | nil => intro u; rfl
        | cons j l ih =>
            intro u
            show Statlib.Imported.IntermediateMixed.holderDelta h ell (Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.iterHolderDelta h l u))
                = Statlib.Imported.IntermediateMixed.holderDelta h j (Statlib.Imported.IntermediateMixed.iterHolderDelta h l (Statlib.Imported.IntermediateMixed.holderDelta h ell u))
            rw [hDcomm ell j, ih u]
      have hrel : Statlib.Imported.IntermediateMixed.iterHolderDelta h J.toList (fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z) y
          = Statlib.Imported.IntermediateMixed.iterHolderDelta h (J.erase ell).toList
              (fun z => Statlib.Imported.IntermediateMixed.holderDelta h ell (fun z' => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z') z) y := by
        rw [hlist]
        exact congrFun (hcomm (J.erase ell).toList (fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z)) y
      rw [hrel]
      refine le_trans hc ?_
      rw [Finset.length_toList, hM, hprodJ]
      have hcard : (J.erase ell).card ≤ d := by
        have h1 := Finset.card_le_univ (J.erase ell)
        simpa using h1
      have hpow : (2 : ℝ) ^ (J.erase ell).card ≤ (2 : ℝ) ^ d := by
        gcongr
        norm_num
      have hBR : (0 : ℝ) ≤ B * (h ell) ^ (gamma ell) :=
        mul_nonneg hB (Real.rpow_nonneg (le_of_lt (hh ell).1) _)
      calc 2 ^ (J.erase ell).card * (B * (h ell) ^ (gamma ell))
          ≤ 2 ^ d * (B * (h ell) ^ (gamma ell)) := mul_le_mul_of_nonneg_right hpow hBR
        _ = (2 : ℝ) ^ d * B * (h ell) ^ (gamma ell) := by ring
    · have hzeroJ : ∀ k ∈ J, gamma k = 0 := by
        intro k hkJ
        have hkne : gamma k ≠ 2 := (hmemJ k).1 hkJ
        rcases lt_or_eq_of_le (hgamma k).1 with hlt | heq
        · exact absurd ⟨k, hlt, lt_of_le_of_ne (hgamma k).2 hkne⟩ hfc
        · exact heq.symm
      have hprodJ : (∏ k ∈ J, (h k) ^ (gamma k)) = 1 := by
        refine Finset.prod_eq_one ?_
        intro k hk
        rw [hzeroJ k hk]
        simp
      have hst : ∀ z : Fin d → ℝ,
          (∀ k : Fin d, k ∈ J.toList → |z k - y k| ≤ h k / 2) →
          (∀ k : Fin d, k ∉ J.toList → z k = y k) →
          |(fun z' => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z') z| ≤ B := by
        intro z hz hzo
        refine hpoint z ?_
        intro k
        by_cases hk : k ∈ J
        · have h1 : k ∈ J.toList := by simpa using hk
          have hzk := hz k h1
          have hyk : y k = x k := hoff k (fun hge => (hmemJ k).1 hk ((hmemS k).1 hge))
          rwa [hyk] at hzk
        · have h1 : k ∉ J.toList := by simpa using hk
          have hzk : z k = y k := hzo k h1
          have hkS : k ∈ S := by
            have h2 : k ∈ S ∪ J := by rw [hunion]; exact Finset.mem_univ k
            rcases Finset.mem_union.mp h2 with h | h
            · exact h
            · exact absurd h hk
          rw [hzk]
          have h2 := hy k hkS
          rwa [abs_of_pos (hh k).1] at h2
      have hc := hcrude J.toList (fun z => Statlib.Imported.IntermediateMixed.mixedPartialWithin d w f z) y B J.nodup_toList hst
      refine le_trans hc ?_
      rw [Finset.length_toList, hM, hprodJ, mul_one]
      have hcard : J.card ≤ d := by
        have h1 := Finset.card_le_univ J
        simpa using h1
      have hpow : (2 : ℝ) ^ J.card ≤ (2 : ℝ) ^ d := by
        gcongr
        norm_num
      exact mul_le_mul_of_nonneg_right hpow hB
  obtain ⟨_, hbound4, hident⟩ :=
    statopia_math_node_160751472_efab9295 d hd h ({x0} : Set (Fin d → ℝ)) S J hSJ M
      hMnonneg (2 * S.card) le_rfl f hfN hg1 hg2
  have hDbound : |Statlib.Imported.IntermediateMixed.mixedCenteredDiff f h x0| ≤ (∏ k ∈ S, (h k) ^ 2 / 4) * M := by
    have h1 := hbound4 x0 (by simp)
    have h2 := hident hunion x0 (by simp)
    rwa [h2] at h1
  have hfinal : (∏ k ∈ S, (h k) ^ 2 / 4) * M ≤
      (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k) := by
    have hC : (∏ k : Fin d, (h k) ^ (gamma k))
        = (∏ k ∈ S, ((h k) ^ 2)) * ∏ k ∈ J, (h k) ^ (gamma k) := by
      rw [← hunion, Finset.prod_union hSJ]
      congr 1
      refine Finset.prod_congr rfl ?_
      intro k hk
      have hk2 : gamma k = ((2 : ℕ) : ℝ) := by
        rw [((hmemS k).1 hk)]
        norm_num
      rw [hk2, Real.rpow_natCast]
    have hA : (∏ k ∈ S, (h k) ^ 2 / 4) ≤ ∏ k ∈ S, ((h k) ^ 2) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro k _
        positivity
      · intro k _
        nlinarith [sq_nonneg (h k)]
    have hJn : (0 : ℝ) ≤ (2 : ℝ) ^ d * B * ∏ k ∈ J, (h k) ^ (gamma k) := by
      rw [← hM]
      exact hMnonneg
    calc (∏ k ∈ S, (h k) ^ 2 / 4) * M
        = (∏ k ∈ S, (h k) ^ 2 / 4) *
            ((2 : ℝ) ^ d * B * ∏ k ∈ J, (h k) ^ (gamma k)) := by rw [hM]
      _ ≤ (∏ k ∈ S, ((h k) ^ 2)) *
            ((2 : ℝ) ^ d * B * ∏ k ∈ J, (h k) ^ (gamma k)) :=
          mul_le_mul_of_nonneg_right hA hJn
      _ = (2 : ℝ) ^ d * B *
            ((∏ k ∈ S, ((h k) ^ 2)) * ∏ k ∈ J, (h k) ^ (gamma k)) := by ring
      _ = (2 : ℝ) ^ d * B * ∏ k : Fin d, (h k) ^ (gamma k) := by rw [hC]
  exact hDbound.trans hfinal
  /- @proof-region region.target-node.session.f0b25f636416818a end -/

end Statlib.Imported
end

