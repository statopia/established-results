import Lean
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Vocabulary
import ProverJobs.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Base

namespace PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5e7b2c73c01c47b79bc40fb11b93d4e2.Statlib.Imported
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped Classical
open MeasureTheory ProbabilityTheory Filter Topology
noncomputable section

set_option autoImplicit false in
theorem observed_order_stats_from_clean_trim_events_5d35ec7d : ∀ (N : ℕ) (hN : 1 ≤ N)
    (z zh : Fin N → ℝ)
    (tau v ell eta : ℝ) (heta : 0 ≤ eta)
    (k1 k2 : ℕ)
    (hk1 : k1 = Nat.ceil (tau * (N : ℝ)))
    (hk2 : k2 = Nat.floor ((1 - tau) * (N : ℝ)))
    (hk1pos : 1 ≤ k1)
    (hk12 : k1 ≤ k2)
    (hk2N : k2 ≤ N)
    (hge : ((Finset.univ.filter (fun i : Fin N => v ≤ z i)).card : ℝ)
      ≥ (tau + 2 * eta) * (N : ℝ) + 1)
    (hlt : ((Finset.univ.filter (fun i : Fin N => z i < -ell)).card : ℝ)
      ≤ (k1 : ℝ) - 1 - 2 * (N : ℝ) * eta)
    (hneq : ((Finset.univ.filter (fun i : Fin N => zh i ≠ z i)).card : ℝ)
      ≤ 2 * (N : ℝ) * eta),
    (let sorted : List ℝ :=
        (List.ofFn zh).mergeSort (fun x y => decide (x ≤ y));
      let alpha : ℝ := nthOrderStat sorted k1;
      let beta : ℝ := nthOrderStat sorted k2;
      -ell ≤ alpha ∧ alpha ≤ beta ∧ v ≤ beta) := by
  /- @proof-region region.target-node.session.5b6caac04a41b005 begin -/
  intro N hN z zh tau v ell eta heta k1 k2 hk1 hk2 hk1pos hk12 hk2N hge hlt hneq
  let sorted : List ℝ :=
    (List.ofFn zh).mergeSort (fun x y => decide (x ≤ y))
  change -ell ≤ nthOrderStat sorted k1 ∧
    nthOrderStat sorted k1 ≤ nthOrderStat sorted k2 ∧
    v ≤ nthOrderStat sorted k2
  have hlen : sorted.length = N := by
    dsimp [sorted]
    rw [List.length_mergeSort, List.length_ofFn]
  have hSorted : sorted.SortedLE := by
    dsimp [sorted]
    exact List.sortedLE_mergeSort
  have getD_lower : ∀ (l : List ℝ) (k : ℕ) (t : ℝ),
      l.SortedLE → 1 ≤ k → k ≤ l.length →
      List.countP (fun x => decide (x < t)) l ≤ k - 1 →
      t ≤ l.getD (k - 1) 0 := by
    intro l k t hs hk1 hklen hcount
    by_contra hnot
    have hgetlt : l.getD (k - 1) 0 < t := lt_of_not_ge hnot
    have hidx : k - 1 < l.length := by omega
    have hgeteq : l.getD (k - 1) 0 = l[k - 1] :=
      List.getD_eq_getElem l 0 hidx
    have hlast : l[k - 1] < t := by
      rw [hgeteq] at hgetlt
      exact hgetlt
    have htake_len : (l.take k).length = k := by
      rw [List.length_take]
      exact min_eq_left hklen
    have hall : ∀ a ∈ l.take k,
        (fun x : ℝ => decide (x < t)) a = true := by
      intro a ha
      rw [List.mem_iff_getElem] at ha
      rcases ha with ⟨i, hi, rfl⟩
      have hik : i < k := by
        simpa [htake_len] using hi
      have hil : i < l.length := by omega
      have htake_elem : (l.take k)[i] = l[i] :=
        List.getElem_take (xs := l) (j := k) (i := i) (h := hi)
      rw [htake_elem]
      have hle : l[i] ≤ l[k - 1] :=
        (List.sortedLE_iff_getElem_le_getElem_of_le.mp hs)
          (i := i) (j := k - 1) (hi := hil) (hj := hidx) (by omega)
      exact decide_eq_true (lt_of_le_of_lt hle hlast)
    have htake_count :
        List.countP (fun x : ℝ => decide (x < t)) (l.take k) = k := by
      rw [List.countP_eq_length.mpr hall, htake_len]
    have hprefix :
        List.countP (fun x : ℝ => decide (x < t)) (l.take k) ≤
          List.countP (fun x : ℝ => decide (x < t)) l :=
      (List.take_prefix k l).countP_le
    omega
  have count_ofFn : ∀ (p : ℝ → Bool),
      List.countP p (List.ofFn zh) =
        (Finset.univ.filter (fun i : Fin N => p (zh i) = true)).card := by
    intro p
    rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
    have hfin : (List.finRange N).Nodup :=
      List.nodup_finRange N
    have hfilt : (List.filter (fun i : Fin N => p (zh i)) (List.finRange N)).Nodup :=
      hfin.filter _
    rw [← List.toFinset_finRange]
    rw [← List.toFinset_filter (List.finRange N) (fun i => p (zh i))]
    rw [List.card_toFinset, List.dedup_eq_self.mpr hfilt]
    rfl
  have hperm : sorted.Perm (List.ofFn zh) := by
    dsimp [sorted]
    exact List.mergeSort_perm _ _
  have hk1_sorted : k1 ≤ sorted.length := by
    rw [hlen]
    exact le_trans hk12 hk2N
  refine ⟨?_, ?_, ?_⟩
  · let A : Finset (Fin N) := Finset.univ.filter (fun i => z i < -ell)
    let C : Finset (Fin N) := Finset.univ.filter (fun i => zh i ≠ z i)
    let C1 : Finset (Fin N) := Finset.univ.filter (fun i => zh i < -ell)
    have hC1subset : C1 ⊆ A ∪ C := by
      intro i hi
      simp only [C1, A, C, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union] at hi ⊢
      by_cases h : z i < -ell
      · left
        exact h
      · right
        intro hEq
        exact h (by simpa [hEq] using hi)
    have hnat_sum : C1.card ≤ A.card + C.card :=
      le_trans (Finset.card_le_card hC1subset) (Finset.card_union_le A C)
    have hreal_sum : (C1.card : ℝ) ≤ (A.card : ℝ) + (C.card : ℝ) := by
      exact_mod_cast hnat_sum
    have hA : (A.card : ℝ) ≤ (k1 : ℝ) - 1 - 2 * (N : ℝ) * eta := by
      simpa [A] using hlt
    have hC : (C.card : ℝ) ≤ 2 * (N : ℝ) * eta := by
      simpa [C] using hneq
    have hC1R : (C1.card : ℝ) ≤ (k1 : ℝ) - 1 := by
      linarith
    have hC1nat : C1.card ≤ k1 - 1 := by
      have hcast : ((k1 - 1 : ℕ) : ℝ) = (k1 : ℝ) - 1 := by
        rw [Nat.cast_sub hk1pos]
        norm_num
      exact_mod_cast (show (C1.card : ℝ) ≤ ((k1 - 1 : ℕ) : ℝ) by
        rw [hcast]
        exact hC1R)
    have hc1list :
        List.countP (fun x : ℝ => decide (x < -ell)) (List.ofFn zh) = C1.card := by
      rw [count_ofFn (fun x : ℝ => decide (x < -ell))]
      simp [C1]
    have hcount_lt :
        List.countP (fun x : ℝ => decide (x < -ell)) sorted ≤ k1 - 1 := by
      rw [hperm.countP_eq (fun x : ℝ => decide (x < -ell)), hc1list]
      exact hC1nat
    have halpha : -ell ≤ sorted.getD (k1 - 1) 0 :=
      getD_lower sorted k1 (-ell) hSorted hk1pos hk1_sorted hcount_lt
    simpa [nthOrderStat] using halpha
  · simp only [nthOrderStat]
    have hi : k1 - 1 < sorted.length := by omega
    have hj : k2 - 1 < sorted.length := by omega
    rw [List.getD_eq_getElem sorted 0 hi, List.getD_eq_getElem sorted 0 hj]
    exact (List.sortedLE_iff_getElem_le_getElem_of_le.mp hSorted)
      (i := k1 - 1) (j := k2 - 1) (hi := hi) (hj := hj) (by omega)
  · let G : Finset (Fin N) := Finset.univ.filter (fun i => v ≤ z i)
    let C : Finset (Fin N) := Finset.univ.filter (fun i => zh i ≠ z i)
    let Gclean : Finset (Fin N) :=
      Finset.univ.filter (fun i => v ≤ z i ∧ zh i = z i)
    let L : Finset (Fin N) := Finset.univ.filter (fun i => zh i < v)
    have hGclean_eq : G \ C = Gclean := by
      ext i
      simp [G, C, Gclean]
    have hG_le_Gclean_add_C : G.card ≤ Gclean.card + C.card := by
      have hsdiff := Finset.card_sdiff_add_card G C
      rw [hGclean_eq] at hsdiff
      have hu : G.card ≤ (G ∪ C).card :=
        Finset.card_le_card (Finset.subset_union_left)
      omega
    have hGcleanR : tau * (N : ℝ) + 1 ≤ (Gclean.card : ℝ) := by
      have hGge : (tau + 2 * eta) * (N : ℝ) + 1 ≤ (G.card : ℝ) := by
        simpa [G] using hge
      have hCreal : (C.card : ℝ) ≤ 2 * (N : ℝ) * eta := by
        simpa [C] using hneq
      have hsumreal : (G.card : ℝ) ≤ (Gclean.card : ℝ) + (C.card : ℝ) := by
        exact_mod_cast hG_le_Gclean_add_C
      linarith
    have htau_pos : 0 < tau * (N : ℝ) := by
      exact Nat.one_le_ceil_iff.mp (by rw [← hk1]; exact hk1pos)
    have hGclean_pos : 1 ≤ Gclean.card := by
      have hposR : (1 : ℝ) < (Gclean.card : ℝ) := by linarith
      have hposN : 1 < Gclean.card := by exact_mod_cast hposR
      omega
    have hGclean_sub_cast :
        ((Gclean.card - 1 : ℕ) : ℝ) = (Gclean.card : ℝ) - 1 := by
      rw [Nat.cast_sub hGclean_pos]
      norm_num
    have htau_le_sub :
        tau * (N : ℝ) ≤ ((Gclean.card - 1 : ℕ) : ℝ) := by
      rw [hGclean_sub_cast]
      linarith
    have hk1_le_sub : k1 ≤ Gclean.card - 1 := by
      rw [hk1]
      exact Nat.ceil_le.mpr htau_le_sub
    have hGclean_ge : k1 + 1 ≤ Gclean.card := by
      omega
    have hk2pos : 1 ≤ k2 := le_trans hk1pos hk12
    have hx_ge_one : 1 ≤ (1 - tau) * (N : ℝ) := by
      by_contra hx
      have hxlt : (1 - tau) * (N : ℝ) < 1 := lt_of_not_ge hx
      have hfloor0 : Nat.floor ((1 - tau) * (N : ℝ)) = 0 :=
        Nat.floor_eq_zero.mpr hxlt
      rw [← hk2] at hfloor0
      omega
    have hx_nonneg : 0 ≤ (1 - tau) * (N : ℝ) :=
      le_trans zero_le_one hx_ge_one
    have hfloor_lt :
        Nat.floor ((1 - tau) * (N : ℝ)) < k2 + 1 := by
      rw [← hk2]
      omega
    have hx_lt : (1 - tau) * (N : ℝ) < (k2 : ℝ) + 1 := by
      simpa [Nat.cast_add] using
        (Nat.floor_lt (a := (1 - tau) * (N : ℝ)) (n := k2 + 1)
          hx_nonneg).mp hfloor_lt
    have hceil_ge : tau * (N : ℝ) ≤ (k1 : ℝ) := by
      rw [hk1]
      exact Nat.le_ceil _
    have hNltR : (N : ℝ) < (k1 : ℝ) + (k2 : ℝ) + 1 := by
      have hsplit : (N : ℝ) =
          tau * (N : ℝ) + (1 - tau) * (N : ℝ) := by ring
      linarith
    have hNle : N ≤ k1 + k2 := by
      have hNlt : N < k1 + k2 + 1 := by
        exact_mod_cast hNltR
      omega
    have hLsub : L ⊆ Gcleanᶜ := by
      intro i hi
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_compl, Gclean, Finset.mem_filter, Finset.mem_univ,
        true_and]
      rintro ⟨hvz, hzhz⟩
      have hvzh : v ≤ zh i := by simpa [← hzhz] using hvz
      exact (not_lt_of_ge hvzh) hi
    have hLcard : L.card ≤ N - Gclean.card := by
      have hcard := Finset.card_le_card hLsub
      rw [Finset.card_compl] at hcard
      simpa using hcard
    have hLcard_bound : L.card ≤ k2 - 1 := by
      omega
    have hLlist :
        List.countP (fun x : ℝ => decide (x < v)) (List.ofFn zh) = L.card := by
      rw [count_ofFn (fun x : ℝ => decide (x < v))]
      simp [L]
    have hcount_v :
        List.countP (fun x : ℝ => decide (x < v)) sorted ≤ k2 - 1 := by
      rw [hperm.countP_eq (fun x : ℝ => decide (x < v)), hLlist]
      exact hLcard_bound
    have hk2_sorted : k2 ≤ sorted.length := by
      rw [hlen]
      exact hk2N
    have hbeta : v ≤ sorted.getD (k2 - 1) 0 :=
      getD_lower sorted k2 v hSorted hk2pos hk2_sorted hcount_v
    simpa [nthOrderStat] using hbeta
  /- @proof-region region.target-node.session.5b6caac04a41b005 end -/

end

end Statlib.Imported
-- Main formalization revision 5009f740ac3effbdc31a60e6
-- Main formalization revision ff8f7b4be0e3933b50560ddb

