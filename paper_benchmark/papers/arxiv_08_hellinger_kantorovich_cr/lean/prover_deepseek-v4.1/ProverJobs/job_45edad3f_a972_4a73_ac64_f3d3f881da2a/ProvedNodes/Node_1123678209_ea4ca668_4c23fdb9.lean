import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem finite_selected_intervals_complement_gaps_ea4ca668 : ∀ (a b eta : ℝ) (ha : a < b) (heta : 0 < eta)
    (m k : ℕ) (l r : Fin m → ℝ) (u v : Fin k → ℝ)
    (hl : ∀ i : Fin m, a ≤ l i ∧ l i ≤ r i ∧ r i ≤ b)
    (hlr : ∀ i i' : Fin m, i ≠ i' → r i ≤ l i' ∨ r i' ≤ l i)
    (huv : ∀ j : Fin k, a ≤ u j ∧ u j < v j ∧ v j ≤ b)
    (huvsep : ∀ j j' : Fin k, j ≠ j' → v j ≤ u j' ∨ v j' ≤ u j)
    (hsum : ∑ j : Fin k, (v j - u j) < eta)
    (hcover : ∀ x : ℝ, a < x → x < b →
      (∃ i : Fin m, l i ≤ x ∧ x ≤ r i) ∨
      (∃ j : Fin k, u j < x ∧ x < v j)),
    ∃ (n : ℕ) (ga gb : Fin n → ℝ),
      (∀ t : Fin n, a ≤ ga t ∧ ga t < gb t ∧ gb t ≤ b) ∧
      (∀ t t' : Fin n, t ≠ t' → gb t ≤ ga t' ∨ gb t' ≤ ga t) ∧
      (∀ t : Fin n, ∀ i : Fin m,
        ¬ ∃ x : ℝ, ga t < x ∧ x < gb t ∧ l i ≤ x ∧ x ≤ r i) ∧
      (∑ t : Fin n, (gb t - ga t) < eta) ∧
      (∀ x : ℝ, a < x → x < b →
        (∃ i : Fin m, l i ≤ x ∧ x ≤ r i) ∨
        (∃ t : Fin n, ga t < x ∧ x < gb t)) ∧
      (∀ h : ℝ → ℝ,
        |h b - h a| ≤
          (∑ i : Fin m, |h (r i) - h (l i)|) +
          (∑ t : Fin n, |h (gb t) - h (ga t)|)) := by
  /- @proof-region region.target-node.session.2be995ce776a2265 begin -/
  intro a b eta ha heta m k l r u v hl hlr huv huvsep hsum hcover
  classical
  let cmp : Fin m → Fin m → Bool :=
    fun i j => decide (l i < l j ∨ (l i = l j ∧ r i ≤ r j))
  have hcmp_trans : ∀ i j k : Fin m, cmp i j = true → cmp j k = true → cmp i k = true := by
    intro i j k hij hjk
    simp only [cmp, decide_eq_true_eq] at hij hjk ⊢
    rcases hij with hij | ⟨hij_eq, hij_r⟩
    · rcases hjk with hjk | ⟨hjk_eq, _⟩
      · left; exact hij.trans hjk
      · left; simpa [hjk_eq] using hij
    · rcases hjk with hjk | ⟨hjk_eq, hjk_r⟩
      · left; simpa [hij_eq] using hjk
      · right
        exact ⟨hij_eq.trans hjk_eq, le_trans hij_r hjk_r⟩
  have hcmp_total : ∀ i j : Fin m, (cmp i j || cmp j i) = true := by
    intro i j
    rcases lt_trichotomy (l i) (l j) with hij | hij | hij
    · simp [cmp, hij]
    · simp only [cmp, hij, true_and, decide_eq_true_eq]
      rcases le_total (r i) (r j) with hr | hr
      · simp [hr]
      · simp [hr]
    · simp [cmp, hij]
  let ord : List (Fin m) := (List.finRange m).mergeSort cmp
  have hord_perm : ord.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hord_sorted : ord.Pairwise (fun i j => cmp i j = true) :=
    List.sorted_mergeSort hcmp_trans hcmp_total (List.finRange m)
  have hord_len : ord.length = m := by
    simpa using hord_perm.length_eq
  let og : Fin m → Fin m :=
    fun p => ord.get ⟨p.val, by rw [hord_len]; exact p.isLt⟩
  have hord_nodup : ord.Nodup :=
    hord_perm.symm.nodup (List.nodup_finRange m)
  have hog_inj : Function.Injective og := by
    intro p q hpq
    have hidx : (⟨p.val, by rw [hord_len]; exact p.isLt⟩ : Fin ord.length) =
        ⟨q.val, by rw [hord_len]; exact q.isLt⟩ :=
      (List.Nodup.get_inj_iff hord_nodup).mp hpq
    have hval : p.val = q.val :=
      congrArg (fun z : Fin ord.length => z.val) hidx
    exact Fin.ext hval
  have hog_surj : ∀ i : Fin m, ∃ p : Fin m, og p = i := by
    intro i
    have hi : i ∈ ord := (hord_perm.mem_iff).2 (List.mem_finRange i)
    rcases List.mem_iff_get.mp hi with ⟨idx, hidx⟩
    have hidx_lt : idx.val < m := by simpa [hord_len] using idx.isLt
    let p : Fin m := ⟨idx.val, hidx_lt⟩
    refine ⟨p, ?_⟩
    have hfin : (⟨p.val, by rw [hord_len]; exact p.isLt⟩ : Fin ord.length) = idx :=
      Fin.ext rfl
    simp only [og, hfin, hidx]
  have hog_l_le : ∀ p q : Fin m, p ≤ q → l (og p) ≤ l (og q) := by
    intro p q hpq
    by_cases hlt : p < q
    · have hidxlt : (⟨p.val, by rw [hord_len]; exact p.isLt⟩ : Fin ord.length) <
          ⟨q.val, by rw [hord_len]; exact q.isLt⟩ := hlt
      have hpair := (List.pairwise_iff_get.mp hord_sorted) _ _ hidxlt
      simp only [cmp, decide_eq_true_eq] at hpair
      rcases hpair with hlt' | ⟨heq', _⟩
      · exact le_of_lt hlt'
      · exact le_of_eq heq'
    · have heq : p = q := le_antisymm hpq (le_of_not_gt hlt)
      subst q
      exact le_rfl
  have hog_r_le_l : ∀ p q : Fin m, p < q → r (og p) ≤ l (og q) := by
    intro p q hpq
    have hidxlt : (⟨p.val, by rw [hord_len]; exact p.isLt⟩ : Fin ord.length) <
        ⟨q.val, by rw [hord_len]; exact q.isLt⟩ := hpq
    have hpair := (List.pairwise_iff_get.mp hord_sorted) _ _ hidxlt
    simp only [cmp, decide_eq_true_eq] at hpair
    have hne : og p ≠ og q := by
      intro he
      exact (ne_of_lt hpq) (hog_inj he)
    rcases hlr (og p) (og q) hne with hleft | hright
    · exact hleft
    · rcases hpair with hlt' | ⟨heq', hrle⟩
      · have hlp := (hl (og p)).2.2
        have hlq := (hl (og q)).1
        linarith [hl (og p), hl (og q)]
      · have hlp := (hl (og p)).1
        have hpr := (hl (og p)).2.1
        have hqr := (hl (og q)).2.1
        have hrp_eq : r (og p) = l (og p) := by linarith
        have : r (og p) ≤ l (og q) := by rw [hrp_eq, ← heq']
        exact this
  let candL : Fin (m + 1) → ℝ := fun q =>
    if h : q.val = 0 then a
    else r (og ⟨q.val - 1, by omega⟩)
  let candR : Fin (m + 1) → ℝ := fun q =>
    if h : q.val < m then l (og ⟨q.val, h⟩) else b
  have hcandL_ge_a : ∀ q : Fin (m + 1), a ≤ candL q := by
    intro q
    dsimp [candL]
    split_ifs with h0
    · exact le_rfl
    · let p : Fin m := ⟨q.val - 1, by omega⟩
      exact le_trans (hl (og p)).1 (hl (og p)).2.1
  have hcandR_le_b : ∀ q : Fin (m + 1), candR q ≤ b := by
    intro q
    dsimp [candR]
    split_ifs with hm
    · let p : Fin m := ⟨q.val, hm⟩
      exact le_trans (hl (og p)).2.1 (hl (og p)).2.2
    · exact le_rfl
  have hcand_le : ∀ q : Fin (m + 1), candL q ≤ candR q := by
    intro q
    dsimp [candL, candR]
    by_cases h0 : q.val = 0
    · rw [dif_pos h0]
      by_cases hm : q.val < m
      · rw [dif_pos hm]
        let p : Fin m := ⟨q.val, hm⟩
        exact (hl (og p)).1
      · rw [dif_neg hm]
        exact le_of_lt ha
    · rw [dif_neg h0]
      by_cases hm : q.val < m
      · rw [dif_pos hm]
        let p : Fin m := ⟨q.val, hm⟩
        let p' : Fin m := ⟨q.val - 1, by omega⟩
        have hlt : p' < p := by
          show p'.val < p.val
          dsimp [p', p]
          omega
        exact hog_r_le_l p' p hlt
      · rw [dif_neg hm]
        let p : Fin m := ⟨q.val - 1, by omega⟩
        exact (hl (og p)).2.2
  have hcand_pair : ∀ q q' : Fin (m + 1), q < q' → candR q ≤ candL q' := by
    intro q q' hlt
    have hqm : q.val < m := by
      have : q.val < q'.val := hlt
      have : q'.val < m + 1 := q'.isLt
      omega
    have hq'pos : q'.val ≠ 0 := by
      have : q.val < q'.val := hlt
      omega
    dsimp [candR, candL]
    rw [dif_pos hqm, dif_neg hq'pos]
    let p : Fin m := ⟨q.val, hqm⟩
    let p' : Fin m := ⟨q'.val - 1, by omega⟩
    change l (og p) ≤ r (og p')
    have hp_le : p ≤ p' := by
      show p.val ≤ p'.val
      dsimp [p, p']
      omega
    by_cases hpeq : p = p'
    · rw [hpeq]
      exact (hl (og p')).2.1
    · have hplt : p < p' := lt_of_le_of_ne hp_le hpeq
      exact le_trans (hl (og p)).2.1
        (le_trans (hog_r_le_l p p' hplt) (hl (og p')).2.1)
  have hcand_disjoint : ∀ (q : Fin (m + 1)) (i : Fin m),
      ¬ ∃ x : ℝ, candL q < x ∧ x < candR q ∧ l i ≤ x ∧ x ≤ r i := by
    intro q i hEx
    rcases hEx with ⟨x, hxL, hxR, hli, hxri⟩
    obtain ⟨p, hp⟩ := hog_surj i
    rw [← hp] at hli hxri
    by_cases hpq : p.val < q.val
    · have hqpos : q.val ≠ 0 := by omega
      let qpred : Fin m := ⟨q.val - 1, by omega⟩
      have hrcan : r (og p) ≤ candL q := by
        dsimp [candL]
        rw [dif_neg hqpos]
        change r (og p) ≤ r (og qpred)
        have hp_le : p ≤ qpred := by
          show p.val ≤ qpred.val
          dsimp [qpred]
          omega
        by_cases hpeq : p = qpred
        · rw [hpeq]
        · have hplt : p < qpred := lt_of_le_of_ne hp_le hpeq
          exact le_trans (hog_r_le_l p qpred hplt) (hl (og qpred)).2.1
      linarith
    · have hle_nat : q.val ≤ p.val := le_of_not_gt hpq
      have hqm : q.val < m := by
        have hpval : p.val < m := p.isLt
        omega
      let qf : Fin m := ⟨q.val, hqm⟩
      have hlcand : candR q = l (og qf) := by
        dsimp [candR, qf]
        rw [dif_pos hqm]
      have hle : qf ≤ p := by
        show qf.val ≤ p.val
        dsimp [qf]
        exact hle_nat
      have hlmono : l (og qf) ≤ l (og p) := hog_l_le qf p hle
      linarith
  let validIdx : List (Fin (m + 1)) :=
    (List.finRange (m + 1)).filter (fun q => decide (candL q < candR q))
  let gaps : List (ℝ × ℝ) := validIdx.map (fun q => (candL q, candR q))
  let n : ℕ := gaps.length
  let ga : Fin n → ℝ := fun t => (gaps.get t).1
  let gb : Fin n → ℝ := fun t => (gaps.get t).2
  have hcand_pairwise :
      (List.finRange (m + 1)).Pairwise (fun q q' : Fin (m + 1) => candR q ≤ candL q') := by
    rw [List.pairwise_iff_get]
    intro i j hij
    let qi : Fin (m + 1) := ⟨i.val, by simpa using i.isLt⟩
    let qj : Fin (m + 1) := ⟨j.val, by simpa using j.isLt⟩
    have hgeti : (List.finRange (m + 1)).get i = qi := by
      apply Fin.ext
      simp [List.get_finRange, qi]
    have hgetj : (List.finRange (m + 1)).get j = qj := by
      apply Fin.ext
      simp [List.get_finRange, qj]
    rw [hgeti, hgetj]
    have hqij : qi < qj := by
      show qi.val < qj.val
      exact hij
    exact hcand_pair qi qj hqij
  have hvalid_pair :
      validIdx.Pairwise (fun q q' : Fin (m + 1) => candR q ≤ candL q') :=
    List.Pairwise.filter (fun q : Fin (m + 1) => decide (candL q < candR q)) hcand_pairwise
  have hgaps_pair : gaps.Pairwise (fun p p' : ℝ × ℝ => p.2 ≤ p'.1) :=
    List.Pairwise.map (fun q : Fin (m + 1) => (candL q, candR q))
      (fun _ _ h => h) hvalid_pair
  have hgaps_bounds : ∀ t : Fin n, a ≤ ga t ∧ ga t < gb t ∧ gb t ≤ b := by
    intro t
    have htmem : gaps.get t ∈ gaps := List.get_mem gaps t
    rcases (List.mem_map.mp htmem) with ⟨q, hqvalid, hqeq⟩
    rcases (List.mem_filter.mp hqvalid) with ⟨_, hvalid⟩
    simp only [decide_eq_true_eq] at hvalid
    have hga : ga t = candL q := by
      dsimp [ga]
      exact (congrArg Prod.fst hqeq).symm
    have hgb : gb t = candR q := by
      dsimp [gb]
      exact (congrArg Prod.snd hqeq).symm
    rw [hga, hgb]
    exact ⟨hcandL_ge_a q, hvalid, hcandR_le_b q⟩
  have hgaps_disjoint : ∀ (t : Fin n) (i : Fin m),
      ¬ ∃ x : ℝ, ga t < x ∧ x < gb t ∧ l i ≤ x ∧ x ≤ r i := by
    intro t i hEx
    have htmem : gaps.get t ∈ gaps := List.get_mem gaps t
    rcases (List.mem_map.mp htmem) with ⟨q, _, hqeq⟩
    have hga : ga t = candL q := by
      dsimp [ga]
      exact (congrArg Prod.fst hqeq).symm
    have hgb : gb t = candR q := by
      dsimp [gb]
      exact (congrArg Prod.snd hqeq).symm
    rw [hga, hgb] at hEx
    exact hcand_disjoint q i hEx
  have hgaps_cover : ∀ x : ℝ, a < x → x < b →
      (∃ i : Fin m, l i ≤ x ∧ x ≤ r i) ∨
      (∃ t : Fin n, ga t < x ∧ x < gb t) := by
    intro x hxa hxb
    have hfromCand : ∀ q : Fin (m + 1), candL q < x → x < candR q →
        ∃ t : Fin n, ga t < x ∧ x < gb t := by
      intro q hLx hxR
      have hvalid : q ∈ validIdx := by
        dsimp [validIdx]
        apply List.mem_filter.mpr
        refine ⟨List.mem_finRange q, ?_⟩
        simp only [decide_eq_true_eq]
        exact lt_trans hLx hxR
      have hpairmem : (candL q, candR q) ∈ gaps := by
        dsimp [gaps]
        exact List.mem_map.mpr ⟨q, hvalid, rfl⟩
      rcases List.mem_iff_get.mp hpairmem with ⟨t, hget⟩
      refine ⟨t, ?_, ?_⟩
      · have hga : ga t = candL q := by
          dsimp [ga]
          exact congrArg Prod.fst hget
        rw [hga]
        exact hLx
      · have hgb : gb t = candR q := by
          dsimp [gb]
          exact congrArg Prod.snd hget
        rw [hgb]
        exact hxR
    by_cases hsel : ∃ i : Fin m, l i ≤ x ∧ x ≤ r i
    · exact Or.inl hsel
    · right
      by_cases hE : ∃ p : Fin m, x < l (og p)
      · let P : ℕ → Prop := fun n => ∃ hn : n < m, x < l (og ⟨n, hn⟩)
        have hP : ∃ n, P n := by
          rcases hE with ⟨p, hp⟩
          exact ⟨p.val, p.isLt, hp⟩
        let n0 : ℕ := Nat.find hP
        have hn0spec : P n0 := Nat.find_spec hP
        rcases hn0spec with ⟨hn0m, hxlt⟩
        let q : Fin (m + 1) := ⟨n0, by omega⟩
        have hqval : q.val = n0 := rfl
        have hR : x < candR q := by
          dsimp [candR, q]
          rw [dif_pos hn0m]
          exact hxlt
        have hL : candL q < x := by
          by_cases hzero : n0 = 0
          · have hq0 : q.val = 0 := by simpa [q, hzero]
            dsimp [candL]
            rw [dif_pos hq0]
            exact hxa
          · let p : Fin m := ⟨n0 - 1, by omega⟩
            have hnotlt : ¬ x < l (og p) := by
              intro hlt
              have hk : n0 - 1 < n0 := by omega
              have hPk : P (n0 - 1) := ⟨p.isLt, hlt⟩
              exact (Nat.find_min hP hk) hPk
            have hlx : l (og p) ≤ x := le_of_not_gt hnotlt
            have hnotsel : ¬ (l (og p) ≤ x ∧ x ≤ r (og p)) := by
              intro hmem
              exact hsel ⟨og p, hmem⟩
            have hrx : r (og p) < x := by
              have hnotxr : ¬ x ≤ r (og p) := fun hxr => hnotsel ⟨hlx, hxr⟩
              exact lt_of_not_ge hnotxr
            have hqpos : q.val ≠ 0 := by simpa [q] using hzero
            have hqval_sub : q.val - 1 = p.val := by
              dsimp [q, p]
            dsimp [candL]
            rw [dif_neg hqpos]
            have hfin : (⟨q.val - 1, by omega⟩ : Fin m) = p := Fin.ext hqval_sub
            rw [hfin]
            exact hrx
        exact hfromCand q hL hR
      · let q : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
        have hR : x < candR q := by
          dsimp [candR, q]
          rw [dif_neg (by omega)]
          exact hxb
        have hL : candL q < x := by
          by_cases hm0 : m = 0
          · have hq0 : q.val = 0 := by simpa [q, hm0]
            dsimp [candL]
            rw [dif_pos hq0]
            exact hxa
          · let p : Fin m := ⟨m - 1, by omega⟩
            have hnotE : ¬ x < l (og p) := fun hlt => hE ⟨p, hlt⟩
            have hlx : l (og p) ≤ x := le_of_not_gt hnotE
            have hnotsel : ¬ (l (og p) ≤ x ∧ x ≤ r (og p)) := by
              intro hmem
              exact hsel ⟨og p, hmem⟩
            have hrx : r (og p) < x := by
              have hnotxr : ¬ x ≤ r (og p) := fun hxr => hnotsel ⟨hlx, hxr⟩
              exact lt_of_not_ge hnotxr
            have hqpos : q.val ≠ 0 := by
              dsimp [q]
              omega
            have hqval_sub : q.val - 1 = p.val := by
              dsimp [q, p]
            dsimp [candL]
            rw [dif_neg hqpos]
            have hfin : (⟨q.val - 1, by omega⟩ : Fin m) = p := Fin.ext hqval_sub
            rw [hfin]
            exact hrx
        exact hfromCand q hL hR
  have hcandidate_sum : ∀ h : ℝ → ℝ,
      |h b - h a| ≤
        (∑ i : Fin m, |h (r i) - h (l i)|) +
        (∑ q : Fin (m + 1), |h (candR q) - h (candL q)|) := by
    intro h
    let eog : Fin m ≃ Fin m := Equiv.ofBijective og ⟨hog_inj, hog_surj⟩
    have hsum_og : ∀ F : Fin m → ℝ, (∑ p : Fin m, F (og p)) = ∑ i : Fin m, F i := by
      intro F
      simpa [eog] using eog.sum_comp F
    have hcandL_zero : candL 0 = a := by simp [candL]
    have hcandR_last : candR (Fin.last m) = b := by simp [candR, Fin.last]
    have hcandL_succ : ∀ p : Fin m, candL p.succ = r (og p) := by
      intro p
      simp [candL, Fin.succ]
    have hcandR_castSucc : ∀ p : Fin m, candR p.castSucc = l (og p) := by
      intro p
      simp [candR, Fin.castSucc]
    have hsumL : (∑ q : Fin (m + 1), h (candL q)) =
        h a + ∑ p : Fin m, h (r (og p)) := by
      rw [Fin.sum_univ_succ]
      simp [hcandL_zero, hcandL_succ]
    have hsumR : (∑ q : Fin (m + 1), h (candR q)) =
        (∑ p : Fin m, h (l (og p))) + h b := by
      rw [Fin.sum_univ_castSucc]
      simp [hcandR_castSucc, hcandR_last]
    have hGapSub : (∑ q : Fin (m + 1), (h (candR q) - h (candL q))) =
        ((∑ p : Fin m, h (l (og p))) + h b) -
          (h a + ∑ p : Fin m, h (r (og p))) := by
      rw [Finset.sum_sub_distrib, hsumR, hsumL]
    have hIntSubOg : (∑ p : Fin m, (h (r (og p)) - h (l (og p)))) =
        (∑ p : Fin m, h (r (og p))) - (∑ p : Fin m, h (l (og p))) := by
      rw [Finset.sum_sub_distrib]
    have hIntSub : (∑ i : Fin m, (h (r i) - h (l i))) =
        (∑ p : Fin m, h (r (og p))) - (∑ p : Fin m, h (l (og p))) := by
      calc
        (∑ i : Fin m, (h (r i) - h (l i))) =
            (∑ p : Fin m, (h (r (og p)) - h (l (og p)))) :=
          (hsum_og (fun i => h (r i) - h (l i))).symm
        _ = (∑ p : Fin m, h (r (og p))) - (∑ p : Fin m, h (l (og p))) := hIntSubOg
    let S1 : ℝ := ∑ i : Fin m, (h (r i) - h (l i))
    let S2 : ℝ := ∑ q : Fin (m + 1), (h (candR q) - h (candL q))
    have htele : h b - h a = S1 + S2 := by
      dsimp [S1, S2]
      rw [hIntSub, hGapSub]
      ring
    have h1 : |S1| ≤ ∑ i : Fin m, |h (r i) - h (l i)| := by
      dsimp [S1]
      simpa using Finset.abs_sum_le_sum_abs (fun i : Fin m => h (r i) - h (l i)) Finset.univ
    have h2 : |S2| ≤ ∑ q : Fin (m + 1), |h (candR q) - h (candL q)| := by
      dsimp [S2]
      simpa using Finset.abs_sum_le_sum_abs
        (fun q : Fin (m + 1) => h (candR q) - h (candL q)) Finset.univ
    calc
      |h b - h a| = |S1 + S2| := by rw [htele]
      _ ≤ |S1| + |S2| := abs_add_le _ _
      _ ≤ (∑ i : Fin m, |h (r i) - h (l i)|) +
          (∑ q : Fin (m + 1), |h (candR q) - h (candL q)|) := add_le_add h1 h2
  have hgap_sum_le_candidate : ∀ h : ℝ → ℝ,
      (∑ t : Fin n, |h (gb t) - h (ga t)|) =
        (∑ q : Fin (m + 1), |h (candR q) - h (candL q)|) := by
    intro h
    let C : Fin (m + 1) → ℝ := fun q => |h (candR q) - h (candL q)|
    let A : ℝ × ℝ → ℝ := fun p => |h p.2 - h p.1|
    have hsum_gaps : ∀ (A' : ℝ × ℝ → ℝ),
        (∑ t : Fin n, A' (gaps.get t)) = (gaps.map A').sum := by
      intro A'
      calc
        (∑ t : Fin n, A' (gaps.get t)) =
            (List.ofFn (fun t : Fin n => A' (gaps.get t))).sum :=
          (List.sum_ofFn).symm
        _ = (List.map A' (List.ofFn (fun t : Fin n => gaps.get t))).sum := by
          rw [List.map_ofFn]
          rfl
        _ = (gaps.map A').sum := by rw [List.ofFn_get]
    have hfilter_sum :
        ∀ (l : List (Fin (m + 1))) (C : Fin (m + 1) → ℝ),
          (∀ q ∈ l, decide (candL q < candR q) = false → C q = 0) →
          (l.map C).sum =
            ((l.filter (fun q => decide (candL q < candR q))).map C).sum := by
      intro l C hzero
      induction l with
      | nil => simp
      | cons q qs ih =>
        have ih' := ih (fun x hx hf => hzero x (List.mem_cons_of_mem q hx) hf)
        by_cases hv : decide (candL q < candR q) = true
        · simp [hv, List.sum_cons, ih']
        · have hf : decide (candL q < candR q) = false := Bool.eq_false_iff.mpr hv
          have hCq : C q = 0 := hzero q (by simp) hf
          simp [hf, hCq, List.sum_cons, ih']
    have hzero : ∀ q ∈ List.finRange (m + 1),
        decide (candL q < candR q) = false → C q = 0 := by
      intro q _ hf
      have hnot : ¬ candL q < candR q := by
        intro hlt
        have htrue : decide (candL q < candR q) = true := decide_eq_true hlt
        rw [hf] at htrue
        exact Bool.noConfusion htrue
      have heq : candL q = candR q := le_antisymm (hcand_le q) (le_of_not_gt hnot)
      simp [C, heq]
    calc
      (∑ t : Fin n, |h (gb t) - h (ga t)|) =
          (∑ t : Fin n, A (gaps.get t)) := by rfl
      _ = (gaps.map A).sum := hsum_gaps A
      _ = (validIdx.map C).sum := by
        dsimp [gaps]
        rw [List.map_map]
        rfl
      _ = ((List.finRange (m + 1)).map C).sum :=
        (hfilter_sum (List.finRange (m + 1)) C hzero).symm
      _ = (∑ q : Fin (m + 1), C q) := (Fin.sum_univ_def C).symm
      _ = (∑ q : Fin (m + 1), |h (candR q) - h (candL q)|) := rfl
  have hgaps_sum_lt : (∑ t : Fin n, (gb t - ga t)) < eta := by
    let G : Fin n → Set ℝ := fun t => Set.Ioo (ga t) (gb t)
    let U : Fin k → Set ℝ := fun j => Set.Ioo (u j) (v j)
    have hG_subset_U : (⋃ t : Fin n, G t) ⊆ (⋃ j : Fin k, U j) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨t, hxt⟩
      rcases hxt with ⟨hxtL, hxtR⟩
      have htbd := hgaps_bounds t
      have hax : a < x := lt_of_le_of_lt htbd.1 hxtL
      have hxb : x < b := lt_of_lt_of_le hxtR htbd.2.2
      have hnoSel : ¬ ∃ i : Fin m, l i ≤ x ∧ x ≤ r i := by
        rintro ⟨i, hli, hxi⟩
        exact hgaps_disjoint t i ⟨x, hxtL, hxtR, hli, hxi⟩
      rcases hcover x hax hxb with hsel | hopen
      · exact (hnoSel hsel).elim
      · rcases hopen with ⟨j, huj, hvj⟩
        exact Set.mem_iUnion.mpr ⟨j, huj, hvj⟩
    have hU_subset_Ioo : (⋃ j : Fin k, U j) ⊆ Set.Ioo a b := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨j, hxj⟩
      rcases hxj with ⟨hujx, hvxj⟩
      rcases huv j with ⟨hau, _, hvb⟩
      exact ⟨lt_of_le_of_lt hau hujx, lt_of_lt_of_le hvxj hvb⟩
    have hfinU : volume (⋃ j : Fin k, U j) ≠ ⊤ := by
      have hIoo_fin : volume (Set.Ioo a b) ≠ ⊤ := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top hIoo_fin (measure_mono hU_subset_Ioo)
    have hmono : volume.real (⋃ t : Fin n, G t) ≤ volume.real (⋃ j : Fin k, U j) :=
      MeasureTheory.measureReal_mono hG_subset_U hfinU
    have hdisjG : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint G := by
      intro t _ t' _ hne
      change Disjoint (G t) (G t')
      rw [Set.disjoint_left]
      intro x hxt hxt'
      rcases hxt with ⟨hxtL, hxtR⟩
      rcases hxt' with ⟨hxt'L, hxt'R⟩
      by_cases hlt : t < t'
      · have hle : gb t ≤ ga t' := (List.pairwise_iff_get.mp hgaps_pair) t t' hlt
        linarith
      · have hgt : t' < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne)
        have hle : gb t' ≤ ga t := (List.pairwise_iff_get.mp hgaps_pair) t' t hgt
        linarith
    have hmeasG : ∀ t ∈ (Finset.univ : Finset (Fin n)), MeasurableSet (G t) := by
      intro t _
      dsimp [G]
      exact measurableSet_Ioo
    have hfinG : ∀ t ∈ (Finset.univ : Finset (Fin n)), volume (G t) ≠ ⊤ := by
      intro t _
      dsimp [G]
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top
    have hvolG : ∀ t : Fin n, volume.real (G t) = gb t - ga t := by
      intro t
      dsimp [G]
      exact Real.volume_real_Ioo_of_le (le_of_lt (hgaps_bounds t).2.1)
    have hvolU : ∀ j : Fin k, volume.real (U j) = v j - u j := by
      intro j
      dsimp [U]
      exact Real.volume_real_Ioo_of_le (le_of_lt (huv j).2.1)
    have hmeasureG_union :
        volume.real (⋃ t : Fin n, G t) = ∑ t : Fin n, volume.real (G t) := by
      have hm := MeasureTheory.measureReal_biUnion_finset (μ := volume)
        (s := (Finset.univ : Finset (Fin n))) (f := G) hdisjG hmeasG hfinG
      simpa using hm
    have hmeasureU_union_le :
        volume.real (⋃ j : Fin k, U j) ≤ ∑ j : Fin k, volume.real (U j) := by
      have hm := MeasureTheory.measureReal_biUnion_finset_le
        (μ := volume) (s := (Finset.univ : Finset (Fin k))) (f := U)
      simpa using hm
    have hsumG_eq : (∑ t : Fin n, (gb t - ga t)) = volume.real (⋃ t : Fin n, G t) := by
      rw [hmeasureG_union]
      exact Finset.sum_congr rfl (fun t _ => (hvolG t).symm)
    have hsumU_eq : (∑ j : Fin k, (v j - u j)) = ∑ j : Fin k, volume.real (U j) :=
      Finset.sum_congr rfl (fun j _ => (hvolU j).symm)
    have hle : (∑ t : Fin n, (gb t - ga t)) ≤ ∑ j : Fin k, (v j - u j) := by
      rw [hsumG_eq, hsumU_eq]
      exact le_trans hmono hmeasureU_union_le
    exact lt_of_le_of_lt hle hsum
  refine ⟨n, ga, gb, hgaps_bounds, ?_, hgaps_disjoint, hgaps_sum_lt, hgaps_cover, ?_⟩
  · intro t t' htt'
    by_cases hlt : t < t'
    · left
      exact (List.pairwise_iff_get.mp hgaps_pair) t t' hlt
    · right
      have hgt : t' < t := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm htt')
      exact (List.pairwise_iff_get.mp hgaps_pair) t' t hgt
  · intro h
    calc
      |h b - h a| ≤
          (∑ i : Fin m, |h (r i) - h (l i)|) +
          (∑ q : Fin (m + 1), |h (candR q) - h (candL q)|) := hcandidate_sum h
      _ = (∑ i : Fin m, |h (r i) - h (l i)|) +
          (∑ t : Fin n, |h (gb t) - h (ga t)|) := by rw [hgap_sum_le_candidate h]
  /- @proof-region region.target-node.session.2be995ce776a2265 end -/

end Statlib.Imported

