import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem signed_coefficient_sweep_d16eb124 : ∀ (m H : ℕ) (hH : 1 ≤ H) (J : Fin m → ℕ) (hJ : ∀ j : Fin m, 1 ≤ J j)
    (E : (Fin H × ((j : Fin m) → Fin (J j))) → ℝ)
    (A : ℝ) (hA : 0 < A)
    (hE : ∀ (i : Fin H) (b : (j : Fin m) → Fin (J j)), |E (i, b)| ≤ A),
    let O := (j : Fin m) → Fin (J j)
    let Q := Fin m → Fin 2
    let Instr := (O × Fin 2) ⊕ (Fin H × O)
    let State := (Q × Fin 2) → ℝ
    let h : ℝ := 1 / (H : ℝ)
    let t (j : Fin m) : ℝ := 1 / (J j : ℝ)
    let p (b : O) : Q := fun j => ⟨(b j).val % 2, Nat.mod_lt _ (by decide)⟩
    let s (e : ℝ) : Fin 2 := if 0 ≤ e then 0 else 1
    let isReset (op : Instr) : Bool := match op with
      | Sum.inl _ => true
      | Sum.inr _ => false
    let B (b : O) (z : UnitCube m) : ℝ :=
      ∑ j : Fin m, max (((b j).val : ℝ) * t j - (z j : ℝ)) 0 / t j
    let a (i : Fin H) (x : ℝ) : ℝ := h / 2 - |x - ((i.val : ℝ) + 1 / 2) * h|
    ∃ ops : List Instr,
      (ops.filter isReset).length ≤
        2 * ((∏ j : Fin m, J j) - (∏ j : Fin m, min 2 (J j))) ∧
      (ops.filter (fun op => !(isReset op))).length = H * (∏ j : Fin m, J j) ∧
      (∀ (b : O) (slot : Fin 2), Sum.inl (b, slot) ∈ ops → 0 < m) ∧
      ∀ (x : Set.Icc (0 : ℝ) 1) (z : UnitCube m),
        let step (u : State) (op : Instr) : State := match op with
          | Sum.inl (b, slot) =>
              let key := (p b, slot)
              Function.update u key (min (u key) (A * B b z))
          | Sum.inr (i, b) =>
              let e := E (i, b)
              let key := (p b, s e)
              Function.update u key (max (u key) ((2 * |e| / h) * a i (x : ℝ) - |e| * B b z))
        let run (prefixOps : List Instr) : State := prefixOps.foldl step (fun _ => 0)
        let F : State := run ops
        (∀ (k : ℕ), k ≤ ops.length → ∀ key : Q × Fin 2,
          run (ops.take k) key ∈ Set.Icc (0 : ℝ) A) ∧
        (∀ b : O,
          (∀ j : Fin m, ((b j).val : ℝ) * t j ≤ (z j : ℝ) ∧
            (z j : ℝ) ≤ (((b j).val : ℝ) + 1) * t j) →
          F (p b, 0) - F (p b, 1) =
            ∑ i : Fin H, E (i, b) * (2 / h) * TaylorDyadic.tent h i.val (x : ℝ)) := by
  /- @proof-region region.target-node.session.17f042210c6c61b5 begin -/
  classical
  intro m H hH J hJ E A hA hE O Q Instr State h t p s isReset B a
  let rank (b : O) : ℕ := ∑ j, (b j).val
  let leRank (b c : O) : Bool := decide (rank b ≤ rank c)
  let cells : List O := (Finset.univ : Finset O).toList.mergeSort leRank
  have permCells : cells.Perm (Finset.univ : Finset O).toList := List.mergeSort_perm _ _
  have ndCells : cells.Nodup := permCells.nodup_iff.mpr (Finset.nodup_toList _)
  have memCells (b : O) : b ∈ cells := permCells.mem_iff.mpr (by simp [Finset.mem_toList])
  have ordCells : cells.Pairwise (fun b c => rank b ≤ rank c) := by
    simpa [leRank, cells] using
      (List.pairwise_mergeSort (le := leRank)
        (by intro b c d; simp [leRank]; exact le_trans)
        (by intro b c; simp [leRank]; exact le_total _ _)
        (Finset.univ : Finset O).toList)
  let small (b : O) : Prop := ∀ j, (b j).val < 2
  let heads : List (Fin H) := (Finset.univ : Finset (Fin H)).toList
  let resets (b : O) : List Instr := if small b then [] else [Sum.inl (b, 0), Sum.inl (b, 1)]
  let writes (b : O) : List Instr := heads.map (fun i => Sum.inr (i, b))
  let block (b : O) : List Instr := resets b ++ writes b
  refine ⟨cells.flatMap block, ?_, ?_, ?_, ?_⟩
  · let test (b : O) : Bool := decide (small b)
    let eSmall : {b : O // small b} ≃ ((j : Fin m) → Fin (min 2 (J j))) :=
      { toFun := fun b j => ⟨(b.val j).val, lt_min (b.property j) (b.val j).isLt⟩
        invFun := fun c => ⟨fun j => ⟨(c j).val, (c j).isLt.trans_le (min_le_right _ _)⟩,
          fun j => (c j).isLt.trans_le (min_le_left _ _)⟩
        left_inv := by intro b; apply Subtype.ext; funext j; apply Fin.ext; rfl
        right_inv := by intro c; funext j; apply Fin.ext; rfl }
    have hsFin : (cells.filter test).toFinset = (Finset.univ : Finset O).filter small := by
      ext b
      simp [List.mem_toFinset, List.mem_filter, memCells, test]
    have hs : (cells.filter test).length = ∏ j : Fin m, min 2 (J j) := by
      rw [← List.toFinset_card_of_nodup (ndCells.filter test), hsFin, ← Fintype.card_subtype small,
        Fintype.card_congr eSmall, Fintype.card_pi]
      simp only [Fintype.card_fin]
    have hc : cells.length = ∏ j : Fin m, J j := by
      rw [permCells.length_eq, Finset.length_toList, Finset.card_univ]
      simp [O, Fintype.card_pi, Fintype.card_fin]
    have noWriteReset (b : O) (l : List (Fin H)) :
        (l.map (fun i => (Sum.inr (i, b) : Instr))).filter isReset = [] := by
      induction l with
      | nil => rfl
      | cons i l ih => simpa [isReset] using ih
    have count (l : List O) : ((l.flatMap block).filter isReset).length +
        2 * (l.filter test).length = 2 * l.length := by
      induction l with
      | nil => rfl
      | cons b l ih =>
        by_cases hb : small b <;>
          simp [List.flatMap_cons, List.filter_append, block, resets, writes, hb, test,
            isReset, noWriteReset] <;> dsimp [block, writes, resets, isReset, test] at ih <;> omega
    have he := count cells
    rw [hs, hc] at he
    omega
  · have headLen : heads.length = H := by simp [heads, Finset.length_toList, Fintype.card_fin]
    have filterWrites (b : O) : ((block b).filter (fun op => !(isReset op))).length = H := by
      have hw (l : List (Fin H)) : ((l.map (fun i => (Sum.inr (i, b) : Instr))).filter
          (fun op => !(isReset op))).length = l.length := by
        induction l with
        | nil => rfl
        | cons i l ih => simpa [isReset] using congrArg Nat.succ ih
      by_cases hb : small b <;> simp [block, resets, hb, writes, List.filter_append, isReset, hw, headLen]
    have total (l : List O) : ((l.flatMap block).filter (fun op => !(isReset op))).length = H * l.length := by
      induction l with
      | nil => simp
      | cons b l ih => simp [List.flatMap_cons, List.filter_append, filterWrites, ih, Nat.mul_add, Nat.add_comm]
    rw [total, permCells.length_eq]
    simp [Finset.length_toList, O, Fintype.card_pi, Fintype.card_fin]
  · intro b slot hm
    by_contra hn
    have hz : m = 0 := by omega
    have noResets (l : List O) : Sum.inl (b, slot) ∉ l.flatMap block := by
      induction l with
      | nil => simp
      | cons c l ih =>
        have hc : small c := by
          intro j
          have := j.isLt
          omega
        simp [List.flatMap_cons, block, resets, hc, writes, ih]
    exact noResets cells hm
  · intro x z step run F
    have hh : 0 < h := by
      change 0 < 1 / (H : ℝ)
      exact div_pos (by norm_num) (by exact_mod_cast (show 0 < H by omega))
    have ht (j : Fin m) : 0 < t j := by
      change 0 < 1 / (J j : ℝ)
      exact div_pos (by norm_num) (by exact_mod_cast (show 0 < J j by have := hJ j; omega))
    have Bnonneg (c : O) : 0 ≤ B c z :=
      Finset.sum_nonneg fun j _ => div_nonneg (le_max_right _ _) (ht j).le
    let v (i : Fin H) (c : O) : ℝ := (2 * |E (i, c)| / h) * a i (x : ℝ) - |E (i, c)| * B c z
    have va (i : Fin H) (c : O) : v i c ≤ |E (i,c)| - |E (i,c)| * B c z := by
      have ha : a i (x : ℝ) ≤ h / 2 := by
        change h / 2 - |(x : ℝ) - _| ≤ h / 2
        linarith [abs_nonneg ((x : ℝ) - ((i.val : ℝ) + 1 / 2) * h)]
      have hk : 0 ≤ 2 * |E (i,c)| / h := by positivity
      have heq : (2 * |E (i,c)| / h) * (h / 2) = |E (i,c)| := by field_simp
      exact sub_le_sub_right ((mul_le_mul_of_nonneg_left ha hk).trans_eq heq) _
    let good (u : State) : Prop := ∀ key, u key ∈ Set.Icc (0 : ℝ) A
    have goodZero : good (fun _ => 0) := fun _ => ⟨le_rfl, hA.le⟩
    have goodStep (u : State) (op : Instr) (hu : good u) : good (step u op) := by
      intro key
      cases op with
      | inl r =>
        rcases r with ⟨c, slot⟩
        change Function.update u (p c,slot) (min (u (p c,slot)) (A * B c z)) key ∈ _
        by_cases hk : key = (p c, slot)
        · subst key
          simpa using (show min (u (p c,slot)) (A * B c z) ∈ Set.Icc (0 : ℝ) A from
            ⟨le_min (hu _).1 (mul_nonneg hA.le (Bnonneg c)), (min_le_left _ _).trans (hu _).2⟩)
        · simpa [hk] using hu key
      | inr r =>
        rcases r with ⟨i, c⟩
        change Function.update u (p c,s (E (i,c))) (max (u (p c,s (E (i,c)))) (v i c)) key ∈ _
        by_cases hk : key = (p c, s (E (i,c)))
        · subst key
          have hv : v i c ≤ A := (va i c).trans (by linarith [hE i c, mul_nonneg (abs_nonneg (E (i,c))) (Bnonneg c)])
          simpa using (show max (u (p c,s (E (i,c)))) (v i c) ∈ Set.Icc (0 : ℝ) A from
            ⟨(hu _).1.trans (le_max_left _ _), max_le (hu _).2 hv⟩)
        · simpa [hk] using hu key
    have goodFold (l : List Instr) (u : State) (hu : good u) : good (l.foldl step u) := by
      induction l generalizing u with
      | nil => exact hu
      | cons op l ih => exact ih _ (goodStep _ _ hu)
    refine ⟨fun k _ => goodFold _ _ goodZero, ?_⟩
    intro b hb
    have Bb : B b z = 0 := by
      change (∑ j, max (((b j).val : ℝ) * t j - (z j : ℝ)) 0 / t j) = 0
      apply Finset.sum_eq_zero
      intro j _
      rw [max_eq_right (sub_nonpos.mpr (hb j).1), zero_div]
    have modSame (c : O) (hc : p c = p b) (j : Fin m) : (c j).val % 2 = (b j).val % 2 :=
      congrArg (fun q : Q => (q j).val) hc
    have rankStrict (c d : O) (hle : ∀ j, (c j).val ≤ (d j).val) (hne : c ≠ d) : rank c < rank d := by
      apply Finset.sum_lt_sum (fun j _ => hle j)
      by_contra! hn
      apply hne
      funext j
      apply Fin.ext
      exact le_antisymm (hle j) (hn j (Finset.mem_univ j))
    have smallEarlier (c : O) (hs : small b) (hr : rank c ≤ rank b) (hn : c ≠ b) : p c ≠ p b := by
      intro hp
      have hle (j : Fin m) : (b j).val ≤ (c j).val := by
        have hm := modSame c hp j
        rw [Nat.mod_eq_of_lt (hs j)] at hm
        omega
      exact (not_lt_of_ge hr) (rankStrict b c hle (Ne.symm hn))
    have barrier (c : O) (hr : rank b ≤ rank c) (hn : c ≠ b) (hp : p c = p b) : 1 ≤ B c z := by
      have hex : ∃ j, (b j).val < (c j).val := by
        by_contra! hn'
        exact (not_lt_of_ge hr) (rankStrict c b hn' hn)
      obtain ⟨j, hj⟩ := hex
      have hd : (b j).val + 2 ≤ (c j).val := by have := modSame c hp j; omega
      have hd' : ((b j).val : ℝ) + 2 ≤ (c j).val := by exact_mod_cast hd
      have hhj : t j ≤ ((c j).val : ℝ) * t j - (z j : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hd' (ht j).le
        linarith [(hb j).2]
      change 1 ≤ ∑ k, max (((c k).val : ℝ) * t k - (z k : ℝ)) 0 / t k
      calc
        1 ≤ max (((c j).val : ℝ) * t j - (z j : ℝ)) 0 / t j := by
          apply (le_div_iff₀ (ht j)).mpr
          simpa only [one_mul] using hhj.trans (le_max_left _ _)
        _ ≤ _ := Finset.single_le_sum
          (f := fun k => max (((c k).val : ℝ) * t k - (z k : ℝ)) 0 / t k)
          (fun k _ => div_nonneg (le_max_right _ _) (ht k).le) (Finset.mem_univ j)
    let inactive (key : Q × Fin 2) (op : Instr) : Prop := ∀ u, good u → step u op key = u key
    have foldInactive (key : Q × Fin 2) (l : List Instr)
        (hl : ∀ op ∈ l, inactive key op) (u : State) (hu : good u) : (l.foldl step u) key = u key := by
      induction l generalizing u with
      | nil => rfl
      | cons op l ih =>
        rw [List.foldl_cons, ih (fun op' hm => hl op' (by simp [hm])) _ (goodStep _ _ hu)]
        exact hl op (by simp) u hu
    have resetInactive (slot : Fin 2) (c : O) (r : Fin 2)
        (hc : p c ≠ p b ∨ 1 ≤ B c z) : inactive (p b,slot) (Sum.inl (c,r)) := by
      intro u hu
      change Function.update u (p c,r) (min (u (p c,r)) (A * B c z)) (p b,slot) = _
      by_cases hk : (p b,slot) = (p c,r)
      · rw [← hk, Function.update_self, min_eq_left]
        rcases hc with hn | hbar
        · exact (hn (congrArg Prod.fst hk).symm).elim
        · exact (hu _).2.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbar hA.le)
      · exact Function.update_of_ne hk _ _
    have writeInactive (slot : Fin 2) (c : O) (i : Fin H)
        (hc : p c ≠ p b ∨ v i c ≤ 0) : inactive (p b,slot) (Sum.inr (i,c)) := by
      intro u hu
      change Function.update u (p c,s (E (i,c))) (max (u (p c,s (E (i,c)))) (v i c)) (p b,slot) = _
      by_cases hk : (p b,slot) = (p c,s (E (i,c)))
      · rw [← hk, Function.update_self, max_eq_left]
        rcases hc with hn | hv
        · exact (hn (congrArg Prod.fst hk).symm).elim
        · exact hv.trans (hu _).1
      · exact Function.update_of_ne hk _ _
    have blockInactive (slot : Fin 2) (c : O) (hc : p c ≠ p b ∨ 1 ≤ B c z)
        (op : Instr) (hm : op ∈ block c) : inactive (p b,slot) op := by
      have hv (i : Fin H) : p c ≠ p b ∨ v i c ≤ 0 := by
        rcases hc with hn | hbar
        · exact Or.inl hn
        · apply Or.inr
          exact (va i c).trans (by
            have hk := mul_le_mul_of_nonneg_left hbar (abs_nonneg (E (i,c)))
            linarith)
      change op ∈ resets c ++ writes c at hm
      simp only [List.mem_append] at hm
      rcases hm with hm | hm
      · by_cases hs : small c
        · simp [resets, hs] at hm
        · simp [resets, hs] at hm
          rcases hm with rfl | rfl
          · exact resetInactive _ _ _ hc
          · exact resetInactive _ _ _ hc
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
        exact writeInactive _ _ _ (hv i)
    have cellsInactive (slot : Fin 2) (l : List O)
        (hl : ∀ c ∈ l, p c ≠ p b ∨ 1 ≤ B c z) (u : State) (hu : good u) :
        ((l.flatMap block).foldl step u) (p b,slot) = u (p b,slot) := by
      induction l generalizing u with
      | nil => rfl
      | cons c l ih =>
        rw [List.flatMap_cons, List.foldl_append,
          ih (fun d hd => hl d (by simp [hd])) _ (goodFold _ _ hu)]
        exact foldInactive _ _ (blockInactive slot c (hl c (by simp))) _ hu
    obtain ⟨early, late, hsplit⟩ := List.append_of_mem (memCells b)
    have horder := List.pairwise_append.mp (hsplit ▸ ordCells)
    have hnodup := List.nodup_append.mp (hsplit ▸ ndCells)
    have earlyOk (hs : small b) (c : O) (hc : c ∈ early) : p c ≠ p b ∨ 1 ≤ B c z :=
      Or.inl (smallEarlier c hs (horder.2.2 c hc b (by simp)) (hnodup.2.2 c hc b (by simp)))
    have lateOk (c : O) (hc : c ∈ late) : p c ≠ p b ∨ 1 ≤ B c z := by
      by_cases hp : p c = p b
      · have hn : c ≠ b := by
          rintro rfl
          exact (List.nodup_cons.mp hnodup.2.1).1 hc
        exact Or.inr (barrier c ((List.pairwise_cons.mp horder.2.1).1 c hc) hn hp)
      · exact Or.inl hp
    let pre : State := (early.flatMap block).foldl step (fun _ => 0)
    let init : State := (resets b).foldl step pre
    let mid : State := (writes b).foldl step init
    have preGood : good pre := goodFold _ _ goodZero
    have initGood : good init := goodFold _ _ preGood
    have midGood : good mid := goodFold _ _ initGood
    have initZero (slot : Fin 2) : init (p b,slot) = 0 := by
      by_cases hs : small b
      · change ((resets b).foldl step pre) (p b,slot) = 0
        simpa only [resets, if_pos hs, List.foldl_nil] using
          (cellsInactive slot early (earlyOk hs) (fun _ => 0) goodZero)
      · have hslt : slot = 0 ∨ slot = 1 := by
          have hlt := slot.isLt
          have he : slot.val = 0 ∨ slot.val = 1 := by omega
          exact he.imp (fun hv => Fin.ext hv) (fun hv => Fin.ext hv)
        rcases hslt with rfl | rfl
        · simpa [init, resets, hs, step, Bb] using (preGood (p b,0)).1
        · simpa [init, resets, hs, step, Bb] using (preGood (p b,1)).1
    have Fmid (slot : Fin 2) : F (p b,slot) = mid (p b,slot) := by
      change ((cells.flatMap block).foldl step (fun _ => 0)) (p b,slot) = _
      rw [hsplit, List.flatMap_append, List.flatMap_cons, List.foldl_append, List.foldl_append]
      rw [show block b = resets b ++ writes b from rfl, List.foldl_append]
      change (((late.flatMap block).foldl step mid) (p b,slot)) = _
      exact cellsInactive slot late lateOk mid midGood
    rw [Fmid, Fmid]
    have support (i : Fin H) (hi : 0 < a i (x : ℝ)) :
        (i.val : ℝ) * h < (x : ℝ) ∧ (x : ℝ) < ((i.val : ℝ) + 1) * h := by
      change 0 < h / 2 - |(x : ℝ) - ((i.val : ℝ) + 1 / 2) * h| at hi
      obtain ⟨hl, hr⟩ := abs_lt.mp (sub_pos.mp hi)
      constructor <;> linarith
    have exclusive (i j : Fin H) (hi : 0 < a i (x : ℝ)) (hj : 0 < a j (x : ℝ)) : i = j := by
      have noLess (k l : Fin H) (hk : 0 < a k (x : ℝ)) (hl : 0 < a l (x : ℝ)) :
          ¬ k.val < l.val := by
        intro hkl
        have hc : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast (show k.val + 1 ≤ l.val by omega)
        exact (not_lt_of_ge ((support l hl).1.le.trans' (mul_le_mul_of_nonneg_right hc hh.le))) (support k hk).2
      apply Fin.ext
      have h₁ := noLess i j hi hj
      have h₂ := noLess j i hj hi
      omega
    have writeZero (i : Fin H) (hi : a i (x : ℝ) ≤ 0) (slot : Fin 2) :
        inactive (p b,slot) (Sum.inr (i,b)) := by
      apply writeInactive slot b i ∘ Or.inr
      change (2 * |E (i,b)| / h) * a i (x : ℝ) - |E (i,b)| * B b z ≤ 0
      rw [Bb, mul_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hi
    let coeff (i : Fin H) : ℝ := E (i,b) * (2 / h) * TaylorDyadic.tent h i.val (x : ℝ)
    have coeffZero (i : Fin H) (hi : a i (x : ℝ) ≤ 0) : coeff i = 0 := by
      change E (i,b) * (2 / h) * max (a i (x : ℝ)) 0 = 0
      rw [max_eq_right hi, mul_zero]
    change mid (p b,0) - mid (p b,1) = ∑ i, coeff i
    by_cases hex : ∃ i, 0 < a i (x : ℝ)
    · obtain ⟨i, hi⟩ := hex
      have other (j : Fin H) (hj : j ≠ i) : a j (x : ℝ) ≤ 0 :=
        le_of_not_gt fun hp => hj (exclusive j i hp hi)
      rw [Finset.sum_eq_single i (fun j _ hj => coeffZero j (other j hj)) (by simp)]
      have memHeads : i ∈ heads := by simp [heads, Finset.mem_toList]
      obtain ⟨l, r, hheads⟩ := List.append_of_mem memHeads
      have ndHeads : heads.Nodup := Finset.nodup_toList _
      have hnd := List.nodup_append.mp (hheads ▸ ndHeads)
      let ws (l' : List (Fin H)) : List Instr := l'.map (fun j => Sum.inr (j,b))
      have inert (l' : List (Fin H)) (hn : i ∉ l') (slot : Fin 2) (u : State) (hu : good u) :
          ((ws l').foldl step u) (p b,slot) = u (p b,slot) := by
        apply foldInactive _ _ _ _ hu
        intro op hm
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        exact writeZero j (other j (fun he => hn (he ▸ hj))) slot
      let before : State := (ws l).foldl step init
      let after : State := step before (Sum.inr (i,b))
      have beforeGood : good before := goodFold _ _ initGood
      have beforeZero (slot : Fin 2) : before (p b,slot) = 0 :=
        (inert l (fun hl => hnd.2.2 i hl i (by simp) rfl) slot init initGood).trans (initZero slot)
      have midAfter (slot : Fin 2) : mid (p b,slot) = after (p b,slot) := by
        change ((heads.map (fun j => (Sum.inr (j,b) : Instr))).foldl step init) (p b,slot) = _
        rw [hheads, List.map_append, List.foldl_append]
        change ((ws r).foldl step after) (p b,slot) = _
        exact inert r (List.nodup_cons.mp hnd.2.1).1 slot after (goodStep before (Sum.inr (i,b)) beforeGood)
      rw [midAfter, midAfter]
      have hv : v i b = (2 * |E (i,b)| / h) * a i (x : ℝ) := by simp [v, Bb]
      have hv0 : 0 ≤ v i b := by rw [hv]; positivity
      change Function.update before (p b,s (E (i,b))) (max (before (p b,s (E (i,b)))) (v i b)) (p b,0) -
        Function.update before (p b,s (E (i,b))) (max (before (p b,s (E (i,b)))) (v i b)) (p b,1) = coeff i
      have hcoeff : coeff i = E (i,b) * (2 / h) * a i (x : ℝ) := by
        change E (i,b) * (2 / h) * max (a i (x : ℝ)) 0 = _
        rw [max_eq_left hi.le]
      have ne01 : (p b, (0 : Fin 2)) ≠ (p b, (1 : Fin 2)) := by
        intro he
        have hf := congrArg Prod.snd he
        exact (by decide : (0 : Fin 2) ≠ 1) hf
      by_cases he : 0 ≤ E (i,b)
      · have hs : s (E (i,b)) = 0 := if_pos he
        rw [hs, Function.update_self, Function.update_of_ne (Ne.symm ne01),
          beforeZero, beforeZero, max_eq_right hv0, sub_zero, hv, hcoeff, abs_of_nonneg he]
        ring
      · have hs : s (E (i,b)) = 1 := if_neg he
        rw [hs, Function.update_of_ne ne01, Function.update_self,
          beforeZero, beforeZero, max_eq_right hv0, hv, hcoeff, abs_of_neg (lt_of_not_ge he)]
        ring
    · have noPos (i : Fin H) : a i (x : ℝ) ≤ 0 := le_of_not_gt fun hi => hex ⟨i, hi⟩
      have midZero (slot : Fin 2) : mid (p b,slot) = 0 := by
        change ((writes b).foldl step init) (p b,slot) = _
        rw [foldInactive _ _ _ _ initGood, initZero]
        intro op hm
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
        exact writeZero i (noPos i) slot
      rw [midZero, midZero, sub_zero, Finset.sum_eq_zero (fun i _ => coeffZero i (noPos i))]
  /- @proof-region region.target-node.session.17f042210c6c61b5 end -/

end

end Statlib.Imported
