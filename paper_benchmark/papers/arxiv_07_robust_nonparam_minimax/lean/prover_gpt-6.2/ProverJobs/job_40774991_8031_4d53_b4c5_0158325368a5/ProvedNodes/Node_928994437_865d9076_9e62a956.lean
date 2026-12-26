import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5

open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem trim_neg_le_865d9076 : ∀ (n : ℕ) (hn : 0 < n) (hnEven : Even n)
    (zeta : ℝ) (hzetaPos : 0 < zeta) (hzetaLt : zeta < 1 / 4)
    (z : Fin n → ℝ),
    t311Trim zeta (fun j => -z j) ≤ -(t311Trim zeta z) := by
  /- @proof-region region.target-node.session.4e9852dd9878a172 begin -/
  intro n hn hnEven zeta hzetaPos hzetaLt z
  let m := n / 2
  let s := List.ofFn z
  let t := List.ofFn (fun j => -z j)
  let cmp := fun x y : ℝ => decide (x ≤ y)
  let a := (s.take m).mergeSort cmp
  let b := (t.take m).mergeSort cmp
  have ht : t = s.map (fun x => -x) := by
    exact (List.map_ofFn z (fun x => -x)).symm
  have hsort (l : List ℝ) : List.Pairwise (· ≤ ·) (l.mergeSort cmp) := by
    have hp := List.pairwise_mergeSort (le := cmp)
      (fun x y z' hxy hyz => by
        simp only [cmp, decide_eq_true_eq] at hxy hyz ⊢
        exact le_trans hxy hyz)
      (fun x y => by
        rcases le_total x y with h | h <;> simp [cmp, h]) l
    simpa only [cmp, decide_eq_true_eq] using hp
  have pa : a.Perm (s.take m) := List.mergeSort_perm _ _
  have pb : b.Perm (t.take m) := List.mergeSort_perm _ _
  have ha : List.Pairwise (· ≤ ·) a := hsort _
  have hb : List.Pairwise (· ≤ ·) b := hsort _
  have hba : b = a.reverse.map (fun x => -x) := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·))
    · intro x y _ _ hxy hyx
      exact le_antisymm hxy hyx
    · exact hb
    · rw [List.pairwise_map, List.pairwise_reverse]
      simpa using ha
    · have h : (a.reverse.map (fun x => -x)).Perm (t.take m) := by
        rw [ht, ← List.map_take]
        have hr : a.reverse.Perm a := List.reverse_perm a
        exact (hr.trans pa).map _
      exact pb.trans h.symm
  have hm : 0 < m := by
    obtain ⟨r, hr⟩ := hnEven
    dsimp [m]
    omega
  have hlen : a.length = m := by
    rw [pa.length_eq, List.length_take, show s.length = n from List.length_ofFn]
    exact min_eq_left (by dsimp [m]; omega)
  let k := Nat.ceil (zeta * (m : ℝ))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < zeta * (m : ℝ) := mul_pos hzetaPos hmR
  have hlt : zeta * (m : ℝ) < (m : ℝ) / 4 := by
    have hh := mul_lt_mul_of_pos_right hzetaLt hmR
    linarith
  have hkpos : 0 < k := Nat.ceil_pos.mpr hpos
  have hkm : k ≤ m := Nat.ceil_le.mpr (by linarith)
  have hklo : zeta * (m : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
  have hkhi : (k : ℝ) < zeta * (m : ℝ) + 1 := Nat.ceil_lt_add_one hpos.le
  have hf : Nat.floor ((1 - zeta) * (m : ℝ)) = m - k := by
    have hnon : 0 ≤ (1 - zeta) * (m : ℝ) := mul_nonneg (by linarith) hmR.le
    apply (Nat.floor_eq_iff hnon).mpr
    rw [Nat.cast_sub hkm]
    constructor <;> nlinarith only [hklo, hkhi]
  have hkSmall (h : m ≤ 3) : k = 1 := by
    have hh : (m : ℝ) ≤ 3 := by exact_mod_cast h
    have hle : k ≤ 1 := Nat.ceil_le.mpr (by push_cast; linarith)
    omega
  have hkLarge (h : 2 ≤ m) : 2 * k ≤ m := by
    by_cases hh : m ≤ 3
    · rw [hkSmall hh]; omega
    · have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast (show 4 ≤ m by omega)
      have hc : 2 * (k : ℝ) ≤ m := by linarith
      exact_mod_cast hc
  let i := k - 1
  let j := m - k - 1
  have hij : i ≤ j ∧ j < m := by
    by_cases hh : 2 ≤ m
    · have hk := hkLarge hh
      dsimp [i, j]
      omega
    · have hk := hkSmall (by omega)
      dsimp [i, j]
      omega
  have hmon (u v : ℕ) (huv : u ≤ v) (hv : v < m) : a.getD u 0 ≤ a.getD v 0 := by
    rcases lt_or_eq_of_le huv with h | rfl
    · have hv' : v < a.length := by rwa [hlen]
      have hu' : u < a.length := lt_trans h hv'
      rw [List.getD_eq_getElem a 0 hu', List.getD_eq_getElem a 0 hv']
      exact List.pairwise_iff_getElem.mp ha u v hu' hv' h
    · exact le_rfl
  have href (u : ℕ) (hu : u < m) : b.getD u 0 = -a.getD (m - 1 - u) 0 := by
    rw [hba]
    have hu' : u < (a.reverse.map (fun x => -x)).length := by
      simpa only [List.length_map, List.length_reverse, hlen] using hu
    have hr' : m - 1 - u < a.length := by omega
    rw [List.getD_eq_getElem _ 0 hu', List.getElem_map, List.getElem_reverse,
      List.getD_eq_getElem _ 0 hr']
    congr 2 <;> omega
  have hcross : i + j < m := by dsimp [i, j]; omega
  have hbi : b.getD i 0 ≤ -a.getD j 0 := by
    rw [href i (by omega : i < m)]
    exact neg_le_neg (hmon _ _ (by omega) (by omega))
  have hbj : b.getD j 0 ≤ -a.getD i 0 := by
    rw [href j hij.2]
    exact neg_le_neg (hmon _ _ (by omega) (by omega))
  have hbord : b.getD i 0 ≤ b.getD j 0 := by
    rw [href i (by omega : i < m), href j hij.2]
    exact neg_le_neg (hmon _ _ (by have := hij.1; omega) (by omega))
  have haord : a.getD i 0 ≤ a.getD j 0 := hmon i j hij.1 hij.2
  let clip := fun (A B x : ℝ) => if x ≤ A then A else if x ≤ B then x else B
  have hclip (A B x : ℝ) (hAB : A ≤ B) : clip A B x = max A (min B x) := by
    by_cases hx : x ≤ A
    · rw [min_eq_right (hx.trans hAB), max_eq_left_iff.mpr hx]
      simp [clip, hx]
    · have hAx : A ≤ x := le_of_not_ge hx
      by_cases hy : x ≤ B
      · rw [min_eq_right hy, max_eq_right_iff.mpr hAx]
        simp [clip, hx, hy]
      · rw [min_eq_left (le_of_not_ge hy), max_eq_right_iff.mpr hAB]
        simp [clip, hx, hy]
  have hclipNeg (A B x : ℝ) (hAB : A ≤ B) : clip (-B) (-A) (-x) = -clip A B x := by
    rw [hclip _ _ _ (neg_le_neg hAB)]
    by_cases hx : x ≤ A
    · rw [min_eq_left (neg_le_neg hx), max_eq_right_iff.mpr (neg_le_neg hAB)]
      simp [clip, hx]
    · have hAx : A ≤ x := le_of_not_ge hx
      by_cases hy : x ≤ B
      · rw [min_eq_right (neg_le_neg hAx), max_eq_right_iff.mpr (neg_le_neg hy)]
        simp [clip, hx, hy]
      · rw [min_eq_right (neg_le_neg hAx), max_eq_left_iff.mpr (neg_le_neg (le_of_not_ge hy))]
        simp [clip, hx, hy]
  let f := clip (a.getD i 0) (a.getD j 0)
  let g := clip (b.getD i 0) (b.getD j 0)
  have hpoint (x : ℝ) : g (-x) ≤ -f x := by
    change clip (b.getD i 0) (b.getD j 0) (-x) ≤ -clip (a.getD i 0) (a.getD j 0) x
    rw [← hclipNeg _ _ _ haord, hclip _ _ _ hbord, hclip _ _ _ (neg_le_neg haord)]
    exact max_le_max hbi (min_le_min hbj le_rfl)
  have hsum (l : List ℝ) : (l.map (fun x => g (-x))).sum ≤ -(l.map f).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, neg_add]
      exact add_le_add (hpoint x) ih
  change (2 / (n : ℝ)) * ((t.drop m).map (clip (b.getD i 0)
      (b.getD (Nat.floor ((1 - zeta) * (m : ℝ)) - 1) 0))).sum ≤
    -((2 / (n : ℝ)) * ((s.drop m).map (clip (a.getD i 0)
      (a.getD (Nat.floor ((1 - zeta) * (m : ℝ)) - 1) 0))).sum)
  rw [hf]
  change (2 / (n : ℝ)) * ((t.drop m).map g).sum ≤ -((2 / (n : ℝ)) * ((s.drop m).map f).sum)
  rw [ht, ← List.map_drop, List.map_map, neg_mul_eq_mul_neg]
  exact mul_le_mul_of_nonneg_left (hsum (s.drop m)) (by positivity)
  /- @proof-region region.target-node.session.4e9852dd9878a172 end -/

end Statlib.Imported

