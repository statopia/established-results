import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base

import Mathlib.Topology.MetricSpace.Cover
import Mathlib.Topology.MetricSpace.CoveringNumbers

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
theorem statopia_math_node_4144479551_b10526b3 : ∀ {A : Type*} [MeasurableSpace A] (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ)) (hStar : T311Star F)
    (hL2 : ∀ f : A → ℝ, f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (d c : ℝ) (hd : 0 < d)
    (hDiam : IsLUB {r : ℝ | ∃ f g : A → ℝ,
      f ∈ F ∧ g ∈ F ∧ r = t311Dist PX f g} d)
    (hc : 8 ≤ c) (root : A → ℝ) (hRoot : root ∈ F)
    (depth : ℕ) (G : T311Tree A)
    (hG : T311IsPrunedTree (t311Dist PX) F d c root depth G),
    let D := t311Dist PX
    let label := fun (k : ℕ) (v : Fin (G k).length) => ((G k).get v).label
    let offspring := fun (j : ℕ) (u : Fin (G (j - 2)).length) =>
      {v : Fin (G (j - 1)).length | u.val ∈ ((G (j - 1)).get v).parents}
    letI : DecidableEq (A → ℝ) := Classical.decEq _
    (∀ j : ℕ, 3 ≤ j → j ≤ depth → ∀ u : Fin (G (j - 2)).length,
      (∀ f : A → ℝ, f ∈ F → ∃ v : Fin (G (j - 1)).length,
        D (label (j - 1) v) f ≤ t311Delta d c j) ∧
      (Function.Injective (label (j - 1)) ∧
        T311Packing D F (t311Separation d c (j - 2))
          (((G (j - 1)).map T311Node.label).toFinset)) ∧
      (∀ f : A → ℝ, f ∈ t311Ball D F (label (j - 2) u) (t311Radius d j) →
        ∃ v : Fin (G (j - 1)).length, v ∈ offspring j u ∧
          D (label (j - 1) v) f ≤ t311Delta d c j)) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ depth → ∀ u : Fin (G (j - 2)).length,
      (offspring j u).encard ≤ t311LocalPacking D F (t311Radius d j) (2 * c)) := by
  /- @proof-region region.external.754f17806c8c950c9cacc6cc668b4f48 begin -/
  classical
  intro A _ PX _ F hStar hL2 d c hd hDiam hc root hRoot depth G hG
  dsimp only
  have hc0 : 0 < c := by linarith
  have hself (f : A → ℝ) : t311Dist PX f f = 0 := by simp [t311Dist]
  have hnorm (f g : A → ℝ) (hf : f ∈ F) (hg : g ∈ F) :
      t311Dist PX f g = (eLpNorm (f - g) 2 PX).toReal := by
    have hm := (hL2 f hf).2.sub (hL2 g hg).2
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [t311Dist, Real.sqrt_eq_rpow]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _)) _)]
    norm_num [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  have htri (f g w : A → ℝ) (hf : f ∈ F) (hg : g ∈ F) (hw : w ∈ F) :
      t311Dist PX f w ≤ t311Dist PX f g + t311Dist PX g w := by
    have hfg := (hL2 f hf).2.sub (hL2 g hg).2
    have hgw := (hL2 g hg).2.sub (hL2 w hw).2
    have he : (f - g) + (g - w) = f - w := by ext x; change f x - g x + (g x - w x) = f x - w x; ring
    have ht := eLpNorm_add_le hfg.aestronglyMeasurable hgw.aestronglyMeasurable (p := 2) (by norm_num)
    rw [he] at ht
    have ht' := ENNReal.toReal_mono (by finiteness : eLpNorm (f - g) 2 PX + eLpNorm (g - w) 2 PX ≠ ⊤) ht
    rw [ENNReal.toReal_add hfg.eLpNorm_lt_top.ne hgw.eLpNorm_lt_top.ne] at ht'
    simpa only [hnorm f w hf hw, hnorm f g hf hg, hnorm g w hg hw] using ht'
  have hcover (B : Set (A → ℝ)) (s : ℝ) (P : List (A → ℝ))
      (hs0 : 0 ≤ s) (hP : T311MaximalPacking (t311Dist PX) B s P) :
      ∀ f ∈ B, ∃ g ∈ P, t311Dist PX g f ≤ s := by
    intro f hf
    by_contra! hn
    have hsym (x y : A → ℝ) : t311Dist PX x y = t311Dist PX y x := by
      unfold t311Dist
      congr 1
      apply integral_congr_ae
      filter_upwards with a
      ring
    have hs : f ∉ P.toFinset := by
      intro hfP
      have hh := hn f (by simpa using hfP)
      exact (not_lt_of_ge hs0) (by simpa [hself] using hh)
    have hQ : T311Packing (t311Dist PX) B s (insert f P.toFinset) := by
      refine ⟨?_, ?_⟩
      · intro x hx
        change x ∈ insert f P.toFinset at hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hf
        · exact hP.2.1.1 hx
      · intro x y hx hy hxy
        rcases Finset.mem_insert.mp hx with hx | hx <;> rcases Finset.mem_insert.mp hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · rw [hx, hsym]
          exact (hn _ (by simpa using hy)).le
        · rw [hy]
          exact (hn _ (by simpa using hx)).le
        · exact hP.2.1.2 _ _ hx hy hxy
    have he := hP.2.2 _ hQ (by intro x hx; exact Finset.mem_insert_of_mem hx)
    exact hs (he ▸ Finset.mem_insert_self _ _)
  let D := t311Dist PX
  let R := fun (s : ℝ) (a b : T311Node A) => s < D a.label b.label
  let cnt := fun (i : ℕ) (L : List (T311Node A)) => (L.filter (fun a => decide (i ∈ a.parents))).length
  let occ := fun (i : ℕ) (L : List (ℕ × (A → ℝ))) => (L.filter (fun z => decide (z.1 = i))).length
  have hmerge (s : ℝ) (hs : 0 ≤ s) (z : ℕ × (A → ℝ)) (L : List (T311Node A)) :
      let M := t311Merge D s z L
      (∀ v ∈ M, v.label = z.2 ∨ ∃ a ∈ L, a.label = v.label) ∧
      (L.Pairwise (R s) → M.Pairwise (R s)) ∧
      (∀ a ∈ L, ∀ i ∈ a.parents, ∃ v ∈ M, v.label = a.label ∧ i ∈ v.parents) ∧
      (∃ v ∈ M, z.1 ∈ v.parents ∧ D v.label z.2 ≤ s) ∧
      (∀ i, cnt i M ≤ cnt i L + if z.1 = i then 1 else 0) := by
    induction L with
    | nil =>
      simp [t311Merge, R, cnt, hself, D, hs, eq_comm]
      intro i
      by_cases hi : i = z.1 <;> simp [hi]
    | cons a L ih =>
      dsimp only at ih ⊢
      rw [t311Merge]
      by_cases hz : D a.label z.2 ≤ s
      · rw [if_pos hz]
        let b : T311Node A := if z.1 ∈ a.parents then a else ⟨a.label, z.1 :: a.parents⟩
        change (∀ v ∈ b :: L, v.label = z.2 ∨ ∃ w ∈ a :: L, w.label = v.label) ∧
          ((a :: L).Pairwise (R s) → (b :: L).Pairwise (R s)) ∧
          (∀ w ∈ a :: L, ∀ i ∈ w.parents, ∃ v ∈ b :: L, v.label = w.label ∧ i ∈ v.parents) ∧
          (∃ v ∈ b :: L, z.1 ∈ v.parents ∧ D v.label z.2 ≤ s) ∧
          (∀ i, cnt i (b :: L) ≤ cnt i (a :: L) + if z.1 = i then 1 else 0)
        have hb : b.label = a.label := by dsimp [b]; split <;> rfl
        have hp (i : ℕ) : i ∈ b.parents ↔ i = z.1 ∨ i ∈ a.parents := by
          dsimp [b]
          split <;> simp_all [List.mem_cons] <;> aesop
        refine ⟨?_, ?_, ?_, ⟨b, by simp, (hp _).2 (Or.inl rfl), by simpa only [hb] using hz⟩, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr ⟨a, by simp, hb.symm⟩
          · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, rfl⟩
        · intro h
          rw [List.pairwise_cons] at h ⊢
          exact ⟨fun v hv => by simpa only [R, hb] using h.1 v hv, h.2⟩
        · intro v hv i hi
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨b, by simp, hb, (hp _).2 (Or.inr hi)⟩
          · exact ⟨v, List.mem_cons_of_mem _ hv, rfl, hi⟩
        · intro i
          by_cases he : i = z.1
          · subst i
            by_cases ha : z.1 ∈ a.parents <;> simp [cnt, hp, ha] <;> omega
          · have he' : z.1 ≠ i := Ne.symm he
            by_cases ha : i ∈ a.parents <;> simp [cnt, hp, he, he', ha]
      · rw [if_neg hz]
        obtain ⟨hlabels, hsep, hold, hnew, hcount⟩ := ih
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr ⟨v, by simp, rfl⟩
          · rcases hlabels v hv with h | ⟨w, hw, he⟩
            · exact Or.inl h
            · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, he⟩
        · intro h
          rw [List.pairwise_cons] at h ⊢
          refine ⟨?_, hsep h.2⟩
          intro v hv
          rcases hlabels v hv with he | ⟨w, hw, he⟩
          · simpa only [R, he] using lt_of_not_ge hz
          · simpa only [R, he] using h.1 w hw
        · intro v hv i hi
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨v, by simp, rfl, hi⟩
          · obtain ⟨w, hw, he, hiw⟩ := hold v hv i hi
            exact ⟨w, List.mem_cons_of_mem _ hw, he, hiw⟩
        · obtain ⟨v, hv, hp, hdist⟩ := hnew
          exact ⟨v, List.mem_cons_of_mem _ hv, hp, hdist⟩
        · intro i
          have hi := hcount i
          by_cases ha : i ∈ a.parents <;> simp [cnt, ha] at hi ⊢ <;> omega
  have hscan (s : ℝ) (hs : 0 ≤ s) (O : List (ℕ × (A → ℝ))) (L : List (T311Node A)) :
      let M := O.foldl (fun L z => t311Merge D s z L) L
      (∀ v ∈ M, (∃ z ∈ O, z.2 = v.label) ∨ ∃ a ∈ L, a.label = v.label) ∧
      (L.Pairwise (R s) → M.Pairwise (R s)) ∧
      (∀ a ∈ L, ∀ i ∈ a.parents, ∃ v ∈ M, v.label = a.label ∧ i ∈ v.parents) ∧
      (∀ z ∈ O, ∃ v ∈ M, z.1 ∈ v.parents ∧ D v.label z.2 ≤ s) ∧
      (∀ i, cnt i M ≤ cnt i L + occ i O) := by
    induction O generalizing L with
    | nil =>
      simp only [List.foldl, List.not_mem_nil, false_and, exists_false, false_or, occ,
        List.filter_nil, List.length_nil, Nat.add_zero]
      exact ⟨fun v hv => ⟨v, hv, rfl⟩, id, fun a ha i hi => ⟨a, ha, rfl, hi⟩,
        fun _ hz => False.elim hz, fun _ => le_rfl⟩
    | cons z O ih =>
      dsimp only [List.foldl]
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hmerge s hs z L
      obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := ih (t311Merge D s z L)
      refine ⟨?_, fun h => g₂ (h₂ h), ?_, ?_, ?_⟩
      · intro v hv
        rcases g₁ v hv with ⟨w, hw, he⟩ | ⟨a, ha, he⟩
        · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, he⟩
        · rcases h₁ a ha with h | ⟨b, hb, hh⟩
          · exact Or.inl ⟨z, by simp, h.symm.trans he⟩
          · exact Or.inr ⟨b, hb, hh.trans he⟩
      · intro a ha i hi
        obtain ⟨b, hb, he, hib⟩ := h₃ a ha i hi
        obtain ⟨v, hv, hh, hiv⟩ := g₃ b hb i hib
        exact ⟨v, hv, hh.trans he, hiv⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · obtain ⟨b, hb, hib, hd'⟩ := h₄
          obtain ⟨v, hv, he, hiv⟩ := g₃ b hb _ hib
          exact ⟨v, hv, hiv, he ▸ hd'⟩
        · exact g₄ _ hw
      · intro i
        have hh := h₅ i
        have hg := g₅ i
        by_cases he : z.1 = i <;> simp [occ, he] at hh hg ⊢ <;> omega
  let pre := fun (L : List (A → ℝ)) (n : ℕ) => L.map (fun f => (n, f))
  let flat := fun (L : List (List (A → ℝ))) (n : ℕ) =>
    (L.zipIdx n).flatMap (fun e => pre e.1 e.2)
  have hflat (L : List (List (A → ℝ))) (n i : ℕ) :
      (flat L n).filter (fun z => decide (z.1 = i)) =
        if h : n ≤ i ∧ i - n < L.length then pre (L[i - n]'h.2) i else [] := by
    induction L generalizing n with
    | nil => simp [flat]
    | cons a L ih =>
      have he : flat (a :: L) n = pre a n ++ flat L (n + 1) := by
        simp [flat, List.zipIdx_cons, List.flatMap_cons]
      have hap : (pre a n).filter (fun z => decide (z.1 = i)) = if n = i then pre a n else [] := by
        by_cases hn : n = i <;> simp [pre, List.filter_map, Function.comp_def, hn]
      rw [he, List.filter_append, hap, ih]
      by_cases hi : n = i
      · subst i
        simp [pre]
      · have hlt : (n + 1 ≤ i ∧ i - (n + 1) < L.length) ↔
            (n ≤ i ∧ i - n < (a :: L).length) := by simp only [List.length_cons]; omega
        by_cases hb : n ≤ i ∧ i - n < (a :: L).length
        · have hb' := hlt.mpr hb
          rw [if_neg hi, dif_pos hb, dif_pos hb']
          have he' : i - n = (i - (n + 1)) + 1 := by omega
          simp [List.getElem_cons, show i - n ≠ 0 by omega, show i - n - 1 = i - (n + 1) by omega]
        · rw [if_neg hi, dif_neg hb, dif_neg (fun h => hb (hlt.mp h))]
          rfl
  have hpre (k : ℕ) (packs : Fin (G k).length → List (A → ℝ))
      (O : List (ℕ × (A → ℝ))) (hO : O.Perm (flat (List.ofFn packs) 0)) :
      (∀ z ∈ O, ∃ i : Fin (G k).length, z.1 = i.val ∧ z.2 ∈ packs i) ∧
      (∀ i : Fin (G k).length, ∀ f ∈ packs i, (i.val, f) ∈ O) ∧
      (∀ i : Fin (G k).length, occ i.val O = (packs i).length) := by
    have hfilt (i : Fin (G k).length) :
        (flat (List.ofFn packs) 0).filter (fun z => decide (z.1 = i.val)) = pre (packs i) i.val := by
      have hi : 0 ≤ i.val ∧ i.val - 0 < (List.ofFn packs).length := by simpa using i.isLt
      rw [hflat, dif_pos hi]
      simp [List.getElem_ofFn]
    refine ⟨?_, ?_, ?_⟩
    · intro z hz
      have hz' := hO.mem_iff.mp hz
      rcases List.mem_flatMap.mp hz' with ⟨⟨P, n⟩, hpn, hp⟩
      obtain ⟨f, hf, he⟩ := List.mem_map.mp hp
      change (n, f) = z at he
      subst z
      have hh := List.mem_zipIdx hpn
      have hn : n < (G k).length := by simpa using hh.2.1
      refine ⟨⟨n, hn⟩, rfl, ?_⟩
      have he : P = packs ⟨n, hn⟩ := by simpa [List.getElem_ofFn] using hh.2.2
      rwa [he] at hf
    · intro i f hf
      apply hO.mem_iff.mpr
      have hm : (i.val, f) ∈ pre (packs i) i.val := List.mem_map.mpr ⟨f, hf, rfl⟩
      rw [← hfilt i] at hm
      exact (List.mem_filter.mp hm).1
    · intro i
      change ((O.filter _).length) = _
      rw [(hO.filter (fun z => decide (z.1 = i.val))).length_eq, hfilt]
      simp [pre]
  have hcnt (L : List (T311Node A)) (i : ℕ) :
      {v : Fin L.length | i ∈ (L.get v).parents}.encard ≤ (cnt i L : ℕ∞) := by
    induction L with
    | nil =>
      have he : {v : Fin ([] : List (T311Node A)).length | i ∈ (([] : List (T311Node A)).get v).parents} = ∅ := by
        ext v
        exact Fin.elim0 v
      rw [he]
      simp
    | cons a L ih =>
      let S := {v : Fin L.length | i ∈ (L.get v).parents}
      have hj := (Fin.succ_injective L.length).encard_image S
      by_cases ha : i ∈ a.parents
      · have he : {v : Fin (a :: L).length | i ∈ ((a :: L).get v).parents} = insert 0 (Fin.succ '' S) := by
          ext v
          refine Fin.cases ?_ (fun w => ?_) v
          · simp [ha]
          · simp [S, List.get_cons_succ]
        rw [he]
        calc
          _ ≤ (Fin.succ '' S).encard + 1 := Set.encard_insert_le _ _
          _ ≤ (cnt i L : ℕ∞) + 1 := by rw [hj]; exact add_le_add ih le_rfl
          _ = _ := by simp [cnt, ha]
      · have he : {v : Fin (a :: L).length | i ∈ ((a :: L).get v).parents} = Fin.succ '' S := by
          ext v
          refine Fin.cases ?_ (fun w => ?_) v
          · simp [ha]
          · simp [S, List.get_cons_succ]
        rw [he, hj]
        simpa [cnt, ha] using ih
  have hrad (k : ℕ) : t311Radius d (k + 2) = d / (2 : ℝ) ^ k := by
    unfold t311Radius
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
    <;> ring
  have hsepPos (k : ℕ) : 0 < t311Separation d c k := by
    unfold t311Separation
    split <;> positivity
  have hscale (k : ℕ) (hk : k ≠ 0) :
      t311Separation d c k = (d / (2 : ℝ) ^ k) / (2 * c) ∧
      t311Delta d c (k + 2) = 2 * t311Separation d c k := by
    rw [t311Delta, hrad, t311Separation, if_neg hk, pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    constructor <;> field_simp <;> ring
  let lab := fun (k : ℕ) (v : Fin (G k).length) => ((G k).get v).label
  let kids := fun (k : ℕ) (u : Fin (G k).length) => {v : Fin (G (k + 1)).length | u.val ∈ ((G (k + 1)).get v).parents}
  have hsym (f g : A → ℝ) : D f g = D g f := by
    unfold D t311Dist
    congr 1
    apply integral_congr_ae
    filter_upwards with a
    ring
  have hpack (s : ℝ) (hs : 0 ≤ s) (L : List (T311Node A))
      (hL : ∀ v ∈ L, v.label ∈ F) (hp : L.Pairwise (R s)) :
      Function.Injective (fun v : Fin L.length => (L.get v).label) ∧
      T311Packing D F s (L.map T311Node.label).toFinset := by
    have hlt := List.pairwise_iff_get.mp hp
    have hdist (i j : Fin L.length) (hne : i ≠ j) : s < D (L.get i).label (L.get j).label := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt i j h
      · rw [hsym]
        exact hlt j i h
    refine ⟨?_, ?_, ?_⟩
    · intro i j he
      by_contra hn
      have hh := hdist i j hn
      change (L.get i).label = (L.get j).label at he
      dsimp only [D] at hh
      rw [he, hself] at hh
      exact (not_lt_of_ge hs) hh
    · intro f hf
      change f ∈ (L.map T311Node.label).toFinset at hf
      have hm : f ∈ L.map T311Node.label := by simpa using hf
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
      exact hL v hv
    · intro f g hf hg hne
      have hf' : f ∈ L.map T311Node.label := by simpa using hf
      have hg' : g ∈ L.map T311Node.label := by simpa using hg
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hf'
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hg'
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hv
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hw
      exact (hdist i j (fun h => hne (by rw [h]))).le
  have hstep (k : ℕ) (hk : k + 1 < depth) :
      (∀ v, lab (k + 1) v ∈ F) ∧
      (k ≠ 0 → Function.Injective (lab (k + 1)) ∧
        T311Packing D F (t311Separation d c k) (((G (k + 1)).map T311Node.label).toFinset)) ∧
      (∀ u : Fin (G k).length, ∀ f ∈ t311Ball D F (lab k u) (t311Radius d (k + 2)),
        ∃ v ∈ kids k u, D (lab (k + 1) v) f ≤ t311Delta d c (k + 2)) ∧
      (∀ u : Fin (G k).length, lab k u ∈ F →
        (kids k u).encard ≤ t311LocalPacking D F (t311Radius d (k + 2)) (2 * c)) := by
    obtain ⟨packs, O, hp, hO, hEq⟩ := hG.2 k hk
    obtain ⟨hsrc, hocc, hoccCard⟩ := hpre k packs O hO
    let s := t311Separation d c k
    have hs : 0 ≤ s := (hsepPos k).le
    have hmem (z : ℕ × (A → ℝ)) (hz : z ∈ O) : z.2 ∈ F := by
      obtain ⟨u, _, hu⟩ := hsrc z hz
      exact ((hp u).2.1.1 (show z.2 ∈ (packs u).toFinset by simpa using hu)).1
    have hw (u : Fin (G k).length) (hu : lab k u ∈ F) :
        ((packs u).length : ℕ∞) ≤ t311LocalPacking D F (t311Radius d (k + 2)) (2 * c) := by
      have hle : t311Radius d (k + 2) / (2 * c) ≤ s := by
        by_cases h0 : k = 0
        · subst k
          rw [hrad]
          simp only [s, t311Separation, pow_zero, div_one]
          exact div_le_div_of_nonneg_left hd.le hc0 (by linarith)
        · change _ ≤ t311Separation d c k
          rw [hrad, (hscale k h0).1]
      have hP : T311Packing D (t311Ball D F (lab k u) (t311Radius d (k + 2)))
          (t311Radius d (k + 2) / (2 * c)) (packs u).toFinset := by
        rw [hrad]
        exact ⟨(hp u).2.1.1, fun f g hf hg hne => by
          apply le_trans _ ((hp u).2.1.2 f g hf hg hne)
          simpa only [hrad] using hle⟩
      rw [← List.toFinset_card_of_nodup (hp u).1]
      unfold t311LocalPacking
      exact le_trans (le_iSup (fun P : {P // T311Packing D (t311Ball D F (lab k u) (t311Radius d (k + 2)))
        (t311Radius d (k + 2) / (2 * c)) P} => (P.val.card : ℕ∞)) ⟨_, hP⟩)
        (le_iSup_of_le ⟨lab k u, hu⟩ le_rfl)
    have hlocal (u : Fin (G k).length) (f : A → ℝ)
        (hf : f ∈ t311Ball D F (lab k u) (t311Radius d (k + 2))) :
        ∃ g ∈ packs u, D g f ≤ s := by
      rw [hrad] at hf
      exact hcover _ _ _ hs (hp u) f hf
    have hbound (u : Fin (G k).length) (hu : lab k u ∈ F)
        (hh : cnt u.val (G (k + 1)) ≤ occ u.val O) :
        (kids k u).encard ≤ t311LocalPacking D F (t311Radius d (k + 2)) (2 * c) := by
      refine (hcnt _ _).trans (le_trans (ENat.coe_le_coe.mpr ?_) (hw u hu))
      simpa only [hoccCard u] using hh
    by_cases h0 : k = 0
    · have he := hEq
      rw [if_pos h0] at he
      refine ⟨?_, fun hk0 => (hk0 h0).elim, ?_, ?_⟩
      · have hall : ∀ w ∈ G (k + 1), w.label ∈ F := by
          intro w hw'
          rw [he] at hw'
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hw'
          exact hmem z hz
        intro v
        exact hall _ (List.get_mem _ v)
      · intro u f hf
        obtain ⟨g, hg, hdg⟩ := hlocal u f hf
        have hm : (⟨g, [u.val]⟩ : T311Node A) ∈ G (k + 1) := by
          rw [he]
          exact List.mem_map.mpr ⟨(u.val, g), hocc u g hg, rfl⟩
        obtain ⟨v, hv⟩ := List.mem_iff_get.mp hm
        refine ⟨v, ?_, ?_⟩
        · change u.val ∈ ((G (k + 1)).get v).parents
          rw [hv]
          simp
        · have hsc : s = t311Delta d c (k + 2) := by
            change t311Separation d c k = _
            rw [t311Delta, hrad, h0]
            simp [t311Separation]
          simpa only [lab, hv, ← hsc] using hdg
      · intro u hu
        apply hbound u hu
        rw [he]
        simp [cnt, occ, List.filter_map, Function.comp_def, eq_comm]
    · have he := hEq
      rw [if_neg h0] at he
      change G (k + 1) = O.foldl (fun acc z => t311Merge D s z acc) [] at he
      obtain ⟨hlabel, hsep, _, hrep, hcount⟩ := hscan s hs O []
      rw [← he] at hlabel hsep hrep hcount
      have hF : ∀ v ∈ G (k + 1), v.label ∈ F := by
        intro v hv
        rcases hlabel v hv with ⟨z, hz, heq⟩ | ⟨a, ha, _⟩
        · rw [← heq]
          exact hmem z hz
        · simp at ha
      refine ⟨fun v => hF _ (List.get_mem _ v), fun _ => hpack s hs _ hF (hsep (by simp)), ?_, ?_⟩
      · intro u f hf
        obtain ⟨g, hg, hdg⟩ := hlocal u f hf
        obtain ⟨w, hw', hpw, hdw⟩ := hrep (u.val, g) (hocc u g hg)
        obtain ⟨v, hv⟩ := List.mem_iff_get.mp hw'
        refine ⟨v, ?_, ?_⟩
        · change u.val ∈ ((G (k + 1)).get v).parents
          simpa only [hv] using hpw
        · have hgF := hmem (u.val, g) (hocc u g hg)
          have ht := htri w.label g f (hF w hw') hgF hf.1
          have hd' : D w.label f ≤ s + s := ht.trans (add_le_add hdw hdg)
          simpa only [lab, hv, (hscale k h0).2, two_mul] using hd'
      · intro u hu
        apply hbound u hu
        simpa [cnt] using hcount u.val
  have hrootLab (u : Fin (G 0).length) : lab 0 u = root := by
    have hall : ∀ w ∈ G 0, w.label = root := by
      intro w hw
      rw [hG.1] at hw
      have he : w = ⟨root, []⟩ := by simpa using hw
      rw [he]
    exact hall _ (List.get_mem _ u)
  have hparent (k : ℕ) (hk : k + 1 < depth) (u : Fin (G k).length) : lab k u ∈ F := by
    cases k with
    | zero => rw [hrootLab]; exact hRoot
    | succ k => exact (hstep k (by omega)).1 u
  have hrNext (k : ℕ) : t311Radius d (k + 2) = 2 * t311Radius d ((k + 1) + 2) := by
    rw [hrad k, hrad (k + 1), pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp <;> ring
  have hglobal (k : ℕ) (hk : k + 1 < depth) (f : A → ℝ) (hf : f ∈ F) :
      ∃ v : Fin (G (k + 1)).length, D (lab (k + 1) v) f ≤ t311Delta d c (k + 2) := by
    induction k with
    | zero =>
      have hlen : 0 < (G 0).length := by rw [hG.1]; simp
      let u : Fin (G 0).length := ⟨0, hlen⟩
      have hb : f ∈ t311Ball D F (lab 0 u) (t311Radius d (0 + 2)) := by
        refine ⟨hf, ?_⟩
        rw [hrootLab, hrad]
        simp only [pow_zero, div_one]
        exact hDiam.1 ⟨root, f, hRoot, hf, rfl⟩
      obtain ⟨v, _, hv⟩ := (hstep 0 hk).2.2.1 u f hb
      exact ⟨v, hv⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := ih (by omega)
      have hle : t311Delta d c (k + 2) ≤ t311Radius d (k + 1 + 2) := by
        rw [t311Delta, hrNext k, div_le_iff₀ hc0]
        have hr : 0 ≤ t311Radius d (k + 1 + 2) := by rw [hrad]; positivity
        nlinarith [mul_nonneg hr (show 0 ≤ c - 2 by linarith)]
      obtain ⟨v, _, hv⟩ := (hstep (k + 1) hk).2.2.1 u f ⟨hf, hu.trans hle⟩
      exact ⟨v, hv⟩
  constructor
  · intro j hj hdepth
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
    simp only [Nat.add_sub_cancel, show ∀ k : ℕ, k + 2 - 1 = k + 1 by omega]
    intro u
    have hk : k + 1 < depth := by omega
    exact ⟨hglobal k hk, (hstep k hk).2.1 (by omega), (hstep k hk).2.2.1 u⟩
  · intro j hj hdepth
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
    intro u
    have hk : k + 1 < depth := by omega
    exact (hstep k hk).2.2.2 u (hparent k hk u)
  /- @proof-region region.external.754f17806c8c950c9cacc6cc668b4f48 end -/

end Statlib.Imported

