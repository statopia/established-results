import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base

import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.MetricSeparated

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
theorem statopia_math_node_1302410938_c59e6dca : ∀ {A : Type*} [MeasurableSpace A] (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ)) (hStar : T311Star F)
    (hClass : ∀ g : A → ℝ, g ∈ F → Measurable g ∧ MemLp g 2 PX)
    (d c : ℝ) (hd : 0 < d) (hc : 8 ≤ c)
    (hDiam : IsLUB {s : ℝ | ∃ g h : A → ℝ,
      g ∈ F ∧ h ∈ F ∧ s = t311Dist PX g h} d)
    (root : A → ℝ) (hRoot : root ∈ F)
    (depth : ℕ) (G : T311Tree A)
    (hTree : T311IsPrunedTree (t311Dist PX) F d c root depth G)
    (f : A → ℝ) (hf : f ∈ F) (J : ℕ) (hJ : 2 ≤ J)
    (hLevel : J - 1 ≤ depth),
    let D := t311Dist PX
    let r := t311Radius d J
    let level := G (J - 2)
    Set.encard {i : Fin level.length | (level.get i).label ∈ t311Ball D F f r} ≤
      t311LocalPacking D F r c ∧
    t311LocalPacking D F r c ≤ t311LocalPacking D F r (2 * c) := by
  /- @proof-region region.external.825759a3cd9200b714b3e13ff7ffd2e3 begin -/
  classical
  intro A mA PX prob F hStar hClass d c hd hc hDiam root hRoot depth G hTree f hf J hJ hLevel
  dsimp only
  let D := t311Dist PX
  let r := t311Radius d J
  change Set.encard {i : Fin (G (J - 2)).length |
      ((G (J - 2)).get i).label ∈ t311Ball D F f r} ≤ t311LocalPacking D F r c ∧
      t311LocalPacking D F r c ≤ t311LocalPacking D F r (2 * c)
  have hc0 : 0 < c := by linarith
  have hr : 0 < r := by unfold r t311Radius; positivity
  have hsym (g h : A → ℝ) : D g h = D h g := by
    unfold D t311Dist
    have he : (fun x : A => (g x - h x) ^ 2) = (fun x : A => (h x - g x) ^ 2) := by
      funext x
      ring
    simp only [he]
  have hself (g : A → ℝ) : D g g = 0 := by simp [D, t311Dist]
  have merge_label (s : ℝ) (z : ℕ × (A → ℝ)) (l : List (T311Node A)) :
      ∀ v ∈ t311Merge D s z l, v.label = z.2 ∨ ∃ u ∈ l, v.label = u.label := by
    induction l with
    | nil => simp [t311Merge]
    | cons u us ih =>
      intro v hv
      by_cases h : D u.label z.2 ≤ s
      · by_cases hp : z.1 ∈ u.parents
        · simp only [t311Merge, if_pos h, if_pos hp, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact Or.inr ⟨v, by simp, rfl⟩
          · exact Or.inr ⟨v, by simp [hv], rfl⟩
        · simp only [t311Merge, if_pos h, if_neg hp, List.mem_cons] at hv
          rcases hv with rfl | hv
          · exact Or.inr ⟨u, by simp, rfl⟩
          · exact Or.inr ⟨v, by simp [hv], rfl⟩
      · simp only [t311Merge, if_neg h, List.mem_cons] at hv
        rcases hv with rfl | hv
        · exact Or.inr ⟨v, by simp, rfl⟩
        · rcases ih v hv with hz | ⟨w, hw, he⟩
          · exact Or.inl hz
          · exact Or.inr ⟨w, by simp [hw], he⟩
  have merge_sep (s : ℝ) (z : ℕ × (A → ℝ)) (l : List (T311Node A)) :
      l.Pairwise (fun u v => s ≤ D u.label v.label) →
        (t311Merge D s z l).Pairwise (fun u v => s ≤ D u.label v.label) := by
    induction l with
    | nil => simp [t311Merge]
    | cons u us ih =>
      intro hl
      rcases List.pairwise_cons.mp hl with ⟨hu, hus⟩
      by_cases h : D u.label z.2 ≤ s
      · by_cases hp : z.1 ∈ u.parents
        · simpa only [t311Merge, if_pos h, if_pos hp] using hl
        · simp only [t311Merge, if_pos h, if_neg hp, List.pairwise_cons]
          exact ⟨hu, hus⟩
      · simp only [t311Merge, if_neg h, List.pairwise_cons]
        refine ⟨?_, ih hus⟩
        intro v hv
        rcases merge_label s z us v hv with hz | ⟨w, hw, he⟩
        · rw [hz]; exact (lt_of_not_ge h).le
        · rw [he]; exact hu w hw
  have fold_sep (s : ℝ) (order : List (ℕ × (A → ℝ))) (l : List (T311Node A)) :
      l.Pairwise (fun u v => s ≤ D u.label v.label) →
        (order.foldl (fun acc z => t311Merge D s z acc) l).Pairwise
          (fun u v => s ≤ D u.label v.label) := by
    induction order generalizing l with
    | nil => exact id
    | cons z zs ih =>
      intro hl
      exact ih _ (merge_sep s z l hl)
  have hSep : (G (J - 2)).Pairwise (fun u v => r / c ≤ D u.label v.label) := by
    rcases hTree with ⟨hroot, hstep⟩
    by_cases hzero : J - 2 = 0
    · simp [hzero, hroot]
    · let k := J - 3
      have hk : k + 1 = J - 2 := by dsimp [k]; omega
      have hkdepth : k + 1 < depth := by omega
      obtain ⟨packs, order, hpacks, horder, hG⟩ := hstep k hkdepth
      rw [← hk, hG]
      by_cases hk0 : k = 0
      · have hn : (List.ofFn packs).length = 1 := by
          rw [List.length_ofFn, hk0, hroot]
          rfl
        obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp hn
        have hpm : p ∈ List.ofFn packs := by simp [hp]
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hpm
        have hpn : p.Nodup := hi ▸ (hpacks i).1
        have hpp : T311Packing D
            (t311Ball D F ((G k).get i).label (d / (2 : ℝ) ^ k)) (d / c) p.toFinset := by
          simpa only [hi, t311Separation, if_pos hk0] using (hpacks i).2.1
        have hpsep : p.Pairwise (fun g h => d / c ≤ D g h) := by
          apply List.pairwise_iff_get.mpr
          intro a b hab
          apply hpp.2 _ _ (List.mem_toFinset.mpr (List.get_mem p a))
            (List.mem_toFinset.mpr (List.get_mem p b))
          intro he
          exact (ne_of_lt hab) (List.nodup_iff_injective_get.mp hpn he)
        have hop : order.Perm (p.map (fun g : A → ℝ => (0, g))) := by
          simpa [hp, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil] using horder
        have hpow : J - 1 = 2 := by omega
        have hrad : r / c ≤ d / c := by
          apply div_le_div_of_nonneg_right _ hc0.le
          simp only [r, t311Radius, hpow]
          norm_num <;> linarith
        have hosep : order.Pairwise (fun (x y : ℕ × (A → ℝ)) => d / c ≤ D x.2 y.2) := by
          apply (hop.pairwise_iff (fun {x y} hxy => (hsym y.2 x.2).symm ▸ hxy)).mpr
          exact List.pairwise_map.mpr hpsep
        rw [if_pos hk0]
        exact List.pairwise_map.mpr (hosep.imp (fun hxy => hrad.trans hxy))
      · have hsepEq : r / c = t311Separation d c k := by
          have hpow : J - 1 = (k + 1) + 1 := by omega
          simp only [r, t311Radius, t311Separation, if_neg hk0, hpow, pow_succ]
          ring
        rw [if_neg hk0, hsepEq]
        exact fold_sep _ _ _ (by simp)
  constructor
  · let l := G (J - 2)
    let label : Fin l.length → (A → ℝ) := fun i => (l.get i).label
    have hsep (i j : Fin l.length) (hne : i ≠ j) : r / c ≤ D (label i) (label j) := by
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact List.pairwise_iff_get.mp hSep i j hij
      · rw [hsym]
        exact List.pairwise_iff_get.mp hSep j i hji
    have hinj : Function.Injective label := by
      intro i j he
      by_contra hn
      have hs := hsep i j hn
      rw [he, hself] at hs
      exact (not_le_of_gt (div_pos hr hc0)) hs
    let I := Finset.univ.filter (fun i : Fin l.length => label i ∈ t311Ball D F f r)
    let P := I.image label
    have hpack : T311Packing D (t311Ball D F f r) (r / c) P := by
      constructor
      · intro g hg
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (show g ∈ P from hg)
        exact (Finset.mem_filter.mp hi).2
      · intro g h hg hh hne
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hg
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hh
        exact hsep i j (fun he => hne (congrArg label he))
    have hI : (↑I : Set (Fin l.length)) = {i | label i ∈ t311Ball D F f r} := by
      ext i
      simp [I]
    change Set.encard {i : Fin l.length | label i ∈ t311Ball D F f r} ≤ _
    rw [← hI, Set.encard_coe_eq_coe_finsetCard, ← Finset.card_image_of_injective I hinj]
    exact le_iSup_of_le ⟨f, hf⟩ (le_iSup_of_le ⟨P, hpack⟩ le_rfl)
  · unfold t311LocalPacking
    refine iSup_le (fun u => iSup_le (fun P => ?_))
    have hmono : r / (2 * c) ≤ r / c := by
      apply div_le_div_of_nonneg_left hr.le hc0
      linarith
    let Q : {Q : Finset (A → ℝ) // T311Packing D (t311Ball D F u.val r) (r / (2 * c)) Q} :=
      ⟨P.val, P.property.1, fun g h hg hh hne => hmono.trans (P.property.2 g h hg hh hne)⟩
    exact le_iSup_of_le u (le_iSup_of_le Q le_rfl)
  /- @proof-region region.external.825759a3cd9200b714b3e13ff7ffd2e3 end -/

end Statlib.Imported

