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
theorem finite_path_displacement_8155aedf : ∀ {A : Type*} [MeasurableSpace A] (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ)) (hF : ∀ f : A → ℝ, f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (d c : ℝ) (hd : 0 < d) (hc : 8 ≤ c)
    (hdiam : ∀ f g : A → ℝ, f ∈ F → g ∈ F → t311Dist PX f g ≤ d)
    (root : A → ℝ) (hroot : root ∈ F) (J : ℕ) (hJ : 1 ≤ J)
    (G : T311Tree A) (hG : T311IsPrunedTree (t311Dist PX) F d c root J G)
    (a L sigma eps : ℝ) (ha : 0 < a) (hL : 0 < L) (hsigma : 0 < sigma)
    (heps : 0 ≤ eps) (n : ℕ) (w : T311Sample A n),
    let D := t311Dist PX
    let p := fun j : ℕ => t311Path D d c a L sigma eps G w (j - 1)
    let h := fun j : ℕ => t311Estimate D d c a L sigma eps root j G w
    (∀ j : ℕ, 1 ≤ j → j ≤ J →
      Function.Injective (fun i : Fin (G (j - 1)).length => ((G (j - 1)).get i).label) ∧
      (∀ i : Fin (G (j - 1)).length, ((G (j - 1)).get i).label ∈ F)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ J → p j < (G (j - 1)).length) ∧
    h 1 = root ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ J → h j ∈ F) ∧
    (∀ j : ℕ, 1 ≤ j → j < J →
      ∃ i : Fin (G j).length, i.val = p (j + 1) ∧ p j ∈ ((G j).get i).parents) ∧
    (∀ j t : ℕ, 1 ≤ j → j ≤ t → t ≤ J →
      D (h j) (h t) ≤ d * (2 + 4 * c) / (c * (2 : ℝ) ^ j)) := by
  /- @proof-region region.target-node.session.972ceebbb76b0c37 begin -/
  classical
  intro A _ PX _ F hF d c hd hc hdiam root hroot J hJ G hG a L sigma eps ha hL hsigma heps n w
  dsimp only
  let D := t311Dist PX
  have hc0 : 0 < c := by linarith
  have hself (f : A → ℝ) : D f f = 0 := by simp [D, t311Dist]
  have hpack (u : A → ℝ) (r s : ℝ) (P : List (A → ℝ))
      (hP : T311MaximalPacking D (t311Ball D F u r) s P) :
      (∀ v ∈ P, v ∈ F ∧ D u v ≤ r) ∧ (u ∈ F → 0 ≤ r → ∃ v, v ∈ P) := by
    rcases hP with ⟨_, hp, hm⟩
    refine ⟨fun v hv => hp.1 (by simpa using hv), ?_⟩
    intro hu hr
    cases P with
    | nil =>
      have hs : T311Packing D (t311Ball D F u r) s {u} := by
        constructor
        · simpa [t311Ball, hself] using And.intro hu hr
        · intro f g hf hg hfg
          simp at hf hg
          exact (hfg (hf.trans hg.symm)).elim
      have hn := hm {u} hs (by simp)
      simp at hn
    | cons v vs => exact ⟨v, by simp⟩
  have htag (l : List (T311Node A)) (packs : Fin l.length → List (A → ℝ))
      (order : List (ℕ × (A → ℝ)))
      (hp : order.Perm ((List.ofFn packs).zipIdx.flatMap
        (fun e => e.1.map (fun f => (e.2, f))))) (k : ℕ) (v : A → ℝ) :
      (k,v) ∈ order ↔ ∃ i : Fin l.length, i.val = k ∧ v ∈ packs i := by
    rw [hp.mem_iff, List.mem_flatMap]
    constructor
    · rintro ⟨⟨P, m⟩, hm, hz⟩
      obtain ⟨f, hf, he⟩ := List.mem_map.mp hz
      cases he
      have he := List.mk_mem_zipIdx_iff_getElem?.mp hm
      have he' : ∃ hm : m < l.length, packs ⟨m, hm⟩ = P := by simpa using he
      obtain ⟨hm', he'⟩ := he'
      exact ⟨⟨m, hm'⟩, rfl, he'.symm ▸ hf⟩
    · rintro ⟨i, rfl, hi⟩
      refine ⟨(packs i, i.val), List.mk_mem_zipIdx_iff_getElem?.mpr ?_, List.mem_map.mpr ⟨v, hi, rfl⟩⟩
      simp [i.isLt]
  have hmerge (s : ℝ) (hs : 0 ≤ s) (z : ℕ × (A → ℝ)) (l : List (T311Node A))
      (hn : (l.map T311Node.label).Nodup) :
      let l' := t311Merge D s z l
      (l'.map T311Node.label).Nodup ∧
      (∀ u ∈ l', u.label = z.2 ∨ u.label ∈ l.map T311Node.label) ∧
      (∀ u ∈ l', ∀ p ∈ u.parents,
        (∃ v ∈ l, v.label = u.label ∧ p ∈ v.parents) ∨ (p = z.1 ∧ D u.label z.2 ≤ s)) ∧
      (∀ u ∈ l, ∀ p ∈ u.parents, ∃ v ∈ l', v.label = u.label ∧ p ∈ v.parents) ∧
      (∃ u ∈ l', z.1 ∈ u.parents) := by
    induction l with
    | nil => simp [t311Merge, hself, hs]
    | cons b bs ih =>
      have hn' := List.nodup_cons.mp (show (b.label :: bs.map T311Node.label).Nodup from hn)
      by_cases hclose : D b.label z.2 ≤ s
      · let b' : T311Node A := ⟨b.label, if z.1 ∈ b.parents then b.parents else z.1 :: b.parents⟩
        have hb'p (p : ℕ) : p ∈ b'.parents ↔ p = z.1 ∨ p ∈ b.parents := by
          by_cases hp : z.1 ∈ b.parents
          · simp only [b', if_pos hp]
            exact ⟨Or.inr, fun hh => hh.elim (fun he => he.symm ▸ hp) id⟩
          · simp [b', hp]
        have hm : t311Merge D s z (b :: bs) = b' :: bs := by
          by_cases hp : z.1 ∈ b.parents <;> cases b <;> simp_all [t311Merge, b']
        dsimp only
        rw [hm]
        refine ⟨hn, ?_, ?_, ?_, ⟨b', by simp, (hb'p _).2 (Or.inl rfl)⟩⟩
        · intro u hu
          rcases List.mem_cons.mp hu with rfl | hu
          · exact Or.inr (by simp [b'])
          · exact Or.inr (by simp [List.mem_map_of_mem hu])
        · intro u hu p hp
          rcases List.mem_cons.mp hu with rfl | hu
          · rcases (hb'p p).mp hp with he | ho
            · exact Or.inr ⟨he, hclose⟩
            · exact Or.inl ⟨b, by simp, rfl, ho⟩
          · exact Or.inl ⟨u, by simp [hu], rfl, hp⟩
        · intro u hu p hp
          rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨b', by simp, rfl, (hb'p _).2 (Or.inr hp)⟩
          · exact ⟨u, by simp [hu], rfl, hp⟩
      · obtain ⟨ihn, ihl, ihr, ihe, u, hu, hpu⟩ := ih hn'.2
        dsimp only
        rw [t311Merge, if_neg hclose]
        refine ⟨List.nodup_cons.mpr ⟨?_, ihn⟩, ?_, ?_, ?_, ⟨u, by simp [hu], hpu⟩⟩
        · intro hb
          obtain ⟨v, hv, he⟩ := List.mem_map.mp hb
          rcases ihl v hv with hz | hz
          · exact hclose (by rw [← he, hz, hself]; exact hs)
          · exact hn'.1 (he ▸ hz)
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inr (by simp)
          · exact (ihl v hv).imp_right (fun h => by simp [h])
        · intro v hv p hp
          rcases List.mem_cons.mp hv with rfl | hv
          · exact Or.inl ⟨v, by simp, rfl, hp⟩
          · exact (ihr v hv p hp).imp_left (fun ⟨q, hq, he, hpq⟩ => ⟨q, by simp [hq], he, hpq⟩)
        · intro v hv p hp
          rcases List.mem_cons.mp hv with rfl | hv
          · exact ⟨v, by simp, rfl, hp⟩
          · obtain ⟨q, hq, he, hpq⟩ := ihe v hv p hp
            exact ⟨q, by simp [hq], he, hpq⟩
  have hfold (s : ℝ) (hs : 0 ≤ s) (order l : List _) (doneOrder : List (ℕ × (A → ℝ)))
      (hn : (l.map T311Node.label).Nodup)
      (hl : ∀ u ∈ l, ∃ p, (p,u.label) ∈ doneOrder)
      (he : ∀ u ∈ l, ∀ p ∈ u.parents, ∃ v, (p,v) ∈ doneOrder ∧ D u.label v ≤ s)
      (hp : ∀ p v, (p,v) ∈ doneOrder → ∃ u ∈ l, p ∈ u.parents) :
      let l' := order.foldl (fun acc z => t311Merge D s z acc) l
      (l'.map T311Node.label).Nodup ∧
      (∀ u ∈ l', ∃ p, (p,u.label) ∈ order ++ doneOrder) ∧
      (∀ u ∈ l', ∀ p ∈ u.parents, ∃ v, (p,v) ∈ order ++ doneOrder ∧ D u.label v ≤ s) ∧
      (∀ p v, (p,v) ∈ order ++ doneOrder → ∃ u ∈ l', p ∈ u.parents) := by
    induction order generalizing l doneOrder with
    | nil => exact ⟨hn, hl, he, hp⟩
    | cons z zs ih =>
      obtain ⟨hn', hl', he', hp', hz⟩ := hmerge s hs z l hn
      have hh := ih (t311Merge D s z l) (z :: doneOrder) hn'
        (by
          intro u hu
          rcases hl' u hu with h | h
          · exact ⟨z.1, by simp [h]⟩
          · obtain ⟨q, hq, hqu⟩ := List.mem_map.mp h
            obtain ⟨p, hh⟩ := hl q hq
            exact ⟨p, by simp [← hqu, hh]⟩)
        (by
          intro u hu p hpu
          rcases he' u hu p hpu with ⟨q, hq, hqu, hpq⟩ | ⟨rfl, hd'⟩
          · obtain ⟨v, hv, hd'⟩ := he q hq p hpq
            exact ⟨v, by simp [hv], hqu ▸ hd'⟩
          · exact ⟨z.2, by simp, hd'⟩)
        (by
          intro p v h
          rcases List.mem_cons.mp h with h | h
          · have hh : p = z.1 := congrArg Prod.fst h
            exact hh ▸ hz
          · obtain ⟨q, hq, hqp⟩ := hp p v h
            obtain ⟨u, hu, _, hup⟩ := hp' q hq p hqp
            exact ⟨u, hu, hup⟩)
      have hm (y : ℕ × (A → ℝ)) : y ∈ zs ++ z :: doneOrder ↔ y ∈ (z :: zs) ++ doneOrder := by
        simp only [List.mem_append, List.mem_cons]
        tauto
      obtain ⟨hn'', hl'', he'', hp''⟩ := hh
      refine ⟨hn'', ?_, ?_, ?_⟩
      · intro u hu
        obtain ⟨p, hp⟩ := hl'' u hu
        exact ⟨p, (hm _).1 hp⟩
      · intro u hu p hp
        obtain ⟨v, hv, hd'⟩ := he'' u hu p hp
        exact ⟨v, (hm _).1 hv, hd'⟩
      · exact fun p v h => hp'' p v ((hm _).2 h)
  have hnorm (f g : A → ℝ) (hf : f ∈ F) (hg : g ∈ F) :
      D f g = (eLpNorm (f - g) 2 PX).toReal := by
    have hm := (hF f hf).2.sub (hF g hg).2
    rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hi : (∫ x, ‖(f - g) x‖ ^ (2 : ℝ) ∂PX) = ∫ x, (f x - g x) ^ (2 : ℕ) ∂PX := by
      congr 1
      funext x
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact sq_abs _
    rw [htwo, hi, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    rfl
  have htri (f g v : A → ℝ) (hf : f ∈ F) (hg : g ∈ F) (hv : v ∈ F) :
      D f v ≤ D f g + D g v := by
    have hfg := (hF f hf).2.sub (hF g hg).2
    have hgv := (hF g hg).2.sub (hF v hv).2
    have hadd : (f - g) + (g - v) = f - v := by
      funext x
      change (f x - g x) + (g x - v x) = f x - v x
      ring
    have hle := eLpNorm_add_le hfg.aestronglyMeasurable hgv.aestronglyMeasurable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [hadd] at hle
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfg.eLpNorm_ne_top, hgv.eLpNorm_ne_top⟩) hle
    rwa [ENNReal.toReal_add hfg.eLpNorm_ne_top hgv.eLpNorm_ne_top, ← hnorm f v hf hv,
      ← hnorm f g hf hg, ← hnorm g v hg hv] at ht
  have hsym (f g : A → ℝ) : D f g = D g f := by
    unfold D t311Dist
    congr 2
    funext x
    ring
  have hflat (ls : List (List (A → ℝ))) (m : ℕ) :
      (ls.zipIdx m |>.flatMap (fun e => e.1.map (fun f => (e.2, f))) |>.map Prod.snd) = ls.flatten := by
    induction ls generalizing m with
    | nil => rfl
    | cons P Ps ih => simp [List.zipIdx_cons, List.map_map, Function.comp_def, ih]
  have hstep (k : ℕ) (hk : k + 1 < J) (hkF : ∀ u ∈ G k, u.label ∈ F) :
      ((G (k + 1)).map T311Node.label).Nodup ∧
      (∀ u ∈ G (k + 1), u.label ∈ F) ∧
      (∀ i : Fin (G k).length, ∃ u ∈ G (k + 1), i.val ∈ u.parents) ∧
      (∀ i : Fin (G k).length, ∀ u ∈ G (k + 1), i.val ∈ u.parents →
        D ((G k).get i).label u.label ≤ d / (2 : ℝ) ^ k + d / ((2 : ℝ) ^ (k + 1) * c)) := by
    obtain ⟨packs, order, hP, ho, hg⟩ := hG.2 k hk
    let s := t311Separation d c k
    let r := d / (2 : ℝ) ^ k
    have htag' (p : ℕ) (v : A → ℝ) : (p,v) ∈ order ↔ ∃ i : Fin (G k).length, i.val = p ∧ v ∈ packs i :=
      htag (G k) packs order ho p v
    have hv (p : ℕ) (v : A → ℝ) (hh : (p,v) ∈ order) : v ∈ F := by
      obtain ⟨i, _, hi⟩ := (htag' p v).1 hh
      exact ((hpack _ _ _ _ (hP i)).1 v hi).1
    have hx (i : Fin (G k).length) : ∃ v, (i.val,v) ∈ order := by
      obtain ⟨v, hi⟩ := (hpack _ _ _ _ (hP i)).2 (hkF _ (List.get_mem _ i)) (by positivity)
      exact ⟨v, (htag' _ _).2 ⟨i, rfl, hi⟩⟩
    have hed (i : Fin (G k).length) (v : A → ℝ) (hh : (i.val,v) ∈ order) :
        D ((G k).get i).label v ≤ r := by
      obtain ⟨i', hi', hv'⟩ := (htag' _ _).1 hh
      have he : i' = i := Fin.ext hi'
      subst i'
      exact ((hpack _ _ _ _ (hP i)).1 v hv').2
    by_cases hzero : k = 0
    · subst k
      rw [if_pos rfl] at hg
      rw [hg]
      have hlen : (G 0).length = 1 := by rw [hG.1]; rfl
      let i₀ : Fin (G 0).length := ⟨0, by omega⟩
      have hls : List.ofFn packs = [packs i₀] := by
        have hl : (List.ofFn packs).length = 1 := by simp [hlen]
        cases heq : List.ofFn packs with
        | nil => simp [heq] at hl
        | cons P Ps =>
          have ht : Ps = [] := by simpa [heq] using hl
          subst Ps
          have hget := List.getElem_ofFn (f := packs) (i := 0) (by omega : 0 < (List.ofFn packs).length)
          simp only [heq, List.getElem_cons_zero] at hget
          rw [hget]
      have hn := (ho.map Prod.snd).nodup_iff.mpr (by rw [hflat, hls]; simpa using (hP i₀).1)
      refine ⟨by simpa [List.map_map, Function.comp_def] using hn, ?_, ?_, ?_⟩
      · intro u hu
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
        exact hv z.1 z.2 hz
      · intro i
        obtain ⟨v, hi⟩ := hx i
        exact ⟨⟨v, [i.val]⟩, List.mem_map.mpr ⟨(i.val,v), hi, rfl⟩, by simp⟩
      · intro i u hu hi
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
        have hp : i.val = z.1 := by simpa using hi
        have hh := hed i z.2 (hp.symm ▸ hz)
        exact hh.trans (le_add_of_nonneg_right (by positivity))
    · have hsep : s = d / ((2 : ℝ) ^ (k + 1) * c) := by simp [s, t311Separation, hzero]
      have hs : 0 ≤ s := by rw [hsep]; positivity
      rw [if_neg hzero] at hg
      rw [hg]
      obtain ⟨hn, hl, he, hp⟩ := hfold s hs order [] [] (by simp) (by simp) (by simp) (by simp)
      refine ⟨hn, ?_, ?_, ?_⟩
      · intro u hu
        obtain ⟨p, hh⟩ := hl u hu
        exact hv p u.label (by simpa using hh)
      · intro i
        obtain ⟨v, hi⟩ := hx i
        exact hp i.val v (by simpa using hi)
      · intro i u hu hi
        obtain ⟨v, hh, hd'⟩ := he u hu i.val hi
        have hh' : (i.val,v) ∈ order := by simpa using hh
        calc
          D ((G k).get i).label u.label ≤ D ((G k).get i).label v + D v u.label :=
            htri _ _ _ (hkF _ (List.get_mem _ i)) (hv _ _ hh') (by obtain ⟨p, hh⟩ := hl u hu; exact hv p _ (by simpa using hh))
          _ ≤ r + s := add_le_add (hed i v hh') (by rwa [hsym v u.label])
          _ = _ := by rw [hsep]
  have hlevels (k : ℕ) (hk : k < J) :
      ((G k).map T311Node.label).Nodup ∧ (∀ u ∈ G k, u.label ∈ F) := by
    induction k with
    | zero => rw [hG.1]; simpa
    | succ k ih =>
      have ht := hstep k hk (ih (by omega)).2
      exact ⟨ht.1, ht.2.1⟩
  have hgetinj (l : List (T311Node A)) (hn : (l.map T311Node.label).Nodup) :
      Function.Injective (fun i : Fin l.length => (l.get i).label) := by
    intro i j hij
    let i' : Fin (l.map T311Node.label).length := ⟨i.val, by simpa using i.isLt⟩
    let j' : Fin (l.map T311Node.label).length := ⟨j.val, by simpa using j.isLt⟩
    have he := List.nodup_iff_injective_get.mp hn (a₁ := i') (a₂ := j')
    apply Fin.ext
    exact congrArg (fun x : Fin (l.map T311Node.label).length => x.val)
      (he (by simpa [i', j', List.get_eq_getElem, List.getElem_map] using hij))
  have hnext (delta zeta : ℝ) (p : ℕ) (l : List (T311Node A))
      (hp : ∃ i : Fin l.length, p ∈ (l.get i).parents) :
      ∃ i : Fin l.length, i.val = t311Next D (c / 2 - 1) delta zeta w p l ∧ p ∈ (l.get i).parents := by
    unfold t311Next
    let kids := (List.ofFn (fun i : Fin l.length => i)).filter
      (fun i => decide (p ∈ (l.get i).parents))
    let score := fun i : Fin l.length => t311Discrepancy D (c / 2 - 1) delta zeta w (l.get i).label
      (kids.map (fun j => (l.get j).label))
    have hkids (i : Fin l.length) : i ∈ kids ↔ p ∈ (l.get i).parents := by
      simp [kids, List.mem_ofFn]
    let select : List (Fin l.length) → ℕ := fun xs => match xs with
      | [] => 0
      | b :: bs => (bs.foldl (fun a j => if score j < score a then j else a) b).val
    change ∃ i : Fin l.length, i.val = select kids ∧ p ∈ (l.get i).parents
    have hsel (bs : List (Fin l.length)) (b : Fin l.length)
        (hb : b ∈ kids) (hs : ∀ j ∈ bs, j ∈ kids) :
        bs.foldl (fun a j => if score j < score a then j else a) b ∈ kids := by
      induction bs generalizing b with
      | nil => exact hb
      | cons j js ih =>
        apply ih
        · change (if score j < score b then j else b) ∈ kids
          split <;> first | exact hb | exact hs j (by simp)
        · exact fun i hi => hs i (by simp [hi])
    obtain ⟨xs, he, hxs⟩ : ∃ xs : List (Fin l.length), kids = xs ∧ xs ≠ [] := by
      obtain ⟨i, hi⟩ := hp
      exact ⟨kids, rfl, fun he => by simpa [he] using (hkids i).2 hi⟩
    cases xs with
    | nil => exact (hxs rfl).elim
    | cons b bs =>
      refine ⟨_, show _ = select kids by rw [he], (hkids _).1 (hsel bs b ?_ ?_)⟩
      · simp [he]
      · intro i hi
        simp [he, hi]
  let q := t311Path D d c a L sigma eps G w
  have hqnext (k : ℕ) (hk : k + 1 < J) (hki : q k < (G k).length) :
      ∃ i : Fin (G (k + 1)).length, i.val = q (k + 1) ∧ q k ∈ ((G (k + 1)).get i).parents := by
    have hstep' := hstep k hk (hlevels k (by omega)).2
    obtain ⟨u, hu, hp⟩ := hstep'.2.2.1 ⟨q k, hki⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hu
    exact hnext _ _ _ _ ⟨i, hp⟩
  have hq (k : ℕ) (hk : k < J) : q k < (G k).length := by
    induction k with
    | zero => change 0 < (G 0).length; simp [hG.1]
    | succ k ih =>
      obtain ⟨i, hi, _⟩ := hqnext k hk (ih (by omega))
      exact hi ▸ i.isLt
  let H := fun j : ℕ => t311Estimate D d c a L sigma eps root j G w
  have hHget (k : ℕ) (hk : k < J) : H (k + 1) = ((G k).get ⟨q k, hq k hk⟩).label := by
    change ((G k).getD (q k) ⟨root, []⟩).label = _
    exact congrArg T311Node.label (List.getD_eq_getElem _ _ (hq k hk))
  have hHF (k : ℕ) (hk : k < J) : H (k + 1) ∈ F := by
    rw [hHget k hk]
    exact (hlevels k hk).2 _ (List.get_mem _ _)
  have hHroot : H 1 = root := by
    change ((G 0).getD 0 ⟨root, []⟩).label = root
    rw [hG.1]
    rfl
  have hHstep (k : ℕ) (hk : k + 1 < J) :
      D (H (k + 1)) (H (k + 2)) ≤ d / (2 : ℝ) ^ k + d / ((2 : ℝ) ^ (k + 1) * c) := by
    have hk' : k < J := by omega
    obtain ⟨i, hi, hp⟩ := hqnext k hk (hq k hk')
    have he : i = ⟨q (k + 1), hq (k + 1) hk⟩ := Fin.ext hi
    rw [hHget k hk', show k + 2 = (k + 1) + 1 by omega, hHget (k + 1) hk, ← he]
    exact (hstep k hk (hlevels k hk').2).2.2.2 ⟨q k, hq k hk'⟩ _ (List.get_mem _ _) hp
  let B := fun k : ℕ => d * (2 + 4 * c) / (c * (2 : ℝ) ^ (k + 1))
  have hB (k : ℕ) : 0 ≤ B k := by dsimp [B]; positivity
  have hBdiff (k : ℕ) :
      B k - B (k + 1) = d / (2 : ℝ) ^ k + d / ((2 : ℝ) ^ (k + 1) * c) := by
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    dsimp only [B]
    rw [pow_succ (2 : ℝ) (k + 1), pow_succ (2 : ℝ) k]
    field_simp [hc0.ne', hp] <;> ring
  have htel (k t : ℕ) (hkt : k ≤ t) (ht : t < J) :
      D (H (k + 1)) (H (t + 1)) ≤ B k - B t := by
    induction t with
    | zero =>
      have he : k = 0 := by omega
      subst k
      rw [hself, sub_self]
    | succ t ih =>
      by_cases he : k = t + 1
      · subst k
        rw [hself, sub_self]
      · have hkt' : k ≤ t := by omega
        have ht' : t < J := by omega
        have hk' : k < J := by omega
        have hd' := hHstep t ht
        rw [← hBdiff] at hd'
        have htr := htri _ _ _ (hHF k hk') (hHF t ht') (hHF (t + 1) ht)
        linarith only [htr, hd', ih hkt' ht']
  refine ⟨?_, ?_, hHroot, ?_, ?_, ?_⟩
  · intro j hj hjJ
    have hh := hlevels (j - 1) (by omega)
    exact ⟨hgetinj _ hh.1, fun i => hh.2 _ (List.get_mem _ i)⟩
  · intro j hj hjJ
    exact hq (j - 1) (by omega)
  · intro j hj hjJ
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact hHF k (by omega)
  · intro j hj hjJ
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    exact hqnext k hjJ (hq k (by omega))
  · intro j t hj hjt htJ
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 1 := ⟨j - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l : ℕ, t = l + 1 := ⟨t - 1, by omega⟩
    exact (htel k l (by omega) (by omega)).trans (sub_le_self _ (hB l))
  /- @proof-region region.target-node.session.972ceebbb76b0c37 end -/

end Statlib.Imported

