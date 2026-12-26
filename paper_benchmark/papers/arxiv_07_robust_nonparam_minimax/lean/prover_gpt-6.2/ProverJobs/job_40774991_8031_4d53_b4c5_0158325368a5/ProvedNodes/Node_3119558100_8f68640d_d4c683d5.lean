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
theorem finite_path_displacement_8f68640d : ∀ {A : Type*} [MeasurableSpace A] (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ))
    (hF : ∀ (f : A → ℝ), f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (d c : ℝ) (hd : 0 < d) (hc : 8 ≤ c)
    (root : A → ℝ) (hroot : root ∈ F)
    (J : ℕ) (hJ : 1 ≤ J) (G : T311Tree A)
    (hG : T311IsPrunedTree (t311Dist PX) F d c root J G)
    (n : ℕ) (a L sigma eps : ℝ) (w : T311Sample A n),
    let D := t311Dist PX
    let h (i : ℕ) := t311Estimate D d c a L sigma eps root i G w
    (∀ (i : ℕ), 1 ≤ i → i ≤ J → h i ∈ F) ∧
      (∀ (i j : ℕ), 2 ≤ i → i ≤ j → j ≤ J →
        D (h i) (h j) ≤ d * (2 + 4 * c) / (c * (2 : ℝ) ^ i)) := by
  /- @proof-region region.target-node.session.2ae3c191c56bf382 begin -/
  intro A m PX hPX F hF d c hd hc root hroot J hJ G hG n a L sigma eps w
  classical
  dsimp only
  let D := t311Dist PX
  let h (i : ℕ) := t311Estimate D d c a L sigma eps root i G w
  change (∀ i, 1 ≤ i → i ≤ J → h i ∈ F) ∧
    (∀ i j, 2 ≤ i → i ≤ j → j ≤ J → D (h i) (h j) ≤ d * (2 + 4 * c) / (c * (2 : ℝ) ^ i))
  have hc0 : 0 < c := by linarith
  have hself (f : A → ℝ) : D f f = 0 := by simp [D, t311Dist]
  have hsym (f g : A → ℝ) : D f g = D g f := by
    unfold D t311Dist
    congr 1
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  have hnorm {f g : A → ℝ} (hf : f ∈ F) (hg : g ∈ F) :
      eLpNorm (f - g) 2 PX = ENNReal.ofReal (D f g) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      ((hF f hf).2.sub (hF g hg).2)]
    have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [htwo, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    unfold D t311Dist
    rw [Real.sqrt_eq_rpow]
    congr 2
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change ‖f x - g x‖ ^ (2 : ℝ) = (f x - g x) ^ (2 : ℕ)
      simpa only [Real.norm_eq_abs, sq_abs, Nat.cast_ofNat] using
        (Real.rpow_natCast ‖f x - g x‖ 2))
  have htri {f g u : A → ℝ} (hf : f ∈ F) (hg : g ∈ F) (hu : u ∈ F) :
      D f u ≤ D f g + D g u := by
    have hle := eLpNorm_add_le ((hF f hf).2.sub (hF g hg).2).aestronglyMeasurable
      ((hF g hg).2.sub (hF u hu).2).aestronglyMeasurable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    have heq : f - g + (g - u) = f - u := by abel
    rw [heq, hnorm hf hu, hnorm hf hg, hnorm hg hu] at hle
    have hnon (v z : A → ℝ) : 0 ≤ D v z := Real.sqrt_nonneg _
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hnon f g) (hnon g u))).1
      (by rwa [ENNReal.ofReal_add (hnon f g) (hnon g u)])
  have hsep (k : ℕ) : 0 ≤ t311Separation d c k := by
    unfold t311Separation
    split <;> positivity
  let edge (p : ℕ) (us : List (T311Node A)) : Prop :=
    ∃ u ∈ us, p ∈ u.parents
  let valid (B : ℕ × (A → ℝ) → Prop) (s : ℝ) (us : List (T311Node A)) : Prop :=
    ∀ u ∈ us, u.label ∈ F ∧
      ∀ p ∈ u.parents, ∃ f : A → ℝ, B (p, f) ∧ D u.label f ≤ s
  have hmerge (B : ℕ × (A → ℝ) → Prop) (s : ℝ) (hs : 0 ≤ s)
      (z : ℕ × (A → ℝ)) (hz : B z) (hzF : z.2 ∈ F) (us : List (T311Node A)) :
      valid B s us →
        valid B s (t311Merge D s z us) ∧
        (∀ p, edge p us → edge p (t311Merge D s z us)) ∧
        edge z.1 (t311Merge D s z us) := by
    induction us with
    | nil =>
      intro _
      rw [t311Merge]
      refine ⟨?_, ?_, ⟨⟨z.2, [z.1]⟩, by simp, by simp⟩⟩
      · intro v hv
        have hv' : v = ⟨z.2, [z.1]⟩ := by simpa using hv
        subst v
        refine ⟨hzF, ?_⟩
        intro p hp
        have hp' : p = z.1 := by simpa using hp
        subst p
        exact ⟨z.2, hz, by simpa only [hself] using hs⟩
      · rintro p ⟨v, hv, _⟩
        simp at hv
    | cons u us ih =>
      intro hv
      have hu := hv u (by simp)
      by_cases hr : D u.label z.2 ≤ s
      · let v : T311Node A := if z.1 ∈ u.parents then u else ⟨u.label, z.1 :: u.parents⟩
        have hl : v.label = u.label := by dsimp [v]; split <;> rfl
        have hp (p : ℕ) : p ∈ v.parents ↔ p = z.1 ∨ p ∈ u.parents := by
          by_cases hz' : z.1 ∈ u.parents
          · simp only [v, if_pos hz']
            constructor
            · exact Or.inr
            · rintro (rfl | hp)
              · exact hz'
              · exact hp
          · simp [v, hz']
        rw [t311Merge, if_pos hr]
        change valid B s (v :: us) ∧ (∀ p, edge p (u :: us) → edge p (v :: us)) ∧
          edge z.1 (v :: us)
        refine ⟨?_, ?_, ⟨v, by simp, (hp z.1).2 (Or.inl rfl)⟩⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · rw [hl]
            refine ⟨hu.1, ?_⟩
            intro p hp'
            rcases (hp p).1 hp' with rfl | hp'
            · exact ⟨z.2, hz, hr⟩
            · exact hu.2 p hp'
          · exact hv t (List.mem_cons.mpr (Or.inr ht))
        · rintro p ⟨t, ht, ht'⟩
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨v, by simp, (hp p).2 (Or.inr ht')⟩
          · exact ⟨t, List.mem_cons.mpr (Or.inr ht), ht'⟩
      · rw [t311Merge, if_neg hr]
        obtain ⟨hi, hmon, v, hv', hp⟩ := ih (fun v hv' => hv v (List.mem_cons.mpr (Or.inr hv')))
        refine ⟨?_, ?_, ⟨v, List.mem_cons.mpr (Or.inr hv'), hp⟩⟩
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht
          · exact hu
          · exact hi t ht
        · rintro p ⟨t, ht, ht'⟩
          rcases List.mem_cons.mp ht with rfl | ht
          · exact ⟨t, by simp, ht'⟩
          · obtain ⟨b, hb, hb'⟩ := hmon p ⟨t, ht, ht'⟩
            exact ⟨b, List.mem_cons.mpr (Or.inr hb), hb'⟩
  have hfold (B : ℕ × (A → ℝ) → Prop) (s : ℝ) (hs : 0 ≤ s)
      (order : List (ℕ × (A → ℝ))) (us : List (T311Node A))
      (horder : ∀ z ∈ order, B z ∧ z.2 ∈ F) (hus : valid B s us) :
      let vs := order.foldl (fun acc z => t311Merge D s z acc) us
      valid B s vs ∧ (∀ p, edge p us → edge p vs) ∧
        (∀ z ∈ order, edge z.1 vs) := by
    induction order generalizing us with
    | nil => exact ⟨hus, fun _ hp => hp, by simp⟩
    | cons z order ih =>
      obtain ⟨hz, hzF⟩ := horder z (by simp)
      obtain ⟨hm, hpres, hnew⟩ := hmerge B s hs z hz hzF us hus
      obtain ⟨hv, hmon, hall⟩ := ih _ (fun z hz => horder z (List.mem_cons.mpr (Or.inr hz))) hm
      rw [List.foldl_cons]
      refine ⟨hv, (fun p hp => hmon p (hpres p hp)), ?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hmon _ hnew
      · exact hall _ ht
  have hstep (k : ℕ) (hk : k + 1 < J)
      (hkF : ∀ u ∈ G k, u.label ∈ F) :
      (∀ u ∈ G (k + 1), u.label ∈ F) ∧
      (∀ p : Fin (G k).length, edge p.val (G (k + 1))) ∧
      (∀ (p : Fin (G k).length) (u : T311Node A), u ∈ G (k + 1) → p.val ∈ u.parents →
        D ((G k).get p).label u.label ≤ d / (2 : ℝ) ^ k + t311Separation d c k) := by
    obtain ⟨packs, order, hpacks, hperm, hlevel⟩ := hG.2 k hk
    let B (z : ℕ × (A → ℝ)) : Prop := ∃ p : Fin (G k).length, p.val = z.1 ∧ z.2 ∈ packs p
    have horder (z : ℕ × (A → ℝ)) : z ∈ order ↔ B z := by
      rw [hperm.mem_iff, List.mem_flatMap]
      constructor
      · rintro ⟨⟨xs, p⟩, hp, hxs⟩
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hxs
        obtain ⟨_, hp', he⟩ := List.mem_zipIdx hp
        have hp'' : p < (G k).length := by simpa using hp'
        refine ⟨⟨p, hp''⟩, rfl, ?_⟩
        rw [he] at hf
        simpa [List.getElem_ofFn] using hf
      · rintro ⟨p, hp, hf⟩
        refine ⟨(packs p, p.val), ?_, List.mem_map.mpr ⟨z.2, hf, ?_⟩⟩
        · apply List.mk_mem_zipIdx_iff_getElem?.2
          have hl : p.val < (List.ofFn packs).length := by simp
          have he : (List.ofFn packs)[p.val] = packs p := by rw [List.getElem_ofFn]
          simp [he]
        · exact Prod.ext hp rfl
    have hball {p : Fin (G k).length} {f : A → ℝ} (hf : f ∈ packs p) :
        f ∈ F ∧ D ((G k).get p).label f ≤ d / (2 : ℝ) ^ k :=
      (hpacks p).2.1.1 (List.mem_toFinset.mpr hf)
    have hpnon (p : Fin (G k).length) : ∃ f, f ∈ packs p := by
      by_contra! hempty
      have hn := List.eq_nil_iff_forall_not_mem.mpr hempty
      let v := ((G k).get p).label
      have hsingle : T311Packing D (t311Ball D F v (d / (2 : ℝ) ^ k))
          (t311Separation d c k) {v} := by
        constructor
        · intro f hf
          have he : f = v := Finset.mem_singleton.mp hf
          subst f
          exact ⟨hkF _ (List.get_mem _ p), by rw [hself]; positivity⟩
        · intro f g hf hg hne
          exact (hne ((Finset.mem_singleton.mp hf).trans (Finset.mem_singleton.mp hg).symm)).elim
      have he := (hpacks p).2.2 {v} hsingle (by simp [hn])
      exact Finset.singleton_ne_empty v (by simpa only [hn, List.toFinset_nil] using he)
    have hGood : ∀ z ∈ order, B z ∧ z.2 ∈ F := by
      intro z hz
      have hb := (horder z).mp hz
      refine ⟨hb, ?_⟩
      obtain ⟨p, _, hp⟩ := hb
      exact (hball hp).1
    have hV : valid B (t311Separation d c k) (G (k + 1)) ∧
        (∀ z ∈ order, edge z.1 (G (k + 1))) := by
      rw [hlevel]
      split
      · constructor
        · intro u hu
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
          obtain ⟨hb, hf⟩ := hGood z hz
          refine ⟨hf, ?_⟩
          intro p hp
          have he : p = z.1 := by simpa using hp
          subst p
          exact ⟨z.2, hb, by simpa only [hself] using hsep k⟩
        · intro z hz
          exact ⟨⟨z.2, [z.1]⟩, List.mem_map.mpr ⟨z, hz, rfl⟩, by simp⟩
      · obtain ⟨hv, _, hcov⟩ := hfold B _ (hsep k) order [] hGood (by intro u hu; simp at hu)
        exact ⟨hv, hcov⟩
    refine ⟨(fun u hu => (hV.1 u hu).1), ?_, ?_⟩
    · intro p
      obtain ⟨f, hf⟩ := hpnon p
      exact hV.2 (p.val, f) ((horder (p.val, f)).2 ⟨p, rfl, hf⟩)
    · intro p u hu hp
      obtain ⟨f, ⟨q, hq, hf⟩, hdist⟩ := (hV.1 u hu).2 p.val hp
      have he : q = p := Fin.ext hq
      subst q
      obtain ⟨hfF, hpf⟩ := hball hf
      rw [hsym u.label f] at hdist
      exact (htri (hkF _ (List.get_mem _ p)) hfF (hV.1 u hu).1).trans (add_le_add hpf hdist)
  have hselect (C delta zeta : ℝ) (p : ℕ) (level : List (T311Node A))
      (he : edge p level) :
      ∃ i : Fin level.length, i.val = t311Next D C delta zeta w p level ∧
        p ∈ (level.get i).parents := by
    let kids := (List.ofFn (fun i : Fin level.length => i)).filter
      (fun i => decide (p ∈ (level.get i).parents))
    let score (i : Fin level.length) := t311Discrepancy D C delta zeta w (level.get i).label
      (kids.map (fun j => (level.get j).label))
    have hin (i : Fin level.length) : i ∈ kids ↔ p ∈ (level.get i).parents := by
      change i ∈ List.filter _ (List.ofFn _) ↔ _
      rw [List.mem_filter]
      simp [List.mem_ofFn]
    obtain ⟨u, hu, hup⟩ := he
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hu
    have hik : i ∈ kids := (hin i).2 (by simpa only [hi] using hup)
    have hkeep (ts : List (Fin level.length)) (b : Fin level.length)
        (hb : b ∈ kids) (ht : ∀ j ∈ ts, j ∈ kids) :
        ts.foldl (fun best j => if score j < score best then j else best) b ∈ kids := by
      induction ts generalizing b with
      | nil => exact hb
      | cons t ts ih =>
        rw [List.foldl_cons]
        apply ih
        · split
          · exact ht t (by simp)
          · exact hb
        · exact fun j hj => ht j (List.mem_cons.mpr (Or.inr hj))
    have hnextEq : t311Next D C delta zeta w p level =
        (fun ts : List (Fin level.length) => match ts with
          | [] => 0
          | b :: bs => (bs.foldl (fun best j => if score j < score best then j else best) b).val)
          kids := rfl
    cases hk : kids with
    | nil => simp [hk] at hik
    | cons b bs =>
      let j := bs.foldl (fun best j => if score j < score best then j else best) b
      refine ⟨j, ?_, (hin j).1 (hkeep bs b (by rw [hk]; simp)
        (fun t ht => by rw [hk]; exact List.mem_cons.mpr (Or.inr ht)))⟩
      rw [hnextEq]
      change j.val = (match kids with
        | [] => 0
        | b :: bs => (bs.foldl (fun best j => if score j < score best then j else best) b).val)
      rw [hk]
  have hlevels (k : ℕ) (hk : k < J) : ∀ u ∈ G k, u.label ∈ F := by
    induction k with
    | zero =>
      rw [hG.1]
      intro u hu
      have he : u = ⟨root, []⟩ := by simpa using hu
      simpa only [he] using hroot
    | succ k ih => exact (hstep k hk (ih (by omega))).1
  let path := t311Path D d c a L sigma eps G w
  have hnext (k : ℕ) (hk : k + 1 < J) (p : Fin (G k).length) (hp : p.val = path k) :
      ∃ q : Fin (G (k + 1)).length, q.val = path (k + 1) ∧ p.val ∈ ((G (k + 1)).get q).parents := by
    have he := (hstep k hk (hlevels k (by omega))).2.1 p
    have hn := hselect (c / 2 - 1) (t311Delta d c (k + 2))
      (t311Zeta eps a L sigma (t311Delta d c (k + 2))) p.val (G (k + 1)) he
    simpa only [hp, path, t311Path] using hn
  have hpath (k : ℕ) (hk : k < J) : path k < (G k).length := by
    induction k with
    | zero => simp [path, t311Path, hG.1]
    | succ k ih =>
      obtain ⟨q, hq, _⟩ := hnext k hk ⟨path k, ih (by omega)⟩ rfl
      exact hq ▸ q.isLt
  have hlabel (k : ℕ) (p : Fin (G k).length) (hp : p.val = path k) :
      h (k + 1) = ((G k).get p).label := by
    have he : k + 1 - 1 = k := by omega
    simp only [h, t311Estimate, he, ← show path k = t311Path D d c a L sigma eps G w k from rfl,
      ← hp, List.getD_eq_getElem _ _ p.isLt, List.get_eq_getElem]
  have hmem (i : ℕ) (hi : 1 ≤ i) (hiJ : i ≤ J) : h i ∈ F := by
    let k := i - 1
    have hk : k < J := by dsimp [k]; omega
    have he : k + 1 = i := by dsimp [k]; omega
    let p : Fin (G k).length := ⟨path k, hpath k hk⟩
    rw [← he, hlabel k p rfl]
    exact hlevels k hk _ (List.get_mem _ p)
  have hedge (k : ℕ) (hk : k + 1 < J) :
      D (h (k + 1)) (h (k + 1 + 1)) ≤ d / (2 : ℝ) ^ k + t311Separation d c k := by
    let p : Fin (G k).length := ⟨path k, hpath k (by omega)⟩
    obtain ⟨q, hq, hp⟩ := hnext k hk p rfl
    rw [hlabel k p rfl, hlabel (k + 1) q hq]
    exact (hstep k hk (hlevels k (by omega))).2.2 p _ (List.get_mem _ q) hp
  let E (i : ℕ) : ℝ := d * (2 + 4 * c) / (c * (2 : ℝ) ^ i)
  have hE (i : ℕ) : 0 ≤ E i := by dsimp [E]; positivity
  have hdiff (k : ℕ) (hk : k ≠ 0) :
      d / (2 : ℝ) ^ k + t311Separation d c k = E (k + 1) - E (k + 1 + 1) := by
    simp only [E, t311Separation, if_neg hk, pow_succ]
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp [hpow, ne_of_gt hc0]
    <;> ring
  have htel (i j : ℕ) (hi : 2 ≤ i) (hij : i ≤ j) (hj : j ≤ J) :
      D (h i) (h j) ≤ E i - E j := by
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases he : i = j + 1
      · subst i
        rw [hself, sub_self]
      · have hij' : i ≤ j := by omega
        have hj' : j ≤ J := by omega
        let k := j - 1
        have hk : k + 1 = j := by dsimp [k]; omega
        have hk0 : k ≠ 0 := by dsimp [k]; omega
        have hl := hedge k (by omega)
        rw [hdiff k hk0, hk] at hl
        calc
          D (h i) (h (j + 1)) ≤ D (h i) (h j) + D (h j) (h (j + 1)) :=
            htri (hmem i (by omega) (by omega)) (hmem j (by omega) hj')
              (hmem (j + 1) (by omega) hj)
          _ ≤ (E i - E j) + (E j - E (j + 1)) := add_le_add (ih hij' hj') hl
          _ = E i - E (j + 1) := by ring
  refine ⟨hmem, fun i j hi hij hj => ?_⟩
  exact (htel i j hi hij hj).trans (by linarith [hE j])
  /- @proof-region region.target-node.session.2ae3c191c56bf382 end -/

end Statlib.Imported

