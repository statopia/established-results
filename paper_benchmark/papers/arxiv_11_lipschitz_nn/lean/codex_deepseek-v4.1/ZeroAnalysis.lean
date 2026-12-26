import ZeroDecomp
import Restriction

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Commutativity of coordinate interpolation and detail operators -/

lemma updCoord_comm {d : ℕ} {i j : Fin d} (hij : i ≠ j) (v w : ℝ) (x : E d) :
    updCoord i v (updCoord j w x) = updCoord j w (updCoord i v x) := by
  ext k
  by_cases hki : k = i
  · subst k
    simp [hij]
  · by_cases hkj : k = j
    · subst k
      simp [hij.symm]
    · simp [hki, hkj]

lemma opI_comm_any {d : ℕ} {i j : Fin d} (hij : i ≠ j) (K L : ℕ)
    (f : E d → ℝ) : opI i K (opI j L f) = opI j L (opI i K f) := by
  funext x
  simp only [opI_apply]
  have hleft : ∀ m : Fin (K + 1),
      (∑ n : Fin (L + 1),
        f (updCoord j ((n : ℝ) / (L : ℝ))
            (updCoord i ((m : ℝ) / (K : ℝ)) x)) *
          tent ((L : ℝ) * (updCoord i ((m : ℝ) / (K : ℝ)) x).ofLp j - (n : ℝ))) *
        tent ((K : ℝ) * x.ofLp i - (m : ℝ)) =
      ∑ n : Fin (L + 1),
        f (updCoord j ((n : ℝ) / (L : ℝ))
            (updCoord i ((m : ℝ) / (K : ℝ)) x)) *
          tent ((L : ℝ) * x.ofLp j - (n : ℝ)) *
          tent ((K : ℝ) * x.ofLp i - (m : ℝ)) := by
    intro m
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro n _
    rw [updCoord_of_ne hij.symm]
  calc
    (∑ m : Fin (K + 1),
        (∑ n : Fin (L + 1),
          f (updCoord j ((n : ℝ) / (L : ℝ))
              (updCoord i ((m : ℝ) / (K : ℝ)) x)) *
            tent ((L : ℝ) * (updCoord i ((m : ℝ) / (K : ℝ)) x).ofLp j - (n : ℝ))) *
          tent ((K : ℝ) * x.ofLp i - (m : ℝ)))
        = ∑ m : Fin (K + 1), ∑ n : Fin (L + 1),
            f (updCoord j ((n : ℝ) / (L : ℝ))
                (updCoord i ((m : ℝ) / (K : ℝ)) x)) *
              tent ((L : ℝ) * x.ofLp j - (n : ℝ)) *
              tent ((K : ℝ) * x.ofLp i - (m : ℝ)) := by
          apply Finset.sum_congr rfl
          intro m _
          exact hleft m
    _ = ∑ n : Fin (L + 1), ∑ m : Fin (K + 1),
            f (updCoord j ((n : ℝ) / (L : ℝ))
                (updCoord i ((m : ℝ) / (K : ℝ)) x)) *
              tent ((L : ℝ) * x.ofLp j - (n : ℝ)) *
              tent ((K : ℝ) * x.ofLp i - (m : ℝ)) := by
          rw [Finset.sum_comm]
    _ = ∑ n : Fin (L + 1), ∑ m : Fin (K + 1),
            f (updCoord i ((m : ℝ) / (K : ℝ))
                (updCoord j ((n : ℝ) / (L : ℝ)) x)) *
              tent ((K : ℝ) * x.ofLp i - (m : ℝ)) *
              tent ((L : ℝ) * x.ofLp j - (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n _
          apply Finset.sum_congr rfl
          intro m _
          rw [updCoord_comm hij ((m : ℝ) / (K : ℝ)) ((n : ℝ) / (L : ℝ)) x]
          ring
    _ = ∑ n : Fin (L + 1),
        (∑ m : Fin (K + 1),
          f (updCoord i ((m : ℝ) / (K : ℝ))
              (updCoord j ((n : ℝ) / (L : ℝ)) x)) *
            tent ((K : ℝ) * (updCoord j ((n : ℝ) / (L : ℝ)) x).ofLp i - (m : ℝ))) *
          tent ((L : ℝ) * x.ofLp j - (n : ℝ)) := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro m _
          rw [updCoord_of_ne hij]

lemma opI_sub {d : ℕ} (i : Fin d) (K : ℕ) (f g : E d → ℝ) :
    opI i K (fun x => f x - g x) = fun x => opI i K f x - opI i K g x := by
  funext x
  simp only [opI_apply, sub_mul, Finset.sum_sub_distrib]

lemma opI_add {d : ℕ} (i : Fin d) (K : ℕ) (f g : E d → ℝ) :
    opI i K (fun x => f x + g x) = fun x => opI i K f x + opI i K g x := by
  funext x
  simp only [opI_apply, add_mul, Finset.sum_add_distrib]

lemma opI_opDelta_comm {d : ℕ} {i j : Fin d} (hij : i ≠ j) (K m : ℕ)
    (f : E d → ℝ) : opI i K (opDelta j m f) = opDelta j m (opI i K f) := by
  funext x
  simp only [opDelta_apply]
  have h1 : opI i K (opILevel j (m + 1) f) = opILevel j (m + 1) (opI i K f) := by
    simpa [opILevel] using opI_comm_any (d := d) hij K (2 ^ (m + 1)) f
  have h2 : opI i K (opILevel j m f) = opILevel j m (opI i K f) := by
    simpa [opILevel] using opI_comm_any (d := d) hij K (2 ^ m) f
  have hsub := congrFun (opI_sub (d := d) i K (opILevel j (m + 1) f)
    (opILevel j m f)) x
  change opI i K (fun z => opILevel j (m + 1) f z - opILevel j m f z) x =
    opILevel j (m + 1) (opI i K f) x - opILevel j m (opI i K f) x
  rw [hsub, h1, h2]

lemma opDelta_sub {d : ℕ} (i : Fin d) (m : ℕ) (f g : E d → ℝ) :
    opDelta i m (fun x => f x - g x) =
      fun x => opDelta i m f x - opDelta i m g x := by
  funext x
  simp only [opDelta_apply, opILevel]
  have h1 := congrFun (opI_sub (d := d) i (2 ^ (m + 1)) f g) x
  have h2 := congrFun (opI_sub (d := d) i (2 ^ m) f g) x
  rw [h1, h2]
  ring

lemma opDelta_comm_any {d : ℕ} {i j : Fin d} (hij : i ≠ j) (l m : ℕ)
    (f : E d → ℝ) : opDelta i l (opDelta j m f) = opDelta j m (opDelta i l f) := by
  funext x
  simp only [opDelta_apply]
  have h1 : opILevel i (l + 1) (opDelta j m f) = opDelta j m (opILevel i (l + 1) f) := by
    simpa [opILevel] using opI_opDelta_comm (d := d) hij (2 ^ (l + 1)) m f
  have h2 : opILevel i l (opDelta j m f) = opDelta j m (opILevel i l f) := by
    simpa [opILevel] using opI_opDelta_comm (d := d) hij (2 ^ l) m f
  rw [h1, h2]
  have hsub := congrFun (opDelta_sub (d := d) j m
    (opILevel i (l + 1) f) (opILevel i l f)) x
  rw [← hsub]
  rfl

/-! ## Option-labelled coordinate operators and their permutation invariance -/

noncomputable def optOp {d J : ℕ} (i : Fin d) (o : Option (Fin J)) :
    (E d → ℝ) → (E d → ℝ) :=
  match o with
  | none => opI i 1
  | some l => opDelta i l.val

lemma optOp_comm {d J : ℕ} {i j : Fin d} (hij : i ≠ j)
    (oi oj : Option (Fin J)) (f : E d → ℝ) :
    optOp i oi (optOp j oj f) = optOp j oj (optOp i oi f) := by
  cases oi with
  | none =>
      cases oj with
      | none => exact opI_comm_any hij 1 1 f
      | some m => simpa [optOp] using opI_opDelta_comm (d := d) hij 1 m.val f
  | some l =>
      cases oj with
      | none => simpa [optOp] using (opI_opDelta_comm (d := d) hij.symm 1 l.val f).symm
      | some m => simpa [optOp] using opDelta_comm_any hij l.val m.val f

noncomputable def optOpList {d J : ℕ} : List (Fin d) → (Fin d → Option (Fin J)) →
    (E d → ℝ) → (E d → ℝ)
  | [], _, f => f
  | i :: is, σ, f => optOp i (σ i) (optOpList is σ f)

lemma optOpList_append {d J : ℕ} (L₁ L₂ : List (Fin d)) (σ : Fin d → Option (Fin J))
    (f : E d → ℝ) :
    optOpList (L₁ ++ L₂) σ f = optOpList L₁ σ (optOpList L₂ σ f) := by
  induction L₁ with
  | nil => rfl
  | cons i is ih =>
      simp only [List.cons_append, optOpList, ih]

lemma optOpList_swap {d J : ℕ} (L₁ L₂ : List (Fin d)) {i j : Fin d} (hij : i ≠ j)
    (σ : Fin d → Option (Fin J)) (f : E d → ℝ) :
    optOpList (L₁ ++ i :: j :: L₂) σ f =
      optOpList (L₁ ++ j :: i :: L₂) σ f := by
  induction L₁ with
  | nil =>
      simpa [optOpList] using optOp_comm (J := J) hij (σ i) (σ j)
        (optOpList L₂ σ f)
  | cons a as ih =>
      simpa [optOpList] using congrArg (optOp a (σ a)) ih

lemma optOpList_perm {d J : ℕ} {L₁ L₂ : List (Fin d)} (hp : L₁.Perm L₂)
    (σ : Fin d → Option (Fin J)) (f : E d → ℝ) :
    optOpList L₁ σ f = optOpList L₂ σ f := by
  induction hp with
  | nil => rfl
  | cons x _ ih =>
      simpa [optOpList] using congrArg (optOp x (σ x)) ih
  | swap x y l =>
      by_cases hxy : x = y
      · subst y; rfl
      · simpa [List.cons_append, List.append_assoc] using
          (optOpList_swap (J := J) [] l hxy σ f).symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

noncomputable def activeList {d J : ℕ} (σ : Fin d → Option (Fin J)) : List (Fin d) :=
  (List.finRange d).filter (fun i => Option.isSome (σ i))

noncomputable def inactiveList {d J : ℕ} (σ : Fin d → Option (Fin J)) : List (Fin d) :=
  (List.finRange d).filter (fun i => !Option.isSome (σ i))

lemma activeList_nodup {d J : ℕ} (σ : Fin d → Option (Fin J)) : (activeList σ).Nodup :=
  (List.nodup_finRange d).filter _

lemma inactiveList_nodup {d J : ℕ} (σ : Fin d → Option (Fin J)) : (inactiveList σ).Nodup :=
  (List.nodup_finRange d).filter _

lemma activeList_append_inactiveList_perm {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    (activeList σ ++ inactiveList σ).Perm (List.finRange d) := by
  exact filter_append_filter_not_perm (fun i => Option.isSome (σ i)) (List.finRange d)

lemma optOpList_grouped {d J : ℕ} (σ : Fin d → Option (Fin J)) (f : E d → ℝ) :
    optOpList (List.finRange d) σ f =
      optOpList (activeList σ) σ (optOpList (inactiveList σ) σ f) := by
  have h1 := optOpList_perm (activeList_append_inactiveList_perm σ) σ f
  rw [← h1, optOpList_append]

lemma inactive_optOp_is_opI {d J : ℕ} (σ : Fin d → Option (Fin J))
    {i : Fin d} (hi : i ∈ inactiveList σ) : σ i = none := by
  have hmem := (List.mem_filter.mp hi).2
  cases h : σ i with
  | none => rfl
  | some l => simp [h] at hmem

lemma optOpList_inactive_eq_opI {d J : ℕ} (σ : Fin d → Option (Fin J))
    (L : List (Fin d)) (hL : ∀ i ∈ L, σ i = none) (f : E d → ℝ) :
    optOpList L σ f = opIList L 1 f := by
  induction L with
  | nil => rfl
  | cons i is ih =>
      have hσi : σ i = none := hL i (by simp)
      have htail : ∀ j ∈ is, σ j = none := fun j hj => hL j (by simp [hj])
      simp [optOpList, opIList, optOp, hσi, ih htail]

lemma inactiveList_property {d J : ℕ} (σ : Fin d → Option (Fin J))
    {i : Fin d} (hi : i ∈ inactiveList σ) : σ i = none :=
  inactive_optOp_is_opI σ hi

lemma optOpList_inactiveList_eq_opI {d J : ℕ} (σ : Fin d → Option (Fin J))
    (f : E d → ℝ) :
    optOpList (inactiveList σ) σ f = opIList (inactiveList σ) 1 f :=
  optOpList_inactive_eq_opI σ (inactiveList σ)
    (fun _ hi => inactive_optOp_is_opI σ hi) f

lemma optOpList_active_aux {d J : ℕ} (σ : Fin d → Option (Fin J))
    (L : List (Fin d)) (hL : ∀ i ∈ L, σ i ≠ none) (f : E d → ℝ) :
    optOpList L σ f =
      L.foldr
        (fun i g x => match σ i with
          | none => g x
          | some l => opDelta i l.val g x) f := by
  induction L with
  | nil => rfl
  | cons i is ih =>
      have hsome : σ i ≠ none := hL i (by simp)
      have htail : ∀ j ∈ is, σ j ≠ none := fun j hj => hL j (by simp [hj])
      cases hσi : σ i with
      | none => exact False.elim (hsome hσi)
      | some l => simp [optOpList, optOp, hσi, ih htail]

lemma optOpList_active {d J : ℕ} (σ : Fin d → Option (Fin J))
    (f : E d → ℝ) :
    optOpList (activeList σ) σ f =
      (activeList σ).foldr
        (fun i g x => match σ i with
          | none => g x
          | some l => opDelta i l.val g x) f :=
  optOpList_active_aux σ (activeList σ) (fun i hi => by
    have hm := (List.mem_filter.mp hi).2
    cases h : σ i <;> simp [h] at hm ⊢) f

/-! ## Expansion of interpolation at the coarsest grid -/

lemma opI_one {d : ℕ} (i : Fin d) (g : E d → ℝ) {x : E d} (hx : x ∈ cube d) :
    opI i 1 g x =
      (1 - x.ofLp i) * g (updCoord i 0 x) +
        x.ofLp i * g (updCoord i 1 x) := by
  rw [opI_apply, Fin.sum_univ_two]
  have hx0 := (hx i).1
  have hx1 := (hx i).2
  have ht0 : tent (x.ofLp i) = 1 - x.ofLp i := tent_eq_one_sub hx0 hx1
  have ht1 : tent (x.ofLp i - 1) = x.ofLp i :=
    (tent_eq_of_mem_Icc hx0 hx1).2
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, sub_zero,
    Fin.val_one, Nat.cast_one, mul_one, div_one, one_mul]
  rw [ht0, ht1]
  ring

noncomputable def finRangeSubtypeEquiv (d : ℕ) :
    {i : Fin d // i ∈ List.finRange d} ≃ Fin d where
  toFun i := i.1
  invFun i := ⟨i, List.mem_finRange i⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl

noncomputable def listConsBoolEquiv {d : ℕ} (i : Fin d) (is : List (Fin d))
    (hi : i ∉ is) : ({j : Fin d // j ∈ i :: is} → Bool) ≃
      (Bool × ({j : Fin d // j ∈ is} → Bool)) where
  toFun ε := (ε ⟨i, by simp⟩, fun j => ε ⟨j.1, by simp [j.2]⟩)
  invFun p j := by
    classical
    exact if h : j.1 = i then p.1 else p.2 ⟨j.1, by
      rcases List.mem_cons.mp j.2 with h' | h'
      · exact False.elim (h h')
      · exact h'⟩
  left_inv ε := by
    funext j
    dsimp
    by_cases hji : j.1 = i
    · have hj : j = (⟨i, by simp⟩ : {j : Fin d // j ∈ i :: is}) := Subtype.ext hji
      rw [hj]
      simp
    · simp [hji]
  right_inv p := by
    rcases p with ⟨q, τ⟩
    apply Prod.ext
    · simp
    · funext j
      have hji : j.1 ≠ i := fun h => hi (h ▸ j.2)
      simp [hji]

noncomputable def setOnList {d : ℕ} (S : List (Fin d))
    (ε : {i : Fin d // i ∈ S} → Bool) (x : E d) : E d :=
  WithLp.toLp 2 (fun i => if h : i ∈ S then (if ε ⟨i, h⟩ then (1 : ℝ) else 0) else x.ofLp i)

@[simp] lemma setOnList_apply {d : ℕ} (S : List (Fin d))
    (ε : {i : Fin d // i ∈ S} → Bool) (x : E d) (i : Fin d) :
    (setOnList S ε x).ofLp i =
      if h : i ∈ S then (if ε ⟨i, h⟩ then (1 : ℝ) else 0) else x.ofLp i := rfl

lemma setOnList_comm_upd {d : ℕ} {S : List (Fin d)} {i : Fin d} (hi : i ∉ S)
    (ε : {j : Fin d // j ∈ S} → Bool) (v : ℝ) (x : E d) :
    setOnList S ε (updCoord i v x) = updCoord i v (setOnList S ε x) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [setOnList, updCoord, hi]
  · simp [setOnList, updCoord, hji]

lemma setOnList_cons {d : ℕ} {i : Fin d} {is : List (Fin d)} (hi : i ∉ is)
    (p : Bool × ({j : Fin d // j ∈ is} → Bool)) (x : E d) :
    setOnList (i :: is) ((listConsBoolEquiv i is hi).symm p) x =
      updCoord i (if p.1 then (1 : ℝ) else 0) (setOnList is p.2 x) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [setOnList, updCoord, listConsBoolEquiv, hi]
  · by_cases hjs : j ∈ is
    · have hmem : j ∈ i :: is := List.mem_cons_of_mem i hjs
      have hneq_sub : (⟨j, hmem⟩ : {k : Fin d // k ∈ i :: is}) ≠
          (⟨i, by simp⟩ : {k : Fin d // k ∈ i :: is}) := by
        intro h
        exact hji (congrArg Subtype.val h)
      have hinv : ((listConsBoolEquiv i is hi).symm p) ⟨j, hmem⟩ =
          p.2 ⟨j, hjs⟩ := by
        simp [listConsBoolEquiv, hji]
      rw [setOnList_apply, dif_pos hmem, hinv]
      simp [setOnList_apply, updCoord, hji, hjs]
    · have hmem : j ∉ i :: is := by
        intro h
        rcases List.mem_cons.mp h with h' | h'
        · exact hji h'
        · exact hjs h'
      rw [setOnList_apply, dif_neg hmem]
      simp [setOnList_apply, updCoord, hji, hjs]

noncomputable def rhoBool (q : Bool) (t : ℝ) : ℝ := if q then t else 1 - t

lemma rhoBool_nonneg {q : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ rhoBool q t := by
  cases q <;> simp [rhoBool] <;> linarith

lemma rhoBool_le_one {q : Bool} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    rhoBool q t ≤ 1 := by
  cases q <;> simp [rhoBool] <;> linarith

lemma rhoBool_zero_add {t : ℝ} : rhoBool false t + rhoBool true t = 1 := by
  simp [rhoBool]

lemma opIList_one_expand {d : ℕ} :
    ∀ (S : List (Fin d)), S.Nodup → (f : E d → ℝ) → {x : E d} → x ∈ cube d →
      opIList S 1 f x =
        ∑ ε : ({i : Fin d // i ∈ S} → Bool),
          f (setOnList S ε x) * ∏ i : {i : Fin d // i ∈ S}, rhoBool (ε i) (x.ofLp i.1)
  | [], _, f, x, _ => by
      classical
      let ε0 : ({i : Fin d // i ∈ ([] : List (Fin d))} → Bool) :=
        fun i => False.elim (List.not_mem_nil i.2)
      rw [opIList, Finset.sum_eq_single ε0]
      · have hempty : (Finset.univ : Finset {i : Fin d // i ∈ ([] : List (Fin d))}) = ∅ := by
          ext i
          exact False.elim (List.not_mem_nil i.2)
        rw [hempty]
        simp [setOnList]
      · intro ε _ hε
        exact False.elim (hε (funext fun i => False.elim (List.not_mem_nil i.2)))
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ ε0))
  | i :: is, hnd, f, x, hx => by
      classical
      rcases List.nodup_cons.mp hnd with ⟨hi, hndTail⟩
      have hx0 : updCoord i 0 x ∈ cube d := updCoord_mem_cube (by norm_num) (by norm_num) hx
      have hx1 : updCoord i 1 x ∈ cube d := updCoord_mem_cube (by norm_num) (by norm_num) hx
      have htail0 := opIList_one_expand is hndTail f (x := updCoord i 0 x) hx0
      have htail1 := opIList_one_expand is hndTail f (x := updCoord i 1 x) hx1
      have htail0' : opIList is 1 f (updCoord i 0 x) =
          ∑ ε : ({j : Fin d // j ∈ is} → Bool),
            f (setOnList is ε (updCoord i 0 x)) *
              ∏ j : {j : Fin d // j ∈ is}, rhoBool (ε j) (x.ofLp j.1) := by
        rw [htail0]
        refine Finset.sum_congr rfl ?_
        intro ε _
        apply congrArg (fun z => f (setOnList is ε (updCoord i 0 x)) * z)
        refine Finset.prod_congr rfl ?_
        intro j _
        rw [updCoord_of_ne (i := i) (j := j.1) (fun h => hi (h ▸ j.2))]
      have htail1' : opIList is 1 f (updCoord i 1 x) =
          ∑ ε : ({j : Fin d // j ∈ is} → Bool),
            f (setOnList is ε (updCoord i 1 x)) *
              ∏ j : {j : Fin d // j ∈ is}, rhoBool (ε j) (x.ofLp j.1) := by
        rw [htail1]
        refine Finset.sum_congr rfl ?_
        intro ε _
        apply congrArg (fun z => f (setOnList is ε (updCoord i 1 x)) * z)
        refine Finset.prod_congr rfl ?_
        intro j _
        rw [updCoord_of_ne (i := i) (j := j.1) (fun h => hi (h ▸ j.2))]
      rw [opIList, opI_one i (opIList is 1 f) hx, htail0', htail1']
      let e := listConsBoolEquiv i is hi
      let G : ({j : Fin d // j ∈ i :: is} → Bool) → ℝ := fun ε =>
        f (setOnList (i :: is) ε x) *
          ∏ j : {j : Fin d // j ∈ i :: is}, rhoBool (ε j) (x.ofLp j.1)
      have hRHS : (∑ ε : ({j : Fin d // j ∈ i :: is} → Bool), G ε) =
          ∑ q : Bool, ∑ τ : ({j : Fin d // j ∈ is} → Bool), G (e.symm (q, τ)) := by
        calc
          (∑ ε, G ε) = ∑ p : Bool × ({j : Fin d // j ∈ is} → Bool), G (e.symm p) := by
            exact (Equiv.sum_comp e.symm G).symm
          _ = ∑ q : Bool, ∑ τ : ({j : Fin d // j ∈ is} → Bool), G (e.symm (q, τ)) :=
            Fintype.sum_prod_type (fun p : Bool × ({j : Fin d // j ∈ is} → Bool) => G (e.symm p))
      change (1 - x.ofLp i) *
          (∑ τ : ({j : Fin d // j ∈ is} → Bool),
            f (setOnList is τ (updCoord i 0 x)) *
              ∏ j : {j : Fin d // j ∈ is}, rhoBool (τ j) (x.ofLp j.1)) +
        x.ofLp i *
          (∑ τ : ({j : Fin d // j ∈ is} → Bool),
            f (setOnList is τ (updCoord i 1 x)) *
              ∏ j : {j : Fin d // j ∈ is}, rhoBool (τ j) (x.ofLp j.1)) =
        ∑ ε : ({j : Fin d // j ∈ i :: is} → Bool), G ε
      rw [hRHS, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro τ _
      have hset : ∀ q : Bool,
          setOnList (i :: is) ((e.symm (q, τ))) x =
            setOnList is τ (updCoord i (if q then (1 : ℝ) else 0) x) := by
        intro q
        rw [setOnList_cons hi (q, τ)]
        rw [setOnList_comm_upd hi τ (if q then (1 : ℝ) else 0) x]
      have hprod : ∀ q : Bool,
          (∏ j : {j : Fin d // j ∈ i :: is},
            rhoBool (((e.symm (q, τ)) j)) (x.ofLp j.1)) =
          rhoBool q (x.ofLp i) *
            ∏ j : {j : Fin d // j ∈ is}, rhoBool (τ j) (x.ofLp j.1) := by
        intro q
        let fin : {j : Fin d // j ∈ i :: is} → ℝ := fun j =>
          rhoBool (((e.symm (q, τ)) j)) (x.ofLp j.1)
        have hsplit : (∏ j : {j : Fin d // j ∈ i :: is}, fin j) =
            fin ⟨i, by simp⟩ * ∏ j : {j : Fin d // j ∈ is}, fin ⟨j.1, by simp [j.2]⟩ := by
          let fI : Fin d → ℝ := fun j => if hj : j ∈ i :: is then fin ⟨j, hj⟩ else 0
          have h1 : (∏ j : {j : Fin d // j ∈ i :: is}, fin j) =
              ∏ j ∈ (i :: is).toFinset, fI j := by
            refine Finset.prod_bij (s := Finset.univ) (t := (i :: is).toFinset)
              (f := fin) (g := fI) (i := fun j _ => j.1) ?_ ?_ ?_ ?_
            · intro j _
              simpa using j.2
            · intro a _ b _ h
              exact Subtype.ext h
            · intro b hb
              have hb' : b ∈ (i :: is) := by simpa using hb
              exact ⟨⟨b, hb'⟩, Finset.mem_univ _, rfl⟩
            · intro a _
              rcases a with ⟨val, hmem⟩
              dsimp only [fI]
              rw [dif_pos hmem]
          have h2 : (∏ j : {j : Fin d // j ∈ is}, fin ⟨j.1, by simp [j.2]⟩) =
              ∏ j ∈ is.toFinset, fI j := by
            refine Finset.prod_bij (s := Finset.univ) (t := is.toFinset)
              (f := fun j : {j : Fin d // j ∈ is} => fin ⟨j.1, by simp [j.2]⟩)
              (g := fI) (i := fun j _ => j.1) ?_ ?_ ?_ ?_
            · intro j _
              simpa using j.2
            · intro a _ b _ h
              exact Subtype.ext h
            · intro b hb
              have hb' : b ∈ is := by simpa using hb
              exact ⟨⟨b, hb'⟩, Finset.mem_univ _, rfl⟩
            · intro a _
              rcases a with ⟨val, hmem⟩
              have hm2 : val ∈ i :: is := List.mem_cons_of_mem i hmem
              dsimp only [fI]
              rw [dif_pos hm2]
          rw [h1, h2]
          rw [List.toFinset_cons, Finset.prod_insert (by simpa using hi)]
          simp [fI]
        rw [hsplit]
        have hfirst : fin ⟨i, by simp⟩ = rhoBool q (x.ofLp i) := by
          simp [fin, e, listConsBoolEquiv]
        have htail : (∏ j : {j : Fin d // j ∈ is}, fin ⟨j.1, by simp [j.2]⟩) =
            ∏ j : {j : Fin d // j ∈ is}, rhoBool (τ j) (x.ofLp j.1) := by
          refine Finset.prod_congr rfl ?_
          intro j _
          simp [fin, e, listConsBoolEquiv, show j.1 ≠ i from fun h => hi (h ▸ j.2)]
        rw [hfirst, htail]
      simp only [G]
      rw [hset true, hset false, hprod true, hprod false]
      simp [rhoBool]
      ring

end LipschitzNN
