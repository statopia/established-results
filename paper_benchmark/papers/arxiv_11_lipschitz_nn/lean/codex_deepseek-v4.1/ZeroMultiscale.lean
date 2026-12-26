import ZeroAnalysis

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## The dyadic multiscale partition of the zeroth-order interpolant -/

/-- The largest detail level selected by an option-valued coordinate assignment,
encoded as `0` for no active coordinate and `l + 1` for level `l`. -/
noncomputable def levelNat {J : ℕ} : Option (Fin J) → ℕ
  | none => 0
  | some l => l.val + 1

@[simp] lemma levelNat_none {J : ℕ} : levelNat (none : Option (Fin J)) = 0 := rfl
@[simp] lemma levelNat_some {J : ℕ} (l : Fin J) : levelNat (some l) = l.val + 1 := rfl

noncomputable def levelCodeVal {d J : ℕ} (σ : Fin d → Option (Fin J)) : ℕ :=
  Finset.univ.sup (fun i => levelNat (σ i))

lemma levelCodeVal_le {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    levelCodeVal σ ≤ J := by
  classical
  unfold levelCodeVal
  rw [Finset.sup_le_iff]
  intro i _
  cases h : σ i <;> simp [h]

lemma levelCodeVal_eq_zero_iff {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    levelCodeVal σ = 0 ↔ ∀ i, σ i = none := by
  classical
  constructor
  · intro h i
    have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin d)))
      (f := fun i => levelNat (σ i))
      (b := i) (Finset.mem_univ i)
    rw [levelCodeVal] at h
    rw [h] at hle
    cases hσ : σ i with
    | none => rfl
    | some l => simp [hσ] at hle
  · intro h
    unfold levelCodeVal
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro i _
      simp [h i]
    · exact Nat.zero_le _

lemma levelCodeVal_eq_succ_iff {d J : ℕ} (σ : Fin d → Option (Fin J)) (j : Fin J) :
    levelCodeVal σ = j.val + 1 ↔
      (∃ i, σ i = some j) ∧
        ∀ i l, σ i = some l → l.val ≤ j.val := by
  classical
  unfold levelCodeVal
  constructor
  · intro h
    have hall : ∀ i, levelNat (σ i) ≤ j.val + 1 := by
      intro i
      have hle := Finset.le_sup (s := (Finset.univ : Finset (Fin d)))
        (f := fun i => levelNat (σ i))
        (b := i) (Finset.mem_univ i)
      have hle' : levelNat (σ i) ≤ Finset.univ.sup (fun i => levelNat (σ i)) := by
        simpa using hle
      omega
    have hex : ∃ i, levelNat (σ i) = j.val + 1 := by
      by_contra hno
      push_neg at hno
      have hle : (Finset.univ.sup
          (fun i => levelNat (σ i))) ≤ j.val := by
        rw [Finset.sup_le_iff]
        intro i _
        have hi := hall i
        have hlt := hno i
        omega
      omega
    rcases hex with ⟨i, hi⟩
    cases hσ : σ i with
    | none =>
        rw [hσ] at hi
        simp at hi
    | some l =>
        rw [hσ] at hi
        simp at hi
        have hlj : l = j := Fin.ext (by omega)
        refine ⟨⟨i, by simpa [hlj] using hσ⟩, ?_⟩
        intro i' l' hσ'
        have hi' := hall i'
        rw [hσ'] at hi'
        simp at hi'
        omega
  · rintro ⟨⟨i0, hi0⟩, hall⟩
    have hle : (Finset.univ.sup
        (fun i => levelNat (σ i))) ≤ j.val + 1 := by
      rw [Finset.sup_le_iff]
      intro i _
      cases h : σ i with
      | none => simp [h]
      | some l =>
          have hl := hall i l h
          simp
          omega
    have hge : j.val + 1 ≤ (Finset.univ.sup
        (fun i => levelNat (σ i))) := by
      have hsup := Finset.le_sup (s := (Finset.univ : Finset (Fin d)))
        (f := fun i => levelNat (σ i)) (b := i0) (Finset.mem_univ i0)
      simpa [hi0] using hsup
    omega

/-- The assigned level of an option-valued coordinate assignment, in `Fin (J+1)`. -/
noncomputable def levelCode {d J : ℕ} (σ : Fin d → Option (Fin J)) : Fin (J + 1) :=
  ⟨levelCodeVal σ, Nat.lt_succ_of_le (levelCodeVal_le σ)⟩

@[simp] lemma levelCode_val {d J : ℕ} (σ : Fin d → Option (Fin J)) :
    (levelCode σ).val = levelCodeVal σ := rfl

/-- The assignments whose largest active detail level is exactly `j`. -/
noncomputable def lambdaSet (d J : ℕ) (j : Fin J) : Finset (Fin d → Option (Fin J)) :=
  Finset.univ.filter (fun σ => levelCodeVal σ = j.val + 1)

abbrev LambdaAt (d J : ℕ) (j : Fin J) := {σ : Fin d → Option (Fin J) // σ ∈ lambdaSet d J j}

lemma mem_lambdaSet_iff {d J : ℕ} (j : Fin J) (σ : Fin d → Option (Fin J)) :
    σ ∈ lambdaSet d J j ↔ levelCodeVal σ = j.val + 1 := by
  simp [lambdaSet]

lemma mem_lambdaSet_iff_exists {d J : ℕ} (j : Fin J) (σ : Fin d → Option (Fin J)) :
    σ ∈ lambdaSet d J j ↔
      (∃ i, σ i = some j) ∧ ∀ i l, σ i = some l → l.val ≤ j.val := by
  rw [mem_lambdaSet_iff, levelCodeVal_eq_succ_iff]

lemma sum_option_by_max_level {d J : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin d → Option (Fin J)) → M) :
    (∑ σ : Fin d → Option (Fin J), F σ) =
      F (fun _ => none) + ∑ j : Fin J, ∑ σ : LambdaAt d J j, F σ.1 := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ (fun σ : Fin d → Option (Fin J) => levelCode σ) F]
  rw [Fin.sum_univ_succ]
  congr 1
  · have hfiber : (Finset.univ.filter (fun σ : Fin d → Option (Fin J) =>
        levelCode σ = (0 : Fin (J + 1)))) = {fun _ => none} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have hv : levelCodeVal σ = 0 := by
          have := congrArg Fin.val h
          simpa [levelCode] using this
        funext i
        exact (levelCodeVal_eq_zero_iff σ).mp hv i
      · intro h
        subst h
        apply Fin.ext
        simp [levelCode, levelCodeVal_eq_zero_iff]
    rw [hfiber]
    simp
  · refine Finset.sum_congr rfl ?_
    intro j _
    have hfiber : (Finset.univ.filter (fun σ : Fin d → Option (Fin J) =>
        levelCode σ = j.succ)) = lambdaSet d J j := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        have hv := congrArg Fin.val h
        exact (mem_lambdaSet_iff j σ).2 (by simpa [levelCode] using hv)
      · intro h
        apply Fin.ext
        have hv := (mem_lambdaSet_iff j σ).1 h
        simpa [levelCode] using hv
    rw [hfiber]
    exact (Finset.sum_coe_sort (lambdaSet d J j) F).symm

noncomputable def optOpCoord {d J : ℕ} (i : Fin d) (σ : Fin d → Option (Fin J)) :
    (E d → ℝ) → (E d → ℝ) :=
  optOp i (σ i)

lemma optOpCoord_eq_optionCoordOp {d J : ℕ} (i : Fin d) (σ : Fin d → Option (Fin J)) :
    optOpCoord i σ = optionCoordOp J i (σ i) := by
  unfold optOpCoord optionCoordOp
  cases σ i <;> rfl

lemma choiceOpList_eq_optOpList {d J : ℕ} :
    ∀ (l : List (Fin d)) (hnd : l.Nodup) (σ : Fin d → Option (Fin J)) (f : E d → ℝ),
      choiceOpList l hnd (fun i => σ i.1) f = optOpList l σ f
  | [], _, _, _ => rfl
  | i :: is, hnd, σ, f => by
      rcases List.nodup_cons.mp hnd with ⟨hi, hndTail⟩
      simp only [choiceOpList, optOpList]
      have htail := choiceOpList_eq_optOpList is hndTail σ f
      change optionCoordOp J i (σ i)
          (choiceOpList is hndTail (fun j => σ j.1) f) =
        optOp i (σ i) (optOpList is σ f)
      rw [htail]
      cases σ i <;> rfl

lemma opIList_expand_finRange {d J : ℕ} (f : E d → ℝ) :
    opIList (List.finRange d) (2 ^ J) f =
      ∑ σ : Fin d → Option (Fin J), optOpList (List.finRange d) σ f := by
  classical
  let e : {i : Fin d // i ∈ List.finRange d} ≃ Fin d := finRangeSubtypeEquiv d
  rw [opIList_expand (J := J) (List.finRange d) (List.nodup_finRange d) f]
  calc
    (∑ τ : ({i : Fin d // i ∈ List.finRange d} → Option (Fin J)),
        choiceOpList (List.finRange d) (List.nodup_finRange d) τ f)
        = ∑ σ : Fin d → Option (Fin J),
            choiceOpList (List.finRange d) (List.nodup_finRange d) (fun i => σ i.1) f := by
          exact (Equiv.sum_comp
            ((Equiv.piCongrLeft (fun _ => Option (Fin J)) e).symm)
            (fun τ : ({i : Fin d // i ∈ List.finRange d} → Option (Fin J)) =>
              choiceOpList (List.finRange d) (List.nodup_finRange d) τ f)).symm
    _ = ∑ σ : Fin d → Option (Fin J), optOpList (List.finRange d) σ f := by
          refine Finset.sum_congr rfl ?_
          intro σ _
          exact choiceOpList_eq_optOpList (List.finRange d) (List.nodup_finRange d) σ f

lemma optOpList_none_eq_opIList_one {d J : ℕ} (f : E d → ℝ) :
    optOpList (List.finRange d) (fun _ : Fin d => (none : Option (Fin J))) f =
      opIList (List.finRange d) 1 f := by
  exact optOpList_inactive_eq_opI (fun _ => none) (List.finRange d)
    (fun _ _ => rfl) f

/-- The multiscale decomposition of the zeroth-order grid interpolant. -/
lemma zeroInterp_multiscale {d J : ℕ} (f : E d → ℝ) :
    zeroInterp d (2 ^ J) f =
      zeroInterp d 1 f +
        ∑ j : Fin J, ∑ σ : LambdaAt d J j,
          optOpList (List.finRange d) σ.1 f := by
  classical
  rw [← opIList_finRange_eq_zeroInterp (K := 2 ^ J) f]
  rw [opIList_expand_finRange (J := J) f]
  rw [sum_option_by_max_level
    (F := fun σ : Fin d → Option (Fin J) => optOpList (List.finRange d) σ f)]
  congr 1
  rw [optOpList_none_eq_opIList_one]
  exact opIList_finRange_eq_zeroInterp (K := 1) f

/-! ## Linear formulations of the option-labelled coordinate operators -/

noncomputable def optOpLin {d J : ℕ} (i : Fin d) (o : Option (Fin J)) :
    (E d → ℝ) →ₗ[ℝ] (E d → ℝ) :=
  match o with
  | none => opILin i 1
  | some l => opDeltaLin i l.val

lemma optOpLin_apply {d J : ℕ} (i : Fin d) (o : Option (Fin J)) (f : E d → ℝ) :
    optOpLin i o f = optOp i o f := by
  cases o <;> rfl

noncomputable def optOpListLin {d J : ℕ} :
    List (Fin d) → (Fin d → Option (Fin J)) → (E d → ℝ) →ₗ[ℝ] (E d → ℝ)
  | [], _ => LinearMap.id
  | i :: is, σ => (optOpLin i (σ i)).comp (optOpListLin is σ)

lemma optOpListLin_apply {d J : ℕ} :
    ∀ (L : List (Fin d)) (σ : Fin d → Option (Fin J)) (f : E d → ℝ),
      optOpListLin L σ f = optOpList L σ f
  | [], _, _ => rfl
  | i :: is, σ, f => by
      change optOpLin i (σ i) (optOpListLin is σ f) = optOp i (σ i) (optOpList is σ f)
      rw [optOpListLin_apply is σ f, optOpLin_apply]

lemma optOpList_sum {d J : ℕ} {ι : Type*} [Fintype ι] (L : List (Fin d))
    (σ : Fin d → Option (Fin J)) (F : ι → E d → ℝ) :
    optOpList L σ (∑ ε, F ε) = ∑ ε, optOpList L σ (F ε) := by
  calc
    optOpList L σ (∑ ε, F ε) = optOpListLin L σ (∑ ε, F ε) :=
      (optOpListLin_apply L σ _).symm
    _ = ∑ ε, optOpListLin L σ (F ε) :=
      map_sum (optOpListLin L σ) F Finset.univ
    _ = ∑ ε, optOpList L σ (F ε) := by
      refine Finset.sum_congr rfl ?_
      intro ε _
      exact optOpListLin_apply L σ (F ε)

lemma opI_mul_indep {d : ℕ} (i : Fin d) (K : ℕ) (f ρ : E d → ℝ) (x : E d)
    (hρ : ∀ v, ρ (updCoord i v x) = ρ x) :
    opI i K (fun y => f y * ρ y) x = opI i K f x * ρ x := by
  unfold opI
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro m _
  change (f (updCoord i ((m : ℝ) / (K : ℝ)) x) *
      ρ (updCoord i ((m : ℝ) / (K : ℝ)) x)) *
        tent ((K : ℝ) * x.ofLp i - (m : ℝ)) =
    (f (updCoord i ((m : ℝ) / (K : ℝ)) x) *
      tent ((K : ℝ) * x.ofLp i - (m : ℝ))) * ρ x
  rw [hρ ((m : ℝ) / (K : ℝ))]
  ring

lemma opDelta_mul_indep {d : ℕ} (i : Fin d) (l : ℕ) (f ρ : E d → ℝ) (x : E d)
    (hρ : ∀ v, ρ (updCoord i v x) = ρ x) :
    opDelta i l (fun y => f y * ρ y) x = opDelta i l f x * ρ x := by
  unfold opDelta opILevel
  rw [opI_mul_indep i (2 ^ (l + 1)) f ρ x hρ,
    opI_mul_indep i (2 ^ l) f ρ x hρ]
  ring

lemma optOpList_mul_indep {d J : ℕ} (L : List (Fin d))
    (σ : Fin d → Option (Fin J))
    (hL : ∀ i ∈ L, σ i ≠ none) (f ρ : E d → ℝ)
    (hρ : ∀ i ∈ L, ∀ x v, ρ (updCoord i v x) = ρ x) :
    optOpList L σ (fun y => f y * ρ y) =
      fun x => optOpList L σ f x * ρ x := by
  induction L with
  | nil => rfl
  | cons i is ih =>
      have hi : σ i ≠ none := hL i (by simp)
      have htail : ∀ j ∈ is, σ j ≠ none := fun j hj => hL j (by simp [hj])
      have hρi : ∀ x v, ρ (updCoord i v x) = ρ x := hρ i (by simp)
      have hρtail : ∀ j ∈ is, ∀ x v, ρ (updCoord j v x) = ρ x :=
        fun j hj => hρ j (by simp [hj])
      have hrec := ih htail hρtail
      change optOp i (σ i) (optOpList is σ (fun y => f y * ρ y)) =
        fun x => optOp i (σ i) (optOpList is σ f) x * ρ x
      rw [hrec]
      funext x
      cases hσ : σ i with
      | none => exact False.elim (hi hσ)
      | some l => exact opDelta_mul_indep i l.val (optOpList is σ f) ρ x (fun v => hρi x v)

lemma opI_congr_on_cube {d : ℕ} (i : Fin d) (K : ℕ) (hK : 0 < K)
    {f g : E d → ℝ} (hfg : ∀ y ∈ cube d, f y = g y) {x : E d} (hx : x ∈ cube d) :
    opI i K f x = opI i K g x := by
  unfold opI
  refine Finset.sum_congr rfl ?_
  intro m _
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hmle : (m : ℝ) ≤ (K : ℝ) := by
    have : m.val ≤ K := Nat.lt_succ_iff.mp m.isLt
    exact_mod_cast this
  have hnode0 : 0 ≤ (m : ℝ) / (K : ℝ) := by positivity
  have hnode1 : (m : ℝ) / (K : ℝ) ≤ 1 := by
    rw [div_le_one hKpos]
    exact hmle
  have hmem : updCoord i ((m : ℝ) / (K : ℝ)) x ∈ cube d :=
    updCoord_mem_cube hnode0 hnode1 hx
  rw [hfg _ hmem]

lemma optOpList_congr_on_cube {d J : ℕ} :
    ∀ (L : List (Fin d)) (σ : Fin d → Option (Fin J)),
      ∀ {f g : E d → ℝ}, (∀ y ∈ cube d, f y = g y) →
        ∀ {x : E d}, x ∈ cube d → optOpList L σ f x = optOpList L σ g x
  | [], _, f, g, hfg, x, hx => by
      exact hfg x hx
  | i :: is, σ, f, g, hfg, x, hx => by
      change optOp i (σ i) (optOpList is σ f) x = optOp i (σ i) (optOpList is σ g) x
      have htail : ∀ y ∈ cube d, optOpList is σ f y = optOpList is σ g y :=
        fun y hy => optOpList_congr_on_cube is σ hfg hy
      cases hσ : σ i with
      | none =>
          change opI i 1 (optOpList is σ f) x = opI i 1 (optOpList is σ g) x
          exact opI_congr_on_cube i 1 (by norm_num) htail hx
      | some l =>
          change opDelta i l.val (optOpList is σ f) x =
            opDelta i l.val (optOpList is σ g) x
          unfold opDelta opILevel
          rw [opI_congr_on_cube i (2 ^ (l.val + 1)) (by positivity) htail hx,
            opI_congr_on_cube i (2 ^ l.val) (by positivity) htail hx]

noncomputable def boundaryTerm {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) (f : E d → ℝ) : E d → ℝ :=
  fun y => f (setOnList (inactiveList σ) ε y)

noncomputable def boundaryProduct {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) : E d → ℝ :=
  fun y => ∏ i : {i : Fin d // i ∈ inactiveList σ}, rhoBool (ε i) (y.ofLp i.1)

lemma boundaryProduct_indep {d J : ℕ} (σ : Fin d → Option (Fin J))
    (ε : ({i : Fin d // i ∈ inactiveList σ} → Bool)) :
    ∀ i ∈ activeList σ, ∀ y v,
      boundaryProduct σ ε (updCoord i v y) = boundaryProduct σ ε y := by
  intro i hi y v
  unfold boundaryProduct
  refine Finset.prod_congr rfl ?_
  intro j _
  have hne : j.1 ≠ i := by
    intro h
    have hj : i ∈ inactiveList σ := by simpa [h] using j.2
    have hmem : σ i = none := by simpa using (List.mem_filter.mp hj).2
    have hact : (σ i).isSome = true := by simpa using (List.mem_filter.mp hi).2
    rw [hmem] at hact
    simp at hact
  rw [updCoord_of_ne hne]

lemma optOpList_inactive_expand {d J : ℕ} (σ : Fin d → Option (Fin J))
    (f : E d → ℝ) {x : E d} (hx : x ∈ cube d) :
    optOpList (List.finRange d) σ f x =
      ∑ ε : ({i : Fin d // i ∈ inactiveList σ} → Bool),
        optOpList (activeList σ) σ (boundaryTerm σ ε f) x *
          boundaryProduct σ ε x := by
  classical
  let act := activeList σ
  let inact := inactiveList σ
  let F : ({i : Fin d // i ∈ inact} → Bool) → E d → ℝ :=
    fun ε y => boundaryTerm σ ε f y * boundaryProduct σ ε y
  let G : E d → ℝ := fun y => ∑ ε : ({i : Fin d // i ∈ inact} → Bool), F ε y
  have hgroup := optOpList_grouped σ f
  rw [optOpList_inactiveList_eq_opI] at hgroup
  have hcongr : optOpList act σ (opIList inact 1 f) x = optOpList act σ G x := by
    exact optOpList_congr_on_cube act σ
      (f := opIList inact 1 f) (g := G)
      (fun y hy => opIList_one_expand inact (inactiveList_nodup σ) f hy)
      (x := x) hx
  rw [hgroup, hcongr]
  have hG : (fun y : E d => ∑ ε : ({i : Fin d // i ∈ inact} → Bool), F ε y) =
      ∑ ε : ({i : Fin d // i ∈ inact} → Bool), F ε := by
    funext y
    rw [Finset.sum_apply]
  have hsumfun : optOpList act σ G =
      ∑ ε : ({i : Fin d // i ∈ inact} → Bool), optOpList act σ (F ε) := by
    dsimp [G]
    rw [hG]
    exact optOpList_sum act σ F
  rw [hsumfun, Finset.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro ε _
  have hL : ∀ i ∈ act, σ i ≠ none := by
    intro i hi
    have := (List.mem_filter.mp hi).2
    cases h : σ i <;> simp [h] at this ⊢
  have hmul := optOpList_mul_indep act σ hL (boundaryTerm σ ε f)
    (boundaryProduct σ ε) (boundaryProduct_indep σ ε)
  have happ := congrFun hmul x
  simpa [F, act] using happ

end LipschitzNN
