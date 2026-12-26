import TensorDetail

set_option maxHeartbeats 4000000
open BigOperators
open scoped BigOperators

namespace LipschitzNN

/-! ## Tensor interpolation over a finite set of coordinates -/

noncomputable def nodePoint {d K : ℕ} (S : Finset (Fin d))
    (τ : {i // i ∈ S} → Fin (K + 1)) (x : E d) : E d :=
  WithLp.toLp 2 (fun j =>
    if h : j ∈ S then ((τ ⟨j, h⟩ : ℕ) : ℝ) / (K : ℝ) else x.ofLp j)

@[simp] lemma nodePoint_apply {d K : ℕ} (S : Finset (Fin d))
    (τ : {i // i ∈ S} → Fin (K + 1)) (x : E d) (j : Fin d) :
    (nodePoint S τ x).ofLp j =
      if h : j ∈ S then ((τ ⟨j, h⟩ : ℕ) : ℝ) / (K : ℝ) else x.ofLp j := rfl

lemma nodePoint_empty {d K : ℕ} (τ : {i // i ∈ (∅ : Finset (Fin d))} → Fin (K + 1))
    (x : E d) : nodePoint (∅ : Finset (Fin d)) τ x = x := by
  ext j
  simp [nodePoint]

noncomputable def partialI {d K : ℕ} (S : Finset (Fin d)) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ τ : ({i // i ∈ S} → Fin (K + 1)),
    f (nodePoint S τ x) *
      ∏ i : {i // i ∈ S}, tent ((K : ℝ) * x.ofLp i.1 - (τ i : ℝ))

lemma partialI_empty {d K : ℕ} (f : E d → ℝ) (x : E d) :
    partialI (K := K) (∅ : Finset (Fin d)) f x = f x := by
  classical
  unfold partialI
  rw [Fintype.sum_unique]
  have hfun : ∀ τ : {i // i ∈ (∅ : Finset (Fin d))} → Fin (K + 1),
      nodePoint (∅ : Finset (Fin d)) τ x = x := fun τ => nodePoint_empty τ x
  rw [hfun]
  have hempty : (Finset.univ : Finset {i // i ∈ (∅ : Finset (Fin d))}) = ∅ := by simp
  rw [hempty]
  simp

noncomputable def insertNodeEquiv {d K : ℕ} {S : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ S) :
    (({j // j ∈ insert i S} → Fin (K + 1)) ≃
      (Fin (K + 1) × ({j // j ∈ S} → Fin (K + 1)))) where
  toFun τ := (τ ⟨i, by simp⟩, fun j => τ ⟨j.1, by simp [j.2]⟩)
  invFun p j := if h : j.1 = i then p.1 else p.2 ⟨j.1, by
    rcases Finset.mem_insert.mp j.2 with h' | h'
    · exact False.elim (h h')
    · exact h'⟩
  left_inv τ := by
    funext j
    dsimp
    split_ifs with h
    · have hj : j = (⟨i, by simp⟩ : {j // j ∈ insert i S}) := Subtype.ext h
      rw [hj]
    · simp
  right_inv p := by
    apply Prod.ext
    · simp
    · funext j
      have hji : j.1 ≠ i := by
        intro h
        exact hi (h ▸ j.2)
      simp [hji]

lemma nodePoint_insert {d K : ℕ} {S : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ S) (m : Fin (K + 1)) (rest : {j // j ∈ S} → Fin (K + 1)) (x : E d) :
    nodePoint (insert i S) ((insertNodeEquiv hi).symm (m, rest)) x =
      updCoord i ((m : ℝ) / (K : ℝ)) (nodePoint S rest x) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [nodePoint, updCoord, insertNodeEquiv, hi]
  · by_cases hjS : j ∈ S
    · simp [nodePoint, updCoord, insertNodeEquiv, hji, hjS]
    · simp [nodePoint, updCoord, insertNodeEquiv, hji, hjS]

lemma nodePoint_comm_updCoord {d K : ℕ} {S : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ S) (rest : {j // j ∈ S} → Fin (K + 1)) (v : ℝ) (x : E d) :
    nodePoint S rest (updCoord i v x) = updCoord i v (nodePoint S rest x) := by
  ext j
  by_cases hji : j = i
  · subst j
    simp [nodePoint, updCoord, hi]
  · simp [nodePoint, updCoord, hji]

lemma partialI_insert {d K : ℕ} {S : Finset (Fin d)} {i : Fin d}
    (hi : i ∉ S) (f : E d → ℝ) (x : E d) :
    partialI (K := K) (insert i S) f x =
      opI i K (partialI (K := K) S f) x := by
  classical
  let e := insertNodeEquiv (K := K) hi
  unfold partialI opI
  rw [← Equiv.sum_comp e.symm
    (fun τ : ({j // j ∈ insert i S} → Fin (K + 1)) =>
      f (nodePoint (insert i S) τ x) *
        ∏ j : {j // j ∈ insert i S}, tent ((K : ℝ) * x.ofLp j.1 - (τ j : ℝ)))]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro m _
  dsimp only
  let v : ℝ := (m : ℝ) / (K : ℝ)
  have hterm : ∀ rest : {j // j ∈ S} → Fin (K + 1),
      f (nodePoint (insert i S) ((insertNodeEquiv hi).symm (m, rest)) x) *
          (∏ j : {j // j ∈ insert i S},
            tent ((K : ℝ) * x.ofLp j.1 - (((insertNodeEquiv hi).symm (m, rest)) j : ℝ))) =
        (f (nodePoint S rest (updCoord i v x)) *
          ∏ j : {j // j ∈ S},
            tent ((K : ℝ) * (updCoord i v x).ofLp j.1 - (rest j : ℝ))) *
          tent ((K : ℝ) * x.ofLp i - (m : ℝ)) := by
    intro rest
    have hnode : nodePoint (insert i S) ((insertNodeEquiv hi).symm (m, rest)) x =
        updCoord i v (nodePoint S rest x) := nodePoint_insert hi m rest x
    have hcomm := nodePoint_comm_updCoord (K := K) hi rest v x
    have hprod : (∏ j : {j // j ∈ insert i S},
          tent ((K : ℝ) * x.ofLp j.1 - (((insertNodeEquiv hi).symm (m, rest)) j : ℝ))) =
        tent ((K : ℝ) * x.ofLp i - (m : ℝ)) *
          ∏ j : {j // j ∈ S}, tent ((K : ℝ) * x.ofLp j.1 - (rest j : ℝ)) := by
      let fI : Fin d → ℝ := fun j =>
        if hj : j ∈ insert i S then
          tent ((K : ℝ) * x.ofLp j - (((insertNodeEquiv hi).symm (m, rest)) ⟨j, hj⟩ : ℝ))
        else 0
      let fS : Fin d → ℝ := fun j =>
        if hj : j ∈ S then tent ((K : ℝ) * x.ofLp j - (rest ⟨j, hj⟩ : ℝ)) else 0
      have hleft : (∏ j : {j // j ∈ insert i S},
            tent ((K : ℝ) * x.ofLp j.1 - (((insertNodeEquiv hi).symm (m, rest)) j : ℝ))) =
          ∏ j ∈ insert i S, fI j := by
        rw [Finset.prod_bij (s := Finset.univ) (t := insert i S)
          (f := fun j : {j // j ∈ insert i S} =>
            tent ((K : ℝ) * x.ofLp j.1 - (((insertNodeEquiv hi).symm (m, rest)) j : ℝ)))
          (g := fI) (i := fun j _ => j.1)]
        · intro j _
          exact j.2
        · intro a _ b _ h
          exact Subtype.ext h
        · intro b hb
          exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
        · intro j _
          dsimp [fI]
          rw [if_pos j.2]
      have hright : (∏ j : {j // j ∈ S},
            tent ((K : ℝ) * x.ofLp j.1 - (rest j : ℝ))) = ∏ j ∈ S, fS j := by
        symm
        rw [Finset.prod_subtype S (fun j => by rfl) fS]
        refine Finset.prod_congr rfl ?_
        intro j _
        dsimp [fS]
        rw [if_pos j.2]
      calc
        (∏ j : {j // j ∈ insert i S},
            tent ((K : ℝ) * x.ofLp j.1 - (((insertNodeEquiv hi).symm (m, rest)) j : ℝ)))
            = ∏ j ∈ insert i S, fI j := hleft
        _ = fI i * ∏ j ∈ S, fI j := by rw [Finset.prod_insert hi]
        _ = tent ((K : ℝ) * x.ofLp i - (m : ℝ)) * ∏ j ∈ S, fS j := by
          congr 1
          · have hvi : ((insertNodeEquiv hi).symm (m, rest)) ⟨i, by simp⟩ = m := by
              simp [insertNodeEquiv]
            simp [fI, hvi]
          · refine Finset.prod_congr rfl ?_
            intro j hj
            have hji : j ≠ i := fun h => hi (h ▸ hj)
            have hvj : ((insertNodeEquiv hi).symm (m, rest))
                ⟨j, Finset.mem_insert.mpr (Or.inr hj)⟩ = rest ⟨j, hj⟩ := by
              simp [insertNodeEquiv, hji]
            simp [fI, fS, hj, hvj]
        _ = tent ((K : ℝ) * x.ofLp i - (m : ℝ)) *
            ∏ j : {j // j ∈ S}, tent ((K : ℝ) * x.ofLp j.1 - (rest j : ℝ)) := by
          rw [hright]
    have hprod' : (∏ j : {j // j ∈ S},
          tent ((K : ℝ) * (updCoord i v x).ofLp j.1 - (rest j : ℝ))) =
        ∏ j : {j // j ∈ S}, tent ((K : ℝ) * x.ofLp j.1 - (rest j : ℝ)) := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      have hji : j.1 ≠ i := fun h => hi (h ▸ j.2)
      simp [updCoord, hji]
    rw [hnode, hcomm, hprod, hprod']
    ring
  rw [Finset.sum_congr rfl (fun rest _ => hterm rest)]
  rw [← Finset.sum_mul]

/-! ## Coordinate-list interpolation and tensor products -/

noncomputable def opIList {d : ℕ} : List (Fin d) → ℕ → (E d → ℝ) → (E d → ℝ)
  | [], _, f => f
  | i :: is, K, f => opI i K (opIList is K f)

lemma opIList_eq_partialI {d : ℕ} (L : List (Fin d)) (hL : L.Nodup) (K : ℕ)
    (f : E d → ℝ) :
    opIList L K f = partialI (K := K) L.toFinset f := by
  induction L with
  | nil =>
      funext x
      simp [opIList, partialI_empty]
  | cons i is ih =>
      rcases List.nodup_cons.mp hL with ⟨hi, htail⟩
      have hiF : i ∉ is.toFinset := by
        intro h
        exact hi (List.mem_toFinset.mp h)
      have hEq : opIList is K f = partialI (K := K) is.toFinset f := ih htail
      funext x
      simp only [opIList, hEq]
      rw [← partialI_insert (K := K) hiF f x]
      congr 1
      simp [List.toFinset_cons]

noncomputable def zeroInterp (d K : ℕ) (f : E d → ℝ) (x : E d) : ℝ :=
  ∑ τ : GridNode d K, f (gridPoint d K τ) * Psi d K τ x

lemma partialI_univ_eq_zeroInterp {d K : ℕ} (f : E d → ℝ) (x : E d) :
    partialI (K := K) (Finset.univ : Finset (Fin d)) f x =
      zeroInterp d K f x := by
  classical
  unfold partialI zeroInterp
  let eα : {i // i ∈ (Finset.univ : Finset (Fin d))} ≃ Fin d :=
    Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i)
  let e : (({i // i ∈ (Finset.univ : Finset (Fin d))} → Fin (K + 1)) ≃
      (Fin d → Fin (K + 1))) := Equiv.piCongrLeft (fun _ => Fin (K + 1)) eα
  rw [← Equiv.sum_comp e.symm
    (fun τ : ({i // i ∈ (Finset.univ : Finset (Fin d))} → Fin (K + 1)) =>
      f (nodePoint (Finset.univ : Finset (Fin d)) τ x) *
        ∏ i : {i // i ∈ (Finset.univ : Finset (Fin d))},
          tent ((K : ℝ) * x.ofLp i.1 - (τ i : ℝ)))]
  · refine Finset.sum_congr rfl ?_
    intro τ _
    have hnode : nodePoint (Finset.univ : Finset (Fin d)) (e.symm τ) x =
        gridPoint d K τ := by
      ext j
      simp [nodePoint, gridPoint, e, eα, Equiv.subtypeUnivEquiv]
    have hprod : (∏ i : {i // i ∈ (Finset.univ : Finset (Fin d))},
          tent ((K : ℝ) * x.ofLp i.1 - ((e.symm τ) i : ℝ))) = Psi d K τ x := by
      unfold Psi
      let fprod : Fin d → ℝ := fun j => tent ((K : ℝ) * x.ofLp j - (τ j : ℝ))
      have hsub : (∏ i : {i // i ∈ (Finset.univ : Finset (Fin d))},
            tent ((K : ℝ) * x.ofLp i.1 - ((e.symm τ) i : ℝ))) = ∏ j : Fin d, fprod j := by
        refine Finset.prod_bij (s := Finset.univ)
          (f := fun i : {i // i ∈ (Finset.univ : Finset (Fin d))} =>
            tent ((K : ℝ) * x.ofLp i.1 - ((e.symm τ) i : ℝ)))
          (g := fprod) (i := fun i _ => eα i) ?_ ?_ ?_ ?_
        · intro i _
          exact Finset.mem_univ _
        · intro a _ b _ h
          exact eα.injective h
        · intro j _
          exact ⟨eα.symm j, Finset.mem_univ _, eα.apply_symm_apply j⟩
        · intro i _
          simp [fprod, e, eα]
      rw [hsub]
    rw [hnode, hprod]

lemma opIList_finRange_eq_zeroInterp {d K : ℕ} (f : E d → ℝ) :
    opIList (List.finRange d) K f = zeroInterp d K f := by
  funext x
  rw [opIList_eq_partialI (List.finRange d) (List.nodup_finRange d) K f]
  rw [List.toFinset_finRange]
  exact partialI_univ_eq_zeroInterp f x

lemma opI_comm {d : ℕ} {i j : Fin d} (hij : i ≠ j) (K : ℕ)
    (f : E d → ℝ) : opI i K (opI j K f) = opI j K (opI i K f) := by
  have h1 : opIList [i, j] K f = opI i K (opI j K f) := rfl
  have h2 : opIList [j, i] K f = opI j K (opI i K f) := rfl
  rw [← h1, ← h2]
  have hnd1 : ([i, j] : List (Fin d)).Nodup := by simp [hij]
  have hnd2 : ([j, i] : List (Fin d)).Nodup := by simp [Ne.symm hij]
  rw [opIList_eq_partialI [i, j] hnd1,
    opIList_eq_partialI [j, i] hnd2]
  have hset : ([i, j] : List (Fin d)).toFinset = ([j, i] : List (Fin d)).toFinset := by
    ext k
    simp [or_comm]
  rw [hset]

end LipschitzNN
