import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem permutation_clique_intersection_hypergeometric_4b44147c : ∀ (m k d : ℕ) (hk_pos : 0 < k) (hk_le : k ≤ m),
    (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d) /
      ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)
    = ∑ j ∈ Finset.range (k + 1),
        ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
            (Nat.choose m k : ℝ)) *
          ((Nat.choose j 2 : ℝ) ^ d) := by
  /- @proof-region region.target-node.session.f39d87fed14f112c begin -/
  intro m k d hk_pos hk_le
  let sel : Equiv.Perm (Fin m) → Finset (Fin m) :=
    fun π => Finset.univ.filter (fun i => (π i).val < k)
  let KSubs : Finset (Finset (Fin m)) :=
    Finset.powersetCard k Finset.univ
  have hsel_card : ∀ π : Equiv.Perm (Fin m), (sel π).card = k := by
    intro π
    let A : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < k)
    let emb : Fin k ↪ Fin m :=
      ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hk_le⟩, by
        intro a b h
        exact Fin.ext (congrArg (fun x : Fin m => x.val) h)⟩
    have hA : A = Finset.univ.map emb := by
      ext j
      rw [Finset.mem_filter, Finset.mem_map]
      constructor
      · intro hj
        exact ⟨⟨j.val, hj.2⟩, Finset.mem_univ _, rfl⟩
      · rintro ⟨a, -, haj⟩
        rw [← haj]
        exact ⟨Finset.mem_univ _, a.isLt⟩
    have hsel_eq : sel π = A.map π.symm.toEmbedding := by
      ext i
      rw [Finset.mem_map]
      simp only [sel, A, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · intro hi
        exact ⟨π i, ⟨hi, π.symm_apply_apply i⟩⟩
      · rintro ⟨j, ⟨hj, hji⟩⟩
        rw [← hji]
        simpa using hj
    calc
      (sel π).card = (A.map π.symm.toEmbedding).card := by rw [hsel_eq]
      _ = A.card := Finset.card_map _
      _ = (Finset.univ.map emb).card := by rw [hA]
      _ = (Finset.univ : Finset (Fin k)).card := Finset.card_map _
      _ = k := by simp
  have hsel_mem : ∀ π : Equiv.Perm (Fin m), sel π ∈ KSubs := by
    intro π
    simp only [KSubs, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hsel_card π⟩
  have hfiber_card : ∀ S ∈ KSubs,
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => sel π = S)).card =
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => sel π = Finset.univ.filter (fun j : Fin m => j.val < k))).card := by
    intro S hS
    let S0 : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < k)
    have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hS0k : S0.card = k := by
      simpa [S0, sel] using hsel_card (1 : Equiv.Perm (Fin m))
    let eS : {x : Fin m // x ∈ S0} ≃ {x : Fin m // x ∈ S} :=
      Finset.equivOfCardEq (by rw [hS0k, hSk])
    have hcardp : Fintype.card {x : Fin m // x ∈ S0} = Fintype.card {x : Fin m // x ∈ S} := by
      rw [Fintype.card_coe, Fintype.card_coe, hS0k, hSk]
    have hcardc : Fintype.card {x : Fin m // ¬ x ∈ S0} =
        Fintype.card {x : Fin m // ¬ x ∈ S} := by
      exact Fintype.card_compl_eq_card_compl
        (p := fun x : Fin m => x ∈ S0) (q := fun x : Fin m => x ∈ S) hcardp
    let eC : {x : Fin m // ¬ x ∈ S0} ≃ {x : Fin m // ¬ x ∈ S} :=
      Fintype.equivOfCardEq hcardc
    let ξ : Equiv.Perm (Fin m) :=
      ((Equiv.sumCompl (fun x : Fin m => x ∈ S0)).symm).trans
        ((Equiv.sumCongr eS eC).trans (Equiv.sumCompl (fun x : Fin m => x ∈ S)))
    have hξ : ∀ x : Fin m, x ∈ S0 ↔ ξ x ∈ S := by
      intro x
      by_cases hx : x ∈ S0
      · have hx' : ξ x ∈ S := by
          simp [ξ, hx, eS]
        simp [hx, hx']
      · have hx' : ξ x ∉ S := by
          simpa [ξ, hx] using (eC ⟨x, hx⟩).2
        simp [hx, hx']
    have hcompS (π : Equiv.Perm (Fin m)) (hπ : sel π = S) :
        sel (ξ.trans π) = S0 := by
      ext i
      simp only [sel, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      have hmem : (ξ i ∈ sel π) ↔ i ∈ S0 := by
        rw [hπ]
        exact (hξ i).symm
      simpa [sel] using hmem
    have hcomp0 (τ : Equiv.Perm (Fin m)) (hτ : sel τ = S0) :
        sel (ξ.symm.trans τ) = S := by
      ext i
      simp only [sel, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply]
      have hmem : (ξ.symm i ∈ sel τ) ↔ i ∈ S := by
        rw [hτ]
        have h1 := hξ (ξ.symm i)
        simpa using h1
      simpa [sel] using hmem
    let eFib : {π : Equiv.Perm (Fin m) // sel π = S} ≃
        {π : Equiv.Perm (Fin m) // sel π = S0} :=
      { toFun := fun π => ⟨ξ.trans π.1, hcompS π.1 π.2⟩
        invFun := fun π => ⟨ξ.symm.trans π.1, hcomp0 π.1 π.2⟩
        left_inv := by
          intro π
          apply Subtype.ext
          ext x
          simp [Equiv.trans]
        right_inv := by
          intro π
          apply Subtype.ext
          ext x
          simp [Equiv.trans] }
    have hcard := Fintype.card_congr eFib
    simpa [Fintype.card_subtype] using hcard
  have hedge_card : ∀ S : Finset (Fin m),
      ({e : Edge m | e.val.1 ∈ S ∧ e.val.2 ∈ S} : Set (Edge m)).ncard =
        Nat.choose S.card 2 := by
    intro S
    let EF : Finset (Edge m) :=
      Finset.univ.filter (fun e : Edge m => e.val.1 ∈ S ∧ e.val.2 ∈ S)
    have hset : ({e : Edge m | e.val.1 ∈ S ∧ e.val.2 ∈ S} : Set (Edge m)).ncard = EF.card := by
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext e
      simp [EF]
    have hg : (EF.image (fun e : Edge m => Sym2.mk e.val)) =
        S.offDiag.image Sym2.mk := by
      ext u
      constructor
      · intro hu
        rcases Finset.mem_image.mp hu with ⟨e, he, rfl⟩
        have he' : e.val.1 ∈ S ∧ e.val.2 ∈ S := by simpa [EF] using he
        have hne : e.val.1 ≠ e.val.2 := ne_of_lt e.property
        exact Finset.mem_image.mpr ⟨e.val, by simp [Finset.mem_offDiag, he'.1, he'.2, hne], rfl⟩
      · intro hu
        rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
        have hp' : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 := by
          simpa [Finset.mem_offDiag] using hp
        by_cases hlt : p.1 < p.2
        · let e : Edge m := ⟨p, hlt⟩
          have he : e ∈ EF := by simpa [EF, e, hp'.1, hp'.2.1] using trivial
          exact Finset.mem_image.mpr ⟨e, he, rfl⟩
        · have hgt : p.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hp'.2.2)
          let e : Edge m := ⟨(p.2, p.1), hgt⟩
          have he : e ∈ EF := by simpa [EF, e, hp'.1, hp'.2.1] using trivial
          refine Finset.mem_image.mpr ⟨e, he, ?_⟩
          rw [Sym2.mk_eq_mk_iff]
          exact Or.inr rfl
    have hinj : Set.InjOn (fun e : Edge m => Sym2.mk e.val) ↑EF := by
      intro e1 _ e2 _ h
      apply Subtype.ext
      rcases (Sym2.mk_eq_mk_iff.mp h) with hpair | hpair
      · exact hpair
      · have h12 : e1.val.1 = e2.val.2 := by simpa using congrArg Prod.fst hpair
        have h21 : e1.val.2 = e2.val.1 := by simpa using congrArg Prod.snd hpair
        have hlt1 : e1.val.1 < e1.val.2 := e1.property
        have hlt2 : e2.val.1 < e2.val.2 := e2.property
        rw [h12, h21] at hlt1
        exact (lt_asymm hlt2 hlt1).elim
    calc
      ({e : Edge m | e.val.1 ∈ S ∧ e.val.2 ∈ S} : Set (Edge m)).ncard = EF.card := hset
      _ = (EF.image (fun e : Edge m => Sym2.mk e.val)).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ = (S.offDiag.image Sym2.mk).card := by rw [hg]
      _ = Nat.choose S.card 2 := Sym2.card_image_offDiag S
  have hinter_card : ∀ S T : Finset (Fin m),
      ({e : Edge m | e.val.1 ∈ S ∩ T ∧ e.val.2 ∈ S ∩ T} : Set (Edge m)).ncard =
        Nat.choose (S ∩ T).card 2 := by
    intro S T
    simpa [Finset.mem_inter] using hedge_card (S ∩ T)
  have hpair_count : ∀ j ∈ Finset.range (k + 1),
      ((Finset.univ.filter (fun ST : Finset (Fin m) × Finset (Fin m) =>
          ST.1 ∈ KSubs ∧ ST.2 ∈ KSubs ∧ (ST.1 ∩ ST.2).card = j)).card : ℝ) =
        (Nat.choose m k : ℝ) * (Nat.choose k j : ℝ) *
          (Nat.choose (m - k) (k - j) : ℝ) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfixed : ∀ S ∈ KSubs,
        (KSubs.filter (fun T : Finset (Fin m) => (S ∩ T).card = j)).card =
          Nat.choose k j * Nat.choose (m - k) (k - j) := by
      intro S hS
      have hSk : S.card = k := (Finset.mem_powersetCard.mp hS).2
      let left : Finset (Finset (Fin m)) :=
        KSubs.filter (fun T : Finset (Fin m) => (S ∩ T).card = j)
      let right : Finset (Finset (Fin m) × Finset (Fin m)) :=
        S.powersetCard j ×ˢ (Finset.univ \ S).powersetCard (k - j)
      have hright_card : right.card =
          Nat.choose k j * Nat.choose (m - k) (k - j) := by
        have hcomp : (Finset.univ \ S).card = m - k := by
          rw [Finset.card_sdiff]
          simp [hSk]
        change (S.powersetCard j ×ˢ (Finset.univ \ S).powersetCard (k - j)).card = _
        rw [Finset.card_product, Finset.card_powersetCard,
          Finset.card_powersetCard, hSk, hcomp]
      have hbij : left.card = right.card := by
        refine Finset.card_bij' (s := left) (t := right)
          (fun T _ => (S ∩ T, T \ S))
          (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
        · intro T hT
          have hTK : T ∈ KSubs := (Finset.mem_filter.mp hT).1
          have hTj : (S ∩ T).card = j := (Finset.mem_filter.mp hT).2
          have hTk : T.card = k := (Finset.mem_powersetCard.mp hTK).2
          have h1 : S ∩ T ∈ S.powersetCard j := by
            exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hTj⟩
          have h2 : T \ S ∈ (Finset.univ \ S).powersetCard (k - j) := by
            refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
            · intro x hx
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                (Finset.mem_sdiff.mp hx).2⟩
            · rw [Finset.card_sdiff, hTk, hTj]
          exact Finset.mem_product.mpr ⟨h1, h2⟩
        · intro p hp
          rcases p with ⟨U, V⟩
          have hp' := Finset.mem_product.mp hp
          have hUsub : U ⊆ S := (Finset.mem_powersetCard.mp hp'.1).1
          have hUcard : U.card = j := (Finset.mem_powersetCard.mp hp'.1).2
          have hVsub : V ⊆ Finset.univ \ S := (Finset.mem_powersetCard.mp hp'.2).1
          have hVcard : V.card = k - j := (Finset.mem_powersetCard.mp hp'.2).2
          have hdisj : Disjoint U V := by
            rw [Finset.disjoint_left]
            intro x hxU hxV
            exact (Finset.mem_sdiff.mp (hVsub hxV)).2 (hUsub hxU)
          have hUK : U ∪ V ∈ KSubs := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
            rw [Finset.card_union_of_disjoint hdisj, hUcard, hVcard]
            omega
          have hInter : S ∩ (U ∪ V) = U := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxS, hxU | hxV⟩
              · exact hxU
              · exact ((Finset.mem_sdiff.mp (hVsub hxV)).2 hxS).elim
            · intro hxU
              exact ⟨hUsub hxU, Or.inl hxU⟩
          simp only [left, Finset.mem_filter]
          exact ⟨hUK, by rw [hInter, hUcard]⟩
        · intro T hT
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · rintro (⟨hxS, hxT⟩ | ⟨hxT, hxS⟩) <;> exact hxT
          · intro hxT
            by_cases hxS : x ∈ S
            · exact Or.inl ⟨hxS, hxT⟩
            · exact Or.inr ⟨hxT, hxS⟩
        · intro p hp
          rcases p with ⟨U, V⟩
          have hp' := Finset.mem_product.mp hp
          have hUsub : U ⊆ S := (Finset.mem_powersetCard.mp hp'.1).1
          have hVsub : V ⊆ Finset.univ \ S := (Finset.mem_powersetCard.mp hp'.2).1
          apply Prod.ext
          · ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxS, hxU | hxV⟩
              · exact hxU
              · exact ((Finset.mem_sdiff.mp (hVsub hxV)).2 hxS).elim
            · intro hxU
              exact ⟨hUsub hxU, Or.inl hxU⟩
          · ext x
            simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hxU | hxV, hxS⟩
              · exact (hxS (hUsub hxU)).elim
              · exact hxV
            · intro hxV
              exact ⟨Or.inr hxV, (Finset.mem_sdiff.mp (hVsub hxV)).2⟩
      calc
        (KSubs.filter (fun T : Finset (Fin m) => (S ∩ T).card = j)).card = left.card := rfl
        _ = right.card := hbij
        _ = Nat.choose k j * Nat.choose (m - k) (k - j) := hright_card
    let P : Finset (Finset (Fin m) × Finset (Fin m)) :=
      Finset.univ.filter (fun ST : Finset (Fin m) × Finset (Fin m) =>
        ST.1 ∈ KSubs ∧ ST.2 ∈ KSubs ∧ (ST.1 ∩ ST.2).card = j)
    let Q : Finset (Finset (Fin m) × Finset (Fin m)) :=
      (KSubs ×ˢ KSubs).filter (fun ST : Finset (Fin m) × Finset (Fin m) =>
        (ST.1 ∩ ST.2).card = j)
    have hPQ : P.card = Q.card := by
      congr 1
      ext ST
      simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product]
      tauto
    have hfiberQ : ∀ S ∈ KSubs,
        (Q.filter (fun ST : Finset (Fin m) × Finset (Fin m) => ST.1 = S)).card =
          (KSubs.filter (fun T : Finset (Fin m) => (S ∩ T).card = j)).card := by
      intro S hS
      symm
      refine Finset.card_bij (fun T _ => (S, T)) ?_ ?_ ?_
      · intro T hT
        have hTK : T ∈ KSubs := (Finset.mem_filter.mp hT).1
        have hTj : (S ∩ T).card = j := (Finset.mem_filter.mp hT).2
        have hmemQ : (S, T) ∈ Q := by
          simp only [Q, Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨hS, hTK⟩, hTj⟩
        exact Finset.mem_filter.mpr ⟨hmemQ, rfl⟩
      · intro T₁ _ T₂ _ h
        exact congrArg Prod.snd h
      · intro ST hST
        rcases ST with ⟨S', T⟩
        have hQ : (S', T) ∈ Q := (Finset.mem_filter.mp hST).1
        have hS' : S' = S := (Finset.mem_filter.mp hST).2
        have hQfacts := Finset.mem_filter.mp hQ
        have hp := Finset.mem_product.mp hQfacts.1
        have hj' : (S' ∩ T).card = j := hQfacts.2
        refine ⟨T, ?_, ?_⟩
        · have hTK : T ∈ KSubs := hp.2
          have hTj : (S ∩ T).card = j := by simpa [hS'] using hj'
          exact Finset.mem_filter.mpr ⟨hTK, hTj⟩
        · exact Prod.ext hS'.symm rfl
    have hmaps : Set.MapsTo (fun ST : Finset (Fin m) × Finset (Fin m) => ST.1)
        ↑Q ↑KSubs := by
      intro ST hST
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hST).1).1
    have hQsum := Finset.card_eq_sum_card_fiberwise
      (f := fun ST : Finset (Fin m) × Finset (Fin m) => ST.1)
      (s := Q) (t := KSubs) hmaps
    have hKcard : KSubs.card = Nat.choose m k := by
      change (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card = _
      rw [Finset.card_powersetCard]
      simp
    have hnat : P.card =
        Nat.choose m k * (Nat.choose k j * Nat.choose (m - k) (k - j)) := by
      calc
        P.card = Q.card := hPQ
        _ = ∑ S ∈ KSubs,
            (Q.filter (fun ST : Finset (Fin m) × Finset (Fin m) => ST.1 = S)).card := hQsum
        _ = ∑ S ∈ KSubs,
            (KSubs.filter (fun T : Finset (Fin m) => (S ∩ T).card = j)).card := by
          apply Finset.sum_congr rfl
          intro S hS
          exact hfiberQ S hS
        _ = ∑ S ∈ KSubs,
            (Nat.choose k j * Nat.choose (m - k) (k - j)) := by
          apply Finset.sum_congr rfl
          intro S hS
          exact hfixed S hS
        _ = KSubs.card * (Nat.choose k j * Nat.choose (m - k) (k - j)) := by
          simp [Finset.sum_const]
        _ = Nat.choose m k * (Nat.choose k j * Nat.choose (m - k) (k - j)) := by
          rw [hKcard]
    change (P.card : ℝ) = _
    rw [hnat]
    push_cast
    ring
  have hsum_group : ∀ (f : Finset (Fin m) → Finset (Fin m) → ℝ),
      (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m), f (sel π) (sel σ)) /
          ((Fintype.card (Equiv.Perm (Fin m)) : ℝ) ^ 2)
        = (∑ S ∈ KSubs, ∑ T ∈ KSubs, f S T) /
            ((Nat.choose m k : ℝ) ^ 2) := by
    intro f
    let S0 : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < k)
    let c : ℕ :=
      (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => sel π = S0)).card
    have hcardK : KSubs.card = Nat.choose m k := by
      change (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card = _
      rw [Finset.card_powersetCard]
      simp
    have hfiber : ∀ S ∈ KSubs,
        (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => sel π = S)).card = c := by
      intro S hS
      exact hfiber_card S hS
    have hc_pos : 0 < c := by
      have hid : (1 : Equiv.Perm (Fin m)) ∈
          Finset.univ.filter (fun π : Equiv.Perm (Fin m) => sel π = S0) := by
        simp [S0, sel]
      exact Finset.card_pos.mpr ⟨1, hid⟩
    have hsum_sel : ∀ (g : Finset (Fin m) → ℝ),
        (∑ π : Equiv.Perm (Fin m), g (sel π)) =
          (c : ℝ) * ∑ S ∈ KSubs, g S := by
      intro g
      have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), sel π ∈ KSubs := by
        intro π _
        exact hsel_mem π
      have hfib := (Finset.sum_fiberwise_of_maps_to'
        (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
        (t := KSubs) (g := sel) hmaps (f := g)).symm
      calc
        (∑ π : Equiv.Perm (Fin m), g (sel π)) =
            ∑ S ∈ KSubs,
              ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin m) => sel π = S), g S := hfib
        _ = ∑ S ∈ KSubs, (c : ℝ) * g S := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [Finset.sum_const, nsmul_eq_mul, hfiber S hS]
        _ = (c : ℝ) * ∑ S ∈ KSubs, g S := by
          rw [Finset.mul_sum]
    have hdouble :
        (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m), f (sel π) (sel σ)) =
          (c : ℝ) * ((c : ℝ) * ∑ S ∈ KSubs, ∑ T ∈ KSubs, f S T) := by
      calc
        (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m), f (sel π) (sel σ)) =
            ∑ π : Equiv.Perm (Fin m),
              (c : ℝ) * ∑ T ∈ KSubs, f (sel π) T := by
          apply Finset.sum_congr rfl
          intro π _
          exact hsum_sel (fun T => f (sel π) T)
        _ = (c : ℝ) *
            ∑ π : Equiv.Perm (Fin m), ∑ T ∈ KSubs, f (sel π) T := by
          rw [Finset.mul_sum]
        _ = (c : ℝ) * ((c : ℝ) * ∑ S ∈ KSubs, ∑ T ∈ KSubs, f S T) := by
          rw [hsum_sel (fun S => ∑ T ∈ KSubs, f S T)]
    have hPnat : Fintype.card (Equiv.Perm (Fin m)) = Nat.choose m k * c := by
      have hmaps : ∀ π ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), sel π ∈ KSubs := by
        intro π _
        exact hsel_mem π
      have hcard := Finset.card_eq_sum_card_fiberwise
        (f := sel) (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
        (t := KSubs) hmaps
      calc
        Fintype.card (Equiv.Perm (Fin m)) =
            ∑ S ∈ KSubs,
              (Finset.univ.filter (fun π : Equiv.Perm (Fin m) => sel π = S)).card := by
          simpa using hcard
        _ = ∑ S ∈ KSubs, c := by
          apply Finset.sum_congr rfl
          intro S hS
          exact hfiber S hS
        _ = KSubs.card * c := by
          simp [Finset.sum_const]
        _ = Nat.choose m k * c := by
          rw [hcardK]
    have hPreal : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
        (Nat.choose m k : ℝ) * (c : ℝ) := by
      exact_mod_cast hPnat
    have hcR : (c : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hc_pos
    have hK_pos : 0 < KSubs.card := by
      exact Finset.card_pos.mpr ⟨sel 1, hsel_mem 1⟩
    have hC_pos : 0 < Nat.choose m k := by
      simpa [hcardK] using hK_pos
    have hCR : (Nat.choose m k : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hC_pos
    rw [hdouble, hPreal]
    field_simp [hcR, hCR]
  let g : ℕ → ℝ := fun j => (Nat.choose j 2 : ℝ) ^ d
  let f : Finset (Fin m) → Finset (Fin m) → ℝ := fun S T => g (S ∩ T).card
  have hedge_sel : ∀ π σ : Equiv.Perm (Fin m),
      (cliqueEdges m k π ∩ cliqueEdges m k σ).ncard =
        ({e : Edge m | e.val.1 ∈ sel π ∩ sel σ ∧
          e.val.2 ∈ sel π ∩ sel σ} : Set (Edge m)).ncard := by
    intro π σ
    congr 1
    ext e
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, cliqueEdges, cliqueVertices, sel,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
    tauto
  have hsummand : ∀ π σ : Equiv.Perm (Fin m),
      ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d =
        f (sel π) (sel σ) := by
    intro π σ
    rw [hedge_sel π σ, hinter_card (sel π) (sel σ)]
  have hrewrite :
      (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d) =
        ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          f (sel π) (sel σ) := by
    apply Finset.sum_congr rfl
    intro π _
    apply Finset.sum_congr rfl
    intro σ _
    exact hsummand π σ
  have hgroup :
      (∑ S ∈ KSubs, ∑ T ∈ KSubs, g (S ∩ T).card) =
        ∑ j ∈ Finset.range (k + 1),
          (((Finset.univ.filter (fun ST : Finset (Fin m) × Finset (Fin m) =>
              ST.1 ∈ KSubs ∧ ST.2 ∈ KSubs ∧ (ST.1 ∩ ST.2).card = j)).card : ℝ) * g j) := by
    have hmaps : ∀ ST ∈ KSubs ×ˢ KSubs,
        (ST.1 ∩ ST.2).card ∈ Finset.range (k + 1) := by
      intro ST hST
      have hp := Finset.mem_product.mp hST
      have hS : ST.1.card = k := (Finset.mem_powersetCard.mp hp.1).2
      have hle : (ST.1 ∩ ST.2).card ≤ ST.1.card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [Finset.mem_range]
      omega
    have hfib := (Finset.sum_fiberwise_of_maps_to'
      (s := KSubs ×ˢ KSubs) (t := Finset.range (k + 1))
      (g := fun ST : Finset (Fin m) × Finset (Fin m) => (ST.1 ∩ ST.2).card)
      hmaps (f := g)).symm
    calc
      (∑ S ∈ KSubs, ∑ T ∈ KSubs, g (S ∩ T).card) =
          ∑ ST ∈ KSubs ×ˢ KSubs, g (ST.1 ∩ ST.2).card := by
        rw [Finset.sum_product]
      _ = ∑ j ∈ Finset.range (k + 1),
            ∑ ST ∈ (KSubs ×ˢ KSubs).filter
              (fun ST : Finset (Fin m) × Finset (Fin m) =>
                (ST.1 ∩ ST.2).card = j), g j := hfib
      _ = ∑ j ∈ Finset.range (k + 1),
            (((KSubs ×ˢ KSubs).filter
              (fun ST : Finset (Fin m) × Finset (Fin m) =>
                (ST.1 ∩ ST.2).card = j)).card : ℝ) * g j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ j ∈ Finset.range (k + 1),
          (((Finset.univ.filter (fun ST : Finset (Fin m) × Finset (Fin m) =>
              ST.1 ∈ KSubs ∧ ST.2 ∈ KSubs ∧ (ST.1 ∩ ST.2).card = j)).card : ℝ) * g j) := by
        apply Finset.sum_congr rfl
        intro j _
        have hcard : ((KSubs ×ˢ KSubs).filter
            (fun ST : Finset (Fin m) × Finset (Fin m) =>
              (ST.1 ∩ ST.2).card = j)).card =
            (Finset.univ.filter (fun ST : Finset (Fin m) × Finset (Fin m) =>
              ST.1 ∈ KSubs ∧ ST.2 ∈ KSubs ∧ (ST.1 ∩ ST.2).card = j)).card := by
          congr 1
          ext ST
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
          tauto
        rw [hcard]
  have hgroup' :
      (∑ S ∈ KSubs, ∑ T ∈ KSubs, g (S ∩ T).card) =
        ∑ j ∈ Finset.range (k + 1),
          (((Nat.choose m k : ℝ) * (Nat.choose k j : ℝ) *
              (Nat.choose (m - k) (k - j) : ℝ)) * g j) := by
    rw [hgroup]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hpair_count j hj]
  have hKcard : KSubs.card = Nat.choose m k := by
    change (Finset.powersetCard k (Finset.univ : Finset (Fin m))).card = _
    rw [Finset.card_powersetCard]
    simp
  have hK_pos : 0 < KSubs.card := Finset.card_pos.mpr ⟨sel 1, hsel_mem 1⟩
  have hC_pos : 0 < Nat.choose m k := by simpa [hKcard] using hK_pos
  have hC_ne : (Nat.choose m k : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt hC_pos
  rw [hrewrite, hsum_group f]
  change (∑ S ∈ KSubs, ∑ T ∈ KSubs, g (S ∩ T).card) /
      (Nat.choose m k : ℝ) ^ 2 =
    ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
          (Nat.choose m k : ℝ)) *
        ((Nat.choose j 2 : ℝ) ^ d)
  rw [hgroup', Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  change (((Nat.choose m k : ℝ) * (Nat.choose k j : ℝ) *
        (Nat.choose (m - k) (k - j) : ℝ)) * (Nat.choose j 2 : ℝ) ^ d) /
      (Nat.choose m k : ℝ) ^ 2 =
    ((Nat.choose k j : ℝ) * (Nat.choose (m - k) (k - j) : ℝ) /
        (Nat.choose m k : ℝ)) * (Nat.choose j 2 : ℝ) ^ d
  field_simp [hC_ne]
  /- @proof-region region.target-node.session.f39d87fed14f112c end -/

end Statlib.Imported

