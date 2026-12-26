import Lean
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Vocabulary
import ProverJobs.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Base

namespace PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_e358b3d817bb450bbb3be7e54a9337d8.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem permutation_double_average_hypergeom_identity_c8c9e64c : ∀ (m k : ℕ) (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) (mu : ℝ),
    (1 / ((Nat.factorial m : ℝ) ^ 2)) *
      (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        Real.exp (mu ^ 2 *
          (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℕ) : ℝ)))
      = ∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
          (((Nat.choose k h : ℝ) * (Nat.choose (m - k) (k - h) : ℝ)) /
            (Nat.choose m k : ℝ)) *
          Real.exp (mu ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2)) := by
  /- @proof-region region.target-node.session.513ff6880275ad1b begin -/
  intro m k hm hk1 hkm mu
  classical
  let L : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < k)
  let U : Equiv.Perm (Fin m) → Finset (Fin m) :=
    fun π => Finset.univ.filter (fun i : Fin m => (π i).val < k)
  have hLcard : L.card = k := by
    dsimp [L]
    simpa [Nat.min_eq_right hkm] using (Fin.card_filter_val_lt (n := m) (m := k))
  have hrel : ∀ (π π' : Equiv.Perm (Fin m)),
      (U π ∩ U π').card =
        (L.filter (fun j : Fin m => (π' * π⁻¹) j ∈ L)).card := by
    intro π π'
    let ρ : Equiv.Perm (Fin m) := π' * π⁻¹
    have h_image : (U π ∩ U π').image π = L.filter (fun j : Fin m => ρ j ∈ L) := by
      ext j
      constructor
      · intro hj
        rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
        simp only [Finset.mem_inter, U, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hi.1, ?_⟩
        have hρ : ρ (π i) = π' i := by
          dsimp [ρ]
          simp
        simpa [hρ] using hi.2
      · intro hj
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine Finset.mem_image.mpr ⟨π.symm j, ?_, by simp⟩
        simp only [Finset.mem_inter, U, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · simpa using hj.1
        · have hρ : ρ j = π' (π.symm j) := by
            rfl
          simpa [hρ] using hj.2
    have hcard :
        (U π ∩ U π').card = ((U π ∩ U π').image π).card := by
      exact (Finset.card_image_of_injOn (s := U π ∩ U π') (f := π)
        (by
          intro x _ y _ hxy
          exact π.injective hxy)).symm
    rw [hcard, h_image]
  have hPairCard : ∀ W : Finset (Fin m),
      ((W.product W).filter (fun p : Fin m × Fin m => p.1 < p.2)).card =
        W.card.choose 2 := by
    intro W
    let s : Finset (Fin m × Fin m) :=
      (W.product W).filter (fun p => p.1 < p.2)
    let t : Finset (Finset (Fin m)) := Finset.powersetCard 2 W
    change s.card = W.card.choose 2
    have hbij : s.card = t.card := by
      apply Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m)))
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpW := Finset.mem_product.mp hp'.1
        have hplt := hp'.2
        rw [Finset.mem_powersetCard]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hpW.1
          · exact hpW.2
        · exact Finset.card_pair (ne_of_lt hplt)
      · intro p hp q hq heq
        have hp' := Finset.mem_filter.mp hp
        have hplt : p.1 < p.2 := hp'.2
        have hq' := Finset.mem_filter.mp hq
        have hqlt : q.1 < q.2 := hq'.2
        have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin m)) := by
          rw [← heq]; simp
        have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin m)) := by
          rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
        rcases hp1 with h11 | h12 <;> rcases hp2 with h21 | h22
        · exact absurd (h11.trans h21.symm) (ne_of_lt hplt)
        · exact Prod.ext h11 h22
        · have : q.2 < q.1 := by simpa [h12, h21] using hplt
          exact absurd this (not_lt_of_gt hqlt)
        · exact absurd (h12.trans h22.symm) (ne_of_lt hplt)
      · intro T hT
        rcases Finset.mem_powersetCard.mp hT with ⟨hTW, hTcard⟩
        rcases (Finset.card_eq_two.mp hTcard) with ⟨x, y, hxy, rfl⟩
        have hxW : x ∈ W := hTW (by simp)
        have hyW : y ∈ W := hTW (by simp)
        rcases lt_trichotomy x y with hlt | heq | hgt
        · refine ⟨(x, y), ?_, rfl⟩
          simp [s, hxW, hyW, hlt]
        · exact absurd heq hxy
        · refine ⟨(y, x), ?_, ?_⟩
          · simp [s, hxW, hyW, hgt]
          · ext z
            simp only [Finset.mem_insert, Finset.mem_singleton]
            tauto
    calc
      s.card = t.card := hbij
      _ = W.card.choose 2 := by
        dsimp [t]
        rw [Finset.card_powersetCard]
  have hEdgeFinsetCard : ∀ W : Finset (Fin m),
      (Finset.univ.filter (fun e : Edge m => e.val.1 ∈ W ∧ e.val.2 ∈ W)).card =
        W.card.choose 2 := by
    intro W
    let s : Finset (Edge m) :=
      Finset.univ.filter (fun e : Edge m => e.val.1 ∈ W ∧ e.val.2 ∈ W)
    let t : Finset (Fin m × Fin m) :=
      (W.product W).filter (fun p => p.1 < p.2)
    change s.card = W.card.choose 2
    have hbij : s.card = t.card := by
      apply Finset.card_bij (fun e _ => e.val)
      · intro e he
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at he
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨he.1, he.2⟩, e.property⟩
      · intro e₁ _ e₂ _ heq
        exact Subtype.ext heq
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpW := Finset.mem_product.mp hp'.1
        have hplt := hp'.2
        refine ⟨⟨p, hplt⟩, ?_, rfl⟩
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hpW
    calc
      s.card = t.card := hbij
      _ = W.card.choose 2 := hPairCard W
  have hNcard : ∀ (π π' : Equiv.Perm (Fin m)),
      (cliqueEdges m k π ∩ cliqueEdges m k π').ncard =
        (U π ∩ U π').card.choose 2 := by
    intro π π'
    let W : Finset (Fin m) := U π ∩ U π'
    let E : Finset (Edge m) :=
      Finset.univ.filter (fun e : Edge m => e.val.1 ∈ W ∧ e.val.2 ∈ W)
    have hset : cliqueEdges m k π ∩ cliqueEdges m k π' = (↑E : Set (Edge m)) := by
      ext e
      simp [E, W, U, cliqueEdges, cliqueVertices, Finset.mem_inter]
      tauto
    rw [hset, Set.ncard_coe_finset, hEdgeFinsetCard]
  let pre : Equiv.Perm (Fin m) → Finset (Fin m) :=
    fun ρ => Finset.univ.filter (fun i : Fin m => ρ i ∈ L)
  have hPreCard : ∀ ρ : Equiv.Perm (Fin m), (pre ρ).card = k := by
    intro ρ
    have himg : (pre ρ).image ρ = L := by
      ext y
      constructor
      · intro hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        simpa [pre] using hx
      · intro hy
        refine Finset.mem_image.mpr ⟨ρ.symm y, ?_, by simp⟩
        simp [pre, hy]
    have hcard := Finset.card_image_of_injective (pre ρ) ρ.injective
    rw [himg] at hcard
    exact hcard.symm.trans hLcard
  have hNcardMul : ∀ (π π' : Equiv.Perm (Fin m)),
      (cliqueEdges m k π ∩ cliqueEdges m k π').ncard =
        (L.filter (fun j : Fin m => (π' * π⁻¹) j ∈ L)).card *
          ((L.filter (fun j : Fin m => (π' * π⁻¹) j ∈ L)).card - 1) / 2 := by
    intro π π'
    rw [hNcard, hrel, Nat.choose_two_right]
  let K : Finset (Finset (Fin m)) := Finset.powersetCard k Finset.univ
  let C : Finset (Fin m) := Lᶜ
  have hCcard : C.card = m - k := by
    dsimp [C]
    rw [Finset.card_compl, Fintype.card_fin, hLcard]
  have hKcard : K.card = Nat.choose m k := by
    dsimp [K]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hCount : ∀ h : ℕ, h ≤ k →
      (K.filter (fun S : Finset (Fin m) => (S ∩ L).card = h)).card =
        Nat.choose k h * Nat.choose (m - k) (k - h) := by
    intro h hhk
    let D : Finset (Finset (Fin m)) :=
      K.filter (fun S : Finset (Fin m) => (S ∩ L).card = h)
    let t : Finset (Finset (Fin m) × Finset (Fin m)) :=
      Finset.powersetCard h L ×ˢ Finset.powersetCard (k - h) C
    change D.card = Nat.choose k h * Nat.choose (m - k) (k - h)
    have hbij : D.card = t.card := by
      apply Finset.card_bij (fun S _ => (S ∩ L, S \ L))
      · intro S hS
        simp only [D, Finset.mem_filter] at hS
        have hSK := hS.1
        have hInt := hS.2
        rw [Finset.mem_powersetCard] at hSK
        have hScard : S.card = k := hSK.2
        rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
        dsimp only
        constructor
        · constructor
          · intro x hx
            exact (Finset.mem_inter.mp hx).2
          · exact hInt
        · constructor
          · intro x hx
            simp only [Finset.mem_sdiff] at hx
            dsimp [C]
            simp [hx.2]
          · rw [Finset.card_sdiff, hScard, Finset.inter_comm, hInt]
      · intro S₁ _ S₂ _ heq
        simp only [Prod.mk.injEq] at heq
        ext x
        by_cases hxL : x ∈ L
        · have hiff : x ∈ S₁ ∩ L ↔ x ∈ S₂ ∩ L := by rw [heq.1]
          simpa [hxL] using hiff
        · have hiff : x ∈ S₁ \ L ↔ x ∈ S₂ \ L := by rw [heq.2]
          simpa [hxL] using hiff
      · intro p hp
        rcases p with ⟨A, B⟩
        have hp' := Finset.mem_product.mp hp
        have hA := Finset.mem_powersetCard.mp hp'.1
        have hB := Finset.mem_powersetCard.mp hp'.2
        have hAsub : A ⊆ L := hA.1
        have hBsub : B ⊆ C := hB.1
        have hAcard : A.card = h := hA.2
        have hBcard : B.card = k - h := hB.2
        let S : Finset (Fin m) := A ∪ B
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro x hxA hxB
          have hxL : x ∈ L := hAsub hxA
          have hxC : x ∈ C := hBsub hxB
          dsimp [C] at hxC
          simp at hxC
          exact hxC hxL
        have hScard : S.card = k := by
          dsimp [S]
          rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard]
          omega
        have hinter : S ∩ L = A := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_inter.mp hx with ⟨hxS, hxL⟩
            rcases Finset.mem_union.mp hxS with hxA | hxB
            · exact hxA
            · have hxC : x ∈ C := hBsub hxB
              dsimp [C] at hxC
              simp at hxC
              exact absurd hxL hxC
          · intro hxA
            exact Finset.mem_inter.mpr ⟨Finset.mem_union_left B hxA, hAsub hxA⟩
        have hsdiff : S \ L = B := by
          ext x
          constructor
          · intro hx
            rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxL⟩
            rcases Finset.mem_union.mp hxS with hxA | hxB
            · exact absurd (hAsub hxA) hxL
            · exact hxB
          · intro hxB
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right A hxB, by
              have hxC : x ∈ C := hBsub hxB
              dsimp [C] at hxC
              simpa using hxC⟩
        have hSD : S ∈ D := by
          simp only [D, Finset.mem_filter]
          constructor
          · rw [show S ∈ K ↔ S ⊆ Finset.univ ∧ S.card = k from Finset.mem_powersetCard]
            exact ⟨by simp, hScard⟩
          · rw [hinter, hAcard]
        refine ⟨S, hSD, ?_⟩
        simp only [Prod.mk.injEq]
        exact ⟨hinter, hsdiff⟩
    calc
      D.card = t.card := hbij
      _ = Nat.choose k h * Nat.choose (m - k) (k - h) := by
        dsimp [t]
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          hLcard, hCcard]
  let fiber : Finset (Fin m) → Finset (Equiv.Perm (Fin m)) :=
    fun S => Finset.univ.filter (fun ρ => pre ρ = S)
  have hFiberConst : ∀ S : Finset (Fin m), S.card = k →
      (fiber S).card = (fiber L).card := by
    intro S hScard
    let eS : {x // x ∈ S} ≃ {x // x ∈ L} :=
      Finset.equivOfCardEq (by rw [hScard, hLcard])
    let eC : {x // ¬ x ∈ S} ≃ {x // ¬ x ∈ L} :=
      Fintype.equivOfCardEq (by
        rw [Fintype.card_subtype_compl (fun x : Fin m => x ∈ S),
          Fintype.card_subtype_compl (fun x : Fin m => x ∈ L)]
        simp [hScard, hLcard])
    let τ : Equiv.Perm (Fin m) := Equiv.subtypeCongr eS eC
    have hτ : ∀ x : Fin m, x ∈ S ↔ τ x ∈ L := by
      intro x
      by_cases hx : x ∈ S
      · have hxL : τ x ∈ L := by
          dsimp [τ]
          simp [Equiv.subtypeCongr, hx]
        simp [hx, hxL]
      · have hxL : τ x ∉ L := by
          dsimp [τ]
          simpa [Equiv.subtypeCongr, hx] using (eC ⟨x, hx⟩).property
        simp [hx, hxL]
    have hbij : (fiber S).card = (fiber L).card := by
      apply Finset.card_bij (fun ρ _ => ρ * τ⁻¹)
      · intro ρ hρ
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
        ext x
        simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : ρ (τ⁻¹ x) ∈ L ↔ τ⁻¹ x ∈ S := by
          have := congrArg (fun U : Finset (Fin m) => (τ⁻¹ x) ∈ U) hρ
          simpa [pre] using this
        have h2 : τ⁻¹ x ∈ S ↔ x ∈ L := by
          have := hτ (τ⁻¹ x)
          simpa using this
        calc
          (ρ * τ⁻¹) x ∈ L ↔ ρ (τ⁻¹ x) ∈ L := by simp
          _ ↔ τ⁻¹ x ∈ S := h1
          _ ↔ x ∈ L := h2
      · intro ρ₁ _ ρ₂ _ heq
        have hcancel := congrArg (fun σ : Equiv.Perm (Fin m) => σ * τ) heq
        simpa [mul_assoc] using hcancel
      · intro η hη
        refine ⟨η * τ, ?_, ?_⟩
        · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
          ext x
          simp only [pre, Finset.mem_filter, Finset.mem_univ, true_and]
          have h1 : η (τ x) ∈ L ↔ τ x ∈ L := by
            have := congrArg (fun U : Finset (Fin m) => (τ x) ∈ U) hη
            simpa [pre] using this
          have h2 : τ x ∈ L ↔ x ∈ S := (hτ x).symm
          calc
            (η * τ) x ∈ L ↔ η (τ x) ∈ L := by simp
            _ ↔ τ x ∈ L := h1
            _ ↔ x ∈ S := h2
        · simp [mul_assoc]
    exact hbij
  let expfun : ℕ → ℝ :=
    fun h => Real.exp (mu ^ 2 * ((h : ℝ) * ((h : ℝ) - 1) / 2))
  have hGroup :
      (∑ S ∈ K, expfun ((S ∩ L).card)) =
        ∑ h ∈ Finset.range (k + 1),
          ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) * expfun h := by
    let hOf : Finset (Fin m) → Fin (k + 1) :=
      fun S => ⟨(S ∩ L).card,
        Nat.lt_succ_of_le (by
          have hle : (S ∩ L).card ≤ L.card :=
            Finset.card_le_card (by
              intro x hx
              exact (Finset.mem_inter.mp hx).2)
          simpa [hLcard] using hle)⟩
    have hfib := Finset.sum_fiberwise K hOf (fun S => expfun ((S ∩ L).card))
    have hterm : ∀ j : Fin (k + 1),
        (∑ S ∈ K with hOf S = j, expfun ((S ∩ L).card)) =
          ((Nat.choose k j.val * Nat.choose (m - k) (k - j.val) : ℕ) : ℝ) *
            expfun j.val := by
      intro j
      have hfilter : (K.filter (fun S => hOf S = j)) =
          K.filter (fun S => (S ∩ L).card = j.val) := by
        ext S
        by_cases hS : S ∈ K
        · simp only [Finset.mem_filter, hS, true_and]
          constructor
          · intro heq
            exact congrArg Fin.val heq
          · intro heq
            exact Fin.ext heq
        · simp [Finset.mem_filter, hS]
      rw [hfilter]
      have hconst : ∀ S ∈ K.filter (fun S => (S ∩ L).card = j.val),
          expfun ((S ∩ L).card) = expfun j.val := by
        intro S hS
        simp only [Finset.mem_filter] at hS
        rw [hS.2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        hCount j.val (Nat.le_of_lt_succ j.isLt)]
      simp [nsmul_eq_mul]
    calc
      (∑ S ∈ K, expfun ((S ∩ L).card))
          = ∑ j : Fin (k + 1), ∑ S ∈ K with hOf S = j,
              expfun ((S ∩ L).card) := hfib.symm
      _ = ∑ j : Fin (k + 1),
            ((Nat.choose k j.val * Nat.choose (m - k) (k - j.val) : ℕ) : ℝ) *
              expfun j.val := Finset.sum_congr rfl (fun j _ => hterm j)
      _ = ∑ h ∈ Finset.range (k + 1),
            ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) * expfun h := by
        simpa using (Fin.sum_univ_eq_sum_range
          (fun h => ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) * expfun h)
          (k + 1))
  let g : Equiv.Perm (Fin m) → ℕ :=
    fun ρ => (L.filter (fun j : Fin m => ρ j ∈ L)).card
  let F : Equiv.Perm (Fin m) → ℝ := fun ρ => expfun (g ρ)
  have hCastHalf : ∀ r : ℕ, ((r * (r - 1) / 2 : ℕ) : ℝ) =
      (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    intro r
    rw [← Nat.choose_two_right r]
    exact Nat.cast_choose_two ℝ r
  have hTermEq : ∀ (π π' : Equiv.Perm (Fin m)),
      Real.exp (mu ^ 2 *
        (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℕ) : ℝ)) =
        F (π' * π⁻¹) := by
    intro π π'
    dsimp [F, g, expfun]
    rw [hNcardMul, hCastHalf]
    simp [Equiv.Perm.coe_mul]
  have hInner : ∀ π : Equiv.Perm (Fin m),
      (∑ π' : Equiv.Perm (Fin m), F (π' * π⁻¹)) =
        ∑ ρ : Equiv.Perm (Fin m), F ρ := by
    intro π
    let eR : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
      { toFun := fun ρ => ρ * π⁻¹
        invFun := fun ρ => ρ * π
        left_inv := by intro ρ; simp [mul_assoc]
        right_inv := by intro ρ; simp [mul_assoc] }
    have hsum := Finset.sum_equiv (s := Finset.univ) (t := Finset.univ)
      (f := fun x : Equiv.Perm (Fin m) => F (eR x)) (g := F) eR
      (by intro x; simp) (by intro x _; rfl)
    simpa [eR] using hsum
  have hDouble :
      (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        Real.exp (mu ^ 2 *
          (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℕ) : ℝ))) =
        (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
          (∑ ρ : Equiv.Perm (Fin m), F ρ) := by
    have hstep1 :
        (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          Real.exp (mu ^ 2 *
            (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℕ) : ℝ))) =
          ∑ π : Equiv.Perm (Fin m),
            ∑ π' : Equiv.Perm (Fin m), F (π' * π⁻¹) := by
      apply Finset.sum_congr rfl
      intro π _
      apply Finset.sum_congr rfl
      intro π' _
      exact hTermEq π π'
    calc
      (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
        Real.exp (mu ^ 2 *
          (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℕ) : ℝ)))
          = ∑ π : Equiv.Perm (Fin m),
              ∑ π' : Equiv.Perm (Fin m), F (π' * π⁻¹) := hstep1
      _ = ∑ π : Equiv.Perm (Fin m), ∑ ρ : Equiv.Perm (Fin m), F ρ := by
        apply Finset.sum_congr rfl
        intro π _
        exact hInner π
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
            (∑ ρ : Equiv.Perm (Fin m), F ρ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCardPerm : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) =
      (Nat.factorial m : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
  have hfactor_ne : (Nat.factorial m : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero m
  have hLHS :
      (1 / ((Nat.factorial m : ℝ) ^ 2)) *
        (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          Real.exp (mu ^ 2 *
            (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℕ) : ℝ))) =
        (1 / (Nat.factorial m : ℝ)) * (∑ ρ : Equiv.Perm (Fin m), F ρ) := by
    rw [hDouble, hCardPerm]
    field_simp [hfactor_ne]
  have hFiberEmpty : ∀ S : Finset (Fin m), S ∉ K → fiber S = ∅ := by
    intro S hSK
    ext ρ
    simp
    intro hρ
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    apply hSK
    rw [show S ∈ K ↔ S ⊆ Finset.univ ∧ S.card = k from Finset.mem_powersetCard]
    refine ⟨by simp, ?_⟩
    rw [← hρ]
    exact hPreCard ρ
  have hPartCards : Nat.choose m k * (fiber L).card = Nat.factorial m := by
    have hsumCards : (∑ S : Finset (Fin m), (fiber S).card) =
        Fintype.card (Equiv.Perm (Fin m)) := by
      have h := Finset.sum_fiberwise
        (Finset.univ : Finset (Equiv.Perm (Fin m))) pre
        (fun _ : Equiv.Perm (Fin m) => (1 : ℕ))
      simpa [fiber] using h
    have hsumK : (∑ S ∈ K, (fiber S).card) =
        Fintype.card (Equiv.Perm (Fin m)) := by
      calc
        (∑ S ∈ K, (fiber S).card)
            = ∑ S : Finset (Fin m), (fiber S).card := by
              apply Finset.sum_subset (s₁ := K) (s₂ := Finset.univ)
              · intro S hS
                simp
              · intro S _ hSK
                simp [hFiberEmpty S hSK]
        _ = Fintype.card (Equiv.Perm (Fin m)) := hsumCards
    calc
      Nat.choose m k * (fiber L).card
          = K.card * (fiber L).card := by rw [hKcard]
      _ = (∑ S ∈ K, (fiber L).card) := by
            rw [Finset.sum_const]
            simp [nsmul_eq_mul]
      _ = (∑ S ∈ K, (fiber S).card) := by
            apply (Finset.sum_congr rfl ?_).symm
            intro S hS
            have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
            exact hFiberConst S hScard
      _ = Fintype.card (Equiv.Perm (Fin m)) := hsumK
      _ = Nat.factorial m := by
            rw [Fintype.card_perm, Fintype.card_fin]
  have hGOnFiber : ∀ (S : Finset (Fin m)) (ρ : Equiv.Perm (Fin m)),
      ρ ∈ fiber S → F ρ = expfun ((S ∩ L).card) := by
    intro S ρ hρ
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
    dsimp [F, g]
    have hj : ∀ j : Fin m, (ρ j ∈ L) ↔ (j ∈ S) := by
      intro j
      have := Finset.ext_iff.mp hρ j
      simpa [pre] using this
    have hf : L.filter (fun j : Fin m => ρ j ∈ L) = S ∩ L := by
      ext j
      simp [hj, and_comm]
    rw [hf]
  have hSumRev :
      (∑ ρ : Equiv.Perm (Fin m), F ρ) =
        ((fiber L).card : ℝ) * (∑ S ∈ K, expfun ((S ∩ L).card)) := by
    calc
      (∑ ρ : Equiv.Perm (Fin m), F ρ)
          = ∑ S : Finset (Fin m), ∑ ρ ∈ fiber S, F ρ := by
            simpa [fiber] using
              (Finset.sum_fiberwise
                (Finset.univ : Finset (Equiv.Perm (Fin m))) pre F).symm
      _ = ∑ S ∈ K, ∑ ρ ∈ fiber S, F ρ := by
            exact (Finset.sum_subset (s₁ := K) (s₂ := Finset.univ)
              (by intro S hS; simp)
              (by intro S _ hSK; simp [hFiberEmpty S hSK])).symm
      _ = ∑ S ∈ K, ((fiber L).card : ℝ) * expfun ((S ∩ L).card) := by
            apply Finset.sum_congr rfl
            intro S hS
            have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
            calc
              ∑ ρ ∈ fiber S, F ρ
                  = ∑ ρ ∈ fiber S, expfun ((S ∩ L).card) := by
                    apply Finset.sum_congr rfl
                    intro ρ hρ
                    exact hGOnFiber S ρ hρ
              _ = ((fiber S).card : ℝ) * expfun ((S ∩ L).card) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ = ((fiber L).card : ℝ) * expfun ((S ∩ L).card) := by
                    rw [hFiberConst S hScard]
      _ = ((fiber L).card : ℝ) * (∑ S ∈ K, expfun ((S ∩ L).card)) := by
            rw [Finset.mul_sum]
  have hchoose_pos : 0 < Nat.choose m k := Nat.choose_pos hkm
  have hchoose_ne : (Nat.choose m k : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt hchoose_pos)
  have hpartR : (Nat.choose m k : ℝ) * ((fiber L).card : ℝ) =
      (Nat.factorial m : ℝ) := by
    exact_mod_cast hPartCards
  have hcoef : ((fiber L).card : ℝ) / (Nat.factorial m : ℝ) =
      1 / (Nat.choose m k : ℝ) := by
    field_simp [hfactor_ne, hchoose_ne]
    simpa [mul_comm] using hpartR
  calc
    (1 / ((Nat.factorial m : ℝ) ^ 2)) *
        (∑ π : Equiv.Perm (Fin m), ∑ π' : Equiv.Perm (Fin m),
          Real.exp (mu ^ 2 *
            (((cliqueEdges m k π ∩ cliqueEdges m k π').ncard : ℕ) : ℝ)))
        = (1 / (Nat.factorial m : ℝ)) * (∑ ρ : Equiv.Perm (Fin m), F ρ) := hLHS
    _ = (1 / (Nat.factorial m : ℝ)) *
          (((fiber L).card : ℝ) * (∑ S ∈ K, expfun ((S ∩ L).card))) := by
        rw [hSumRev]
    _ = (((fiber L).card : ℝ) / (Nat.factorial m : ℝ)) *
          (∑ S ∈ K, expfun ((S ∩ L).card)) := by
        ring
    _ = (1 / (Nat.choose m k : ℝ)) *
          (∑ S ∈ K, expfun ((S ∩ L).card)) := by
        rw [hcoef]
    _ = (1 / (Nat.choose m k : ℝ)) *
          (∑ h ∈ Finset.range (k + 1),
            ((Nat.choose k h * Nat.choose (m - k) (k - h) : ℕ) : ℝ) * expfun h) := by
        rw [hGroup]
    _ = ∑ h ∈ Finset.range (k + 1),
          (((Nat.choose k h : ℝ) * (Nat.choose (m - k) (k - h) : ℝ)) /
            (Nat.choose m k : ℝ)) * expfun h := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h _
        rw [Nat.cast_mul]
        ring
    _ = ∑ h ∈ Finset.Icc (max 0 (2 * k - m)) k,
          (((Nat.choose k h : ℝ) * (Nat.choose (m - k) (k - h) : ℝ)) /
            (Nat.choose m k : ℝ)) * expfun h := by
        apply (Finset.sum_subset
          (s₁ := Finset.Icc (max 0 (2 * k - m)) k)
          (s₂ := Finset.range (k + 1)) ?_ ?_).symm
        · intro h hh
          rw [Finset.mem_Icc] at hh
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le hh.2
        · intro h hrange hnotIcc
          rw [Finset.mem_range] at hrange
          have hhk : h ≤ k := Nat.lt_succ_iff.mp hrange
          have hnotge : ¬ max 0 (2 * k - m) ≤ h := by
            intro hge
            exact hnotIcc (Finset.mem_Icc.mpr ⟨hge, hhk⟩)
          have hltmax : h < max 0 (2 * k - m) := Nat.lt_of_not_ge hnotge
          have hlt : h < 2 * k - m := by
            omega
          have hgt : m - k < k - h := by
            omega
          have hchoosezero : Nat.choose (m - k) (k - h) = 0 :=
            Nat.choose_eq_zero_of_lt hgt
          simp [hchoosezero]
  /- @proof-region region.target-node.session.513ff6880275ad1b end -/

end Statlib.Imported

