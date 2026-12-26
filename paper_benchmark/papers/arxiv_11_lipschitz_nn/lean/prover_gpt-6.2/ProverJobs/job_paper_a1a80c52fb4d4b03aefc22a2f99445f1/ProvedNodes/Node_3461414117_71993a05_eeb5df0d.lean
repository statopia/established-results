import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2778806945_db5bced0_c9a46a2b

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem scanner_coordinate_wiring_71993a05 : (∀ (d q : ℕ) (hd : 0 < d) (hq : 0 < q)
        (e : Fin d → Fin q) (he : Function.Injective e),
      ∃ (A : VectorReLUNet d q 0) (Z : VectorReLUNet q d 0),
        A.width ≤ q ∧ Z.width ≤ q ∧
        A.layerSSNP (0 : Fin 1) ≤ 1 ∧ Z.layerSSNP (0 : Fin 1) ≤ 1 ∧
        (∀ (x : Fin d → ℝ) (i : Fin d), A.eval x (e i) = x i) ∧
        (∀ (x : Fin d → ℝ) (j : Fin q), j ∉ Set.range e → A.eval x j = 0) ∧
        (∀ (y : Fin q → ℝ) (i : Fin d), Z.eval y i = y (e i))) ∧
    (∀ (t s : ℕ) (ht : 0 < t) (hs : 0 < s)
        (e : Fin t → Fin s) (he : Function.Injective e)
        (N : VectorReLUNet t t 2) (hN : ∃ x y : Fin t → ℝ, N.eval x ≠ N.eval y)
        (c : ℝ) (hc : 1 ≤ c) (hprod : N.ssnp ≤ c ^ (2 : ℕ)),
      ∃ F : VectorReLUNet s s 2,
        F.width ≤ N.width + (s - t) ∧
        F.layerSSNP (0 : Fin 3) ≤ c ∧
        F.layerSSNP (1 : Fin 3) ≤ 1 ∧
        F.layerSSNP (2 : Fin 3) ≤ c ∧
        (∀ x : Fin s → ℝ, (∀ j : Fin s, j ∉ Set.range e → 0 ≤ x j) →
          (∀ i : Fin t, F.eval x (e i) = N.eval (fun k : Fin t => x (e k)) i) ∧
          (∀ j : Fin s, j ∉ Set.range e → F.eval x j = x j))) := by
  /- @proof-region region.target-node.session.f436ef220775e6e3 begin -/
  classical
  have sum_match {α β : Type} [Fintype β] (R : α → β → Prop)
      (hr : ∀ i j k, R i j → R i k → j = k) (v : β → ℝ)
      (i : α) (j : β) (h : R i j) :
      (∑ k : β, (if R i k then (1 : ℝ) else 0) * v k) = v j := by
    rw [Finset.sum_eq_single j]
    · simp [h]
    · intro k _ hk
      have hn : ¬ R i k := fun h' => hk (hr i k j h' h)
      simp [hn]
    · simp
  have match_norm {α β : Type} [Fintype α] [Fintype β] (R : α → β → Prop)
      (hr : ∀ i j k, R i j → R i k → j = k)
      (hc : ∀ i l j, R i j → R l j → i = l) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (fun i j => if R i j then (1 : ℝ) else 0 : Matrix α β ℝ))‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let M : Matrix α β ℝ := fun i j => if R i j then 1 else 0
    change (∑ i : α, ‖((Matrix.toEuclideanLin M) v).ofLp i‖ ^ 2) ≤ _
    rw [Matrix.ofLp_toEuclideanLin_apply]
    have hrow (i : α) : ‖(M.mulVec v.ofLp) i‖ ^ 2 =
        ∑ j : β, if R i j then ‖v.ofLp j‖ ^ 2 else 0 := by
      by_cases h : ∃ j, R i j
      · obtain ⟨j, hj⟩ := h
        change ‖(∑ k : β, (if R i k then (1 : ℝ) else 0) * v.ofLp k)‖ ^ 2 = _
        rw [sum_match R hr v.ofLp i j hj, Finset.sum_eq_single j]
        · simp [hj]
        · intro k _ hk
          have hn : ¬ R i k := fun h' => hk (hr i k j h' hj)
          simp [hn]
        · simp
      · have hn (j : β) : ¬ R i j := fun hj => h ⟨j, hj⟩
        change ‖(∑ k : β, (if R i k then (1 : ℝ) else 0) * v.ofLp k)‖ ^ 2 = _
        simp [hn]
    simp only [hrow]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro j _
    by_cases h : ∃ i, R i j
    · obtain ⟨i, hi⟩ := h
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro l _ hl
        have hn : ¬ R l j := fun h' => hl (hc l i j h' hi)
        simp [hn]
      · simp
    · have hn (i : α) : ¬ R i j := fun hi => h ⟨i, hi⟩
      simpa [hn] using (sq_nonneg ‖v.ofLp j‖)
  have match_layer {d q L : ℕ} (P : VectorReLUNet d q L) (k : Fin (L + 1))
      (R : Fin (P.p (k.val + 1)) → Fin (P.p k.val) → Prop)
      (hw : ∀ i j, P.weight k i j = if R i j then 1 else 0)
      (hr : ∀ i j l, R i j → R i l → j = l)
      (hc : ∀ i l j, R i j → R l j → i = l) : P.layerSSNP k ≤ 1 := by
    apply Real.sSup_le _ zero_le_one
    rintro a ⟨I, J, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split
    · exact zero_le_one
    · let R' : {i // i ∈ I} → {j // j ∈ J} → Prop := fun i j => R i.val j.val
      have hm : (P.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val) = (fun i j => if R' i j then 1 else 0) := by
        funext i j
        exact hw i.val j.val
      rw [hm]
      exact match_norm R' (fun i j l h h' => Subtype.ext (hr i.val j.val l.val h h'))
        (fun i l j h h' => Subtype.ext (hc i.val l.val j.val h h'))
  have atomic (d q : ℕ) (hd : 0 < d) (hq : 0 < q) (R : Fin q → Fin d → Prop) :
      ∃ P : VectorReLUNet d q 0,
        P.width ≤ max d q ∧
        (∀ x i, P.eval x i = ∑ j, (if R i j then (1 : ℝ) else 0) * x j) ∧
        ((∀ i j l, R i j → R i l → j = l) →
          (∀ i l j, R i j → R l j → i = l) → P.layerSSNP 0 ≤ 1) := by
    let p := fun k : ℕ => if k = 0 then d else q
    let P : VectorReLUNet d q 0 := {
      p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by intro k; dsimp [p]; split <;> assumption
      weight := fun k i j => if R (Fin.cast (by simp [p]) i)
        (Fin.cast (by have h := Fin.fin_one_eq_zero k; subst k; rfl) j) then 1 else 0
      bias := fun _ _ => 0 }
    refine ⟨P, Finset.sup_le ?_, ?_, ?_⟩
    · intro k _
      change p k.val ≤ max d q
      by_cases h : k.val = 0 <;> simp [p, h]
    · intro x i
      change (∑ j : Fin d, (if R i j then (1 : ℝ) else 0) * x j) + 0 = _
      simp
    · intro hr hc
      exact match_layer P 0 R (fun _ _ => rfl) hr hc
  constructor
  · intro d q hd hq e he
    obtain ⟨A, hAw, hAe, hAn⟩ := atomic d q hd hq (fun i j => e j = i)
    obtain ⟨Z, hZw, hZe, hZn⟩ := atomic q d hq hd (fun i j => e i = j)
    have hdq : d ≤ q := by simpa using Fintype.card_le_of_injective e he
    have ha (i : Fin q) (j l : Fin d) (h : e j = i) (h' : e l = i) : j = l :=
      he (h.trans h'.symm)
    have hz (i : Fin d) (j l : Fin q) (h : e i = j) (h' : e i = l) : j = l :=
      h.symm.trans h'
    refine ⟨A, Z, hAw.trans (max_le hdq le_rfl), hZw.trans (max_le le_rfl hdq),
      hAn ha (fun _ _ _ h h' => h.symm.trans h'),
      hZn hz (fun _ _ _ h h' => he (h.trans h'.symm)), ?_, ?_, ?_⟩
    · intro x i
      rw [hAe]
      exact sum_match (fun i j => e j = i) ha x (e i) i rfl
    · intro x j hj
      rw [hAe]
      have hn (i : Fin d) : e i ≠ j := fun hh => hj ⟨i, hh⟩
      simp [hn]
    · intro y i
      rw [hZe]
      exact sum_match (fun i j => e i = j) hz y i (e i) rfl
  · intro t s ht hs e he N hN c hc hprod
    have bounded (k : Fin 3) :
        BddAbove {a : ℝ | ∃ (I : Finset (Fin (N.p (k.val + 1))))
          (J : Finset (Fin (N.p k.val))), N.admissible (k.val + 1) I ∧
          N.admissible k.val J ∧ a = N.submatrixNorm k I J} := by
      let f : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) → ℝ :=
        fun IJ => N.submatrixNorm k IJ.1 IJ.2
      apply (Set.finite_range f).bddAbove.mono
      rintro a ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have select (k : ℕ) (i : Fin (N.p k)) :
        ∃ I, i ∈ I ∧ N.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, Finset.mem_univ _, rfl⟩
      | succ k =>
        by_cases hk : k < 2
        · refine ⟨{i}, by simp, ?_⟩
          simp only [VectorReLUNet.admissible, dif_pos hk, Finset.mem_singleton]
          rintro a b rfl rfl hab
          exact (hab rfl).elim
        · exact ⟨Finset.univ, Finset.mem_univ _, by simp [VectorReLUNet.admissible, hk]⟩
    have wz (k : Fin 3) (hk : N.layerSSNP k ≤ 0) : N.weight k = 0 := by
      funext i j
      obtain ⟨I, hi, hI⟩ := select (k.val + 1) i
      obtain ⟨J, hj, hJ⟩ := select k.val j
      have hnorm : N.submatrixNorm k I J ≤ 0 := (le_csSup (bounded k)
        ⟨I, J, hI, hJ, rfl⟩).trans hk
      have hne : ¬ (I = ∅ ∨ J = ∅) := by
        rintro (rfl | rfl) <;> simp_all
      let M := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
        (fun j : {j // j ∈ J} => j.val)
      have hb : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ≤ 0 := by
        simpa only [VectorReLUNet.submatrixNorm, if_neg hne] using hnorm
      have hzero : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M) = 0 :=
        norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
      have hlin : Matrix.toEuclideanLin M = 0 := by
        ext v i
        exact congrArg (fun f => (f v).ofLp i) hzero
      have hmat : M = 0 := Matrix.toEuclideanLin.injective (by simpa using hlin)
      exact congrFun (congrFun hmat ⟨i, hi⟩) ⟨j, hj⟩
    have wnonzero (k : Fin 3) : N.weight k ≠ 0 := by
      intro hk
      obtain ⟨x, y, hxy⟩ := hN
      have aff (l : Fin 3) (hl : l = k) (z w : Fin (N.p l.val) → ℝ) :
          N.affine l z = N.affine l w := by
        funext i
        have hz : N.weight l = 0 := hl ▸ hk
        simp [VectorReLUNet.affine, hz]
      have hh (m : ℕ) (hm : m ≤ 2) (hkm : k.val < m) :
          N.hiddenEval x m hm = N.hiddenEval y m hm := by
        induction m with
        | zero => omega
        | succ m ih =>
          have hm' : m ≤ 2 := by omega
          let l : Fin 3 := ⟨m, by omega⟩
          have hsuc (z : Fin t → ℝ) : N.hiddenEval z (m+1) hm =
              fun i => max (N.affine l (N.hiddenEval z m hm') i) 0 := rfl
          rw [hsuc, hsuc]
          by_cases hlt : k.val < m
          · rw [ih hm' hlt]
          · have heq : l = k := Fin.ext (by dsimp [l]; omega)
            rw [aff l heq (N.hiddenEval x m hm') (N.hiddenEval y m hm')]
      apply hxy
      unfold VectorReLUNet.eval
      by_cases h : k.val < 2
      · rw [hh 2 le_rfl h]
      · have heq : (⟨2, Nat.lt_succ_self 2⟩ : Fin 3) = k := Fin.ext (by simp; omega)
        rw [aff _ heq (N.hiddenEval x 2 le_rfl) (N.hiddenEval y 2 le_rfl)]
    have hpos : 0 < N.ssnp := by
      unfold VectorReLUNet.ssnp
      apply Finset.prod_pos
      intro k _
      exact lt_of_not_ge (fun hk => wnonzero k (wz k hk))
    have hcpos : 0 < c := by linarith
    obtain ⟨B, hBp, hBe, hBnorm⟩ :=
      split_representation_operations_8de858a7.2.2.1 t t 2 N (by decide) hpos c hcpos
    have hBw : B.width = N.width := by
      unfold VectorReLUNet.width
      simp only [hBp]
    have hB0 : B.layerSSNP 0 ≤ c := by simpa using le_of_eq (hBnorm 0)
    have hB1 : B.layerSSNP 1 ≤ 1 := by simpa using le_of_eq (hBnorm 1)
    have hB2 : B.layerSSNP 2 ≤ c := by
      rw [hBnorm]
      change N.ssnp / c ≤ c
      exact (div_le_iff₀ hcpos).mpr (by simpa [pow_two] using hprod)
    have hts : t ≤ s := by simpa using Fintype.card_le_of_injective e he
    by_cases hEq : t = s
    · have hbij : Function.Bijective e := (Fintype.bijective_iff_injective_and_card e).2
        ⟨he, by simpa using hEq⟩
      let eta : Fin t ≃ Fin s := Equiv.ofBijective e hbij
      obtain ⟨F, hFw, hFn, hFe⟩ := depth_two_endpoint_coordinate_equiv_db5bced0 t s eta B
      refine ⟨F, hFw.trans (by rw [hBw]; omega), (hFn 0).trans hB0,
        (hFn 1).trans hB1, (hFn 2).trans hB2, ?_⟩
      intro x _
      constructor
      · intro i
        simpa only [hBe] using hFe x i
      · intro j hj
        exact (hj (hbij.surjective j)).elim
    let u := s - t
    have hu : 0 < u := by dsimp [u]; omega
    let C : VectorReLUNet u u 2 := {
      p := fun _ => u
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun _ => hu
      weight := fun _ i j => if i = j then 1 else 0
      bias := fun _ _ => 0 }
    have hCw : C.width ≤ u := Finset.sup_le (fun _ _ => le_rfl)
    have hCn (k : Fin 3) : C.layerSSNP k ≤ 1 :=
      match_layer C k (fun i j : Fin u => i = j) (by intro i j; by_cases h : i = j <;> simp [C, h])
        (fun _ _ _ h h' => h.symm.trans h') (fun _ _ _ h h' => h.trans h'.symm)
    have hCa (k : Fin 3) (z : Fin u → ℝ) : C.affine k z = z := by
      funext i
      change (∑ j : Fin u, (if i = j then (1 : ℝ) else 0) * z j) + 0 = z i
      rw [add_zero]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Ne.symm hji]
      · simp
    have hCe (x : Fin u → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin u) : C.eval x i = x i := by
      unfold VectorReLUNet.eval
      rw [hCa]
      simp [VectorReLUNet.hiddenEval, hCa, max_eq_left (hx i)]
    let a : Fin 2 → ℕ := Fin.cases t (fun _ : Fin 1 => u)
    let lanes : (j : Fin 2) → VectorReLUNet (a j) (a j) 2 :=
      Fin.cases (motive := fun j => VectorReLUNet (a j) (a j) 2) B (fun _ => C)
    obtain ⟨P, hPe, hPw, hPn⟩ := split_representation_operations_8de858a7.2.1
      2 2 (by decide) a a lanes
    have hpw : P.width ≤ N.width + u := by
      apply hPw.trans
      rw [Fin.sum_univ_two]
      change B.width + C.width ≤ N.width + u
      exact Nat.add_le_add hBw.le hCw
    have hpn (k : Fin 3) (b : ℝ) (hb : 1 ≤ b) (hB : B.layerSSNP k ≤ b) :
        P.layerSSNP k ≤ b := by
      apply (hPn k).trans
      apply Finset.sup'_le
      intro j _
      fin_cases j
      · exact hB
      · exact (hCn k).trans hb
    let R := Set.range e
    let E : Fin t ≃ R := Equiv.ofInjective e he
    have cardC : Fintype.card (↥(Rᶜ)) = u := by
      have hcard := Fintype.card_congr (Equiv.Set.sumCompl R)
      rw [Fintype.card_sum, ← Fintype.card_congr E, Fintype.card_fin, Fintype.card_fin] at hcard
      dsimp [u]
      omega
    let G : Fin u ≃ ↥(Rᶜ) := (Fintype.equivFinOfCardEq cardC).symm
    let pack : Fin t ⊕ Fin u → (j : Fin 2) × Fin (a j) := fun z =>
      match z with
      | Sum.inl i => ⟨0, i⟩
      | Sum.inr i => ⟨1, i⟩
    let unpack : (j : Fin 2) → Fin (a j) → Fin t ⊕ Fin u :=
      Fin.cases (motive := fun j => Fin (a j) → Fin t ⊕ Fin u) Sum.inl (fun _ => Sum.inr)
    let U : ((j : Fin 2) × Fin (a j)) ≃ Fin t ⊕ Fin u := {
      toFun := fun z => unpack z.1 z.2
      invFun := pack
      left_inv := by rintro ⟨j, i⟩; fin_cases j <;> rfl
      right_inv := by intro z; cases z <;> rfl }
    let eta : Fin (∑ j, a j) ≃ Fin s := (finSigmaFinEquiv (n := a)).symm.trans
      (U.trans ((Equiv.sumCongr E G).trans (Equiv.Set.sumCompl R)))
    have eta0 (i : Fin t) : eta (finSigmaFinEquiv (n := a) ⟨0, i⟩) = e i := by
      unfold eta
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact Equiv.Set.sumCompl_apply_inl R (E i)
    have eta1 (i : Fin u) : eta (finSigmaFinEquiv (n := a) ⟨1, i⟩) = (G i).val := by
      unfold eta
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact Equiv.Set.sumCompl_apply_inr R (G i)
    obtain ⟨F, hFw, hFn, hFe⟩ := depth_two_endpoint_coordinate_equiv_db5bced0 _ s eta P
    refine ⟨F, hFw.trans hpw, (hFn 0).trans (hpn 0 c hc hB0),
      (hFn 1).trans (hpn 1 1 le_rfl hB1), (hFn 2).trans (hpn 2 c hc hB2), ?_⟩
    intro x hx
    let x' : Fin (∑ j, a j) → ℝ := fun j => x (eta j)
    constructor
    · intro i
      calc
        F.eval x (e i) = P.eval x' (finSigmaFinEquiv (n := a) ⟨0, i⟩) := by
          simpa only [eta0] using hFe x (finSigmaFinEquiv (n := a) ⟨0, i⟩)
        _ = B.eval (fun k : Fin t => x (e k)) i := by
          have hh := hPe x' 0 i
          change P.eval x' (finSigmaFinEquiv (n := a) ⟨0,i⟩) =
            B.eval (fun k : Fin t => x (eta (finSigmaFinEquiv (n := a) ⟨0,k⟩))) i at hh
          simpa only [eta0] using hh
        _ = _ := by rw [hBe]
    · intro j hj
      obtain ⟨i, hi⟩ := G.surjective ⟨j, hj⟩
      have hj' : (G i).val = j := congrArg Subtype.val hi
      calc
        F.eval x j = P.eval x' (finSigmaFinEquiv (n := a) ⟨1, i⟩) := by
          simpa only [eta1, hj'] using hFe x (finSigmaFinEquiv (n := a) ⟨1, i⟩)
        _ = C.eval (fun k : Fin u => x (G k).val) i := by
          have hh := hPe x' 1 i
          change P.eval x' (finSigmaFinEquiv (n := a) ⟨1,i⟩) =
            C.eval (fun k : Fin u => x (eta (finSigmaFinEquiv (n := a) ⟨1,k⟩))) i at hh
          simpa only [eta1] using hh
        _ = x j := by rw [hCe _ (fun k => hx _ (G k).property), hj']
  /- @proof-region region.target-node.session.f436ef220775e6e3 end -/

end

end Statlib.Imported
