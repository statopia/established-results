import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_778280360_ec9a3221_a71a2ee1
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
theorem vector_accumulator_network_operations_63615159 : (∀ (n q D : ℕ), 0 < n → 0 < q →
      ∀ N : VectorReLUNet n q D, 0 ≤ N.ssnp) ∧
    (∀ (n m q D E W : ℕ), 0 < n → 0 < m → 0 < q →
      ∀ (N : VectorReLUNet n m D) (P : VectorReLUNet m q E),
        N.width ≤ W → P.width ≤ W →
          ∃ R : VectorReLUNet n q (D + E),
            R.width ≤ W ∧ R.eval = P.eval ∘ N.eval ∧ R.ssnp ≤ P.ssnp * N.ssnp) ∧
    (∀ (n D W : ℕ) (N : VectorReLUNet n 1 D) (b : ℝ),
      N.width ≤ W → (∀ x : UnitCube n, b ≤ N.eval (fun j => (x j : ℝ)) 0) →
        ∀ t : ℕ, ∃ R : VectorReLUNet n 1 (D + t),
          R.width ≤ W ∧ R.ssnp ≤ N.ssnp ∧
            ∀ x : UnitCube n,
              R.eval (fun j => (x j : ℝ)) 0 = N.eval (fun j => (x j : ℝ)) 0) ∧
    (∀ (d : ℕ), 0 < d → ∀ b : ℝ,
      ∃ (I : VectorReLUNet d (d + 1) 0) (O : VectorReLUNet (d + 1) 1 0),
        I.width ≤ d + 1 ∧ O.width ≤ d + 1 ∧ I.ssnp ≤ 1 ∧ O.ssnp ≤ 1 ∧
          (∀ x : Fin d → ℝ, I.eval x = Fin.cons b x) ∧
          (∀ y : Fin (d + 1) → ℝ, O.eval y 0 = y 0 - b)) := by
  /- @proof-region region.target-node.session.32c9815400e8ddaa begin -/
  classical
  have hset (n q D : ℕ) (N : VectorReLUNet n q D) (k : Fin (D + 1)) :
      BddAbove {a : ℝ | ∃ I J, N.admissible (k.val + 1) I ∧
        N.admissible k.val J ∧ a = N.submatrixNorm k I J} := by
    let f : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) → ℝ :=
      fun ij => N.submatrixNorm k ij.1 ij.2
    obtain ⟨u, hu⟩ := (Set.finite_range f).bddAbove
    refine ⟨u, ?_⟩
    rintro a ⟨I, J, _, _, rfl⟩
    exact hu (show N.submatrixNorm k I J ∈ Set.range f from ⟨(I, J), rfl⟩)
  have had (n q D : ℕ) (N : VectorReLUNet n q D) (k : ℕ) :
      ∃ I, N.admissible k I := by
    cases k with
    | zero => exact ⟨Finset.univ, rfl⟩
    | succ k =>
      by_cases hk : k < D
      · exact ⟨∅, by simp [VectorReLUNet.admissible, hk]⟩
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk]⟩
  have hnorm (n q D : ℕ) (N : VectorReLUNet n q D) (k : Fin (D + 1))
      (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
      0 ≤ N.submatrixNorm k I J := by
    unfold VectorReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hlower (n q D : ℕ) (N : VectorReLUNet n q D) (k : Fin (D + 1))
      (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val)))
      (hi : N.admissible (k.val + 1) I) (hj : N.admissible k.val J) :
      N.submatrixNorm k I J ≤ N.layerSSNP k :=
    le_csSup (hset n q D N k) ⟨I, J, hi, hj, rfl⟩
  have hupper (n q D : ℕ) (N : VectorReLUNet n q D) (k : Fin (D + 1)) (u : ℝ)
      (h : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J →
        N.submatrixNorm k I J ≤ u) : N.layerSSNP k ≤ u := by
    obtain ⟨I, hI⟩ := had n q D N (k.val + 1)
    obtain ⟨J, hJ⟩ := had n q D N k.val
    unfold VectorReLUNet.layerSSNP
    refine csSup_le ⟨N.submatrixNorm k I J, I, J, hI, hJ, rfl⟩ ?_
    rintro a ⟨I', J', hI', hJ', rfl⟩
    exact h I' J' hI' hJ'
  have hlayer (n q D : ℕ) (N : VectorReLUNet n q D) (k : Fin (D + 1)) :
      0 ≤ N.layerSSNP k := by
    obtain ⟨I, hi⟩ := had n q D N (k.val + 1)
    obtain ⟨J, hj⟩ := had n q D N k.val
    exact (hnorm n q D N k I J).trans (hlower n q D N k I J hi hj)
  have hpartial (α β : Type) [Fintype α] [Fintype β] (r : α → β → Prop)
      (hr : ∀ i j k, r i j → r i k → j = k)
      (hc : ∀ i k j, r i j → r k j → i = k) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (fun i j => if r i j then (1 : ℝ) else 0 : Matrix α β ℝ))‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [one_mul]
    let M : Matrix α β ℝ := fun i j => if r i j then 1 else 0
    change ‖Matrix.toEuclideanLin M x‖ ≤ ‖x‖
    have hrow (i : α) : ‖(Matrix.toEuclideanLin M x).ofLp i‖ ^ 2 =
        ∑ j : β, if r i j then ‖x.ofLp j‖ ^ 2 else 0 := by
      rw [Matrix.toEuclideanLin_apply]
      change ‖∑ j : β, (if r i j then (1 : ℝ) else 0) * x.ofLp j‖ ^ 2 = _
      by_cases h : ∃ j, r i j
      · obtain ⟨j, hj⟩ := h
        have hne (k : β) (hk : k ≠ j) : ¬ r i k := fun hh => hk (hr i k j hh hj)
        rw [Finset.sum_eq_single j (fun k _ hk => by simp [hne k hk]) (by simp),
          Finset.sum_eq_single j (fun k _ hk => by simp [hne k hk]) (by simp)]
        simp [hj]
      · have hh (j : β) : ¬ r i j := fun hj => h ⟨j, hj⟩
        simp [hh]
    have hcol (j : β) : (∑ i : α, if r i j then ‖x.ofLp j‖ ^ 2 else 0) ≤ ‖x.ofLp j‖ ^ 2 := by
      by_cases h : ∃ i, r i j
      · obtain ⟨i, hi⟩ := h
        have hne (k : α) (hk : k ≠ i) : ¬ r k j := fun hh => hk (hc k i j hh hi)
        rw [Finset.sum_eq_single i (fun k _ hk => by simp [hne k hk]) (by simp)]
        simp [hi]
      · have hh (i : α) : ¬ r i j := fun hi => h ⟨i, hi⟩
        simp only [hh, if_false, Finset.sum_const_zero]
        positivity
    have hsq : ‖Matrix.toEuclideanLin M x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [hrow]
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum (fun j _ => hcol j)
    nlinarith [norm_nonneg (Matrix.toEuclideanLin M x), norm_nonneg x]
  have hpartialLayer (n q D : ℕ) (N : VectorReLUNet n q D) (k : Fin (D + 1))
      (r : Fin (N.p (k.val + 1)) → Fin (N.p k.val) → Prop)
      (hr : ∀ i j l, r i j → r i l → j = l) (hc : ∀ i l j, r i j → r l j → i = l)
      (hw : ∀ i j, N.weight k i j = if r i j then 1 else 0) : N.layerSSNP k ≤ 1 := by
    apply hupper n q D N k
    intro I J _ _
    unfold VectorReLUNet.submatrixNorm
    split
    · norm_num
    · have he : (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val) =
          (fun i j => if r i.val j.val then (1 : ℝ) else 0) := by
        funext i j
        exact hw i.val j.val
      rw [he]
      apply hpartial {i : Fin (N.p (k.val + 1)) // i ∈ I} {j : Fin (N.p k.val) // j ∈ J}
        (fun i j => r i.val j.val)
      · intro i j l hj hl
        exact Subtype.ext (hr i.val j.val l.val hj hl)
      · intro i l j hi hl
        exact Subtype.ext (hc i.val l.val j.val hi hl)
  have hwidth (n q L : ℕ) (N : VectorReLUNet n q L) (W : ℕ) :
      N.width ≤ W ↔ ∀ k : Fin (L + 2), N.p k.val ≤ W := by
    constructor
    · intro h k
      exact (Finset.le_sup (f := fun i : Fin (L + 2) => N.p i.val)
        (Finset.mem_univ k)).trans h
    · intro h
      exact Finset.sup_le (fun k _ => h k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n q D _ _ N
    exact Finset.prod_nonneg (fun k _ => hlayer n q D N k)
  · intro n m q D E W hn hm hq N P hN hP
    obtain ⟨R, hw, he, hs⟩ := vector_relu_serial_composition_ec9a3221 n m q D E W
      hn hm hq N P hN hP
    exact ⟨R, hw, funext he, hs⟩
  · intro n D W N b hN hb t
    have hstep (L : ℕ) (M : VectorReLUNet n 1 L) (hM : M.width ≤ W)
        (hMb : ∀ x : UnitCube n, b ≤ M.eval (fun j => (x j : ℝ)) 0) :
        ∃ R : VectorReLUNet n 1 (L + 1), R.width ≤ W ∧ R.ssnp ≤ M.ssnp ∧
          ∀ x : UnitCube n, R.eval (fun j => (x j : ℝ)) 0 = M.eval (fun j => (x j : ℝ)) 0 := by
      let p : ℕ → ℕ := fun k => if k = L + 2 then 1 else M.p k
      have hp (k : ℕ) (hk : k ≤ L + 1) : p k = M.p k := by
        have hne : k ≠ L + 2 := by omega
        simp [p, hne]
      have hpout : p (L + 1) = 1 := (hp _ le_rfl).trans M.outputWidth
      have hpend : p (L + 2) = 1 := by simp [p]
      let R : VectorReLUNet n 1 (L + 1) :=
        { p := p
          inputWidth := (hp 0 (by omega)).trans M.inputWidth
          outputWidth := hpend
          positiveWidth := by
            intro k
            by_cases hk : k.val = L + 2
            · simp [p, hk]
            · have hlt : k.val < L + 2 := by have := k.isLt; omega
              have he := M.positiveWidth ⟨k.val, hlt⟩
              simpa [p, hk] using he
          weight := fun k i j =>
            if hk : k.val < L + 1 then
              M.weight ⟨k.val, hk⟩ (Fin.cast (hp _ (by omega)) i) (Fin.cast (hp _ (by omega)) j)
            else 1
          bias := fun k i =>
            if hk : k.val < L + 1 then
              M.bias ⟨k.val, hk⟩ (Fin.cast (hp _ (by omega)) i) - (if k.val = L then b else 0)
            else b }
      have hw (k : ℕ) (hk : k < L + 1) (i : Fin (p (k + 1))) (j : Fin (p k)) :
          R.weight ⟨k, by omega⟩ i j = M.weight ⟨k, hk⟩
            (Fin.cast (hp _ (by omega)) i) (Fin.cast (hp _ (by omega)) j) := by
        simp only [R, dif_pos hk]
      have hbias (k : ℕ) (hk : k < L + 1) (i : Fin (p (k + 1))) :
          R.bias ⟨k, by omega⟩ i = M.bias ⟨k, hk⟩
            (Fin.cast (hp _ (by omega)) i) - (if k = L then b else 0) := by
        simp only [R, dif_pos hk]
      refine ⟨R, ?_, ?_, ?_⟩
      · apply (hwidth n 1 (L + 1) R W).2
        intro k
        have hW := (hwidth n 1 L M W).1 hM
        by_cases hk : k.val = L + 2
        · have h := hW ⟨L + 1, by omega⟩
          change M.p (L + 1) ≤ W at h
          rw [M.outputWidth] at h
          change p k.val ≤ W
          rw [hk, hpend]
          exact h
        · have hlt : k.val < L + 2 := by have := k.isLt; omega
          change p k.val ≤ W
          rw [hp _ (by omega)]
          exact hW ⟨k.val, hlt⟩
      · let emb (a a' : ℕ) (h : a' = a) : Fin a' ↪ Fin a :=
          ⟨Fin.cast h, fun _ _ he => Fin.ext (congrArg (@Fin.val a) he)⟩
        have hmap (a a' : ℕ) (h : a' = a) (I : Finset (Fin a')) (i : Fin a') :
            Fin.cast h i ∈ I.map (emb a a' h) ↔ i ∈ I := by
          constructor
          · intro hi
            obtain ⟨j, hj, hji⟩ := Finset.mem_map.mp hi
            have he : j = i := Fin.ext (congrArg (@Fin.val a) hji)
            exact he ▸ hj
          · intro hi
            exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
        have hmapAll (a a' : ℕ) (h : a' = a) :
            (Finset.univ : Finset (Fin a')).map (emb a a' h) = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro i
          exact Finset.mem_map.mpr ⟨Fin.cast h.symm i, Finset.mem_univ _, Fin.ext rfl⟩
        let sn (a c : ℕ) (A : Matrix (Fin a) (Fin c) ℝ)
            (I : Finset (Fin a)) (J : Finset (Fin c)) : ℝ :=
          if I = ∅ ∨ J = ∅ then 0 else
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
              (A.submatrix (fun i : {i : Fin a // i ∈ I} => i.val)
                (fun j : {j : Fin c // j ∈ J} => j.val)))‖
        have hsn (a a' c c' : ℕ) (ha : a' = a) (hc : c' = c)
            (A : Matrix (Fin a) (Fin c) ℝ) (I : Finset (Fin a')) (J : Finset (Fin c')) :
            sn a' c' (fun i j => A (Fin.cast ha i) (Fin.cast hc j)) I J =
              sn a c A (I.map (emb a a' ha)) (J.map (emb c c' hc)) := by
          subst a'
          subst c'
          have hself (u : ℕ) (U : Finset (Fin u)) : U.map (emb u u rfl) = U := by
            ext i
            exact hmap u u rfl U i
          rw [hself, hself]
          simp only [Fin.cast_eq_self]
        have htrans (k : ℕ) (hk : k ≤ L) (I : Finset (Fin (p k)))
            (hi : R.admissible k I) : M.admissible k (I.map (emb _ _ (hp k (by omega)))) := by
          cases k with
          | zero =>
            change I = Finset.univ at hi
            change I.map (emb _ _ _) = Finset.univ
            rw [hi, hmapAll]
          | succ k =>
            have hlt : k < L := by omega
            simp only [VectorReLUNet.admissible, dif_pos hlt, dif_pos (show k < L + 1 by omega)] at hi ⊢
            intro i j hi' hj' hij hpair
            let e : p (k + 1) = M.p (k + 1) := hp _ (by omega)
            let i' : Fin (p (k + 1)) := Fin.cast e.symm i
            let j' : Fin (p (k + 1)) := Fin.cast e.symm j
            have ei : Fin.cast e i' = i := Fin.ext rfl
            have ej : Fin.cast e j' = j := Fin.ext rfl
            have hi'' : i' ∈ I := (hmap _ _ e I i').mp (ei.symm ▸ hi')
            have hj'' : j' ∈ I := (hmap _ _ e I j').mp (ej.symm ▸ hj')
            have hij' : i' ≠ j' := fun he => hij (ei.symm.trans ((congrArg (Fin.cast e) he).trans ej))
            apply hi i' j' hi'' hj'' hij'
            have hrow := congrArg Prod.fst hpair
            have hb' := congrArg Prod.snd hpair
            apply Prod.ext
            · funext l
              have hrow' := congrFun hrow (Fin.cast (hp k (by omega)) l)
              change M.weight ⟨k, by omega⟩ i (Fin.cast (hp k (by omega)) l) =
                -M.weight ⟨k, by omega⟩ j (Fin.cast (hp k (by omega)) l) at hrow'
              change R.weight ⟨k, by omega⟩ i' l = -R.weight ⟨k, by omega⟩ j' l
              simpa only [hw k (by omega), ei, ej] using hrow'
            · simp only [hbias k (by omega), show k ≠ L by omega, if_false, sub_zero, ei, ej]
              exact hb'
        have hle (k : Fin (L + 1)) : R.layerSSNP k.castSucc ≤ M.layerSSNP k := by
          apply hupper n 1 (L + 1) R k.castSucc
          intro I J hi hj
          by_cases hI : I = ∅
          · simpa only [VectorReLUNet.submatrixNorm, hI, true_or, if_true] using hlayer n 1 L M k
          have hk : k.val < L + 1 := k.isLt
          let ei : p (k.val + 1) = M.p (k.val + 1) := hp _ (by omega)
          let ej : p k.val = M.p k.val := hp _ (by omega)
          have hweight : R.weight k.castSucc = fun i j => M.weight k (Fin.cast ei i) (Fin.cast ej j) := by
            funext i j
            exact hw k.val hk i j
          have hnormEq : R.submatrixNorm k.castSucc I J =
              M.submatrixNorm k (I.map (emb _ _ ei)) (J.map (emb _ _ ej)) := by
            change sn _ _ (R.weight k.castSucc) I J = sn _ _ (M.weight k) _ _
            rw [hweight]
            exact hsn _ _ _ _ ei ej (M.weight k) I J
          rw [hnormEq]
          apply hlower n 1 L M k
          · by_cases hkl : k.val < L
            · exact htrans (k.val + 1) (by omega) I hi
            · have ke : k.val = L := by omega
              have hsingle (i j : Fin (p (k.val + 1))) : i = j := by
                have he : p (k.val + 1) = 1 := by rw [ke]; exact hpout
                apply Fin.ext
                exact congrArg (@Fin.val 1) (Subsingleton.elim (α := Fin 1) (Fin.cast he i) (Fin.cast he j))
              have hfull : I = Finset.univ := by
                have hex : ∃ i, i ∈ I := by
                  by_contra! hh
                  exact hI (Finset.eq_empty_iff_forall_notMem.mpr hh)
                obtain ⟨i, hi0⟩ := hex
                exact Finset.eq_univ_of_forall (fun j => hsingle i j ▸ hi0)
              simp only [VectorReLUNet.admissible, dif_neg hkl, hfull, hmapAll]
          · exact htrans k.val (by omega) J hj
        have hlast : R.layerSSNP (Fin.last (L + 1)) ≤ 1 := by
          apply hpartialLayer n 1 (L + 1) R (Fin.last (L + 1)) (fun _ _ => True)
          · intro i j k _ _
            apply Fin.ext
            exact congrArg (@Fin.val 1) (Subsingleton.elim (α := Fin 1) (Fin.cast hpout j) (Fin.cast hpout k))
          · intro i k j _ _
            apply Fin.ext
            exact congrArg (@Fin.val 1) (Subsingleton.elim (α := Fin 1) (Fin.cast hpend i) (Fin.cast hpend k))
          · intro i j
            simp only [if_true]
            change R.weight ⟨L + 1, by omega⟩ i j = 1
            simp [R]
        rw [VectorReLUNet.ssnp, Fin.prod_univ_castSucc]
        have hprod : (∏ k : Fin (L + 1), R.layerSSNP k.castSucc) ≤ M.ssnp :=
          Finset.prod_le_prod (fun k _ => hlayer n 1 (L + 1) R k.castSucc) (fun k _ => hle k)
        have hprod0 : 0 ≤ ∏ k : Fin (L + 1), R.layerSSNP k.castSucc :=
          Finset.prod_nonneg (fun k _ => hlayer n 1 (L + 1) R k.castSucc)
        exact ((mul_le_mul_of_nonneg_left hlast hprod0).trans_eq (mul_one _)).trans hprod
      · intro x
        let z : Fin n → ℝ := fun j => (x j : ℝ)
        have hsum (u v : ℕ) (e : u = v) (f : Fin v → ℝ) :
            (∑ j : Fin u, f (Fin.cast e j)) = ∑ j : Fin v, f j := by
          subst v
          simp only [Fin.cast_eq_self]
        have haf (k : ℕ) (hk : k < L + 1) (y : Fin (M.p k) → ℝ)
            (i : Fin (p (k + 1))) :
            R.affine ⟨k, by omega⟩ (fun j => y (Fin.cast (hp _ (by omega)) j)) i =
              M.affine ⟨k, hk⟩ y (Fin.cast (hp _ (by omega)) i) - (if k = L then b else 0) := by
          unfold VectorReLUNet.affine
          simp only [hw k hk, hbias k hk]
          rw [hsum _ _ (hp k (by omega)) (fun j => M.weight ⟨k, hk⟩ (Fin.cast (hp _ (by omega)) i) j * y j)]
          ring
        have hh (k : ℕ) (hk : k ≤ L) (i : Fin (p k)) :
            R.hiddenEval z k (by omega) i = M.hiddenEval z k hk (Fin.cast (hp _ (by omega)) i) := by
          induction k with
          | zero => rfl
          | succ k ih =>
            have hk' : k ≤ L := by omega
            change max (R.affine ⟨k, by omega⟩ (R.hiddenEval z k (by omega)) i) 0 =
              max (M.affine ⟨k, by omega⟩ (M.hiddenEval z k hk') (Fin.cast (hp _ (by omega)) i)) 0
            have hfun : R.hiddenEval z k (by omega) =
                fun j => M.hiddenEval z k hk' (Fin.cast (hp _ (by omega)) j) := funext (ih hk')
            rw [hfun, haf k (by omega)]
            simp [show k ≠ L by omega]
        have hlast (i : Fin (p (L + 1))) :
            R.hiddenEval z (L + 1) le_rfl i = M.eval z 0 - b := by
          change max (R.affine ⟨L, by omega⟩ (R.hiddenEval z L (by omega)) i) 0 = M.eval z 0 - b
          have hfun : R.hiddenEval z L (by omega) =
              fun j => M.hiddenEval z L le_rfl (Fin.cast (hp _ (by omega)) j) := funext (hh L le_rfl)
          rw [hfun, haf L (by omega), if_pos rfl]
          have hi : Fin.cast (hp _ le_rfl) i = Fin.cast M.outputWidth.symm (0 : Fin 1) := by
            apply Fin.ext
            change i.val = 0
            exact congrArg Fin.val (Fin.eq_zero (Fin.cast hpout i))
          rw [hi]
          change max (M.eval z 0 - b) 0 = M.eval z 0 - b
          exact max_eq_left (sub_nonneg.mpr (hMb x))
        have hwlast (i : Fin (p (L + 2))) (j : Fin (p (L + 1))) :
            R.weight ⟨L + 1, by omega⟩ i j = 1 := by simp [R]
        have hblast (i : Fin (p (L + 2))) : R.bias ⟨L + 1, by omega⟩ i = b := by simp [R]
        change R.eval z 0 = M.eval z 0
        conv_lhs => unfold VectorReLUNet.eval VectorReLUNet.affine
        simp only [hwlast, one_mul, hlast, hblast]
        rw [hsum _ _ hpout (fun _ => M.eval z 0 - b), Fin.sum_univ_one]
        ring
    induction t with
    | zero => exact ⟨N, hN, le_rfl, fun _ => rfl⟩
    | succ t ih =>
      obtain ⟨M, hw, hs, he⟩ := ih
      have hMb (x : UnitCube n) : b ≤ M.eval (fun j => (x j : ℝ)) 0 := by
        rw [he x]
        exact hb x
      obtain ⟨R, hw', hs', he'⟩ := hstep (D + t) M hw hMb
      exact ⟨R, hw', hs'.trans hs, fun x => (he' x).trans (he x)⟩
  · intro d hd b
    let I : VectorReLUNet d (d + 1) 0 :=
      { p := fun k => if k = 0 then d else d + 1
        inputWidth := rfl
        outputWidth := rfl
        positiveWidth := by intro k; dsimp; split <;> omega
        weight := fun _ i j => if i.val = j.val + 1 then 1 else 0
        bias := fun _ i => if i.val = 0 then b else 0 }
    let O : VectorReLUNet (d + 1) 1 0 :=
      { p := fun k => if k = 0 then d + 1 else 1
        inputWidth := rfl
        outputWidth := rfl
        positiveWidth := by intro k; dsimp; split <;> omega
        weight := fun _ _ j => if j.val = 0 then 1 else 0
        bias := fun _ _ => -b }
    refine ⟨I, O, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply (hwidth d (d + 1) 0 I (d + 1)).2
      intro k
      dsimp [I]
      split <;> omega
    · apply (hwidth (d + 1) 1 0 O (d + 1)).2
      intro k
      dsimp [O]
      split <;> omega
    · rw [VectorReLUNet.ssnp, Fin.prod_univ_one]
      apply hpartialLayer d (d + 1) 0 I 0 (fun i j => i.val = j.val + 1)
      · intro i j k hj hk
        apply Fin.ext
        omega
      · intro i k j hi hk
        exact Fin.ext (hi.trans hk.symm)
      · intro i j
        by_cases h : i.val = j.val + 1 <;> simp [I, h]
    · rw [VectorReLUNet.ssnp, Fin.prod_univ_one]
      apply hpartialLayer (d + 1) 1 0 O 0 (fun _ j => j.val = 0)
      · intro i j k hj hk
        exact Fin.ext (hj.trans hk.symm)
      · intro i k j _ _
        exact Subsingleton.elim (α := Fin 1) i k
      · intro i j
        by_cases h : j.val = 0 <;> simp [O, h]
    · intro x
      funext i
      change (∑ j : Fin d, (if i.val = j.val + 1 then (1 : ℝ) else 0) * x j) +
        (if i.val = 0 then b else 0) = Fin.cons (α := fun _ : Fin (d + 1) => ℝ) b x i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp [Fin.cons_zero]
      · change (∑ j : Fin d, (if k.val + 1 = j.val + 1 then (1 : ℝ) else 0) * x j) +
          (if k.val + 1 = 0 then b else 0) = Fin.cons (α := fun _ : Fin (d + 1) => ℝ) b x k.succ
        rw [Finset.sum_eq_single k, Fin.cons_succ]
        · simp
        · intro j _ hj
          have hn : k.val ≠ j.val := fun h => hj (Fin.ext h.symm)
          simp [hn]
        · simp
    · intro y
      change (∑ j : Fin (d + 1), (if j.val = 0 then (1 : ℝ) else 0) * y j) + -b = y 0 - b
      rw [Finset.sum_eq_single (0 : Fin (d + 1))]
      · simpa using (sub_eq_add_neg (y 0) b).symm
      · intro j _ hj
        have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
        simp [hn]
      · simp
  /- @proof-region region.target-node.session.32c9815400e8ddaa end -/

end

end Statlib.Imported
