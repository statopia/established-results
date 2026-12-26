import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem scalar_cube_padding_ccc44207 : ∀ (d L q W : ℕ) (hd : 0 < d) (N : ReLUNet d L)
    (hwidth : ∀ k : Fin (L + 2), N.p k.val ≤ W),
    ∃ M : ReLUNet d (L + q),
      (∀ k : Fin (L + q + 2), M.p k.val ≤ W) ∧
      (∀ x : UnitCube d, M.eval (fun j => (x j : ℝ)) = N.eval (fun j => (x j : ℝ))) ∧
      M.ssnp = N.ssnp := by
  /- @proof-region region.target-node.session.71e2a444caa485e8 begin -/
  intro d L q W hd N hwidth
  have step (t : ℕ) (A : ReLUNet d t)
      (hw : ∀ k : Fin (t + 2), A.p k.val ≤ W) :
      ∃ B : ReLUNet d (t + 1),
        (∀ k : Fin (t + 1 + 2), B.p k.val ≤ W) ∧
        (∀ x : UnitCube d, B.eval (fun j => (x j : ℝ)) = A.eval (fun j => (x j : ℝ))) ∧
        B.ssnp = A.ssnp := by
    classical
    have ac (k : Fin (t + 1)) (z : (Fin d → ℝ) → Fin (A.p k.val) → ℝ)
        (hz : ∀ j, Continuous (fun x => z x j)) (i : Fin (A.p (k.val + 1))) :
        Continuous (fun x => A.affine k (z x) i) := by
      unfold affine
      apply Continuous.add _ continuous_const
      fun_prop
    have hc (k : ℕ) (hk : k ≤ t) (i : Fin (A.p k)) :
        Continuous (fun x => A.hiddenEval x k hk i) := by
      induction k with
      | zero =>
        simpa only [hiddenEval] using continuous_apply (Fin.cast A.inputWidth i)
      | succ k ih =>
        rw [show (fun x => A.hiddenEval x (k + 1) hk i) =
            (fun x => max (A.affine ⟨k, by omega⟩ (A.hiddenEval x k (by omega)) i) 0) from rfl]
        exact (ac ⟨k, by omega⟩ _ (ih (by omega)) i).max continuous_const
    have he : Continuous A.eval := by
      exact ac ⟨t, by omega⟩ _ (hc t le_rfl) _
    let C : Set (Fin d → ℝ) := Set.Icc (fun _ => 0) (fun _ => 1)
    have hC : IsCompact C := CompactIccSpace.isCompact_Icc
    obtain ⟨a, ha⟩ := (hC.image he).bddBelow
    let c : ℝ := -a
    have hcub (x : UnitCube d) : 0 ≤ A.eval (fun j => (x j : ℝ)) + c := by
      have hm : (fun j => (x j : ℝ)) ∈ C := ⟨fun j => (x j).2.1, fun j => (x j).2.2⟩
      have hb := (mem_lowerBounds.mp ha) _ ⟨_, hm, rfl⟩
      dsimp [c]
      linarith
    let P (k : ℕ) := if k ≤ t + 1 then A.p k else 1
    have hp (k : ℕ) (hk : k ≤ t + 1) : P k = A.p k := if_pos hk
    have hp1 : P (t + 1) = 1 := (hp _ le_rfl).trans A.outputWidth
    have hp2 : P (t + 2) = 1 := if_neg (by omega)
    let B : ReLUNet d (t + 1) :=
      { p := P
        inputWidth := (hp _ (by omega)).trans A.inputWidth
        outputWidth := hp2
        positiveWidth := fun k => by
          by_cases hk : k.val ≤ t + 1
          · rw [hp _ hk]
            exact A.positiveWidth ⟨k.val, by omega⟩
          · change 0 < P k.val
            rw [show k.val = t + 2 by omega, hp2]
            decide
        weight := fun k i j =>
          if hk : k.val < t + 1 then
            A.weight ⟨k.val, hk⟩ (Fin.cast (hp _ (by omega)) i) (Fin.cast (hp _ (by omega)) j)
          else 1
        bias := fun k i =>
          if hk : k.val < t + 1 then
            A.bias ⟨k.val, hk⟩ (Fin.cast (hp _ (by omega)) i) + (if k.val = t then c else 0)
          else -c }
    let e (k : ℕ) (hk : k ≤ t + 1) : Fin (B.p k) ≃ Fin (A.p k) :=
      (Fin.castOrderIso (hp k hk)).toEquiv
    have bw (k : Fin (t + 1)) (i : Fin (B.p (k.val + 1))) (j : Fin (B.p k.val)) :
        B.weight k.castSucc i j = A.weight k (e _ (by omega) i) (e _ (by omega) j) := by
      change (if h : k.val < t + 1 then _ else _) = _
      rw [dif_pos k.isLt]
      rfl
    have bb (k : Fin (t + 1)) (i : Fin (B.p (k.val + 1))) :
        B.bias k.castSucc i = A.bias k (e _ (by omega) i) + (if k.val = t then c else 0) := by
      change (if h : k.val < t + 1 then _ else _) = _
      rw [dif_pos k.isLt]
      rfl
    have ba (k : Fin (t + 1)) (z : Fin (A.p k.val) → ℝ) (i : Fin (B.p (k.val + 1))) :
        B.affine k.castSucc (fun j => z (e _ (by omega) j)) i =
          A.affine k z (e _ (by omega) i) + (if k.val = t then c else 0) := by
      simp only [affine, bw, bb, ← add_assoc]
      have hs := (e k.val (Nat.le_of_lt k.isLt)).sum_comp
        (fun j => A.weight k (e _ (by omega) i) j * z j)
      exact congrArg (fun s : ℝ => s + A.bias k (e _ (by omega) i) + (if k.val = t then c else 0)) hs
    have beh (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ t) (i : Fin (B.p k)) :
        B.hiddenEval x k (by omega) i = A.hiddenEval x k hk (e _ (by omega) i) := by
      induction k with
      | zero =>
        simp only [hiddenEval]
        congr 1
      | succ k ih =>
        let l : Fin (t + 1) := ⟨k, by omega⟩
        have eqz : B.hiddenEval x k (by omega) =
            fun j => A.hiddenEval x k (by omega) (e k (by omega) j) := funext (ih (by omega))
        change max (B.affine l.castSucc (B.hiddenEval x k (by omega)) i) 0 =
          max (A.affine l (A.hiddenEval x k (by omega)) (e _ (by omega) i)) 0
        rw [eqz]
        have h := ba l (A.hiddenEval x k (by omega)) i
        rw [if_neg (show l.val ≠ t by dsimp [l]; omega), add_zero] at h
        exact congrArg (fun v : ℝ => max v 0) h
    refine ⟨B, ?_, ?_, ?_⟩
    · intro k
      change P k.val ≤ W
      by_cases hk : k.val ≤ t + 1
      · rw [hp _ hk]
        exact hw ⟨k.val, by omega⟩
      · rw [show k.val = t + 2 by omega, hp2, ← A.outputWidth]
        exact hw ⟨t + 1, by omega⟩
    · intro x
      let y : Fin d → ℝ := fun j => (x j : ℝ)
      have hh (i : Fin (B.p (t + 1))) : B.hiddenEval y (t + 1) le_rfl i = A.eval y + c := by
        let l : Fin (t + 1) := ⟨t, by omega⟩
        change max (B.affine l.castSucc (B.hiddenEval y t (by omega)) i) 0 = _
        rw [funext (beh y t le_rfl)]
        have hi : e (t + 1) le_rfl i = Fin.cast A.outputWidth.symm (0 : Fin 1) := by
          apply (Fin.castOrderIso A.outputWidth).injective
          exact Subsingleton.elim _ _
        have h := ba l (A.hiddenEval y t le_rfl) i
        change _ = A.affine l (A.hiddenEval y t le_rfl) (e (t + 1) le_rfl i) + (if t = t then c else 0) at h
        rw [hi, if_pos rfl] at h
        exact (congrArg (fun v : ℝ => max v 0) h).trans (max_eq_left (hcub x))
      let i := Fin.cast B.outputWidth.symm (0 : Fin 1)
      change (∑ j : Fin (B.p (t + 1)), B.weight (Fin.last (t + 1)) i j * B.hiddenEval y (t + 1) le_rfl j) +
        B.bias (Fin.last (t + 1)) i = A.eval y
      have hwlast (i : Fin (B.p (t + 2))) (j : Fin (B.p (t + 1))) :
          B.weight (Fin.last (t + 1)) i j = 1 := dif_neg (Nat.lt_irrefl _)
      have hblast (i : Fin (B.p (t + 2))) : B.bias (Fin.last (t + 1)) i = -c :=
        dif_neg (Nat.lt_irrefl _)
      simp only [hwlast, hblast, hh, one_mul]
      change (∑ _ : Fin (P (t + 1)), (A.eval y + c)) + -c = A.eval y
      simp [hp1]
    · let tr {m n : ℕ} (h : m = n) (I : Finset (Fin m)) : Finset (Fin n) := h ▸ I
      have trU {m n : ℕ} (h : m = n) : tr h Finset.univ = Finset.univ := by
        cases h
        rfl
      have tr_inv {m n : ℕ} (h : m = n) (I : Finset (Fin n)) : tr h (tr h.symm I) = I := by
        cases h
        rfl
      have tr_eqU {m n : ℕ} (h : m = n) (I : Finset (Fin m)) :
          tr h I = Finset.univ ↔ I = Finset.univ := by
        cases h
        rfl
      let raw {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ)
          (I : Finset (Fin m)) (J : Finset (Fin n)) : ℝ :=
        if I = ∅ ∨ J = ∅ then 0 else
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
            (w.submatrix (fun i : {i : Fin m // i ∈ I} => i.val)
              (fun j : {j : Fin n // j ∈ J} => j.val)))‖
      have raw_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
          (w : Matrix (Fin m) (Fin n) ℝ) (w' : Matrix (Fin m') (Fin n') ℝ)
          (hw' : ∀ i j, w i j = w' (Fin.cast hm i) (Fin.cast hn j))
          (I : Finset (Fin m)) (J : Finset (Fin n)) :
          raw w I J = raw w' (tr hm I) (tr hn J) := by
        cases hm
        cases hn
        have hh : w = w' := funext (fun i => funext (hw' i))
        subst w'
        rfl
      let ok {m n : ℕ} (w : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
          (I : Finset (Fin m)) : Prop :=
        ∀ i j : Fin m, i ∈ I → j ∈ I → i ≠ j → (w i, b i) ≠ (-w j, -b j)
      have ok_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
          (w : Matrix (Fin m) (Fin n) ℝ) (w' : Matrix (Fin m') (Fin n') ℝ)
          (b : Fin m → ℝ) (b' : Fin m' → ℝ)
          (hw' : ∀ i j, w i j = w' (Fin.cast hm i) (Fin.cast hn j))
          (hb' : ∀ i, b i = b' (Fin.cast hm i)) (I : Finset (Fin m)) :
          ok w b I ↔ ok w' b' (tr hm I) := by
        cases hm
        cases hn
        have hh : w = w' := funext (fun i => funext (hw' i))
        have hb : b = b' := funext hb'
        subst w'
        subst b'
        rfl
      have sn_eq (k : Fin (t + 1)) (I : Finset (Fin (B.p (k.val + 1))))
          (J : Finset (Fin (B.p k.val))) :
          B.submatrixNorm k.castSucc I J =
            A.submatrixNorm k (tr (hp _ (by omega)) I) (tr (hp _ (by omega)) J) := by
        exact raw_cast (hp _ (by omega)) (hp _ (by omega)) _ _ (bw k) I J
      have adm_eq (k : ℕ) (hk : k ≤ t) (I : Finset (Fin (B.p k))) :
          B.admissible k I ↔ A.admissible k (tr (hp k (by omega)) I) := by
        cases k with
        | zero => exact (tr_eqU (hp 0 (by omega)) I).symm
        | succ k =>
          let l : Fin (t + 1) := ⟨k, by omega⟩
          simp only [admissible, dif_pos (show k < t + 1 by omega), dif_pos (show k < t by omega)]
          have hb (i : Fin (B.p (k + 1))) : B.bias l.castSucc i = A.bias l (Fin.cast (hp _ (by omega)) i) := by
            have h := bb l i
            rw [if_neg (show l.val ≠ t by dsimp [l]; omega), add_zero] at h
            exact h
          exact ok_cast (hp _ (by omega)) (hp _ (by omega)) _ _ _ _ (bw l) hb I
      have small {n : ℕ} (hn : n = 1) (I : Finset (Fin n)) : I = ∅ ∨ I = Finset.univ := by
        by_cases hI : I = ∅
        · exact Or.inl hI
        · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hI
          right
          apply Finset.eq_univ_of_forall
          intro j
          have hj : j = i := (Fin.castOrderIso hn).injective (Subsingleton.elim _ _)
          exact hj ▸ hi
      have atOut (I : Finset (Fin (A.p (t + 1)))) :
          A.admissible (t + 1) I ↔ I = Finset.univ := by
        simp only [admissible, dif_neg (Nat.lt_irrefl _)]
      have bScalar (I : Finset (Fin (B.p (t + 1)))) : B.admissible (t + 1) I := by
        simp only [admissible, dif_pos (Nat.lt_succ_self _)]
        intro i j _ _ hij
        exact (hij ((Fin.castOrderIso hp1).injective (Subsingleton.elim _ _))).elim
      have rowF (k : Fin (t + 1)) (I : Finset (Fin (B.p (k.val + 1))))
          (hi : B.admissible (k.val + 1) I) (hne : I ≠ ∅) :
          A.admissible (k.val + 1) (tr (hp _ (by omega)) I) := by
        by_cases hk : k.val < t
        · exact (adm_eq _ (by omega) _).mp hi
        · have heq : k.val = t := by have := k.isLt; omega
          have keq : k = Fin.last t := Fin.ext heq
          subst k
          have hn := hne
          exact (atOut _).mpr ((tr_eqU _ _).mpr ((small hp1 I).resolve_left hn))
      have rowB (k : Fin (t + 1)) (I : Finset (Fin (B.p (k.val + 1))))
          (hi : A.admissible (k.val + 1) (tr (hp _ (by omega)) I)) :
          B.admissible (k.val + 1) I := by
        by_cases hk : k.val < t
        · exact (adm_eq _ (by omega) _).mpr hi
        · have heq : k.val = t := by have := k.isLt; omega
          have keq : k = Fin.last t := Fin.ext heq
          subst k
          exact bScalar I
      let S {s : ℕ} (D : ReLUNet d s) (k : Fin (s + 1)) : Set ℝ :=
        {a | ∃ (I : Finset (Fin (D.p (k.val + 1)))) (J : Finset (Fin (D.p k.val))),
          D.admissible (k.val + 1) I ∧ D.admissible k.val J ∧ a = D.submatrixNorm k I J}
      have sbdd {s : ℕ} (D : ReLUNet d s) (k : Fin (s + 1)) : BddAbove (S D k) := by
        apply BddAbove.mono _ (Set.finite_range (fun p : Finset (Fin (D.p (k.val + 1))) ×
          Finset (Fin (D.p k.val)) => D.submatrixNorm k p.1 p.2)).bddAbove
        rintro _ ⟨I, J, _, _, rfl⟩
        exact ⟨(I, J), rfl⟩
      have adm_ex {s : ℕ} (D : ReLUNet d s) (k : ℕ) (hk : k < s + 2) :
          ∃ I, D.admissible k I := by
        cases k with
        | zero => exact ⟨Finset.univ, rfl⟩
        | succ k =>
          by_cases hh : k < s
          · let i : Fin (D.p (k + 1)) := ⟨0, D.positiveWidth ⟨k + 1, hk⟩⟩
            refine ⟨{i}, ?_⟩
            simp only [admissible, dif_pos hh, Finset.mem_singleton]
            intro a b ha hb hab
            exact (hab (ha.trans hb.symm)).elim
          · exact ⟨Finset.univ, by simp only [admissible, dif_neg hh]⟩
      have sne {s : ℕ} (D : ReLUNet d s) (k : Fin (s + 1)) : (S D k).Nonempty := by
        have hk := k.isLt
        obtain ⟨I, hi⟩ := adm_ex D (k.val + 1) (by omega)
        obtain ⟨J, hj⟩ := adm_ex D k.val (by omega)
        exact ⟨_, I, J, hi, hj, rfl⟩
      have sn_nonneg {s : ℕ} (D : ReLUNet d s) (k : Fin (s + 1)) : 0 ≤ D.layerSSNP k := by
        obtain ⟨a, ha⟩ := sne D k
        have hn : 0 ≤ a := by
          obtain ⟨I, J, _, _, rfl⟩ := ha
          unfold submatrixNorm
          split <;> positivity
        exact hn.trans (le_csSup (sbdd D k) ha)
      have sf (k : Fin (t + 1)) : B.layerSSNP k.castSucc = A.layerSSNP k := by
        have hk : k.val ≤ t := by have := k.isLt; omega
        change sSup (S B k.castSucc) = sSup (S A k)
        apply le_antisymm
        · apply csSup_le (sne B k.castSucc)
          rintro a ⟨I, J, hi, hj, rfl⟩
          by_cases hI : I = ∅
          · rw [submatrixNorm, if_pos (Or.inl hI)]
            exact sn_nonneg A k
          · rw [sn_eq k I J]
            exact le_csSup (sbdd A k) ⟨_, _, rowF k I hi hI, (adm_eq _ hk J).mp hj, rfl⟩
        · apply csSup_le (sne A k)
          rintro a ⟨I, J, hi, hj, rfl⟩
          have hr : B.p (k.val + 1) = A.p (k.val + 1) := hp _ (by omega)
          have hc' : B.p k.val = A.p k.val := hp _ (by omega)
          let I' := tr hr.symm I
          let J' := tr hc'.symm J
          have hI' : tr hr I' = I := tr_inv hr I
          have hJ' : tr hc' J' = J := tr_inv hc' J
          have hi' : B.admissible (k.val + 1) I' := rowB k I' (hI'.symm ▸ hi)
          have hj' : B.admissible k.val J' := (adm_eq _ hk J').mpr (hJ'.symm ▸ hj)
          have hn : B.submatrixNorm k.castSucc I' J' = A.submatrixNorm k I J := by
            have h := sn_eq k I' J'
            exact h.trans (congrArg₂ (A.submatrixNorm k) hI' hJ')
          exact le_csSup (sbdd B k.castSucc) ⟨I', J', hi', hj', hn.symm⟩
      have sLast : B.layerSSNP (Fin.last (t + 1)) = 1 := by
        let l := Fin.last (t + 1)
        have hu : (Finset.univ : Finset (Fin 1)) ≠ ∅ := Finset.univ_nonempty.ne_empty
        have rawOne : raw (fun (_ _ : Fin 1) => (1 : ℝ)) Finset.univ Finset.univ = 1 := by
          let U := {i : Fin 1 // i ∈ (Finset.univ : Finset (Fin 1))}
          letI : Nonempty U := ⟨⟨0, Finset.mem_univ _⟩⟩
          have hm : (fun (_ _ : U) => (1 : ℝ)) = (1 : Matrix U U ℝ) := by
            funext i j
            have hij : i = j := Subsingleton.elim _ _
            subst j
            exact (Matrix.one_apply_eq i).symm
          have hclm : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (1 : Matrix U U ℝ)) =
              ContinuousLinearMap.id ℝ (EuclideanSpace ℝ U) := by
            apply ContinuousLinearMap.ext
            intro v
            change Matrix.toEuclideanLin (1 : Matrix U U ℝ) v = v
            rw [Matrix.toEuclideanLin_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
          unfold raw
          rw [if_neg (not_or.mpr ⟨hu, hu⟩)]
          change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (fun (_ _ : U) => (1 : ℝ)))‖ = 1
          rw [hm, hclm, ContinuousLinearMap.norm_id]
        have sn1 : B.submatrixNorm l Finset.univ Finset.univ = 1 := by
          change raw (B.weight l) Finset.univ Finset.univ = 1
          have hw' (i : Fin (B.p (t + 2))) (j : Fin (B.p (t + 1))) : B.weight l i j = 1 :=
            dif_neg (Nat.lt_irrefl _)
          have h := raw_cast hp2 hp1 (B.weight l) (fun _ _ => 1) hw' Finset.univ Finset.univ
          rw [trU, trU] at h
          exact h.trans rawOne
        have bout (I : Finset (Fin (B.p (t + 2)))) : B.admissible (t + 2) I ↔ I = Finset.univ := by
          simp only [admissible, dif_neg (Nat.lt_irrefl _)]
        change sSup (S B l) = 1
        apply le_antisymm
        · apply csSup_le (sne B l)
          rintro a ⟨I, J, hi, hj, rfl⟩
          have hI : I = Finset.univ := (bout I).mp hi
          rcases small hp1 J with hJ | hJ
          · rw [submatrixNorm, if_pos (Or.inr hJ)]
            exact zero_le_one
          · rw [hI, hJ, sn1]
        · exact le_csSup (sbdd B l) ⟨Finset.univ, Finset.univ, (bout _).mpr rfl, bScalar _, sn1.symm⟩
      unfold ssnp
      rw [Fin.prod_univ_castSucc, sLast, mul_one]
      simp only [sf]
  induction q with
  | zero => exact ⟨N, hwidth, fun _ => rfl, rfl⟩
  | succ q ih =>
    obtain ⟨A, hw, he, hs⟩ := ih
    obtain ⟨B, hw', he', hs'⟩ := step (L + q) A hw
    exact ⟨B, hw', fun x => (he' x).trans (he x), hs'.trans hs⟩
  /- @proof-region region.target-node.session.71e2a444caa485e8 end -/

end Statlib.Imported
