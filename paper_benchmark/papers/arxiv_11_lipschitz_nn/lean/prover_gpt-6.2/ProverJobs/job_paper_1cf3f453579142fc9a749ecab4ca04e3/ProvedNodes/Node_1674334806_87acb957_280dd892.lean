import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem vector_relu_serial_merge_87acb957 : ∀ (d m q A B W : ℕ)
    (U : VectorReLUNet d m A) (V : VectorReLUNet m q B)
    (hU : ∀ k : Fin (A + 2), U.p k.val ≤ W)
    (hV : ∀ k : Fin (B + 2), V.p k.val ≤ W),
    ∃ C : VectorReLUNet d q (A + B),
      (∀ k : Fin (A + B + 2), C.p k.val ≤ W) ∧
      C.ssnp ≤ U.ssnp * V.ssnp ∧
      C.eval = V.eval ∘ U.eval := by
  /- @proof-region region.target-node.session.d12d11cda4a00cc6 begin -/
  classical
  intro d m q A B W U V hU hV
  let p (k : ℕ) := if k ≤ A then U.p k else V.p (k - A)
  have pU (k : ℕ) (h : k ≤ A) : p k = U.p k := if_pos h
  have pV (j : ℕ) (h : 0 < j) : p (A + j) = V.p j := by
    simp [p, show ¬ A + j ≤ A by omega]
  have pV' (k : ℕ) (h : A < k) : p k = V.p (k - A) := if_neg (by omega)
  let e := finCongr (V.inputWidth.trans U.outputWidth.symm)
  let u := (⟨A, Nat.lt_succ_self A⟩ : Fin (A + 1))
  let v := (⟨0, by omega⟩ : Fin (B + 1))
  let F := U.weight u
  let G := (V.weight v).submatrix id e.symm
  let b := fun i => V.bias v i
  let a := U.bias u
  let w (k : Fin (A + B + 1)) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    if h : k.val < A then
      (U.weight ⟨k.val, by omega⟩).submatrix
        (Fin.cast (pU _ (by omega))) (Fin.cast (pU _ (by omega)))
    else if h' : k.val = A then
      (G * F).submatrix
        (Fin.cast (by rw [h']; exact pV 1 (by omega)))
        (Fin.cast (by rw [h', pU A le_rfl]))
    else
      (V.weight ⟨k.val - A, by omega⟩).submatrix
        (Fin.cast (by rw [pV' _ (by omega)]; change V.p (k.val + 1 - A) = V.p (k.val - A + 1); congr 1; omega))
        (Fin.cast (pV' _ (by omega)))
  let t (k : Fin (A + B + 1)) : Fin (p (k.val + 1)) → ℝ :=
    if h : k.val < A then
      (U.bias (⟨k.val, by omega⟩ : Fin (A + 1))) ∘ Fin.cast (pU (k.val + 1) (by omega))
    else if h' : k.val = A then
      fun i => let i' : Fin (V.p 1) := Fin.cast (by rw [h']; exact pV 1 (by omega)) i
               G.mulVec a i' + b i'
    else
      fun i => V.bias ⟨k.val - A, by omega⟩
        (Fin.cast (by rw [pV' _ (by omega)]; change V.p (k.val + 1 - A) = V.p (k.val - A + 1); congr 1; omega) i)
  let C : VectorReLUNet d q (A + B) := {
    p := p
    inputWidth := (pU 0 (by omega)).trans U.inputWidth
    outputWidth := by
      rw [Nat.add_assoc, pV (B + 1) (by omega)]
      exact V.outputWidth
    positiveWidth := by
      intro k
      change 0 < p k.val
      by_cases h : k.val ≤ A
      · rw [pU _ h]
        exact U.positiveWidth ⟨k.val, by omega⟩
      · rw [pV' _ (by omega)]
        exact V.positiveWidth ⟨k.val - A, by have := k.isLt; omega⟩
    weight := w
    bias := t }
  have wV (k : Fin (A + B + 1)) (hk : A < k.val) (j : Fin (B + 1))
      (hj : j.val = k.val - A) :
      w k = (V.weight j).submatrix
        (Fin.cast (by rw [pV' _ (by omega)]; exact congrArg V.p (by omega)))
        (Fin.cast (by rw [pV' _ hk, hj])) := by
    let l : Fin (B + 1) := ⟨k.val - A, by clear hj j; omega⟩
    have he : l = j := Fin.ext hj.symm
    subst j
    simp only [w, dif_neg (show ¬ k.val < A by omega), dif_neg (show k.val ≠ A by omega)]
    rfl
  have tV (k : Fin (A + B + 1)) (hk : A < k.val) (j : Fin (B + 1))
      (hj : j.val = k.val - A) :
      t k = V.bias j ∘ Fin.cast (by rw [pV' _ (by omega)]; exact congrArg V.p (by omega)) := by
    let l : Fin (B + 1) := ⟨k.val - A, by clear hj j; omega⟩
    have he : l = j := Fin.ext hj.symm
    subst j
    simp only [t, dif_neg (show ¬ k.val < A by omega), dif_neg (show k.val ≠ A by omega)]
    rfl
  refine ⟨C, ?_, ?_, ?_⟩
  · intro k
    change p k.val ≤ W
    by_cases h : k.val ≤ A
    · rw [pU _ h]
      exact hU ⟨k.val, by omega⟩
    · rw [pV' _ (by omega)]
      exact hV ⟨k.val - A, by have := k.isLt; omega⟩
  · let T {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (M : Matrix κ ι ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
    have mul_bound {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
        [DecidableEq ι] [DecidableEq κ] (M : Matrix τ κ ℝ) (N : Matrix κ ι ℝ) :
        ‖T (M * N)‖ ≤ ‖T M‖ * ‖T N‖ := by
      have h (x : EuclideanSpace ℝ ι) : T (M * N) x = T M (T N x) := by
        change Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x)
        simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      intro x
      rw [h]
      calc
        ‖T M (T N x)‖ ≤ ‖T M‖ * ‖T N x‖ := (T M).le_opNorm _
        _ ≤ ‖T M‖ * (‖T N‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((T N).le_opNorm x) (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
    have reindex_bound {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
        [DecidableEq ι] [DecidableEq ι'] (r : κ' ≃ κ) (s : ι' ≃ ι) (M : Matrix κ ι ℝ) :
        ‖T (M.submatrix r s)‖ ≤ ‖T M‖ := by
      let S := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ s
      let R := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ r.symm
      have h (x : EuclideanSpace ℝ ι') : T (M.submatrix r s) x = R (T M (S x)) := by
        apply WithLp.ofLp_injective 2
        change (Matrix.toEuclideanLin (M.submatrix r s) x).ofLp =
          (R (Matrix.toEuclideanLin M (S x))).ofLp
        simp only [R, S, LinearIsometryEquiv.piLpCongrLeft_apply, Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
        funext i
        change (∑ j, M (r i) (s j) * x.ofLp j) = ∑ j, M (r.symm.symm i) j * x.ofLp (s.symm j)
        simpa only [Equiv.symm_symm, Equiv.symm_apply_apply] using
          s.sum_comp (fun j => M (r i) j * x.ofLp (s.symm j))
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      rw [h, R.norm_map, ← S.norm_map x]
      exact (T M).le_opNorm _
    let vals {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) : Set ℝ :=
      {z | ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ z = N.submatrixNorm k I J}
    have bounded {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) :
        BddAbove (vals N k) := by
      apply Set.Finite.bddAbove
      apply (Set.finite_range (fun IJ : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) =>
        N.submatrixNorm k IJ.1 IJ.2)).subset
      rintro z ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have exists_adm {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : ℕ) : ∃ I, N.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
        by_cases hk : k < L
        · refine ⟨∅, ?_⟩
          simp [VectorReLUNet.admissible, hk]
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk]⟩
    have nonempty_vals {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) :
        (vals N k).Nonempty := by
      obtain ⟨I, hI⟩ := exists_adm N (k.val + 1)
      obtain ⟨J, hJ⟩ := exists_adm N k.val
      exact ⟨_, I, J, hI, hJ, rfl⟩
    have sub_le {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1))
        (I J) (hI : N.admissible (k.val + 1) I) (hJ : N.admissible k.val J) :
        N.submatrixNorm k I J ≤ N.layerSSNP k := by
      exact le_csSup (bounded N k) (show N.submatrixNorm k I J ∈ vals N k from ⟨I, J, hI, hJ, rfl⟩)
    have layer_nonneg {d' q' L : ℕ} (N : VectorReLUNet d' q' L) (k : Fin (L + 1)) :
        0 ≤ N.layerSSNP k := by
      obtain ⟨_, I, J, hI, hJ, rfl⟩ := nonempty_vals N k
      apply le_trans _ (sub_le N k I J hI hJ)
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    let sel {ι κ : Type} (r : ι ≃ κ) (I : Finset ι) := I.map r.toEmbedding
    have mem_sel {ι κ : Type} (r : ι ≃ κ) (I : Finset ι) (i : ι) :
        r i ∈ sel r I ↔ i ∈ I := by
      change r i ∈ I.map r.toEmbedding ↔ _
      rw [Finset.mem_map]
      constructor
      · rintro ⟨j, hj, he⟩
        simpa only [r.injective (show r j = r i from he)] using hj
      · intro hi
        exact ⟨i, hi, rfl⟩
    let subE {ι κ : Type} (r : ι ≃ κ) (I : Finset ι) :=
      r.subtypeEquiv (fun i => (mem_sel r I i).symm)
    have succ_adm {d₁ q₁ L₁ d₂ q₂ L₂ : ℕ}
        (N : VectorReLUNet d₁ q₁ L₁) (P : VectorReLUNet d₂ q₂ L₂)
        (k : Fin (L₁ + 1)) (l : Fin (L₂ + 1))
        (r : Fin (N.p (k.val + 1)) ≃ Fin (P.p (l.val + 1)))
        (hh : k.val < L₁ ↔ l.val < L₂)
        (hop : ∀ i j, (P.weight l (r i), P.bias l (r i)) = (-P.weight l (r j), -P.bias l (r j)) →
          (N.weight k i, N.bias k i) = (-N.weight k j, -N.bias k j))
        (I : Finset (Fin (N.p (k.val + 1)))) (hI : N.admissible (k.val + 1) I) :
        P.admissible (l.val + 1) (sel r I) := by
      by_cases hk : k.val < L₁
      · have hl := hh.mp hk
        simp only [VectorReLUNet.admissible, dif_pos hk] at hI
        simp only [VectorReLUNet.admissible, dif_pos hl]
        intro i j hi hj hn he
        obtain ⟨i', rfl⟩ := r.surjective i
        obtain ⟨j', rfl⟩ := r.surjective j
        exact hI i' j' ((mem_sel r I i').mp hi) ((mem_sel r I j').mp hj)
          (fun hij => hn (congrArg r hij)) (hop i' j' he)
      · have hl : ¬ l.val < L₂ := fun h => hk (hh.mpr h)
        simp only [VectorReLUNet.admissible, dif_neg hk] at hI
        simp only [VectorReLUNet.admissible, dif_neg hl]
        rw [hI]
        exact Finset.map_univ_equiv r
    have row_reindex {n n' m m' : ℕ}
        (M : Matrix (Fin m) (Fin n) ℝ) (b' : Fin m → ℝ)
        (r : Fin m' ≃ Fin m) (s : Fin n' ≃ Fin n) (i j : Fin m')
        (h : (M (r i), b' (r i)) = (-M (r j), -b' (r j))) :
        ((M.submatrix r s) i, (b' ∘ r) i) = (-(M.submatrix r s) j, -(b' ∘ r) j) := by
      apply Prod.ext
      · funext t'
        exact congrFun (congrArg Prod.fst h) (s t')
      · change b' (r i) = -b' (r j)
        exact congrArg Prod.snd h
    let eu (k : ℕ) (hk : k ≤ A) := finCongr (pU k hk)
    let ev (k j : ℕ) (hk : A < k) (hj : j = k - A) : Fin (p k) ≃ Fin (V.p j) :=
      finCongr ((pV' k hk).trans (congrArg V.p hj.symm))
    let cut : Fin (A + B + 1) := ⟨A, by omega⟩
    let dst := finCongr (pV 1 (by omega))
    have wU' (k : Fin (A + B + 1)) (h : k.val < A) :
        w k = (U.weight ⟨k.val, by omega⟩).submatrix (eu (k.val + 1) (by omega)) (eu k.val (by omega)) := by
      simp only [w, dif_pos h]
      rfl
    have tU' (k : Fin (A + B + 1)) (h : k.val < A) :
        t k = U.bias ⟨k.val, by omega⟩ ∘ eu (k.val + 1) (by omega) := by
      simp only [t, dif_pos h]
      rfl
    have wcut : w cut = (G * F).submatrix dst (eu A le_rfl) := by
      dsimp [w, cut]
      rw [dif_neg (by omega), dif_pos rfl]
      rfl
    have tcut : t cut = (fun r => G.mulVec a r + b r) ∘ dst := by
      dsimp [t, cut]
      rw [dif_neg (by omega), dif_pos rfl]
      rfl
    have admU (k : ℕ) (hk : k ≤ A) (I : Finset (Fin (p k)))
        (hI : C.admissible k I) : U.admissible k (sel (eu k hk) I) := by
      cases k with
      | zero =>
        change I = Finset.univ at hI
        change sel (eu 0 hk) I = Finset.univ
        rw [hI]
        exact Finset.map_univ_equiv _
      | succ k =>
        let l : Fin (A + B + 1) := ⟨k, by omega⟩
        let j : Fin (A + 1) := ⟨k, by omega⟩
        refine succ_adm C U l j (eu (k + 1) hk) (by dsimp [l, j]; omega) ?_ I hI
        intro i i' he
        change (w l i, t l i) = (-w l i', -t l i')
        rw [wU' l (by dsimp [l]; omega), tU' l (by dsimp [l]; omega)]
        exact row_reindex (U.weight j) (U.bias j) _ (eu k (by omega)) i i' he
    have opp_cut (i j : Fin (V.p 1))
        (h : (V.weight v i, V.bias v i) = (-V.weight v j, -V.bias v j)) :
        ((G * F) i, G.mulVec a i + b i) = (-(G * F) j, -(G.mulVec a j + b j)) := by
      have hw (r : Fin (U.p (A + 1))) : G i r = -G j r :=
        congrFun (congrArg Prod.fst h) (e.symm r)
      have hb : b i = -b j := congrArg Prod.snd h
      apply Prod.ext
      · funext r
        change (G * F) i r = -(G * F) j r
        simp only [Matrix.mul_apply, hw, neg_mul, Finset.sum_neg_distrib]
      · change G.mulVec a i + b i = -(G.mulVec a j + b j)
        simp only [Matrix.mulVec, dotProduct, hw, neg_mul, Finset.sum_neg_distrib, hb]
        ring
    have admCut (I : Finset (Fin (p (A + 1)))) (hI : C.admissible (A + 1) I) :
        V.admissible 1 (sel dst I) := by
      refine succ_adm C V cut v dst (by dsimp [cut, v]; omega) ?_ I hI
      intro i j h
      change (w cut i, t cut i) = (-w cut j, -t cut j)
      rw [wcut, tcut]
      exact row_reindex (G * F) (fun r => G.mulVec a r + b r) dst (eu A le_rfl) i j (opp_cut _ _ h)
    have admTail (k : Fin (A + B + 1)) (hk : A < k.val) (j : Fin (B + 1))
        (hj : j.val = k.val - A) (I : Finset (Fin (p (k.val + 1))))
        (hI : C.admissible (k.val + 1) I) :
        V.admissible (j.val + 1) (sel (ev (k.val + 1) (j.val + 1) (by omega) (by omega)) I) := by
      refine succ_adm C V k j _ (by omega) ?_ I hI
      intro i i' he
      change (w k i, t k i) = (-w k i', -t k i')
      rw [wV k hk j hj, tV k hk j hj]
      exact row_reindex (V.weight j) (V.bias j) (ev _ _ (by omega) (by omega)) (ev _ _ hk hj) i i' he
    have admV (k j : ℕ) (hk : A < k) (hj : j = k - A) (hjB : j ≤ B + 1)
        (I : Finset (Fin (p k))) (hI : C.admissible k I) :
        V.admissible j (sel (ev k j hk hj) I) := by
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero =>
          obtain rfl : k = A + 1 := by omega
          exact admCut I hI
        | succ j =>
          obtain rfl : k = (A + (j + 1)) + 1 := by omega
          let l : Fin (A + B + 1) := ⟨A + (j + 1), by omega⟩
          let j' : Fin (B + 1) := ⟨j + 1, by omega⟩
          exact admTail l (by dsimp [l]; omega) j' (by dsimp [l, j']; omega) I hI
    have retained {d' q' L : ℕ} (N : VectorReLUNet d' q' L)
        (k : Fin (A + B + 1)) (l : Fin (L + 1))
        (r : Fin (p (k.val + 1)) ≃ Fin (N.p (l.val + 1)))
        (s : Fin (p k.val) ≃ Fin (N.p l.val))
        (hw : w k = (N.weight l).submatrix r s)
        (hr : ∀ I, C.admissible (k.val + 1) I → N.admissible (l.val + 1) (sel r I))
        (hs : ∀ J, C.admissible k.val J → N.admissible l.val (sel s J)) :
        C.layerSSNP k ≤ N.layerSSNP l := by
      apply csSup_le (nonempty_vals C k)
      rintro z ⟨I, J, hI, hJ, rfl⟩
      by_cases hempty : I = ∅ ∨ J = ∅
      · rw [VectorReLUNet.submatrixNorm, if_pos hempty]
        exact layer_nonneg N l
      · have he' : ¬ (sel r I = ∅ ∨ sel s J = ∅) := by
          simpa only [sel, Finset.map_eq_empty] using hempty
        apply le_trans _ (sub_le N l (sel r I) (sel s J) (hr I hI) (hs J hJ))
        simp only [VectorReLUNet.submatrixNorm, if_neg hempty, if_neg he']
        change ‖T ((w k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))‖ ≤ _
        rw [hw]
        exact reindex_bound (subE r I) (subE s J)
          ((N.weight l).submatrix (fun i : {i // i ∈ sel r I} => i.val)
            (fun j : {j // j ∈ sel s J} => j.val))
    have left_bound (k : Fin (A + B + 1)) (hk : k.val < A) :
        C.layerSSNP k ≤ U.layerSSNP ⟨k.val, by omega⟩ :=
      retained U k ⟨k.val, by omega⟩ (eu _ (by omega)) (eu _ (by omega)) (wU' k hk)
        (admU _ (by omega)) (admU _ (by omega))
    have right_bound (k : Fin (A + B + 1)) (hk : A < k.val) (j : Fin (B + 1)) (hj : j.val = k.val - A) :
        C.layerSSNP k ≤ V.layerSSNP j :=
      retained V k j (ev _ _ (by omega) (by omega)) (ev _ _ hk hj) (wV k hk j hj)
        (admTail k hk j hj) (admV _ _ hk hj (by omega))
    have full_ne {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)) ≠ ∅ := by
      apply Finset.Nonempty.ne_empty
      exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let fullE {ι : Type} [Fintype ι] : ι ≃ {i : ι // i ∈ Finset.univ} :=
      { toFun := fun i => ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have cut_bound : C.layerSSNP cut ≤ U.layerSSNP u * V.layerSSNP v := by
      apply csSup_le (nonempty_vals C cut)
      rintro z ⟨I, J, hI, hJ, rfl⟩
      by_cases hempty : I = ∅ ∨ J = ∅
      · rw [VectorReLUNet.submatrixNorm, if_pos hempty]
        exact mul_nonneg (layer_nonneg U u) (layer_nonneg V v)
      let I' := sel dst I
      let J' := sel (eu A le_rfl) J
      have hv := sub_le V v I' Finset.univ (admCut I hI) rfl
      have hu := sub_le U u Finset.univ J' (by
        change U.admissible (A + 1) Finset.univ
        simp only [VectorReLUNet.admissible, dif_neg (show ¬ A < A by omega)]) (admU A le_rfl J hJ)
      have hi' : I' ≠ ∅ := by
        intro he
        exact hempty (Or.inl (Finset.map_eq_empty.mp he))
      have hj' : J' ≠ ∅ := by
        intro he
        exact hempty (Or.inr (Finset.map_eq_empty.mp he))
      have hfu : (Finset.univ : Finset (Fin (U.p (A + 1)))) ≠ ∅ :=
        full_ne (U.positiveWidth ⟨A + 1, by omega⟩)
      have hfv : (Finset.univ : Finset (Fin (V.p 0))) ≠ ∅ :=
        full_ne (V.positiveWidth ⟨0, by omega⟩)
      simp only [VectorReLUNet.submatrixNorm, if_neg (not_or.mpr ⟨hi', hfv⟩)] at hv
      simp only [VectorReLUNet.submatrixNorm, if_neg (not_or.mpr ⟨hfu, hj'⟩)] at hu
      simp only [VectorReLUNet.submatrixNorm, if_neg hempty]
      let r (i : {i // i ∈ I}) := dst i.val
      let s (j : {j // j ∈ J}) := eu A le_rfl j.val
      change ‖T ((w cut).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))‖ ≤ _
      rw [wcut, Matrix.submatrix_submatrix]
      change ‖T ((G * F).submatrix r s)‖ ≤ _
      rw [Matrix.submatrix_mul G F r id s (Equiv.refl _).bijective]
      have hG : ‖T (G.submatrix r id)‖ ≤ V.layerSSNP v := by
        apply le_trans _ hv
        exact reindex_bound (subE dst I) (e.symm.trans fullE)
          ((V.weight v).submatrix (fun i : {i // i ∈ I'} => i.val)
            (fun j : {j // j ∈ Finset.univ} => j.val))
      have hF : ‖T (F.submatrix id s)‖ ≤ U.layerSSNP u := by
        apply le_trans _ hu
        exact reindex_bound fullE (subE (eu A le_rfl) J)
          (F.submatrix (fun i : {i // i ∈ Finset.univ} => i.val)
            (fun j : {j // j ∈ J'} => j.val))
      calc
        _ ≤ ‖T (G.submatrix r id)‖ * ‖T (F.submatrix id s)‖ := mul_bound _ _
        _ ≤ V.layerSSNP v * U.layerSSNP u :=
          mul_le_mul hG hF (norm_nonneg _) (layer_nonneg V v)
        _ = _ := mul_comm _ _
    have hh : A + B + 1 = (A + 1) + B := by omega
    let f (i : Fin (A + 1)) := C.layerSSNP (Fin.cast hh.symm (i.castAdd B))
    let g (j : Fin B) := C.layerSSNP ⟨A + (j.val + 1), by omega⟩
    have hleft : (∏ i : Fin A, f i.castSucc) ≤ ∏ i : Fin A, U.layerSSNP i.castSucc := by
      apply Finset.prod_le_prod
      · intro i _
        exact layer_nonneg C _
      · intro i _
        exact left_bound _ i.isLt
    have hright : (∏ j : Fin B, g j) ≤ ∏ j : Fin B, V.layerSSNP j.succ := by
      apply Finset.prod_le_prod
      · intro j _
        exact layer_nonneg C _
      · intro j _
        exact right_bound _ (by change A < A + (j.val + 1); omega) j.succ (by change j.val + 1 = A + (j.val + 1) - A; omega)
    have first_prod : C.ssnp = ((∏ i : Fin A, f i.castSucc) * C.layerSSNP cut) * (∏ j : Fin B, g j) := by
      unfold VectorReLUNet.ssnp
      calc
        (∏ k : Fin (A + B + 1), C.layerSSNP k) =
          ∏ k : Fin ((A + 1) + B), C.layerSSNP (Fin.cast hh.symm k) :=
            ((finCongr hh.symm).prod_comp (fun k => C.layerSSNP k)).symm
        _ = _ := by
          rw [Fin.prod_univ_add]
          change (∏ i : Fin (A + 1), f i) *
            (∏ j : Fin B, C.layerSSNP (Fin.cast hh.symm (Fin.natAdd (A + 1) j))) = _
          rw [Fin.prod_univ_castSucc]
          congr 1
          apply Finset.prod_congr rfl
          intro j _
          congr 1
          apply Fin.ext
          change A + 1 + j.val = A + (j.val + 1)
          omega
    rw [first_prod, VectorReLUNet.ssnp, VectorReLUNet.ssnp,
      Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    calc
      _ ≤ ((∏ i : Fin A, U.layerSSNP i.castSucc) * (U.layerSSNP u * V.layerSSNP v)) *
          (∏ j : Fin B, V.layerSSNP j.succ) := by
        exact mul_le_mul
          (mul_le_mul hleft cut_bound (layer_nonneg C cut) (Finset.prod_nonneg (fun i _ => layer_nonneg U _)))
          hright (Finset.prod_nonneg (fun j _ => layer_nonneg C _))
          (mul_nonneg (Finset.prod_nonneg (fun i _ => layer_nonneg U _))
            (mul_nonneg (layer_nonneg U u) (layer_nonneg V v)))
      _ = _ := by
        change ((∏ i : Fin A, U.layerSSNP i.castSucc) * (U.layerSSNP u * V.layerSSNP v)) *
          (∏ j : Fin B, V.layerSSNP j.succ) =
          ((∏ i : Fin A, U.layerSSNP i.castSucc) * U.layerSSNP u) *
            (V.layerSSNP v * ∏ j : Fin B, V.layerSSNP j.succ)
        ring
  · have aff {n n' m m' : ℕ} (hn : n' = n) (hm : m' = m)
        (M : Matrix (Fin m) (Fin n) ℝ) (b' : Fin m → ℝ) (z : Fin n → ℝ)
        (i : Fin m') :
        (∑ j : Fin n', M (Fin.cast hm i) (Fin.cast hn j) * z (Fin.cast hn j)) +
            b' (Fin.cast hm i) =
          M.mulVec z (Fin.cast hm i) + b' (Fin.cast hm i) := by
      subst n'
      rfl
    have pre (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ A) (i : Fin (p k)) :
        C.hiddenEval x k (by omega) i = U.hiddenEval x k hk (Fin.cast (pU k hk) i) := by
      induction k with
      | zero =>
        change x (Fin.cast C.inputWidth i) = x (Fin.cast U.inputWidth (Fin.cast (pU 0 hk) i))
        rw [Fin.cast_cast]
      | succ k ih =>
        simp only [VectorReLUNet.hiddenEval, VectorReLUNet.affine]
        change max ((∑ j : Fin (p k), w ⟨k, by omega⟩ i j *
          C.hiddenEval x k (by omega) j) + t ⟨k, by omega⟩ i) 0 = _
        simp only [ih (by omega), w, t, dif_pos (show k < A by omega),
          Matrix.submatrix_apply, Function.comp_apply]
        rw [aff]
        rfl
    have merge (z : Fin (U.p A) → ℝ) (i : Fin (p (A + 1))) :
        C.affine ⟨A, by omega⟩ (z ∘ Fin.cast (pU A le_rfl)) i =
          V.affine v (fun j => U.affine u z (e j)) (Fin.cast (pV 1 (by omega)) i) := by
      let i' := Fin.cast (pV 1 (by omega)) i
      change (∑ j : Fin (p A), w ⟨A, by omega⟩ i j * z (Fin.cast (pU A le_rfl) j)) +
        t ⟨A, by omega⟩ i = _
      rw [show w ⟨A, by omega⟩ = (G * F).submatrix (Fin.cast (pV 1 (by omega)))
          (Fin.cast (pU A le_rfl)) by dsimp [w]; rw [dif_neg (by omega), dif_pos rfl],
        show t ⟨A, by omega⟩ i = G.mulVec a i' + b i' by dsimp [t, i']; rw [dif_neg (by omega), dif_pos rfl]]
      exact Eq.trans (aff (pU A le_rfl) (pV 1 (by omega)) (G * F) (fun r => G.mulVec a r + b r) z i) (by
        change (G * F).mulVec z i' + (G.mulVec a i' + b i') = _
        rw [← Matrix.mulVec_mulVec, ← add_assoc]
        change (G.mulVec (F.mulVec z) + G.mulVec a) i' + b i' = _
        rw [← Matrix.mulVec_add]
        have hs := e.symm.sum_comp (fun j : Fin (V.p 0) => V.weight v i' j * U.affine u z (e j))
        simp only [Equiv.apply_symm_apply] at hs
        exact congrArg (fun s : ℝ => s + b i') hs)
    have tailAffine (j : ℕ) (hj : 0 < j) (hjB : j ≤ B)
        (z : Fin (V.p j) → ℝ) (i : Fin (p (A + j + 1))) :
        C.affine ⟨A + j, by omega⟩ (z ∘ Fin.cast (pV j hj)) i =
          V.affine ⟨j, by omega⟩ z
            (Fin.cast (by rw [Nat.add_assoc, pV (j + 1) (by omega)]) i) := by
      change (∑ k : Fin (p (A + j)), w ⟨A + j, by omega⟩ i k * z (Fin.cast (pV j hj) k)) +
        t ⟨A + j, by omega⟩ i = _
      let k : Fin (A + B + 1) := ⟨A + j, by omega⟩
      let l : Fin (B + 1) := ⟨j, by omega⟩
      have hk : A < k.val := by dsimp [k]; omega
      have hl : l.val = k.val - A := by dsimp [k, l]; omega
      change (∑ r : Fin (p (A + j)), w k i r * z (Fin.cast (pV j hj) r)) + t k i = _
      rw [wV k hk l hl, tV k hk l hl]
      exact aff (pV j hj) (by rw [Nat.add_assoc, pV (j + 1) (by omega)]) (V.weight l) (V.bias l) z i
    funext x i
    have heval (j : Fin (V.p 0)) :
        V.hiddenEval (U.eval x) 0 (by omega) j = U.affine u (U.hiddenEval x A le_rfl) (e j) := by
      change U.affine u (U.hiddenEval x A le_rfl)
        (Fin.cast U.outputWidth.symm (Fin.cast V.inputWidth j)) = _
      rw [Fin.cast_cast]
      rfl
    have hpre : C.hiddenEval x A (by omega) = U.hiddenEval x A le_rfl ∘ Fin.cast (pU A le_rfl) :=
      funext (pre x A le_rfl)
    have hmerge (i' : Fin (p (A + 1))) :
        C.affine ⟨A, by omega⟩ (C.hiddenEval x A (by omega)) i' =
          V.affine v (V.hiddenEval (U.eval x) 0 (by omega)) (Fin.cast (pV 1 (by omega)) i') := by
      rw [hpre, merge, funext heval]
    have htail (j : ℕ) (hj : 0 < j) (hjB : j ≤ B) (i' : Fin (p (A + j))) :
        C.hiddenEval x (A + j) (by omega) i' =
          V.hiddenEval (U.eval x) j hjB (Fin.cast (pV j hj) i') := by
      induction j with
      | zero => omega
      | succ j ih =>
        cases j with
        | zero =>
          simp only [VectorReLUNet.hiddenEval]
          exact congrArg (fun r : ℝ => max r 0) (hmerge i')
        | succ j =>
          change max (C.affine ⟨A + (j + 1), by omega⟩
              (C.hiddenEval x (A + (j + 1)) (by omega)) i') 0 =
            max (V.affine ⟨j + 1, by omega⟩ (V.hiddenEval (U.eval x) (j + 1) (by omega))
                (Fin.cast (pV (j + 1 + 1) hj) i')) 0
          rw [funext (ih (by omega) (by omega))]
          exact congrArg (fun r : ℝ => max r 0) (tailAffine (j + 1) (by omega) (by omega)
            (V.hiddenEval (U.eval x) (j + 1) (by omega)) i')
    cases B with
    | zero =>
      change C.affine ⟨A, by omega⟩ (C.hiddenEval x A (by omega)) (Fin.cast C.outputWidth.symm i) = _
      rw [hmerge]
      simp only [Fin.cast_cast]
      rfl
    | succ B =>
      change C.affine ⟨A + (B + 1), by omega⟩ (C.hiddenEval x (A + (B + 1)) (by omega))
        (Fin.cast C.outputWidth.symm i) = _
      have hf : C.hiddenEval x (A + (B + 1)) le_rfl =
          V.hiddenEval (U.eval x) (B + 1) le_rfl ∘ Fin.cast (pV (B + 1) (by omega)) :=
        funext (htail (B + 1) (by omega) le_rfl)
      rw [hf, tailAffine (B + 1) (by omega) le_rfl]
      simp only [Fin.cast_cast]
      rfl
  /- @proof-region region.target-node.session.d12d11cda4a00cc6 end -/

end Statlib.Imported
