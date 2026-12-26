import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Vocabulary
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.Base
import ProverJobs.job_paper_1c0e161f0d3b4ecb8317fbd973045368.ProvedNodes.Node_2296382988_5b3729fe_907182b1

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.MultivariateReset
open Statlib.Imported.MultivariateReset.ReLUNet
open MultivariateReset

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open MultivariateReset

set_option autoImplicit false in
theorem ssnp_positive_depth_padding_78838dc4 : ∀ (d e D W : ℕ) (N : ReLUNet d e D) (hWidth : N.widthLE W)
    (K : Set (Fin d → ℝ)) (lower : Fin e → ℝ)
    (hLower : ∀ (x : Fin d → ℝ), x ∈ K → ∀ i : Fin e, lower i ≤ N.eval x i)
    (q : ℕ) (hq : 0 < q),
    ∃ P : ReLUNet d e (D + q),
      P.widthLE W ∧ Set.EqOn P.eval N.eval K ∧ P.ssnp ≤ N.ssnp ∧
        (e = 1 → P.ssnp = N.ssnp) := by
  /- @proof-region region.target-node.session.88283dd224379a1e begin -/
  classical
  intro d e D W N hWidth K lower hLower q hq
  let p (k : ℕ) := N.p (min k (D + 1))
  have hp (k : ℕ) (hk : k ≤ D + 1) : p k = N.p k := by
    dsimp [p]
    rw [min_eq_left hk]
  have ht (k : ℕ) (hk : D + 1 ≤ k) : p k = N.p (D + 1) := by
    dsimp [p]
    rw [min_eq_right hk]
  let C (i : Fin (N.p (D + 1))) := lower (Fin.cast N.outputWidth i)
  let w (k : Fin (D + q + 1)) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    fun i j => if h : k.val ≤ D then
      N.weight ⟨k.val, by omega⟩ (Fin.cast (hp _ (by omega)) i) (Fin.cast (hp _ (by omega)) j)
    else if i.val = j.val then 1 else 0
  let b (k : Fin (D + q + 1)) (i : Fin (p (k.val + 1))) : ℝ :=
    if h : k.val < D then N.bias ⟨k.val, by omega⟩ (Fin.cast (hp _ (by omega)) i)
    else if h' : k.val = D then
      N.bias ⟨k.val, by omega⟩ (Fin.cast (hp _ (by omega)) i) - C (Fin.cast (by rw [h', ht _ (by omega)]) i)
    else if k.val = D + q then C (Fin.cast (ht _ (by omega)) i) else 0
  let P : ReLUNet d e (D + q) := ⟨p, (hp _ (by omega)).trans N.inputWidth,
    (ht _ (by omega)).trans N.outputWidth, w, b⟩
  have hPw : P.widthLE W := by
    intro k
    exact hWidth ⟨min k.val (D + 1), by have := min_le_right k.val (D + 1); omega⟩
  have hw₁ (k : ℕ) (hk : k ≤ D) (i : Fin (p (k + 1))) (j : Fin (p k)) :
      P.weight ⟨k, by omega⟩ i j =
        N.weight ⟨k, by omega⟩ (Fin.cast (hp _ (by omega)) i) (Fin.cast (hp _ (by omega)) j) := by
    simp [P, w, hk]
  have hb₁ (k : ℕ) (hk : k < D) (i : Fin (p (k + 1))) :
      P.bias ⟨k, by omega⟩ i = N.bias ⟨k, hk.trans (Nat.lt_succ_self D)⟩ (Fin.cast (hp _ (by omega)) i) := by
    simp [P, b, hk]
  have hb₂ (i : Fin (p (D + 1))) :
      P.bias ⟨D, by omega⟩ i = N.bias ⟨D, by omega⟩ (Fin.cast (hp _ (by omega)) i) - C (Fin.cast (hp _ (by omega)) i) := by
    simp [P, b]
  have hw₃ (k : ℕ) (hk : D < k) (hk' : k ≤ D + q)
      (i : Fin (p (k + 1))) (j : Fin (p k)) :
      P.weight ⟨k, by omega⟩ i j = if i.val = j.val then 1 else 0 := by
    simp [P, w, show ¬k ≤ D by omega]
  have ha₁ (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ D) (z : Fin (p k) → ℝ)
      (i : Fin (p (k + 1))) :
      (∑ j : Fin (p k), P.weight ⟨k, by omega⟩ i j * z j) =
      ∑ j : Fin (N.p k), N.weight ⟨k, by omega⟩ (Fin.cast (hp _ (by omega)) i) j *
        z (Fin.cast (hp _ (by omega)).symm j) := by
    simp only [hw₁ k hk]
    simpa using ((Fin.castOrderIso (hp k (by omega))).toEquiv.sum_comp
      (fun j => N.weight ⟨k, by omega⟩ (Fin.cast (hp _ (by omega)) i) j *
        z (Fin.cast (hp _ (by omega)).symm j)))
  have hz₁ (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ D) (i : Fin (p k)) :
      P.hiddenEval x k (by omega) i = N.hiddenEval x k hk (Fin.cast (hp k (by omega)) i) := by
    induction k with
    | zero =>
      simp only [ReLUNet.hiddenEval, Fin.cast_cast]
    | succ k ih =>
      simp only [ReLUNet.hiddenEval, ReLUNet.affine]
      rw [ha₁ x k (by omega)]
      simp only [hb₁ k (by omega), ih (by omega), Fin.cast_cast, Fin.cast_eq_self]
  have hEq : Set.EqOn P.eval N.eval K := by
    intro x hx
    let z (i : Fin (N.p (D + 1))) := N.eval x (Fin.cast N.outputWidth i) - C i
    have hz (i) : 0 ≤ z i := sub_nonneg.mpr (hLower x hx _)
    have hfirst (i : Fin (p (D + 1))) :
        P.hiddenEval x (D + 1) (by omega) i = z (Fin.cast (ht _ (by omega)) i) := by
      simp only [ReLUNet.hiddenEval, ReLUNet.affine]
      rw [ha₁ x D le_rfl]
      simp only [hb₂, hz₁ x D le_rfl, Fin.cast_cast, Fin.cast_eq_self]
      unfold z ReLUNet.eval ReLUNet.affine
      simp only [Fin.cast_cast, Fin.cast_eq_self]
      rw [← add_sub_assoc, relu, max_eq_left]
      simpa only [z, ReLUNet.eval, ReLUNet.affine, Fin.cast_cast] using hz (Fin.cast (hp _ (by omega)) i)
    have hid (k : ℕ) (hk : D < k) (hk' : k ≤ D + q)
        (v : Fin (p k) → ℝ) (i : Fin (p (k + 1))) :
        (∑ j : Fin (p k), P.weight ⟨k, by omega⟩ i j * v j) =
          v (Fin.cast ((ht (k + 1) (by omega)).trans (ht k (by omega)).symm) i) := by
      rw [Finset.sum_eq_single (Fin.cast ((ht (k + 1) (by omega)).trans (ht k (by omega)).symm) i)]
      · simp [hw₃ k hk hk']
      · intro j _ hj
        have ne : i.val ≠ j.val := by
          intro eq
          apply hj
          apply Fin.ext
          exact eq.symm
        simp [hw₃ k hk hk', ne]
      · simp
    have htail (k : ℕ) (ha : D + 1 ≤ k) (hk : k ≤ D + q) (i : Fin (p k)) :
        P.hiddenEval x k hk i = z (Fin.cast (ht k ha) i) := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases h : k = D
        · subst k
          exact hfirst i
        · have hka : D + 1 ≤ k := by omega
          simp only [ReLUNet.hiddenEval, ReLUNet.affine]
          rw [hid k (by omega) (by omega), ih hka (by omega), Fin.cast_cast]
          have hb : P.bias ⟨k, by omega⟩ i = 0 := by
            simp [P, b, show ¬k < D by omega, h, show k ≠ D + q by omega]
          rw [hb, add_zero, relu, max_eq_left (hz _)]
    funext i
    unfold ReLUNet.eval ReLUNet.affine
    rw [hid (D + q) (by omega) le_rfl, htail (D + q) (by omega)]
    have hb : P.bias ⟨D + q, by omega⟩ (Fin.cast P.outputWidth.symm i) =
        C (Fin.cast N.outputWidth.symm i) := by
      change b ⟨D + q, by omega⟩ _ = _
      simp only [b, dif_neg (show ¬D + q < D by omega), dif_neg (show D + q ≠ D by omega),
        if_true, Fin.cast_cast]
    rw [hb]
    simp only [Fin.cast_cast]
    change (N.eval x (Fin.cast N.outputWidth (Fin.cast N.outputWidth.symm i)) - _) + _ = N.eval x i
    simp [Fin.cast_cast]
  let op {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
  have hop {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']
      [DecidableEq β] [DecidableEq β'] (A : Matrix α β ℝ) (f : α' ↪ α) (g : β' ↪ β) :
      ‖op (A.submatrix f g)‖ ≤ ‖op A‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y : EuclideanSpace ℝ β := WithLp.toLp 2 (Function.extend g x.ofLp (fun _ => 0))
    have hy (j : β') : y.ofLp (g j) = x.ofLp j := by
      simpa only [y, WithLp.ofLp_toLp] using g.injective.extend_apply x.ofLp (fun _ => (0 : ℝ)) j
    have hy₀ (j : β) (hj : j ∉ Finset.univ.map g) : y.ofLp j = 0 := by
      apply Function.extend_apply'
      rintro ⟨a, rfl⟩
      exact hj (by simp)
    have hnorm : ‖y‖ = ‖x‖ := by
      have he : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g))
          (fun j _ hj => by rw [hy₀ j hj]; simp), Finset.sum_map]
        simp only [hy]
      nlinarith [mul_nonneg (norm_nonneg y) (norm_nonneg x), norm_nonneg y, norm_nonneg x]
    have hcoord (i : α') : (op (A.submatrix f g) x).ofLp i = (op A y).ofLp (f i) := by
      change (Matrix.toEuclideanLin (A.submatrix f g) x).ofLp i = (Matrix.toEuclideanLin A y).ofLp (f i)
      simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      change (∑ j : β', A (f i) (g j) * x.ofLp j) = ∑ j : β, A (f i) j * y.ofLp j
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map g))
        (fun j _ hj => by rw [hy₀ j hj, mul_zero]), Finset.sum_map]
      simp only [hy]
    have hs : ‖op (A.submatrix f g) x‖ ^ 2 ≤ ‖op A y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [hcoord]
      rw [← Finset.sum_map Finset.univ f (fun i => ‖(op A y).ofLp i‖ ^ 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
    have hh : ‖op (A.submatrix f g) x‖ ≤ ‖op A y‖ := by
      by_contra! hh
      have hn := norm_nonneg (op A y)
      have hp' := mul_pos (sub_pos.mpr hh) (add_pos_of_pos_of_nonneg (hn.trans_lt hh) hn)
      nlinarith
    calc
      _ ≤ ‖op A y‖ := hh
      _ ≤ ‖op A‖ * ‖y‖ := (op A).le_opNorm y
      _ = _ := by rw [hnorm]
  have hsn {l : ℕ} (M : ReLUNet d e l) (k : Fin (l + 1)) (I J) :
      0 ≤ M.submatrixNorm k I J := by
    unfold ReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hln {l : ℕ} (M : ReLUNet d e l) (k : Fin (l + 1)) : 0 ≤ M.layerSSNP k := by
    obtain ⟨I, J, _, _, he, _⟩ := ssnp_layer_maximum_5b3729fe d e l M k
    rw [he]
    exact hsn M k I J
  have hsel {l l' : ℕ} (M : ReLUNet d e l) (M' : ReLUNet d e l')
      (k : Fin (l + 1)) (k' : Fin (l' + 1)) (I J I' J')
      (f : {i : Fin (M.p (k.val + 1)) // i ∈ I} ↪ {i : Fin (M'.p (k'.val + 1)) // i ∈ I'})
      (g : {j : Fin (M.p k.val) // j ∈ J} ↪ {j : Fin (M'.p k'.val) // j ∈ J'})
      (hw : ∀ i j, M.weight k i.val j.val = M'.weight k' (f i).val (g j).val) :
      M.submatrixNorm k I J ≤ M'.submatrixNorm k' I' J' := by
    by_cases he : I = ∅ ∨ J = ∅
    · simpa only [ReLUNet.submatrixNorm, if_pos he] using hsn M' k' I' J'
    have hi : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => he (Or.inl h))
    have hj : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (fun h => he (Or.inr h))
    obtain ⟨i, hi⟩ := hi
    obtain ⟨j, hj⟩ := hj
    have hi' : I'.Nonempty := ⟨_, (f ⟨i, hi⟩).property⟩
    have hj' : J'.Nonempty := ⟨_, (g ⟨j, hj⟩).property⟩
    have he' : ¬(I' = ∅ ∨ J' = ∅) := fun h => h.elim
      (Finset.nonempty_iff_ne_empty.mp hi') (Finset.nonempty_iff_ne_empty.mp hj')
    simp only [ReLUNet.submatrixNorm, if_neg he, if_neg he']
    let A := (M'.weight k').submatrix (fun i : {i // i ∈ I'} => i.val) (fun j : {j // j ∈ J'} => j.val)
    have hm : (M.weight k).submatrix (fun i : {i // i ∈ I} => i.val)
        (fun j : {j // j ∈ J} => j.val) = A.submatrix f g := by
      funext i j
      exact hw i j
    rw [hm]
    exact hop A f g
  let E {a b : ℕ} (h : a = b) := (Fin.castOrderIso h).toEquiv
  have hmap {α β : Type} (f : α ≃ β) (I : Finset α) (i : α) :
      f i ∈ I.map f.toEmbedding ↔ i ∈ I := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨j, hj, hji⟩
      exact f.injective hji ▸ hj
    · intro hi
      exact ⟨i, hi, rfl⟩
  let emb {α β : Type} (f : α ↪ β) {I : Finset α} {J : Finset β}
      (h : ∀ i ∈ I, f i ∈ J) : {i // i ∈ I} ↪ {j // j ∈ J} :=
    ⟨fun i => ⟨f i.val, h i.val i.property⟩, fun i j he =>
      Subtype.ext (f.injective (congrArg Subtype.val he))⟩
  have hidOp {α : Type} [Fintype α] [DecidableEq α] :
      op (1 : Matrix α α ℝ) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ α) := by
    ext x i
    change (Matrix.toEuclideanLin (1 : Matrix α α ℝ) x).ofLp i = x.ofLp i
    simp [Matrix.toEuclideanLin_apply, Matrix.one_mulVec]
  let F (k : ℕ) (hk : k ≤ D + 1) := E (hp k hk)
  have hAdm (k : ℕ) (hk : k ≤ D) (I : Finset (Fin (p k))) :
      P.admissible k I ↔ N.admissible k (I.map (F k (by omega)).toEmbedding) := by
    cases k with
    | zero =>
      change I = Finset.univ ↔ I.map (F 0 (by omega)).toEmbedding = Finset.univ
      let f := F 0 (by omega)
      change I = Finset.univ ↔ I.map f.toEmbedding = Finset.univ
      constructor
      · rintro rfl
        exact Finset.map_univ_equiv f
      · intro h
        ext i
        simp [← hmap f I i, h]
    | succ k =>
      have hk' : k < D := by omega
      rw [ReLUNet.admissible, ReLUNet.admissible, dif_pos (show k < D + q by omega), dif_pos hk']
      let f := F (k + 1) (by omega)
      let g := F k (by omega)
      have pair (i j : Fin (p (k + 1))) :
          (P.weight ⟨k, by omega⟩ i, P.bias ⟨k, by omega⟩ i) =
            (-P.weight ⟨k, by omega⟩ j, -P.bias ⟨k, by omega⟩ j) ↔
          (N.weight ⟨k, by omega⟩ (f i), N.bias ⟨k, by omega⟩ (f i)) =
            (-N.weight ⟨k, by omega⟩ (f j), -N.bias ⟨k, by omega⟩ (f j)) := by
        constructor
        · intro h
          apply Prod.ext
          · funext v
            have hv := congrArg (fun a : (Fin (p k) → ℝ) × ℝ => a.1 (g.symm v)) h
            change P.weight ⟨k, by omega⟩ i (g.symm v) = - P.weight ⟨k, by omega⟩ j (g.symm v) at hv
            simpa only [hw₁ k (by omega : k ≤ D), ← show ∀ z, g z = Fin.cast (hp k (by omega)) z from fun _ => rfl,
              Equiv.apply_symm_apply] using hv
          · exact (hb₁ k hk' i).symm.trans ((congrArg Prod.snd h).trans (congrArg Neg.neg (hb₁ k hk' j)))
        · intro h
          apply Prod.ext
          · funext v
            exact (hw₁ k (by omega) i v).trans
              ((congrArg (fun a : (Fin (N.p k) → ℝ) × ℝ => a.1 (g v)) h).trans
                (congrArg Neg.neg (hw₁ k (by omega) j v).symm))
          · exact (hb₁ k hk' i).trans ((congrArg Prod.snd h).trans (congrArg Neg.neg (hb₁ k hk' j).symm))
      change (∀ i j, i ∈ I → j ∈ I → i ≠ j → _) ↔
        (∀ i j, i ∈ I.map f.toEmbedding → j ∈ I.map f.toEmbedding → i ≠ j → _)
      constructor
      · intro h i j hi hj hij he
        obtain ⟨i', hi', ei⟩ := Finset.mem_map.mp hi
        obtain ⟨j', hj', ej⟩ := Finset.mem_map.mp hj
        change f i' = i at ei
        change f j' = j at ej
        subst i
        subst j
        exact h i' j' hi' hj' (fun eq => hij (congrArg f eq)) ((pair i' j').mpr he)
      · intro h i j hi hj hij he
        exact h (f i) (f j) ((hmap f I i).mpr hi) ((hmap f I j).mpr hj)
          (fun eq => hij (f.injective eq)) ((pair i j).mp he)
  have hround {α β : Type} (f : α ≃ β) (I : Finset β) :
      (I.map f.symm.toEmbedding).map f.toEmbedding = I := by
    ext i
    obtain ⟨j, rfl⟩ := f.surjective i
    rw [hmap, ← hmap f.symm I (f j), Equiv.symm_apply_apply]
  have huniv {l : ℕ} (M : ReLUNet d e l) (k : ℕ) (hk : M.p k = 1) :
      M.admissible k Finset.univ := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [ReLUNet.admissible]
      split
      · intro i j _ _ hne
        have hi := i.isLt
        have hj := j.isLt
        exact (hne (Fin.ext (by omega))).elim
      · rfl
  let nidx (k : ℕ) (hk : k ≤ D) : Fin (D + 1) := ⟨k, by omega⟩
  let pidx (k : ℕ) (hk : k ≤ D + q) : Fin (D + q + 1) := ⟨k, by omega⟩
  have hforward (k : ℕ) (hk : k ≤ D) :
      P.layerSSNP (pidx k (by omega)) ≤ N.layerSSNP (nidx k hk) := by
    obtain ⟨I, J, hI, hJ, he, _⟩ := ssnp_layer_maximum_5b3729fe d e (D + q) P (pidx k (by omega))
    obtain ⟨_, _, _, _, _, H⟩ := ssnp_layer_maximum_5b3729fe d e D N (nidx k hk)
    let f := F (k + 1) (by omega)
    let g := F k (by omega)
    let R := if k < D then I.map f.toEmbedding else Finset.univ
    have hR : N.admissible (k + 1) R := by
      by_cases h : k < D
      · simpa only [R, if_pos h] using (hAdm (k + 1) (by omega) I).mp hI
      · rw [ReLUNet.admissible, dif_neg h]
        simp [R, h]
    have hr : ∀ i ∈ I, f i ∈ R := by
      intro i hi
      by_cases h : k < D
      · simpa only [R, if_pos h] using (hmap f I i).mpr hi
      · simp [R, h]
    rw [he]
    refine le_trans (hsel P N _ _ I J R (J.map g.toEmbedding) (emb f.toEmbedding hr)
      (emb g.toEmbedding (fun j hj => (hmap g J j).mpr hj)) (fun i j => hw₁ k hk i.val j.val))
      (H _ _ hR ((hAdm k hk J).mp hJ))
  have hback (k : ℕ) (hk : k ≤ D) (hs : k < D ∨ e = 1) :
      N.layerSSNP (nidx k hk) ≤ P.layerSSNP (pidx k (by omega)) := by
    obtain ⟨I, J, hI, hJ, he, _⟩ := ssnp_layer_maximum_5b3729fe d e D N (nidx k hk)
    obtain ⟨_, _, _, _, _, H⟩ := ssnp_layer_maximum_5b3729fe d e (D + q) P (pidx k (by omega))
    let f := F (k + 1) (by omega)
    let g := F k (by omega)
    let R := I.map f.symm.toEmbedding
    let S := J.map g.symm.toEmbedding
    have hR : P.admissible (k + 1) R := by
      by_cases h : k < D
      · apply (hAdm (k + 1) (by omega) R).mpr
        rwa [hround]
      · have hd : k = D := by omega
        have hIu : I = Finset.univ := by
          change N.admissible (k + 1) I at hI
          rwa [ReLUNet.admissible, dif_neg h] at hI
        rw [show R = Finset.univ by simp [R, hIu, Finset.map_univ_equiv]]
        apply huniv
        change p (k + 1) = 1
        rw [hp _ (by omega), hd, N.outputWidth]
        exact hs.resolve_left h
    have hS : P.admissible k S := by
      apply (hAdm k hk S).mpr
      rwa [hround]
    rw [he]
    refine le_trans (hsel N P (nidx k hk) (pidx k (by omega)) I J R S
      (emb f.symm.toEmbedding (fun i hi => (hmap f.symm I i).mpr hi))
      (emb g.symm.toEmbedding (fun j hj => (hmap g.symm J j).mpr hj)) ?_) (H R S hR hS)
    intro i j
    change N.weight (nidx k hk) i.val j.val = P.weight (pidx k (by omega)) (f.symm i.val) (g.symm j.val)
    rw [hw₁ k hk]
    change _ = N.weight (nidx k hk) (f (f.symm i.val)) (g (g.symm j.val))
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have htailFactor (k : ℕ) (hk : D < k) (hk' : k ≤ D + q) :
      P.layerSSNP (pidx k hk') ≤ 1 ∧ (e = 1 → P.layerSSNP (pidx k hk') = 1) := by
    let a := N.p (D + 1)
    let f := E (ht (k + 1) (by omega))
    let g := E (ht k (by omega))
    let U : Matrix (Fin a) (Fin a) ℝ := 1
    have hw (i : Fin (p (k + 1))) (j : Fin (p k)) :
        P.weight (pidx k hk') i j = U (f i) (g j) := by
      rw [hw₃ k hk hk']
      change _ = (1 : Matrix (Fin a) (Fin a) ℝ) (f i) (g j)
      rw [Matrix.one_apply]
      have he : f i = g j ↔ i.val = j.val := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      by_cases h : i.val = j.val
      · simp only [if_pos h, if_pos (he.mpr h)]
      · simp only [if_neg h, if_neg (he.not.mpr h)]
    obtain ⟨I, J, _, _, he, H⟩ := ssnp_layer_maximum_5b3729fe d e (D + q) P (pidx k hk')
    have hu : P.layerSSNP (pidx k hk') ≤ 1 := by
      rw [he]
      by_cases hempty : I = ∅ ∨ J = ∅
      · simp [ReLUNet.submatrixNorm, hempty]
      rw [ReLUNet.submatrixNorm, if_neg hempty]
      let fm : {i // i ∈ I} ↪ Fin a := ⟨fun i => f i.val, fun _ _ h => Subtype.ext (f.injective h)⟩
      let gm : {j // j ∈ J} ↪ Fin a := ⟨fun j => g j.val, fun _ _ h => Subtype.ext (g.injective h)⟩
      have hm : (P.weight (pidx k hk')).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val) = U.submatrix fm gm := by
        funext i j
        exact hw i.val j.val
      rw [hm]
      refine (hop U fm gm).trans ?_
      change ‖op (1 : Matrix (Fin a) (Fin a) ℝ)‖ ≤ 1
      rw [hidOp]
      exact ContinuousLinearMap.norm_id_le
    refine ⟨hu, fun hs => le_antisymm hu ?_⟩
    have ha : a = 1 := N.outputWidth.trans hs
    haveI : Nonempty (Fin a) := ⟨⟨0, by omega⟩⟩
    have hr : P.p (k + 1) = 1 := (ht _ (by omega)).trans ha
    have hc : P.p k = 1 := (ht _ (by omega)).trans ha
    refine le_trans ?_ (H Finset.univ Finset.univ (huniv P (k + 1) hr) (huniv P k hc))
    let R : Finset (Fin (p (k + 1))) := Finset.univ
    let S : Finset (Fin (p k)) := Finset.univ
    change 1 ≤ P.submatrixNorm (pidx k hk') R S
    have hr' : R.Nonempty := ⟨f.symm ⟨0, by omega⟩, by simp [R]⟩
    have hc' : S.Nonempty := ⟨g.symm ⟨0, by omega⟩, by simp [S]⟩
    have hempty : ¬(R = ∅ ∨ S = ∅) := fun h => h.elim
      (Finset.nonempty_iff_ne_empty.mp hr') (Finset.nonempty_iff_ne_empty.mp hc')
    rw [ReLUNet.submatrixNorm, if_neg hempty]
    let fm : Fin a ↪ {i // i ∈ R} := ⟨fun i => ⟨f.symm i, by simp [R]⟩,
      fun _ _ h => f.symm.injective (congrArg Subtype.val h)⟩
    let gm : Fin a ↪ {j // j ∈ S} := ⟨fun j => ⟨g.symm j, by simp [S]⟩,
      fun _ _ h => g.symm.injective (congrArg Subtype.val h)⟩
    let A := (P.weight (pidx k hk')).submatrix (fun i : {i // i ∈ R} => i.val)
      (fun j : {j // j ∈ S} => j.val)
    have hm : A.submatrix fm gm = U := by
      funext i j
      change P.weight (pidx k hk') (f.symm i) (g.symm j) = U i j
      rw [hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hle := hop A fm gm
    rw [hm] at hle
    have hu' : ‖op U‖ = 1 := by
      change ‖op (1 : Matrix (Fin a) (Fin a) ℝ)‖ = 1
      rw [hidOp, ContinuousLinearMap.norm_id]
    rwa [hu'] at hle
  let A (k : ℕ) : ℝ := if h : k ≤ D then N.layerSSNP (nidx k h) else 0
  let B (k : ℕ) : ℝ := if h : k ≤ D + q then P.layerSSNP (pidx k h) else 0
  have hA (k : ℕ) (hk : k ≤ D) : A k = N.layerSSNP (nidx k hk) := dif_pos hk
  have hB (k : ℕ) (hk : k ≤ D + q) : B k = P.layerSSNP (pidx k hk) := dif_pos hk
  have hNprod : N.ssnp = ∏ k ∈ Finset.range (D + 1), A k := by
    rw [← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl (fun k _ => (hA k.val (by have := k.isLt; omega)).symm)
  have hPprod : P.ssnp = (∏ k ∈ Finset.range (D + 1), B k) *
      ∏ j ∈ Finset.range q, B (D + 1 + j) := by
    rw [← Finset.prod_range_add, show D + 1 + q = D + q + 1 by omega,
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl (fun k _ => (hB k.val (by have := k.isLt; omega)).symm)
  refine ⟨P, hPw, hEq, ?_, ?_⟩
  · rw [hPprod, hNprod]
    have h₁ : (∏ k ∈ Finset.range (D + 1), B k) ≤ ∏ k ∈ Finset.range (D + 1), A k := by
      apply Finset.prod_le_prod
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [hB k (by omega)]
        exact hln P _
      · intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [hA k (by omega), hB k (by omega)]
        exact hforward k (by omega)
    have h₂ : (∏ j ∈ Finset.range q, B (D + 1 + j)) ≤ 1 := by
      apply Finset.prod_le_one
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hB _ (by omega)]
        exact hln P _
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hB _ (by omega)]
        exact (htailFactor _ (by omega) (by omega)).1
    have h₃ : 0 ≤ ∏ k ∈ Finset.range (D + 1), B k := by
      apply Finset.prod_nonneg
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [hB k (by omega)]
      exact hln P _
    exact (mul_le_mul_of_nonneg_left h₂ h₃).trans (by simpa using h₁)
  · intro hs
    rw [hPprod, hNprod]
    have ht : (∏ j ∈ Finset.range q, B (D + 1 + j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [hB _ (by omega)]
      exact (htailFactor _ (by omega) (by omega)).2 hs
    rw [ht, mul_one]
    apply Finset.prod_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [hA k (by omega), hB k (by omega)]
    exact le_antisymm (hforward k (by omega)) (hback k (by omega) (Or.inr hs))
  /- @proof-region region.target-node.session.88283dd224379a1e end -/

end

end Statlib.Imported
