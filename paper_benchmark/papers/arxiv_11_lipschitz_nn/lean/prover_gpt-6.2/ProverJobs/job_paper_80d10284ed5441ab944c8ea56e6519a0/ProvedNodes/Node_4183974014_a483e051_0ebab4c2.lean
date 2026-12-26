import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Vocabulary
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.Base
import ProverJobs.job_paper_80d10284ed5441ab944c8ea56e6519a0.ProvedNodes.Node_3301307341_61a7c4e5_1bf874fe
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem three_copy_polarized_network_a483e051 : ∀ (D : ℕ) (hD : 1 ≤ D)
    (N : ReLUNet 1 D) (hWidth : ∀ k : Fin (D + 2), N.p k.val ≤ 3),
    ∃ M : ReLUNet 2 D,
      (∀ k : Fin (D + 2), M.p k.val ≤ 9) ∧
      M.ssnp ≤ 3 * N.ssnp ∧
      (∀ x : Fin 2 → ℝ,
        M.eval x =
          2 * N.eval ![(x 0 + x 1) / 2] - 2 * N.eval ![x 0 / 2] -
            2 * N.eval ![x 1 / 2]) := by
  /- @proof-region region.target-node.session.ef61d5f97421196d begin -/
  intro D hD N hWidth
  classical
  let p : ℕ → ℕ := fun k => if k = 0 then 2 else if k = D + 1 then 1 else 3 * N.p k
  have p0 : p 0 = 2 := by simp [p]
  have pL : p (D + 1) = 1 := by simp [p]
  have ph (k : ℕ) (hk : 0 < k) (hk' : k ≤ D) : p k = 3 * N.p k := by
    simp [p, show k ≠ 0 by omega, show k ≠ D + 1 by omega]
  let E (k : ℕ) (hk : 0 < k) (hk' : k ≤ D) : Fin 3 × Fin (N.p k) ≃ Fin (p k) :=
    finProdFinEquiv.trans (finCongr (ph k hk hk').symm)
  let z : Fin (N.p 0) := Fin.cast N.inputWidth.symm 0
  let o : Fin (N.p (D + 1)) := Fin.cast N.outputWidth.symm 0
  let A : Fin 3 → Fin 2 → ℝ := ![![1 / 2, 1 / 2], ![1 / 2, 0], ![0, 1 / 2]]
  let c : Fin 3 → ℝ := ![2, -2, -2]
  let W (k : Fin (D + 1)) (i : Fin (p (k.val + 1))) (j : Fin (p k.val)) : ℝ :=
    if h : k.val = 0 then
      let u := (E (k.val + 1) (by omega) (by omega)).symm i
      N.weight k u.2 (Fin.cast (by rw [h, N.inputWidth]) 0) *
        A u.1 (Fin.cast (by rw [h, p0]) j)
    else if h' : k.val = D then
      let v := (E k.val (by omega) (by omega)).symm j
      c v.1 * N.weight k (Fin.cast (by rw [h', N.outputWidth]) 0) v.2
    else
      let u := (E (k.val + 1) (by omega) (by omega)).symm i
      let v := (E k.val (by omega) (by omega)).symm j
      if u.1 = v.1 then N.weight k u.2 v.2 else 0
  let B (k : Fin (D + 1)) (i : Fin (p (k.val + 1))) : ℝ :=
    if h : k.val = D then
      ∑ b : Fin 3, c b * N.bias k (Fin.cast (by rw [h, N.outputWidth]) 0)
    else N.bias k ((E (k.val + 1) (by omega) (by omega)).symm i).2
  let M : ReLUNet 2 D := {
    p := p
    inputWidth := p0
    outputWidth := pL
    positiveWidth := fun k => by
      by_cases hz : k.val = 0
      · rw [hz, p0]; decide
      by_cases hL : k.val = D + 1
      · rw [hL, pL]; decide
      rw [ph _ (by omega) (by have := k.isLt; omega)]
      exact Nat.mul_pos (by decide) (N.positiveWidth k)
    weight := W
    bias := B }
  let first : Fin (D + 1) := 0
  let last : Fin (D + 1) := ⟨D, by omega⟩
  have wFirst (b : Fin 3) (i : Fin (N.p 1)) (j : Fin 2) :
      M.weight first (E 1 (by omega) (by omega) (b, i)) (Fin.cast p0.symm j) =
        N.weight first i z * A b j := by
    simp [M, W, first, z]
  have wMid (k : Fin (D + 1)) (hk : 0 < k.val) (hk' : k.val < D)
      (b a : Fin 3) (i : Fin (N.p (k.val + 1))) (j : Fin (N.p k.val)) :
      M.weight k (E (k.val + 1) (by omega) (by omega) (b, i))
        (E k.val hk (by omega) (a, j)) = if b = a then N.weight k i j else 0 := by
    have hn : k ≠ 0 := by intro he; subst k; exact (Nat.lt_irrefl 0) hk
    simp [M, W, hn, show k.val ≠ D by omega]
  have wLast (i : Fin (p (D + 1))) (b : Fin 3) (j : Fin (N.p D)) :
      M.weight last i (E D (by omega) (by omega) (b, j)) = c b * N.weight last o j := by
    simp [M, W, last, o, show D ≠ 0 by omega]
  have bHidden (k : Fin (D + 1)) (hk : k.val < D) (b : Fin 3) (i : Fin (N.p (k.val + 1))) :
      M.bias k (E (k.val + 1) (by omega) (by omega) (b, i)) = N.bias k i := by
    simp [M, B, show k.val ≠ D by omega]
  have bLast (i : Fin (p (D + 1))) : M.bias last i = ∑ b, c b * N.bias last o := by
    simp [M, B, last, o]
  have zUnique (j : Fin (N.p 0)) : j = z :=
    (finCongr N.inputWidth).injective (Subsingleton.elim _ _)
  have oUnique (i : Fin (N.p (D + 1))) : i = o :=
    (finCongr N.outputWidth).injective (Subsingleton.elim _ _)
  have ASum (x : Fin 2 → ℝ) (b : Fin 3) :
      ∑ j, A b j * x j = (![ (x 0 + x 1) / 2, x 0 / 2, x 1 / 2] : Fin 3 → ℝ) b := by
    fin_cases b <;> simp [A, Fin.sum_univ_succ] <;> ring
  have sumFirst (v : Fin (p 0) → ℝ) (b : Fin 3) (i : Fin (N.p 1)) :
      (∑ j, M.weight first (E 1 (by omega) (by omega) (b, i)) j * v j) =
        N.weight first i z *
          (![ (v (Fin.cast p0.symm 0) + v (Fin.cast p0.symm 1)) / 2,
                v (Fin.cast p0.symm 0) / 2, v (Fin.cast p0.symm 1) / 2] : Fin 3 → ℝ) b := by
    rw [← ASum (fun j => v (Fin.cast p0.symm j)) b, Finset.mul_sum]
    refine (Equiv.sum_comp (finCongr p0.symm) _).symm.trans ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [show finCongr p0.symm j = Fin.cast p0.symm j from rfl, wFirst, mul_assoc]
  have sumMid (k : Fin (D + 1)) (hk : 0 < k.val) (hk' : k.val < D)
      (v : Fin (p k.val) → ℝ) (b : Fin 3) (i : Fin (N.p (k.val + 1))) :
      (∑ j, M.weight k (E (k.val + 1) (by omega) (by omega) (b, i)) j * v j) =
        ∑ j, N.weight k i j * v (E k.val hk (by omega) (b, j)) := by
    rw [← Equiv.sum_comp (E k.val hk (by omega)), Fintype.sum_prod_type]
    change (∑ a : Fin 3, ∑ j, M.weight k (E (k.val + 1) (by omega) (by omega) (b, i))
      (E k.val hk (by omega) (a, j)) * v (E k.val hk (by omega) (a, j))) = _
    simp only [wMid k hk hk', ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const_zero]
  have sumLast (v : Fin (p D) → ℝ) (i : Fin (p (D + 1))) :
      (∑ j, M.weight last i j * v j) =
        ∑ b, c b * ∑ j, N.weight last o j * v (E D (by omega) (by omega) (b, j)) := by
    rw [← Equiv.sum_comp (E D (by omega) (by omega)), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [wLast, mul_assoc]
  refine ⟨M, ?_, ?_, ?_⟩
  · intro k
    change p k.val ≤ 9
    by_cases hz : k.val = 0
    · rw [hz, p0]; decide
    by_cases hL : k.val = D + 1
    · rw [hL, pL]; decide
    rw [ph _ (by omega) (by have := k.isLt; omega)]
    have := hWidth k
    omega
  · let mask (l : ℕ) (hl : 0 < l) (hl' : l ≤ D) (I : Finset (Fin (p l))) (b : Fin 3) :
        Finset (Fin (N.p l)) := Finset.univ.filter (fun i => E l hl hl' (b, i) ∈ I)
    have memMask (l : ℕ) (hl : 0 < l) (hl' : l ≤ D) (I : Finset (Fin (p l)))
        (b : Fin 3) (i : Fin (N.p l)) : i ∈ mask l hl hl' I b ↔ E l hl hl' (b, i) ∈ I := by
      simp [mask]
    have sumMask (l : ℕ) (hl : 0 < l) (hl' : l ≤ D) (I : Finset (Fin (p l)))
        (f : Fin (p l) → ℝ) : (∑ i ∈ I, f i) =
          ∑ b, ∑ i ∈ mask l hl hl' I b, f (E l hl hl' (b, i)) := by
      have he : (Finset.univ.filter fun i => i ∈ I) = I := by ext i; simp
      conv_lhs => rw [← he, Finset.sum_filter]
      rw [← Equiv.sum_comp (E l hl hl'), Fintype.sum_prod_type]
      simp only [mask, Finset.sum_filter]
    have admitMask (l : ℕ) (hl : 0 < l) (hl' : l ≤ D) (I : Finset (Fin (p l)))
        (hI : M.admissible l I) (b : Fin 3) : N.admissible l (mask l hl hl' I b) := by
      cases l with
      | zero => omega
      | succ k =>
        have hk : k < D := by omega
        simp only [ReLUNet.admissible, dif_pos hk] at hI ⊢
        intro i j hi hj hne hOpp
        have hw := congrArg Prod.fst hOpp
        have hb := congrArg Prod.snd hOpp
        change N.weight ⟨k, by omega⟩ i = -N.weight ⟨k, by omega⟩ j at hw
        change N.bias ⟨k, by omega⟩ i = -N.bias ⟨k, by omega⟩ j at hb
        apply hI (E (k + 1) hl hl' (b, i)) (E (k + 1) hl hl' (b, j))
          ((memMask _ hl hl' I b i).mp hi) ((memMask _ hl hl' I b j).mp hj)
        · intro he
          exact hne (congrArg Prod.snd ((E (k + 1) hl hl').injective he))
        · apply Prod.ext
          · funext v
            by_cases hz : k = 0
            · subst k
              obtain ⟨v, rfl⟩ := (finCongr p0.symm).surjective v
              change M.weight first (E 1 hl hl' (b, i)) (Fin.cast p0.symm v) =
                -(M.weight first (E 1 hl hl' (b, j)) (Fin.cast p0.symm v))
              rw [wFirst, wFirst]
              have hz' : N.weight first i z = -N.weight first j z := congrFun hw z
              rw [hz']
              ring
            · obtain ⟨⟨a, v⟩, rfl⟩ := (E k (by omega) (by omega)).surjective v
              change M.weight ⟨k, by omega⟩ (E (k + 1) hl hl' (b, i)) (E k (by omega) (by omega) (a, v)) =
                -(M.weight ⟨k, by omega⟩ (E (k + 1) hl hl' (b, j)) (E k (by omega) (by omega) (a, v)))
              rw [wMid ⟨k, by omega⟩ (Nat.pos_of_ne_zero hz) hk b a i v,
                wMid ⟨k, by omega⟩ (Nat.pos_of_ne_zero hz) hk b a j v]
              by_cases he : b = a
              · simpa only [if_pos he] using congrFun hw v
              · simp [he]
          · change M.bias ⟨k, by omega⟩ (E (k + 1) hl hl' (b, i)) =
              -(M.bias ⟨k, by omega⟩ (E (k + 1) hl hl' (b, j)))
            rw [bHidden ⟨k, by omega⟩ hk b i, bHidden ⟨k, by omega⟩ hk b j]
            exact hb
    have admExists {d : ℕ} (P : ReLUNet d D) (l : Fin (D + 2)) :
        ∃ I, P.admissible l.val I := by
      obtain ⟨l, hlt⟩ := l
      cases l with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
        by_cases hk : k < D
        · let i : Fin (P.p (k + 1)) := ⟨0, P.positiveWidth ⟨k + 1, hlt⟩⟩
          refine ⟨{i}, ?_⟩
          simp [ReLUNet.admissible, hk]
        · exact ⟨Finset.univ, by simp [ReLUNet.admissible, hk]⟩
    let vals {d : ℕ} (P : ReLUNet d D) (k : Fin (D + 1)) : Set ℝ :=
      {a | ∃ I J, P.admissible (k.val + 1) I ∧ P.admissible k.val J ∧ a = P.submatrixNorm k I J}
    have valsNE {d : ℕ} (P : ReLUNet d D) (k : Fin (D + 1)) : (vals P k).Nonempty := by
      obtain ⟨I, hI⟩ := admExists P ⟨k.val + 1, by have := k.isLt; omega⟩
      obtain ⟨J, hJ⟩ := admExists P ⟨k.val, by have := k.isLt; omega⟩
      exact ⟨_, I, J, hI, hJ, rfl⟩
    have valsBdd {d : ℕ} (P : ReLUNet d D) (k : Fin (D + 1)) : BddAbove (vals P k) := by
      let f : Finset (Fin (P.p (k.val + 1))) × Finset (Fin (P.p k.val)) → ℝ :=
        fun ij => P.submatrixNorm k ij.1 ij.2
      apply ((Set.toFinite (Set.range f)).subset ?_).bddAbove
      rintro a ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have subLe {d : ℕ} (P : ReLUNet d D) (k : Fin (D + 1)) (I J)
        (hI : P.admissible (k.val + 1) I) (hJ : P.admissible k.val J) :
        P.submatrixNorm k I J ≤ P.layerSSNP k :=
      le_csSup (valsBdd P k) (show P.submatrixNorm k I J ∈ vals P k from ⟨I, J, hI, hJ, rfl⟩)
    have layerNonneg {d : ℕ} (P : ReLUNet d D) (k : Fin (D + 1)) : 0 ≤ P.layerSSNP k := by
      obtain ⟨a, I, J, hI, hJ, rfl⟩ := valsNE P k
      apply le_trans _ (subLe P k I J hI hJ)
      unfold ReLUNet.submatrixNorm
      split <;> first | exact le_rfl | exact norm_nonneg _
    have sumSupport {α : Type} [Fintype α] (J : Finset α) (f : α → ℝ)
        (hf : ∀ j, j ∉ J → f j = 0) : (∑ j ∈ J, f j) = ∑ j, f j :=
      Finset.sum_subset (fun _ _ => Finset.mem_univ _) (fun j _ hj => hf j hj)
    have energyIff {d : ℕ} (P : ReLUNet d D) (k : Fin (D + 1))
        (I : Finset (Fin (P.p (k.val + 1)))) (J : Finset (Fin (P.p k.val)))
        (C : ℝ) (hC : 0 ≤ C) : P.submatrixNorm k I J ≤ C ↔
          ∀ v : Fin (P.p k.val) → ℝ, (∀ j, j ∉ J → v j = 0) →
            (∑ i ∈ I, (∑ j, P.weight k i j * v j) ^ 2) ≤ C ^ 2 * ∑ j, (v j) ^ 2 := by
      by_cases hem : I = ∅ ∨ J = ∅
      · rw [ReLUNet.submatrixNorm, if_pos hem]
        refine ⟨fun _ v hv => ?_, fun _ => hC⟩
        rcases hem with hI | hJ
        · rw [hI]
          simp only [Finset.sum_empty]
          positivity
        · have hz (j : Fin (P.p k.val)) : v j = 0 := hv j (by simp [hJ])
          simp [hz]
      rw [ReLUNet.submatrixNorm, if_neg hem]
      let U := {j // j ∈ J}
      let V := {i // i ∈ I}
      let T : EuclideanSpace ℝ U →L[ℝ] EuclideanSpace ℝ V :=
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((P.weight k).submatrix (fun i : V => i.val) (fun j : U => j.val)))
      change ‖T‖ ≤ C ↔ _
      have norms (y : EuclideanSpace ℝ U) (v : Fin (P.p k.val) → ℝ)
          (hv : ∀ j, j ∉ J → v j = 0) (he : ∀ j : U, y.ofLp j = v j.val) :
          ‖T y‖ ^ 2 = (∑ i ∈ I, (∑ j, P.weight k i j * v j) ^ 2) ∧
          ‖y‖ ^ 2 = ∑ j, (v j) ^ 2 := by
        have hy (i : V) : (T y).ofLp i = ∑ j, P.weight k i.val j * v j := by
          change ((Matrix.toEuclideanLin ((P.weight k).submatrix
            (fun i : V => i.val) (fun j : U => j.val))) y).ofLp i = _
          rw [Matrix.ofLp_toEuclideanLin_apply]
          change (∑ j : U, P.weight k i.val j.val * y.ofLp j) = _
          simp only [he]
          exact (Finset.sum_subtype J (fun _ => Iff.rfl) (fun j => P.weight k i.val j * v j)).symm.trans
            (sumSupport J _ (fun j hj => by rw [hv j hj, mul_zero]))
        constructor
        · simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, hy]
          exact (Finset.sum_subtype I (fun _ => Iff.rfl) (fun i => (∑ j, P.weight k i j * v j) ^ 2)).symm
        · simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, he]
          exact (Finset.sum_subtype J (fun _ => Iff.rfl) (fun j => (v j) ^ 2)).symm.trans
            (sumSupport J _ (fun j hj => by rw [hv j hj]; norm_num))
      constructor
      · intro h v hv
        let y : EuclideanSpace ℝ U := WithLp.toLp 2 (fun j : U => v j.val)
        obtain ⟨hTy, hy⟩ := norms y v hv (fun _ => rfl)
        have hn : ‖T y‖ ≤ C * ‖y‖ := (T.le_opNorm y).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
        rw [← hTy, ← hy, ← mul_pow]
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).2 hn
      · intro h
        apply T.opNorm_le_bound hC
        intro y
        let v : Fin (P.p k.val) → ℝ := fun j => if hj : j ∈ J then y.ofLp ⟨j, hj⟩ else 0
        have hv (j) (hj : j ∉ J) : v j = 0 := by simp [v, hj]
        obtain ⟨hTy, hy⟩ := norms y v hv (fun j => by simp [v, j.property])
        apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1
        rw [mul_pow, hTy, hy]
        exact h v hv
    have branchEnergy (k : Fin (D + 1))
        (I : Fin 3 → Finset (Fin (N.p (k.val + 1)))) (J : Fin 3 → Finset (Fin (N.p k.val)))
        (hI : ∀ b, N.admissible (k.val + 1) (I b)) (hJ : ∀ b, N.admissible k.val (J b))
        (b : Fin 3) (v : Fin (N.p k.val) → ℝ) (hv : ∀ j, j ∉ J b → v j = 0) :
        (∑ i ∈ I b, (∑ j, N.weight k i j * v j) ^ 2) ≤
          (N.layerSSNP k) ^ 2 * ∑ j, (v j) ^ 2 :=
      (energyIff N k (I b) (J b) _ (layerNonneg N k)).mp (subLe N k (I b) (J b) (hI b) (hJ b)) v hv
    have layerOfEnergy (k : Fin (D + 1)) (a : ℝ) (ha : 0 ≤ a)
        (h : ∀ (I : Finset (Fin (M.p (k.val + 1)))) (J : Finset (Fin (M.p k.val))),
          M.admissible (k.val + 1) I → M.admissible k.val J →
          ∀ v : Fin (M.p k.val) → ℝ, (∀ j, j ∉ J → v j = 0) →
            (∑ i ∈ I, (∑ j, M.weight k i j * v j) ^ 2) ≤ a ^ 2 * ∑ j, (v j) ^ 2) :
        M.layerSSNP k ≤ a := by
      apply csSup_le (valsNE M k)
      rintro _ ⟨I, J, hI, hJ, rfl⟩
      exact (energyIff M k I J a ha).mpr (h I J hI hJ)
    have fullSquare (l : ℕ) (hl : 0 < l) (hl' : l ≤ D) (v : Fin (p l) → ℝ) :
        (∑ j, (v j) ^ 2) = ∑ b, ∑ j, (v (E l hl hl' (b, j))) ^ 2 := by
      rw [← Equiv.sum_comp (E l hl hl'), Fintype.sum_prod_type]
    have firstLe : M.layerSSNP first ≤ (Real.sqrt 3 / 2) * N.layerSSNP first := by
      apply layerOfEnergy first _ (mul_nonneg (by positivity) (layerNonneg N first))
      intro I J hI _ v _
      change (∑ i ∈ I, (∑ j : Fin (p 0), M.weight first i j * v j) ^ 2) ≤ _
      let IR := mask 1 (by omega) hD I
      let JC : Fin 3 → Finset (Fin (N.p 0)) := fun _ => Finset.univ
      have hb := branchEnergy first IR JC (admitMask 1 (by omega) hD I hI) (fun _ => rfl)
      have H := (three_branch_layer_norm_bounds_61a7c4e5 (N.weight first) _
        (layerNonneg N first) IR JC hb).2.1 z zUnique (fun _ => rfl)
          (fun j => v (Fin.cast p0.symm j))
      have hs : (∑ j : Fin 2, (v (Fin.cast p0.symm j)) ^ 2) = ∑ j, (v j) ^ 2 :=
        Equiv.sum_comp (finCongr p0.symm) (fun j => (v j) ^ 2)
      rw [hs] at H
      refine le_of_eq_of_le (sumMask 1 (by omega) hD I (fun i => (∑ j, M.weight first i j * v j) ^ 2)) ?_
      simpa only [← sumFirst] using H
    have midLe (k : Fin (D + 1)) (hk : 0 < k.val) (hk' : k.val < D) :
        M.layerSSNP k ≤ N.layerSSNP k := by
      apply layerOfEnergy k _ (layerNonneg N k)
      intro I J hI hJ v hv
      let IR := mask (k.val + 1) (by omega) (by omega) I
      let JC := mask k.val hk (by omega) J
      let u : Fin 3 → Fin (N.p k.val) → ℝ := fun b j => v (E k.val hk (by omega) (b, j))
      have hu (b j) (hj : j ∉ JC b) : u b j = 0 :=
        hv _ (fun he => hj ((memMask k.val hk (by omega) J b j).mpr he))
      have hb := branchEnergy k IR JC
        (admitMask (k.val + 1) (by omega) (by omega) I hI) (admitMask k.val hk (by omega) J hJ)
      have H := (three_branch_layer_norm_bounds_61a7c4e5 (N.weight k) _
        (layerNonneg N k) IR JC hb).1 u hu
      refine le_of_eq_of_le (sumMask (k.val + 1) (by omega) (by omega) I
        (fun i => (∑ j, M.weight k i j * v j) ^ 2)) ?_
      rw [fullSquare k.val hk (by omega) v]
      simp only [sumMid k hk hk']
      exact H
    have lastLe : M.layerSSNP last ≤ (2 * Real.sqrt 3) * N.layerSSNP last := by
      apply layerOfEnergy last _ (mul_nonneg (by positivity) (layerNonneg N last))
      intro I J hI hJ v hv
      let IR : Fin 3 → Finset (Fin (N.p (D + 1))) := fun _ => Finset.univ
      let JC := mask D (by omega) le_rfl J
      let u : Fin 3 → Fin (N.p D) → ℝ := fun b j => v (E D (by omega) le_rfl (b, j))
      have hu (b j) (hj : j ∉ JC b) : u b j = 0 :=
        hv _ (fun he => hj ((memMask D (by omega) le_rfl J b j).mpr he))
      have hb := branchEnergy last IR JC
        (fun _ => by change N.admissible (D + 1) Finset.univ; simp [ReLUNet.admissible])
        (admitMask D (by omega) le_rfl J hJ)
      have H := (three_branch_layer_norm_bounds_61a7c4e5 (N.weight last) _
        (layerNonneg N last) IR JC hb).2.2 o oUnique (fun _ => rfl) u hu
      let r : Fin (p (D + 1)) := Fin.cast pL.symm 0
      have hr (i : Fin (p (D + 1))) : i = r :=
        (finCongr pL).injective (Subsingleton.elim _ _)
      have hfull : I = {r} := by
        change M.admissible (D + 1) I at hI
        simp [ReLUNet.admissible] at hI
        rw [hI]
        ext i
        simp [hr i]
      rw [hfull, Finset.sum_singleton, sumLast, fullSquare D (by omega) le_rfl v]
      exact H
    have hne : first ≠ last := by
      intro h
      have h' : 0 = D := congrArg Fin.val h
      omega
    let scale (k : Fin (D + 1)) : ℝ :=
      (if k = first then Real.sqrt 3 / 2 else 1) * (if k = last then 2 * Real.sqrt 3 else 1)
    have hscale (k : Fin (D + 1)) : M.layerSSNP k ≤ scale k * N.layerSSNP k := by
      by_cases hf : k = first
      · subst k
        simpa [scale, hne] using firstLe
      by_cases hl : k = last
      · subst k
        simpa [scale, hne.symm] using lastLe
      have hk : 0 < k.val := by
        by_contra! h
        exact hf (Fin.eq_of_val_eq (by change k.val = 0; omega))
      have hk' : k.val < D := by
        have hlt := k.isLt
        by_contra! h
        exact hl (Fin.eq_of_val_eq (by change k.val = D; omega))
      simpa [scale, hf, hl] using midLe k hk hk'
    have hprod : (∏ k, scale k) = 3 := by
      dsimp only [scale]
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
      simp only [Finset.mem_univ, if_true]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    unfold ReLUNet.ssnp
    calc
      (∏ k, M.layerSSNP k) ≤ ∏ k, scale k * N.layerSSNP k :=
        Finset.prod_le_prod (fun k _ => layerNonneg M k) (fun k _ => hscale k)
      _ = 3 * ∏ k, N.layerSSNP k := by rw [Finset.prod_mul_distrib, hprod]
  · intro x
    let t : Fin 3 → ℝ := ![(x 0 + x 1) / 2, x 0 / 2, x 1 / 2]
    have hh (k : ℕ) (hk : k ≤ D) (hp : 0 < k) (b : Fin 3) (i : Fin (N.p k)) :
        M.hiddenEval x k hk (E k hp hk (b, i)) = N.hiddenEval ![t b] k hk i := by
      induction k with
      | zero => omega
      | succ k ih =>
        simp only [ReLUNet.hiddenEval]
        simp only [ReLUNet.affine, bHidden (⟨k, by omega⟩ : Fin (D + 1)) (by change k < D; omega) b i]
        congr 2
        by_cases hz : k = 0
        · subst k
          change (∑ j, M.weight first (E 1 (by omega) (by omega) (b, i)) j *
              M.hiddenEval x 0 (by omega) j) = _
          rw [sumFirst]
          have hx (j : Fin 2) : M.hiddenEval x 0 (by omega) (Fin.cast p0.symm j) = x j := by
            simp [ReLUNet.hiddenEval]
          rw [hx, hx]
          rw [Finset.sum_eq_single z]
          · change N.weight first i z * t b = N.weight first i z * N.hiddenEval ![t b] 0 (by omega) z
            simp [ReLUNet.hiddenEval, z, Fin.cast_cast]
          · intro j _ hj
            exact (hj (zUnique j)).elim
          · simp
        · rw [sumMid ⟨k, by omega⟩ (Nat.pos_of_ne_zero hz) (by change k < D; omega) _ b i]
          apply Finset.sum_congr rfl
          intro j _
          rw [ih (by omega) (by omega) j]
    have hread : M.eval x = ∑ b, c b * N.eval ![t b] := by
      unfold ReLUNet.eval ReLUNet.affine
      change (∑ j, M.weight last _ j * M.hiddenEval x D le_rfl j) + M.bias last _ = _
      rw [sumLast, bLast, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b _
      rw [← mul_add]
      simp only [hh D le_rfl (by omega) b]
      rfl
    rw [hread]
    simp [Fin.sum_univ_succ, c, t] <;> ring
  /- @proof-region region.target-node.session.ef61d5f97421196d end -/

end Statlib.Imported
