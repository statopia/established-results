import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Vocabulary
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.Base
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ProvedNodes.Node_2468751210_50ce69fe_81a6cae9
import ProverJobs.job_7e62663a_2faa_4cd4_9ea3_13cd91bc67a6.ProvedNodes.Node_684569896_b32eee8d_fe4cac4b

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem same_input_ssnp_sum_60bce01f : ∀ (d H : ℕ) (hd : 0 < d) (hH : 0 < H)
    {ι : Type*} (F : Finset ι) (N : ↥F → ReLUNet d H) (W : ↥F → ℕ)
    (hW : ∀ (j : ↥F) (k : Fin (H + 2)), (N j).p k.val ≤ W j),
    ∃ M : ReLUNet d H,
      (∀ k : Fin (H + 2), M.p k.val ≤ max d (max 1 (F.attach.sum W))) ∧
      (∀ x : Fin d → ℝ, M.eval x = F.attach.sum (fun j => (N j).eval x)) ∧
      M.ssnp ≤ F.attach.sum (fun j => (N j).ssnp) := by
  /- @proof-region region.target-node.session.415caf5c75f7c5f0 begin -/
  classical
  intro d H hd hH ι F N W hW
  have hbound (A : ReLUNet d H) (k : Fin (H + 1)) :
      BddAbove {a : ℝ | ∃ (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val))),
        A.admissible (k.val + 1) I ∧ A.admissible k.val J ∧ a = A.submatrixNorm k I J} := by
    apply Set.Finite.bddAbove
    apply Set.Finite.subset (Set.finite_range (fun IJ : Finset (Fin (A.p (k.val + 1))) ×
      Finset (Fin (A.p k.val)) => A.submatrixNorm k IJ.1 IJ.2))
    rintro a ⟨I, J, _, _, rfl⟩
    exact ⟨(I, J), rfl⟩
  have hselect (A : ReLUNet d H) (k : Fin (H + 1))
      (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val)))
      (hi : A.admissible (k.val + 1) I) (hj : A.admissible k.val J) :
      A.submatrixNorm k I J ≤ A.layerSSNP k :=
    le_csSup (hbound A k) ⟨I, J, hi, hj, rfl⟩
  have hadm (A : ReLUNet d H) (n : ℕ) (i : Fin (A.p n)) :
      ∃ I : Finset (Fin (A.p n)), i ∈ I ∧ A.admissible n I := by
    cases n with
    | zero => exact ⟨Finset.univ, Finset.mem_univ _, rfl⟩
    | succ n =>
      by_cases hn : n < H
      · refine ⟨{i}, by simp, ?_⟩
        simp only [ReLUNet.admissible, dif_pos hn]
        intro a b ha hb hab
        simp only [Finset.mem_singleton] at ha hb
        exact (hab (ha.trans hb.symm)).elim
      · exact ⟨Finset.univ, Finset.mem_univ _, by simp [ReLUNet.admissible, hn]⟩
  have hnsub (A : ReLUNet d H) (k : Fin (H + 1))
      (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val))) :
      0 ≤ A.submatrixNorm k I J := by
    unfold ReLUNet.submatrixNorm
    split <;> positivity
  have hnlayer (A : ReLUNet d H) (k : Fin (H + 1)) : 0 ≤ A.layerSSNP k := by
    obtain ⟨I, _, hi⟩ := hadm A (k.val + 1) ⟨0, A.positiveWidth ⟨k.val + 1, by omega⟩⟩
    obtain ⟨J, _, hj⟩ := hadm A k.val ⟨0, A.positiveWidth ⟨k.val, by omega⟩⟩
    exact (hnsub A k I J).trans (hselect A k I J hi hj)
  have hnprod (A : ReLUNet d H) : 0 ≤ A.ssnp :=
    Finset.prod_nonneg (fun k _ => hnlayer A k)
  have hlayer_le (A : ReLUNet d H) (k : Fin (H + 1)) (r : ℝ)
      (hr : ∀ I J, A.admissible (k.val + 1) I → A.admissible k.val J →
        A.submatrixNorm k I J ≤ r) : A.layerSSNP k ≤ r := by
    obtain ⟨I, _, hi⟩ := hadm A (k.val + 1) ⟨0, A.positiveWidth ⟨k.val + 1, by omega⟩⟩
    obtain ⟨J, _, hj⟩ := hadm A k.val ⟨0, A.positiveWidth ⟨k.val, by omega⟩⟩
    unfold ReLUNet.layerSSNP
    refine csSup_le ?_ ?_
    · exact ⟨A.submatrixNorm k I J, I, J, hi, hj, rfl⟩
    
    · rintro _ ⟨I', J', hi', hj', rfl⟩
      exact hr I' J' hi' hj'
  have hop (A : ReLUNet d H) (k : Fin (H + 1))
      (I : Finset (Fin (A.p (k.val + 1)))) (J : Finset (Fin (A.p k.val))) :
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        ((A.weight k).submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val)))‖ =
          A.submatrixNorm k I J := by
    unfold ReLUNet.submatrixNorm
    split
    next he =>
      have heq : (A.weight k).submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val) = 0 := by
        ext i j
        rcases he with hi | hj
        · exact (Finset.notMem_empty i.val (hi ▸ i.property)).elim
        · exact (Finset.notMem_empty j.val (hj ▸ j.property)).elim
      rw [heq, map_zero, map_zero, norm_zero]
    next => rfl
  have hconst (A : ReLUNet d H) (hz : A.ssnp = 0) (x y : Fin d → ℝ) :
      A.eval x = A.eval y := by
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hz
    have hw : A.weight k = 0 := by
      ext i j
      obtain ⟨I, hi, hI⟩ := hadm A (k.val + 1) i
      obtain ⟨J, hj, hJ⟩ := hadm A k.val j
      have hz' := le_antisymm ((hselect A k I J hI hJ).trans (le_of_eq hk)) (hnsub A k I J)
      have he := norm_eq_zero.mp ((hop A k I J).trans hz')
      have hzM : (A.weight k).submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val) = 0 := by
        apply Matrix.toEuclideanLin.injective
        rw [map_zero]
        exact congrArg (fun f : EuclideanSpace ℝ ↥J →L[ℝ] EuclideanSpace ℝ ↥I => f.toLinearMap) he
      exact congrFun (congrFun hzM ⟨i, hi⟩) ⟨j, hj⟩
    have ha (z z' : Fin (A.p k.val) → ℝ) : A.affine k z = A.affine k z' := by
      funext i
      change (∑ j, A.weight k i j * z j) + A.bias k i =
        (∑ j, A.weight k i j * z' j) + A.bias k i
      simp [hw]
    have hh : ∀ (n : ℕ) (hn : n ≤ H), k.val < n → A.hiddenEval x n hn = A.hiddenEval y n hn := by
      intro n
      induction n with
      | zero => omega
      | succ n ih =>
        intro hn hkn
        simp only [ReLUNet.hiddenEval]
        by_cases he : k.val = n
        · subst n
          have h := ha (A.hiddenEval x k.val (by omega)) (A.hiddenEval y k.val (by omega))
          exact congrArg (fun u i => max (u i) 0) h
        · rw [ih (by omega) (by omega)]
    unfold ReLUNet.eval
    by_cases hkH : k.val = H
    · have he' : k = (⟨H, Nat.lt_succ_self H⟩ : Fin (H + 1)) := Fin.ext hkH
      subst k
      exact congrFun (ha _ _) _
    · rw [hh H le_rfl (by omega)]
  let P := F.attach.filter (fun j => 0 < (N j).ssnp)
  have hpos (j : ↥P) : 0 < (N j.val).ssnp := (Finset.mem_filter.mp j.property).2
  choose B hBp hBe hB0 hBH hBi using fun j : ↥P =>
    positive_ssnp_balance_50ce69fe d H hd hH (N j.val) (hpos j)
  let Q := F.attach.filter (fun j => ¬ 0 < (N j).ssnp)
  let c : ℝ := Q.sum (fun j => (N j).eval 0)
  let S : ℝ := ∑ j : ↥P, (N j.val).ssnp
  have hS : S = F.attach.sum (fun j => (N j).ssnp) := by
    change (∑ j : ↥P, (N j.val).ssnp) = _
    rw [← Finset.sum_subtype P (fun _ => Iff.rfl) (fun j => (N j).ssnp)]
    unfold P
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    · next hj => exact (le_antisymm (le_of_not_gt hj) (hnprod (N j))).symm
  have hSn : 0 ≤ S := Finset.sum_nonneg (fun j _ => hnprod (N j.val))
  have hsum (x : Fin d → ℝ) : (∑ j : ↥P, (B j).eval x) + c =
      F.attach.sum (fun j => (N j).eval x) := by
    simp only [hBe]
    rw [← Finset.sum_subtype P (fun _ => Iff.rfl) (fun j => (N j).eval x)]
    change P.sum _ + Q.sum _ = _
    unfold P Q
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : 0 < (N j).ssnp
    · simp [hj]
    · simpa [hj] using (hconst (N j) (le_antisymm (le_of_not_gt hj) (hnprod (N j))) 0 x)
  by_cases hP : Nonempty ↥P
  · letI : Nonempty ↥P := hP
    let D (n : ℕ) := Σ j : ↥P, Fin ((B j).p n)
    let p (n : ℕ) := if n = 0 then d else if n = H + 1 then 1 else Fintype.card (D n)
    have p0 : p 0 = d := by simp [p]
    have pH : p (H + 1) = 1 := by simp [p]
    have pp (k : Fin (H + 2)) : 0 < p k.val := by
      unfold p
      split
      · exact hd
      · split
        · omega
        · let j : ↥P := Classical.choice hP
          exact Fintype.card_pos_iff.mpr ⟨⟨j, ⟨0, (B j).positiveWidth k⟩⟩⟩
    have hpW (k : Fin (H + 2)) : p k.val ≤ max d (max 1 (F.attach.sum W)) := by
      unfold p
      split
      · exact le_max_left _ _
      · split
        · exact (le_max_left 1 _).trans (le_max_right _ _)
        · apply le_trans ?_ ((le_max_right 1 _).trans (le_max_right d _))
          change Fintype.card (Σ j : ↥P, Fin ((B j).p k.val)) ≤ _
          simp only [Fintype.card_sigma, Fintype.card_fin]
          calc
            (∑ j : ↥P, (B j).p k.val) ≤ ∑ j : ↥P, W j.val :=
              Finset.sum_le_sum (fun j _ => (le_of_eq (hBp j k)).trans (hW j.val k))
            _ = P.sum W := (Finset.sum_subtype P (fun _ => Iff.rfl) W).symm
            _ ≤ F.attach.sum W := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    let e (n : ℕ) (hn : n ≠ 0) (hn' : n ≠ H + 1) : Fin (p n) ≃ D n :=
      (Fin.castOrderIso (show p n = Fintype.card (D n) by simp [p, hn, hn'])).toEquiv.trans
        (Fintype.equivFin (D n)).symm
    let e0 (j : ↥P) : Fin (p 0) ≃ Fin ((B j).p 0) :=
      (Fin.castOrderIso (p0.trans (B j).inputWidth.symm)).toEquiv
    let out (j : ↥P) : Fin ((B j).p (H + 1)) := Fin.cast (B j).outputWidth.symm 0
    let w (k : Fin (H + 1)) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
      if hk : k.val = H then
        fun _ v =>
          let jv := e k.val (by omega) (by omega) v
          (B jv.1).weight k (Fin.cast (congrArg (B jv.1).p (congrArg (· + 1) hk).symm) (out jv.1)) jv.2
      else
        let er := e (k.val + 1) (by omega) (by omega)
        if h0 : k.val = 0 then
          fun u v =>
            let ju := er u
            (B ju.1).weight k ju.2 (Fin.cast (congrArg (B ju.1).p h0.symm)
              (e0 ju.1 (Fin.cast (congrArg p h0) v)))
        else
          (Matrix.blockDiagonal' (fun j : ↥P => (B j).weight k)).submatrix er
            (e k.val h0 (by omega))
    let b (k : Fin (H + 1)) : Fin (p (k.val + 1)) → ℝ :=
      if hk : k.val = H then
        fun _ => (∑ j : ↥P, (B j).bias k
          (Fin.cast (congrArg (B j).p (congrArg (· + 1) hk).symm) (out j))) + c
      else fun u => let ju := e (k.val + 1) (by omega) (by omega) u; (B ju.1).bias k ju.2
    let M : ReLUNet d H := ⟨p, p0, pH, pp, w, b⟩
    let k0 : Fin (H + 1) := 0
    let kH : Fin (H + 1) := Fin.last H
    have hw0 (u : Fin (p 1)) (v : Fin (p 0)) :
        M.weight k0 u v =
          (B (e 1 (by omega) (by omega) u).1).weight k0
            (e 1 (by omega) (by omega) u).2
            (e0 (e 1 (by omega) (by omega) u).1 v) := by
      change w k0 u v = _
      unfold w
      rw [dif_neg (show k0.val ≠ H from Nat.ne_of_lt hH)]
      rw [dif_pos (show k0.val = 0 from rfl)]
      rfl
    have hwH (u : Fin (p (H + 1))) (v : Fin (p H)) :
        M.weight kH u v = (B (e H (by omega) (by omega) v).1).weight kH
          (out (e H (by omega) (by omega) v).1) (e H (by omega) (by omega) v).2 := by
      change w kH u v = _
      unfold w
      rw [dif_pos (show kH.val = H from rfl)]
      rfl
    have hwm (k : Fin (H + 1)) (h0 : k.val ≠ 0) (hh : k.val < H) :
        M.weight k = (Matrix.blockDiagonal' (fun j : ↥P => (B j).weight k)).submatrix
          (e (k.val + 1) (by omega) (by omega)) (e k.val h0 (by omega)) := by
      change w k = _
      unfold w
      rw [dif_neg (Nat.ne_of_lt hh), dif_neg h0]
    have hbm (k : Fin (H + 1)) (hh : k.val < H) (j : ↥P) (u : Fin ((B j).p (k.val + 1))) :
        M.bias k ((e (k.val + 1) (by omega) (by omega)).symm ⟨j, u⟩) = (B j).bias k u := by
      change b k _ = _
      unfold b
      rw [dif_neg (Nat.ne_of_lt hh)]
      exact congrArg (fun z : D (k.val + 1) => (B z.1).bias k z.2)
        ((e (k.val + 1) (by omega) (by omega)).apply_symm_apply ⟨j, u⟩)
    have hbH (u : Fin (p (H + 1))) :
        M.bias kH u = (∑ j : ↥P, (B j).bias kH (out j)) + c := by
      change b kH u = _
      unfold b
      rw [dif_pos (show kH.val = H from rfl)]
      rfl
    let emb (n : ℕ) (hn : n ≠ 0) (hn' : n ≠ H + 1) (j : ↥P) (i : Fin ((B j).p n)) : Fin (p n) :=
      (e n hn hn').symm ⟨j, i⟩
    have hemb (n : ℕ) (hn : n ≠ 0) (hn' : n ≠ H + 1) (j : ↥P) (i : Fin ((B j).p n)) :
        e n hn hn' (emb n hn hn' j i) = ⟨j, i⟩ := (e n hn hn').apply_symm_apply _
    have hw0' (j : ↥P) (i : Fin ((B j).p 1)) (v : Fin (p 0)) :
        M.weight k0 (emb 1 (by omega) (by omega) j i) v = (B j).weight k0 i (e0 j v) := by
      rw [hw0]
      exact congrArg (fun z : D 1 => (B z.1).weight k0 z.2 (e0 z.1 v)) (hemb 1 (by omega) (by omega) j i)
    have hwH' (u : Fin (p (H + 1))) (j : ↥P) (v : Fin ((B j).p H)) :
        M.weight kH u (emb H (by omega) (by omega) j v) = (B j).weight kH (out j) v := by
      rw [hwH]
      exact congrArg (fun z : D H => (B z.1).weight kH (out z.1) z.2) (hemb H (by omega) (by omega) j v)
    have hwm' (k : Fin (H + 1)) (h0 : k.val ≠ 0) (hh : k.val < H)
        (j l : ↥P) (i : Fin ((B j).p (k.val + 1))) (v : Fin ((B l).p k.val)) :
        M.weight k (emb (k.val + 1) (by omega) (by omega) j i) (emb k.val h0 (by omega) l v) =
          (Matrix.blockDiagonal' (fun j : ↥P => (B j).weight k)) ⟨j, i⟩ ⟨l, v⟩ := by
      rw [hwm k h0 hh]
      change (Matrix.blockDiagonal' (fun j : ↥P => (B j).weight k))
        (e (k.val + 1) (by omega) (by omega) (emb (k.val + 1) (by omega) (by omega) j i))
        (e k.val h0 (by omega) (emb k.val h0 (by omega) l v)) = _
      rw [hemb (k.val + 1) (by omega) (by omega) j i, hemb k.val h0 (by omega) l v]
    have hh (x : Fin d → ℝ) : ∀ (n : ℕ) (hn : n ≤ H) (h0 : n ≠ 0)
        (j : ↥P) (i : Fin ((B j).p n)),
        M.hiddenEval x n hn (emb n h0 (by omega) j i) = (B j).hiddenEval x n hn i := by
      intro n
      induction n with
      | zero => intro _ h0; exact (h0 rfl).elim
      | succ n ih =>
        intro hn h0 j i
        simp only [ReLUNet.hiddenEval]
        congr 1
        change (∑ v : Fin (p n), M.weight ⟨n, by omega⟩ (emb (n + 1) h0 (by omega) j i) v *
            M.hiddenEval x n (by omega) v) + M.bias ⟨n, by omega⟩ (emb (n + 1) h0 (by omega) j i) =
          (∑ v : Fin ((B j).p n), (B j).weight ⟨n, by omega⟩ i v * (B j).hiddenEval x n (by omega) v) +
            (B j).bias ⟨n, by omega⟩ i
        have hb : M.bias ⟨n, by omega⟩ (emb (n + 1) h0 (by omega) j i) =
            (B j).bias ⟨n, by omega⟩ i := hbm ⟨n, by omega⟩ (show n < H by omega) j i
        rw [hb]
        congr 1
        by_cases hn0 : n = 0
        · subst n
          change (∑ v : Fin (p 0), M.weight k0 (emb 1 (by omega) (by omega) j i) v *
              M.hiddenEval x 0 (Nat.zero_le H) v) = _
          simp only [hw0' j i]
          calc
            _ = ∑ v : Fin (p 0), (B j).weight k0 i (e0 j v) * (B j).hiddenEval x 0 (Nat.zero_le H) (e0 j v) := by
              apply Finset.sum_congr rfl
              intro v _
              rfl
            _ = _ := (e0 j).sum_comp (fun v => (B j).weight k0 i v * (B j).hiddenEval x 0 (Nat.zero_le H) v)
        · let en := e n hn0 (by omega)
          let g (v : Fin (p n)) := M.weight ⟨n, by omega⟩ (emb (n + 1) h0 (by omega) j i) v *
            M.hiddenEval x n (by omega) v
          change (∑ v, g v) = _
          rw [← en.symm.sum_comp g, Fintype.sum_sigma]
          calc
            _ = ∑ l : ↥P, if j = l then (∑ v : Fin ((B j).p n), (B j).weight ⟨n, by omega⟩ i v *
                (B j).hiddenEval x n (by omega) v) else 0 := by
              apply Finset.sum_congr rfl
              intro l _
              by_cases hjl : j = l
              · subst l
                rw [if_pos rfl]
                apply Finset.sum_congr rfl
                intro v _
                change M.weight ⟨n, by omega⟩ (emb (n + 1) h0 (by omega) j i)
                    (emb n hn0 (by omega) j v) * M.hiddenEval x n (by omega) (emb n hn0 (by omega) j v) = _
                rw [hwm' ⟨n, by omega⟩ hn0 (show n < H by omega), Matrix.blockDiagonal'_apply_eq, ih (by omega) hn0]
              · rw [if_neg hjl]
                apply Finset.sum_eq_zero
                intro v _
                change M.weight ⟨n, by omega⟩ (emb (n + 1) h0 (by omega) j i)
                    (emb n hn0 (by omega) l v) * M.hiddenEval x n (by omega) (emb n hn0 (by omega) l v) = _
                rw [hwm' ⟨n, by omega⟩ hn0 (show n < H by omega), Matrix.blockDiagonal'_apply_ne _ _ _ hjl, zero_mul]
            _ = _ := by rw [Finset.sum_ite_eq]; simp
    let sel (n : ℕ) (hn : n ≠ 0) (hn' : n ≠ H + 1) (I : Finset (Fin (p n))) (j : ↥P) :
        Finset (Fin ((B j).p n)) := Finset.univ.filter (fun i => emb n hn hn' j i ∈ I)
    have hsel (n : ℕ) (hn : n ≠ 0) (hn' : n ≠ H + 1) (I : Finset (Fin (p n)))
        (j : ↥P) (i : Fin ((B j).p n)) : i ∈ sel n hn hn' I j ↔ emb n hn hn' j i ∈ I := by
      simp [sel]
    let es (n : ℕ) (hn : n ≠ 0) (hn' : n ≠ H + 1) (I : Finset (Fin (p n))) :
        (Σ j : ↥P, ↥(sel n hn hn' I j)) ≃ ↥I := {
      toFun := fun z => ⟨emb n hn hn' z.1 z.2.val, (hsel n hn hn' I z.1 z.2.val).mp z.2.property⟩
      invFun := fun u =>
        let z := e n hn hn' u.val
        ⟨z.1, ⟨z.2, (hsel n hn hn' I z.1 z.2).mpr (by
          change (e n hn hn').symm (e n hn hn' u.val) ∈ I
          rw [Equiv.symm_apply_apply]
          exact u.property)⟩⟩
      left_inv := by
        rintro ⟨j, i, hi⟩
        let g (z : D n) (hz : (e n hn hn').symm z ∈ I) : Σ j : ↥P, ↥(sel n hn hn' I j) :=
          ⟨z.1, ⟨z.2, (hsel n hn hn' I z.1 z.2).mpr hz⟩⟩
        have hz' : (e n hn hn').symm (e n hn hn' (emb n hn hn' j i)) ∈ I := by
          rw [Equiv.symm_apply_apply]
          exact (hsel n hn hn' I j i).mp hi
        change g (e n hn hn' (emb n hn hn' j i)) hz' = ⟨j, ⟨i, hi⟩⟩
        have hg (z : D n) (hz : (e n hn hn').symm z ∈ I) (heq : z = ⟨j, i⟩) :
            g z hz = ⟨j, ⟨i, hi⟩⟩ := by subst z; rfl
        exact hg _ hz' (hemb n hn hn' j i)
      right_inv := by
        intro u
        apply Subtype.ext
        change (e n hn hn').symm (e n hn hn' u.val) = u.val
        exact (e n hn hn').symm_apply_apply _ }
    have hadm_sel (k : Fin (H + 1)) (hk : k.val < H)
        (I : Finset (Fin (p (k.val + 1)))) (hI : M.admissible (k.val + 1) I) (j : ↥P) :
        (B j).admissible (k.val + 1) (sel (k.val + 1) (by omega) (by omega) I j) := by
      simp only [ReLUNet.admissible, dif_pos hk] at hI ⊢
      intro i i' hi hi' hne hopp
      let u := emb (k.val + 1) (by omega) (by omega) j i
      let u' := emb (k.val + 1) (by omega) (by omega) j i'
      have huu : u ≠ u' := by
        intro heq
        have hs := (e (k.val + 1) (by omega) (by omega)).symm.injective heq
        cases hs
        exact hne rfl
      apply hI u u' ((hsel (k.val + 1) (by omega) (by omega) I j i).mp hi)
        ((hsel (k.val + 1) (by omega) (by omega) I j i').mp hi') huu
      have hwr : (B j).weight k i = -(B j).weight k i' := congrArg Prod.fst hopp
      have hbr : (B j).bias k i = -(B j).bias k i' := congrArg Prod.snd hopp
      apply Prod.ext
      · funext v
        change M.weight k u v = -M.weight k u' v
        by_cases h0 : k.val = 0
        · have heq : k = k0 := Fin.ext h0
          subst k
          change M.weight k0 (emb 1 (by omega) (by omega) j i) v =
            -M.weight k0 (emb 1 (by omega) (by omega) j i') v
          rw [hw0' j i, hw0' j i']
          exact congrFun hwr (e0 j v)
        · let en := e k.val h0 (by omega)
          obtain ⟨⟨l, z⟩, rfl⟩ := en.symm.surjective v
          change M.weight k u (emb k.val h0 (by omega) l z) = -M.weight k u' (emb k.val h0 (by omega) l z)
          change M.weight k (emb (k.val + 1) (by omega) (by omega) j i) _ =
            -M.weight k (emb (k.val + 1) (by omega) (by omega) j i') _
          rw [hwm' k h0 hk, hwm' k h0 hk]
          by_cases hj : j = l
          · subst l
            rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
            exact congrFun hwr z
          · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hj, Matrix.blockDiagonal'_apply_ne _ _ _ hj, neg_zero]
      · change M.bias k u = -M.bias k u'
        exact (hbm k hk j i).trans (hbr.trans (congrArg Neg.neg (hbm k hk j i').symm))
    refine ⟨M, hpW, ?_, ?_⟩
    · intro x
      rw [← hsum x]
      let u : Fin (p (H + 1)) := Fin.cast pH.symm 0
      change (∑ v : Fin (p H), M.weight kH u v * M.hiddenEval x H le_rfl v) + M.bias kH u = _
      rw [hbH]
      let g (v : Fin (p H)) := M.weight kH u v * M.hiddenEval x H le_rfl v
      change (∑ v, g v) + _ = _
      rw [← (e H (by omega) (by omega)).symm.sum_comp g, Fintype.sum_sigma, ← add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      change (∑ v : Fin ((B j).p H), M.weight kH u (emb H (by omega) (by omega) j v) *
        M.hiddenEval x H le_rfl (emb H (by omega) (by omega) j v)) + (B j).bias kH (out j) = _
      simp only [hwH', hh x H le_rfl (by omega)]
      rfl
    · let op {U V : Type} [Fintype U] [Fintype V] (A : Matrix U V ℝ) : ℝ :=
        ‖LinearMap.toContinuousLinearMap ((@Matrix.toEuclideanLin ℝ _ _ _ _ (Classical.decEq V)) A)‖
      have hop_eq {U V : Type} [Fintype U] [Fintype V] [dv : DecidableEq V] (A : Matrix U V ℝ) :
          ‖LinearMap.toContinuousLinearMap ((@Matrix.toEuclideanLin ℝ _ _ _ _ dv) A)‖ = op A :=
        congrArg (fun dec : DecidableEq V =>
          ‖LinearMap.toContinuousLinearMap ((@Matrix.toEuclideanLin ℝ _ _ _ _ dec) A)‖)
          (Subsingleton.elim dv (Classical.decEq V))
      have hreindex {U V U' V' : Type} [Fintype U] [Fintype V] [Fintype U'] [Fintype V']
          (A : Matrix U V ℝ) (er : U' ≃ U) (ec : V' ≃ V) (r : ℝ) (hr : 0 ≤ r)
          (ha : op A ≤ r) : op (A.submatrix er ec) ≤ r := by
        have hb := (euclidean_matrix_assembly_bounds_b32eee8d.{0,0,0,0,0,0,0,0,0,0,0} (T := Unit) (C := V) (R := Unit)
          (X := fun _ => Unit) (Y := fun _ => U)).1 (fun _ => A) (fun _ => r)
          (fun _ => hr) (fun _ => ha) U' V' (er.trans (Equiv.uniqueSigma (fun _ : Unit => U)).symm) ec
        rw [Fintype.sum_unique, Real.sqrt_sq hr] at hb
        exact hb
      have hadm_in (n : ℕ) (hn0 : n ≠ 0) (hnH : n ≤ H) (J : Finset (Fin (p n)))
          (hJ : M.admissible n J) (j : ↥P) : (B j).admissible n (sel n hn0 (by omega) J j) := by
        cases n with
        | zero => contradiction
        | succ n => exact hadm_sel ⟨n, by omega⟩ (show n < H by omega) J hJ j
      have hmid (k : Fin (H + 1)) (h0 : k.val ≠ 0) (hk : k.val < H) : M.layerSSNP k ≤ 1 := by
        apply hlayer_le
        intro I J hi hj
        rw [← hop M]
        let Ir := sel (k.val + 1) (by omega) (by omega) I
        let Jr := sel k.val h0 (by omega) J
        let Ab (t : ↥P) : Matrix ↥(Ir t) ↥(Jr t) ℝ :=
          ((B t).weight k).submatrix (fun i => i.val) (fun j => j.val)
        have hab (t : ↥P) : op (Ab t) ≤ 1 := by
          have he : op (Ab t) = (B t).submatrixNorm k (Ir t) (Jr t) := hop (B t) k _ _
          rw [he, ← hBi t k (by omega) hk]
          exact hselect (B t) k _ _ (hadm_sel k hk I hi t) (hadm_in k.val h0 (by omega) J hj t)
        let er := es (k.val + 1) (by omega) (by omega) I
        let ec := es k.val h0 (by omega) J
        have hmat : (M.weight k).submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val) =
            (Matrix.blockDiagonal' Ab).submatrix er.symm ec.symm := by
          ext u v
          obtain ⟨⟨t, i⟩, rfl⟩ := er.surjective u
          obtain ⟨⟨l, j⟩, rfl⟩ := ec.surjective v
          change M.weight k (emb (k.val + 1) (by omega) (by omega) t i.val)
            (emb k.val h0 (by omega) l j.val) =
              Matrix.blockDiagonal' Ab (er.symm (er ⟨t, i⟩)) (ec.symm (ec ⟨l, j⟩))
          rw [er.symm_apply_apply, ec.symm_apply_apply, hwm' k h0 hk]
          by_cases he : t = l
          · subst l
            rw [Matrix.blockDiagonal'_apply_eq, Matrix.blockDiagonal'_apply_eq]
            rfl
          · rw [Matrix.blockDiagonal'_apply_ne _ _ _ he, Matrix.blockDiagonal'_apply_ne _ _ _ he]
        rw [hmat, hop_eq]
        have hb := (euclidean_matrix_assembly_bounds_b32eee8d.{_,0,0,0,0,0,0,0,0,0,0} (T := ↥P) (C := Unit) (R := Unit)
          (X := fun t => ↥(Jr t)) (Y := fun t => ↥(Ir t))).2.1 Ab hab ↥I ↥J er.symm ec.symm
        have heq (dec dec' : DecidableEq ↥P) :
            @Matrix.blockDiagonal' ↥P (fun t => ↥(Ir t)) (fun t => ↥(Jr t)) ℝ dec _ Ab =
            @Matrix.blockDiagonal' ↥P (fun t => ↥(Ir t)) (fun t => ↥(Jr t)) ℝ dec' _ Ab := by
          rw [Subsingleton.elim dec dec']
        have hh' : op ((@Matrix.blockDiagonal' ↥P (fun t => ↥(Ir t)) (fun t => ↥(Jr t)) ℝ
          (Classical.decEq ↥P) _ Ab).submatrix er.symm ec.symm) ≤ 1 := hb
        have he' : Matrix.blockDiagonal' Ab = @Matrix.blockDiagonal' ↥P (fun t => ↥(Ir t))
            (fun t => ↥(Jr t)) ℝ (Classical.decEq ↥P) _ Ab :=
          heq (inferInstance : DecidableEq ↥P) (Classical.decEq ↥P)
        rw [he']
        exact hh'
      let full (U : Type) [Fintype U] : ↥(Finset.univ : Finset U) ≃ U :=
        ⟨Subtype.val, fun u => ⟨u, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩
      let r (t : ↥P) := Real.sqrt (N t.val).ssnp
      have hr (t : ↥P) : 0 ≤ r t := Real.sqrt_nonneg _
      have hrS : (∑ t : ↥P, (r t)^2) = S := by
        apply Finset.sum_congr rfl
        intro t _
        exact Real.sq_sqrt (hnprod (N t.val))
      have hb0 : M.layerSSNP k0 ≤ Real.sqrt S := by
        apply hlayer_le
        intro I J hi hj
        change J = Finset.univ at hj
        subst J
        rw [← hop M, hop_eq]
        let Ir := sel 1 (by omega) (by omega) I
        let A (t : ↥P) : Matrix ↥(Ir t) ↥(Finset.univ : Finset (Fin ((B t).p 0))) ℝ :=
          ((B t).weight k0).submatrix (fun u => u.val) (fun v => v.val)
        let ec (t : ↥P) := (e0 t).trans (full (Fin ((B t).p 0))).symm
        let Av (t : ↥P) := (A t).submatrix (Equiv.refl _) (ec t)
        have hav (t : ↥P) : op (Av t) ≤ r t := by
          apply hreindex (A t) _ _ _ (hr t)
          have he : op (A t) = (B t).submatrixNorm k0 (Ir t) Finset.univ := hop (B t) k0 _ _
          rw [he]
          exact (hselect (B t) k0 _ _ (hadm_sel k0 hH I hi t) rfl).trans (le_of_eq (hB0 t))
        let er := es 1 (by omega) (by omega) I
        let cv := full (Fin (p 0))
        have hmat : (M.weight k0).submatrix (fun u : ↥I => u.val)
            (fun v : ↥(Finset.univ : Finset (Fin (p 0))) => v.val) =
            (Matrix.of (fun (u : Σ t : ↥P, ↥(Ir t)) v => Av u.1 u.2 v)).submatrix er.symm cv := by
          ext u v
          obtain ⟨⟨t, i⟩, rfl⟩ := er.surjective u
          change M.weight k0 (emb 1 (by omega) (by omega) t i.val) v.val =
            (fun (u : Σ t : ↥P, ↥(Ir t)) v => Av u.1 u.2 v) (er.symm (er ⟨t, i⟩)) (cv v)
          rw [er.symm_apply_apply, hw0' t i.val]
          rfl
        change op ((M.weight k0).submatrix (fun u : ↥I => u.val)
          (fun v : ↥(Finset.univ : Finset (Fin (p 0))) => v.val)) ≤ Real.sqrt S
        rw [hmat, ← hrS]
        exact (euclidean_matrix_assembly_bounds_b32eee8d.{_,0,0,0,0,0,0,0,0,0,0}
          (T := ↥P) (C := Fin (p 0)) (R := Unit) (X := fun _ => Unit) (Y := fun t => ↥(Ir t))).1
          Av r hr hav ↥I _ er.symm cv
      have hbLast : M.layerSSNP kH ≤ Real.sqrt S := by
        apply hlayer_le
        intro I J hi hj
        have heI : I = Finset.univ := by
          change M.admissible (H + 1) I at hi
          simpa only [ReLUNet.admissible, dif_neg (Nat.lt_irrefl H)] using hi
        subst I
        rw [← hop M, hop_eq]
        let Jr := sel H (by omega) (by omega) J
        let A (t : ↥P) : Matrix ↥(Finset.univ : Finset (Fin ((B t).p (H + 1)))) ↥(Jr t) ℝ :=
          ((B t).weight kH).submatrix (fun u => u.val) (fun v => v.val)
        let eo (t : ↥P) : Fin (p (H + 1)) ≃ Fin ((B t).p (H + 1)) :=
          (Fin.castOrderIso (pH.trans (B t).outputWidth.symm)).toEquiv
        let er (t : ↥P) := (eo t).trans (full (Fin ((B t).p (H + 1)))).symm
        let Ah (t : ↥P) := (A t).submatrix (er t) (Equiv.refl _)
        have hah (t : ↥P) : op (Ah t) ≤ r t := by
          apply hreindex (A t) _ _ _ (hr t)
          have he : op (A t) = (B t).submatrixNorm kH Finset.univ (Jr t) := hop (B t) kH _ _
          rw [he]
          have ha : (B t).admissible (H + 1) Finset.univ := by
            simp [ReLUNet.admissible]
          exact (hselect (B t) kH _ _ ha (hadm_in H (by omega) le_rfl J hj t)).trans (le_of_eq (hBH t))
        let ec := es H (by omega) (by omega) J
        let cr := full (Fin (p (H + 1)))
        have hmat : (M.weight kH).submatrix
            (fun u : ↥(Finset.univ : Finset (Fin (p (H + 1)))) => u.val) (fun v : ↥J => v.val) =
            (Matrix.of (fun u (v : Σ t : ↥P, ↥(Jr t)) => Ah v.1 u v.2)).submatrix cr ec.symm := by
          ext u v
          obtain ⟨⟨t, j⟩, rfl⟩ := ec.surjective v
          change M.weight kH u.val (emb H (by omega) (by omega) t j.val) =
            (fun u (v : Σ t : ↥P, ↥(Jr t)) => Ah v.1 u v.2) (cr u) (ec.symm (ec ⟨t, j⟩))
          rw [ec.symm_apply_apply, hwH' u.val t j.val]
          change (B t).weight kH (out t) j.val = (B t).weight kH (eo t u.val) j.val
          have hrow : out t = eo t u.val := by
            let E := (Fin.castOrderIso (B t).outputWidth).toEquiv
            exact E.injective (Subsingleton.elim (E (out t)) (E (eo t u.val)))
          rw [hrow]
        change op ((M.weight kH).submatrix
          (fun u : ↥(Finset.univ : Finset (Fin (p (H + 1)))) => u.val) (fun v : ↥J => v.val)) ≤ Real.sqrt S
        rw [hmat, ← hrS]
        exact (euclidean_matrix_assembly_bounds_b32eee8d.{_,0,0,0,0,0,0,0,0,0,0}
          (T := ↥P) (C := Unit) (R := Fin (p (H + 1))) (X := fun t => ↥(Jr t)) (Y := fun _ => Unit)).2.2
          Ah r hr hah _ ↥J cr ec.symm
      rw [← hS]
      let f (k : Fin (H + 1)) : ℝ := if k = k0 then Real.sqrt S else 1
      let g (k : Fin (H + 1)) : ℝ := if k = kH then Real.sqrt S else 1
      have hne : k0 ≠ kH := by
        intro he
        have he' : 0 = H := congrArg Fin.val he
        omega
      calc
        M.ssnp ≤ ∏ k : Fin (H + 1), f k * g k := by
          apply Finset.prod_le_prod (fun k _ => hnlayer M k)
          intro k _
          by_cases h0 : k = k0
          · subst k
            simpa [f, g, hne] using hb0
          · by_cases hH' : k = kH
            · subst k
              simpa [f, g, hne.symm] using hbLast
            · have h0' : k.val ≠ 0 := fun he => h0 (Fin.ext he)
              have hH'' : k.val < H := by
                have h := k.isLt
                have hh' : k.val ≠ H := fun he => hH' (Fin.ext he)
                omega
              simpa [f, g, h0, hH'] using hmid k h0' hH''
        _ = S := by
          rw [Finset.prod_mul_distrib]
          simp only [f, g, Finset.prod_ite_eq', Finset.mem_univ, if_true]
          rw [Real.mul_self_sqrt hSn]
  · let p (n : ℕ) := if n = 0 then d else 1
    let M : ReLUNet d H := {
      p := p
      inputWidth := by simp [p]
      outputWidth := by simp [p]
      positiveWidth := by intro k; simp only [p]; split <;> omega
      weight := fun _ => 0
      bias := fun _ _ => c }
    refine ⟨M, ?_, ?_, ?_⟩
    · intro k
      change p k.val ≤ _
      unfold p
      split
      · exact le_max_left _ _
      · exact (le_max_left 1 _).trans (le_max_right _ _)
    · intro x
      have hP' : IsEmpty ↥P := ⟨fun j => hP ⟨j⟩⟩
      have he := hsum x
      rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at he
      simpa [ReLUNet.eval, ReLUNet.affine, M] using he
    · have hzero : M.layerSSNP (0 : Fin (H + 1)) = 0 := by
        apply le_antisymm _ (hnlayer M _)
        apply hlayer_le
        intro I J _ _
        rw [← hop M]
        change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((0 : Matrix _ _ ℝ).submatrix (fun i : ↥I => i.val) (fun j : ↥J => j.val)))‖ ≤ 0
        simp
      have hpz : M.ssnp = 0 := Finset.prod_eq_zero (Finset.mem_univ _) hzero
      rw [hpz, ← hS]
      exact hSn
  /- @proof-region region.target-node.session.415caf5c75f7c5f0 end -/

end Statlib.Imported
