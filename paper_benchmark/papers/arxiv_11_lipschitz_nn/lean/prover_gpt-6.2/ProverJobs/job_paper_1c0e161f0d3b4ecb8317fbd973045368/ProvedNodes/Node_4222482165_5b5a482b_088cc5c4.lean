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
theorem ssnp_affine_interface_composition_5b5a482b : ∀ (din mid dout D1 D2 W1 W2 : ℕ)
    (N1 : ReLUNet din mid D1) (N2 : ReLUNet mid dout D2)
    (hW1 : N1.widthLE W1) (hW2 : N2.widthLE W2),
    ∃ N' : ReLUNet din dout (D1 + D2),
      N'.widthLE (max W1 W2) ∧
      N'.eval = N2.eval ∘ N1.eval ∧
      N'.ssnp ≤ N2.ssnp * N1.ssnp := by
  /- @proof-region region.target-node.session.6a7123191a722c7d begin -/
  classical
  intro din mid dout D1 D2 W1 W2 N1 N2 hW1 hW2
  let p := fun k : ℕ => if k ≤ D1 then N1.p k else N2.p (k - D1)
  have pL (k : ℕ) (h : k ≤ D1) : p k = N1.p k := if_pos h
  have pR (k : ℕ) (h : 0 < k) : p (D1 + k) = N2.p k := by
    have e : D1 + k - D1 = k := by omega
    simp [p, show ¬ D1 + k ≤ D1 by omega, e]
  let a : Fin (D1 + 1) := ⟨D1, by omega⟩
  let b : Fin (D2 + 1) := ⟨0, by omega⟩
  let ei : Fin (N1.p (D1 + 1)) ≃ Fin (N2.p 0) :=
    finCongr (N1.outputWidth.trans N2.inputWidth.symm)
  let C : Matrix (Fin (N2.p 0)) (Fin (N1.p D1)) ℝ :=
    fun i j => N1.weight a (ei.symm i) j
  let c : Fin (N2.p 0) → ℝ := fun i => N1.bias a (ei.symm i)
  let M : Matrix (Fin (N2.p 1)) (Fin (N1.p D1)) ℝ := N2.weight b * C
  let v : Fin (N2.p 1) → ℝ := fun i => (∑ j, N2.weight b i j * c j) + N2.bias b i
  have pRt (k : ℕ) (h : D1 < k) : p k = N2.p (k - D1) := if_neg (by omega)
  have pRs (k : ℕ) (h : D1 ≤ k) : p (k + 1) = N2.p (k - D1 + 1) := by
    have e : k + 1 - D1 = k - D1 + 1 := by omega
    rw [pRt _ (by omega), e]
  let lidx (k : ℕ) (h : k < D1) : Fin (D1 + 1) := ⟨k, by omega⟩
  let ridx (k : Fin (D1 + D2 + 1)) : Fin (D2 + 1) := ⟨k.val - D1, by have := k.isLt; omega⟩
  let P : ReLUNet din dout (D1 + D2) := {
    p := p
    inputWidth := (pL 0 (by omega)).trans N1.inputWidth
    outputWidth := (show p (D1 + (D2 + 1)) = N2.p (D2 + 1) from pR (D2 + 1) (by omega)).trans N2.outputWidth
    weight := fun k i j =>
      if h : k.val < D1 then
        N1.weight (lidx k.val h) (Fin.cast (pL (k.val + 1) (by omega)) i)
          (Fin.cast (pL k.val (by omega)) j)
      else if h' : k.val = D1 then
        M (Fin.cast (congrArg (fun t => p (t + 1)) h' |>.trans (pR 1 (by omega))) i)
          (Fin.cast ((congrArg p h').trans (pL D1 le_rfl)) j)
      else
        N2.weight (ridx k) (Fin.cast (pRs k.val (by omega)) i) (Fin.cast (pRt k.val (by omega)) j)
    bias := fun k i =>
      if h : k.val < D1 then
        N1.bias (lidx k.val h) (Fin.cast (pL (k.val + 1) (by omega)) i)
      else if h' : k.val = D1 then
        v (Fin.cast (congrArg (fun t => p (t + 1)) h' |>.trans (pR 1 (by omega))) i)
      else
        N2.bias (ridx k) (Fin.cast (pRs k.val (by omega)) i) }
  let kl (k : ℕ) (h : k < D1) : Fin (D1 + D2 + 1) := ⟨k, by omega⟩
  let km : Fin (D1 + D2 + 1) := ⟨D1, by omega⟩
  let kr (k : Fin (D2 + 1)) : Fin (D1 + D2 + 1) := ⟨D1 + k.val, by have := k.isLt; omega⟩
  have wl (k : ℕ) (h : k < D1) (i : Fin (p (k + 1))) (j : Fin (p k)) :
      P.weight (kl k h) i j = N1.weight (lidx k h) (Fin.cast (pL (k + 1) (by omega)) i)
        (Fin.cast (pL k (by omega)) j) := by
    change (if h' : k < D1 then _ else _) = _
    rw [dif_pos h]
  have bl (k : ℕ) (h : k < D1) (i : Fin (p (k + 1))) :
      P.bias (kl k h) i = N1.bias (lidx k h) (Fin.cast (pL (k + 1) (by omega)) i) := by
    change (if h' : k < D1 then _ else _) = _
    rw [dif_pos h]
  have wm (i : Fin (p (D1 + 1))) (j : Fin (p D1)) :
      P.weight km i j = M (Fin.cast (pR 1 (by omega)) i) (Fin.cast (pL D1 le_rfl) j) := by
    change (if h : D1 < D1 then _ else _) = _
    rw [dif_neg (by omega : ¬ D1 < D1)]
    change (if h : D1 = D1 then _ else _) = _
    rw [dif_pos rfl]
  have bm (i : Fin (p (D1 + 1))) :
      P.bias km i = v (Fin.cast (pR 1 (by omega)) i) := by
    change (if h : D1 < D1 then _ else _) = _
    rw [dif_neg (by omega : ¬ D1 < D1)]
    change (if h : D1 = D1 then _ else _) = _
    rw [dif_pos rfl]
  have wr (k : Fin (D2 + 1)) (h : 0 < k.val) (i : Fin (p (D1 + k.val + 1))) (j : Fin (p (D1 + k.val))) :
      P.weight (kr k) i j = N2.weight k
        (Fin.cast ((congrArg p (Nat.add_assoc D1 k.val 1)).trans (pR _ (by omega))) i)
        (Fin.cast (pR _ h) j) := by
    have ek : D1 + k.val - D1 = k.val := by omega
    have ek' : ridx (kr k) = k := Fin.ext ek
    have eqw : ∀ (t : Fin (D2 + 1)) (e : t = k)
        (u : Fin (N2.p (t.val + 1))) (z : Fin (N2.p t.val)),
        N2.weight t u z = N2.weight k
          (Fin.cast (congrArg (fun n : Fin (D2 + 1) => N2.p (n.val + 1)) e) u)
          (Fin.cast (congrArg (fun n : Fin (D2 + 1) => N2.p n.val) e) z) := by
      rintro t rfl u z
      rfl
    change (if h' : D1 + k.val < D1 then _ else _) = _
    rw [dif_neg (by omega : ¬ D1 + k.val < D1)]
    change (if h' : D1 + k.val = D1 then _ else _) = _
    rw [dif_neg (by omega : ¬ D1 + k.val = D1), eqw _ ek']
    simp only [Fin.cast_cast]
  have br (k : Fin (D2 + 1)) (h : 0 < k.val) (i : Fin (p (D1 + k.val + 1))) :
      P.bias (kr k) i = N2.bias k
        (Fin.cast ((congrArg p (Nat.add_assoc D1 k.val 1)).trans (pR _ (by omega))) i) := by
    have ek' : ridx (kr k) = k := Fin.ext (by change D1 + k.val - D1 = k.val; omega)
    have eqb : ∀ (t : Fin (D2 + 1)) (e : t = k) (u : Fin (N2.p (t.val + 1))),
        N2.bias t u = N2.bias k (Fin.cast (congrArg (fun n : Fin (D2 + 1) => N2.p (n.val + 1)) e) u) := by
      rintro t rfl u
      rfl
    change (if h' : D1 + k.val < D1 then _ else _) = _
    rw [dif_neg (by omega : ¬ D1 + k.val < D1)]
    change (if h' : D1 + k.val = D1 then _ else _) = _
    rw [dif_neg (by omega : ¬ D1 + k.val = D1), eqb _ ek']
    simp only [Fin.cast_cast]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro k
    change p k.val ≤ max W1 W2
    by_cases h : k.val ≤ D1
    · rw [pL _ h]
      exact (hW1 ⟨k.val, by omega⟩).trans (le_max_left _ _)
    · have hk := k.isLt
      have e : p k.val = N2.p (k.val - D1) := if_neg h
      rw [e]
      exact (hW2 ⟨k.val - D1, by omega⟩).trans (le_max_right _ _)
  · funext x
    have sumCast (n m : ℕ) (e : n = m) (f : Fin m → ℝ) :
        (∑ i : Fin n, f (Fin.cast e i)) = ∑ j : Fin m, f j :=
      (finCongr e).sum_comp f
    have al (k : ℕ) (h : k < D1) (z : Fin (N1.p k) → ℝ) (i : Fin (p (k + 1))) :
        P.affine (kl k h) (fun j => z (Fin.cast (pL k (by omega)) j)) i =
          N1.affine (lidx k h) z (Fin.cast (pL (k + 1) (by omega)) i) := by
      simp only [ReLUNet.affine, wl, bl]
      congr 1
      exact sumCast _ _ (pL k (by omega)) (fun j => N1.weight (lidx k h) (Fin.cast (pL (k + 1) (by omega)) i) j * z j)
    have ar (k : Fin (D2 + 1)) (h : 0 < k.val) (z : Fin (N2.p k.val) → ℝ)
        (i : Fin (p (D1 + k.val + 1))) :
        P.affine (kr k) (fun j => z (Fin.cast (pR _ h) j)) i =
          N2.affine k z (Fin.cast ((congrArg p (Nat.add_assoc D1 k.val 1)).trans (pR _ (by omega))) i) := by
      simp only [ReLUNet.affine, wr k h, br k h]
      congr 1
      exact sumCast _ _ (pR _ h) (fun j => N2.weight k (Fin.cast ((congrArg p (Nat.add_assoc D1 k.val 1)).trans (pR _ (by omega))) i) j * z j)
    have am (z : Fin (N1.p D1) → ℝ) (i : Fin (p (D1 + 1))) :
        P.affine km (fun j => z (Fin.cast (pL D1 le_rfl) j)) i =
          N2.affine b (fun j => N1.affine a z (ei.symm j)) (Fin.cast (pR 1 (by omega)) i) := by
      simp only [ReLUNet.affine, wm, bm]
      rw [sumCast _ _ (pL D1 le_rfl) (fun j => M (Fin.cast (pR 1 (by omega)) i) j * z j)]
      simp only [M, v, Matrix.mul_apply, c, C, mul_add, Finset.sum_add_distrib, add_assoc]
      congr 1
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hl (k : ℕ) (h : k ≤ D1) (i : Fin (p k)) :
        P.hiddenEval x k (by omega) i = N1.hiddenEval x k h (Fin.cast (pL k h) i) := by
      induction k with
      | zero => simp only [ReLUNet.hiddenEval, Fin.cast_cast]
      | succ k ih =>
        change relu (P.affine (kl k (by omega)) (P.hiddenEval x k (by omega)) i) =
          relu (N1.affine (lidx k (by omega)) (N1.hiddenEval x k (by omega)) (Fin.cast (pL _ h) i))
        have he : P.hiddenEval x k (by omega) = fun j => N1.hiddenEval x k (by omega) (Fin.cast (pL k (by omega)) j) :=
          funext (ih (by omega))
        exact congrArg relu ((congrArg (fun zz => P.affine (kl k (by omega)) zz i) he).trans (al k (by omega) _ i))
    have hb : (fun j => N1.affine a (N1.hiddenEval x D1 le_rfl) (ei.symm j)) =
        N2.hiddenEval (N1.eval x) 0 (by omega) := by
      funext j
      simp only [ReLUNet.hiddenEval, ReLUNet.eval, ei, finCongr_symm, finCongr_apply, Fin.cast_cast]
      rfl
    have hr (k : ℕ) (h : k ≤ D2) (hk : 0 < k) (i : Fin (p (D1 + k))) :
        P.hiddenEval x (D1 + k) (by omega) i =
          N2.hiddenEval (N1.eval x) k h (Fin.cast (pR k hk) i) := by
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero =>
          change relu (P.affine km (P.hiddenEval x D1 (by omega)) i) =
            relu (N2.affine b (N2.hiddenEval (N1.eval x) 0 (by omega)) (Fin.cast (pR 1 (by omega)) i))
          rw [show P.hiddenEval x D1 (by omega) = _ from funext (hl D1 le_rfl), am, hb]
        | succ k =>
          let t : Fin (D2 + 1) := ⟨k + 1, by omega⟩
          change relu (P.affine (kr t) (P.hiddenEval x (D1 + (k + 1)) (by omega)) i) =
            relu (N2.affine t (N2.hiddenEval (N1.eval x) (k + 1) (by omega)) (Fin.cast (pR _ hk) i))
          rw [show P.hiddenEval x (D1 + (k + 1)) (by omega) = _ from funext (ih (by omega) (by omega)), ar t (by change 0 < k + 1; omega)]
    funext i
    by_cases h : D2 = 0
    · have aux (k : ℕ) (e : k = D1) (hk : k ≤ D1 + D2) (t : Fin (D1 + D2 + 1))
          (ht : t.val = k) (u : Fin (p (t.val + 1))) :
          P.affine t (fun j => P.hiddenEval x k hk (Fin.cast (congrArg p ht) j)) u =
            N2.affine b (N2.hiddenEval (N1.eval x) 0 (by omega))
              (Fin.cast ((congrArg (fun s => p (s + 1)) (ht.trans e)).trans (pR 1 (by omega))) u) := by
        subst k
        have et : t = km := Fin.ext ht
        subst t
        exact (congrArg (fun zz => P.affine km zz u) (funext (hl D1 le_rfl))).trans ((am _ u).trans (by rw [hb]))
      have aux2 (k : Fin (D2 + 1)) (e : k.val = 0) (u : Fin (N2.p (k.val + 1))) :
          N2.affine k (N2.hiddenEval (N1.eval x) k.val (by have := k.isLt; omega)) u =
            N2.affine b (N2.hiddenEval (N1.eval x) 0 (by omega))
              (Fin.cast (congrArg (fun s => N2.p (s + 1)) e) u) := by
        have ek : k = b := Fin.ext e
        subst k
        rfl
      change P.eval x i = N2.eval (N1.eval x) i
      unfold ReLUNet.eval
      refine (aux (D1 + D2) (by omega) le_rfl _ rfl _).trans ?_
      have e2 := aux2 (⟨D2, Nat.lt_succ_self _⟩ : Fin (D2 + 1)) h (Fin.cast N2.outputWidth.symm i)
      simpa only [Fin.cast_cast] using e2.symm
    · have hk : 0 < D2 := by omega
      change P.affine (kr ⟨D2, Nat.lt_succ_self _⟩) (P.hiddenEval x (D1 + D2) le_rfl)
          (Fin.cast P.outputWidth.symm i) = N2.affine ⟨D2, Nat.lt_succ_self _⟩ (N2.hiddenEval (N1.eval x) D2 le_rfl)
          (Fin.cast N2.outputWidth.symm i)
      rw [show P.hiddenEval x (D1 + D2) le_rfl = _ from funext (hr D2 le_rfl hk), ar _ hk]
      simp only [Fin.cast_cast]
  · let castSet {n m : ℕ} (e : n = m) (I : Finset (Fin n)) := I.map (finCongr e).toEmbedding
    have admStep (n m : ℕ) (e : n = m) (I : Finset (Fin n))
        (A : Fin n → Fin n → Prop) (B : Fin m → Fin m → Prop)
        (hAB : ∀ i j, B (Fin.cast e i) (Fin.cast e j) → A i j)
        (hI : ∀ i j, i ∈ I → j ∈ I → i ≠ j → ¬ A i j) :
        ∀ u v, u ∈ castSet e I → v ∈ castSet e I → u ≠ v → ¬ B u v := by
      intro u v hu hv huv hop
      rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
      exact hI i j hi hj (fun e' => huv (congrArg (finCongr e) e')) (hAB i j hop)
    have admL (k : ℕ) (h : k ≤ D1) (I : Finset (Fin (p k))) (hI : P.admissible k I) :
        N1.admissible k (castSet (pL k h) I) := by
      cases k with
      | zero =>
        change I = Finset.univ at hI
        change castSet _ I = Finset.univ
        rw [hI]
        exact Finset.map_univ_equiv _
      | succ k =>
        have hk : k < D1 := by omega
        change (if h' : k < D1 + D2 then _ else _) at hI
        change (if h' : k < D1 then _ else _)
        rw [dif_pos (by omega : k < D1 + D2)] at hI
        rw [dif_pos hk]
        apply admStep _ _ _ I _ _ _ hI
        intro i j hij
        have hw := congrArg Prod.fst hij
        have hb' := congrArg Prod.snd hij
        apply Prod.ext
        · funext u
          change P.weight (kl k hk) i u = -P.weight (kl k hk) j u
          rw [wl k hk i u, wl k hk j u]
          exact congrFun hw (Fin.cast (pL k (by omega)) u)
        · change P.bias (kl k hk) i = -P.bias (kl k hk) j
          rw [bl k hk i, bl k hk j]
          exact hb'
    have oppM (i j : Fin (N2.p 1))
        (h : (N2.weight b i, N2.bias b i) = (-N2.weight b j, -N2.bias b j)) :
        (M i, v i) = (-M j, -v j) := by
      have hw : ∀ u, N2.weight b i u = -(N2.weight b j u) := congrFun (congrArg Prod.fst h)
      have hb' : N2.bias b i = -N2.bias b j := congrArg Prod.snd h
      apply Prod.ext
      · funext u
        simp only [M, Matrix.mul_apply, hw, neg_mul, Finset.sum_neg_distrib]
        rfl
      · simp only [v, hw, hb', neg_mul, Finset.sum_neg_distrib, neg_add]
    have admR (k : ℕ) (h : 0 < k) (I : Finset (Fin (p (D1 + k))))
        (hI : P.admissible (D1 + k) I) : N2.admissible k (castSet (pR k h) I) := by
      cases k with
      | zero => omega
      | succ k =>
        have hEq : D1 + k < D1 + D2 ↔ k < D2 := by omega
        change (if h' : D1 + k < D1 + D2 then _ else _) at hI
        change (if h' : k < D2 then _ else _)
        by_cases hk : k < D2
        · rw [dif_pos (hEq.mpr hk)] at hI
          rw [dif_pos hk]
          apply admStep _ _ _ I _ _ _ hI
          intro i j hij
          cases k with
          | zero =>
            have hh := oppM _ _ hij
            apply Prod.ext
            · funext u
              change P.weight km i u = -P.weight km j u
              rw [wm, wm]
              exact congrFun (congrArg Prod.fst hh) (Fin.cast (pL D1 le_rfl) u)
            · change P.bias km i = -P.bias km j
              rw [bm, bm]
              exact congrArg Prod.snd hh
          | succ k =>
            let t : Fin (D2 + 1) := ⟨k + 1, by omega⟩
            apply Prod.ext
            · funext u
              change P.weight (kr t) i u = -P.weight (kr t) j u
              rw [wr t (by change 0 < k + 1; omega), wr t (by change 0 < k + 1; omega)]
              exact congrFun (congrArg Prod.fst hij) (Fin.cast (pR (k + 1) (by omega)) u)
            · change P.bias (kr t) i = -P.bias (kr t) j
              rw [br t (by change 0 < k + 1; omega), br t (by change 0 < k + 1; omega)]
              exact congrArg Prod.snd hij
        · rw [dif_neg (fun hc => hk (hEq.mp hc))] at hI
          rw [dif_neg hk, hI]
          exact Finset.map_univ_equiv _
    let op {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (A : Matrix α β ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
    let sn {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (I : Finset (Fin n)) (J : Finset (Fin m)) :=
      ‖op (A.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))‖
    have nnorm {di do' D : ℕ} (N : ReLUNet di do' D) (k : Fin (D + 1))
        (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
        N.submatrixNorm k I J = sn (N.weight k) I J := by
      unfold ReLUNet.submatrixNorm
      split
      next h =>
        change 0 = ‖op ((N.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val))‖
        have hz : op ((N.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)) = 0 := by
          ext x i
          rcases h with he | he
          · exact (by simpa [he] using i.property : False).elim
          · letI : IsEmpty {j // j ∈ J} := ⟨fun j => by simpa [he] using j.property⟩
            simp [op, Matrix.toEuclideanLin_apply, Matrix.mulVec]
        rw [hz, norm_zero]
      next => rfl
    have snCast (n m n' m' : ℕ) (e : n = n') (f : m = m')
        (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n') (Fin m') ℝ)
        (h : ∀ i j, A i j = B (Fin.cast e i) (Fin.cast f j)) (I : Finset (Fin n)) (J : Finset (Fin m)) :
        sn A I J = sn B (castSet e I) (castSet f J) := by
      cases e
      cases f
      have hab : A = B := by ext i j; exact h i j
      subst B
      have eI : castSet rfl I = I := by ext i; simp [castSet]
      have eJ : castSet rfl J = J := by ext i; simp [castSet]
      rw [eI, eJ]
    have normMul {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
        (A : Matrix α β ℝ) (B : Matrix β γ ℝ) : ‖op (A * B)‖ ≤ ‖op A‖ * ‖op B‖ := by
      have e : op (A * B) = (op A).comp (op B) := by
        ext x i
        change (Matrix.toEuclideanLin (A * B) x).ofLp i = (Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x)).ofLp i
        simp only [Matrix.toEuclideanLin_apply, Matrix.mulVec_mulVec]
      rw [e]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    have layerNN {di do' D : ℕ} (N : ReLUNet di do' D) (k : Fin (D + 1)) : 0 ≤ N.layerSSNP k := by
      obtain ⟨I, J, _, _, he, _⟩ := ssnp_layer_maximum_5b3729fe _ _ _ N k
      rw [he, nnorm]
      exact norm_nonneg _
    have layerL (k : ℕ) (h : k < D1) : P.layerSSNP (kl k h) ≤ N1.layerSSNP (lidx k h) := by
      obtain ⟨I, J, hI, hJ, he, _⟩ := ssnp_layer_maximum_5b3729fe _ _ _ P (kl k h)
      obtain ⟨_, _, _, _, _, hub⟩ := ssnp_layer_maximum_5b3729fe _ _ _ N1 (lidx k h)
      rw [he, nnorm, snCast _ _ _ _ (pL (k + 1) (by omega)) (pL k (by omega)) _ _ (wl k h), ← nnorm N1 (lidx k h)]
      exact hub _ _ (admL (k + 1) (by omega) I hI) (admL k (by omega) J hJ)
    have layerR (k : Fin (D2 + 1)) (h : 0 < k.val) : P.layerSSNP (kr k) ≤ N2.layerSSNP k := by
      obtain ⟨I, J, hI, hJ, he, _⟩ := ssnp_layer_maximum_5b3729fe _ _ _ P (kr k)
      obtain ⟨_, _, _, _, _, hub⟩ := ssnp_layer_maximum_5b3729fe _ _ _ N2 k
      have hI' : N2.admissible (k.val + 1) (castSet ((congrArg p (Nat.add_assoc D1 k.val 1)).trans (pR _ (by omega))) I) := by
        have aux (s t : ℕ) (hst : s = D1 + t) (ht : 0 < t) (K : Finset (Fin (p s)))
            (hK : P.admissible s K) : N2.admissible t (castSet ((congrArg p hst).trans (pR t ht)) K) := by
          subst s
          exact admR t ht K hK
        exact aux _ _ (Nat.add_assoc D1 k.val 1) (by omega) I hI
      rw [he, nnorm, snCast _ _ _ _ ((congrArg p (Nat.add_assoc D1 k.val 1)).trans (pR _ (by omega))) (pR _ h) _ _ (wr k h), ← nnorm N2 k]
      exact hub _ _ hI' (admR k.val h J hJ)
    have layerM : P.layerSSNP km ≤ N2.layerSSNP b * N1.layerSSNP a := by
      obtain ⟨I, J, hI, hJ, he, _⟩ := ssnp_layer_maximum_5b3729fe _ _ _ P km
      let I' := castSet (pR 1 (by omega)) I
      let J' := castSet (pL D1 le_rfl) J
      let U1 : Finset (Fin (N1.p (D1 + 1))) := Finset.univ
      let U2 : Finset (Fin (N2.p 0)) := Finset.univ
      have hU1 : N1.admissible (D1 + 1) U1 := by
        change (if h : D1 < D1 then _ else _) 
        rw [dif_neg (by omega : ¬ D1 < D1)]
      have hU2 : N2.admissible 0 U2 := rfl
      obtain ⟨_, _, _, _, _, h1⟩ := ssnp_layer_maximum_5b3729fe _ _ _ N1 a
      obtain ⟨_, _, _, _, _, h2⟩ := ssnp_layer_maximum_5b3729fe _ _ _ N2 b
      have hC := h1 U1 J' hU1 (admL D1 le_rfl J hJ)
      have hW := h2 I' U2 (admR 1 (by omega) I hI) hU2
      let A := (N2.weight b).submatrix (fun i : {i // i ∈ I'} => i.val) (fun j : {j // j ∈ U2} => j.val)
      let B := (N1.weight a).submatrix (fun i : {i // i ∈ U1} => i.val) (fun j : {j // j ∈ J'} => j.val)
      let e1 : {i // i ∈ U1} ≃ Fin (N1.p (D1 + 1)) := Equiv.subtypeUnivEquiv (fun i => by simp [U1])
      let e2 : {i // i ∈ U2} ≃ Fin (N2.p 0) := Equiv.subtypeUnivEquiv (fun i => by simp [U2])
      let e := (e2.trans ei.symm).trans e1.symm
      let B' := B.submatrix e id
      have hAB : M.submatrix (fun i : {i // i ∈ I'} => i.val) (fun j : {j // j ∈ J'} => j.val) = A * B' := by
        ext i j
        change M i.val j.val = (A * B') i j
        simp only [M, Matrix.mul_apply]
        exact (e2.sum_comp (fun u => N2.weight b i.val u * C u j.val)).symm
      have hnormB : ‖op B'‖ = ‖op B‖ := by
        let E := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm
        have hE (x : EuclideanSpace ℝ {j // j ∈ J'}) : op B' x = E (op B x) := by
          ext i
          change (Matrix.toEuclideanLin B' x).ofLp i = (E (Matrix.toEuclideanLin B x)).ofLp i
          rw [show (E (Matrix.toEuclideanLin B x)).ofLp =
            (Equiv.piCongrLeft' (fun _ => ℝ) e.symm) (Matrix.toEuclideanLin B x).ofLp from
              LinearIsometryEquiv.piLpCongrLeft_apply e.symm _]
          simp only [Matrix.toEuclideanLin_apply]
          rfl
        apply le_antisymm
        · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro x
          rw [hE, E.norm_map]
          exact (op B).le_opNorm x
        · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
          intro x
          simpa only [hE, E.norm_map] using (op B').le_opNorm x
      rw [nnorm] at hC hW
      rw [he, nnorm, snCast _ _ _ _ (pR 1 (by omega)) (pL D1 le_rfl) _ _ wm]
      change ‖op (M.submatrix (fun i : {i // i ∈ I'} => i.val) (fun j : {j // j ∈ J'} => j.val))‖ ≤ _
      rw [hAB]
      exact (normMul A B').trans (by
        rw [hnormB]
        exact mul_le_mul hW hC (norm_nonneg _) (layerNN N2 b))
    have pl : (∏ i : Fin D1, P.layerSSNP (Fin.castAdd (D2 + 1) i)) ≤
        ∏ i : Fin D1, N1.layerSSNP i.castSucc := by
      apply Finset.prod_le_prod (fun i _ => layerNN P _)
      intro i _
      exact layerL i.val i.isLt
    have pr : (∏ i : Fin D2, P.layerSSNP (kr i.succ)) ≤
        ∏ i : Fin D2, N2.layerSSNP i.succ := by
      apply Finset.prod_le_prod (fun i _ => layerNN P _)
      intro i _
      exact layerR i.succ (by change 0 < i.val + 1; omega)
    have eP : P.ssnp = (∏ i : Fin D1, P.layerSSNP (Fin.castAdd (D2 + 1) i)) *
        (P.layerSSNP km * ∏ i : Fin D2, P.layerSSNP (kr i.succ)) := by
      calc
        _ = (∏ i : Fin D1, P.layerSSNP (Fin.castAdd (D2 + 1) i)) *
            (∏ i : Fin (D2 + 1), P.layerSSNP (Fin.natAdd D1 i)) :=
          Fin.prod_univ_add (a := D1) (b := D2 + 1) (fun i => P.layerSSNP i)
        _ = _ := congrArg (fun z : ℝ => (∏ i : Fin D1, P.layerSSNP (Fin.castAdd (D2 + 1) i)) * z)
          (Fin.prod_univ_succ (fun i => P.layerSSNP (Fin.natAdd D1 i)))
    have e1 : N1.ssnp = (∏ i : Fin D1, N1.layerSSNP i.castSucc) * N1.layerSSNP a :=
      Fin.prod_univ_castSucc (fun i => N1.layerSSNP i)
    have e2 : N2.ssnp = N2.layerSSNP b * ∏ i : Fin D2, N2.layerSSNP i.succ :=
      Fin.prod_univ_succ (fun i => N2.layerSSNP i)
    rw [eP, e1, e2]
    calc
      _ ≤ (∏ i : Fin D1, N1.layerSSNP i.castSucc) *
          ((N2.layerSSNP b * N1.layerSSNP a) * ∏ i : Fin D2, N2.layerSSNP i.succ) := by
        apply mul_le_mul pl (mul_le_mul layerM pr (Finset.prod_nonneg (fun i _ => layerNN P _))
          (mul_nonneg (layerNN N2 b) (layerNN N1 a)))
        · exact mul_nonneg (layerNN P km) (Finset.prod_nonneg (fun i _ => layerNN P _))
        · exact Finset.prod_nonneg (fun i _ => layerNN N1 _)
      _ = _ := by
        change _ = (N2.layerSSNP b * ∏ i : Fin D2, N2.layerSSNP i.succ) *
          ((∏ i : Fin D1, N1.layerSSNP i.castSucc) * N1.layerSSNP a)
        ring
  /- @proof-region region.target-node.session.6a7123191a722c7d end -/

end

end Statlib.Imported
