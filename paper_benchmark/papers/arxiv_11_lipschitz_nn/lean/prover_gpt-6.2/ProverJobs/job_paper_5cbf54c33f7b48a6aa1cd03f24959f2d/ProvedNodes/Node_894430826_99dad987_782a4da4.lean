import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Vocabulary
import ProverJobs.job_paper_5cbf54c33f7b48a6aa1cd03f24959f2d.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem serial_affine_merge_99dad987 : ∀ (d h q LA LH WA WH : ℕ)
    (A : VectorReLUNet d h LA) (H : VectorReLUNet h q LH)
    (hA : ∀ k : Fin (LA + 2), A.p k.val ≤ WA)
    (hH : ∀ k : Fin (LH + 2), H.p k.val ≤ WH),
    ∃ C : VectorReLUNet d q (LA + LH),
      C.eval = H.eval ∘ A.eval ∧
      (∀ k : Fin (LA + LH + 2), C.p k.val ≤ max WA WH) ∧
      C.ssnp ≤ H.ssnp * A.ssnp := by
  /- @proof-region region.target-node.session.10ee247d65a6e639 begin -/
  intro d h q LA LH WA WH A H hA hH
  let p : ℕ → ℕ := fun k => if k ≤ LA then A.p k else H.p (k - LA)
  have pA (k : ℕ) (hk : k ≤ LA) : p k = A.p k := if_pos hk
  have pH (k : ℕ) (hk : 0 < k) : p (LA + k) = H.p k := by
    dsimp [p]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have pHs (k : ℕ) (hk : LA < k) : p k = H.p (k - LA) := if_neg (by omega)
  let a : Fin (LA + 1) := ⟨LA, by omega⟩
  let b : Fin (LH + 1) := ⟨0, by omega⟩
  let mid : Fin (H.p 0) ≃ Fin (A.p (LA + 1)) :=
    Fin.castOrderIso (H.inputWidth.trans A.outputWidth.symm) |>.toEquiv
  let W : Matrix (Fin (H.p 1)) (Fin (A.p LA)) ℝ :=
    H.weight b * (A.weight a).submatrix mid id
  let B : Fin (H.p 1) → ℝ := fun i =>
    (∑ j : Fin (H.p 0), H.weight b i j * A.bias a (mid j)) + H.bias b i
  have pA' (k : ℕ) (hk : k < LA) : p (k + 1) = A.p (k + 1) := pA _ (by omega)
  have pH' (k : ℕ) (hk : LA < k) : p (k + 1) = H.p (k - LA + 1) := by
    rw [pHs _ (by omega)]
    congr 1
    omega
  let w : (k : Fin (LA + LH + 1)) → Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    fun k i j =>
      if hk : k.val < LA then
        A.weight ⟨k.val, by omega⟩ (Fin.cast (pA' k.val hk) i) (Fin.cast (pA k.val (by omega)) j)
      else if he : k.val = LA then
        W (Fin.cast (by rw [he, pH 1 (by omega)]) i)
          (Fin.cast (by rw [he, pA _ le_rfl]) j)
      else
        H.weight ⟨k.val - LA, by omega⟩
          (Fin.cast (pH' k.val (by omega)) i)
          (Fin.cast (pHs _ (by omega)) j)
  let c : (k : Fin (LA + LH + 1)) → Fin (p (k.val + 1)) → ℝ :=
    fun k i =>
      if hk : k.val < LA then A.bias ⟨k.val, by omega⟩ (Fin.cast (pA' k.val hk) i)
      else if he : k.val = LA then B (Fin.cast (by rw [he, pH 1 (by omega)]) i)
      else H.bias ⟨k.val - LA, by omega⟩
        (Fin.cast (pH' k.val (by omega)) i)
  let C : VectorReLUNet d q (LA + LH) :=
    { p := p
      inputWidth := (pA _ (by omega)).trans A.inputWidth
      outputWidth := by rw [Nat.add_assoc, pH _ (by omega), H.outputWidth]
      positiveWidth := fun k => by
        by_cases hk : k.val ≤ LA
        · rw [pA _ hk]; exact A.positiveWidth ⟨k.val, by omega⟩
        · rw [pHs _ (by omega)]; exact H.positiveWidth ⟨k.val - LA, by omega⟩
      weight := w
      bias := c }
  let e (m n : ℕ) (hmn : m = n) : Fin m ≃ Fin n := (Fin.castOrderIso hmn).toEquiv
  have ec (m n : ℕ) (hmn : m = n) (i : Fin m) : e m n hmn i = Fin.cast hmn i := rfl
  have fm (m n : ℕ) (hh : m = n) (x : Fin m → ℝ) (f : Fin n → ℝ) :
      (∀ j, x j = f (Fin.cast hh j)) →
      ∑ j, x j = ∑ j, f j := by
    intro hx
    simpa only [hx, ec] using (e m n hh).sum_comp f
  have wA (k : Fin (LA + LH + 1)) (hk : k.val < LA) (i j) :
      C.weight k i j = A.weight ⟨k.val, by omega⟩ (Fin.cast (pA' k.val hk) i)
        (Fin.cast (pA k.val (by omega)) j) := by
    change w k i j = _
    simp only [w, dif_pos hk]
  have cA (k : Fin (LA + LH + 1)) (hk : k.val < LA) (i) :
      C.bias k i = A.bias ⟨k.val, by omega⟩ (Fin.cast (pA' k.val hk) i) := by
    change c k i = _
    simp only [c, dif_pos hk]
  let m : Fin (LA + LH + 1) := ⟨LA, by omega⟩
  have wM (i j) : C.weight m i j = W (Fin.cast (pH 1 (by omega)) i) (Fin.cast (pA LA le_rfl) j) := by
    change w m i j = _
    simp [w, m]
  have cM (i) : C.bias m i = B (Fin.cast (pH 1 (by omega)) i) := by
    change c m i = _
    simp [c, m]
  have wH (k : Fin (LA + LH + 1)) (hk : LA < k.val) (i j) :
      C.weight k i j = H.weight ⟨k.val - LA, by omega⟩ (Fin.cast (pH' k.val hk) i)
        (Fin.cast (pHs k.val hk) j) := by
    change w k i j = _
    simp only [w, dif_neg (show ¬ k.val < LA by omega), dif_neg (show k.val ≠ LA by omega)]
  have cH (k : Fin (LA + LH + 1)) (hk : LA < k.val) (i) :
      C.bias k i = H.bias ⟨k.val - LA, by omega⟩ (Fin.cast (pH' k.val hk) i) := by
    change c k i = _
    simp only [c, dif_neg (show ¬ k.val < LA by omega), dif_neg (show k.val ≠ LA by omega)]
  have affTransport (m₀ m₁ n₀ n₁ : ℕ) (h₀ : m₀ = n₀) (h₁ : m₁ = n₁)
      (V : Matrix (Fin m₁) (Fin m₀) ℝ) (D : Matrix (Fin n₁) (Fin n₀) ℝ)
      (v : Fin m₁ → ℝ) (b' : Fin n₁ → ℝ) (z : Fin m₀ → ℝ) (y : Fin n₀ → ℝ)
      (hw : ∀ i j, V i j = D (Fin.cast h₁ i) (Fin.cast h₀ j))
      (hb : ∀ i, v i = b' (Fin.cast h₁ i)) (hz : ∀ j, z j = y (Fin.cast h₀ j)) (i : Fin m₁) :
      (∑ j, V i j * z j) + v i = (∑ j, D (Fin.cast h₁ i) j * y j) + b' (Fin.cast h₁ i) := by
    rw [hb]
    congr 1
    exact fm _ _ h₀ _ _ (fun j => by rw [hw, hz])
  have shift (k : ℕ) (hk : k ≤ LH) : LA + k < LA + LH + 1 := by omega
  have wcShift (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ LH) :
      (∀ i j, C.weight ⟨LA + k, shift k hk⟩ i j = H.weight ⟨k, by omega⟩
        (Fin.cast (pH (k + 1) (by omega)) i) (Fin.cast (pH k hk₀) j)) ∧
      (∀ i, C.bias ⟨LA + k, shift k hk⟩ i = H.bias ⟨k, by omega⟩
        (Fin.cast (pH (k + 1) (by omega)) i)) := by
    let f (t : ℕ) (ht : t < LH + 1) (h₀ : p (LA + k) = H.p t)
        (h₁ : p (LA + (k + 1)) = H.p (t + 1)) :=
      (∀ i j, C.weight ⟨LA + k, shift k hk⟩ i j = H.weight ⟨t, ht⟩ (Fin.cast h₁ i) (Fin.cast h₀ j)) ∧
      (∀ i, C.bias ⟨LA + k, shift k hk⟩ i = H.bias ⟨t, ht⟩ (Fin.cast h₁ i))
    have hf : ∀ t (ht : t < LH + 1) (h₀ : p (LA + k) = H.p t)
        (h₁ : p (LA + (k + 1)) = H.p (t + 1)), LA + k - LA = t → f t ht h₀ h₁ := by
      intro t ht h₀ h₁ he
      subst t
      exact ⟨wH ⟨LA + k, shift k hk⟩ (show LA < LA + k by omega),
        cH ⟨LA + k, shift k hk⟩ (show LA < LA + k by omega)⟩
    exact hf k (by omega) (pH k hk₀) (pH (k + 1) (by omega)) (by omega)
  refine ⟨C, ?_, ?_, ?_⟩
  · funext x
    have hidA (k : ℕ) (hk : k ≤ LA) (i : Fin (p k)) :
        C.hiddenEval x k (by omega) i = A.hiddenEval x k hk (Fin.cast (pA k hk) i) := by
      induction k with
      | zero =>
        simp only [VectorReLUNet.hiddenEval, Fin.cast_cast]
      | succ k ih =>
        simp only [VectorReLUNet.hiddenEval]
        congr 1
        exact affTransport _ _ _ _ (pA k (by omega)) (pA' k (by omega)) _ _ _ _ _ _
          (wA ⟨k, by omega⟩ (show k < LA by omega))
          (cA ⟨k, by omega⟩ (show k < LA by omega)) (ih (by omega)) i
    have affM (i : Fin (p (LA + 1))) :
        C.affine m (C.hiddenEval x LA (by omega)) i =
          H.affine b (H.hiddenEval (A.eval x) 0 (by omega)) (Fin.cast (pH 1 (by omega)) i) := by
      let z := A.hiddenEval x LA le_rfl
      let i' := Fin.cast (pH 1 (by omega)) i
      calc
        _ = (∑ j, W i' j * z j) + B i' :=
          affTransport _ _ _ _ (pA LA le_rfl) (pH 1 (by omega)) _ _ _ _ _ _ wM cM (hidA LA le_rfl) i
        _ = _ := by
          simp only [VectorReLUNet.affine, VectorReLUNet.hiddenEval, VectorReLUNet.eval,
            Fin.cast_cast]
          change (∑ j, W i' j * z j) + B i' =
            (∑ t, H.weight b i' t * ((∑ j, A.weight a (mid t) j * z j) + A.bias a (mid t))) + H.bias b i'
          simp only [W, B, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, mul_add,
            Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
          rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (A.p LA))))]
    have affShift (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ LH) (i : Fin (p (LA + (k + 1))))
        (z : Fin (p (LA + k)) → ℝ) (y : Fin (H.p k) → ℝ)
        (hz : ∀ j, z j = y (Fin.cast (pH k hk₀) j)) :
        C.affine ⟨LA + k, shift k hk⟩ z i =
          H.affine ⟨k, by omega⟩ y (Fin.cast (pH (k + 1) (by omega)) i) := by
      obtain ⟨hw, hb⟩ := wcShift k hk₀ hk
      exact affTransport _ _ _ _ _ _ _ _ _ _ _ _ hw hb hz i
    have hidH (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ LH) (i : Fin (p (LA + k))) :
        C.hiddenEval x (LA + k) (by omega) i =
          H.hiddenEval (A.eval x) k hk (Fin.cast (pH k hk₀) i) := by
      induction k with
      | zero => omega
      | succ k ih =>
        simp only [VectorReLUNet.hiddenEval]
        congr 1
        cases k with
        | zero => exact affM i
        | succ k => exact affShift (k + 1) (by omega) (by omega) i _ _ (ih (by omega) (by omega))
    funext i
    change C.affine ⟨LA + LH, by omega⟩ (C.hiddenEval x (LA + LH) le_rfl)
        (Fin.cast C.outputWidth.symm i) = _
    by_cases hh : 0 < LH
    · have hs := affShift LH hh le_rfl (Fin.cast C.outputWidth.symm i) _ _ (hidH LH hh le_rfl)
      simpa only [Function.comp_apply, VectorReLUNet.eval, Fin.cast_cast] using hs
    · have hz : LH = 0 := by omega
      subst LH
      simpa only [Function.comp_apply, VectorReLUNet.eval, Fin.cast_cast] using
        affM (Fin.cast C.outputWidth.symm i)
  · intro k
    change p k.val ≤ max WA WH
    by_cases hk : k.val ≤ LA
    · rw [pA _ hk]
      exact (hA ⟨k.val, by omega⟩).trans (le_max_left _ _)
    · rw [pHs _ (by omega)]
      exact (hH ⟨k.val - LA, by omega⟩).trans (le_max_right _ _)
  · let sel (m n : ℕ) (hh : m = n) (I : Finset (Fin m)) : Finset (Fin n) := I.map (e m n hh).toEmbedding
    have sel_mem (m n : ℕ) (hh : m = n) (I : Finset (Fin m)) (i : Fin n) :
        i ∈ sel m n hh I ↔ ∃ j ∈ I, Fin.cast hh j = i := by
      simp only [sel, Finset.mem_map]
      rfl
    have sel_univ (m n : ℕ) (hh : m = n) : sel m n hh Finset.univ = Finset.univ := by
      subst n
      ext i
      simp [sel_mem]
    let good (m : ℕ) (r : Fin m → Fin m → Prop) (I : Finset (Fin m)) : Prop :=
      ∀ i j, i ∈ I → j ∈ I → i ≠ j → ¬ r i j
    have good_map (m n : ℕ) (hh : m = n) (I : Finset (Fin m))
        (r : Fin m → Fin m → Prop) (s : Fin n → Fin n → Prop)
        (hr : ∀ i j, s (Fin.cast hh i) (Fin.cast hh j) → r i j)
        (hI : good m r I) : good n s (sel m n hh I) := by
      intro i j hi hj hij hs
      obtain ⟨i', hi', rfl⟩ := (sel_mem _ _ hh I i).mp hi
      obtain ⟨j', hj', rfl⟩ := (sel_mem _ _ hh I j).mp hj
      exact hI i' j' hi' hj' (fun he => hij (congrArg (Fin.cast hh) he)) (hr _ _ hs)
    have exists_adm {d' q' L' : ℕ} (N : VectorReLUNet d' q' L') (k : ℕ) :
        ∃ I, N.admissible k I := by
      cases k with
      | zero => exact ⟨Finset.univ, rfl⟩
      | succ k =>
        by_cases hk : k < L'
        · exact ⟨∅, by simp [VectorReLUNet.admissible, hk]⟩
        · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk]⟩
    have sub_nonneg {d' q' L' : ℕ} (N : VectorReLUNet d' q' L') (k : Fin (L' + 1)) (I J) :
        0 ≤ N.submatrixNorm k I J := by
      unfold VectorReLUNet.submatrixNorm
      split <;> positivity
    have le_layer {d' q' L' : ℕ} (N : VectorReLUNet d' q' L') (k : Fin (L' + 1)) (I J)
        (hI : N.admissible (k.val + 1) I) (hJ : N.admissible k.val J) :
        N.submatrixNorm k I J ≤ N.layerSSNP k := by
      unfold VectorReLUNet.layerSSNP
      refine le_csSup ?_ ⟨I, J, hI, hJ, rfl⟩
      apply Set.Finite.bddAbove
      apply (Set.finite_range (fun IJ : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) =>
        N.submatrixNorm k IJ.1 IJ.2)).subset
      rintro x ⟨I', J', _, _, rfl⟩
      exact ⟨(I', J'), rfl⟩
    have layer_nonneg {d' q' L' : ℕ} (N : VectorReLUNet d' q' L') (k : Fin (L' + 1)) :
        0 ≤ N.layerSSNP k := by
      obtain ⟨I, hI⟩ := exists_adm N (k.val + 1)
      obtain ⟨J, hJ⟩ := exists_adm N k.val
      exact (sub_nonneg N k I J).trans (le_layer N k I J hI hJ)
    have layer_le {d' q' L' : ℕ} (N : VectorReLUNet d' q' L') (k : Fin (L' + 1)) (r : ℝ)
        (hr : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J → N.submatrixNorm k I J ≤ r) :
        N.layerSSNP k ≤ r := by
      unfold VectorReLUNet.layerSSNP
      apply csSup_le
      · obtain ⟨I, hI⟩ := exists_adm N (k.val + 1)
        obtain ⟨J, hJ⟩ := exists_adm N k.val
        exact ⟨_, I, J, hI, hJ, rfl⟩
      · rintro x ⟨I, J, hI, hJ, rfl⟩
        exact hr I J hI hJ
    let sn (r s : ℕ) (V : Matrix (Fin r) (Fin s) ℝ) (I : Finset (Fin r)) (J : Finset (Fin s)) : ℝ :=
      if I = ∅ ∨ J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (V.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)))‖
    have sn_trans (r s r' s' : ℕ) (hr : r = r') (hs : s = s')
        (V : Matrix (Fin r) (Fin s) ℝ) (D : Matrix (Fin r') (Fin s') ℝ) (I J)
        (hw : ∀ i j, V i j = D (Fin.cast hr i) (Fin.cast hs j)) :
        sn r s V I J = sn r' s' D (sel _ _ hr I) (sel _ _ hs J) := by
      subst r'
      subst s'
      have he (n : ℕ) (h' : n = n) (K : Finset (Fin n)) : sel n n h' K = K := by
        ext i
        simp [sel_mem]
      rw [he, he]
      congr 2
      funext i j
      simpa using hw i j
    have op_mul {ι κ lam : Type} [Fintype κ] [DecidableEq κ] [Fintype lam] [DecidableEq lam]
        (V : Matrix ι κ ℝ) (D : Matrix κ lam ℝ) [Fintype ι] :
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * D))‖ ≤
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin V)‖ *
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin D)‖ := by
      let f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin V)
      let g := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin D)
      have hfg : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (V * D)) = f.comp g := by
        ext1 z
        change Matrix.toEuclideanLin (V * D) z = Matrix.toEuclideanLin V (Matrix.toEuclideanLin D z)
        rw [Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply (M := V),
          Matrix.ofLp_toEuclideanLin_apply, Matrix.mulVec_mulVec]
      rw [hfg]
      exact ContinuousLinearMap.opNorm_comp_le f g
    have sn_mul (r s t : ℕ) (ht : 0 < t) (V : Matrix (Fin r) (Fin t) ℝ)
        (D : Matrix (Fin t) (Fin s) ℝ) (I J) :
        sn r s (V * D) I J ≤ sn r t V I Finset.univ * sn t s D Finset.univ J := by
      classical
      by_cases hI : I = ∅
      · simp [sn, hI]
      by_cases hJ : J = ∅
      · simp [sn, hJ]
      have hu : (Finset.univ : Finset (Fin t)) ≠ ∅ := by
        intro he
        have hm : (⟨0, ht⟩ : Fin t) ∈ (Finset.univ : Finset (Fin t)) := Finset.mem_univ _
        simp [he] at hm
      let eu : {i : Fin t // i ∈ (Finset.univ : Finset (Fin t))} ≃ Fin t :=
        Equiv.ofBijective Subtype.val ⟨fun _ _ h' => Subtype.ext h', fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
      simp only [sn, hI, hJ, hu, or_self, if_false]
      rw [← Matrix.submatrix_mul_equiv V D Subtype.val eu Subtype.val]
      exact op_mul _ _
    let opp (r s : ℕ) (V : Matrix (Fin r) (Fin s) ℝ) (v : Fin r → ℝ) (i j : Fin r) : Prop :=
      (V i, v i) = (-V j, -v j)
    have opp_trans (r s r' s' : ℕ) (hr : r = r') (hs : s = s')
        (V : Matrix (Fin r) (Fin s) ℝ) (D : Matrix (Fin r') (Fin s') ℝ)
        (v : Fin r → ℝ) (b' : Fin r' → ℝ)
        (hw : ∀ i j, V i j = D (Fin.cast hr i) (Fin.cast hs j))
        (hb : ∀ i, v i = b' (Fin.cast hr i)) (i j : Fin r)
        (hij : opp r' s' D b' (Fin.cast hr i) (Fin.cast hr j)) : opp r s V v i j := by
      have hrow := congrArg Prod.fst hij
      have hbias := congrArg Prod.snd hij
      apply Prod.ext
      · funext u
        change V i u = -V j u
        rw [hw i u, hw j u]
        exact congrFun hrow (Fin.cast hs u)
      · change v i = -v j
        rw [hb i, hb j]
        exact hbias
    have opp_merge (i j : Fin (p (LA + 1)))
        (hij : opp _ _ (H.weight b) (H.bias b) (Fin.cast (pH 1 (by omega)) i)
          (Fin.cast (pH 1 (by omega)) j)) : opp _ _ (C.weight m) (C.bias m) i j := by
      let i' := Fin.cast (pH 1 (by omega)) i
      let j' := Fin.cast (pH 1 (by omega)) j
      have hw (u : Fin (H.p 0)) : H.weight b i' u = -H.weight b j' u :=
        congrFun (congrArg Prod.fst hij) u
      have hb : H.bias b i' = -H.bias b j' := congrArg Prod.snd hij
      apply Prod.ext
      · funext u
        change C.weight m i u = - C.weight m j u
        rw [wM i u, wM j u]
        change W i' _ = - W j' _
        simp only [W, Matrix.mul_apply, hw, neg_mul, Finset.sum_neg_distrib]
      · change C.bias m i = - C.bias m j
        rw [cM i, cM j]
        change B i' = - B j'
        simp only [B, hw, hb, neg_mul, Finset.sum_neg_distrib, neg_add]
    have adm_succ {d₁ q₁ L₁ d₂ q₂ L₂ : ℕ} (N : VectorReLUNet d₁ q₁ L₁)
        (M : VectorReLUNet d₂ q₂ L₂) (k t : ℕ) (hk : k < L₁ ↔ t < L₂)
        (hr : N.p (k + 1) = M.p (t + 1))
        (hop : ∀ (h₁ : k < L₁) (h₂ : t < L₂) i j,
          opp _ _ (M.weight ⟨t, by omega⟩) (M.bias ⟨t, by omega⟩) (Fin.cast hr i) (Fin.cast hr j) →
            opp _ _ (N.weight ⟨k, by omega⟩) (N.bias ⟨k, by omega⟩) i j)
        (I : Finset (Fin (N.p (k + 1)))) (hI : N.admissible (k + 1) I) :
        M.admissible (t + 1) (sel _ _ hr I) := by
      by_cases ht : t < L₂
      · have h₁ := hk.mpr ht
        simp only [VectorReLUNet.admissible, dif_pos h₁] at hI
        simp only [VectorReLUNet.admissible, dif_pos ht]
        exact good_map _ _ hr I _ _ (hop h₁ ht) hI
      · have h₁ : ¬ k < L₁ := fun hn => ht (hk.mp hn)
        simp only [VectorReLUNet.admissible, dif_neg h₁] at hI
        simp only [VectorReLUNet.admissible, dif_neg ht, hI, sel_univ]
    have admA (k : ℕ) (hk : k ≤ LA) (I : Finset (Fin (p k))) (hI : C.admissible k I) :
        A.admissible k (sel _ _ (pA k hk) I) := by
      cases k with
      | zero =>
        change I = Finset.univ at hI
        change sel _ _ (pA 0 hk) I = Finset.univ
        rw [hI, sel_univ]
      | succ k =>
        refine adm_succ C A k k (by omega) (pA' k (by omega)) ?_ I hI
        intro h₁ h₂ i j hop
        exact opp_trans _ _ _ _ (pA' k h₂) (pA k (by omega)) _ _ _ _
          (wA ⟨k, by omega⟩ h₂) (cA ⟨k, by omega⟩ h₂) i j hop
    have admHS (t : ℕ) (ht : t ≤ LH) (I : Finset (Fin (p (LA + (t + 1)))))
        (hI : C.admissible (LA + (t + 1)) I) :
        H.admissible (t + 1) (sel _ _ (pH (t + 1) (by omega)) I) := by
      refine adm_succ C H (LA + t) t (by omega) (pH (t + 1) (by omega)) ?_ I hI
      intro h₁ h₂ i j hop
      cases t with
      | zero => exact opp_merge i j hop
      | succ t =>
        obtain ⟨hw, hb⟩ := wcShift (t + 1) (by omega) ht
        exact opp_trans _ _ _ _ (pH (t + 1 + 1) (by omega)) (pH (t + 1) (by omega)) _ _ _ _
          hw hb i j hop
    have layerA (k : Fin (LA + LH + 1)) (hk : k.val < LA) :
        C.layerSSNP k ≤ A.layerSSNP ⟨k.val, by omega⟩ := by
      apply layer_le
      intro I J hI hJ
      have hn := sn_trans _ _ _ _ (pA' k.val hk) (pA k.val (by omega)) (C.weight k)
        (A.weight ⟨k.val, by omega⟩) I J (wA k hk)
      exact hn.le.trans (le_layer A ⟨k.val, by omega⟩ _ _
        (admA (k.val + 1) (by omega) I hI) (admA k.val (by omega) J hJ))
    have layerH (t : ℕ) (hp : 0 < t) (ht : t ≤ LH) :
        C.layerSSNP ⟨LA + t, shift t ht⟩ ≤ H.layerSSNP ⟨t, by omega⟩ := by
      apply layer_le
      intro I J hI hJ
      have hn := sn_trans _ _ _ _ (pH (t + 1) (by omega)) (pH t hp)
        (C.weight ⟨LA + t, shift t ht⟩) (H.weight ⟨t, by omega⟩) I J (wcShift t hp ht).1
      refine hn.le.trans (le_layer H ⟨t, by omega⟩ _ _ (admHS t ht I hI) ?_)
      cases t with
      | zero => omega
      | succ t => exact admHS t (by omega) J hJ
    have layerM : C.layerSSNP m ≤ H.layerSSNP b * A.layerSSNP a := by
      apply layer_le
      intro I J hI hJ
      let I' := sel _ _ (pH 1 (by omega)) I
      let J' := sel _ _ (pA LA le_rfl) J
      let D := (A.weight a).submatrix mid id
      have hdim : 0 < H.p 0 := H.positiveWidth ⟨0, by omega⟩
      have hm := sn_trans _ _ _ _ (pH 1 (by omega)) (pA LA le_rfl) (C.weight m) W I J wM
      have hmul := sn_mul _ _ _ hdim (H.weight b) D I' J'
      have hHA : H.p 0 = A.p (LA + 1) := H.inputWidth.trans A.outputWidth.symm
      have ha := sn_trans _ _ _ _ hHA rfl D (A.weight a) Finset.univ J'
        (fun _ _ => rfl)
      have ha' : sn _ _ D Finset.univ J' = A.submatrixNorm a Finset.univ J' := by
        have hj (n : ℕ) (hh : n = n) (K : Finset (Fin n)) : sel n n hh K = K := by
          ext i
          simp [sel_mem]
        simpa only [sel_univ, hj] using ha
      have hHr : H.submatrixNorm b I' Finset.univ ≤ H.layerSSNP b :=
        le_layer H b I' Finset.univ (admHS 0 (by omega) I hI) rfl
      have hAr : A.submatrixNorm a Finset.univ J' ≤ A.layerSSNP a :=
        le_layer A a Finset.univ J' (by simp [a, VectorReLUNet.admissible]) (admA LA le_rfl J hJ)
      calc
        _ ≤ sn _ _ W I' J' := hm.le
        _ ≤ H.submatrixNorm b I' Finset.univ * sn _ _ D Finset.univ J' := hmul
        _ ≤ _ := by
          rw [ha']
          exact mul_le_mul hHr hAr (sub_nonneg A a _ _) (layer_nonneg H b)
    let fA (i : Fin LA) := C.layerSSNP (Fin.castAdd (LH + 1) i)
    let gA (i : Fin LA) := A.layerSSNP i.castSucc
    let fH (i : Fin LH) := C.layerSSNP (Fin.natAdd LA i.succ)
    let gH (i : Fin LH) := H.layerSSNP i.succ
    have hPA : (∏ i, fA i) ≤ ∏ i, gA i := by
      apply Finset.prod_le_prod
      · intro i _
        exact layer_nonneg C _
      · intro i _
        exact layerA (Fin.castAdd (LH + 1) i) (show i.val < LA from i.isLt)
    have hPH : (∏ i, fH i) ≤ ∏ i, gH i := by
      apply Finset.prod_le_prod
      · intro i _
        exact layer_nonneg C _
      · intro i _
        exact layerH (i.val + 1) (by omega) (by omega)
    have hPC : C.ssnp = (∏ i, fA i) * (C.layerSSNP m * ∏ i, fH i) := by
      calc
        C.ssnp = (∏ i, fA i) * ∏ i : Fin (LH + 1), C.layerSSNP (Fin.natAdd LA i) :=
          Fin.prod_univ_add (a := LA) (b := LH + 1) (fun i => C.layerSSNP i)
        _ = _ := congrArg (fun r : ℝ => (∏ i, fA i) * r)
          (Fin.prod_univ_succ (fun i : Fin (LH + 1) => C.layerSSNP (Fin.natAdd LA i)))
    have hPH' : H.ssnp = H.layerSSNP b * ∏ i, gH i := by
      exact Fin.prod_univ_succ (fun k => H.layerSSNP k)
    have hPA' : A.ssnp = (∏ i, gA i) * A.layerSSNP a := by
      exact Fin.prod_univ_castSucc (fun k => A.layerSSNP k)
    have hPNH : 0 ≤ ∏ i, fH i := by
      apply Finset.prod_nonneg
      intro i _
      exact layer_nonneg C _
    have hPNC : 0 ≤ C.layerSSNP m * ∏ i, fH i := mul_nonneg (layer_nonneg C m) hPNH
    rw [hPC, hPH', hPA']
    calc
      _ ≤ (∏ i, gA i) * ((H.layerSSNP b * A.layerSSNP a) * ∏ i, gH i) :=
        mul_le_mul hPA (mul_le_mul layerM hPH hPNH
          (mul_nonneg (layer_nonneg H b) (layer_nonneg A a))) hPNC (by
            apply Finset.prod_nonneg
            intro i _
            exact layer_nonneg A _)
      _ = _ := by ring
  /- @proof-region region.target-node.session.10ee247d65a6e639 end -/

end Statlib.Imported
