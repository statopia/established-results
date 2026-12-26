import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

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
theorem scalar_network_depth_padding_bf45c078 : ∀ (d H L W : ℕ) (hHL : H ≤ L) (N : ReLUNet d H)
    (hWidth : ∀ k : Fin (H + 2), N.p k.val ≤ W)
    (a : ℝ) (hLower : ∀ x : UnitCube d, a ≤ N.eval (fun j => (x j : ℝ))),
    ∃ P : ReLUNet d L,
      (∀ k : Fin (L + 2), P.p k.val ≤ W) ∧
      P.ssnp ≤ N.ssnp ∧
      (∀ x : UnitCube d, P.eval (fun j => (x j : ℝ)) = N.eval (fun j => (x j : ℝ))) := by
  /- @proof-region region.target-node.session.7a43c61769fe04fe begin -/
  intro d H L W hHL N hWidth a hLower
  have step (m : ℕ) (M : ReLUNet d m)
      (hw : ∀ k : Fin (m + 2), M.p k.val ≤ W)
      (ha : ∀ x : UnitCube d, a ≤ M.eval (fun j => (x j : ℝ))) :
      ∃ P : ReLUNet d (m + 1),
        (∀ k : Fin (m + 1 + 2), P.p k.val ≤ W) ∧ P.ssnp ≤ M.ssnp ∧
        (∀ x : UnitCube d, P.eval (fun j => (x j : ℝ)) = M.eval (fun j => (x j : ℝ))) := by
    let C : ℝ := max 0 (-a)
    let p : ℕ → ℕ := fun k => if k ≤ m + 1 then M.p k else 1
    have hp (k : ℕ) (hk : k ≤ m + 1) : p k = M.p k := if_pos hk
    have hend : p (m + 1 + 1) = 1 := if_neg (by omega)
    let P : ReLUNet d (m + 1) := {
      p := p
      inputWidth := (hp 0 (by omega)).trans M.inputWidth
      outputWidth := hend
      positiveWidth := by
        intro k
        by_cases h : k.val ≤ m + 1
        · rw [hp _ h]
          exact M.positiveWidth ⟨k.val, by omega⟩
        · simp [p, h]
      weight := fun k i j => if hk : k.val ≤ m then
        M.weight ⟨k.val, by omega⟩ (Fin.cast (hp _ (by omega)) i)
          (Fin.cast (hp _ (by omega)) j)
        else 1
      bias := fun k i => if hk : k.val ≤ m then
        M.bias ⟨k.val, by omega⟩ (Fin.cast (hp _ (by omega)) i) +
          (if k.val = m then C else 0)
        else -C
    }
    have hp' (k : ℕ) (hk : k ≤ m + 1) : P.p k = M.p k := hp k hk
    let e (k : ℕ) (hk : k ≤ m + 1) : Fin (P.p k) ≃ Fin (M.p k) :=
      finCongr (hp' k hk)
    have hwcopy (k : Fin (m + 2)) (hk : k.val ≤ m)
        (i : Fin (P.p (k.val + 1))) (j : Fin (P.p k.val)) :
        P.weight k i j = M.weight ⟨k.val, by omega⟩ (e _ (by omega) i) (e _ (by omega) j) := by
      change (if h : k.val ≤ m then _ else _) = _
      rw [dif_pos hk]
      rfl
    have hbcopy (k : Fin (m + 2)) (hk : k.val ≤ m) (i : Fin (P.p (k.val + 1))) :
        P.bias k i = M.bias ⟨k.val, by omega⟩ (e _ (by omega) i) +
          (if k.val = m then C else 0) := by
      change (if h : k.val ≤ m then _ else _) = _
      rw [dif_pos hk]
      rfl
    have hwlast (i : Fin (P.p (m + 1 + 1))) (j : Fin (P.p (m + 1))) :
        P.weight (Fin.last (m + 1)) i j = 1 := by
      change (if h : m + 1 ≤ m then _ else _) = _
      rw [dif_neg (by omega)]
    have hblast (i : Fin (P.p (m + 1 + 1))) : P.bias (Fin.last (m + 1)) i = -C := by
      change (if h : m + 1 ≤ m then _ else _) = _
      rw [dif_neg (by omega)]
    have hmid : P.p (m + 1) = 1 := (hp' _ le_rfl).trans M.outputWidth
    have hsingle (i j : Fin (M.p (m + 1))) : i = j :=
      (finCongr M.outputWidth).injective (Subsingleton.elim _ _)
    refine ⟨P, ?_, ?_, ?_⟩
    · intro k
      change p k.val ≤ W
      by_cases h : k.val ≤ m + 1
      · rw [hp _ h]
        exact hw ⟨k.val, by omega⟩
      · have hW := hw ⟨m + 1, by omega⟩
        rw [M.outputWidth] at hW
        simpa [p, h] using hW
    · classical
      have hNorm (r s r' s' : ℕ) (hr : r = r') (hs : s = s')
          (A : Matrix (Fin r) (Fin s) ℝ) (B : Matrix (Fin r') (Fin s') ℝ)
          (hA : ∀ i j, A i j = B (finCongr hr i) (finCongr hs j))
          (I : Finset (Fin r)) (J : Finset (Fin s)) :
          let f := fun (K : Finset (Fin r)) (T : Finset (Fin s)) =>
            if K = ∅ ∨ T = ∅ then (0 : ℝ) else
              ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
                (A.submatrix (fun i : {i // i ∈ K} => i.val) (fun j : {j // j ∈ T} => j.val)))‖
          let K := I.map (finCongr hr).toEmbedding
          let T := J.map (finCongr hs).toEmbedding
          f I J = if K = ∅ ∨ T = ∅ then 0 else
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
              (B.submatrix (fun i : {i // i ∈ K} => i.val) (fun j : {j // j ∈ T} => j.val)))‖ := by
        subst r'
        subst s'
        have hAB : A = B := funext fun i => funext fun j => hA i j
        subst B
        let g (K : Finset (Fin r)) (T : Finset (Fin s)) : ℝ :=
          if K = ∅ ∨ T = ∅ then 0 else
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
              (A.submatrix (fun i : {i // i ∈ K} => i.val) (fun j : {j // j ∈ T} => j.val)))‖
        change g I J = g (I.map (finCongr rfl).toEmbedding) (J.map (finCongr rfl).toEmbedding)
        simp
      have hAd (k : ℕ) (hk : k ≤ m) (I : Finset (Fin (P.p k)))
          (hI : P.admissible k I) : M.admissible k (I.map (e k (by omega)).toEmbedding) := by
        cases k with
        | zero =>
          change I = Finset.univ at hI
          change I.map (e 0 (by omega)).toEmbedding = Finset.univ
          rw [hI, Finset.map_univ_equiv]
        | succ k =>
          have hkm : k < m := by omega
          have hkmp : k < m + 1 := by omega
          simp only [ReLUNet.admissible, dif_pos hkm, dif_pos hkmp] at hI ⊢
          intro i j hi hj hij
          obtain ⟨i', hi', rfl⟩ := Finset.mem_map.mp hi
          obtain ⟨j', hj', rfl⟩ := Finset.mem_map.mp hj
          have hne : i' ≠ j' := fun h => hij (congrArg _ h)
          intro hop
          apply hI i' j' hi' hj' hne
          have hb (t : Fin (P.p (k + 1))) : P.bias ⟨k, by omega⟩ t =
              M.bias ⟨k, by omega⟩ (e (k + 1) (by omega) t) := by
            rw [hbcopy ⟨k, by omega⟩ (show k ≤ m by omega)]
            simp [show k ≠ m by omega]
          have hwop := congrArg Prod.fst hop
          have hbop := congrArg Prod.snd hop
          congr 1
          · ext t
            change P.weight ⟨k, by omega⟩ i' t = -P.weight ⟨k, by omega⟩ j' t
            rw [hwcopy ⟨k, by omega⟩ (show k ≤ m by omega),
              hwcopy ⟨k, by omega⟩ (show k ≤ m by omega)]
            exact congrFun hwop (e k (by omega) t)
          · rw [hb i', hb j']
            exact hbop
      let S {l : ℕ} (Q : ReLUNet d l) (k : Fin (l + 1)) : Set ℝ :=
        {b | ∃ I J, Q.admissible (k.val + 1) I ∧ Q.admissible k.val J ∧
          b = Q.submatrixNorm k I J}
      have hBdd {l : ℕ} (Q : ReLUNet d l) (k : Fin (l + 1)) : BddAbove (S Q k) := by
        apply Set.Finite.bddAbove
        refine (Set.finite_range (fun ij : Finset (Fin (Q.p (k.val + 1))) ×
          Finset (Fin (Q.p k.val)) => Q.submatrixNorm k ij.1 ij.2)).subset ?_
        rintro b ⟨I, J, _, _, rfl⟩
        exact ⟨(I, J), rfl⟩
      have hAdExists {l : ℕ} (Q : ReLUNet d l) (k : ℕ) : ∃ I, Q.admissible k I := by
        cases k with
        | zero => exact ⟨Finset.univ, rfl⟩
        | succ k =>
          by_cases h : k < l
          · refine ⟨∅, ?_⟩
            simp [ReLUNet.admissible, h]
          · exact ⟨Finset.univ, by simp [ReLUNet.admissible, h]⟩
      have hSne {l : ℕ} (Q : ReLUNet d l) (k : Fin (l + 1)) : (S Q k).Nonempty := by
        obtain ⟨I, hI⟩ := hAdExists Q (k.val + 1)
        obtain ⟨J, hJ⟩ := hAdExists Q k.val
        exact ⟨_, I, J, hI, hJ, rfl⟩
      have hSnonneg {l : ℕ} (Q : ReLUNet d l) (k : Fin (l + 1)) (b : ℝ)
          (hb : b ∈ S Q k) : 0 ≤ b := by
        obtain ⟨I, J, _, _, rfl⟩ := hb
        unfold ReLUNet.submatrixNorm
        split
        · exact le_rfl
        · exact norm_nonneg _
      have hLayerNonneg {l : ℕ} (Q : ReLUNet d l) (k : Fin (l + 1)) : 0 ≤ Q.layerSSNP k := by
        obtain ⟨b, hb⟩ := hSne Q k
        exact (hSnonneg Q k b hb).trans (le_csSup (hBdd Q k) hb)
      have hCopyLayer (k : Fin (m + 1)) : P.layerSSNP k.castSucc ≤ M.layerSSNP k := by
        change sSup (S P k.castSucc) ≤ sSup (S M k)
        refine csSup_le (hSne P k.castSucc) ?_
        rintro b ⟨I, J, hI, hJ, rfl⟩
        by_cases hEmp : I = ∅
        · rw [ReLUNet.submatrixNorm, if_pos (Or.inl hEmp)]
          exact hLayerNonneg M k
        let K := I.map (e (k.val + 1) (by omega)).toEmbedding
        let T := J.map (e k.val (by omega)).toEmbedding
        have hT : M.admissible k.val T := hAd k.val (by omega) J hJ
        have hK : M.admissible (k.val + 1) K := by
          by_cases hk : k.val < m
          · exact hAd (k.val + 1) (by omega) I hI
          · have hkm : k.val = m := by omega
            have hke : k = (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) := Fin.ext hkm
            subst k
            change M.admissible (m + 1) K
            simp only [ReLUNet.admissible, dif_neg (lt_irrefl m)]
            obtain ⟨i, hi⟩ := (Finset.eq_empty_or_nonempty I).resolve_left hEmp
            ext j
            exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_map.mpr ⟨i, hi, hsingle _ _⟩⟩
        have hSub : P.submatrixNorm k.castSucc I J = M.submatrixNorm k K T := by
          unfold ReLUNet.submatrixNorm
          exact hNorm _ _ _ _ (hp' (k.val + 1) (by omega)) (hp' k.val (by omega)) _ _
            (hwcopy k.castSucc (show k.val ≤ m by omega)) I J
        exact hSub.le.trans (le_csSup (hBdd M k) ⟨K, T, hK, hT, rfl⟩)
      have hLast : P.layerSSNP (Fin.last (m + 1)) ≤ 1 := by
        change sSup (S P (Fin.last (m + 1))) ≤ 1
        refine csSup_le (hSne P (Fin.last (m + 1))) ?_
        rintro b ⟨I, J, _, _, rfl⟩
        by_cases hi : I = ∅ ∨ J = ∅
        · rw [ReLUNet.submatrixNorm, if_pos hi]
          norm_num
        rw [ReLUNet.submatrixNorm, if_neg hi]
        obtain ⟨i, hiI⟩ := (Finset.eq_empty_or_nonempty I).resolve_left (fun h => hi (Or.inl h))
        obtain ⟨j, hjJ⟩ := (Finset.eq_empty_or_nonempty J).resolve_left (fun h => hi (Or.inr h))
        let R := {t : Fin (P.p (m + 1 + 1)) // t ∈ I}
        let T := {t : Fin (P.p (m + 1)) // t ∈ J}
        let ir : R := ⟨i, hiI⟩
        let jt : T := ⟨j, hjJ⟩
        have hr (i₁ i₂ : R) : i₁ = i₂ :=
          Subtype.ext ((finCongr P.outputWidth).injective (Subsingleton.elim _ _))
        have ht (j₁ j₂ : T) : j₁ = j₂ :=
          Subtype.ext ((finCongr hmid).injective (Subsingleton.elim _ _))
        have hsum {ι : Type} [Fintype ι] (i₀ : ι) (h : ∀ i : ι, i = i₀) (f : ι → ℝ) :
            ∑ i, f i = f i₀ := by
          refine Finset.sum_eq_single i₀ (fun i _ hne => (hne (h i)).elim) ?_
          intro hn
          exact (hn (Finset.mem_univ i₀)).elim
        have hnorm {ι : Type} [Fintype ι] (i₀ : ι) (h : ∀ i : ι, i = i₀)
            (v : EuclideanSpace ℝ ι) : ‖v‖ = ‖v.ofLp i₀‖ := by
          rw [EuclideanSpace.norm_eq, hsum i₀ h, Real.sqrt_sq (norm_nonneg _)]
        let A : Matrix R T ℝ := (P.weight (Fin.last (m + 1))).submatrix Subtype.val Subtype.val
        have hA (i₁ : R) (j₁ : T) : A i₁ j₁ = 1 := hwlast i₁.val j₁.val
        change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ ≤ 1
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro v
        simp only [one_mul]
        change ‖(Matrix.toEuclideanLin A) v‖ ≤ ‖v‖
        rw [hnorm ir (fun i₁ => hr i₁ ir), hnorm jt (fun j₁ => ht j₁ jt),
          Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
        have hmul : A.mulVec v.ofLp ir = v.ofLp jt := by
          change (∑ j₁ : T, A ir j₁ * v.ofLp j₁) = v.ofLp jt
          rw [hsum jt (fun j₁ => ht j₁ jt), hA, one_mul]
        rw [hmul]
      rw [ReLUNet.ssnp, Fin.prod_univ_castSucc, ReLUNet.ssnp]
      calc
        _ ≤ (∏ k : Fin (m + 1), P.layerSSNP k.castSucc) * 1 := by
          gcongr
          exact Finset.prod_nonneg fun k _ => hLayerNonneg P k.castSucc
        _ ≤ _ := by
          rw [mul_one]
          exact Finset.prod_le_prod (fun k _ => hLayerNonneg P k.castSucc) (fun k _ => hCopyLayer k)
    · intro x
      let u : Fin d → ℝ := fun j => (x j : ℝ)
      have hAffine (k : Fin (m + 2)) (hk : k.val ≤ m)
          (z : Fin (P.p k.val) → ℝ) (v : Fin (M.p k.val) → ℝ)
          (hz : ∀ j, z j = v (e _ (by omega) j)) (i : Fin (P.p (k.val + 1))) :
          P.affine k z i = M.affine ⟨k.val, by omega⟩ v (e _ (by omega) i) +
            (if k.val = m then C else 0) := by
        unfold ReLUNet.affine
        rw [hbcopy k hk]
        have hs : (∑ j, P.weight k i j * z j) =
            ∑ j, M.weight ⟨k.val, by omega⟩ (e _ (by omega) i) j * v j := by
          apply Finset.sum_equiv (e _ (by omega))
          · simp
          · intro j _
            rw [hwcopy k hk, hz j]
        rw [hs, add_assoc]
      have hHidden (k : ℕ) (hk : k ≤ m) (i : Fin (P.p k)) :
          P.hiddenEval u k (by omega) i = M.hiddenEval u k hk (e _ (by omega) i) := by
        induction k with
        | zero =>
          change u (Fin.cast P.inputWidth i) = u (Fin.cast M.inputWidth (e 0 (by omega) i))
          rfl
        | succ k ih =>
          simp only [ReLUNet.hiddenEval]
          rw [hAffine (⟨k, by omega⟩ : Fin (m + 2)) (show k ≤ m by omega) _ _ (ih (by omega))]
          simp [show k ≠ m by omega]
      have hnonneg : 0 ≤ M.eval u + C := by
        have h₁ : a ≤ M.eval u := ha x
        have h₂ : -a ≤ C := le_max_right _ _
        linarith
      have hHiddenLast (i : Fin (P.p (m + 1))) :
          P.hiddenEval u (m + 1) le_rfl i = M.eval u + C := by
        simp only [ReLUNet.hiddenEval]
        rw [hAffine (⟨m, by omega⟩ : Fin (m + 2)) (show m ≤ m from le_rfl) _ _ (hHidden m le_rfl)]
        have hrow : e (m + 1) le_rfl i = Fin.cast M.outputWidth.symm (0 : Fin 1) := hsingle _ _
        rw [hrow]
        change max (M.eval u + (if m = m then C else 0)) 0 = M.eval u + C
        rw [if_pos rfl, max_eq_left hnonneg]
      change P.affine (Fin.last (m + 1)) (P.hiddenEval u (m + 1) le_rfl)
        (Fin.cast P.outputWidth.symm (0 : Fin 1)) = M.eval u
      simp only [ReLUNet.affine, hblast]
      have hs : (∑ j : Fin (P.p (m + 1)),
          P.weight (Fin.last (m + 1)) (Fin.cast P.outputWidth.symm (0 : Fin 1)) j *
            P.hiddenEval u (m + 1) le_rfl j) = M.eval u + C := by
        calc
          _ = ∑ _j : Fin 1, (M.eval u + C) := by
            refine Finset.sum_equiv (s := Finset.univ) (t := Finset.univ)
              (finCongr hmid) (fun j => ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ j⟩) ?_
            intro j _
            rw [hwlast, one_mul, hHiddenLast]
          _ = _ := Fin.sum_univ_one _
      exact (congrArg (fun t : ℝ => t + -C) hs).trans (by ring)
  induction L, hHL using Nat.le_induction with
  | base => exact ⟨N, hWidth, le_rfl, fun _ => rfl⟩
  | succ l _ ih =>
    obtain ⟨Q, hQw, hQs, hQe⟩ := ih
    obtain ⟨P, hPw, hPs, hPe⟩ := step l Q hQw (fun x => by rw [hQe x]; exact hLower x)
    exact ⟨P, hPw, hPs.trans hQs, fun x => (hPe x).trans (hQe x)⟩
  /- @proof-region region.target-node.session.7a43c61769fe04fe end -/

end

end Statlib.Imported
