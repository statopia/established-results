import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092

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
theorem parallel_scanners_with_carrier_52567d2d : ∀ (d r q t n W : ℕ) (hd : 0 < d) (hr : 0 < r) (hq : 0 < q) (ht : 0 < t)
    (sel : Fin r → Fin d) (V : Fin t → VectorReLUNet r q n)
    (g : Fin (n + 1) → ℝ) (R : ℝ)
    (hVw : ∀ e : Fin t, (V e).width ≤ W)
    (hVg : ∀ (e : Fin t) (k : Fin (n + 1)), (V e).layerSSNP k ≤ g k)
    (hg0 : ∀ k : Fin (n + 1), 0 ≤ g k)
    (hgR : (∏ k : Fin (n + 1), g k) ≤ R) (hR : 1 ≤ R),
    ∃ (P : VectorReLUNet d (t * q + d) n)
      (out : (Fin t × Fin q) ↪ Fin (t * q + d))
      (keep : Fin d ↪ Fin (t * q + d)),
      P.width ≤ t * W + d ∧
      P.ssnp ≤ ((t * r + d : ℕ) : ℝ) * R ∧
      ∀ x : UnitCube d,
        (∀ (e : Fin t) (j : Fin q),
          P.eval (fun i : Fin d => (x i : ℝ)) (out (e, j)) =
            (V e).eval (fun i : Fin r => (x (sel i) : ℝ)) j) ∧
        (∀ i : Fin d, P.eval (fun k : Fin d => (x k : ℝ)) (keep i) = (x i : ℝ)) := by
  /- @proof-region region.target-node.session.6109bf94d350bae8 begin -/
  classical
  intro d r q t n W hd hr hq ht sel V g R hVw hVg hg0 hgR hR
  let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let S := (Finset.univ : Finset (Fin (n + 1))).erase last
  have hscale : ∃ c : Fin (n + 1) → ℝ, (∀ k, 0 < c k) ∧
      (∏ k, c k) = 1 ∧ (∏ k, max (g k) (c k)) ≤ R := by
    have hex : ∃ v : Fin (n + 1) → ℝ, (∀ k, 0 < v k) ∧ (∀ k, g k ≤ v k) ∧
        (∏ k, v k) ≤ R := by
      by_cases h : ∀ k, 0 < g k
      · exact ⟨g, h, fun _ => le_rfl, hgR⟩
      · push_neg at h
        obtain ⟨i, hi⟩ := h
        have hgi : g i = 0 := le_antisymm hi (hg0 i)
        let A : ℝ := ∏ k ∈ (Finset.univ.erase i), max 1 (g k)
        have hA : 1 ≤ A := by
          simpa [A] using (Finset.prod_le_prod (f := fun _ : Fin (n + 1) => (1 : ℝ))
            (g := fun k => max 1 (g k)) (s := Finset.univ.erase i)
            (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _))
        have hAp : 0 < A := zero_lt_one.trans_le hA
        let v (k : Fin (n + 1)) := if g k = 0 then A⁻¹ else g k
        have hvp (k) : 0 < v k := by
          by_cases hk : g k = 0
          · simpa [v, hk] using inv_pos.mpr hAp
          · simpa [v, hk] using lt_of_le_of_ne (hg0 k) (Ne.symm hk)
        refine ⟨v, hvp, ?_, ?_⟩
        · intro k
          by_cases hk : g k = 0
          · rw [hk]; exact (hvp k).le
          · simp [v, hk]
        · have hh : (∏ k ∈ Finset.univ.erase i, v k) ≤ A := by
            apply Finset.prod_le_prod (fun k _ => (hvp k).le)
            intro k _
            by_cases hk : g k = 0
            · exact (show v k ≤ 1 by simpa [v, hk] using inv_le_one_of_one_le₀ hA).trans (le_max_left _ _)
            · simpa [v, hk] using le_max_right (1 : ℝ) (g k)
          rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
          calc
            v i * (∏ k ∈ Finset.univ.erase i, v k) ≤ v i * A :=
              mul_le_mul_of_nonneg_left hh (hvp i).le
            _ = 1 := by simp [v, hgi, hAp.ne']
            _ ≤ R := hR
    obtain ⟨v, hvp, hgv, hvR⟩ := hex
    let B : ℝ := ∏ k ∈ S, v k
    have hB : 0 < B := Finset.prod_pos (fun k _ => hvp k)
    let c (k : Fin (n + 1)) := if k = last then B⁻¹ else v k
    have hc (k : Fin (n + 1)) : 0 < c k := by
      by_cases hk : k = last
      · simpa [c, hk] using inv_pos.mpr hB
      · simpa [c, hk] using hvp k
    have hcS : (∏ k ∈ S, c k) = B := by
      apply Finset.prod_congr rfl
      intro k hk
      simp [c, (Finset.mem_erase.mp hk).1]
    refine ⟨c, hc, ?_, ?_⟩
    · rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ last)]
      change c last * (∏ k ∈ S, c k) = 1
      simp [hcS, c, hB.ne']
    · rw [← Finset.mul_prod_erase Finset.univ (fun k => max (g k) (c k)) (Finset.mem_univ last)]
      have hh : (∏ k ∈ S, max (g k) (c k)) = B := by
        apply Finset.prod_congr rfl
        intro k hk
        simp [c, (Finset.mem_erase.mp hk).1, max_eq_right (hgv k)]
      change max (g last) (c last) * (∏ k ∈ S, max (g k) (c k)) ≤ R
      rw [hh]
      have hvl : v last * B ≤ R := (Finset.mul_prod_erase Finset.univ v (Finset.mem_univ last)).le.trans hvR
      rcases le_total (g last) (c last) with h | h
      · rw [max_eq_right h]
        simpa [c, hB.ne'] using hR
      · rw [max_eq_left h]
        exact (mul_le_mul_of_nonneg_right (hgv last) hB.le).trans hvl
  obtain ⟨c, hc, hcprod, hcR⟩ := hscale
  have hwidth {a b l : ℕ} (N : VectorReLUNet a b l) (k : Fin (l + 2)) : N.p k.val ≤ N.width :=
    Finset.le_sup (f := fun k : Fin (l + 2) => N.p k.val) (Finset.mem_univ k)
  have hrW : r ≤ W := by
    let e : Fin t := ⟨0, ht⟩
    exact ((V e).inputWidth ▸ hwidth (V e) ⟨0, by omega⟩).trans (hVw e)
  have selectNorm {a b l : ℕ} (N : VectorReLUNet a b l) (k : Fin (l + 1))
      (f : Fin (N.p (k.val + 1)) → Fin (N.p k.val)) (s M : ℝ) (hs : 0 ≤ s) (hM : 1 ≤ M)
      (hw : ∀ i j, N.weight k i j = if f i = j then s else 0)
      (hcount : ∀ j, (∑ i, if f i = j then (1 : ℝ) else 0) ≤ M) :
      N.layerSSNP k ≤ s * M := by
    have hsub (I : Finset (Fin (N.p (k.val + 1)))) (J : Finset (Fin (N.p k.val))) :
        N.submatrixNorm k I J ≤ s * M := by
      unfold VectorReLUNet.submatrixNorm
      have hM0 : 0 ≤ M := zero_le_one.trans hM
      split_ifs
      · positivity
      let A := (N.weight k).submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)
      let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      change ‖T‖ ≤ s * M
      apply ContinuousLinearMap.opNorm_le_bound T (mul_nonneg hs hM0)
      intro x
      let z (j : Fin (N.p k.val)) : ℝ := if hj : j ∈ J then x.ofLp ⟨j, hj⟩ else 0
      have hrow (i : {i // i ∈ I}) : (T x).ofLp i = s * z (f i.val) := by
        change ((Matrix.toEuclideanLin A) x).ofLp i = _
        rw [Matrix.toEuclideanLin_apply]
        change (∑ j : {j // j ∈ J}, N.weight k i.val j.val * x.ofLp j) = _
        calc
          _ = ∑ j : {j // j ∈ J}, N.weight k i.val j.val * z j.val := by
            apply Finset.sum_congr rfl
            intro j _
            simp [z, j.property]
          _ = ∑ j ∈ J, N.weight k i.val j * z j :=
            (Finset.sum_subtype J (fun _ => Iff.rfl) (fun j => N.weight k i.val j * z j)).symm
          _ = _ := by
            simp only [hw, ite_mul, zero_mul, Finset.sum_ite_eq]
            by_cases h : f i.val ∈ J <;> simp [h, z]
      have hzin : (∑ j : Fin (N.p k.val), (z j)^2) = ‖x‖^2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc
          _ = ∑ j ∈ J, (z j)^2 := by
            have he : Finset.univ.filter (fun j => j ∈ J) = J := by ext j; simp
            rw [← he, Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : j ∈ J <;> simp [z, h]
          _ = ∑ j : {j // j ∈ J}, (z j.val)^2 := Finset.sum_subtype J (fun _ => Iff.rfl) _
          _ = _ := by
            apply Finset.sum_congr rfl
            intro j _
            simp [z, j.property, Real.norm_eq_abs, sq_abs]
      have hsq : ‖T x‖^2 ≤ s^2 * (M * ‖x‖^2) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [hrow, Real.norm_eq_abs, sq_abs, mul_pow]
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
        rw [← hzin]
        calc
          (∑ i : {i // i ∈ I}, (z (f i.val))^2) ≤ ∑ i, (z (f i))^2 := by
            rw [← Finset.sum_subtype I (fun _ => Iff.rfl) (fun i => (z (f i))^2)]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (by intros; positivity)
          _ = ∑ i, ∑ j, (if f i = j then (1 : ℝ) else 0) * (z j)^2 := by
            apply Finset.sum_congr rfl
            intro i _
            simp [ite_mul, Finset.sum_ite_eq]
          _ ≤ M * ∑ j, (z j)^2 := by
            rw [Finset.sum_comm, Finset.mul_sum]
            apply Finset.sum_le_sum
            intro j _
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hcount j) (sq_nonneg _)
      have hh : s^2 * (M * ‖x‖^2) ≤ (s * M * ‖x‖)^2 := by
        rw [mul_pow, mul_pow]
        calc
          s^2 * (M * ‖x‖^2) ≤ s^2 * (M^2 * ‖x‖^2) := by
            gcongr
            nlinarith [mul_nonneg hM0 (sub_nonneg.mpr hM)]
          _ = _ := by ring
      nlinarith [hsq.trans hh, norm_nonneg (T x), mul_nonneg (mul_nonneg hs hM0) (norm_nonneg x)]
    unfold VectorReLUNet.layerSSNP
    apply csSup_le
    · have adm (i : ℕ) (hi : i ≤ l+1) : ∃ I, N.admissible i I := by
        cases i with
        | zero => exact ⟨Finset.univ, rfl⟩
        | succ i =>
          by_cases h : i < l
          · let j : Fin (N.p (i+1)) := ⟨0, N.positiveWidth ⟨i+1, by omega⟩⟩
            refine ⟨{j}, ?_⟩
            simp only [VectorReLUNet.admissible, dif_pos h, Finset.mem_singleton]
            rintro a b rfl rfl hab
            exact (hab rfl).elim
          · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, h]⟩
      obtain ⟨I, hI⟩ := adm (k.val+1) (by omega)
      obtain ⟨J, hJ⟩ := adm k.val (by omega)
      exact ⟨_, I, J, hI, hJ, rfl⟩
    · rintro _ ⟨I, J, _, _, rfl⟩
      exact hsub I J
  let K : VectorReLUNet d d n :=
    { p := fun _ => d
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun _ => hd
      weight := fun k i j => if i = j then c k else 0
      bias := fun _ _ => 0 }
  have hKw : K.width ≤ d := Finset.sup_le (fun _ _ => le_rfl)
  have hKg (k : Fin (n + 1)) : K.layerSSNP k ≤ c k := by
    rw [← mul_one (c k)]
    apply selectNorm K k id (c k) 1 (hc k).le le_rfl (fun _ _ => rfl)
    intro j
    change (∑ i : Fin d, if i = j then (1 : ℝ) else 0) ≤ 1
    simp [eq_comm]
  have hKa (k : Fin (n + 1)) (z : Fin d → ℝ) (i : Fin d) : K.affine k z i = c k * z i := by
    change (∑ j, (if i = j then c k else 0) * z j) + 0 = _
    simp [ite_mul, Finset.sum_ite_eq]
  have hKe (x : UnitCube d) (i : Fin d) : K.eval (fun j => (x j : ℝ)) i = (x i : ℝ) := by
    let F (k : ℕ) (hk : k ≤ n) : ℝ := ∏ j : Fin k, c ⟨j.val, by omega⟩
    have hF0 (k : ℕ) (hk : k ≤ n) : 0 ≤ F k hk :=
      (Finset.prod_pos (fun _ _ => hc _)).le
    have hh (k : ℕ) (hk : k ≤ n) (i : Fin d) :
        K.hiddenEval (fun j => (x j : ℝ)) k hk i = F k hk * (x i : ℝ) := by
      induction k with
      | zero => simp [F, VectorReLUNet.hiddenEval, K]
      | succ k ih =>
        have hk' : k ≤ n := by omega
        have he : F (k+1) hk = F k hk' * c ⟨k, by omega⟩ := by
          simp only [F, Fin.prod_univ_castSucc]
          rfl
        simp only [VectorReLUNet.hiddenEval, hKa, ih, he]
        rw [max_eq_left (mul_nonneg (hc _).le (mul_nonneg (hF0 k hk') (x i).property.1))]
        ring
    have he : F n le_rfl * c last = 1 := by
      rw [Fin.prod_univ_castSucc] at hcprod
      exact hcprod
    change K.affine last (K.hiddenEval (fun j => (x j : ℝ)) n le_rfl) i = _
    rw [hKa, hh, ← mul_assoc, mul_comm (c last), he, one_mul]
  let D : Fin (t+1) → ℕ := Fin.lastCases d (fun _ => r)
  let Q : Fin (t+1) → ℕ := Fin.lastCases d (fun _ => q)
  have hD (e : Fin t) : D e.castSucc = r := Fin.lastCases_castSucc e
  have hQ (e : Fin t) : Q e.castSucc = q := Fin.lastCases_castSucc e
  have hDd : D (Fin.last t) = d := Fin.lastCases_last
  have hQd : Q (Fin.last t) = d := Fin.lastCases_last
  let B : (e : Fin (t+1)) → VectorReLUNet (D e) (Q e) n :=
    Fin.lastCases (hDd.symm ▸ hQd.symm ▸ K) (fun e => (hD e).symm ▸ (hQ e).symm ▸ V e)
  have hBe (e : Fin t) : B e.castSucc = ((hD e).symm ▸ (hQ e).symm ▸ V e) := Fin.lastCases_castSucc e
  have hBd : B (Fin.last t) = (hDd.symm ▸ hQd.symm ▸ K) := Fin.lastCases_last
  have castWidth {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (A : VectorReLUNet a' b' n) :
      (ha.symm ▸ hb.symm ▸ A : VectorReLUNet a b n).width = A.width := by
    subst a'; subst b'; rfl
  have castLayer {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (A : VectorReLUNet a' b' n)
      (k : Fin (n+1)) : (ha.symm ▸ hb.symm ▸ A : VectorReLUNet a b n).layerSSNP k = A.layerSSNP k := by
    subst a'; subst b'; rfl
  have castEval {a b a' b' : ℕ} (ha : a = a') (hb : b = b') (A : VectorReLUNet a' b' n)
      (x : Fin a → ℝ) (i : Fin b') :
      (ha.symm ▸ hb.symm ▸ A : VectorReLUNet a b n).eval x (Fin.cast hb.symm i) =
        A.eval (fun j => x (Fin.cast ha.symm j)) i := by
    subst a'; subst b'; rfl
  have hDsum : (∑ e, D e) = t * r + d := by rw [Fin.sum_univ_castSucc]; simp [hD, hDd]
  have hQsum : (∑ e, Q e) = t * q + d := by rw [Fin.sum_univ_castSucc]; simp [hQ, hQd]
  obtain ⟨A, hAe, hAw, hAg⟩ :=
    split_representation_operations_8de858a7.2.1 (t+1) n (by omega) D Q B
  have hAW : A.width ≤ t * W + d := by
    refine hAw.trans ?_
    rw [Fin.sum_univ_castSucc, hBd, castWidth hDd hQd K]
    apply Nat.add_le_add _ hKw
    calc
      (∑ e : Fin t, (B e.castSucc).width) ≤ ∑ _e : Fin t, W := by
        apply Finset.sum_le_sum
        intro e _
        rw [hBe, castWidth (hD e) (hQ e) (V e)]
        exact hVw e
      _ = _ := by simp
  have hAG (k : Fin (n + 1)) : A.layerSSNP k ≤ max (g k) (c k) := by
    apply (hAg k).trans
    apply Finset.sup'_le
    intro e _
    refine Fin.lastCases ?_ (fun j => ?_) e
    · rw [hBd, castLayer hDd hQd K]
      exact (hKg k).trans (le_max_right _ _)
    · rw [hBe, castLayer (hD j) (hQ j) (V j)]
      exact (hVg j k).trans (le_max_left _ _)
  have layer0 {a b l : ℕ} (N : VectorReLUNet a b l) (k : Fin (l+1)) : 0 ≤ N.layerSSNP k := by
    apply Real.sSup_nonneg
    rintro _ ⟨I, J, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have hAR : A.ssnp ≤ R :=
    (Finset.prod_le_prod (fun k _ => layer0 A k) (fun k _ => hAG k)).trans hcR
  have hDw : (∑ e, D e) ≤ t * W + d := by
    rw [hDsum]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left t hrW) d
  have hds : d ≤ ∑ e, D e := by rw [hDsum]; omega
  have hDs : 0 < ∑ e, D e := hd.trans_le hds
  let F : (e : Fin (t+1)) → Fin (D e) → Fin d :=
    Fin.lastCases (Fin.cast hDd) (fun e j => sel (Fin.cast (hD e) j))
  let f : Fin (∑ e, D e) → Fin d := fun i =>
    let z := (finSigmaFinEquiv (n := D)).symm i
    F z.1 z.2
  have hf1 (e : Fin t) (j : Fin r) : f (finSigmaFinEquiv (n := D) ⟨e.castSucc, Fin.cast (hD e).symm j⟩) = sel j := by
    unfold f
    rw [Equiv.symm_apply_apply]
    simp [F, Fin.lastCases_castSucc]
  have hf2 (j : Fin d) : f (finSigmaFinEquiv (n := D) ⟨Fin.last t, Fin.cast hDd.symm j⟩) = j := by
    unfold f
    rw [Equiv.symm_apply_apply]
    simp [F, Fin.lastCases_last]
  let C : VectorReLUNet d (∑ e, D e) 0 :=
    { p := fun k => if k = 0 then d else ∑ e, D e
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun k => by split <;> assumption
      weight := fun k => by
        have hk : k.val = 0 := by omega
        exact fun i j => if f (Fin.cast (by simp [hk]) i) = Fin.cast (by simp [hk]) j then 1 else 0
      bias := fun _ _ => 0 }
  have hCw : C.width ≤ t * W + d := by
    apply Finset.sup_le
    intro k _
    change (if k.val = 0 then d else ∑ e, D e) ≤ _
    split
    · omega
    · exact hDw
  have hCe (x : Fin d → ℝ) (j : Fin (∑ e, D e)) : C.eval x j = x (f j) := by
    change (∑ i : Fin d, (if f j = i then (1 : ℝ) else 0) * x i) + 0 = _
    simp [ite_mul, Finset.sum_ite_eq]
  have hCs : C.ssnp ≤ ((t * r + d : ℕ) : ℝ) := by
    have hk (k : Fin 1) : k = 0 := by ext; omega
    have hc0 : C.ssnp = C.layerSSNP 0 := by simp [VectorReLUNet.ssnp, Fin.prod_univ_succ]
    rw [hc0, ← hDsum, ← one_mul ((∑ e, D e : ℕ) : ℝ)]
    have hpos : (1 : ℝ) ≤ ((∑ e, D e : ℕ) : ℝ) := by exact_mod_cast hDs
    apply selectNorm C (0 : Fin 1) f 1 _ zero_le_one hpos (fun _ _ => rfl)
    intro j
    change (∑ i : Fin (∑ e, D e), if f i = j then (1 : ℝ) else 0) ≤ _
    calc
      _ ≤ ∑ _i : Fin (∑ e, D e), (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        split <;> norm_num
      _ = _ := by simp
  have castDepth {a b l l' : ℕ} (h : l = l') (N : VectorReLUNet a b l) :
      (h ▸ N : VectorReLUNet a b l').eval = N.eval ∧
      (h ▸ N : VectorReLUNet a b l').width = N.width ∧
      (h ▸ N : VectorReLUNet a b l').ssnp = N.ssnp := by cases h; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨H₀, hH₀e, hH₀w, hH₀s⟩ :=
    split_representation_operations_8de858a7.1 d (∑ e, D e) (∑ e, Q e) 0 n C A
  let H : VectorReLUNet d (∑ e, Q e) n := Nat.zero_add n ▸ H₀
  obtain ⟨he, hw, hs⟩ := castDepth (Nat.zero_add n) H₀
  have hHe : H.eval = A.eval ∘ C.eval := he.trans hH₀e
  have hHw : H.width ≤ max C.width A.width := hw.le.trans hH₀w
  have hHs : H.ssnp ≤ A.ssnp * C.ssnp := hs.le.trans hH₀s
  let o (e : Fin t) (j : Fin q) : Fin (∑ e, Q e) :=
    finSigmaFinEquiv (n := Q) ⟨e.castSucc, Fin.cast (hQ e).symm j⟩
  let b (j : Fin d) : Fin (∑ e, Q e) :=
    finSigmaFinEquiv (n := Q) ⟨Fin.last t, Fin.cast hQd.symm j⟩
  let out : (Fin t × Fin q) ↪ Fin (t * q + d) :=
    ⟨fun z => Fin.cast hQsum (o z.1 z.2), by
      rintro ⟨e, i⟩ ⟨e', i'⟩ heq
      have h := finSigmaFinEquiv.injective (Fin.cast_injective hQsum heq)
      have he : e = e' := Fin.castSucc_injective t (congrArg Sigma.fst h)
      subst e'
      have hi := eq_of_heq (Sigma.mk.inj_iff.mp h).2
      have hii := Fin.cast_injective (hQ e).symm hi
      cases hii
      rfl⟩
  let keep : Fin d ↪ Fin (t * q + d) :=
    ⟨fun j => Fin.cast hQsum (b j), by
      intro i j heq
      have h := finSigmaFinEquiv.injective (Fin.cast_injective hQsum heq)
      exact Fin.cast_injective hQd.symm (eq_of_heq (Sigma.mk.inj_iff.mp h).2)⟩
  refine ⟨hQsum ▸ H, out, keep, ?_, ?_, ?_⟩
  · rw [castWidth rfl hQsum.symm H]
    exact hHw.trans (max_le hCw hAW)
  · have hcast : (hQsum ▸ H : VectorReLUNet d (t * q + d) n).ssnp = H.ssnp := by
      unfold VectorReLUNet.ssnp
      congr 1
      funext k
      exact castLayer rfl hQsum.symm H k
    rw [hcast]
    calc
      H.ssnp ≤ A.ssnp * C.ssnp := hHs
      _ ≤ R * ((t * r + d : ℕ) : ℝ) :=
        mul_le_mul hAR hCs (Finset.prod_nonneg (fun k _ => layer0 C k)) (zero_le_one.trans hR)
      _ = _ := mul_comm _ _
  · intro x
    let y : Fin d → ℝ := fun j => (x j : ℝ)
    constructor
    · intro e j
      change (hQsum ▸ H : VectorReLUNet d (t * q + d) n).eval y (Fin.cast hQsum (o e j)) = _
      rw [castEval rfl hQsum.symm H, hHe]
      change A.eval (C.eval y) (o e j) = _
      unfold o
      rw [hAe, hBe, castEval (hD e) (hQ e) (V e)]
      simp only [hCe, hf1, y]
    · intro i
      change (hQsum ▸ H : VectorReLUNet d (t * q + d) n).eval y (Fin.cast hQsum (b i)) = _
      rw [castEval rfl hQsum.symm H, hHe]
      change A.eval (C.eval y) (b i) = _
      unfold b
      rw [hAe, hBd, castEval hDd hQd K]
      simpa only [hCe, hf2] using hKe x i
  /- @proof-region region.target-node.session.6109bf94d350bae8 end -/

end

end Statlib.Imported
