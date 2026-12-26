import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Vocabulary
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.Base
import ProverJobs.job_paper_1cf3f453579142fc9a749ecab4ca04e3.ProvedNodes.Node_1963160069_6e292bb8_53ce8821
open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
open HolderApprox

set_option autoImplicit false in
theorem balanced_accumulator_update_0753a64e : ∀ (d D w : ℕ) (hd : 0 < d) (hD : 0 < D)
    (N : ReLUNet d D) (hw : ∀ k : Fin (D + 2), N.p k.val ≤ w)
    (gamma : ℝ) (hgamma : 0 ≤ gamma) (hN : N.ssnp ≤ gamma)
    (hzero : ∃ x : UnitCube d, N.eval (fun j => (x j : ℝ)) = 0),
    ∃ M : VectorReLUNet (d + 1) (d + 1) (D + 1),
      (∀ k : Fin (D + 3), M.p k.val ≤ w + d + 1) ∧
      M.ssnp ≤ 1 + gamma ∧
      ∀ (x : UnitCube d) (S : ℝ),
        let y : Fin d → ℝ := fun j => (x j : ℝ)
        0 ≤ S → 0 ≤ S + N.eval y →
          M.eval (Fin.snoc y S) = Fin.snoc y (S + N.eval y) := by
  /- @proof-region region.target-node.session.2526cea5501ac701 begin -/
  classical
  intro d D w hd hD N hw gamma hgamma hN hzero
  let a := N.layerSSNP
  have hn : ∀ k I J, 0 ≤ N.submatrixNorm k I J := by
    intro k I J
    unfold ReLUNet.submatrixNorm
    split <;> positivity
  have ha : ∀ k I J, N.admissible (k.val + 1) I → N.admissible k.val J →
      N.submatrixNorm k I J ≤ a k := by
    intro k I J hI hJ
    let T : Set ℝ := {r | ∃ I J, N.admissible (k.val + 1) I ∧
      N.admissible k.val J ∧ r = N.submatrixNorm k I J}
    have ht : N.submatrixNorm k I J ∈ T := ⟨I, J, hI, hJ, rfl⟩
    change _ ≤ sSup T
    apply le_csSup _ ht
    let f : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) → ℝ :=
      fun q => N.submatrixNorm k q.1 q.2
    apply ((Set.toFinite (Set.univ : Set (Finset (Fin (N.p (k.val + 1))) ×
      Finset (Fin (N.p k.val))))).image f).bddAbove.mono
    rintro _ ⟨I', J', _, _, rfl⟩
    exact ⟨(I', J'), trivial, rfl⟩
  have hs : ∀ (k : ℕ) (i : Fin (N.p k)), ∃ I, i ∈ I ∧ N.admissible k I := by
    intro k i
    cases k with
    | zero => exact ⟨Finset.univ, Finset.mem_univ _, rfl⟩
    | succ j =>
      by_cases hj : j < D
      · refine ⟨{i}, by simp, ?_⟩
        simp only [ReLUNet.admissible, dif_pos hj, Finset.mem_singleton]
        intro u v hu hv huv
        exact (huv (hu.trans hv.symm)).elim
      · exact ⟨Finset.univ, Finset.mem_univ _, by simp [ReLUNet.admissible, hj]⟩
  have hapos : ∀ k, 0 ≤ a k := by
    intro k
    obtain ⟨I, _, hI⟩ := hs (k.val + 1) ⟨0, N.positiveWidth ⟨k.val + 1, by omega⟩⟩
    obtain ⟨J, _, hJ⟩ := hs k.val ⟨0, N.positiveWidth ⟨k.val, by omega⟩⟩
    exact (hn k I J).trans (ha k I J hI hJ)
  have hzweight : ∀ k, a k = 0 → N.weight k = 0 := by
    intro k hk
    ext i j
    obtain ⟨I, hi, hI⟩ := hs (k.val + 1) i
    obtain ⟨J, hj, hJ⟩ := hs k.val j
    have hi' : I ≠ ∅ := by intro h; simpa [h] using hi
    have hj' : J ≠ ∅ := by intro h; simpa [h] using hj
    let A := (N.weight k).submatrix (fun u : {u // u ∈ I} => u.val)
      (fun v : {v // v ∈ J} => v.val)
    let F := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
    have hb := ha k I J hI hJ
    rw [hk, ReLUNet.submatrixNorm, if_neg (not_or_intro hi' hj')] at hb
    change ‖F‖ ≤ 0 at hb
    have hF : F = 0 := norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
    have hL : Matrix.toEuclideanLin A = 0 := congrArg ContinuousLinearMap.toLinearMap hF
    have hA : A = 0 := (Matrix.toEuclideanLin (𝕜 := ℝ)).injective (by simpa using hL)
    exact congrFun (congrFun hA ⟨i, hi⟩) ⟨j, hj⟩
  have hconst : (∃ k, a k = 0) → ∀ x : UnitCube d, N.eval (fun j => (x j : ℝ)) = 0 := by
    rintro ⟨k, hk⟩ x
    obtain ⟨x₀, hx₀⟩ := hzero
    let y : Fin d → ℝ := fun j => (x j : ℝ)
    let y₀ : Fin d → ℝ := fun j => (x₀ j : ℝ)
    have hz := hzweight k hk
    have haff : ∀ u v, N.affine k u = N.affine k v := by
      intro u v
      funext i
      simp [ReLUNet.affine, hz]
    have heq : ∀ l (hl : l ≤ D), k.val < l → N.hiddenEval y l hl = N.hiddenEval y₀ l hl := by
      intro l
      induction l with
      | zero => omega
      | succ l ih =>
        intro hl hkl
        by_cases he : l = k.val
        · have hf : (⟨l, by omega⟩ : Fin (D + 1)) = k := Fin.ext he
          funext i
          simp only [ReLUNet.hiddenEval]
          have hh : ∀ j : Fin (D + 1), j = k → ∀ u v, N.affine j u = N.affine j v := by
            rintro j rfl
            exact haff
          rw [hh _ hf]
        · funext i
          simp only [ReLUNet.hiddenEval]
          rw [ih (by omega) (by omega)]
    change N.eval y = 0
    rw [← hx₀]
    change N.eval y = N.eval y₀
    unfold ReLUNet.eval
    by_cases h : k.val = D
    · have hf : (⟨D, by omega⟩ : Fin (D + 1)) = k := Fin.ext h.symm
      have hh : ∀ j : Fin (D + 1), j = k → ∀ u v, N.affine j u = N.affine j v := by
        rintro j rfl
        exact haff
      rw [hh _ hf]
    · rw [heq D le_rfl (by omega)]
  have hVsets : ∀ (M : VectorReLUNet (d + 1) (d + 1) (D + 1)) (k : ℕ)
      (i : Fin (M.p k)), ∃ I, i ∈ I ∧ M.admissible k I := by
    intro M k i
    cases k with
    | zero => exact ⟨Finset.univ, Finset.mem_univ _, rfl⟩
    | succ k =>
      by_cases hk : k < D + 1
      · refine ⟨{i}, by simp, ?_⟩
        simp only [VectorReLUNet.admissible, dif_pos hk, Finset.mem_singleton]
        intro u v hu hv huv
        exact (huv (hu.trans hv.symm)).elim
      · exact ⟨Finset.univ, Finset.mem_univ _, by simp [VectorReLUNet.admissible, hk]⟩
  have hVnonneg : ∀ (M : VectorReLUNet (d + 1) (d + 1) (D + 1)) k,
      0 ≤ M.layerSSNP k := by
    intro M k
    apply Real.sSup_nonneg
    rintro _ ⟨I, J, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have hVbound : ∀ (M : VectorReLUNet (d + 1) (d + 1) (D + 1)) k (K : ℝ),
      0 ≤ K →
      (∀ (I : Finset (Fin (M.p (k.val + 1)))) (J : Finset (Fin (M.p k.val))),
        M.admissible (k.val + 1) I → M.admissible k.val J →
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((M.weight k).submatrix (fun i : {i : Fin (M.p (k.val + 1)) // i ∈ I} => i.val)
            (fun j : {j : Fin (M.p k.val) // j ∈ J} => j.val)))‖ ≤ K) → M.layerSSNP k ≤ K := by
    intro M k K hK h
    obtain ⟨I, _, hI⟩ := hVsets M (k.val + 1) ⟨0, M.positiveWidth ⟨k.val + 1, by omega⟩⟩
    obtain ⟨J, _, hJ⟩ := hVsets M k.val ⟨0, M.positiveWidth ⟨k.val, by omega⟩⟩
    let T : Set ℝ := {r | ∃ I J, M.admissible (k.val + 1) I ∧
      M.admissible k.val J ∧ r = M.submatrixNorm k I J}
    have ht : T.Nonempty := ⟨_, I, J, hI, hJ, rfl⟩
    change sSup T ≤ K
    apply csSup_le ht
    rintro _ ⟨I', J', hI', hJ', rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split
    · exact hK
    · exact h I' J' hI' hJ'
  have hIdnorm : ∀ (p q : ℕ) (u : Fin (d + 1) → Fin p) (v : Fin (d + 1) → Fin q)
      (hu : Function.Injective u) (hv : Function.Injective v)
      (B : Matrix (Fin p) (Fin q) ℝ)
      (hB : ∀ i j, B i j = ∑ t, if u t = i ∧ v t = j then (1 : ℝ) else 0)
      (I : Finset (Fin p)) (J : Finset (Fin q)),
      ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (B.submatrix (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val)))‖ ≤ 1 := by
    intro p q u v hu hv B hB I J
    let r : Fin 0 → Fin p := Fin.elim0
    let s : Fin 0 → Fin q := Fin.elim0
    have hnorm := selected_carrier_branch_opnorm_6e292bb8 0 0 p q (d + 1) r s u v
      (fun a => Fin.elim0 a) (fun b => Fin.elim0 b) hu hv 0 B
      (by intro i j; rw [hB]; simp) I J 0 (by norm_num) (by simp)
    have hdis : Disjoint (Set.range r) (Set.range u) ∧ Disjoint (Set.range s) (Set.range v) := by
      constructor <;> (rw [Set.disjoint_left]; rintro _ ⟨i, _⟩; exact Fin.elim0 i)
    simpa using hnorm.1 hdis
  by_cases hZ : ∃ k, a k = 0
  · let M : VectorReLUNet (d + 1) (d + 1) (D + 1) := {
      p := fun _ => d + 1
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := fun _ => by omega
      weight := fun _ i j => if i = j then 1 else 0
      bias := fun _ _ => 0 }
    have hid : ∀ i j : Fin (d + 1), (if i = j then (1 : ℝ) else 0) =
        ∑ t : Fin (d + 1), if t = i ∧ t = j then (1 : ℝ) else 0 := by
      intro i j
      rw [Fintype.sum_eq_single i]
      · simp
      · intro t ht; simp [ht]
    refine ⟨M, fun _ => by change d + 1 ≤ w + d + 1; omega, ?_, ?_⟩
    · have hL : ∀ k, M.layerSSNP k ≤ 1 := by
        intro k
        apply hVbound M k 1 (by norm_num)
        intro I J _ _
        exact hIdnorm (d + 1) (d + 1) id id (fun _ _ h => h) (fun _ _ h => h)
          (M.weight k) hid I J
      calc
        M.ssnp ≤ ∏ _ : Fin (D + 2), (1 : ℝ) := Finset.prod_le_prod
          (fun k _ => hVnonneg M k) (fun k _ => hL k)
        _ ≤ 1 + gamma := by simpa using hgamma
    · intro x S
      dsimp only
      intro hS _
      rw [hconst hZ x, add_zero]
      let z : Fin (d + 1) → ℝ := Fin.snoc (fun j => (x j : ℝ)) S
      have hz : ∀ i, 0 ≤ z i := by
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [z] using hS
        · simpa [z] using (x j).property.1
      have hAff : ∀ k (t : Fin (d + 1) → ℝ) i, M.affine k t i = t i := by
        intro k t i
        change (∑ j, (if i = j then (1 : ℝ) else 0) * t j) + 0 = t i
        rw [Fintype.sum_eq_single i]
        · simp
        · intro j hj; simp [Ne.symm hj]
      have hH : ∀ k (hk : k ≤ D + 1) i, M.hiddenEval z k hk i = z i := by
        intro k
        induction k with
        | zero => intros; rfl
        | succ k ih =>
          intro hk i
          simp only [VectorReLUNet.hiddenEval, hAff, ih]
          exact max_eq_left (hz i)
      funext i
      change M.affine _ (M.hiddenEval z (D + 1) le_rfl) i = z i
      rw [hAff, hH]
  · have hap : ∀ k, 0 < a k := fun k => lt_of_le_of_ne (hapos k) (fun h => hZ ⟨k, h.symm⟩)
    have hg : 0 < gamma := (Finset.prod_pos (fun k _ => hap k)).trans_le hN
    let g := Real.sqrt gamma
    have hgp : 0 < g := Real.sqrt_pos.2 hg
    have hg2 : g ^ 2 = gamma := Real.sq_sqrt hgamma
    let aa : ℕ → ℝ := fun k => if h : k ≤ D then a ⟨k, by omega⟩ else 1
    have haa : ∀ (k : ℕ) (hk : k ≤ D), aa k = a ⟨k, by omega⟩ := by
      intro k hk
      simp [aa, hk]
    let P : ℕ → ℝ := fun l => ∏ k ∈ Finset.range l, aa k
    have hP : ∀ l, 0 < P l := by
      intro l
      apply Finset.prod_pos
      intro k _
      by_cases hk : k ≤ D
      · rw [haa k hk]; exact hap _
      · simp [aa, hk]
    have hP0 : P 0 = 1 := by simp [P]
    have hPs : ∀ (k : Fin (D + 1)), P (k.val + 1) = P k.val * a k := by
      intro k
      change (∏ i ∈ Finset.range (k.val + 1), aa i) = _
      rw [Finset.prod_range_succ, haa k.val (by omega)]
    have hPN : P (D + 1) = N.ssnp := by
      change (∏ i ∈ Finset.range (D + 1), aa i) = _
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro k _
      exact haa k.val (by omega)
    let σ : ℕ → ℝ := fun l => if 0 < l ∧ l ≤ D then g / P l else 1
    have hσ0 : σ 0 = 1 := by simp [σ]
    have hσD : σ (D + 1) = 1 := by simp [σ]
    have hσeq : ∀ l, 0 < l → l ≤ D → σ l = g / P l := by
      intro l h₁ h₂
      simp [σ, h₁, h₂]
    have hσ : ∀ l, 0 < σ l := by
      intro l
      by_cases hl : 0 < l ∧ l ≤ D
      · rw [hσeq l hl.1 hl.2]; exact div_pos hgp (hP l)
      · simp [σ, hl]
    let τ : Fin (D + 1) → ℝ := fun k => σ (k.val + 1) / σ k.val
    have hτ : ∀ k, 0 < τ k := fun _ => div_pos (hσ _) (hσ _)
    have hτσ : ∀ k, τ k * σ k.val = σ (k.val + 1) := by
      intro k
      change σ (k.val + 1) / σ k.val * σ k.val = _
      field_simp [(hσ k.val).ne']
    let K : Fin (D + 1) → ℝ := fun k => if k.val = 0 ∨ k.val = D then g else 1
    have hK : ∀ k, 0 ≤ K k := by
      intro k
      dsimp [K]
      split <;> positivity
    have hτa : ∀ k, τ k * a k ≤ K k := by
      intro k
      by_cases h0 : k.val = 0
      · have hle : k.val + 1 ≤ D := by omega
        have hden : P k.val = 1 := by rw [h0, hP0]
        have hsk : σ k.val = 1 := by rw [h0, hσ0]
        change σ (k.val + 1) / σ k.val * a k ≤ K k
        rw [hσeq _ (by omega) hle, hsk, div_one, hPs, hden, one_mul]
        simp only [K, h0, true_or, if_true]
        field_simp [(hap k).ne']
        exact le_rfl
      by_cases hD' : k.val = D
      · have hsk : σ (k.val + 1) = 1 := by rw [hD', hσD]
        have hle : k.val ≤ D := by omega
        have hh : P k.val * a k ≤ gamma := by
          rw [← hPs, hD', hPN]
          exact hN
        change σ (k.val + 1) / σ k.val * a k ≤ K k
        rw [hsk, hσeq _ (by omega) hle]
        have hkk : K k = g := if_pos (Or.inr hD')
        rw [hkk, one_div_div]
        calc
          P k.val / g * a k = (P k.val * a k) / g := by ring
          _ ≤ gamma / g := div_le_div_of_nonneg_right hh hgp.le
          _ = g := by rw [← hg2]; field_simp [hgp.ne']
      · have hle : k.val + 1 ≤ D := by omega
        change σ (k.val + 1) / σ k.val * a k ≤ K k
        rw [hσeq (k.val + 1) (by omega) hle, hσeq k.val (by omega) (by omega), hPs]
        simp only [K, h0, hD', or_self, if_false]
        field_simp [(hap k).ne', (hP k.val).ne', hgp.ne']
        <;> ring_nf <;> rfl
    let p : ℕ → ℕ := fun l => d + 1 + if 0 < l ∧ l ≤ D then N.p l else 0
    have hp0 : p 0 = d + 1 := by simp [p]
    have hpEnd : ∀ l, D < l → p l = d + 1 := by
      intro l hl
      simp [p, not_le.mpr hl]
    have hpMid : ∀ l, 0 < l → l ≤ D → p l = d + 1 + N.p l := by
      intro l h₁ h₂
      simp [p, h₁, h₂]
    let u : ∀ l, Fin (d + 1) → Fin (p l) := fun l i => ⟨i.val, by
      have hi := i.isLt
      dsimp [p]
      omega⟩
    have hu : ∀ l, Function.Injective (u l) := by
      intro l i j hij
      apply Fin.ext
      exact congrArg (fun t : Fin (p l) => t.val) hij
    let e : ∀ l, l ≤ D + 1 → Fin (N.p l) → Fin (p l) := fun l hl i =>
      if h0 : l = 0 then ⟨i.val, by
        subst l
        have hi := i.isLt
        have hq := N.inputWidth
        have hr := hp0
        omega⟩
      else if hm : l ≤ D then ⟨d + 1 + i.val, by rw [hpMid l (by omega) hm]; omega⟩
      else ⟨d, by rw [hpEnd l (by omega)]; omega⟩
    have he0 : ∀ i, e 0 (by omega) i = u 0 (Fin.castSucc (Fin.cast N.inputWidth i)) := by
      intro i
      apply Fin.ext
      simp [e, u]
    have heMid : ∀ l (hl : l ≤ D + 1) (h₁ : 0 < l) (h₂ : l ≤ D) (i : Fin (N.p l)),
        (e l hl i).val = d + 1 + i.val := by
      intro l hl h₁ h₂ i
      simp [e, Nat.ne_of_gt h₁, h₂]
    have heEnd : ∀ i, e (D + 1) le_rfl i = u (D + 1) (Fin.last d) := by
      intro i
      apply Fin.ext
      simp [e, u]
    have he : ∀ l hl, Function.Injective (e l hl) := by
      intro l hl i j hij
      by_cases h0 : l = 0
      · subst l
        apply Fin.ext
        simpa [e] using congrArg Fin.val hij
      by_cases hm : l ≤ D
      · have h := congrArg Fin.val hij
        rw [heMid l hl (by omega) hm, heMid l hl (by omega) hm] at h
        exact Fin.ext (by omega)
      · have h : l = D + 1 := by omega
        subst l
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        have hq := N.outputWidth
        omega
    have hdis : ∀ l (hl : l ≤ D + 1), 0 < l → l ≤ D →
        Disjoint (Set.range (e l hl)) (Set.range (u l)) := by
      intro l hl h₁ h₂
      rw [Set.disjoint_left]
      rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
      have h := congrArg Fin.val hj
      rw [heMid l hl h₁ h₂] at h
      change j.val = _ at h
      omega
    let C : ∀ l, Matrix (Fin (p (l + 1))) (Fin (p l)) ℝ := fun l i j =>
      ∑ t : Fin (d + 1), if u (l + 1) t = i ∧ u l t = j then 1 else 0
    let A : (k : Fin (D + 1)) → Matrix (Fin (N.p (k.val + 1))) (Fin (N.p k.val)) ℝ :=
      fun k => τ k • N.weight k
    let B : ∀ l, Matrix (Fin (p (l + 1))) (Fin (p l)) ℝ := fun l i j =>
      C l i j + if h : l ≤ D then
        ∑ a', ∑ b', if e (l + 1) (by omega) a' = i ∧ e l (by omega) b' = j then
          A ⟨l, by omega⟩ a' b' else 0
      else 0
    let b : ∀ l, Fin (p (l + 1)) → ℝ := fun l i =>
      if h : l ≤ D then ∑ a', if e (l + 1) (by omega) a' = i then
        σ (l + 1) * N.bias ⟨l, by omega⟩ a' else 0
      else 0
    let M : VectorReLUNet (d + 1) (d + 1) (D + 1) := {
      p := p
      inputWidth := hp0
      outputWidth := hpEnd _ (by omega)
      positiveWidth := fun l => by change 0 < p l.val; dsimp [p]; omega
      weight := fun k => B k.val
      bias := fun k => b k.val }
    have hsingle : ∀ {m n : ℕ} (f : Fin m → Fin n), Function.Injective f →
        ∀ (z : Fin m → ℝ) (j : Fin m), (∑ i, if f i = f j then z i else 0) = z j := by
      intro m n f hf z j
      rw [Fintype.sum_eq_single j]
      · simp
      · intro i hi
        exact if_neg (fun h => hi (hf h))
    have hB : ∀ (k : Fin (D + 1)) i j, B k.val i j = C k.val i j +
        ∑ a', ∑ b', if e (k.val + 1) (by omega) a' = i ∧ e k.val (by omega) b' = j then
          A k a' b' else 0 := by
      intro k i j
      exact congrArg (C k.val i j + ·) (dif_pos (by omega : k.val ≤ D))
    have hb : ∀ (k : Fin (D + 1)) i, b k.val i =
        ∑ a', if e (k.val + 1) (by omega) a' = i then σ (k.val + 1) * N.bias k a' else 0 := by
      intro k i
      exact dif_pos (by omega : k.val ≤ D)
    have hcb : ∀ (k : Fin (D + 1)) (hk : k.val < D) i j,
        C k.val (e (k.val + 1) (by omega) i) j = 0 := by
      intro k hk i j
      apply Finset.sum_eq_zero
      intro t _
      apply if_neg
      intro ht
      exact (Set.disjoint_left.mp (hdis (k.val + 1) (by omega) (by omega) (by omega)))
        ⟨i, rfl⟩ ⟨t, ht.1⟩
    have hBr : ∀ (k : Fin (D + 1)) (hk : k.val < D) i j,
        B k.val (e (k.val + 1) (by omega) i) j =
          ∑ b', if e k.val (by omega) b' = j then τ k * N.weight k i b' else 0 := by
      intro k hk i j
      rw [hB k, hcb k hk, zero_add, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b' _
      by_cases hh : e k.val (by omega) b' = j
      · simp only [hh, and_true, if_true]
        exact hsingle (e (k.val + 1) (by omega)) (he (k.val + 1) (by omega))
          (fun a' => A k a' b') i
      · simp [hh]
    have hbr : ∀ (k : Fin (D + 1)) i,
        b k.val (e (k.val + 1) (by omega) i) = σ (k.val + 1) * N.bias k i := by
      intro k i
      rw [hb k]
      exact hsingle (e (k.val + 1) (by omega)) (he (k.val + 1) (by omega))
        (fun a' => σ (k.val + 1) * N.bias k a') i
    have hadm : ∀ l (hl : l ≤ D + 1) (I : Finset (Fin (p l))), l ≤ D → M.admissible l I →
        N.admissible l (Finset.univ.filter (fun i => e l hl i ∈ I)) := by
      intro l hl I hlD hI
      cases l with
      | zero =>
        change I = Finset.univ at hI
        subst I
        simp [ReLUNet.admissible]
      | succ l =>
        by_cases hk : l < D
        · have hkv : l < D + 1 := by omega
          simp only [ReLUNet.admissible, dif_pos hk, Finset.mem_filter, Finset.mem_univ,
            true_and]
          simp only [VectorReLUNet.admissible, dif_pos hkv] at hI
          intro i j hi hj hij hijOpp
          apply hI (e (l + 1) hl i) (e (l + 1) hl j) hi hj (fun h => hij (he (l + 1) hl h))
          let k : Fin (D + 1) := ⟨l, by omega⟩
          have hW : N.weight k i = -N.weight k j := congrArg Prod.fst hijOpp
          have hBias : N.bias k i = -N.bias k j := congrArg Prod.snd hijOpp
          change (B l (e (l + 1) hl i), b l (e (l + 1) hl i)) =
            (-B l (e (l + 1) hl j), -b l (e (l + 1) hl j))
          apply Prod.ext
          · funext t
            change B k.val (e (k.val + 1) hl i) t = -B k.val (e (k.val + 1) hl j) t
            rw [hBr k hk, hBr k hk, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro b' _
            have hw' : N.weight k i b' = -N.weight k j b' := congrFun hW b'
            split <;> simp_all only [mul_neg, neg_zero]
          · change b k.val (e (k.val + 1) hl i) = -b k.val (e (k.val + 1) hl j)
            rw [hbr k, hbr k, hBias, mul_neg]
        · omega
    have hOpMove : ∀ {m n : ℕ} {R R' : Type} {T T' : Type}
        [Fintype R] [Fintype R'] [Fintype T] [Fintype T'],
        ∀ (W : Matrix (Fin m) (Fin n) ℝ) (r : R → Fin m) (r' : R' → Fin m)
          (s : T → Fin n) (s' : T' → Fin n) (er : R ≃ R') (es : T ≃ T'),
          (∀ i, r i = r' (er i)) → (∀ j, s j = s' (es j)) →
          ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W.submatrix r s))‖ ≤
            ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W.submatrix r' s'))‖ := by
      intro m n R R' T T' _ _ _ _ W r r' s s' er es hr hss
      let F := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W.submatrix r s))
      let G := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (W.submatrix r' s'))
      change ‖F‖ ≤ ‖G‖
      apply ContinuousLinearMap.opNorm_le_bound F (norm_nonneg _)
      intro z
      let z' : EuclideanSpace ℝ T' := WithLp.toLp 2 (fun j => z.ofLp (es.symm j))
      have hz' : ∀ j, z'.ofLp (es j) = z.ofLp j := by intro j; simp [z']
      have hin : ‖z‖ = ‖z'‖ := by
        have hh : ‖z‖ ^ 2 = ‖z'‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv es _ _ (fun j => by rw [hz'])
        nlinarith [norm_nonneg z, norm_nonneg z']
      have hval : ∀ i, (F z).ofLp i = (G z').ofLp (er i) := by
        intro i
        change ((Matrix.toEuclideanLin (W.submatrix r s)) z).ofLp i =
          ((Matrix.toEuclideanLin (W.submatrix r' s')) z').ofLp (er i)
        rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply]
        change (∑ j, W (r i) (s j) * z.ofLp j) = ∑ j, W (r' (er i)) (s' j) * z'.ofLp j
        exact Fintype.sum_equiv es _ _ (fun j => by rw [hr, hss, hz'])
      have hout : ‖F z‖ = ‖G z'‖ := by
        have hh : ‖F z‖ ^ 2 = ‖G z'‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv er _ _ (fun i => by rw [hval])
        nlinarith [norm_nonneg (F z), norm_nonneg (G z')]
      rw [hin, hout]
      exact G.le_opNorm z'
    have hAnorm : ∀ (k : Fin (D + 1)) (I : Finset (Fin (p (k.val + 1))))
        (J : Finset (Fin (p k.val))), M.admissible (k.val + 1) I → M.admissible k.val J →
        let Pr : Fin (N.p (k.val + 1)) → Prop := fun i => e (k.val + 1) (by omega) i ∈ I
        let Ps : Fin (N.p k.val) → Prop := fun j => e k.val (by omega) j ∈ J
        letI : Fintype {i // Pr i} := Subtype.fintype Pr
        letI : Fintype {j // Ps j} := Subtype.fintype Ps
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin ((A k).submatrix
          (fun i : {i // Pr i} => i.val) (fun j : {j // Ps j} => j.val)))‖ ≤ K k := by
      intro k I J hI hJ
      let r := e (k.val + 1) (by omega)
      let s := e k.val (by omega)
      let I' := Finset.univ.filter (fun i => r i ∈ I)
      let J' := Finset.univ.filter (fun j => s j ∈ J)
      have hir : ∀ i, i ∈ I' ↔ r i ∈ I := by intro i; simp [I']
      have hjs : ∀ j, j ∈ J' ↔ s j ∈ J := by intro j; simp [J']
      let R := {i : Fin (N.p (k.val + 1)) // r i ∈ I}
      let T := {j : Fin (N.p k.val) // s j ∈ J}
      let W : Matrix R T ℝ := (A k).submatrix Subtype.val Subtype.val
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin W)‖ ≤ K k
      by_cases hIE : I' = ∅
      · have hW : W = 0 := by
          ext i j
          have hi := (hir i.val).2 i.property
          simp [hIE] at hi
        simpa [hW] using hK k
      by_cases hJE : J' = ∅
      · have hW : W = 0 := by
          ext i j
          have hj := (hjs j.val).2 j.property
          simp [hJE] at hj
        simpa [hW] using hK k
      have hJ' : N.admissible k.val J' := hadm _ (by omega) J (by omega) hJ
      have hI' : N.admissible (k.val + 1) I' := by
        by_cases hk : k.val < D
        · exact hadm _ (by omega) I (by omega) hI
        · have hE : k.val + 1 = D + 1 := by omega
          have hwidth : N.p (k.val + 1) = 1 := (congrArg N.p hE).trans N.outputWidth
          have hunt : ∀ (i j : Fin (N.p (k.val + 1))), i = j := by
            intro i j
            apply Fin.ext
            have hi := i.isLt
            have hj := j.isLt
            omega
          obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hIE
          have hh : I' = Finset.univ := by
            ext j
            rw [hunt j i]
            simp [hi]
          change N.admissible (k.val + 1) I'
          rw [ReLUNet.admissible, dif_neg hk]
          exact hh
      let er : R ≃ {i : Fin (N.p (k.val + 1)) // i ∈ I'} :=
        { toFun := fun i => ⟨i.val, (hir i.val).2 i.property⟩
          invFun := fun i => ⟨i.val, (hir i.val).1 i.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let es : T ≃ {j : Fin (N.p k.val) // j ∈ J'} :=
        { toFun := fun j => ⟨j.val, (hjs j.val).2 j.property⟩
          invFun := fun j => ⟨j.val, (hjs j.val).1 j.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hm := hOpMove (A k) Subtype.val Subtype.val Subtype.val Subtype.val er es
        (fun _ => rfl) (fun _ => rfl)
      refine hm.trans ?_
      have hh := ha k I' J' hI' hJ'
      rw [ReLUNet.submatrixNorm, if_neg (not_or_intro hIE hJE)] at hh
      let V := (N.weight k).submatrix
        (fun i : {i : Fin (N.p (k.val + 1)) // i ∈ I'} => i.val)
        (fun j : {j : Fin (N.p k.val) // j ∈ J'} => j.val)
      let F := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin V)
      change ‖F‖ ≤ a k at hh
      have hLV : Matrix.toEuclideanLin (τ k • V) = τ k • Matrix.toEuclideanLin V :=
        LinearEquiv.map_smul _ _ _
      have hFV : LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (τ k • V)) = τ k • F := by
        rw [hLV]
        rfl
      change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (τ k • V))‖ ≤ K k
      rw [hFV, norm_smul, Real.norm_eq_abs, abs_of_pos (hτ k)]
      exact (mul_le_mul_of_nonneg_left hh (hτ k).le).trans (hτa k)
    refine ⟨M, ?_, ?_, ?_⟩
    · intro k
      change p k.val ≤ w + d + 1
      have hk := hw ⟨min k.val (D + 1), by omega⟩
      by_cases h : 0 < k.val ∧ k.val ≤ D
      · rw [hpMid _ h.1 h.2]
        change N.p (min k.val (D + 1)) ≤ w at hk
        rw [min_eq_left (by omega : k.val ≤ D + 1)] at hk
        omega
      · change d + 1 + (if 0 < k.val ∧ k.val ≤ D then N.p k.val else 0) ≤ _
        rw [if_neg h]
        omega
    · let H := Real.sqrt (1 + gamma)
      let L : Fin (D + 2) → ℝ := fun k => if k.val = 0 ∨ k.val = D then H else 1
      have hL : ∀ k, M.layerSSNP k ≤ L k := by
        intro k
        by_cases hk : k.val ≤ D
        · let j : Fin (D + 1) := ⟨k.val, by omega⟩
          have hrow : j.val < D → Disjoint (Set.range (e (j.val + 1) (by omega)))
              (Set.range (u (j.val + 1))) := fun h => hdis _ (by omega) (by omega) (by omega)
          have hcol : 0 < j.val → Disjoint (Set.range (e j.val (by omega))) (Set.range (u j.val)) :=
            fun h => hdis _ (by omega) h (by omega)
          have hgiven : ∀ (I : Finset (Fin (p (j.val + 1)))) (J : Finset (Fin (p j.val))),
              M.admissible (j.val + 1) I → M.admissible j.val J →
              (Disjoint (Set.range (e (j.val + 1) (by omega))) (Set.range (u (j.val + 1))) ∧
                Disjoint (Set.range (e j.val (by omega))) (Set.range (u j.val)) →
                ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
                  ((B j.val).submatrix (fun i : {i // i ∈ I} => i.val) (fun t : {t // t ∈ J} => t.val)))‖
                  ≤ max 1 (K j)) ∧
              (Disjoint (Set.range (e (j.val + 1) (by omega))) (Set.range (u (j.val + 1))) ∨
                Disjoint (Set.range (e j.val (by omega))) (Set.range (u j.val)) →
                ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
                  ((B j.val).submatrix (fun i : {i // i ∈ I} => i.val) (fun t : {t // t ∈ J} => t.val)))‖
                  ≤ Real.sqrt (1 + K j ^ 2)) := by
            intro I J hI hJ
            exact selected_carrier_branch_opnorm_6e292bb8 _ _ _ _ _
              (e (j.val + 1) (by omega)) (e j.val (by omega)) (u (j.val + 1)) (u j.val)
              (he (j.val + 1) (by omega)) (he j.val (by omega)) (hu _) (hu _)
              (A j) (B j.val) (hB j) I J (K j) (hK j) (hAnorm j I J hI hJ)
          by_cases hbnd : k.val = 0 ∨ k.val = D
          · have hbnd' : j.val = 0 ∨ j.val = D := hbnd
            have hLj : L k = H := if_pos hbnd
            have hKj : K j = g := if_pos hbnd'
            rw [hLj]
            apply hVbound M k H (Real.sqrt_nonneg _)
            intro I J hI hJ
            have hcase : Disjoint (Set.range (e (j.val + 1) (by omega))) (Set.range (u (j.val + 1))) ∨
                Disjoint (Set.range (e j.val (by omega))) (Set.range (u j.val)) := by
              rcases hbnd' with h | h
              · exact Or.inl (hrow (by omega))
              · exact Or.inr (hcol (by omega))
            have h := (hgiven I J hI hJ).2 hcase
            rw [hKj, hg2] at h
            exact h
          · have hbnd' : ¬(j.val = 0 ∨ j.val = D) := hbnd
            have hLj : L k = 1 := if_neg hbnd
            have hKj : K j = 1 := if_neg hbnd'
            rw [hLj]
            apply hVbound M k 1 (by norm_num)
            intro I J hI hJ
            have h := (hgiven I J hI hJ).1 ⟨hrow (by omega), hcol (by omega)⟩
            simpa only [hKj, max_self] using h
        · have hLk : L k = 1 := if_neg (by omega : ¬(k.val = 0 ∨ k.val = D))
          rw [hLk]
          apply hVbound M k 1 (by norm_num)
          intro I J _ _
          apply hIdnorm _ _ (u (k.val + 1)) (u k.val) (hu _) (hu _) (B k.val) _ I J
          intro i j
          change C k.val i j + (if h : k.val ≤ D then _ else 0) = C k.val i j
          rw [dif_neg hk, add_zero]
      have hprod : (∏ k, L k) = H ^ 2 := by
        rw [Fin.prod_univ_castSucc]
        have hlast : L (Fin.last (D + 1)) = 1 := if_neg (by simp)
        rw [hlast, mul_one, Fin.prod_univ_castSucc]
        have hlast' : L (Fin.last D).castSucc = H := if_pos (Or.inr rfl)
        let z : Fin D := ⟨0, hD⟩
        have hfirst : L z.castSucc.castSucc = H := if_pos (Or.inl rfl)
        have hmid : (∏ i : Fin D, L i.castSucc.castSucc) = H := by
          rw [Finset.prod_eq_single z, hfirst]
          · intro i _ hi
            apply if_neg
            change ¬(i.val = 0 ∨ i.val = D)
            intro h
            rcases h with h | h
            · exact hi (Fin.ext h)
            · omega
          · simp
        rw [hlast', hmid, pow_two]
      calc
        M.ssnp ≤ ∏ k, L k := Finset.prod_le_prod (fun k _ => hVnonneg M k) (fun k _ => hL k)
        _ = 1 + gamma := hprod.trans (Real.sq_sqrt (by linarith))
    · have hpush : ∀ {m n : ℕ} (v : Fin m → Fin n) (Q : Fin m → Prop)
          [DecidablePred Q] (f : Fin m → ℝ) (z : Fin n → ℝ),
          (∑ j, (∑ t, if Q t ∧ v t = j then f t else 0) * z j) =
            ∑ t, if Q t then f t * z (v t) else 0 := by
        intro m n v Q _ f z
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro t _
        rw [Fintype.sum_eq_single (v t)]
        · by_cases h : Q t <;> simp [h]
        · intro j hj
          simp [Ne.symm hj]
      have hCarrDot : ∀ l (z : Fin (p l) → ℝ) i,
          (∑ j, C l i j * z j) = ∑ t, if u (l + 1) t = i then z (u l t) else 0 := by
        intro l z i
        simpa only [C, one_mul] using hpush (u l) (fun t => u (l + 1) t = i) (fun _ => 1) z
      have hAff : ∀ (k : Fin (D + 1)) (z : Fin (p k.val) → ℝ) i,
          M.affine ⟨k.val, by omega⟩ z i =
            (∑ t, if u (k.val + 1) t = i then z (u k.val t) else 0) +
            ∑ a', if e (k.val + 1) (by omega) a' = i then
              (∑ b', A k a' b' * z (e k.val (by omega) b')) + σ (k.val + 1) * N.bias k a'
            else 0 := by
        intro k z i
        change (∑ j, B k.val i j * z j) + b k.val i = _
        rw [hb k]
        simp only [hB k, add_mul, Finset.sum_add_distrib, hCarrDot]
        rw [add_assoc]
        congr 1
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a' _
        have hh := hpush (e k.val (by omega)) (fun _ => e (k.val + 1) (by omega) a' = i)
          (A k a') z
        simp only [Finset.sum_mul] at hh
        rw [hh]
        by_cases hh' : e (k.val + 1) (by omega) a' = i <;> simp [hh']
      have hAffEnd : ∀ (z : Fin (p (D + 1)) → ℝ) t,
          M.affine ⟨D + 1, by omega⟩ z (u (D + 2) t) = z (u (D + 1) t) := by
        intro z t
        change (∑ j, (C (D + 1) (u (D + 2) t) j +
          (if h : D + 1 ≤ D then _ else 0)) * z j) + (if h : D + 1 ≤ D then _ else 0) = _
        simp only [dif_neg (by omega : ¬ (D + 1 ≤ D)), add_zero, hCarrDot]
        exact hsingle (u (D + 2)) (hu _) (fun i => z (u (D + 1) i)) t
      have hScaled : ∀ (k : Fin (D + 1)) (z : Fin (p k.val) → ℝ)
          (v : Fin (N.p k.val) → ℝ),
          (∀ j, z (e k.val (by omega) j) = σ k.val * v j) →
          ∀ i, (∑ j, A k i j * z (e k.val (by omega) j)) + σ (k.val + 1) * N.bias k i =
            σ (k.val + 1) * N.affine k v i := by
        intro k z v hz i
        rw [ReLUNet.affine, mul_add]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hz j]
        change (τ k * N.weight k i j) * (σ k.val * v j) = _
        calc
          _ = (τ k * σ k.val) * (N.weight k i j * v j) := by ring
          _ = _ := by rw [hτσ k]
      have hAffCarrier : ∀ (k : Fin (D + 1)) (z : Fin (p k.val) → ℝ) t,
          (∀ i, e (k.val + 1) (by omega) i ≠ u (k.val + 1) t) →
          M.affine ⟨k.val, by omega⟩ z (u (k.val + 1) t) = z (u k.val t) := by
        intro k z t ht
        rw [hAff k]
        rw [hsingle (u (k.val + 1)) (hu _) (fun j => z (u k.val j)) t]
        simp only [ht, if_false, Finset.sum_const_zero, add_zero]
      have hAffBranch : ∀ (k : Fin (D + 1)) (hk : k.val < D) (z : Fin (p k.val) → ℝ)
          (v : Fin (N.p k.val) → ℝ), (∀ j, z (e k.val (by omega) j) = σ k.val * v j) →
          ∀ i, M.affine ⟨k.val, by omega⟩ z (e (k.val + 1) (by omega) i) =
            σ (k.val + 1) * N.affine k v i := by
        intro k hk z v hz i
        rw [hAff k]
        have hzero' : (∑ t, if u (k.val + 1) t = e (k.val + 1) (by omega) i then
            z (u k.val t) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          apply if_neg
          intro ht
          exact (Set.disjoint_left.mp (hdis (k.val + 1) (by omega) (by omega) (by omega)))
            ⟨i, rfl⟩ ⟨t, ht⟩
        rw [hzero', zero_add]
        rw [hsingle (e (k.val + 1) (by omega)) (he (k.val + 1) (by omega))]
        exact hScaled k z v hz i
      intro x S
      dsimp only
      intro hS hSN
      let y : Fin d → ℝ := fun j => (x j : ℝ)
      let z : Fin (d + 1) → ℝ := Fin.snoc y S
      change M.eval z = Fin.snoc y (S + N.eval y)
      have hz : ∀ t, 0 ≤ z t := by
        intro t
        refine Fin.lastCases ?_ (fun j => ?_) t
        · simpa only [z, Fin.snoc_last] using hS
        · simpa only [z, Fin.snoc_castSucc, y] using (x j).property.1
      have hHidden : ∀ l (hl : l ≤ D),
          (∀ t, M.hiddenEval z l (by omega) (u l t) = z t) ∧
          (∀ i, M.hiddenEval z l (by omega) (e l (by omega) i) = σ l * N.hiddenEval y l hl i) := by
        intro l
        induction l with
        | zero =>
          intro hl
          have h₀ : ∀ t, M.hiddenEval z 0 (by omega) (u 0 t) = z t := by
            intro t
            change z (Fin.cast hp0 (u 0 t)) = z t
            congr 1
          refine ⟨h₀, ?_⟩
          intro i
          rw [he0 i, h₀, hσ0, one_mul]
          change z (Fin.cast N.inputWidth i).castSucc = y (Fin.cast N.inputWidth i)
          exact Fin.snoc_castSucc (α := fun _ => ℝ) S y _
        | succ l ih =>
          intro hl
          let k : Fin (D + 1) := ⟨l, by omega⟩
          obtain ⟨hcar, hbranch⟩ := ih (by omega)
          constructor
          · intro t
            change max (M.affine ⟨l, by omega⟩ (M.hiddenEval z l (by omega)) (u (l + 1) t)) 0 = z t
            have ht : ∀ i, e (l + 1) (by omega) i ≠ u (l + 1) t := by
              intro i hi
              exact (Set.disjoint_left.mp (hdis (l + 1) (by omega) (by omega) hl))
                ⟨i, rfl⟩ ⟨t, hi.symm⟩
            rw [hAffCarrier k _ t ht, hcar t, max_eq_left (hz t)]
          · intro i
            change max (M.affine ⟨l, by omega⟩ (M.hiddenEval z l (by omega)) (e (l + 1) (by omega) i)) 0 =
              σ (l + 1) * max (N.affine k (N.hiddenEval y l (by omega)) i) 0
            have hk : k.val < D := by change l < D; omega
            rw [hAffBranch k hk _ _ hbranch, mul_max_of_nonneg _ _ (hσ (l + 1)).le, mul_zero]
      obtain ⟨hcar, hbranch⟩ := hHidden D le_rfl
      let k : Fin (D + 1) := ⟨D, by omega⟩
      let t₀ : Fin (N.p (D + 1)) := Fin.cast N.outputWidth.symm (0 : Fin 1)
      have hU : ∀ t : Fin (d + 1),
          M.hiddenEval z (D + 1) le_rfl (u (D + 1) t) = Fin.snoc (α := fun _ => ℝ) y (S + N.eval y) t := by
        intro t
        change max (M.affine ⟨D, by omega⟩ (M.hiddenEval z D (by omega)) (u (D + 1) t)) 0 = _
        refine Fin.lastCases ?_ (fun j => ?_) t
        · rw [hAff k, hsingle (u (D + 1)) (hu _) (fun j => M.hiddenEval z D (by omega) (u D j))]
          have hh : u (D + 1) (Fin.last d) = e (D + 1) le_rfl t₀ := (heEnd t₀).symm
          rw [hcar (Fin.last d)]
          have hlast : (∑ i, if e (D + 1) (by omega) i = u (D + 1) (Fin.last d) then
                (∑ j, A k i j * M.hiddenEval z D (by omega) (e D (by omega) j)) + σ (D + 1) * N.bias k i
              else 0) = N.eval y := by
            rw [hh, hsingle (e (D + 1) le_rfl) (he (D + 1) le_rfl)]
            rw [hScaled k _ _ hbranch, hσD, one_mul]
            rfl
          rw [hlast]
          simpa only [z, Fin.snoc_last] using max_eq_left hSN
        · have ht : ∀ i, e (D + 1) (by omega) i ≠ u (D + 1) j.castSucc := by
            intro i hi
            rw [heEnd i] at hi
            have hj := congrArg (fun q : Fin (d + 1) => q.val) (hu _ hi)
            change d = j.val at hj
            omega
          rw [hAffCarrier k _ _ ht, hcar j.castSucc, max_eq_left (hz _)]
          simp only [z, Fin.snoc_castSucc]
      funext t
      change M.affine ⟨D + 1, by omega⟩ (M.hiddenEval z (D + 1) le_rfl)
        (Fin.cast (hpEnd (D + 2) (by omega)).symm t) = _
      have ht : Fin.cast (hpEnd (D + 2) (by omega)).symm t = u (D + 2) t := by
        apply Fin.ext
        rfl
      rw [ht, hAffEnd, hU]
  /- @proof-region region.target-node.session.2526cea5501ac701 end -/

end Statlib.Imported
