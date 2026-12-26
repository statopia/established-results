import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2579931305_3d873e93_f3dfb5e4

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
theorem balanced_detail_insertion_e24333bb : ∀ (d D W : ℕ) (hd : 0 < d) (hD : 0 < D)
    (phi : (Fin d → ℝ) → ℝ) (N : VectorReLUNet d 1 D)
    (hphi : ∀ x : Fin d → ℝ, N.eval x 0 = phi x)
    (hW : N.width ≤ W) (Gamma : ℝ) (hGamma : 1 ≤ Gamma)
    (hN : N.ssnp ≤ Gamma) (a : ℝ) (ha : 0 ≤ a),
    ∃ (L : ℕ) (P : VectorReLUNet (d + 1) (d + 1) L),
      L ≤ D + 1 ∧ P.width ≤ W + d + 1 ∧ P.ssnp ≤ 1 + a * Gamma ∧
        ∀ (S : ℝ) (x : Fin d → ℝ),
          (∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1) →
          0 ≤ S → 0 ≤ S + a * phi x →
          P.eval (Fin.cons S x) = Fin.cons (S + a * phi x) x := by
  /- @proof-region region.target-node.session.38576fa9a332751d begin -/
  classical
  intro d D W hd hD phi N hphi hW Gamma hGamma hN a ha
  have hpW (k : ℕ) (hk : k ≤ D + 1) : N.p k ≤ W := by
    apply le_trans _ hW
    exact Finset.le_sup (f := fun j : Fin (D + 2) => N.p j.val)
      (Finset.mem_univ (⟨k, by omega⟩ : Fin (D + 2)))
  have hsGamma : 0 < Gamma := by linarith
  have htarget : 1 ≤ 1 + a * Gamma := by nlinarith [mul_nonneg ha hsGamma.le]
  have hselect {u v n : ℕ} (B : VectorReLUNet u v n) (k : ℕ) (i : Fin (B.p k)) :
      ∃ I, B.admissible k I ∧ i ∈ I := by
    cases k with
    | zero => exact ⟨Finset.univ, rfl, Finset.mem_univ _⟩
    | succ k =>
      by_cases hk : k < n
      · refine ⟨{i}, ?_, by simp⟩
        simp only [VectorReLUNet.admissible, dif_pos hk]
        intro r s hr hs hrs
        simp only [Finset.mem_singleton] at hr hs
        exact (hrs (hr.trans hs.symm)).elim
      · exact ⟨Finset.univ, by simp [VectorReLUNet.admissible, hk], Finset.mem_univ _⟩
  have hnonempty {u v n : ℕ} (B : VectorReLUNet u v n) (k : Fin (n + 1)) :
      {r : ℝ | ∃ I J, B.admissible (k.val + 1) I ∧ B.admissible k.val J ∧
        r = B.submatrixNorm k I J}.Nonempty := by
    obtain ⟨I, hI, _⟩ := hselect B (k.val + 1) ⟨0, B.positiveWidth ⟨k.val + 1, by omega⟩⟩
    obtain ⟨J, hJ, _⟩ := hselect B k.val ⟨0, B.positiveWidth ⟨k.val, by omega⟩⟩
    exact ⟨_, I, J, hI, hJ, rfl⟩
  have hlower {u v n : ℕ} (B : VectorReLUNet u v n) (k : Fin (n + 1))
      (I : Finset (Fin (B.p (k.val + 1)))) (J : Finset (Fin (B.p k.val)))
      (hI : B.admissible (k.val + 1) I) (hJ : B.admissible k.val J) :
      B.submatrixNorm k I J ≤ B.layerSSNP k := by
    unfold VectorReLUNet.layerSSNP
    apply le_csSup
    swap
    · exact ⟨I, J, hI, hJ, rfl⟩
    refine ((Set.finite_range (fun t : Finset (Fin (B.p (k.val + 1))) ×
      Finset (Fin (B.p k.val)) => B.submatrixNorm k t.1 t.2)).subset ?_).bddAbove
    rintro r ⟨E, F, _, _, rfl⟩
    exact ⟨(E, F), rfl⟩
  have hupper {u v n : ℕ} (B : VectorReLUNet u v n) (k : Fin (n + 1)) (b : ℝ)
      (h : ∀ I J, B.admissible (k.val + 1) I → B.admissible k.val J →
        B.submatrixNorm k I J ≤ b) : B.layerSSNP k ≤ b := by
    apply csSup_le (hnonempty B k)
    rintro _ ⟨I, J, hI, hJ, rfl⟩
    exact h I J hI hJ
  have hnonneg {u v n : ℕ} (B : VectorReLUNet u v n) (k : Fin (n + 1)) :
      0 ≤ B.layerSSNP k := by
    obtain ⟨r, I, J, hI, hJ, rfl⟩ := hnonempty B k
    refine le_trans ?_ (hlower B k I J hI hJ)
    unfold VectorReLUNet.submatrixNorm
    split
    · exact le_rfl
    · exact norm_nonneg _
  have hzero : N.ssnp = 0 → ∀ x y : Fin d → ℝ, phi x = phi y := by
    intro hz x y
    obtain ⟨k, _, hk⟩ := Finset.prod_eq_zero_iff.mp hz
    have hw (i : Fin (N.p (k.val + 1))) (j : Fin (N.p k.val)) : N.weight k i j = 0 := by
      obtain ⟨I, hI, hi⟩ := hselect N (k.val + 1) i
      obtain ⟨J, hJ, hj⟩ := hselect N k.val j
      let A := (N.weight k).submatrix (fun r : {r // r ∈ I} => r.val)
        (fun s : {s // s ∈ J} => s.val)
      let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)
      have hb := hlower N k I J hI hJ
      have hnI : I ≠ ∅ := by rintro rfl; simpa using hi
      have hnJ : J ≠ ∅ := by rintro rfl; simpa using hj
      rw [hk] at hb
      simp only [VectorReLUNet.submatrixNorm, hnI, hnJ, or_self, if_false] at hb
      have hT : T = 0 := (ContinuousLinearMap.opNorm_zero_iff T).mp
        (le_antisymm hb (norm_nonneg _))
      let z : {s // s ∈ J} → ℝ := fun s => if s = ⟨j, hj⟩ then 1 else 0
      have he : T (WithLp.toLp 2 z) = 0 := by rw [hT]; rfl
      have he' := congrArg (fun v : EuclideanSpace ℝ {r // r ∈ I} => v.ofLp ⟨i, hi⟩) he
      change ((Matrix.toEuclideanLin A) (WithLp.toLp 2 z)).ofLp ⟨i, hi⟩ = 0 at he'
      rw [Matrix.toEuclideanLin_apply_piLp_toLp] at he'
      change (∑ s : {s // s ∈ J}, A ⟨i, hi⟩ s * z s) = 0 at he'
      simpa [z, mul_ite, A, Matrix.submatrix] using he'
    have haff (u v : Fin (N.p k.val) → ℝ) : N.affine k u = N.affine k v := by
      funext i
      simp [VectorReLUNet.affine, hw]
    rw [← hphi x, ← hphi y]
    by_cases he : k.val = D
    · have hk' : k = ⟨D, Nat.lt_succ_self D⟩ := Fin.ext he
      subst k
      exact congrFun (haff _ _) _
    · have hhid (l : ℕ) (hl : l ≤ D) (hkl : k.val < l) :
          N.hiddenEval x l hl = N.hiddenEval y l hl := by
        induction l with
        | zero => omega
        | succ l ih =>
          simp only [VectorReLUNet.hiddenEval]
          by_cases h : l = k.val
          · subst l
            have hh := haff (N.hiddenEval x k.val (by omega)) (N.hiddenEval y k.val (by omega))
            exact congrArg (fun f => fun i => max (f i) 0) hh
          · rw [ih (by omega) (by omega)]
      unfold VectorReLUNet.eval
      rw [hhid D le_rfl (by omega)]
  let c := d + 1
  have hconst (t : ℝ) (ht : ∀ x : Fin d → ℝ, a * phi x = t) :
      ∃ (L : ℕ) (P : VectorReLUNet c c L),
        L ≤ D + 1 ∧ P.width ≤ W + d + 1 ∧ P.ssnp ≤ 1 + a * Gamma ∧
        ∀ (S : ℝ) (x : Fin d → ℝ),
          (∀ j : Fin d, x j ∈ Set.Icc (0 : ℝ) 1) → 0 ≤ S → 0 ≤ S + a * phi x →
          P.eval (Fin.cons S x) = Fin.cons (S + a * phi x) x := by
    let P : VectorReLUNet c c 0 :=
      { p := fun _ => c
        inputWidth := rfl
        outputWidth := rfl
        positiveWidth := fun _ => by dsimp [c]; omega
        weight := fun _ i j => if i = j then 1 else 0
        bias := fun _ i => if i = 0 then t else 0 }
    refine ⟨0, P, by omega, ?_, ?_, ?_⟩
    · unfold VectorReLUNet.width
      apply Finset.sup_le
      intros
      change c ≤ W + d + 1
      dsimp [c]
      omega
    · apply le_trans _ htarget
      let k : Fin (0 + 1) := 0
      have hl : P.layerSSNP k ≤ 1 := by
        apply hupper
        intro I J hI hJ
        have hI' : I = Finset.univ := by simpa [VectorReLUNet.admissible, k] using hI
        have hJ' : J = Finset.univ := hJ
        subst I; subst J
        let e : Fin c ≃ Fin c ⊕ Fin 0 :=
          ((Fin.castOrderIso (Nat.add_zero c).symm).toEquiv).trans finSumFinEquiv.symm
        have he (s : Fin c) : e.symm (Sum.inl s) = s := by
          apply Fin.ext
          rfl
        have hn := carrier_selected_operator_bounds_3d873e93.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1
          (Fin c) (Fin c) (Fin c) (Fin 0) (Fin 0) e (Equiv.refl _)
          ⟨fun x => x.elim0, fun x => x.elim0⟩ (P.weight k) (0 : Matrix (Fin 0) (Fin 0) ℝ)
          Finset.univ 0 (by intro s j; simp [he, P]) (by intro i; exact i.elim0) le_rfl
        have hn' := hn (by simp)
        change (if (Finset.univ : Finset (Fin c)) = ∅ ∨ (Finset.univ : Finset (Fin c)) = ∅ then 0 else _) ≤ 1
        convert hn' using 1 <;> norm_num
      unfold VectorReLUNet.ssnp
      simpa [k] using hl
    · intro S x _ _ _
      funext i
      change (∑ j : Fin c, (if i = j then (1 : ℝ) else 0) * (Fin.cons (α := fun _ => ℝ) S x j)) +
        (if i = 0 then t else 0) = Fin.cons (α := fun _ => ℝ) (S + a * phi x) x i
      simp only [ite_mul, one_mul, zero_mul, ht]
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
  by_cases haz : a = 0
  · exact hconst 0 (fun x => by simp [haz])
  by_cases hNz : N.ssnp = 0
  · exact hconst (a * phi 0) (fun x => congrArg (a * ·) (hzero hNz x 0))
  have hNpos : 0 < N.ssnp := lt_of_le_of_ne
    (Finset.prod_nonneg (fun k _ => hnonneg N k)) (Ne.symm hNz)
  let b := Real.sqrt (a * Gamma)
  have hbpos : 0 < b := Real.sqrt_pos.2 (mul_pos (lt_of_le_of_ne ha (Ne.symm haz)) hsGamma)
  have hbsq : b ^ 2 = a * Gamma := Real.sq_sqrt (mul_nonneg ha hsGamma.le)
  obtain ⟨B, hBp, hBe, hBl⟩ := split_representation_operations_8de858a7.2.2.1
    d 1 D N hD hNpos b hbpos
  let r (l : ℕ) := if 0 < l ∧ l ≤ D then B.p l else 0
  let p (l : ℕ) := c + r l
  have hp0 : p 0 = c := by simp [p, r]
  have hpD : p (D + 1) = c := by simp [p, r]
  let ec (l : ℕ) (hl : p l = c) : Fin (p l) ≃ Fin c := (Fin.castOrderIso hl).toEquiv
  let eh (l : ℕ) (h₁ : 0 < l) (h₂ : l ≤ D) : Fin (p l) ≃ Fin c ⊕ Fin (B.p l) :=
    (Fin.castOrderIso (show p l = c + B.p l by simp [p, r, h₁, h₂])).toEquiv.trans
      finSumFinEquiv.symm
  let g (k : Fin (D + 1)) (hk : k.val = 0) : Fin (B.p k.val) ↪ Fin c :=
    ⟨fun j => (Fin.cast (show B.p k.val = d by rw [hk, B.inputWidth]) j).succ,
      fun i j h => Fin.ext (congrArg (fun z : Fin d => z.val) (Fin.succ_injective d h))⟩
  let o (k : Fin (D + 1)) (hk : k.val = D) : Fin (B.p (k.val + 1)) :=
    Fin.cast (show B.p (k.val + 1) = 1 by rw [hk, B.outputWidth]).symm 0
  let M0 (k : Fin (D + 1)) (hk : k.val = 0) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    fun i j =>
      let t := ec k.val (hk ▸ hp0) j
      (eh (k.val + 1) (by omega) (by omega) i).elim
        (fun s => if s = t then 1 else 0)
        (fun u => ∑ v ∈ Finset.univ.filter (fun v => g k hk v = t), B.weight k u v)
  let Mi (k : Fin (D + 1)) (h₁ : k.val ≠ 0) (h₂ : k.val ≠ D) :
      Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    fun i j => match eh (k.val + 1) (by omega) (by omega) i, eh k.val (by omega) (by omega) j with
      | .inl s, .inl t => if s = t then 1 else 0
      | .inr u, .inr v => B.weight k u v
      | _, _ => 0
  let Mf (k : Fin (D + 1)) (hk : k.val = D) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    fun i j =>
      let s := ec (k.val + 1) (show p (k.val + 1) = c by rw [hk, hpD]) i
      (eh k.val (by omega) (by omega) j).elim
        (fun t => if s = t then 1 else 0)
        (fun v => if s = 0 then a * B.weight k (o k hk) v else 0)
  let P : VectorReLUNet c c D :=
    { p := p
      inputWidth := hp0
      outputWidth := hpD
      positiveWidth := fun l => by dsimp [p, c]; omega
      weight := fun k => if h₀ : k.val = 0 then M0 k h₀ else if hD' : k.val = D then Mf k hD' else Mi k h₀ hD'
      bias := fun k i => if hD' : k.val = D then
          if ec (k.val + 1) (show p (k.val + 1) = c by rw [hD', hpD]) i = 0 then
            a * B.bias k (o k hD') else 0
        else (eh (k.val + 1) (by omega) (by omega) i).elim (fun _ => 0) (B.bias k) }
  have hPw : P.width ≤ W + d + 1 := by
    unfold VectorReLUNet.width
    apply Finset.sup_le
    intro l _
    change c + r l.val ≤ W + d + 1
    have hr : r l.val ≤ W := by
      dsimp [r]
      split
      · rw [hBp l]
        exact hpW _ (by omega)
      · omega
    dsimp [c]
    omega
  have hw0 (k : Fin (D + 1)) (hk : k.val = 0) : P.weight k = M0 k hk := by
    change (if h₀ : k.val = 0 then M0 k h₀ else _) = _
    rw [dif_pos hk]
  have hwi (k : Fin (D + 1)) (h₀ : k.val ≠ 0) (hf : k.val ≠ D) : P.weight k = Mi k h₀ hf := by
    change (if h₀ : k.val = 0 then M0 k h₀ else if hf : k.val = D then Mf k hf else Mi k h₀ hf) = _
    rw [dif_neg h₀, dif_neg hf]
  have hwf (k : Fin (D + 1)) (hk : k.val = D) : P.weight k = Mf k hk := by
    change (if h₀ : k.val = 0 then M0 k h₀ else if hf : k.val = D then Mf k hf else Mi k h₀ hf) = _
    rw [dif_neg (show k.val ≠ 0 by omega), dif_pos hk]
  have hhBias (k : Fin (D + 1)) (hk : k.val < D) (s : Fin c ⊕ Fin (B.p (k.val + 1))) :
      P.bias k ((eh (k.val + 1) (by omega) (by omega)).symm s) = s.elim (fun _ => 0) (B.bias k) := by
    change (if hf : k.val = D then _ else (eh (k.val + 1) (by omega) (by omega)
      ((eh (k.val + 1) (by omega) (by omega)).symm s)).elim (fun _ => 0) (B.bias k)) = _
    rw [dif_neg (show k.val ≠ D by omega), Equiv.apply_symm_apply]
  have hfBias (k : Fin (D + 1)) (hk : k.val = D) (s : Fin c) :
      P.bias k ((ec (k.val + 1) (by rw [hk, hpD])).symm s) =
        if s = 0 then a * B.bias k (o k hk) else 0 := by
    change (if hf : k.val = D then if ec (k.val + 1) (by rw [hf, hpD])
      ((ec (k.val + 1) (by rw [hk, hpD])).symm s) = 0 then a * B.bias k (o k hf) else 0 else _) = _
    rw [dif_pos hk, Equiv.apply_symm_apply]
  have hpull (l : ℕ) (hl : 0 < l) (hld : l ≤ D) (I : Finset (Fin (P.p l)))
      (hI : P.admissible l I) : B.admissible l
        (Finset.univ.filter (fun i => (eh l hl hld).symm (Sum.inr i) ∈ I)) := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    have hk : k < D := by omega
    simp only [VectorReLUNet.admissible, dif_pos hk, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    intro i j hi hj hij ho
    let K : Fin (D + 1) := ⟨k, by omega⟩
    let e := eh (k + 1) hl hld
    have hWop : B.weight K i = -B.weight K j := congrArg Prod.fst ho
    have hBop : B.bias K i = -B.bias K j := congrArg Prod.snd ho
    apply hI _ _ hi hj (fun h => hij (Sum.inr.inj (e.symm.injective h)))
    apply Prod.ext
    · funext t
      have hv (v : Fin (B.p k)) : B.weight K i v = -B.weight K j v := congrFun hWop v
      change P.weight K (e.symm (Sum.inr i)) t = -P.weight K (e.symm (Sum.inr j)) t
      by_cases h₀ : k = 0
      · rw [hw0 K h₀]
        dsimp only [M0]
        have hei : eh (K.val + 1) (by omega) (by dsimp [K]; omega) (e.symm (Sum.inr i)) = Sum.inr i :=
          e.apply_symm_apply _
        have hej : eh (K.val + 1) (by omega) (by dsimp [K]; omega) (e.symm (Sum.inr j)) = Sum.inr j :=
          e.apply_symm_apply _
        rw [hei, hej]
        simp only [Sum.elim_inr, hv, Finset.sum_neg_distrib]
      · rw [hwi K h₀ (by exact ne_of_lt hk)]
        dsimp only [Mi]
        have hei : eh (K.val + 1) (by omega) (by dsimp [K]; omega) (e.symm (Sum.inr i)) = Sum.inr i :=
          e.apply_symm_apply _
        have hej : eh (K.val + 1) (by omega) (by dsimp [K]; omega) (e.symm (Sum.inr j)) = Sum.inr j :=
          e.apply_symm_apply _
        rw [hei, hej]
        cases eh K.val (by dsimp [K]; omega) (by dsimp [K]; omega) t <;> simp [hv]
    · change P.bias K (e.symm (Sum.inr i)) = -P.bias K (e.symm (Sum.inr j))
      rw [hhBias K hk, hhBias K hk]
      exact hBop
  let E0 (k : Fin (D + 1)) (hk : k.val = 0) := ec k.val (hk ▸ hp0)
  let Eh (k : ℕ) (hk : 0 < k) (hd' : k ≤ D) := eh k hk hd'
  let Ef (k : Fin (D + 1)) (hk : k.val = D) := ec (k.val + 1) (show p (k.val + 1) = c by rw [hk, hpD])
  have h0ent (k : Fin (D + 1)) (hk : k.val = 0) (s : Fin c ⊕ Fin (B.p (k.val + 1))) (t : Fin c) :
      P.weight k ((Eh (k.val + 1) (by omega) (by omega)).symm s) ((E0 k hk).symm t) =
        s.elim (fun u => if u = t then 1 else 0)
          (fun u => ∑ v ∈ Finset.univ.filter (fun v => g k hk v = t), B.weight k u v) := by
    rw [hw0 k hk]
    dsimp only [M0, Eh, E0]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hient (k : Fin (D + 1)) (h₀ : k.val ≠ 0) (hf : k.val ≠ D)
      (s : Fin c ⊕ Fin (B.p (k.val + 1))) (t : Fin c ⊕ Fin (B.p k.val)) :
      P.weight k ((Eh (k.val + 1) (by omega) (by omega)).symm s)
        ((Eh k.val (by omega) (by omega)).symm t) =
      (match s, t with
        | .inl u, .inl v => if u = v then 1 else 0
        | .inr u, .inr v => B.weight k u v
        | _, _ => 0) := by
    rw [hwi k h₀ hf]
    dsimp only [Mi, Eh]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hfent (k : Fin (D + 1)) (hk : k.val = D)
      (s : Fin c) (t : Fin c ⊕ Fin (B.p k.val)) :
      P.weight k ((Ef k hk).symm s) ((Eh k.val (by omega) (by omega)).symm t) =
      t.elim (fun u => if s = u then 1 else 0) (fun v => if s = 0 then a * B.weight k (o k hk) v else 0) := by
    rw [hwf k hk]
    dsimp only [Mf, Ef, Eh]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let z := Real.sqrt (1 + b ^ 2)
  have hP0 (k : Fin (D + 1)) (hk : k.val = 0) : P.layerSSNP k ≤ z := by
    have hk' : k = (⟨0, by omega⟩ : Fin (D + 1)) := Fin.ext hk
    rw [hk']
    apply hupper
    intro I J hI hJ
    change J = Finset.univ at hJ
    subst J
    have hk : (⟨0, by omega⟩ : Fin (D + 1)).val = 0 := rfl
    let k : Fin (D + 1) := ⟨0, by omega⟩
    have hJb : B.admissible k.val Finset.univ := rfl
    have hlock := hlower B k _ _ (hpull (k.val + 1) (by omega) (by omega) I hI) hJb
    rw [hBl, if_pos hk] at hlock
    exact carrier_selected_operator_bounds_3d873e93.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.1
      _ _ _ _ _ (Eh (k.val + 1) (by omega) (by omega)) (E0 k hk) (g k hk)
      (P.weight k) (B.weight k) I b (fun s t => h0ent k hk (.inl s) t)
      (fun s t => h0ent k hk (.inr s) t) hbpos.le hlock
  have hPi (k : Fin (D + 1)) (h₀ : k.val ≠ 0) (hf : k.val ≠ D) : P.layerSSNP k ≤ 1 := by
    apply hupper
    intro I J hI hJ
    have hlock := hlower B k _ _ (hpull (k.val + 1) (by omega) (by omega) I hI)
      (hpull k.val (by omega) (by omega) J hJ)
    rw [hBl, if_neg h₀, if_neg hf] at hlock
    exact carrier_selected_operator_bounds_3d873e93.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.1
      _ _ _ _ _ (Eh (k.val + 1) (by omega) (by omega)) (Eh k.val (by omega) (by omega))
      (P.weight k) (B.weight k) I J
      (fun s t => hient k h₀ hf (.inl s) (.inl t)) (fun s t => hient k h₀ hf (.inl s) (.inr t))
      (fun s t => hient k h₀ hf (.inr s) (.inl t)) (fun s t => hient k h₀ hf (.inr s) (.inr t)) hlock
  let last : Fin (D + 1) := ⟨D, Nat.lt_succ_self D⟩
  have hnlast : last.val ≠ 0 := by exact Nat.ne_of_gt hD
  have hPf : P.layerSSNP last ≤ z := by
    apply hupper
    intro I J hI hJ
    have hI' : I = Finset.univ := by
      change (if h : D < D then _ else I = Finset.univ) at hI
      simpa only [dif_neg (Nat.lt_irrefl D)] using hI
    subst I
    let E := Eh D hD le_rfl
    let F := Finset.univ.filter (fun j : Fin (B.p D) => E.symm (Sum.inr j) ∈ J)
    let A : Matrix (Fin 1) (Fin (B.p D)) ℝ := fun _ j => a * B.weight last (o last rfl) j
    have hfull : B.admissible (D + 1) Finset.univ := by
      simp [VectorReLUNet.admissible]
    have hbound := hlower B last Finset.univ F hfull (hpull D hD le_rfl J hJ)
    rw [hBl last, if_neg hnlast, if_pos rfl] at hbound
    have hA : (if (Finset.univ : Finset (Fin 1)) = ∅ ∨ F = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (A.submatrix (fun i : {i : Fin 1 // i ∈ (Finset.univ : Finset (Fin 1))} => i.val)
            (fun j : {j // j ∈ F} => j.val)))‖) ≤ b := by
      by_cases hF : F = ∅
      · simp [hF, hbpos.le]
      · have hU : (Finset.univ : Finset (Fin 1)) ≠ ∅ := Finset.univ_nonempty.ne_empty
        simp only [hU, hF, or_self, if_false]
        let T := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          ((B.weight last).submatrix
            (fun i : {i : Fin (B.p (D + 1)) // i ∈ (Finset.univ : Finset (Fin (B.p (D + 1))))} => i.val)
            (fun j : {j // j ∈ F} => j.val)))
        have hUb : (Finset.univ : Finset (Fin (B.p (D + 1)))) ≠ ∅ := by
          intro h
          have hm : o last rfl ∈ (Finset.univ : Finset (Fin (B.p (D + 1)))) := Finset.mem_univ _
          rw [h] at hm
          exact (Finset.notMem_empty _ hm)
        have hT : ‖T‖ ≤ N.ssnp / b := by
          simpa only [VectorReLUNet.submatrixNorm, hUb, hF, or_self, if_false] using hbound
        have haT : a * ‖T‖ ≤ b := by
          have hh : a * (N.ssnp / b) ≤ b := by
            rw [← mul_div_assoc, div_le_iff₀ hbpos, ← pow_two, hbsq]
            exact mul_le_mul_of_nonneg_left hN ha
          exact (mul_le_mul_of_nonneg_left hT ha).trans hh
        apply ContinuousLinearMap.opNorm_le_bound _ hbpos.le
        intro v
        refine le_trans ?_ (mul_le_mul_of_nonneg_right haT (norm_nonneg v))
        let T' := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (A.submatrix (fun i : {i : Fin 1 // i ∈ (Finset.univ : Finset (Fin 1))} => i.val)
            (fun j : {j // j ∈ F} => j.val)))
        change ‖T' v‖ ≤ a * ‖T‖ * ‖v‖
        have hTv : ‖T' v‖ = a * ‖T v‖ := by
          apply le_antisymm <;> apply (sq_le_sq₀ (by positivity) (by positivity)).mp
          all_goals
            have hTb : ‖T v‖ ^ 2 = ‖(T v).ofLp ⟨o last rfl, Finset.mem_univ _⟩‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_eq_single (s := Finset.univ) (f := fun i => ‖(T v).ofLp i‖ ^ 2)
                ⟨o last rfl, Finset.mem_univ _⟩ ?_ ?_
              · intro i _ hi
                exfalso
                apply hi
                apply Subtype.ext
                apply Fin.ext
                have h₁ := i.val.isLt
                have h₂ := (o last rfl).isLt
                change _ < B.p (D + 1) at h₂
                have hh := B.outputWidth
                omega
              · simp
            have hTf : ‖T' v‖ ^ 2 = ‖(T' v).ofLp ⟨0, Finset.mem_univ _⟩‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_eq_single (s := Finset.univ) (f := fun i => ‖(T' v).ofLp i‖ ^ 2)
                ⟨0, Finset.mem_univ _⟩ ?_ ?_
              · intro i _ hi
                exfalso
                exact hi (Subtype.ext (Subsingleton.elim _ _))
              · simp
            have hAp : (T' v).ofLp ⟨0, Finset.mem_univ _⟩ = a * (T v).ofLp ⟨o last rfl, Finset.mem_univ _⟩ := by
              change ((Matrix.toEuclideanLin (A.submatrix
                (fun i : {i : Fin 1 // i ∈ (Finset.univ : Finset (Fin 1))} => i.val)
                (fun j : {j // j ∈ F} => j.val))) v).ofLp ⟨0, Finset.mem_univ _⟩ =
                a * ((Matrix.toEuclideanLin ((B.weight last).submatrix
                  (fun i : {i : Fin (B.p (D + 1)) // i ∈ (Finset.univ : Finset (Fin (B.p (D + 1))))} => i.val)
                  (fun j : {j // j ∈ F} => j.val))) v).ofLp ⟨o last rfl, Finset.mem_univ _⟩
              rw [Matrix.toEuclideanLin_apply, Matrix.toEuclideanLin_apply]
              change (∑ j : {j // j ∈ F}, (a * B.weight last (o last rfl) j.val) * v.ofLp j) =
                a * (∑ j : {j // j ∈ F}, B.weight last (o last rfl) j.val * v.ofLp j)
              simp only [mul_assoc, Finset.mul_sum]
            rw [mul_pow, hTb, hTf, hAp, norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha, mul_pow]
        rw [hTv, mul_assoc]
        exact mul_le_mul_of_nonneg_left (T.le_opNorm v) ha
    exact carrier_selected_operator_bounds_3d873e93.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}.2.2
      _ _ _ _ (Ef last rfl) E 0 (P.weight last) A J b
      (fun s t => hfent last rfl s (.inl t)) (fun s t => hfent last rfl s (.inr t)) hbpos.le hA
  let first : Fin (D + 1) := ⟨0, by omega⟩
  refine ⟨D, P, by omega, hPw, ?_, ?_⟩
  · let f := P.layerSSNP
    have hn : last ≠ first := fun h => hnlast (congrArg Fin.val h)
    have hf : ∏ k ∈ (Finset.univ.erase first).erase last, f k ≤ 1 := by
      calc
        _ ≤ ∏ _k ∈ (Finset.univ.erase first).erase last, (1 : ℝ) := by
          apply Finset.prod_le_prod (fun k _ => hnonneg P k)
          intro k hk
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          exact hPi k (fun h => hk.2 (Fin.ext h)) (fun h => hk.1 (Fin.ext h))
        _ = 1 := Finset.prod_eq_one (fun _ _ => rfl)
    unfold VectorReLUNet.ssnp
    change (∏ k, f k) ≤ _
    rw [← Finset.prod_erase_mul Finset.univ f (Finset.mem_univ first),
      ← Finset.prod_erase_mul (Finset.univ.erase first) f (a := last) (by simp [hn])]
    calc
      _ ≤ (1 * z) * z := mul_le_mul
        (mul_le_mul hf hPf (hnonneg P last) zero_le_one) (hP0 first rfl) (hnonneg P first)
        (mul_nonneg zero_le_one (Real.sqrt_nonneg _))
      _ = 1 + a * Gamma := by
        rw [one_mul, ← pow_two, show z ^ 2 = 1 + b ^ 2 from Real.sq_sqrt (by positivity), hbsq]
  · intro S x hx hS _
    let u : Fin c → ℝ := Fin.cons S x
    have hu (s : Fin c) : 0 ≤ u s := by
      refine Fin.cases hS (fun j => (hx j).1) s
    have hdelta (s : Fin c) : (∑ t : Fin c, (if s = t then (1 : ℝ) else 0) * u t) = u s := by
      simp [ite_mul]
    have h0sum (i : Fin (B.p 1)) :
        (∑ t : Fin c, (∑ j ∈ Finset.univ.filter (fun j => g first rfl j = t),
          B.weight first i j) * u t) =
        ∑ j : Fin (B.p 0), B.weight first i j * B.hiddenEval x 0 (Nat.zero_le D) j := by
      simp only [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have hj : u (g first rfl j) = B.hiddenEval x 0 (Nat.zero_le D) j := rfl
      rw [← hj]
      simp [ite_mul]
    have hstates (l : ℕ) (hl : 0 < l) (hld : l ≤ D) (s : Fin c ⊕ Fin (B.p l)) :
        P.hiddenEval u l hld ((Eh l hl hld).symm s) = s.elim u (B.hiddenEval x l hld) := by
      induction l with
      | zero => omega
      | succ l ih =>
        let K : Fin (D + 1) := ⟨l, by omega⟩
        have hk : K.val < D := by exact Nat.lt_of_succ_le hld
        let w := P.hiddenEval u l (show l ≤ D by omega)
        let v := B.hiddenEval x l (show l ≤ D by omega)
        let er := Eh (l + 1) hl hld
        have hbias : P.bias K (er.symm s) = s.elim (fun _ => 0) (B.bias K) := hhBias K hk s
        have hsum : (∑ t : Fin (p l), P.weight K (er.symm s) t * w t) =
            s.elim u (fun i => ∑ j : Fin (B.p l), B.weight K i j * v j) := by
          by_cases h : l = 0
          · subst l
            let e := E0 first rfl
            rw [← e.symm.sum_comp (fun t => P.weight first (er.symm s) t * P.hiddenEval u 0 (Nat.zero_le _) t)]
            have hu0 (t : Fin c) : w (e.symm t) = u t := by
              change u (Fin.cast hp0 (e.symm t)) = u t
              exact congrArg u (e.apply_symm_apply t)
            change (∑ t : Fin c, P.weight first (er.symm s) (e.symm t) * w (e.symm t)) = _
            have he0 (t : Fin c) := h0ent first rfl s t
            change ∀ t, P.weight first (er.symm s) (e.symm t) = _ at he0
            simp only [he0, hu0]
            cases s with
            | inl s => exact hdelta s
            | inr i => exact h0sum i
          · let e := Eh l (by omega) (by omega)
            rw [← e.symm.sum_comp (fun t => P.weight K (er.symm s) t * w t)]
            have hwt (t : Fin c ⊕ Fin (B.p l)) : w (e.symm t) = t.elim u v :=
              ih (by omega) (by omega) t
            rw [Fintype.sum_sum_type]
            have hei (t : Fin c ⊕ Fin (B.p l)) := hient K h (ne_of_lt hk) s t
            change ∀ t, P.weight K (er.symm s) (e.symm t) = _ at hei
            simp only [hei, hwt]
            cases s with
            | inl s => simpa using hdelta s
            | inr i => simp
        change max ((∑ t : Fin (p l), P.weight K (er.symm s) t * w t) + P.bias K (er.symm s)) 0 = _
        rw [hsum, hbias]
        cases s with
        | inl s => simpa only [Sum.elim_inl, add_zero] using max_eq_left (hu s)
        | inr i => rfl
    have hbranch : B.affine last (B.hiddenEval x D le_rfl) (o last rfl) = phi x := by
      change B.eval x 0 = phi x
      rw [hBe, hphi]
    funext s
    let e := Eh D hD le_rfl
    let w := P.hiddenEval u D le_rfl
    let v := B.hiddenEval x D le_rfl
    change (∑ t : Fin (p D), P.weight last ((Ef last rfl).symm s) t * w t) +
      P.bias last ((Ef last rfl).symm s) = Fin.cons (α := fun _ => ℝ) (S + a * phi x) x s
    rw [← e.symm.sum_comp (fun t => P.weight last ((Ef last rfl).symm s) t * w t), Fintype.sum_sum_type]
    have hwt (t : Fin c ⊕ Fin (B.p D)) : w (e.symm t) = t.elim u v := hstates D hD le_rfl t
    have heF (t : Fin c ⊕ Fin (B.p D)) := hfent last rfl s t
    change ∀ t, P.weight last ((Ef last rfl).symm s) (e.symm t) = _ at heF
    have hbF : P.bias last ((Ef last rfl).symm s) = _ := hfBias last rfl s
    simp only [heF, hbF, hwt, Sum.elim_inl, Sum.elim_inr, hdelta]
    refine Fin.cases ?_ (fun j => ?_) s
    · simp only [if_true, mul_assoc, ← Finset.mul_sum]
      change S + a * (∑ j : Fin (B.p D), B.weight last (o last rfl) j * v j) +
        a * B.bias last (o last rfl) = S + a * phi x
      rw [← hbranch]
      simp only [VectorReLUNet.affine]
      ring
    · simp [u]
  /- @proof-region region.target-node.session.38576fa9a332751d end -/

end

end Statlib.Imported
