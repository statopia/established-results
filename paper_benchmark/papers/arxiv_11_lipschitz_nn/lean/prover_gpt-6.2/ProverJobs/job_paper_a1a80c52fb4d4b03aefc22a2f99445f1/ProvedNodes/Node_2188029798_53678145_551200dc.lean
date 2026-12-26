import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_1582316309_8de858a7_28363092
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2121658052_863bb76b_4ca1f3aa
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_885181941_bdd4e644_831313ba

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
theorem signed_tent_scan_53678145 : ∀ (K : ℕ) (hK : 0 < K) (b : Fin K → ℝ),
    let h : ℝ := 1 / (K : ℝ)
    let m : Fin K → ℝ := fun k => ((k.val : ℝ) + 1 / 2) * h
    let V : Fin K → ℝ → ℝ := fun k x => max 0 (h / 2 - |x - m k|)
    let P : ℝ → ℝ := fun x => ∑ k : Fin K, max 0 (b k) * V k x
    let N : ℝ → ℝ := fun x => ∑ k : Fin K, max 0 (-b k) * V k x
    let factorsOK : ∀ {d q : ℕ}, VectorReLUNet d q (2 * K) → Prop := fun R =>
      (∀ k : Fin K,
        R.layerSSNP ⟨2 * k.val, by have hk := k.isLt; omega⟩ ≤
          Real.sqrt (1 + (b k) ^ (2 : ℕ)) ∧
        R.layerSSNP ⟨2 * k.val + 1, by have hk := k.isLt; omega⟩ ≤ 1) ∧
      R.layerSSNP (Fin.last (2 * K)) ≤ 1
    (∃ R : VectorReLUNet 2 4 (2 * K),
      R.width ≤ 10 ∧ factorsOK R ∧
      ∀ (S x : ℝ), 0 ≤ S → x ∈ Set.Icc (0 : ℝ) 1 →
        R.eval ![S, x] = ![S, P x, N x, x]) ∧
    (∃ R : VectorReLUNet 1 3 (2 * K),
      R.width ≤ 9 ∧ factorsOK R ∧
      ∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → R.eval ![x] = ![P x, N x, x]) := by
  /- @proof-region region.target-node.session.a6b061598594496d begin -/
  intro K hK b h m V P N factorsOK
  have hh : 0 < h := by
    dsimp [h]
    positivity
  have vnonneg (k : Fin K) (x : ℝ) : 0 ≤ V k x := le_max_left _ _
  have support (k : Fin K) (x : ℝ) (hx : 0 < V k x) :
      (k.val : ℝ) * h < x ∧ x < ((k.val : ℝ) + 1) * h := by
    change 0 < max 0 (h / 2 - |x - m k|) at hx
    have ha : |x - m k| < h / 2 := by
      by_contra! hn
      rw [max_eq_left (by linarith : h / 2 - |x - m k| ≤ 0)] at hx
      linarith
    rcases abs_lt.mp ha with ⟨hl, hr⟩
    dsimp [m] at hl hr
    constructor <;> linarith
  have disjoint (i j : Fin K) (x : ℝ) (hne : i ≠ j)
      (hi : 0 < V i x) (hj : 0 < V j x) : False := by
    have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e)
    obtain hij | hji := lt_or_gt_of_ne hne'
    · have hc : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hc hh.le))
        ((support j x hj).1.trans (support i x hi).2)
    · have hc : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hji
      exact (not_lt_of_ge (mul_le_mul_of_nonneg_right hc hh.le))
        ((support i x hi).1.trans (support j x hj).2)
  let U (c : Fin K → ℝ) (l : ℕ) (x : ℝ) : ℝ :=
    ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.val < l), c j * V j x
  have u0 (c : Fin K → ℝ) (x : ℝ) : U c 0 x = 0 := by simp [U]
  have uK (c : Fin K → ℝ) (x : ℝ) : U c K x = ∑ j : Fin K, c j * V j x := by
    simp [U]
  have unonneg (c : Fin K → ℝ) (hc : ∀ j, 0 ≤ c j) (l : ℕ) (x : ℝ) :
      0 ≤ U c l x := by
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (vnonneg j x)
  have update (c : Fin K → ℝ) (hc : ∀ j, 0 ≤ c j) (k : Fin K) (x : ℝ) :
      max (U c k.val x) (c k * (h / 2 - |x - m k|)) = U c (k.val + 1) x := by
    have hins : Finset.univ.filter (fun j : Fin K => j.val < k.val + 1) =
        insert k (Finset.univ.filter (fun j : Fin K => j.val < k.val)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj
        by_cases e : j.val = k.val
        · exact Or.inl (Fin.ext e)
        · exact Or.inr (by omega)
      · rintro (rfl | hj) <;> omega
    have hsum : U c (k.val + 1) x = c k * V k x + U c k.val x := by
      simp only [U, hins, Finset.sum_insert (by simp : k ∉ Finset.univ.filter
        (fun j : Fin K => j.val < k.val))]
    rw [hsum]
    by_cases hv : 0 < V k x
    · have ht : 0 < h / 2 - |x - m k| := by
        by_contra! ht
        exact hv.not_ge (by change max 0 _ ≤ 0; rw [max_eq_left ht])
      have hz : U c k.val x = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        have hne : j ≠ k := by intro e; subst j; exact (lt_irrefl _ hlt)
        have hvj : V j x = 0 := le_antisymm
          (le_of_not_gt (fun hp => disjoint j k x hne hp hv)) (vnonneg j x)
        rw [hvj, mul_zero]
      rw [hz, add_zero, max_eq_right (mul_nonneg (hc k) ht.le)]
      change _ = c k * max 0 _
      rw [max_eq_right ht.le]
    · have hz := le_antisymm (le_of_not_gt hv) (vnonneg k x)
      have ht : h / 2 - |x - m k| ≤ 0 := (le_max_right 0 _).trans (le_of_eq hz)
      rw [hz, mul_zero, zero_add, max_eq_left
        ((mul_nonpos_of_nonneg_of_nonpos (hc k) ht).trans (unonneg c hc _ _))]
  choose T hTw hT0 hT1 hT2 hTe using
    fun k : Fin K => signed_tent_cell_863bb76b h (m k) (b k) hh
  let cp : Fin K → ℝ := fun k => max 0 (b k)
  let cn : Fin K → ℝ := fun k => max 0 (-b k)
  have hcp (k : Fin K) : 0 ≤ cp k := le_max_left _ _
  have hcn (k : Fin K) : 0 ≤ cn k := le_max_left _ _
  let Prefix (l : ℕ) (A : VectorReLUNet 1 3 (2 * l)) : Prop :=
    ∀ (k : Fin K) (hk : k.val < l),
      A.layerSSNP ⟨2 * k.val, by omega⟩ ≤ Real.sqrt (1 + (b k)^2) ∧
      A.layerSSNP ⟨2 * k.val + 1, by omega⟩ ≤ 1
  have colBound {n : ℕ} (i₀ : Fin n) (I : Finset (Fin n)) (J : Finset (Fin 1)) :
      (if I = ∅ ∨ J = ∅ then 0 else
        ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (fun (i : {i : Fin n // i ∈ I}) (_ : {j : Fin 1 // j ∈ J}) =>
            if i.val = i₀ then (1 : ℝ) else 0))‖) ≤ 1 := by
    classical
    split_ifs with hIJ
    · norm_num
    let M : Matrix {i : Fin n // i ∈ I} {j : Fin 1 // j ∈ J} ℝ :=
      fun i _ => if i.val = i₀ then 1 else 0
    change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro z
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr (fun e => hIJ (Or.inr e))
    let j₀ : {j : Fin 1 // j ∈ J} := ⟨j, hj⟩
    have sole (j' : {j : Fin 1 // j ∈ J}) : j' = j₀ :=
      Subtype.ext (Subsingleton.elim _ _)
    rw [Fintype.sum_eq_single j₀ (fun j' hne => (hne (sole j')).elim)]
    have hrow (i : {i : Fin n // i ∈ I}) :
        M.mulVec z.ofLp i = if i.val = i₀ then z.ofLp j₀ else 0 := by
      change ∑ j', M i j' * z.ofLp j' = _
      rw [Fintype.sum_eq_single j₀ (fun j' hne => (hne (sole j')).elim)]
      by_cases hi : i.val = i₀ <;> simp [M, hi]
    by_cases hi₀ : i₀ ∈ I
    · let a : {i : Fin n // i ∈ I} := ⟨i₀, hi₀⟩
      rw [Fintype.sum_eq_single a]
      · simp [hrow, a]
      · intro i hi
        have hne : i.val ≠ i₀ := fun e => hi (Subtype.ext e)
        simp [hrow, hne]
    · have hz (i : {i : Fin n // i ∈ I}) : i.val ≠ i₀ := by
        intro e
        exact hi₀ (e ▸ i.property)
      simpa [hrow, hz] using (sq_nonneg (z.ofLp j₀))
  have init : ∃ A : VectorReLUNet 1 3 0,
      A.width ≤ 9 ∧ A.layerSSNP 0 ≤ 1 ∧ ∀ x : ℝ, A.eval ![x] = ![0, 0, x] := by
    let A : VectorReLUNet 1 3 0 :=
      { p := fun i => if i = 0 then 1 else 3
        inputWidth := rfl
        outputWidth := rfl
        positiveWidth := by intro i; split <;> decide
        weight := fun k i _ => if i.val = 2 then 1 else 0
        bias := fun _ _ => 0 }
    refine ⟨A, ?_, ?_, ?_⟩
    · apply Finset.sup_le
      intro i _
      change (if i.val = 0 then 1 else 3) ≤ 9
      split <;> decide
    · apply Real.sSup_le _ (by norm_num)
      rintro a ⟨I, J, _, _, rfl⟩
      have he (i : Fin 3) : (i.val = 2) ↔ i = (2 : Fin 3) :=
        ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩
      unfold VectorReLUNet.submatrixNorm
      have hm' : (A.weight 0).submatrix (fun i : {i // i ∈ I} => i.val)
          (fun j : {j // j ∈ J} => j.val) =
          (fun i _ => if i.val = (2 : Fin 3) then (1 : ℝ) else 0) := by
        funext i j
        change (if i.val.val = 2 then (1 : ℝ) else 0) = _
        by_cases hi : i.val = (2 : Fin 3)
        · rw [if_pos ((he i.val).2 hi), if_pos hi]
        · rw [if_neg (fun e => hi ((he i.val).1 e)), if_neg hi]
      rw [hm']
      exact colBound (2 : Fin 3) I J
    · intro x
      ext i
      fin_cases i <;> simp [A, VectorReLUNet.eval, VectorReLUNet.affine,
        VectorReLUNet.hiddenEval]
  have scan (l : ℕ) (hl : l ≤ K) : ∃ A : VectorReLUNet 1 3 (2 * l),
      A.width ≤ 9 ∧ Prefix l A ∧ A.layerSSNP (Fin.last (2 * l)) ≤ 1 ∧
      ∀ x : ℝ, 0 ≤ x → A.eval ![x] = ![U cp l x, U cn l x, x] := by
    induction l with
    | zero =>
      obtain ⟨A, hw, ht, he⟩ := init
      refine ⟨A, hw, ?_, ht, ?_⟩
      · intro k hk
        omega
      · intro x hx
        simpa only [u0] using he x
    | succ l ih =>
      obtain ⟨A, hw, hp, ht, he⟩ := ih (by omega)
      let k : Fin K := ⟨l, by omega⟩
      obtain ⟨C, hCe, hCw, hCa, hCb, hCc, hCd⟩ :=
        vector_relu_ordered_compose_bdd4e644 1 3 3 (2 * l) A (T k)
      refine ⟨C, hCw.trans (max_le hw (hTw k)), ?_, hCd.trans (hT2 k), ?_⟩
      · intro j hj
        by_cases hjl : j.val < l
        · exact ⟨(hCa ⟨2 * j.val, by omega⟩).trans (hp j hjl).1,
            (hCa ⟨2 * j.val + 1, by omega⟩).trans (hp j hjl).2⟩
        · have ej : j = k := Fin.ext (show j.val = l by omega)
          subst j
          have hnon : 0 ≤ (T k).layerSSNP 0 := by
            apply Real.sSup_nonneg
            rintro a ⟨I, J, _, _, rfl⟩
            unfold VectorReLUNet.submatrixNorm
            split <;> positivity
          refine ⟨hCb.trans ?_, hCc.trans (hT1 k)⟩
          calc
            _ ≤ (T k).layerSSNP 0 * 1 := mul_le_mul_of_nonneg_left ht hnon
            _ ≤ _ := by simpa only [mul_one] using hT0 k
      · intro x hx
        rw [hCe]
        change (T k).eval (A.eval ![x]) = _
        rw [he x hx, hTe k _ _ x (unonneg cp hcp l x) (unonneg cn hcn l x) hx]
        change ![max (U cp k.val x) (cp k * (h / 2 - |x - m k|)),
          max (U cn k.val x) (cn k * (h / 2 - |x - m k|)), x] = _
        rw [update cp hcp, update cn hcn]
  obtain ⟨A, hAw, hAp, hAt, hAe⟩ := scan K le_rfl
  have hAf : factorsOK A := ⟨fun k => hAp k k.isLt, hAt⟩
  have hAeval (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : A.eval ![x] = ![P x, N x, x] := by
    simpa only [uK, P, N, cp, cn] using hAe x hx.1
  refine ⟨?_, ⟨A, hAw, hAf, hAeval⟩⟩
  let D : VectorReLUNet 1 1 (2 * K) :=
    { p := fun _ => 1
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by intro i; decide
      weight := fun _ _ _ => 1
      bias := fun _ _ => 0 }
  have hDw : D.width ≤ 1 := Finset.sup_le fun _ _ => le_rfl
  have hDf (k : Fin (2 * K + 1)) : D.layerSSNP k ≤ 1 := by
    apply Real.sSup_le _ (by norm_num)
    rintro a ⟨I, J, _, _, rfl⟩
    simpa [D, VectorReLUNet.submatrixNorm, Matrix.submatrix, Fin.eq_zero] using
      colBound (0 : Fin 1) I J
  have hDe (S : ℝ) (hS : 0 ≤ S) : D.eval ![S] = ![S] := by
    have aux (l : ℕ) (hl : l ≤ 2 * K) (i : Fin 1) :
        D.hiddenEval ![S] l hl i = S := by
      induction l with
      | zero => simp [D, VectorReLUNet.hiddenEval, Fin.eq_zero]
      | succ l ih =>
        change max (D.affine _ (D.hiddenEval ![S] l _) i) 0 = S
        have hz : D.hiddenEval ![S] l (by omega) 0 = S := by
          simpa only [Fin.eq_zero i] using ih (by omega)
        change max ((∑ j : Fin 1, 1 * D.hiddenEval ![S] l (by omega) j) + 0) 0 = S
        simp [hz, max_eq_left hS]
    ext i
    change (∑ j : Fin 1, 1 * D.hiddenEval ![S] (2 * K) le_rfl j) + 0 = ![S] i
    simp [aux, Fin.eq_zero]
  let d : Fin 2 → ℕ := fun _ => 1
  let q : Fin 2 → ℕ := Fin.cases 1 (fun _ => 3)
  let lanes : (j : Fin 2) → VectorReLUNet (d j) (q j) (2 * K) :=
    Fin.cases (motive := fun j => VectorReLUNet (d j) (q j) (2 * K)) D (fun _ => A)
  have hd : (∑ j : Fin 2, d j) = 2 := by simp [d]
  have hq : (∑ j : Fin 2, q j) = 4 := by rw [Fin.sum_univ_two]; rfl
  obtain ⟨B', hB'e, hB'w, hB'f⟩ := split_representation_operations_8de858a7.2.1
    2 (2 * K) (by decide) d q lanes
  have major (k : Fin (2 * K + 1)) (r : ℝ) (hr : 1 ≤ r)
      (ha : A.layerSSNP k ≤ r) : B'.layerSSNP k ≤ r := by
    apply (hB'f k).trans
    apply Finset.sup'_le
    intro j _
    fin_cases j
    · exact (hDf k).trans hr
    · exact ha
  have Bw : B'.width ≤ 10 := by
    have hs : (∑ j : Fin 2, (lanes j).width) = D.width + A.width := by
      rw [Fin.sum_univ_two]
      rfl
    rw [hs] at hB'w
    omega
  have transport {a z : ℕ} (C : VectorReLUNet a z (2 * K))
      (ha : a = 2) (hz : z = 4) :
      ∃ E : VectorReLUNet 2 4 (2 * K), E.width = C.width ∧
        (∀ k, E.layerSSNP k = C.layerSSNP k) ∧
        ∀ (v : Fin 2 → ℝ) (i : Fin 4),
          E.eval v i = C.eval (fun j => v (Fin.cast ha j)) (Fin.cast hz.symm i) := by
    subst a
    subst z
    exact ⟨C, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨B, hBw, hBf, hBe⟩ := transport B' hd hq
  refine ⟨B, hBw ▸ Bw, ?_, ?_⟩
  · rcases hAf with ⟨hf, ht⟩
    refine ⟨fun k => ⟨?_, ?_⟩, ?_⟩
    · rw [hBf]
      apply major _ _ _ (hf k).1
      exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith [sq_nonneg (b k)])
    · rw [hBf]
      exact major _ _ le_rfl (hf k).2
    · rw [hBf]
      exact major _ _ le_rfl ht
  · intro S x hS hx
    let v : Fin (∑ j : Fin 2, d j) → ℝ := fun j => ![S, x] (Fin.cast hd j)
    have input0 : (fun j : Fin (d 0) => v (finSigmaFinEquiv ⟨0, j⟩)) = ![S] := by
      funext j
      rw [Fin.eq_zero j]
      rfl
    have input1 : (fun j : Fin (d 1) => v (finSigmaFinEquiv ⟨1, j⟩)) = ![x] := by
      funext j
      rw [Fin.eq_zero j]
      rfl
    have out0 := hB'e v (0 : Fin 2) (0 : Fin 1)
    change _ = D.eval _ _ at out0
    rw [input0, hDe S hS] at out0
    have out1 (i : Fin 3) := hB'e v (1 : Fin 2) i
    have out1' (i : Fin 3) : B'.eval v (finSigmaFinEquiv ⟨(1 : Fin 2), i⟩) =
        ![P x, N x, x] i := by
      have hi := out1 i
      change _ = A.eval _ i at hi
      rw [input1, hAeval x hx] at hi
      exact hi
    funext i
    rw [hBe]
    change B'.eval v (Fin.cast hq.symm i) = _
    fin_cases i
    · exact out0
    · exact out1' 0
    · exact out1' 1
    · exact out1' 2
  /- @proof-region region.target-node.session.a6b061598594496d end -/

end

end Statlib.Imported
