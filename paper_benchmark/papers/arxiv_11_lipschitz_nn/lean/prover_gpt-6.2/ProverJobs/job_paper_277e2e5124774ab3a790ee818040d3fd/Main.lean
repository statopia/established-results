import ProverJobs.job_paper_277e2e5124774ab3a790ee818040d3fd.Vocabulary
import ProverJobs.job_paper_277e2e5124774ab3a790ee818040d3fd.ProvedNodes
import ProverJobs.job_paper_277e2e5124774ab3a790ee818040d3fd.Base

namespace Statlib.Imported
open scoped BigOperators
noncomputable section

theorem paper_277e2e5124774ab3a790ee818040d3fd
    (rho : ℝ) (m : ℕ) (hSign : rho = 1 ∨ rho = -1) :
    ∃ Phi : (Fin (m + 2) → ℝ) → (Fin (m + 1) → ℝ),
      Phi ∈ MaxMin.SSNN (m + 2) (m + 1) 1 (m + 4) 1 ∧
      ∀ (u v : ℝ) (w : Fin m → ℝ), (∀ i : Fin m, 0 ≤ w i) →
        let y := Phi (Fin.cons u (Fin.cons v w))
        y = Fin.cons ((u + v + rho * |u - v|) / 2) w ∧
          (rho = 1 → y 0 = max u v) ∧
          (rho = -1 → y 0 = min u v)
:= by
  /- @proof-region region.root.d75e9136f9da begin -/
  classical
  let a : ℝ := 1 / Real.sqrt 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hsq : a ^ 2 = 1 / 2 := by
    dsimp [a]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrsq : (rho * a) ^ 2 = 1 / 2 := by
    rcases hSign with h | h <;> rw [h] <;> nlinarith [hsq]
  let c0 : Fin (m + 4) := 0
  let c1 : Fin (m + 4) := (0 : Fin (m + 3)).succ
  let c2 : Fin (m + 4) := (0 : Fin (m + 2)).succ.succ
  let c3 : Fin (m + 4) := (0 : Fin (m + 1)).succ.succ.succ
  let c : Fin m → Fin (m + 4) := fun i => i.succ.succ.succ.succ
  let e : Fin m → Fin m → ℝ := fun i j => if j = i then 1 else 0
  let z : Fin m → ℝ := fun _ => 0
  let row : ℝ → ℝ → (Fin m → ℝ) → Fin (m + 2) → ℝ :=
    fun b d t => Fin.cons b (Fin.cons d t)
  let four {α : Type} (b d f g : α) (t : Fin m → α) : Fin (m + 4) → α :=
    Fin.cons b (Fin.cons d (Fin.cons f (Fin.cons g t)))
  let V : Matrix (Fin (m + 4)) (Fin (m + 2)) ℝ :=
    four (row a a z) (row (-a) (-a) z) (row a (-a) z) (row (-a) a z)
      (fun i => row 0 0 (e i))
  let W : Matrix (Fin (m + 1)) (Fin (m + 4)) ℝ :=
    Fin.cons (four a (-a) (rho * a) (rho * a) z) (fun i => four 0 0 0 0 (e i))
  have fourEval {α : Type} (b d f g : α) (t : Fin m → α) :
      four b d f g t c0 = b ∧ four b d f g t c1 = d ∧
        four b d f g t c2 = f ∧ four b d f g t c3 = g ∧
        ∀ i, four b d f g t (c i) = t i := by
    exact ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩
  have splitRows (i : Fin (m + 4)) :
      i = c0 ∨ i = c1 ∨ i = c2 ∨ i = c3 ∨ ∃ t, i = c t := by
    refine Fin.cases (Or.inl rfl) (fun i => ?_) i
    refine Fin.cases (Or.inr (Or.inl rfl)) (fun i => ?_) i
    refine Fin.cases (Or.inr (Or.inr (Or.inl rfl))) (fun i => ?_) i
    exact Fin.cases (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (fun i => Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))) i
  have sum4 (f : Fin (m + 4) → ℝ) :
      ∑ j, f j = f c0 + (f c1 + (f c2 + (f c3 + ∑ t, f (c t)))) := by
    simp only [Fin.sum_univ_succ, c0, c1, c2, c3, c]
  have dot (b d f g : ℝ) (s t : Fin m → ℝ) :
      ∑ j, row b d s j * row f g t j = b * f + (d * g + ∑ j, s j * t j) := by
    simp only [Fin.sum_univ_succ, row, Fin.cons_zero, Fin.cons_succ]
  have onehot (i : Fin m) (f : Fin m → ℝ) : ∑ j, e i j * f j = f i := by
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  let p : ℕ → ℕ := fun k => match k with
    | 0 => m + 2
    | 1 => m + 4
    | _ => m + 1
  let N : MaxMin.ReLUNet (m + 2) (m + 1) 1 :=
    { p := p
      inputWidth := rfl
      outputWidth := rfl
      positiveWidth := by
        intro k
        have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
        rcases hk with h | h | h <;> rw [h] <;> dsimp [p] <;> omega
      weight := by
        intro k
        refine Fin.cases V (fun j => ?_) k
        have hj : j = 0 := by apply Fin.ext; omega
        subst j
        exact W
      bias := fun _ _ => 0 }
  have nV : N.weight 0 = V := by rfl
  have nW : N.weight (0 : Fin 1).succ = W := by rfl
  have vdata := fourEval (row a a z) (row (-a) (-a) z) (row a (-a) z)
    (row (-a) a z) (fun i => row 0 0 (e i))
  change V c0 = _ ∧ V c1 = _ ∧ V c2 = _ ∧ V c3 = _ ∧ ∀ i, V (c i) = _ at vdata
  obtain ⟨v0, v1, v2, v3, vc⟩ := vdata
  have w0 : W 0 = four a (-a) (rho * a) (rho * a) z := rfl
  have wc (i : Fin m) : W i.succ = four 0 0 0 0 (e i) := by
    simp only [W, Fin.cons_succ]
  refine ⟨N.eval, ?_, ?_⟩
  · refine ⟨N, ?_, ?_, rfl⟩
    · intro k
      change p k.val ≤ m + 4
      have hk : k.val = 0 ∨ k.val = 1 ∨ k.val = 2 := by omega
      rcases hk with h | h | h <;> rw [h] <;> dsimp [p] <;> omega
    · have negRow (b d : ℝ) : -row b d z = row (-b) (-d) z := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · rfl
        · refine Fin.cases ?_ (fun l => ?_) k
          · rfl
          · change -(0 : ℝ) = 0
            simp
      have sep (I : Finset (Fin (m + 4))) (hI : N.admissible 1 I) :
          ¬ (c0 ∈ I ∧ c1 ∈ I) ∧ ¬ (c2 ∈ I ∧ c3 ∈ I) := by
        change ∀ i j : Fin (m + 4), i ∈ I → j ∈ I → i ≠ j →
          (V i, (0 : ℝ)) ≠ (-V j, -(0 : ℝ)) at hI
        constructor
        · rintro ⟨h0, h1⟩
          apply hI c1 c0 h1 h0 (by intro h; have h' := congrArg Fin.val h; change 1 = 0 at h'; omega)
          rw [v0, v1, negRow, neg_zero]
        · rintro ⟨h2, h3⟩
          apply hI c3 c2 h3 h2 (by intro h; have h' := congrArg Fin.val h; change 3 = 2 at h'; omega)
          rw [v2, v3, negRow, neg_neg, neg_zero]
      have fullSum {α : Type} [Fintype α] (f : α → ℝ) :
          (∑ j : {j : α // j ∈ (Finset.univ : Finset α)}, f j.val) = ∑ j, f j :=
        (Finset.sum_subtype Finset.univ (fun _ => Iff.rfl) f).symm
      have vin (I : Finset (Fin (m + 4))) (hI : N.admissible 1 I) :
          N.submatrixNorm 0 I Finset.univ ≤ 1 := by
        obtain ⟨h01, h23⟩ := sep I hI
        unfold MaxMin.ReLUNet.submatrixNorm
        split
        · norm_num
        · rw [nV]
          apply orthogonal_rows_contraction_2aba0601
          · rintro ⟨i, hi⟩ ⟨k, hk⟩ hne
            have hne' : i ≠ k := by
              intro h; subst k; exact hne rfl
            change (∑ j : {j : Fin (m + 2) // j ∈ (Finset.univ : Finset (Fin (m + 2)))},
              V i j.val * V k j.val) = 0
            rw [fullSum (fun j => V i j * V k j)]
            rcases splitRows i with rfl | rfl | rfl | rfl | ⟨l, rfl⟩ <;>
              rcases splitRows k with rfl | rfl | rfl | rfl | ⟨r, rfl⟩
            all_goals
              first
              | exact (hne' rfl).elim
              | exact (h01 ⟨hi, hk⟩).elim
              | exact (h01 ⟨hk, hi⟩).elim
              | exact (h23 ⟨hi, hk⟩).elim
              | exact (h23 ⟨hk, hi⟩).elim
              | simp only [v0, v1, v2, v3, vc, dot, z, mul_zero, zero_mul,
                  Finset.sum_const_zero, add_zero, zero_add]
            all_goals
              first
              | (rw [onehot]; exact if_neg (fun hlr => hne' (congrArg c hlr)))
              | ring
          · rintro ⟨i, hi⟩
            change (∑ j : {j : Fin (m + 2) // j ∈ (Finset.univ : Finset (Fin (m + 2)))},
              (V i j.val) ^ 2) ≤ 1
            rw [fullSum (fun j => (V i j) ^ 2)]
            rcases splitRows i with rfl | rfl | rfl | rfl | ⟨l, rfl⟩ <;>
              simp only [pow_two, v0, v1, v2, v3, vc, dot, z, mul_zero,
                Finset.sum_const_zero, add_zero, zero_add]
            all_goals first | nlinarith only [hsq] | (rw [onehot]; simp [e])
      have masked (I : Finset (Fin (m + 4))) (f : Fin (m + 4) → ℝ) :
          (∑ j : {j : Fin (m + 4) // j ∈ I}, f j.val) = ∑ j, if j ∈ I then f j else 0 := by
        rw [← Finset.sum_filter (s := Finset.univ) (fun j => j ∈ I) f]
        have hs : Finset.univ.filter (fun j => j ∈ I) = I := by ext j; simp
        rw [hs]
        exact (Finset.sum_subtype I (fun _ => Iff.rfl) f).symm
      have disjointRows (i k : Fin (m + 1)) (hne : i ≠ k) (j : Fin (m + 4)) :
          W i j * W k j = 0 := by
        revert hne
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;> intro hne
        · exact (hne rfl).elim
        · rw [w0, wc]
          obtain ⟨b0, b1, b2, b3, bc⟩ := fourEval 0 0 0 0 (e k)
          obtain ⟨_, _, _, _, tc⟩ := fourEval a (-a) (rho * a) (rho * a) z
          rcases splitRows j with rfl | rfl | rfl | rfl | ⟨l, rfl⟩ <;>
            simp only [b0, b1, b2, b3, bc, tc, z, mul_zero, zero_mul]
        · rw [wc, w0]
          obtain ⟨b0, b1, b2, b3, bc⟩ := fourEval 0 0 0 0 (e i)
          obtain ⟨_, _, _, _, tc⟩ := fourEval a (-a) (rho * a) (rho * a) z
          rcases splitRows j with rfl | rfl | rfl | rfl | ⟨l, rfl⟩ <;>
            simp only [b0, b1, b2, b3, bc, tc, z, mul_zero, zero_mul]
        · rw [wc, wc]
          obtain ⟨b0, b1, b2, b3, bc⟩ := fourEval 0 0 0 0 (e i)
          obtain ⟨d0, d1, d2, d3, dc⟩ := fourEval 0 0 0 0 (e k)
          rcases splitRows j with rfl | rfl | rfl | rfl | ⟨l, rfl⟩ <;>
            simp only [b0, b1, b2, b3, bc, d0, d1, d2, d3, dc, zero_mul]
          by_cases hl : l = i
          · have hlk : l ≠ k := fun h' => hne (congrArg Fin.succ (hl.symm.trans h'))
            simp [e, hl, show i ≠ k from fun h' => hlk (hl.trans h')]
          · simp [e, hl]
      have wout (I : Finset (Fin (m + 4))) (hI : N.admissible 1 I) :
          N.submatrixNorm (0 : Fin 1).succ Finset.univ I ≤ 1 := by
        obtain ⟨h01, h23⟩ := sep I hI
        unfold MaxMin.ReLUNet.submatrixNorm
        split
        · norm_num
        · rw [nW]
          apply orthogonal_rows_contraction_2aba0601
          · rintro ⟨i, hi⟩ ⟨k, hk⟩ hne
            have hne' : i ≠ k := by
              intro h; subst k; exact hne rfl
            change (∑ j : {j : Fin (m + 4) // j ∈ I}, W i j.val * W k j.val) = 0
            exact Finset.sum_eq_zero (fun j _ => disjointRows i k hne' j.val)
          · rintro ⟨i, hi⟩
            change (∑ j : {j : Fin (m + 4) // j ∈ I}, (W i j.val) ^ 2) ≤ 1
            rw [masked I (fun j => (W i j) ^ 2), sum4]
            refine Fin.cases ?_ (fun i => ?_) i
            · rw [w0]
              obtain ⟨b0, b1, b2, b3, bc⟩ := fourEval a (-a) (rho * a) (rho * a) z
              have hneg : (-a) ^ 2 = 1 / 2 := by nlinarith only [hsq]
              simp only [b0, b1, b2, b3, bc, z, zero_pow (by decide : (2 : ℕ) ≠ 0),
                ite_self, Finset.sum_const_zero, add_zero, hsq, hneg, hrsq]
              have pair (b d : Fin (m + 4)) (hb : ¬ (b ∈ I ∧ d ∈ I)) :
                  (if b ∈ I then (1 / 2 : ℝ) else 0) + (if d ∈ I then 1 / 2 else 0) ≤ 1 / 2 := by
                by_cases h : b ∈ I <;> by_cases h' : d ∈ I
                · exact (hb ⟨h, h'⟩).elim
                all_goals norm_num [h, h']
              linarith only [pair c0 c1 h01, pair c2 c3 h23]
            · rw [wc]
              obtain ⟨b0, b1, b2, b3, bc⟩ := fourEval 0 0 0 0 (e i)
              simp only [b0, b1, b2, b3, bc, zero_pow (by decide : (2 : ℕ) ≠ 0),
                ite_self, zero_add]
              calc
                _ ≤ ∑ j, e i j * e i j := by
                  apply Finset.sum_le_sum
                  intro j _
                  by_cases hj : c j ∈ I <;> simp [hj, ← pow_two, sq_nonneg]
                _ ≤ 1 := by rw [onehot]; simp [e]
      have layer (k : Fin 2)
          (ub : ∀ I J, N.admissible (k.val + 1) I → N.admissible k.val J → N.submatrixNorm k I J ≤ 1)
          (hz : ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ N.submatrixNorm k I J = 0) :
          0 ≤ N.layerSSNP k ∧ N.layerSSNP k ≤ 1 := by
        let S : Set ℝ := { b | ∃ I J,
          N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧ b = N.submatrixNorm k I J }
        change 0 ≤ sSup S ∧ sSup S ≤ 1
        have hmem : 0 ∈ S := by
          obtain ⟨I, J, hI, hJ, heq⟩ := hz
          exact ⟨I, J, hI, hJ, heq.symm⟩
        have hbound : ∀ b ∈ S, b ≤ 1 := by
          intro b hb
          obtain ⟨I, J, hI, hJ, rfl⟩ := hb
          exact ub I J hI hJ
        exact ⟨le_csSup ⟨1, hbound⟩ hmem, csSup_le ⟨0, hmem⟩ hbound⟩
      have emptyAdm : N.admissible 1 ∅ := by
        simp [MaxMin.ReLUNet.admissible]
      have l0 := layer 0 (by
        intro I J hI hJ
        change J = Finset.univ at hJ
        subst J
        exact vin I hI) (by
        refine ⟨∅, Finset.univ, emptyAdm, rfl, ?_⟩
        simp [MaxMin.ReLUNet.submatrixNorm])
      have l1 := layer (0 : Fin 1).succ (by
        intro I J hI hJ
        change I = Finset.univ at hI
        subst I
        exact wout J hJ) (by
        refine ⟨Finset.univ, ∅, rfl, emptyAdm, ?_⟩
        simp [MaxMin.ReLUNet.submatrixNorm])
      unfold MaxMin.ReLUNet.ssnp
      rw [Fin.prod_univ_succ, Fin.prod_univ_one]
      simpa only [one_mul] using mul_le_mul l0.2 l1.2 l1.1 (by norm_num : (0 : ℝ) ≤ 1)
  · intro u v w hw
    dsimp only
    let x : Fin (m + 2) → ℝ := Fin.cons u (Fin.cons v w)
    let h : Fin (m + 4) → ℝ := fun i => MaxMin.relu (∑ j, V i j * x j)
    have out (i : Fin (m + 1)) : N.eval x i = ∑ j, W i j * h j := by
      change (∑ j, W i j * MaxMin.relu ((∑ k, V j k * x k) + 0)) + 0 = _
      simp only [add_zero, h]
    let s := a * (u + v)
    let t := a * (u - v)
    have h0 : h c0 = MaxMin.relu s := by
      dsimp only [h, x, s]; rw [v0, dot]; simp [z]; ring_nf
    have h1 : h c1 = MaxMin.relu (-s) := by
      dsimp only [h, x, s]; rw [v1, dot]; simp [z]; ring_nf
    have h2 : h c2 = MaxMin.relu t := by
      dsimp only [h, x, t]; rw [v2, dot]; simp [z]; ring_nf
    have h3 : h c3 = MaxMin.relu (-t) := by
      dsimp only [h, x, t]; rw [v3, dot]; simp [z]; ring_nf
    have hc (i : Fin m) : h (c i) = w i := by
      dsimp only [h, x]; rw [vc, dot, onehot]; simp [MaxMin.relu, hw i]
    have reluSub (r : ℝ) : MaxMin.relu r - MaxMin.relu (-r) = r := by
      rcases le_total 0 r with hr | hr
      · rw [MaxMin.relu, MaxMin.relu, max_eq_left hr, max_eq_right (by linarith)]; ring
      · rw [MaxMin.relu, MaxMin.relu, max_eq_right hr, max_eq_left (by linarith)]; ring
    have reluAdd (r : ℝ) : MaxMin.relu r + MaxMin.relu (-r) = |r| := by
      rcases le_total 0 r with hr | hr
      · rw [MaxMin.relu, MaxMin.relu, max_eq_left hr, max_eq_right (by linarith), abs_of_nonneg hr, add_zero]
      · rw [MaxMin.relu, MaxMin.relu, max_eq_right hr, max_eq_left (by linarith), abs_of_nonpos hr, zero_add]
    have out0 : N.eval x 0 = (u + v + rho * |u - v|) / 2 := by
      rw [out, sum4, w0]
      obtain ⟨b0, b1, b2, b3, bc⟩ := fourEval a (-a) (rho * a) (rho * a) z
      simp only [b0, b1, b2, b3, bc, z, zero_mul, Finset.sum_const_zero, add_zero,
        h0, h1, h2, h3]
      calc
        _ = a * ((MaxMin.relu s - MaxMin.relu (-s)) + rho *
          (MaxMin.relu t + MaxMin.relu (-t))) := by ring
        _ = _ := by
          rw [reluSub, reluAdd]
          dsimp only [s, t]
          rw [abs_mul, abs_of_nonneg ha]
          calc
            _ = a ^ 2 * (u + v + rho * |u - v|) := by ring
            _ = _ := by rw [hsq]; ring
    change N.eval x = _ ∧ (rho = 1 → N.eval x 0 = _) ∧ (rho = -1 → N.eval x 0 = _)
    refine ⟨?_, ?_, ?_⟩
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa only [Fin.cons_zero] using out0
      · rw [Fin.cons_succ, out, sum4, wc]
        obtain ⟨b0, b1, b2, b3, bc⟩ := fourEval 0 0 0 0 (e j)
        simp only [b0, b1, b2, b3, bc, zero_mul, zero_add, hc, onehot]
    · intro hr
      rw [out0, hr]
      rcases le_total u v with huv | hvu
      · rw [max_eq_right huv, abs_of_nonpos (sub_nonpos.mpr huv)]; ring
      · rw [max_eq_left hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]; ring
    · intro hr
      rw [out0, hr]
      rcases le_total u v with huv | hvu
      · rw [min_eq_left huv, abs_of_nonpos (sub_nonpos.mpr huv)]; ring
      · rw [min_eq_right hvu, abs_of_nonneg (sub_nonneg.mpr hvu)]; ring
  /- @proof-region region.root.d75e9136f9da end -/

end

end Statlib.Imported
