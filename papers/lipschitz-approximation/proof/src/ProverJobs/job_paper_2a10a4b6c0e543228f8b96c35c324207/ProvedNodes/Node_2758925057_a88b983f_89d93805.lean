import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2758925057_a88b983f : ∀ (d D Wmax : ℕ) (R : LNN.FNNRep d D)
    (hRwidth : ∀ n : ℕ, n ≤ D + 1 → R.p n ≤ Wmax)
    (K : Set (Fin d → ℝ)) (C : ℝ)
    (hC : ∀ x ∈ K, C ≤ R.toFun x)
    (bnd : ℕ) (hbnd : 1 ≤ bnd) (hbound : ∀ n : ℕ, n ≤ D + 1 → R.p n ≤ bnd)
    (q : ℕ),
    ∃ R' : LNN.FNNRep d (D + q),
      (∀ n : ℕ, n ≤ D + q + 1 → R'.p n ≤ bnd) ∧
      (∀ n : ℕ, n ≤ D + q + 1 → R'.p n ≤ Wmax) ∧
      R'.rho ≤ R.rho ∧
      (∀ x ∈ K, R'.toFun x = R.toFun x) := by
  /- @proof-region region.target-node.session.fc64fd8f9f134bf0 begin -/
  intro d D Wmax R hRw Kset C hC bnd hbnd hwidth q
  let l2Norm : ∀ {n : ℕ}, (Fin n → ℝ) → ℝ := fun {n} v => Real.sqrt (∑ i : Fin n, (v i) ^ 2)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    exact ⟨R, fun n hn => hwidth n hn, fun n hn => hRw n hn, le_refl R.rho, fun x hx => rfl⟩
  · -- case q ≥ 1
    have h1W : 1 ≤ Wmax := by
      have h := hRw (D + 1) (le_refl (D + 1))
      rw [R.hp_last] at h
      exact h
    let c : ℝ := 1 - C
    let p' : ℕ → ℕ := fun n => if n ≤ D then R.p n else 1
    have hp'_eq : ∀ n, n ≤ D → p' n = R.p n := by
      intro n hn
      show (if n ≤ D then R.p n else 1) = R.p n
      rw [if_pos hn]
    have hp'_gt : ∀ n, D < n → p' n = 1 := by
      intro n hn
      show (if n ≤ D then R.p n else 1) = 1
      rw [if_neg (by omega : ¬ n ≤ D)]
    have hp'_le : ∀ n, n ≤ D + 1 → p' n = R.p n := by
      intro n hn
      by_cases h : n ≤ D
      · exact hp'_eq n h
      · have hnd : n = D + 1 := by omega
        rw [hnd, hp'_gt (D + 1) (by omega)]
        exact R.hp_last.symm
    have p'_zero : p' 0 = d := by
      rw [hp'_eq 0 (by omega)]
      exact R.hp_zero
    have p'_last : p' (D + q + 1) = 1 := hp'_gt (D + q + 1) (by omega)
    have p'_pos : ∀ n, n ≤ D + q + 1 → 1 ≤ p' n := by
      intro n hn
      by_cases h : n ≤ D
      · rw [hp'_eq n h]; exact R.hp_pos n (by omega)
      · rw [hp'_gt n (by omega)]
    have p'_width : ∀ n, n ≤ D + q + 1 → p' n ≤ Wmax := by
      intro n hn
      by_cases h : n ≤ D
      · rw [hp'_eq n h]; exact hRw n (by omega)
      · rw [hp'_gt n (by omega)]; exact h1W
    have p'_bnd : ∀ n, n ≤ D + q + 1 → p' n ≤ bnd := by
      intro n hn
      by_cases h : n ≤ D
      · rw [hp'_eq n h]; exact hwidth n (by omega)
      · rw [hp'_gt n (by omega)]; exact hbnd
    let W' : ∀ n : ℕ, Matrix (Fin (p' (n + 1))) (Fin (p' n)) ℝ := fun n =>
      if hn : n ≤ D then
        (R.W n).submatrix (Fin.cast (hp'_le (n + 1) (by omega)))
          (Fin.cast (hp'_le n (by omega)))
      else
        (1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix (Fin.cast (hp'_gt (n + 1) (by omega)))
          (Fin.cast (hp'_gt n (by omega)))
    let b' : ∀ n : ℕ, Fin (p' (n + 1)) → ℝ := fun n i =>
      if hn : n ≤ D then
        R.b n (Fin.cast (hp'_le (n + 1) (by omega)) i) + (if n = D then c else 0)
      else if n = D + q then -c else 0
    let R' : LNN.FNNRep d (D + q) :=
      { p := p', hp_pos := p'_pos, hp_zero := p'_zero, hp_last := p'_last, W := W', b := b' }
    have hzc : ∀ x ∈ Kset, 1 ≤ R.toFun x + c := by
      intro x hx
      linarith [hC x hx, (show c = 1 - C from rfl)]
    have hW'_le : ∀ (n : ℕ) (hn : n ≤ D),
        W' n = (R.W n).submatrix (Fin.cast (hp'_le (n + 1) (by omega)))
          (Fin.cast (hp'_le n (by omega))) := by
      intro n hn
      simp only [W']
      rw [dif_pos hn]
    have hW'_gt : ∀ (n : ℕ) (hn : ¬ n ≤ D),
        W' n = (1 : Matrix (Fin 1) (Fin 1) ℝ).submatrix
          (Fin.cast (hp'_gt (n + 1) (by omega))) (Fin.cast (hp'_gt n (by omega))) := by
      intro n hn
      simp only [W']
      rw [dif_neg hn]
    have hb'_le : ∀ (n : ℕ) (hn : n ≤ D) (i : Fin (p' (n + 1))),
        b' n i = R.b n (Fin.cast (hp'_le (n + 1) (by omega)) i) + (if n = D then c else 0) := by
      intro n hn i
      simp only [b']
      rw [dif_pos hn]
    have hb'_gt : ∀ (n : ℕ) (hn : ¬ n ≤ D) (i : Fin (p' (n + 1))),
        b' n i = (if n = D + q then -c else 0) := by
      intro n hn i
      simp only [b']
      rw [dif_neg hn]
    have hsum_reindex : ∀ (n : ℕ) (hn : n ≤ D) (g : Fin (R.p n) → ℝ),
        (∑ j : Fin (p' n), g (Fin.cast (hp'_le n (by omega)) j)) = ∑ j' : Fin (R.p n), g j' := by
      intro n hn g
      exact Equiv.sum_comp (Fin.castOrderIso (hp'_le n (by omega))).toEquiv g
    have hci : ∀ {a b : ℕ} (h1 h2 : a = b) (i : Fin a), Fin.cast h1 i = Fin.cast h2 i :=
      fun h1 h2 i => Fin.ext rfl
    let layer' : ∀ (n : ℕ), (Fin (p' n) → ℝ) → Fin (p' (n + 1)) → ℝ :=
      fun n v i => (∑ j : Fin (p' n), W' n i j * v j) + b' n i
    let layerR : ∀ (n : ℕ), (Fin (R.p n) → ℝ) → Fin (R.p (n + 1)) → ℝ :=
      fun n v i => (∑ j : Fin (R.p n), R.W n i j * v j) + R.b n i
    have hlayer_le : ∀ (n : ℕ) (hn : n ≤ D) (v' : Fin (p' n) → ℝ) (v : Fin (R.p n) → ℝ),
        (∀ j, v' j = v (Fin.cast (hp'_le n (by omega)) j)) →
        ∀ i : Fin (p' (n + 1)),
          layer' n v' i
            = layerR n v (Fin.cast (hp'_le (n + 1) (by omega)) i) + (if n = D then c else 0) := by
      intro n hn v' v hv i
      have hsum_eq : (∑ j : Fin (p' n), W' n i j * v' j)
          = ∑ j' : Fin (R.p n), R.W n (Fin.cast (hp'_le (n + 1) (by omega)) i) j' * v j' := by
        have h1 : (∑ j : Fin (p' n), W' n i j * v' j)
            = ∑ j : Fin (p' n),
                R.W n (Fin.cast (hp'_le (n + 1) (by omega)) i)
                  (Fin.cast (hp'_le n (by omega)) j) * v (Fin.cast (hp'_le n (by omega)) j) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [hW'_le n hn, Matrix.submatrix_apply, hv j]
        rw [h1]
        exact hsum_reindex n hn (fun j' => R.W n (Fin.cast (hp'_le (n + 1) (by omega)) i) j' * v j')
      rw [show layer' n v' i = (∑ j : Fin (p' n), W' n i j * v' j) + b' n i from rfl]
      rw [show layerR n v (Fin.cast (hp'_le (n + 1) (by omega)) i)
          = (∑ j' : Fin (R.p n), R.W n (Fin.cast (hp'_le (n + 1) (by omega)) i) j' * v j')
            + R.b n (Fin.cast (hp'_le (n + 1) (by omega)) i) from rfl]
      rw [hsum_eq, hb'_le n hn i]
      ring
    have huniq : ∀ j : Fin (R.p (D + 1)), j = Fin.cast R.hp_last.symm 0 := by
      intro j
      apply Fin.ext
      rw [show (Fin.cast R.hp_last.symm (0 : Fin 1)).val = 0 from rfl]
      have hj := j.isLt
      have hp := R.hp_last
      omega
    have hlayer_pad : ∀ (m : ℕ) (hmD : D < m) (d0 : ℝ) (i : Fin (p' (m + 1))),
        layer' m (fun _ => d0) i = d0 + b' m i := by
      intro m hmD d0 i
      rw [show layer' m (fun _ => d0) i
          = (∑ j : Fin (p' m), W' m i j * (fun _ => d0) j) + b' m i from rfl]
      have hW1 : ∀ j : Fin (p' m), W' m i j = 1 := by
        intro j
        have h1 := hp'_gt (m + 1) (by omega : D < m + 1)
        have h2 := hp'_gt m hmD
        rw [hW'_gt m (by omega : ¬ m ≤ D), Matrix.submatrix_apply, Matrix.one_apply,
          if_pos (by apply Fin.ext; show i.val = j.val; have hi := i.isLt; have hj := j.isLt; omega)]
      have hsumconst : (∑ j : Fin (p' m), d0) = d0 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hp'_gt m hmD]; simp
      have hsum : (∑ j : Fin (p' m), W' m i j * (fun _ => d0) j) = d0 := by
        have hstep : (∑ j : Fin (p' m), W' m i j * (fun _ => d0) j) = (∑ j : Fin (p' m), d0) := by
          apply Finset.sum_congr rfl
          intro j hj
          simp [hW1 j]
        rw [hstep]
        exact hsumconst
      rw [hsum]
    have hW'_one : ∀ (m : ℕ), ¬ m ≤ D → ∀ (i : Fin (p' (m + 1))) (j : Fin (p' m)), W' m i j = 1 := by
      intro m hmD i j
      rw [hW'_gt m hmD, Matrix.submatrix_apply, Matrix.one_apply,
        if_pos (by
          apply Fin.ext
          show i.val = j.val
          have hi := i.isLt
          have hj := j.isLt
          have h1 := hp'_gt (m + 1) (by omega : D < m + 1)
          have h2 := hp'_gt m (by omega : D < m)
          omega)]
    have hb'_pad0 : ∀ (m : ℕ), ¬ m ≤ D → m ≠ D + q → ∀ (i : Fin (p' (m + 1))), b' m i = 0 := by
      intro m hm hmq i
      rw [hb'_gt m hm i, if_neg hmq]
    have hl2Norm_comp : ∀ {n : ℕ} (e : Fin n ≃ Fin n) (v : Fin n → ℝ),
        l2Norm (fun i => v (e i)) = l2Norm v := by
      intro n e v
      unfold l2Norm
      congr 1
      exact Equiv.sum_comp e (fun i => v i ^ 2)
    have hl2Norm_nonneg : ∀ {n : ℕ} (v : Fin n → ℝ), 0 ≤ l2Norm v := by
      intro n v
      unfold l2Norm
      exact Real.sqrt_nonneg _
    have hl2Norm_mono : ∀ {n : ℕ} {v w : Fin n → ℝ}, (∀ i, |v i| ≤ |w i|) → l2Norm v ≤ l2Norm w := by
      intro n v w h
      have hv2 : l2Norm v ^ 2 = ∑ i : Fin n, v i ^ 2 := by
        unfold l2Norm
        exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (v i)))
      have hw2 : l2Norm w ^ 2 = ∑ i : Fin n, w i ^ 2 := by
        unfold l2Norm
        exact Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (w i)))
      apply le_of_sq_le_sq
      · rw [hv2, hw2]
        exact Finset.sum_le_sum (fun i _ => sq_le_sq.mpr (h i))
      · exact hl2Norm_nonneg w
    have hadm_pad : ∀ (m : ℕ), ¬ m ≤ D → admissibleRows (W' m) (b' m) = Finset.univ := by
      intro m hm
      ext I
      constructor
      · intro _; exact Finset.mem_univ I
      · intro _
        unfold admissibleRows
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
        intro i hi j hj hij
        exfalso
        apply hij
        apply Fin.ext
        have hi' := i.isLt
        have hj' := j.isLt
        have hp := hp'_gt (m + 1) (by omega : D < m + 1)
        omega
    have hW'_mulvec_const : ∀ (m : ℕ) (hm : ¬ m ≤ D) (x : Fin (p' m) → ℝ) (i i' : Fin (p' (m + 1))),
        (W' m).mulVec x i = (W' m).mulVec x i' := by
      intro m hm x i i'
      have hi : (W' m).mulVec x i = ∑ j : Fin (p' m), x j := by
        rw [show (W' m).mulVec x i = ∑ j : Fin (p' m), (W' m) i j * x j from rfl]
        exact Finset.sum_congr rfl (fun j _ => by rw [hW'_one m hm i j, one_mul])
      have hi' : (W' m).mulVec x i' = ∑ j : Fin (p' m), x j := by
        rw [show (W' m).mulVec x i' = ∑ j : Fin (p' m), (W' m) i' j * x j from rfl]
        exact Finset.sum_congr rfl (fun j _ => by rw [hW'_one m hm i' j, one_mul])
      rw [hi, hi']
    have hsum_one : ∀ {n : ℕ} (hn : n = 1) (f : Fin n → ℝ),
        (∑ j : Fin n, f j) = f (Fin.cast hn.symm 0) := by
      intro n hn f
      rw [Finset.sum_eq_single_of_mem (Fin.cast hn.symm 0) (Finset.mem_univ _)]
      intro b _ hb
      exfalso
      apply hb
      apply Fin.ext
      have hb' := b.isLt
      have ha : (Fin.cast hn.symm (0 : Fin 1)).val = 0 := by simp
      omega
    have hl2Norm_mulVec_pad_le : ∀ (m : ℕ) (hm : ¬ m ≤ D) (x : Fin (p' m) → ℝ),
        l2Norm ((W' m).mulVec x) ≤ l2Norm x := by
      intro m hm x
      have hconst : ∀ i, (W' m).mulVec x i = ∑ j : Fin (p' m), x j := by
        intro i
        rw [show (W' m).mulVec x i = ∑ j : Fin (p' m), (W' m) i j * x j from rfl]
        exact Finset.sum_congr rfl (fun j _ => by rw [hW'_one m hm i j, one_mul])
      have hDm : D < m := by omega
      have hcsum : (∑ j : Fin (p' m), x j) = x (Fin.cast (hp'_gt m hDm).symm 0) :=
        hsum_one (hp'_gt m hDm) x
      have hysq : l2Norm ((W' m).mulVec x) ^ 2 = (∑ j : Fin (p' m), x j) ^ 2 := by
        unfold l2Norm
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ((W' m).mulVec x i)))]
        have h1 : (∑ i : Fin (p' (m + 1)), ((W' m).mulVec x i) ^ 2)
            = ∑ i : Fin (p' (m + 1)), (∑ j : Fin (p' m), x j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hconst i]
        rw [h1]
        exact hsum_one (hp'_gt (m + 1) (by omega : D < m + 1))
          (fun _ => (∑ j : Fin (p' m), x j) ^ 2)
      have hxsq : l2Norm x ^ 2 = (x (Fin.cast (hp'_gt m hDm).symm 0)) ^ 2 := by
        unfold l2Norm
        rw [Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg (x i)))]
        exact hsum_one (hp'_gt m hDm) (fun j => x j ^ 2)
      apply le_of_sq_le_sq
      · exact le_of_eq (by rw [hysq, hcsum, hxsq])
      · exact hl2Norm_nonneg x
    have hopNormSub_pad_le : ∀ (m : ℕ) (hm : ¬ m ≤ D)
        (I : Finset (Fin (p' (m + 1)))) (J : Finset (Fin (p' m))),
        subOpNorm (W' m) I J ≤ 1 := by
      intro m hm I J
      unfold subOpNorm
      apply Real.sSup_le
      · intro r hr
        obtain ⟨x, ⟨hxnorm, hxsupp⟩, rfl⟩ := hr
        have hx2 : l2Norm x ^ 2 = ∑ j ∈ J, (x j) ^ 2 := by
          rw [show l2Norm x ^ 2 = ∑ j : Fin (p' m), (x j) ^ 2 from by
            unfold l2Norm
            exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
          exact (Finset.sum_subset (Finset.subset_univ J)
            (fun j _ hj => by rw [hxsupp j hj]; simp)).symm
        have hlx : l2Norm x ≤ 1 := by
          apply le_of_sq_le_sq _ zero_le_one
          rw [hx2, one_pow]
          exact hxnorm
        have hstep1 : Real.sqrt (∑ i ∈ I, ((W' m).mulVec x i) ^ 2)
            ≤ l2Norm ((W' m).mulVec x) := by
          unfold l2Norm
          apply Real.sqrt_le_sqrt
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            (fun i _ _ => sq_nonneg _)
        have hstep2 := hl2Norm_mulVec_pad_le m hm x
        linarith [hstep1, hstep2, hlx]
      · norm_num
    have hlayerNorm_pad_le : ∀ (l : ℕ) (hl : l ≤ D + q) (hlD : D < l),
        ssnpLayer R' l ≤ 1 := by
      intro l hl hlD
      unfold ssnpLayer
      apply Real.sSup_le
      · intro r hr
        obtain ⟨I, hI, J, hJ, rfl⟩ := hr
        exact hopNormSub_pad_le l (by omega) I J
      · norm_num
    have hl2Norm_cast : ∀ {n m : ℕ} (e : Fin n ≃ Fin m) (v : Fin m → ℝ),
        l2Norm (fun i => v (e i)) = l2Norm v := by
      intro n m e v
      unfold l2Norm
      congr 1
      exact Equiv.sum_comp e (fun k => v k ^ 2)
    have hopNormSub_nonneg : ∀ {m pp : ℕ} (A : Matrix (Fin m) (Fin pp) ℝ)
        (I : Finset (Fin m)) (J : Finset (Fin pp)), 0 ≤ subOpNorm A I J := by
      intro m pp A I J
      unfold subOpNorm
      apply Real.sSup_nonneg
      intro r hr
      obtain ⟨x, hx, rfl⟩ := hr
      exact Real.sqrt_nonneg _
    have hlayerNorm_nonneg : ∀ (l : ℕ) (hl : l ≤ D + q), 0 ≤ ssnpLayer R' l := by
      intro l hl
      unfold ssnpLayer
      apply Real.sSup_nonneg
      intro r hr
      obtain ⟨I, hI, J, hJ, rfl⟩ := hr
      exact hopNormSub_nonneg (W' l) I J
    have hcoord_le_l2Norm : ∀ {n : ℕ} (x : Fin n → ℝ) (j : Fin n), |x j| ≤ l2Norm x := by
      intro n x j
      unfold l2Norm
      apply le_of_sq_le_sq
      · rw [Real.sq_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg (x k))), sq_abs]
        exact Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ j)
      · exact Real.sqrt_nonneg _
    have hopNormSub_bddAbove : ∀ {m pp : ℕ} (A : Matrix (Fin m) (Fin pp) ℝ)
        (I : Finset (Fin m)) (J : Finset (Fin pp)),
        BddAbove ((fun x : Fin pp → ℝ => Real.sqrt (∑ i ∈ I, ((A.mulVec x) i) ^ 2)) ''
          {x : Fin pp → ℝ | (∑ j ∈ J, (x j) ^ 2) ≤ 1 ∧ ∀ j, j ∉ J → x j = 0}) := by
      intro m pp A I J
      refine ⟨Real.sqrt (∑ i : Fin m, (∑ j : Fin pp, |A i j|) ^ 2), ?_⟩
      intro r hr
      obtain ⟨x, ⟨hxnorm, hxsupp⟩, rfl⟩ := hr
      have hlx : l2Norm x ≤ 1 := by
        have hx2 : l2Norm x ^ 2 = ∑ j ∈ J, (x j) ^ 2 := by
          rw [show l2Norm x ^ 2 = ∑ j : Fin pp, (x j) ^ 2 from by
            unfold l2Norm; exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
          exact (Finset.sum_subset (Finset.subset_univ J)
            (fun j _ hj => by rw [hxsupp j hj]; simp)).symm
        apply le_of_sq_le_sq _ zero_le_one
        rw [hx2, one_pow]; exact hxnorm
      have hcoord : ∀ j : Fin pp, |x j| ≤ 1 := fun j => le_trans (hcoord_le_l2Norm x j) hlx
      have hx_bound : ∀ i : Fin m, |(A.mulVec x) i| ≤ ∑ j : Fin pp, |A i j| := by
        intro i
        calc |(A.mulVec x) i| = |∑ j : Fin pp, A i j * x j| := by
              rw [show (A.mulVec x) i = ∑ j : Fin pp, A i j * x j from rfl]
          _ ≤ ∑ j : Fin pp, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin pp, |A i j| * |x j| := by
              apply Finset.sum_congr rfl; intro j _; rw [abs_mul]
          _ ≤ ∑ j : Fin pp, |A i j| := by
              apply Finset.sum_le_sum; intro j _
              exact le_trans (mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)) (le_of_eq (mul_one _))
      apply Real.sqrt_le_sqrt
      calc (∑ i ∈ I, ((A.mulVec x) i) ^ 2)
          ≤ ∑ i ∈ I, (∑ j : Fin pp, |A i j|) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (Finset.sum_nonneg (fun j _ => abs_nonneg (A i j)))]
              exact hx_bound i)
        _ ≤ ∑ i : Fin m, (∑ j : Fin pp, |A i j|) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
    have hopNormSub_reindex_le : ∀ {m pp m' pp' : ℕ} (A : Matrix (Fin m) (Fin pp) ℝ)
        (r : Fin m' ≃ Fin m) (c : Fin pp' ≃ Fin pp) (I : Finset (Fin m')) (J : Finset (Fin pp')),
        subOpNorm (A.submatrix r c) I J ≤ subOpNorm A (I.image r) (J.image c) := by
      intro m pp m' pp' A r c I J
      conv_lhs => unfold subOpNorm
      apply Real.sSup_le
      · intro s hs
        obtain ⟨x, ⟨hxnorm, hxsupp⟩, rfl⟩ := hs
        set xt : Fin pp → ℝ := fun k => x (c.symm k) with hxt
        have hxt_ball : (∑ k ∈ J.image c, (xt k) ^ 2) ≤ 1 := by
          have e : (∑ k ∈ J.image c, (xt k) ^ 2) = ∑ j ∈ J, (x j) ^ 2 := by
            have hsum_image : (∑ k ∈ J.image c, (xt k) ^ 2) = ∑ j ∈ J, (xt (c j)) ^ 2 :=
              Finset.sum_image (fun x1 _ x2 _ hxy => c.injective hxy)
            rw [hsum_image]
            apply Finset.sum_congr rfl
            intro j _
            simp [hxt]
          rw [e]; exact hxnorm
        have hxt_supp : ∀ k, k ∉ J.image c → xt k = 0 := by
          intro k hk
          rw [hxt]
          apply hxsupp
          intro hmem
          exact hk (Finset.mem_image.mpr ⟨c.symm k, hmem, by simp⟩)
        have hmeq : ∀ i' : Fin m', (A.submatrix r c).mulVec x i' = (A.mulVec xt) (r i') := by
          intro i'
          have h1 : (A.submatrix r c).mulVec x i' = ∑ j : Fin pp', A (r i') (c j) * x j := by
            rw [show (A.submatrix r c).mulVec x i' = ∑ j : Fin pp', (A.submatrix r c) i' j * x j from rfl]
            apply Finset.sum_congr rfl; intro j _; rw [Matrix.submatrix_apply]
          have h2 : (A.mulVec xt) (r i') = ∑ k : Fin pp, A (r i') k * x (c.symm k) := by
            rw [show (A.mulVec xt) (r i') = ∑ k : Fin pp, A (r i') k * xt k from rfl, hxt]
          rw [h1, h2]
          rw [show (∑ j : Fin pp', A (r i') (c j) * x j)
              = ∑ j : Fin pp', A (r i') (c j) * x (c.symm (c j)) from by
            apply Finset.sum_congr rfl; intro j _; simp]
          exact Equiv.sum_comp c (fun k => A (r i') k * x (c.symm k))
        have hsum_eq : (∑ i' ∈ I, ((A.submatrix r c).mulVec x i') ^ 2)
            = ∑ i ∈ I.image r, (A.mulVec xt i) ^ 2 := by
          have h1 : (∑ i' ∈ I, ((A.submatrix r c).mulVec x i') ^ 2)
              = ∑ i' ∈ I, ((A.mulVec xt) (r i')) ^ 2 := by
            apply Finset.sum_congr rfl; intro i' _; rw [hmeq i']
          have h2 : (∑ i ∈ I.image r, (A.mulVec xt i) ^ 2)
              = ∑ i' ∈ I, ((A.mulVec xt) (r i')) ^ 2 :=
            Finset.sum_image (fun x1 _ x2 _ hxy => r.injective hxy)
          rw [h1, h2]
        refine le_csSup (hopNormSub_bddAbove A (I.image r) (J.image c)) ⟨xt, ⟨hxt_ball, hxt_supp⟩, ?_⟩
        show Real.sqrt (∑ i ∈ I.image r, (A.mulVec xt i) ^ 2)
            = Real.sqrt (∑ i' ∈ I, ((A.submatrix r c).mulVec x i') ^ 2)
        rw [hsum_eq]
      · exact hopNormSub_nonneg A (I.image r) (J.image c)
    have hlayerNorm_nonneg_R : ∀ (l : ℕ) (hl : l ≤ D), 0 ≤ ssnpLayer R l := by
      intro l hl
      unfold ssnpLayer
      apply Real.sSup_nonneg
      intro r hr
      obtain ⟨I, hI, J, hJ, rfl⟩ := hr
      exact hopNormSub_nonneg (R.W l) I J
    have hlayerNorm_bddAbove_R : ∀ (l : ℕ) (hl : l ≤ D),
        BddAbove {c : ℝ | ∃ I ∈ R.rowFamAbove l, ∃ J ∈ R.rowFam l, c = subOpNorm (R.W l) I J} := by
      intro l hl
      apply Set.Finite.bddAbove
      refine Set.Finite.subset (Set.finite_range
        (fun p : Finset (Fin (R.p (l + 1))) × Finset (Fin (R.p l)) =>
          subOpNorm (R.W l) p.1 p.2)) ?_
      intro r hr
      obtain ⟨I, hI, J, hJ, rfl⟩ := hr
      exact ⟨(I, J), rfl⟩
    have hopNormSub_mono_I : ∀ {m pp : ℕ} (A : Matrix (Fin m) (Fin pp) ℝ)
        (I I' : Finset (Fin m)) (J : Finset (Fin pp)), I ⊆ I' →
        subOpNorm A I J ≤ subOpNorm A I' J := by
      intro m pp A I I' J hsub
      conv_lhs => unfold subOpNorm
      apply Real.sSup_le
      · intro r hr
        obtain ⟨x, ⟨hxnorm, hxsupp⟩, rfl⟩ := hr
        refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun i _ _ => sq_nonneg _))) ?_
        exact le_csSup (hopNormSub_bddAbove A I' J) ⟨x, ⟨hxnorm, hxsupp⟩, rfl⟩
      · exact hopNormSub_nonneg A I' J
    have hadm_corr : ∀ {a b A B : ℕ} (e1 : Fin a ≃ Fin A) (e0 : Fin b ≃ Fin B)
        (Wm : Matrix (Fin A) (Fin B) ℝ) (bm : Fin A → ℝ)
        (Wm' : Matrix (Fin a) (Fin b) ℝ) (bm' : Fin a → ℝ),
        (∀ i j, Wm' i j = Wm (e1 i) (e0 j)) → (∀ i, bm' i = bm (e1 i)) →
        ∀ I : Finset (Fin a), I ∈ admissibleRows Wm' bm' → I.image e1 ∈ admissibleRows Wm bm := by
      intro a b A B e1 e0 Wm bm Wm' bm' hW hb I hI
      unfold admissibleRows at hI ⊢
      rw [Finset.mem_filter, Finset.mem_powerset] at hI
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
      intro i' hi' j' hj' hij
      rw [Finset.mem_image] at hi' hj'
      obtain ⟨i, hi, rfl⟩ := hi'
      obtain ⟨j, hj, rfl⟩ := hj'
      intro hcontra
      have hfst : Wm (e1 i) = -(Wm (e1 j)) := by
        have h := congrArg Prod.fst hcontra; simpa using h
      have hsnd : bm (e1 i) = -(bm (e1 j)) := by
        have h := congrArg Prod.snd hcontra; simpa using h
      have hij' : i ≠ j := fun h => hij (by rw [h])
      have hWneg : Wm' i = -(Wm' j) := by
        funext c
        rw [hW i c]
        show Wm (e1 i) (e0 c) = -(Wm' j c)
        rw [hW j c]
        simpa using congrFun hfst (e0 c)
      have hbneg : bm' i = -(bm' j) := by
        rw [hb i, hb j]; exact hsnd
      exact hI.2 i hi j hj hij' (by rw [hWneg, hbneg]; simp)
    refine ⟨R', ?_, ?_, ?_, ?_⟩
    · exact p'_bnd
    · exact p'_width
    · have hidx_above : ∀ (n : ℕ) (hn : n ≤ D) (hnD : n + 1 ≤ D)
          (I : Finset (Fin (p' (n + 1)))),
          I ∈ R'.rowFamAbove n →
            I.image ((Fin.castOrderIso (hp'_le (n + 1) (by omega))).toEquiv) ∈ R.rowFamAbove n := by
        intro n hn hnD I hI
        have e1' : R'.rowFamAbove n = admissibleRows (W' n) (b' n) := by
          unfold rowFamAbove; rw [if_neg (by omega : ¬ n + 1 = (D + q) + 1)]
        have e2' : R.rowFamAbove n = admissibleRows (R.W n) (R.b n) := by
          unfold rowFamAbove; rw [if_neg (by omega : ¬ n + 1 = D + 1)]
        rw [e1'] at hI
        rw [e2']
        exact hadm_corr ((Fin.castOrderIso (hp'_le (n + 1) (by omega))).toEquiv)
          ((Fin.castOrderIso (hp'_le n (by omega))).toEquiv) (R.W n) (R.b n) (W' n) (b' n)
          (by intro i j; rw [hW'_le n hn, Matrix.submatrix_apply]; congr 2 <;> exact Fin.ext rfl)
          (by intro i; rw [hb'_le n hn i, if_neg (by omega : ¬ n = D), add_zero]; congr 1) I hI
      have hidx_below : ∀ (n : ℕ) (hn : n ≤ D) (J : Finset (Fin (p' n))),
          J ∈ R'.rowFam n →
            J.image ((Fin.castOrderIso (hp'_le n (by omega))).toEquiv) ∈ R.rowFam n := by
        intro n hn J hJ
        rcases n with _ | k
        · have h0' : R'.rowFam 0 = ({Finset.univ} : Finset (Finset (Fin (p' 0)))) := by
            unfold rowFam; rw [dif_pos rfl]
          rw [h0', Finset.mem_singleton] at hJ
          subst hJ
          have h0 : R.rowFam 0 = ({Finset.univ} : Finset (Finset (Fin (R.p 0)))) := by
            unfold rowFam; rw [dif_pos rfl]
          rw [h0, Finset.mem_singleton]
          ext x
          constructor
          · intro _; exact Finset.mem_univ x
          · intro _
            rw [Finset.mem_image]
            exact ⟨((Fin.castOrderIso (hp'_le 0 (by omega))).toEquiv).symm x,
              Finset.mem_univ _, by simp⟩
        · have hn0 : (k + 1) ≠ 0 := by omega
          have hJ1 : R'.rowFam (k + 1) = admissibleRows (W' ((k + 1) - 1)) (b' ((k + 1) - 1)) := by
            unfold rowFam; rw [dif_neg hn0]
          have hJ1b : R.rowFam (k + 1) = admissibleRows (R.W ((k + 1) - 1)) (R.b ((k + 1) - 1)) := by
            unfold rowFam; rw [dif_neg hn0]
          rw [hJ1] at hJ
          rw [hJ1b]
          exact hadm_corr ((Fin.castOrderIso (hp'_le (k + 1) (by omega))).toEquiv)
            ((Fin.castOrderIso (hp'_le ((k + 1) - 1) (by omega))).toEquiv)
            (R.W ((k + 1) - 1)) (R.b ((k + 1) - 1)) (W' ((k + 1) - 1)) (b' ((k + 1) - 1))
            (by intro i j; rw [hW'_le ((k + 1) - 1) (by omega), Matrix.submatrix_apply]; congr 2 <;> exact Fin.ext rfl)
            (by intro i; rw [hb'_le ((k + 1) - 1) (by omega) i, if_neg (by omega : ¬ (k + 1) - 1 = D), add_zero]; congr 1) J hJ
      have hlayer_le : ∀ (l : ℕ) (hl : l ≤ D), ssnpLayer R' l ≤ ssnpLayer R l := by
        intro l hl
        conv_lhs => unfold ssnpLayer
        apply Real.sSup_le
        · intro r hr
          obtain ⟨I, hI, J, hJ, rfl⟩ := hr
          by_cases hcase : l + 1 ≤ D
          · have hIi := hidx_above l hl hcase I hI
            have hJi := hidx_below l hl J hJ
            have hstep : subOpNorm (W' l) I J ≤ subOpNorm (R.W l)
                (I.image ((Fin.castOrderIso (hp'_le (l + 1) (by omega))).toEquiv))
                (J.image ((Fin.castOrderIso (hp'_le l (by omega))).toEquiv)) := by
              rw [hW'_le l hl]
              exact hopNormSub_reindex_le (R.W l) ((Fin.castOrderIso (hp'_le (l + 1) (by omega))).toEquiv)
                ((Fin.castOrderIso (hp'_le l (by omega))).toEquiv) I J
            exact le_trans hstep (le_csSup (hlayerNorm_bddAbove_R l hl) ⟨_, hIi, _, hJi, rfl⟩)
          · have huniv : Finset.univ ∈ R.rowFamAbove l := by
              have hE : R.rowFamAbove l = ({Finset.univ} : Finset (Finset (Fin (R.p (l + 1))))) := by
                unfold rowFamAbove; rw [if_pos (by omega : l + 1 = D + 1)]
              rw [hE, Finset.mem_singleton]
            have hJi := hidx_below l hl J hJ
            have hstep : subOpNorm (W' l) I J ≤ subOpNorm (R.W l)
                (I.image ((Fin.castOrderIso (hp'_le (l + 1) (by omega))).toEquiv))
                (J.image ((Fin.castOrderIso (hp'_le l (by omega))).toEquiv)) := by
              rw [hW'_le l hl]
              exact hopNormSub_reindex_le (R.W l) ((Fin.castOrderIso (hp'_le (l + 1) (by omega))).toEquiv)
                ((Fin.castOrderIso (hp'_le l (by omega))).toEquiv) I J
            have hmono : subOpNorm (R.W l) (I.image ((Fin.castOrderIso (hp'_le (l + 1) (by omega))).toEquiv))
                (J.image ((Fin.castOrderIso (hp'_le l (by omega))).toEquiv))
                ≤ subOpNorm (R.W l) Finset.univ
                  (J.image ((Fin.castOrderIso (hp'_le l (by omega))).toEquiv)) :=
              hopNormSub_mono_I (R.W l) _ Finset.univ _ (Finset.subset_univ _)
            exact le_trans hstep (le_trans hmono
              (le_csSup (hlayerNorm_bddAbove_R l hl) ⟨Finset.univ, huniv, _, hJi, rfl⟩))
        · exact hlayerNorm_nonneg_R l hl
      have hstep1 : R'.rho ≤ ∏ l ∈ Finset.range (D + q + 1),
          (if l ≤ D then ssnpLayer R l else 1) := by
        rw [show R'.rho = ∏ l ∈ Finset.range (D + q + 1), ssnpLayer R' l from rfl]
        apply Finset.prod_le_prod
        · intro l hl
          exact hlayerNorm_nonneg l (by have := Finset.mem_range.mp hl; omega)
        · intro l hl
          have hle : l ≤ D + q := by have := Finset.mem_range.mp hl; omega
          by_cases hld : l ≤ D
          · rw [if_pos hld]; exact hlayer_le l hld
          · rw [if_neg hld]; exact hlayerNorm_pad_le l hle (by omega)
      have hstep2 : (∏ l ∈ Finset.range (D + q + 1),
          (if l ≤ D then ssnpLayer R l else 1)) = R.rho := by
        rw [show R.rho = ∏ l ∈ Finset.range (D + 1), ssnpLayer R l from rfl]
        rw [← Finset.prod_filter (p := fun l => l ≤ D) (f := fun l => ssnpLayer R l)]
        have hfilter : (Finset.range (D + q + 1)).filter (fun l => l ≤ D) = Finset.range (D + 1) := by
          ext l
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · intro h; omega
          · intro h; omega
        rw [hfilter]
      exact le_trans hstep1 (le_of_eq hstep2)
    · let el : ∀ {L : ℕ} (N : FNNRep d L) (n : ℕ) (x : Fin d → ℝ), Fin (N.p n) → ℝ :=
        fun {L} N n x => N.evalAux n (fun j => x (Fin.cast N.hp_zero j))
      intro x hx
      have hprefix : ∀ (n : ℕ) (hn : n ≤ D) (i : Fin (p' n)),
          el R' n x i = el R n x (Fin.cast (hp'_le n (by omega)) i) := by
        intro n
        induction n with
        | zero =>
            intro _ i
            show x (Fin.cast R'.hp_zero i) = x (Fin.cast R.hp_zero (Fin.cast (hp'_le 0 (by omega)) i))
            exact congrArg x (Fin.ext rfl)
        | succ m ih =>
            intro hm1 i
            have hmD : m ≤ D := by omega
            have hmne : m ≠ D := by omega
            rw [show el R' (m + 1) x = (fun i => max (layer' m (el R' m x) i) 0) from rfl]
            rw [show el R (m + 1) x = (fun i => max (layerR m (el R m x) i) 0) from rfl]
            simp only []
            rw [hlayer_le m hmD (el R' m x) (el R m x) (fun j => ih hmD j) i, if_neg hmne, add_zero]
      have hbase : el R' (D + 1) x = (fun _ => R.toFun x + c) := by
        funext i
        show max (layer' D (el R' D x) i) 0 = R.toFun x + c
        rw [hlayer_le D (le_refl D) (el R' D x) (el R D x) (fun j => hprefix D (le_refl D) j) i, if_pos rfl]
        have hz' : layerR D (el R D x) (Fin.cast (hp'_le (D + 1) (by omega)) i) = R.toFun x :=
          (congrArg (layerR D (el R D x)) (huniq (Fin.cast (hp'_le (D + 1) (by omega)) i))).trans rfl
        rw [hz']
        exact le_antisymm (max_le le_rfl (by linarith [hzc x hx])) (le_max_left _ 0)
      have hprop : ∀ m, D + 1 ≤ m → m ≤ D + q → el R' m x = (fun _ => R.toFun x + c) := by
        intro m
        induction m with
        | zero => intro hm1 hmq; omega
        | succ k ih =>
            intro hm1 hmq
            by_cases hkD : k = D
            · subst hkD; exact hbase
            · have hkD' : D < k := by omega
              have hk1 : D + 1 ≤ k := by omega
              have hkq : k ≤ D + q := by omega
              funext i
              show max (layer' k (el R' k x) i) 0 = R.toFun x + c
              rw [ih hk1 hkq, hlayer_pad k hkD' (R.toFun x + c) i,
                hb'_gt k (by omega : ¬ k ≤ D) i, if_neg (by omega : ¬ k = D + q), add_zero]
              exact le_antisymm (max_le le_rfl (by linarith [hzc x hx])) (le_max_left _ 0)
      rw [show R'.toFun x = layer' (D + q) (el R' (D + q) x) (Fin.cast R'.hp_last.symm 0) from rfl]
      rw [hprop (D + q) (by omega) (le_refl (D + q)),
        hlayer_pad (D + q) (by omega : D < D + q) (R.toFun x + c) (Fin.cast R'.hp_last.symm 0),
        hb'_gt (D + q) (by omega : ¬ D + q ≤ D) (Fin.cast R'.hp_last.symm 0), if_pos rfl]
      ring
  /- @proof-region region.target-node.session.fc64fd8f9f134bf0 end -/

end

end Statlib.Imported

