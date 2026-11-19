import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2800177813_2d5ba7f3_eb58a701

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_3001112230_bb0eece8 : ∀ (a bb cc : ℕ) (W2 : Matrix (Fin a) (Fin bb) ℝ) (b2 : Fin a → ℝ)
    (W1 : Matrix (Fin bb) (Fin cc) ℝ) (b1 : Fin bb → ℝ)
    (W21 : Matrix (Fin a) (Fin cc) ℝ) (b21 : Fin a → ℝ)
    (hW21 : ∀ (i : Fin a) (j : Fin cc), W21 i j = ∑ k : Fin bb, W2 i k * W1 k j)
    (hb21 : ∀ i : Fin a, b21 i = (∑ k : Fin bb, W2 i k * b1 k) + b2 i)
    (I0 : Finset (Finset (Fin cc))) (J : Finset (Finset (Fin bb)))
    (gamma2 gamma1 : ℝ)
    (h1 : ∀ J' ∈ I0, ∃ Jb ∈ J, Jb ∈ admissibleIdx W1 b1 ∧
      {k : Fin bb | ∃ j ∈ J', W1 k j ≠ 0} ⊆ (Jb : Set (Fin bb)))
    (h2 : ssnpNorm (admissibleIdx W2 b2) J W2 ≤ gamma2)
    (h3 : ssnpNorm (admissibleIdx W1 b1) I0 W1 ≤ gamma1),
    ssnpNorm (admissibleIdx W21 b21) I0 W21 ≤ gamma2 * gamma1 := by
  /- @proof-region region.target-node.session.83d374717436f14b begin -/
  intro a bb cc W2 b2 W1 b1 W21 b21 hW21 hb21 I0 J gamma2 gamma1 hcover hbound2 hbound1
  classical
  have hbnd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := by
    intro ι κ _ _ A x hx
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    calc (∑ j, A i j * x j) ^ 2
        ≤ (∑ j, (A i j) ^ 2) * (∑ j, (x j) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
      _ = ∑ j, (A i j) ^ 2 := by rw [hx, mul_one]
  have hfrob : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, (A i j) ^ 2) := by
    intro ι κ _ _ A
    apply Real.sSup_le
    · rintro c ⟨x, hx, rfl⟩
      exact hbnd A x hx
    · exact Real.sqrt_nonneg _
  have hbdd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ _ _ A
    exact ⟨Real.sqrt (∑ i, ∑ j, (A i j) ^ 2), fun c hc => by
      obtain ⟨x, hx, rfl⟩ := hc
      exact hbnd A x hx⟩
  have hop_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    apply Real.sSup_nonneg
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hunit : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro ι κ _ _ A x hx
    exact le_csSup (hbdd A) ⟨x, hx, rfl⟩
  have hscale : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (c : ℝ) (y : κ → ℝ),
      Real.sqrt (∑ i, (∑ j, A i j * (c * y j)) ^ 2)
        = |c| * Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2) := by
    intro ι κ _ _ A c y
    have h1 : ∀ i, (∑ j, A i j * (c * y j)) = c * ∑ j, A i j * y j := by
      intro i
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp only [h1]
    have h2 : (∑ i, (c * (∑ j, A i j * y j)) ^ 2)
        = c ^ 2 * ∑ i, (∑ j, A i j * y j) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h2, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ c ^ 2), Real.sqrt_sq_eq_abs]
  have hop_bound : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (y : κ → ℝ),
      Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2)
        ≤ opNormSpectral A * Real.sqrt (∑ j, y j ^ 2) := by
    intro ι κ _ _ A y
    by_cases hT : (∑ j, y j ^ 2) = 0
    · have hy0 : y = 0 := by
        funext j
        have hall : ∀ j, y j ^ 2 = 0 := fun j =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j))).mp hT j (Finset.mem_univ j)
        exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp (hall j)
      rw [hy0]
      simp
    · have hTpos : 0 < ∑ j, y j ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg (y j))) (Ne.symm hT)
      set s : ℝ := Real.sqrt (∑ j, y j ^ 2) with hsdef
      have hspos : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hTpos
      have hs2 : s ^ 2 = ∑ j, y j ^ 2 := by
        rw [hsdef]; exact Real.sq_sqrt (le_of_lt hTpos)
      set x : κ → ℝ := fun j => y j / s with hxdef
      have hxunit : ∑ j, x j ^ 2 = 1 := by
        have key : ∑ j, x j ^ 2 = (∑ j, y j ^ 2) / s ^ 2 := by
          simp only [hxdef, div_pow]
          rw [Finset.sum_div]
        rw [key, ← hs2]
        exact div_self (ne_of_gt (pow_pos hspos 2))
      have hyx : ∀ j, y j = s * x j := by
        intro j
        simp only [hxdef]
        rw [mul_comm]
        exact (div_mul_cancel₀ (y j) (ne_of_gt hspos)).symm
      have hAy : Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2)
          = s * Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) := by
        have hsum : (∑ i, (∑ j, A i j * y j) ^ 2)
            = (∑ i, (∑ j, A i j * (s * x j)) ^ 2) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [show (∑ j, A i j * y j) = ∑ j, A i j * (s * x j) from by
            apply Finset.sum_congr rfl
            intro j _
            rw [hyx j]]
        rw [hsum, hscale A s x, abs_of_pos hspos]
      rw [hAy]
      have hxle : Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := hunit A x hxunit
      calc s * Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)
          ≤ s * opNormSpectral A := mul_le_mul_of_nonneg_left hxle (le_of_lt hspos)
        _ = opNormSpectral A * s := by ring
        _ = opNormSpectral A * Real.sqrt (∑ j, y j ^ 2) := by rw [hsdef]
  have hsum_le : ∀ {n : ℕ} (I : Finset (Fin n)) (f : Fin n → ℝ), (∀ i, 0 ≤ f i) →
      (∑ i : ↥I, f (i : Fin n)) ≤ ∑ i : Fin n, f i := by
    intro n I f hf
    rw [Finset.univ_eq_attach I, Finset.sum_attach I f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun x _ _ => hf x)
  have hsub_le : ∀ {nrows ncols : ℕ} (I : Finset (Fin nrows)) (Jc : Finset (Fin ncols))
      (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      (∑ i : ↥I, ∑ j : ↥Jc, (W (i : Fin nrows) (j : Fin ncols)) ^ 2)
        ≤ ∑ i : Fin nrows, ∑ j : Fin ncols, (W i j) ^ 2 := by
    intro nrows ncols I Jc W
    calc (∑ i : ↥I, ∑ j : ↥Jc, (W (i : Fin nrows) (j : Fin ncols)) ^ 2)
        ≤ ∑ i : ↥I, ∑ j : Fin ncols, (W (i : Fin nrows) (j : Fin ncols)) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          exact hsum_le Jc (fun j => (W (i : Fin nrows) j) ^ 2) (fun j => sq_nonneg _)
      _ ≤ ∑ i : Fin nrows, ∑ j : Fin ncols, (W i j) ^ 2 := by
          apply hsum_le I (fun i => ∑ j : Fin ncols, (W i j) ^ 2)
          intro i
          exact Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hbdd_ssnp : ∀ {nrows ncols : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      BddAbove {c : ℝ | ∃ I ∈ Irows, ∃ Jc ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥Jc => (j : Fin ncols)))} := by
    intro nrows ncols Irows Jcols W
    refine ⟨Real.sqrt (∑ i : Fin nrows, ∑ j : Fin ncols, (W i j) ^ 2), ?_⟩
    rintro c ⟨I, hI, Jc, hJc, rfl⟩
    refine le_trans (hfrob _) (Real.sqrt_le_sqrt ?_)
    exact hsub_le I Jc W
  have hsnp_nonneg : ∀ {nrows ncols : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      0 ≤ ssnpNorm Irows Jcols W := by
    intro nrows ncols Irows Jcols W
    apply Real.sSup_nonneg
    rintro c ⟨I, hI, Jc, hJc, rfl⟩
    exact hop_nonneg _
  have hsub : ∀ {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]
      (A : Matrix ι μ ℝ) (B : Matrix μ κ ℝ),
      opNormSpectral (A * B) ≤ opNormSpectral A * opNormSpectral B := by
    intro ι μ κ _ _ _ A B
    apply Real.sSup_le
    · rintro c ⟨x, hx, rfl⟩
      have hrow : ∀ i, (∑ j, (A * B) i j * x j) = ∑ l, A i l * (∑ j, B l j * x j) := by
        intro i
        have step1 : (∑ j, (A * B) i j * x j) = ∑ j, ∑ l, A i l * (B l j * x j) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Matrix.mul_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro l _
          ring
        rw [step1, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
      rw [show (∑ i, (∑ j, (A * B) i j * x j) ^ 2)
          = (∑ i, (∑ l, A i l * (∑ j, B l j * x j)) ^ 2) from by
        apply Finset.sum_congr rfl
        intro i _
        rw [hrow i]]
      refine le_trans (hop_bound A (fun l => ∑ j, B l j * x j)) ?_
      exact mul_le_mul_of_nonneg_left (hunit B x hx) (hop_nonneg A)
    · exact mul_nonneg (hop_nonneg A) (hop_nonneg B)
  have mem_adm : ∀ {nrows ncols : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) (I : Finset (Fin nrows)),
      I ∈ admissibleIdx W b ↔ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j) := by
    intro nrows ncols W b I
    simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨fun x _ => Finset.mem_univ x, h⟩⟩
  have htransfer : ∀ I ∈ admissibleIdx W21 b21, I ∈ admissibleIdx W2 b2 := by
    intro I hI
    rw [mem_adm] at hI
    rw [mem_adm]
    intro i hi j hj hij hcon
    have hW2 : W2 i = -W2 j := congrArg Prod.fst hcon
    have hb2 : b2 i = -b2 j := congrArg Prod.snd hcon
    have hW : W21 i = -W21 j := by
      funext l
      rw [Pi.neg_apply, hW21 i l, hW21 j l]
      simp only [hW2, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hb : b21 i = -b21 j := by
      rw [hb21 i, hb21 j]
      simp only [hW2, hb2, Pi.neg_apply, neg_mul]
      rw [Finset.sum_neg_distrib]
      ring
    exact hI i hi j hj hij (by rw [hW, hb]; simp)
  apply Real.sSup_le
  · rintro c ⟨I, hIadm, J', hJ'0, rfl⟩
    obtain ⟨Jb, hJbJ, hJbadm, hJbsub⟩ := hcover J' hJ'0
    have hIadm2 : I ∈ admissibleIdx W2 b2 := htransfer I hIadm
    have hid : W21.submatrix (fun i : ↥I => (i : Fin a)) (fun j : ↥J' => (j : Fin cc))
        = W2.submatrix (fun i : ↥I => (i : Fin a)) (fun k : ↥Jb => (k : Fin bb))
          * W1.submatrix (fun k : ↥Jb => (k : Fin bb)) (fun j : ↥J' => (j : Fin cc)) := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply]
      rw [hW21 (i : Fin a) (j : Fin cc)]
      have hzero : ∀ k : Fin bb, k ∉ Jb → W1 k (j : Fin cc) = 0 := by
        intro k hk
        by_contra hne
        exact hk (hJbsub ⟨(j : Fin cc), j.2, hne⟩)
      have hsplit : (∑ k : Fin bb, W2 (i : Fin a) k * W1 k (j : Fin cc))
          = ∑ k ∈ Jb, W2 (i : Fin a) k * W1 k (j : Fin cc) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ Jb : Jb ⊆ Finset.univ)
        intro k _ hk
        rw [hzero k hk, mul_zero]
      rw [hsplit]
      rw [show (∑ k : ↥Jb, W2 (i : Fin a) ↑k * W1 ↑k (j : Fin cc))
          = ∑ k ∈ Jb, W2 (i : Fin a) k * W1 k (j : Fin cc) from by
        rw [Finset.univ_eq_attach Jb]
        exact Finset.sum_attach Jb (fun k => W2 (i : Fin a) k * W1 k (j : Fin cc))]
    rw [hid]
    have hle2 : opNormSpectral (W2.submatrix (fun i : ↥I => (i : Fin a))
        (fun k : ↥Jb => (k : Fin bb))) ≤ gamma2 :=
      le_trans (le_csSup (hbdd_ssnp (admissibleIdx W2 b2) J W2)
        ⟨I, hIadm2, Jb, hJbJ, rfl⟩) hbound2
    have hle1 : opNormSpectral (W1.submatrix (fun k : ↥Jb => (k : Fin bb))
        (fun j : ↥J' => (j : Fin cc))) ≤ gamma1 :=
      le_trans (le_csSup (hbdd_ssnp (admissibleIdx W1 b1) I0 W1)
        ⟨Jb, hJbadm, J', hJ'0, rfl⟩) hbound1
    exact le_trans (hsub _ _)
      (mul_le_mul hle2 hle1 (hop_nonneg _)
        (le_trans (hsnp_nonneg (admissibleIdx W2 b2) J W2) hbound2))
  · exact mul_nonneg (le_trans (hsnp_nonneg (admissibleIdx W2 b2) J W2) hbound2)
      (le_trans (hsnp_nonneg (admissibleIdx W1 b1) I0 W1) hbound1)
  /- @proof-region region.target-node.session.83d374717436f14b end -/

end Statlib.Imported

