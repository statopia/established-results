import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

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
theorem statopia_math_node_2800177813_2d5ba7f3 : ∀ (m m' P c n : ℕ) (W : Matrix (Fin m') (Fin m) ℝ) (b : Fin m' → ℝ) (β : ℝ)
    (hβ : 0 < β) (hm' : 0 < m') (hc : c ≤ 1) (hmP : m * P + c ≤ n)
    (L : Matrix (Fin (P * m' + c)) (Fin n) ℝ) (bL : Fin (P * m' + c) → ℝ)
    (h1 : ∀ (p : Fin P) (i : Fin m') (r : Fin (P * m' + c)),
      (r : ℕ) = (p : ℕ) * m' + (i : ℕ) →
        ∀ (i' : Fin m) (j : Fin n), (j : ℕ) = (p : ℕ) * m + (i' : ℕ) →
          L r j = β * W i i')
    (h2 : ∀ (p : Fin P) (i : Fin m') (r : Fin (P * m' + c)),
      (r : ℕ) = (p : ℕ) * m' + (i : ℕ) →
        ∀ (j : Fin n), ¬ ((j : ℕ) < m * P ∧ (j : ℕ) / m = (p : ℕ)) → L r j = 0)
    (h3 : ∀ (p : Fin P) (i : Fin m') (r : Fin (P * m' + c)),
      (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → bL r = β * b i)
    (h4 : ∀ (r : Fin (P * m' + c)), (r : ℕ) = P * m' →
      ∀ (j : Fin n), (j : ℕ) = m * P → L r j = 1)
    (h5 : ∀ (r : Fin (P * m' + c)), (r : ℕ) = P * m' →
      bL r = 0 ∧ ∀ (j : Fin n), (j : ℕ) ≠ m * P → L r j = 0)
    (h6 : ∀ I ∈ admissibleIdx L bL, ∀ p : Fin P,
      (Finset.univ.filter (fun i : Fin m' => ∃ r : Fin (P * m' + c),
        (r : ℕ) = (p : ℕ) * m' + (i : ℕ) ∧ r ∈ I)) ∈ admissibleIdx W b)
    (Irows : Finset (Finset (Fin n))) (J0 : Finset (Finset (Fin m)))
    (hJ : ∀ J ∈ Irows, ∀ p : Fin P,
      (Finset.univ.filter (fun i : Fin m => ∃ j : Fin n,
        (j : ℕ) = (p : ℕ) * m + (i : ℕ) ∧ j ∈ J)) ∈ J0),
    ssnpNorm (admissibleIdx L bL) Irows L ≤
      max 1 (β * ssnpNorm (admissibleIdx W b) J0 W) := by
  /- @proof-region region.target-node.session.76c2f63fb18f0ed3 begin -/
  intro m m' P c n W b β hβ hm' hc hmP L bL h1 h2 h3 h4 h5 h6 Irows J0 hJ
  classical
  have hsq_le : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 → (∑ i, (∑ j, A i j * x j) ^ 2) ≤ ∑ i, ∑ j, A i j ^ 2 := by
    intro ι κ _ _ A x hx
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun j => A i j) x
    simpa [hx] using h
  have hFrob : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A
    have hbdd : BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
      refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
      rintro c ⟨x, hx, rfl⟩
      exact Real.sqrt_le_sqrt (hsq_le A x hx)
    rw [opNormSpectral]
    refine Real.sSup_le (fun c hc => ?_) ?_
    · obtain ⟨x, hx, rfl⟩ := hc
      exact Real.sqrt_le_sqrt (hsq_le A x hx)
    · first | exact hbdd | exact Real.sqrt_nonneg _
  have hOnn : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ), 0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    set S : Set ℝ := {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} with hS
    have hSval : opNormSpectral A = sSup S := rfl
    have hbdd : BddAbove S := by
      refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
      rintro c ⟨x, hx, rfl⟩
      exact Real.sqrt_le_sqrt (hsq_le A x hx)
    rcases S.eq_empty_or_nonempty with h | hne
    · rw [hSval, h]; simp
    · obtain ⟨c, hc⟩ := hne
      have hc0 : 0 ≤ c := by
        obtain ⟨x, -, rfl⟩ := hc
        exact Real.sqrt_nonneg _
      exact le_trans hc0 (le_csSup hbdd hc)
  have hQuad : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A ^ 2 * (∑ j, x j ^ 2) := by
    intro ι κ _ _ A x
    have hmem : ∀ (y : κ → ℝ), (∑ j, y j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2) ≤ opNormSpectral A := by
      intro y hy
      have hbdd : BddAbove {c : ℝ | ∃ z : κ → ℝ, (∑ j, z j ^ 2) = 1 ∧
          c = Real.sqrt (∑ i, (∑ j, A i j * z j) ^ 2)} := by
        refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
        rintro c ⟨z, hz, rfl⟩
        exact Real.sqrt_le_sqrt (hsq_le A z hz)
      rw [opNormSpectral]
      exact le_csSup hbdd ⟨y, hy, rfl⟩
    have hunit : ∀ (y : κ → ℝ), (∑ j, y j ^ 2) = 1 →
        (∑ i, (∑ j, A i j * y j) ^ 2) ≤ opNormSpectral A ^ 2 := by
      intro y hy
      have h0 : 0 ≤ ∑ i, (∑ j, A i j * y j) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
      have h1 : Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2) ≤ opNormSpectral A := hmem y hy
      have h3 : Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2) ^ 2 = ∑ i, (∑ j, A i j * y j) ^ 2 :=
        Real.sq_sqrt h0
      nlinarith [h1, h3, Real.sqrt_nonneg (∑ i, (∑ j, A i j * y j) ^ 2), hOnn A]
    by_cases hs : (∑ j, x j ^ 2) = 0
    · have hx0 : ∀ j, x j = 0 := by
        intro j
        have hle : x j ^ 2 ≤ ∑ j, x j ^ 2 :=
          Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ j)
        rw [hs] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      simp [hx0, hs]
    · have hs0 : 0 < ∑ j, x j ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun i _ => sq_nonneg (x i))) (Ne.symm hs)
      set t : ℝ := Real.sqrt (∑ j, x j ^ 2) with ht
      have ht2 : t ^ 2 = ∑ j, x j ^ 2 := by rw [ht]; exact Real.sq_sqrt hs0.le
      have ht0 : 0 < t := by rw [ht]; exact Real.sqrt_pos.mpr hs0
      have htne : t ≠ 0 := ne_of_gt ht0
      have hmul : ∀ j, t * (x j / t) = x j := by
        intro j
        field_simp <;> ring
      have hv : (∑ j, (x j / t) ^ 2) = 1 := by
        have h1 : (∑ j, (x j / t) ^ 2) = (∑ j, x j ^ 2) / t ^ 2 := by
          simp only [div_pow]
          rw [Finset.sum_div]
        rw [h1, ht2]
        exact div_self (ne_of_gt hs0)
      have hscale : ∀ i, (∑ j, A i j * x j) = t * (∑ j, A i j * (x j / t)) := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        field_simp <;> ring
      have hSv : (∑ i, (∑ j, A i j * x j) ^ 2)
          = t ^ 2 * (∑ i, (∑ j, A i j * (x j / t)) ^ 2) := by
        simp only [hscale, mul_pow, ← Finset.mul_sum]
      have hstep : (∑ i, (∑ j, A i j * (x j / t)) ^ 2) ≤ opNormSpectral A ^ 2 :=
        hunit (fun j => x j / t) hv
      have hfin : t ^ 2 * (∑ i, (∑ j, A i j * (x j / t)) ^ 2) ≤ t ^ 2 * opNormSpectral A ^ 2 :=
        mul_le_mul_of_nonneg_left hstep (sq_nonneg t)
      rw [← hSv, ht2] at hfin
      nlinarith [hfin]
  have hsub_sum : ∀ {n₁ n₂ : ℕ} (I : Finset (Fin n₁)) (J : Finset (Fin n₂))
      (A : Matrix (Fin n₁) (Fin n₂) ℝ),
      (∑ i : ↥I, ∑ j : ↥J, A (i : Fin n₁) (j : Fin n₂) ^ 2) ≤ ∑ i, ∑ j, A i j ^ 2 := by
    intro n₁ n₂ I J A
    have h1 : ∀ i : Fin n₁, (∑ j : ↥J, A i (j : Fin n₂) ^ 2) = ∑ j ∈ J, A i j ^ 2 := by
      intro i
      rw [Finset.univ_eq_attach (s := J)]
      exact Finset.sum_attach J (fun j : Fin n₂ => A i j ^ 2)
    have h2 : (∑ i : ↥I, ∑ j : ↥J, A (i : Fin n₁) (j : Fin n₂) ^ 2)
        = ∑ i ∈ I, ∑ j ∈ J, A i j ^ 2 := by
      calc (∑ i : ↥I, ∑ j : ↥J, A (i : Fin n₁) (j : Fin n₂) ^ 2)
          = ∑ i : ↥I, ∑ j ∈ J, A (i : Fin n₁) j ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            exact h1 i
        _ = ∑ i ∈ I, ∑ j ∈ J, A i j ^ 2 := by
            rw [Finset.univ_eq_attach (s := I)]
            exact Finset.sum_attach I (fun i : Fin n₁ => ∑ j ∈ J, A i j ^ 2)
    rw [h2]
    calc ∑ i ∈ I, ∑ j ∈ J, A i j ^ 2
        ≤ ∑ i ∈ I, ∑ j, A i j ^ 2 :=
          Finset.sum_le_sum (fun i _ =>
            Finset.sum_le_univ_sum_of_nonneg (s := J) (f := fun j => A i j ^ 2) (fun j => sq_nonneg _))
      _ ≤ ∑ i, ∑ j, A i j ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (s := I) (f := fun i => ∑ j, A i j ^ 2)
            (fun i => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have hBdd : ∀ {n₁ n₂ : ℕ} (Irows : Finset (Finset (Fin n₁)))
      (Jcols : Finset (Finset (Fin n₂))) (A : Matrix (Fin n₁) (Fin n₂) ℝ),
      BddAbove {x : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        x = opNormSpectral (A.submatrix (fun i : ↥I => (i : Fin n₁)) (fun j : ↥J => (j : Fin n₂)))} := by
    intro n₁ n₂ Irows Jcols A
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro x ⟨I, -, J, -, rfl⟩
    exact le_trans (hFrob _) (Real.sqrt_le_sqrt (hsub_sum I J A))
  set M : ℝ := ssnpNorm (admissibleIdx W b) J0 W with hM
  set SW : Set ℝ := {x : ℝ | ∃ I ∈ admissibleIdx W b, ∃ J ∈ J0,
      x = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m')) (fun j : ↥J => (j : Fin m)))} with hSW
  have hMval : M = sSup SW := by rw [hM]; rfl
  have hWmem : ∀ I ∈ admissibleIdx W b, ∀ J ∈ J0,
      opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m')) (fun j : ↥J => (j : Fin m))) ≤ M := by
    intro I hI J hJ
    rw [hMval]
    exact le_csSup (hBdd (admissibleIdx W b) J0 W) ⟨I, hI, J, hJ, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hMval]
    rcases Set.eq_empty_or_nonempty SW with h | hne
    · rw [h]; simp
    · obtain ⟨x, hx⟩ := hne
      have hx0 : 0 ≤ x := by
        obtain ⟨I, -, J, -, rfl⟩ := hx
        exact hOnn _
      exact le_trans hx0 (le_csSup (hBdd (admissibleIdx W b) J0 W) hx)
  set C : ℝ := max 1 (β * M) with hC
  have hC1 : 1 ≤ C := by rw [hC]; exact le_max_left _ _
  have hC0 : 0 ≤ C := le_trans zero_le_one hC1
  have hCM : β * M ≤ C := by rw [hC]; exact le_max_right _ _
  rw [ssnpNorm]
  refine Real.sSup_le (fun x hx => ?_) ?_
  · obtain ⟨I, hI, J, hJm, rfl⟩ := hx
    set LIJ : Matrix ↥I ↥J ℝ :=
      L.submatrix (fun i : ↥I => (i : Fin (P * m' + c))) (fun j : ↥J => (j : Fin n)) with hLIJ
    have hunit : ∀ (y : ↥J → ℝ), (∑ j, y j ^ 2) = 1 →
        (∑ i : ↥I, (∑ j : ↥J, LIJ i j * y j) ^ 2) ≤ C ^ 2 := by
      intro y hy
      set Y : Fin n → ℝ := fun j => if h : j ∈ J then y ⟨j, h⟩ else 0 with hYdef
      have hYval : ∀ (j : ↥J), Y (j : Fin n) = y j := by
        intro j
        simp only [hYdef, dif_pos j.2]
      have hLval : ∀ (i : ↥I) (j : ↥J),
          LIJ i j = L (i : Fin (P * m' + c)) (j : Fin n) := by
        intro i j
        rw [hLIJ, Matrix.submatrix_apply]
      have hYsum : ∑ j ∈ J, Y j ^ 2 = 1 := by
        have hstep : ∑ j : ↥J, Y (j : Fin n) ^ 2 = ∑ j : ↥J, y j ^ 2 := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hYval j]
        have hleft : ∑ j ∈ J, Y j ^ 2 = ∑ j : ↥J, Y (j : Fin n) ^ 2 := by
          rw [Finset.univ_eq_attach (s := J)]
          exact (Finset.sum_attach J (fun j : Fin n => Y j ^ 2)).symm
        rw [hleft, hstep, hy]
      have hinner : ∀ r : ↥I,
          (∑ j : ↥J, LIJ r j * y j) = ∑ j ∈ J, L (r : Fin (P * m' + c)) j * Y j := by
        intro r
        have s1 : (∑ j : ↥J, LIJ r j * y j)
            = ∑ j : ↥J, L (r : Fin (P * m' + c)) (j : Fin n) * Y (j : Fin n) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hLval r j, hYval j]
        rw [s1, Finset.univ_eq_attach (s := J)]
        exact Finset.sum_attach J (fun j : Fin n => L (r : Fin (P * m' + c)) j * Y j)
      have hroweq : (∑ r : ↥I, (∑ j : ↥J, LIJ r j * y j) ^ 2)
          = ∑ r ∈ I, (∑ j ∈ J, L r j * Y j) ^ 2 := by
        have s1 : (∑ r : ↥I, (∑ j : ↥J, LIJ r j * y j) ^ 2)
            = ∑ r : ↥I, (∑ j ∈ J, L (r : Fin (P * m' + c)) j * Y j) ^ 2 := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [hinner r]
        rw [s1, Finset.univ_eq_attach (s := I)]
        exact Finset.sum_attach I (fun r : Fin (P * m' + c) => (∑ j ∈ J, L r j * Y j) ^ 2)
      rw [hroweq]
      have hrowsplit : ∑ r ∈ I, (∑ j ∈ J, L r j * Y j) ^ 2
          = ∑ r ∈ I.filter (fun r : Fin (P * m' + c) => (r : ℕ) < P * m'),
              (∑ j ∈ J, L r j * Y j) ^ 2
            + ∑ r ∈ I.filter (fun r : Fin (P * m' + c) => ¬ (r : ℕ) < P * m'),
              (∑ j ∈ J, L r j * Y j) ^ 2 := by
        refine (Finset.sum_filter_add_sum_filter_not I
          (fun r : Fin (P * m' + c) => (r : ℕ) < P * m')
          (fun r => (∑ j ∈ J, L r j * Y j) ^ 2)).symm
      rw [hrowsplit]
      have hPm : P * m ≤ m * P + c := by
        rw [Nat.mul_comm P m]
        exact Nat.le_add_right _ c
      have hblklt : ∀ (p : Fin P) (i : Fin m), (p : ℕ) * m + (i : ℕ) < n := by
        intro p i
        have hp : (p : ℕ) + 1 ≤ P := Nat.succ_le_of_lt p.isLt
        have hi : (i : ℕ) < m := i.isLt
        have h2a : ((p : ℕ) + 1) * m ≤ P * m := Nat.mul_le_mul_right m hp
        exact lt_of_lt_of_le
          (show (p : ℕ) * m + (i : ℕ) < ((p : ℕ) + 1) * m from by
            calc (p : ℕ) * m + (i : ℕ) < (p : ℕ) * m + m := Nat.add_lt_add_left hi _
              _ = ((p : ℕ) + 1) * m := (Nat.succ_mul (p : ℕ) m).symm)
          (le_trans h2a (le_trans hPm hmP))
      let blk : Fin P → Fin m → Fin n := fun p i => ⟨(p : ℕ) * m + (i : ℕ), hblklt p i⟩
      let Jp : Fin P → Finset (Fin m) := fun p => Finset.univ.filter (fun i => blk p i ∈ J)
      let Jpt : Finset (Fin n) := J.filter (fun j => (j : ℕ) = m * P)
      have hSn : 0 ≤ ∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0) := by
        refine Finset.sum_nonneg (fun j _ => ?_)
        by_cases hq : (j : ℕ) < m * P
        · rw [if_pos hq]; exact sq_nonneg _
        · rw [if_neg hq]
      have hTn : 0 ≤ ∑ j ∈ Jpt, Y j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hblockcol : ∀ (p : Fin P) (i : Fin m') (r : Fin (P * m' + c)),
          (r : ℕ) = (p : ℕ) * m' + (i : ℕ) →
          (∑ j ∈ J, L r j * Y j) = β * ∑ i' ∈ Jp p, W i i' * Y (blk p i') := by
        intro p i r hr
        have hval : ∀ i' : Fin m, L r (blk p i') = β * W i i' := by
          intro i'
          exact h1 p i r hr i' (blk p i') rfl
        have hzero : ∀ j ∈ J, ¬ (∃ i' ∈ Jp p, blk p i' = j) → L r j = 0 := by
          intro j hj hno
          refine h2 p i r hr j ?_
          rintro ⟨hjlt, hjdiv⟩
          have hmpos : 0 < m := by
            rcases Nat.eq_zero_or_pos m with hm0 | hpos
            · rw [hm0, Nat.zero_mul] at hjlt
              exact absurd hjlt (Nat.not_lt_zero _)
            · exact hpos
          set i' : Fin m := ⟨(j : ℕ) % m, Nat.mod_lt _ hmpos⟩ with hi'def
          have hbj : blk p i' = j := by
            apply Fin.ext
            have hdm : (p : ℕ) * m + (j : ℕ) % m = (j : ℕ) := by
              have h := Nat.div_add_mod (j : ℕ) m
              rw [hjdiv] at h
              simpa [Nat.mul_comm (p : ℕ) m] using h
            exact hdm
          refine hno ⟨i', ?_, hbj⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hbj]
          exact hj
        have hsub : (Jp p).image (blk p) ⊆ J := by
          intro j hj
          obtain ⟨i', hi', rfl⟩ := Finset.mem_image.mp hj
          exact (Finset.mem_filter.mp hi').2
        have hstep1 : (∑ j ∈ J, L r j * Y j)
            = ∑ j ∈ (Jp p).image (blk p), L r j * Y j := by
          refine (Finset.sum_subset hsub ?_).symm
          intro j hj hjn
          rw [hzero j hj (fun hex => hjn (Finset.mem_image.mpr hex)), zero_mul]
        have hstep2 : (∑ j ∈ (Jp p).image (blk p), L r j * Y j)
            = ∑ i' ∈ Jp p, L r (blk p i') * Y (blk p i') := by
          refine Finset.sum_image ?_
          intro x _ y _ hxy
          have hv : ((blk p x : Fin n) : ℕ) = ((blk p y : Fin n) : ℕ) :=
            congrArg (fun z : Fin n => (z : ℕ)) hxy
          exact Fin.ext (Nat.add_left_cancel hv)
        have hstep3 : (∑ i' ∈ Jp p, L r (blk p i') * Y (blk p i'))
            = β * ∑ i' ∈ Jp p, W i i' * Y (blk p i') := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i' _ => ?_)
          rw [hval i']
          ring
        calc (∑ j ∈ J, L r j * Y j)
            = ∑ j ∈ (Jp p).image (blk p), L r j * Y j := hstep1
          _ = ∑ i' ∈ Jp p, L r (blk p i') * Y (blk p i') := hstep2
          _ = β * ∑ i' ∈ Jp p, W i i' * Y (blk p i') := hstep3
      have hrowlt : ∀ (p : Fin P) (i : Fin m'), (p : ℕ) * m' + (i : ℕ) < P * m' + c := by
        intro p i
        have hp : (p : ℕ) + 1 ≤ P := Nat.succ_le_of_lt p.isLt
        have hi : (i : ℕ) < m' := i.isLt
        exact lt_of_lt_of_le
          (show (p : ℕ) * m' + (i : ℕ) < P * m' from by
            calc (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' := Nat.add_lt_add_left hi _
              _ = ((p : ℕ) + 1) * m' := (Nat.succ_mul (p : ℕ) m').symm
              _ ≤ P * m' := Nat.mul_le_mul_right m' hp)
          (Nat.le_add_right (P * m') c)
      have hJp_mem : ∀ p : Fin P, Jp p ∈ J0 := by
        intro p
        have key := hJ J hJm p
        have hfun : (Finset.univ.filter (fun i : Fin m => ∃ j : Fin n,
            (j : ℕ) = (p : ℕ) * m + (i : ℕ) ∧ j ∈ J))
            = (Finset.univ.filter (fun i : Fin m => blk p i ∈ J)) := by
          refine Finset.filter_congr ?_
          intro i _
          constructor
          · rintro ⟨j, hjv, hjJ⟩
            have hjb : j = blk p i := Fin.ext hjv
            rw [hjb] at hjJ
            exact hjJ
          · intro hi
            exact ⟨blk p i, rfl, hi⟩
        rw [hfun] at key
        exact key
      have hIp_mem : ∀ p : Fin P,
          (Finset.univ.filter (fun i : Fin m' =>
            (⟨(p : ℕ) * m' + (i : ℕ), hrowlt p i⟩ : Fin (P * m' + c)) ∈ I))
            ∈ admissibleIdx W b := by
        intro p
        have key := h6 I hI p
        have hfun : (Finset.univ.filter (fun i : Fin m' => ∃ r : Fin (P * m' + c),
            (r : ℕ) = (p : ℕ) * m' + (i : ℕ) ∧ r ∈ I))
            = (Finset.univ.filter (fun i : Fin m' =>
              (⟨(p : ℕ) * m' + (i : ℕ), hrowlt p i⟩ : Fin (P * m' + c)) ∈ I)) := by
          refine Finset.filter_congr ?_
          intro i _
          constructor
          · rintro ⟨r, hrv, hrI⟩
            have hrb : r = ⟨(p : ℕ) * m' + (i : ℕ), hrowlt p i⟩ := Fin.ext hrv
            rw [hrb] at hrI
            exact hrI
          · intro hi
            exact ⟨⟨(p : ℕ) * m' + (i : ℕ), hrowlt p i⟩, rfl, hi⟩
        rw [hfun] at key
        exact key
      have hblockquad : ∀ p : Fin P,
          (∑ i ∈ Finset.univ.filter (fun i : Fin m' =>
              (⟨(p : ℕ) * m' + (i : ℕ), hrowlt p i⟩ : Fin (P * m' + c)) ∈ I),
              (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2)
            ≤ M ^ 2 * (∑ i' ∈ Jp p, Y (blk p i') ^ 2) := by
        intro p
        set Ip : Finset (Fin m') := Finset.univ.filter (fun i : Fin m' =>
            (⟨(p : ℕ) * m' + (i : ℕ), hrowlt p i⟩ : Fin (P * m' + c)) ∈ I) with hIpdef
        have hrc : (∑ j : ↥(Jp p), Y (blk p (j : Fin m)) ^ 2) = ∑ i' ∈ Jp p, Y (blk p i') ^ 2 := by
          rw [Finset.univ_eq_attach (s := Jp p)]
          exact Finset.sum_attach (Jp p) (fun j : Fin m => Y (blk p j) ^ 2)
        have hcol : ∀ i : Fin m',
            (∑ i' ∈ Jp p, W i i' * Y (blk p i'))
              = ∑ j : ↥(Jp p), W i (j : Fin m) * Y (blk p (j : Fin m)) := by
          intro i
          rw [Finset.univ_eq_attach (s := Jp p)]
          exact (Finset.sum_attach (Jp p) (fun j : Fin m => W i j * Y (blk p j))).symm
        have hlc1 : (∑ i ∈ Ip, (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2)
            = ∑ i : ↥Ip, (∑ i' ∈ Jp p, W (i : Fin m') i' * Y (blk p i')) ^ 2 := by
          rw [Finset.univ_eq_attach (s := Ip)]
          exact (Finset.sum_attach Ip
            (fun i : Fin m' => (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2)).symm
        have hlc2 : (∑ i : ↥Ip, (∑ i' ∈ Jp p, W (i : Fin m') i' * Y (blk p i')) ^ 2)
            = ∑ i : ↥Ip,
              (∑ j : ↥(Jp p), W (i : Fin m') (j : Fin m) * Y (blk p (j : Fin m))) ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hcol (i : Fin m')]
        have hA := hQuad (W.submatrix (fun i : ↥Ip => (i : Fin m')) (fun j : ↥(Jp p) => (j : Fin m)))
          (fun j : ↥(Jp p) => Y (blk p (j : Fin m)))
        simp only [Matrix.submatrix_apply] at hA
        have hMle : opNormSpectral
            (W.submatrix (fun i : ↥Ip => (i : Fin m')) (fun j : ↥(Jp p) => (j : Fin m))) ≤ M :=
          hWmem Ip (hIp_mem p) (Jp p) (hJp_mem p)
        have hsqM : opNormSpectral
            (W.submatrix (fun i : ↥Ip => (i : Fin m')) (fun j : ↥(Jp p) => (j : Fin m))) ^ 2 ≤ M ^ 2 := by
          have h1 : 0 ≤ opNormSpectral
              (W.submatrix (fun i : ↥Ip => (i : Fin m')) (fun j : ↥(Jp p) => (j : Fin m))) := hOnn _
          nlinarith [hMle, hM0, h1, sq_nonneg M]
        have hRn : 0 ≤ ∑ j : ↥(Jp p), Y (blk p (j : Fin m)) ^ 2 :=
          Finset.sum_nonneg (fun j _ => sq_nonneg _)
        have hfin : (∑ i : ↥Ip,
              (∑ j : ↥(Jp p), W (i : Fin m') (j : Fin m) * Y (blk p (j : Fin m))) ^ 2)
            ≤ M ^ 2 * (∑ j : ↥(Jp p), Y (blk p (j : Fin m)) ^ 2) := by
          have h2 : opNormSpectral
              (W.submatrix (fun i : ↥Ip => (i : Fin m')) (fun j : ↥(Jp p) => (j : Fin m))) ^ 2
              * (∑ j : ↥(Jp p), Y (blk p (j : Fin m)) ^ 2)
              ≤ M ^ 2 * (∑ j : ↥(Jp p), Y (blk p (j : Fin m)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsqM hRn
          linarith [hA, h2]
        rw [hlc1, hlc2, ← hrc]
        exact hfin
      have hcancel : ∀ (p p' : ℕ) (i i' : ℕ), i < m' → i' < m' →
          p * m' + i = p' * m' + i' → p = p' ∧ i = i' := by
        intro p p' i i' hi hi' heq
        have hi_eq : i = i' := by
          have e1 : (p * m' + i) % m' = i := by
            rw [Nat.mul_comm p m', Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
          have e2 : (p' * m' + i') % m' = i' := by
            rw [Nat.mul_comm p' m', Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
          rw [← e1, ← e2, heq]
        refine ⟨?_, hi_eq⟩
        have hpm : p * m' = p' * m' := by
          rw [hi_eq] at heq
          exact Nat.add_right_cancel heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h1 : (p + 1) * m' ≤ p' * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hlt)
          have h2 : (p + 1) * m' = p * m' + m' := Nat.succ_mul p m'
          rw [h2, ← hpm] at h1
          exact absurd (lt_of_lt_of_le (Nat.lt_add_of_pos_right hm') h1) (lt_irrefl _)
        · have h1 : (p' + 1) * m' ≤ p * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hlt)
          have h2 : (p' + 1) * m' = p' * m' + m' := Nat.succ_mul p' m'
          rw [h2, ← hpm] at h1
          exact absurd (lt_of_lt_of_le (Nat.lt_add_of_pos_right hm') h1) (lt_irrefl _)
      have hcancelm : ∀ (N : ℕ), 0 < N → ∀ (p p' i i' : ℕ), i < N → i' < N →
          p * N + i = p' * N + i' → p = p' ∧ i = i' := by
        intro N hN p p' i i' hi hi' heq
        have hi_eq : i = i' := by
          have e1 : (p * N + i) % N = i := by
            rw [Nat.mul_comm p N, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
          have e2 : (p' * N + i') % N = i' := by
            rw [Nat.mul_comm p' N, Nat.mul_add_mod, Nat.mod_eq_of_lt hi']
          rw [← e1, ← e2, heq]
        refine ⟨?_, hi_eq⟩
        have hpm : p * N = p' * N := by
          rw [hi_eq] at heq
          exact Nat.add_right_cancel heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h1 : (p + 1) * N ≤ p' * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hlt)
          have h2 : (p + 1) * N = p * N + N := Nat.succ_mul p N
          rw [h2, ← hpm] at h1
          exact absurd (lt_of_lt_of_le (Nat.lt_add_of_pos_right hN) h1) (lt_irrefl _)
        · have h1 : (p' + 1) * N ≤ p * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hlt)
          have h2 : (p' + 1) * N = p' * N + N := Nat.succ_mul p' N
          rw [h2, ← hpm] at h1
          exact absurd (lt_of_lt_of_le (Nat.lt_add_of_pos_right hN) h1) (lt_irrefl _)
      have hblkmP : ∀ (p : Fin P) (i : Fin m), (p : ℕ) * m + (i : ℕ) < m * P := by
        intro p i
        have hp : (p : ℕ) + 1 ≤ P := Nat.succ_le_of_lt p.isLt
        have hi : (i : ℕ) < m := i.isLt
        calc (p : ℕ) * m + (i : ℕ) < (p : ℕ) * m + m := Nat.add_lt_add_left hi _
          _ = ((p : ℕ) + 1) * m := (Nat.succ_mul (p : ℕ) m).symm
          _ ≤ P * m := Nat.mul_le_mul_right m hp
          _ = m * P := Nat.mul_comm P m
      let row : Fin P → Fin m' → Fin (P * m' + c) := fun p i => ⟨(p : ℕ) * m' + (i : ℕ), hrowlt p i⟩
      let Ip : Fin P → Finset (Fin m') := fun p => Finset.univ.filter (fun i => row p i ∈ I)
      have hfilt : ∀ p : Fin P, (∑ i ∈ Ip p, (∑ j ∈ J, L (row p i) j * Y j) ^ 2)
          = ∑ i : Fin m',
            (if row p i ∈ I then (∑ j ∈ J, L (row p i) j * Y j) ^ 2 else 0) := by
        intro p
        have h1 : (∑ i ∈ Ip p, (∑ j ∈ J, L (row p i) j * Y j) ^ 2)
            = ∑ i ∈ Ip p,
              (if row p i ∈ I then (∑ j ∈ J, L (row p i) j * Y j) ^ 2 else 0) := by
          refine Finset.sum_congr rfl (fun i hi => ?_)
          rw [if_pos (Finset.mem_filter.mp hi).2]
        rw [h1]
        refine Finset.sum_subset (fun i _ => Finset.mem_univ i) ?_
        intro i _ hi
        have hne : ¬ (row p i ∈ I) :=
          fun hc => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        rw [if_neg hne]
      have hpairsum : (∑ p : Fin P, ∑ i : Fin m',
            (if row p i ∈ I then (∑ j ∈ J, L (row p i) j * Y j) ^ 2 else 0))
          = ∑ x : Fin P × Fin m',
            (if row x.1 x.2 ∈ I then (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 else 0) :=
        (Fintype.sum_prod_type (f := fun x : Fin P × Fin m' =>
          (if row x.1 x.2 ∈ I then (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 else 0))).symm
      have hKf1 : (∑ x : Fin P × Fin m',
            (if row x.1 x.2 ∈ I then (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 else 0))
          = ∑ x ∈ Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I),
            (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 := by
        have h1 : (∑ x ∈ Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I),
              (if row x.1 x.2 ∈ I then (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 else 0))
            = ∑ x ∈ Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I),
              (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [if_pos (Finset.mem_filter.mp hx).2]
        rw [← h1]
        refine (Finset.sum_subset (fun x _ => Finset.mem_univ x) ?_).symm
        intro x _ hx
        have hne : ¬ (row x.1 x.2 ∈ I) :=
          fun hc => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
        rw [if_neg hne]
      have himg : (Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I)).image
            (fun x => row x.1 x.2)
          = I.filter (fun r : Fin (P * m' + c) => (r : ℕ) < P * m') := by
        ext r
        constructor
        · intro hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, ?_⟩
          calc (row x.1 x.2 : ℕ) = (x.1 : ℕ) * m' + (x.2 : ℕ) := rfl
            _ < (x.1 : ℕ) * m' + m' := Nat.add_lt_add_left x.2.isLt _
            _ = ((x.1 : ℕ) + 1) * m' := (Nat.succ_mul (x.1 : ℕ) m').symm
            _ ≤ P * m' := Nat.mul_le_mul_right m' (Nat.succ_le_of_lt x.1.isLt)
        · intro hr
          obtain ⟨hrI, hrlt⟩ := Finset.mem_filter.mp hr
          have hdivlt : (r : ℕ) / m' < P := by
            refine Nat.lt_of_not_le ?_
            intro hge
            have hmult : P * m' ≤ ((r : ℕ) / m') * m' := Nat.mul_le_mul_right m' hge
            have hdm : m' * ((r : ℕ) / m') + (r : ℕ) % m' = (r : ℕ) :=
              Nat.div_add_mod (r : ℕ) m'
            have hle : ((r : ℕ) / m') * m' ≤ (r : ℕ) := by
              calc ((r : ℕ) / m') * m' = m' * ((r : ℕ) / m') := Nat.mul_comm _ _
                _ ≤ m' * ((r : ℕ) / m') + (r : ℕ) % m' := Nat.le_add_right _ ((r : ℕ) % m')
                _ = (r : ℕ) := hdm
            exact absurd (le_trans hmult hle) (not_le.mpr hrlt)
          have hrowv : row ⟨(r : ℕ) / m', hdivlt⟩ ⟨(r : ℕ) % m', Nat.mod_lt _ hm'⟩ = r := by
            apply Fin.ext
            show (r : ℕ) / m' * m' + (r : ℕ) % m' = (r : ℕ)
            have hdm : m' * ((r : ℕ) / m') + (r : ℕ) % m' = (r : ℕ) :=
              Nat.div_add_mod (r : ℕ) m'
            rw [Nat.mul_comm ((r : ℕ) / m') m']
            exact hdm
          refine Finset.mem_image.mpr
            ⟨(⟨(r : ℕ) / m', hdivlt⟩, ⟨(r : ℕ) % m', Nat.mod_lt _ hm'⟩), ?_, hrowv⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [hrowv]
          exact hrI
      have hrowEquiv : (∑ r ∈ I.filter (fun r : Fin (P * m' + c) => (r : ℕ) < P * m'),
            (∑ j ∈ J, L r j * Y j) ^ 2)
          = ∑ p : Fin P, ∑ i ∈ Ip p, (∑ j ∈ J, L (row p i) j * Y j) ^ 2 := by
        have hinj : ∀ x ∈ Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I),
            ∀ y ∈ Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I),
            row x.1 x.2 = row y.1 y.2 → x = y := by
          rintro ⟨p, i⟩ - ⟨p', i'⟩ - hxy
          have hv : (p : ℕ) * m' + (i : ℕ) = (p' : ℕ) * m' + (i' : ℕ) :=
            congrArg (fun z : Fin (P * m' + c) => (z : ℕ)) hxy
          obtain ⟨hp, hi⟩ := hcancel (p : ℕ) (p' : ℕ) (i : ℕ) (i' : ℕ) i.isLt i'.isLt hv
          rw [Fin.ext hp, Fin.ext hi]
        calc (∑ r ∈ I.filter (fun r : Fin (P * m' + c) => (r : ℕ) < P * m'),
              (∑ j ∈ J, L r j * Y j) ^ 2)
            = ∑ r ∈ (Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I)).image
                (fun x => row x.1 x.2), (∑ j ∈ J, L r j * Y j) ^ 2 := by rw [himg]
          _ = ∑ x ∈ Finset.univ.filter (fun x : Fin P × Fin m' => row x.1 x.2 ∈ I),
                (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 := Finset.sum_image hinj
          _ = ∑ x : Fin P × Fin m',
                (if row x.1 x.2 ∈ I then (∑ j ∈ J, L (row x.1 x.2) j * Y j) ^ 2 else 0) :=
              hKf1.symm
          _ = ∑ p : Fin P, ∑ i : Fin m',
                (if row p i ∈ I then (∑ j ∈ J, L (row p i) j * Y j) ^ 2 else 0) := hpairsum.symm
          _ = ∑ p : Fin P, ∑ i ∈ Ip p, (∑ j ∈ J, L (row p i) j * Y j) ^ 2 :=
              Finset.sum_congr rfl (fun p _ => (hfilt p).symm)
      have hblockF : ∀ (p : Fin P) (i : Fin m'),
          (∑ j ∈ J, L (row p i) j * Y j) ^ 2
            = β ^ 2 * (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2 := by
        intro p i
        rw [hblockcol p i (row p i) rfl]
        ring
      have hcolmass : (∑ p : Fin P, ∑ i' ∈ Jp p, Y (blk p i') ^ 2)
          ≤ ∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0) := by
        set Jf : Finset (Fin n) := J.filter (fun j : Fin n => (j : ℕ) < m * P) with hJf
        set Kf : Finset (Fin P × Fin m) :=
          Finset.univ.filter (fun x : Fin P × Fin m => blk x.1 x.2 ∈ J) with hKf
        have hind : (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0))
            = ∑ j ∈ Jf, Y j ^ 2 := by
          have h1 : (∑ j ∈ Jf, (if (j : ℕ) < m * P then Y j ^ 2 else 0))
              = ∑ j ∈ Jf, Y j ^ 2 := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [hJf] at hj
            rw [if_pos (Finset.mem_filter.mp hj).2]
          rw [← h1, hJf]
          refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
          intro j hj hjn
          have hne : ¬ ((j : ℕ) < m * P) := by
            intro hcon
            exact hjn (Finset.mem_filter.mpr ⟨hj, hcon⟩)
          rw [if_neg hne]
        have hfilb : ∀ p : Fin P, (∑ i' ∈ Jp p, Y (blk p i') ^ 2)
            = ∑ i' : Fin m, (if blk p i' ∈ J then Y (blk p i') ^ 2 else 0) := by
          intro p
          have h1 : (∑ i' ∈ Jp p, Y (blk p i') ^ 2)
              = ∑ i' ∈ Jp p, (if blk p i' ∈ J then Y (blk p i') ^ 2 else 0) := by
            refine Finset.sum_congr rfl (fun i' hi' => ?_)
            rw [if_pos (Finset.mem_filter.mp hi').2]
          rw [h1]
          refine Finset.sum_subset (fun i' _ => Finset.mem_univ i') ?_
          intro i' _ hi'
          have hne : ¬ (blk p i' ∈ J) := by
            intro hc
            exact hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [if_neg hne]
        have hpair2 : (∑ p : Fin P, ∑ i' : Fin m,
              (if blk p i' ∈ J then Y (blk p i') ^ 2 else 0))
            = ∑ x : Fin P × Fin m,
              (if blk x.1 x.2 ∈ J then Y (blk x.1 x.2) ^ 2 else 0) :=
          (Fintype.sum_prod_type (f := fun x : Fin P × Fin m =>
            (if blk x.1 x.2 ∈ J then Y (blk x.1 x.2) ^ 2 else 0))).symm
        have hKf2 : (∑ x : Fin P × Fin m,
              (if blk x.1 x.2 ∈ J then Y (blk x.1 x.2) ^ 2 else 0))
            = ∑ x ∈ Kf, Y (blk x.1 x.2) ^ 2 := by
          have h1 : (∑ x ∈ Kf, (if blk x.1 x.2 ∈ J then Y (blk x.1 x.2) ^ 2 else 0))
              = ∑ x ∈ Kf, Y (blk x.1 x.2) ^ 2 := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [hKf] at hx
            rw [if_pos (Finset.mem_filter.mp hx).2]
          rw [← h1, hKf]
          refine (Finset.sum_subset (fun x _ => Finset.mem_univ x) ?_).symm
          intro x _ hx
          have hne : ¬ (blk x.1 x.2 ∈ J) := by
            intro hc
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
          rw [if_neg hne]
        have hinj2 : ∀ x ∈ Kf, ∀ y ∈ Kf, blk x.1 x.2 = blk y.1 y.2 → x = y := by
          rintro ⟨p, i⟩ - ⟨p', i'⟩ - hxy
          have hv : (p : ℕ) * m + (i : ℕ) = (p' : ℕ) * m + (i' : ℕ) :=
            congrArg (fun z : Fin n => (z : ℕ)) hxy
          have hpp : (p : ℕ) = (p' : ℕ) := by
            rcases lt_trichotomy (p : ℕ) (p' : ℕ) with hlt | heq | hgt
            · exfalso
              have h1 : ((p : ℕ) + 1) * m ≤ (p' : ℕ) * m :=
                Nat.mul_le_mul_right m (Nat.succ_le_of_lt hlt)
              have h3 : (p : ℕ) * m + (i : ℕ) < (p' : ℕ) * m :=
                calc (p : ℕ) * m + (i : ℕ) < (p : ℕ) * m + m := Nat.add_lt_add_left i.isLt _
                  _ = ((p : ℕ) + 1) * m := (Nat.succ_mul (p : ℕ) m).symm
                  _ ≤ (p' : ℕ) * m := h1
              have h4 : (p' : ℕ) * m ≤ (p' : ℕ) * m + (i' : ℕ) := Nat.le_add_right _ _
              rw [hv] at h3
              exact absurd (lt_of_lt_of_le h3 h4) (lt_irrefl _)
            · exact heq
            · exfalso
              have h1 : ((p' : ℕ) + 1) * m ≤ (p : ℕ) * m :=
                Nat.mul_le_mul_right m (Nat.succ_le_of_lt hgt)
              have h3 : (p' : ℕ) * m + (i' : ℕ) < (p : ℕ) * m :=
                calc (p' : ℕ) * m + (i' : ℕ) < (p' : ℕ) * m + m := Nat.add_lt_add_left i'.isLt _
                  _ = ((p' : ℕ) + 1) * m := (Nat.succ_mul (p' : ℕ) m).symm
                  _ ≤ (p : ℕ) * m := h1
              have h4 : (p : ℕ) * m ≤ (p : ℕ) * m + (i : ℕ) := Nat.le_add_right _ _
              rw [← hv] at h3
              exact absurd (lt_of_lt_of_le h3 h4) (lt_irrefl _)
          have hii : (i : ℕ) = (i' : ℕ) := by
            rw [hpp] at hv
            exact Nat.add_left_cancel hv
          exact Prod.ext (Fin.ext hpp) (Fin.ext hii)
        have hstep3 : (∑ x ∈ Kf, Y (blk x.1 x.2) ^ 2)
            = ∑ j ∈ Kf.image (fun x => blk x.1 x.2), Y j ^ 2 := by
          have key : (∑ j ∈ Kf.image (fun x => blk x.1 x.2), Y j ^ 2)
              = ∑ x ∈ Kf, Y (blk x.1 x.2) ^ 2 :=
            Finset.sum_image (fun x hx y hy hxy => hinj2 x hx y hy hxy)
          exact key.symm
        have hsubJ : Kf.image (fun x => blk x.1 x.2) ⊆ Jf := by
          intro j hj
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hj
          rw [hJf]
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2, hblkmP x.1 x.2⟩
        have hle : (∑ j ∈ Kf.image (fun x => blk x.1 x.2), Y j ^ 2) ≤ ∑ j ∈ Jf, Y j ^ 2 := by
          have hsplit : (∑ j ∈ Jf.filter (fun j => j ∈ Kf.image (fun x => blk x.1 x.2)),
                Y j ^ 2)
              + (∑ j ∈ Jf.filter (fun j => ¬ (j ∈ Kf.image (fun x => blk x.1 x.2))), Y j ^ 2)
              = ∑ j ∈ Jf, Y j ^ 2 :=
            Finset.sum_filter_add_sum_filter_not Jf
              (fun j => j ∈ Kf.image (fun x => blk x.1 x.2)) (fun j => Y j ^ 2)
          have hfs : Jf.filter (fun j => j ∈ Kf.image (fun x => blk x.1 x.2))
              = Kf.image (fun x => blk x.1 x.2) := by
            ext j
            constructor
            · intro hj
              exact (Finset.mem_filter.mp hj).2
            · intro hj
              exact Finset.mem_filter.mpr ⟨hsubJ hj, hj⟩
          rw [hfs] at hsplit
          have hnn : 0 ≤ ∑ j ∈ Jf.filter (fun j => ¬ (j ∈ Kf.image (fun x => blk x.1 x.2))),
              Y j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
          linarith
        calc (∑ p : Fin P, ∑ i' ∈ Jp p, Y (blk p i') ^ 2)
            = ∑ p : Fin P, ∑ i' : Fin m,
                (if blk p i' ∈ J then Y (blk p i') ^ 2 else 0) :=
              Finset.sum_congr rfl (fun p _ => hfilb p)
          _ = ∑ x : Fin P × Fin m,
                (if blk x.1 x.2 ∈ J then Y (blk x.1 x.2) ^ 2 else 0) := hpair2
          _ = ∑ x ∈ Kf, Y (blk x.1 x.2) ^ 2 := hKf2
          _ = ∑ j ∈ Kf.image (fun x => blk x.1 x.2), Y j ^ 2 := hstep3
          _ ≤ ∑ j ∈ Jf, Y j ^ 2 := hle
          _ = ∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0) := hind.symm
      have hblocksum : ∑ r ∈ I.filter (fun r : Fin (P * m' + c) => (r : ℕ) < P * m'),
          (∑ j ∈ J, L r j * Y j) ^ 2
            ≤ β ^ 2 * M ^ 2 * (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0)) := by
        rw [hrowEquiv]
        have hq : (∑ p : Fin P, ∑ i ∈ Ip p, (∑ j ∈ J, L (row p i) j * Y j) ^ 2)
            = β ^ 2 * ∑ p : Fin P, ∑ i ∈ Ip p,
              (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => hblockF p i)
        rw [hq]
        have hquad : (∑ p : Fin P, ∑ i ∈ Ip p,
              (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2)
            ≤ M ^ 2 * ∑ p : Fin P, ∑ i' ∈ Jp p, Y (blk p i') ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum (fun p _ => hblockquad p)
        have hfin : β ^ 2 * (∑ p : Fin P, ∑ i ∈ Ip p,
              (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2)
            ≤ β ^ 2 * (M ^ 2 * ∑ p : Fin P, ∑ i' ∈ Jp p, Y (blk p i') ^ 2) :=
          mul_le_mul_of_nonneg_left hquad (sq_nonneg β)
        have hstep : β ^ 2 * M ^ 2 * (∑ p : Fin P, ∑ i' ∈ Jp p, Y (blk p i') ^ 2)
            ≤ β ^ 2 * M ^ 2 * (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0)) :=
          mul_le_mul_of_nonneg_left hcolmass (mul_nonneg (sq_nonneg β) (sq_nonneg M))
        calc β ^ 2 * (∑ p : Fin P, ∑ i ∈ Ip p, (∑ i' ∈ Jp p, W i i' * Y (blk p i')) ^ 2)
            ≤ β ^ 2 * (M ^ 2 * ∑ p : Fin P, ∑ i' ∈ Jp p, Y (blk p i') ^ 2) := hfin
          _ = β ^ 2 * M ^ 2 * (∑ p : Fin P, ∑ i' ∈ Jp p, Y (blk p i') ^ 2) :=
              (mul_assoc (β ^ 2) (M ^ 2) _).symm
          _ ≤ β ^ 2 * M ^ 2 * (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0)) := hstep
      have hptsum : ∑ r ∈ I.filter (fun r : Fin (P * m' + c) => ¬ (r : ℕ) < P * m'),
          (∑ j ∈ J, L r j * Y j) ^ 2 ≤ ∑ j ∈ Jpt, Y j ^ 2 := by
        have hrval : ∀ r ∈ I.filter (fun r : Fin (P * m' + c) => ¬ (r : ℕ) < P * m'),
            (r : ℕ) = P * m' := by
          intro r hr
          have ha := (Finset.mem_filter.mp hr).2
          have hb : (r : ℕ) < P * m' + c := r.isLt
          have hcc : P * m' + c ≤ P * m' + 1 := Nat.add_le_add_left hc _
          have hd : (r : ℕ) < P * m' + 1 := lt_of_lt_of_le hb hcc
          exact le_antisymm (Nat.lt_succ_iff.mp hd) (Nat.le_of_not_lt ha)
        have hptc : ∀ r ∈ I.filter (fun r : Fin (P * m' + c) => ¬ (r : ℕ) < P * m'),
            (∑ j ∈ J, L r j * Y j) ^ 2 ≤ ∑ j ∈ Jpt, Y j ^ 2 := by
          intro r hr
          have hrs : (r : ℕ) = P * m' := hrval r hr
          have hval : ∀ j : Fin n,
              L r j * Y j = if (j : ℕ) = m * P then Y j else 0 := by
            intro j
            by_cases hj : (j : ℕ) = m * P
            · rw [if_pos hj, h4 r hrs j hj, one_mul]
            · have hne : ¬ ((j : ℕ) = m * P) := hj
              rw [if_neg hne, (h5 r hrs).2 j hne, zero_mul]
          have hsum1 : (∑ j ∈ J, L r j * Y j)
              = ∑ j ∈ J, (if (j : ℕ) = m * P then Y j else 0) :=
            Finset.sum_congr rfl (fun j _ => hval j)
          have hsum2 : (∑ j ∈ J, (if (j : ℕ) = m * P then Y j else 0))
              = ∑ j ∈ Jpt, (if (j : ℕ) = m * P then Y j else 0) := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
            intro j hj hjn
            have hne : ¬ ((j : ℕ) = m * P) := by
              intro hcon
              exact hjn (Finset.mem_filter.mpr ⟨hj, hcon⟩)
            rw [if_neg hne]
          have hsum3 : (∑ j ∈ Jpt, (if (j : ℕ) = m * P then Y j else 0))
              = ∑ j ∈ Jpt, Y j := by
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [if_pos (Finset.mem_filter.mp hj).2]
          rw [hsum1, hsum2, hsum3]
          by_cases hemp : Jpt = ∅
          · rw [hemp]; simp
          · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
            have hsingle : Jpt = {j₀} := by
              refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀, ?_⟩
              intro b hb
              exact Fin.ext (by rw [(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp hj₀).2])
            rw [hsingle]; simp
        by_cases hemp2 : I.filter (fun r : Fin (P * m' + c) => ¬ (r : ℕ) < P * m') = ∅
        · rw [hemp2]
          simpa using hTn
        · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp2
          have hsingle : I.filter (fun r : Fin (P * m' + c) => ¬ (r : ℕ) < P * m') = {r₀} := by
            refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hr₀, ?_⟩
            intro b hb
            exact Fin.ext (by rw [hrval b hb, hrval r₀ hr₀])
          rw [hsingle, Finset.sum_singleton]
          exact hptc r₀ hr₀
      have hmass : (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0)) + ∑ j ∈ Jpt, Y j ^ 2 ≤ 1 := by
        have hB1 : ∑ j ∈ Jpt, (if (j : ℕ) = m * P then Y j ^ 2 else 0) = ∑ j ∈ Jpt, Y j ^ 2 := by
          refine Finset.sum_congr rfl (fun j hj => ?_)
          rw [if_pos (Finset.mem_filter.mp hj).2]
        have hB2 : ∑ j ∈ Jpt, (if (j : ℕ) = m * P then Y j ^ 2 else 0)
            = ∑ j ∈ J, (if (j : ℕ) = m * P then Y j ^ 2 else 0) := by
          refine Finset.sum_subset (Finset.filter_subset _ _) ?_
          intro j hj hjn
          have hne : ¬ ((j : ℕ) = m * P) := by
            intro hcon
            exact hjn (Finset.mem_filter.mpr ⟨hj, hcon⟩)
          rw [if_neg hne]
        have hB : ∑ j ∈ Jpt, Y j ^ 2
            ≤ ∑ j ∈ J, (if (j : ℕ) = m * P then Y j ^ 2 else 0) :=
          le_of_eq (hB1.symm.trans hB2)
        have hC : (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0))
            + (∑ j ∈ J, (if (j : ℕ) = m * P then Y j ^ 2 else 0)) ≤ ∑ j ∈ J, Y j ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum (fun j _ => ?_)
          by_cases hj1 : (j : ℕ) < m * P
          · have hj2 : ¬ ((j : ℕ) = m * P) := Nat.ne_of_lt hj1
            rw [if_pos hj1, if_neg hj2, add_zero]
          · rw [if_neg hj1, zero_add]
            by_cases hj2 : (j : ℕ) = m * P
            · rw [if_pos hj2]
            · rw [if_neg hj2]
              exact sq_nonneg _
        have hstep2 := le_trans (add_le_add (le_refl (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0))) hB) hC
        rw [hYsum] at hstep2
        exact hstep2
      have hβM0 : 0 ≤ β * M := mul_nonneg hβ.le hM0
      have hC2a : β ^ 2 * M ^ 2 ≤ C ^ 2 := by nlinarith [hCM, hβM0, sq_nonneg C]
      have hC2b : (1 : ℝ) ≤ C ^ 2 := by nlinarith [hC1]
      have step1 : β ^ 2 * M ^ 2 * (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0))
          ≤ C ^ 2 * (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0)) :=
        mul_le_mul_of_nonneg_right hC2a hSn
      have step2 : (∑ j ∈ Jpt, Y j ^ 2) ≤ C ^ 2 * (∑ j ∈ Jpt, Y j ^ 2) := by
        nlinarith [hC2b, hTn]
      have step3 : C ^ 2 * ((∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0)) + ∑ j ∈ Jpt, Y j ^ 2)
          ≤ C ^ 2 * 1 := mul_le_mul_of_nonneg_left hmass (sq_nonneg C)
      calc ∑ r ∈ I.filter (fun r : Fin (P * m' + c) => (r : ℕ) < P * m'),
            (∑ j ∈ J, L r j * Y j) ^ 2
          + ∑ r ∈ I.filter (fun r : Fin (P * m' + c) => ¬ (r : ℕ) < P * m'),
            (∑ j ∈ J, L r j * Y j) ^ 2
          ≤ β ^ 2 * M ^ 2 * (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0))
              + C ^ 2 * (∑ j ∈ Jpt, Y j ^ 2) :=
            add_le_add hblocksum (le_trans hptsum step2)
        _ ≤ C ^ 2 * (∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0))
              + C ^ 2 * (∑ j ∈ Jpt, Y j ^ 2) :=
            add_le_add step1 (le_refl _)
        _ = C ^ 2 * ((∑ j ∈ J, (if (j : ℕ) < m * P then Y j ^ 2 else 0))
              + ∑ j ∈ Jpt, Y j ^ 2) :=
            (mul_add (C ^ 2) _ _).symm
        _ ≤ C ^ 2 * 1 := step3
        _ = C ^ 2 := mul_one _
    rw [opNormSpectral]
    refine Real.sSup_le (fun x hx => ?_) hC0
    obtain ⟨y, hy, rfl⟩ := hx
    exact Real.sqrt_le_iff.mpr ⟨hC0, hunit y hy⟩
  · exact hC0
  /- @proof-region region.target-node.session.76c2f63fb18f0ed3 end -/

end Statlib.Imported

