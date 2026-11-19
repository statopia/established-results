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
open Matrix
open scoped Matrix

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
theorem statopia_math_node_2875420843_94d720c8 : ∀ (C : ℕ),
    (let a : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ i
     let Wref : ℕ → Matrix (Fin 6) (Fin 6) ℝ := fun i => !![ -1, -1, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; a i, a i, 1, 0, 0, 0; 0, 0, 0, -1, -1, 0; 0, 0, 0, 1, 1, 0; 0, 0, 0, a i, a i, 1]
     let bref : ℕ → Fin 6 → ℝ := fun i => ![a (i + 1), -(a (i + 1)), -(a i * a i), a (i + 1), -(a (i + 1)), -(a i * a i)]
     let Wini : Matrix (Fin 6) (Fin 3) ℝ := !![1 / 2, 0, 0; -1 / 2, 0, 0; 1 / 2, 0, 0; 0, 1 / 2, 1 / 2; 0, -1 / 2, -1 / 2; 0, 1 / 2, 1 / 2]
     let bini : Fin 6 → ℝ := ![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0]
     let Wrd : ℕ → Matrix (Fin 1) (Fin 6) ℝ := fun D => !![a D, a D, 1, -(a D), -(a D), -1]
     let brd : ℕ → Fin 1 → ℝ := fun _ _ => 0
     let Nch : (k : ℕ) → Net 6 k := fun k => Nat.rec (motive := fun n => Net 6 n) (Net.base 6 (Wrd (C + 1)) (brd (C + 1))) (fun n ih => Net.step 6 (Wref (C - n)) (bref (C - n)) ih) k
     Net.rhoAux (Nch C) (admissibleIdx Wini bini)) ≤ 3 := by
  /- @proof-region region.target-node.session.2ac61925af63a928 begin -/
  intro C
  let a : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ i
  let Wref : ℕ → Matrix (Fin 6) (Fin 6) ℝ := fun i =>
    !![ -1, -1, 0, 0, 0, 0;
        1, 1, 0, 0, 0, 0;
        a i, a i, 1, 0, 0, 0;
        0, 0, 0, -1, -1, 0;
        0, 0, 0, 1, 1, 0;
        0, 0, 0, a i, a i, 1]
  let bref : ℕ → Fin 6 → ℝ := fun i =>
    ![a (i + 1), -(a (i + 1)), -(a i * a i), a (i + 1), -(a (i + 1)), -(a i * a i)]
  let Wini : Matrix (Fin 6) (Fin 3) ℝ :=
    !![1 / 2, 0, 0;
       -1 / 2, 0, 0;
       1 / 2, 0, 0;
       0, 1 / 2, 1 / 2;
       0, -1 / 2, -1 / 2;
       0, 1 / 2, 1 / 2]
  let bini : Fin 6 → ℝ := ![-1 / 2, 1 / 2, 0, -1 / 2, 1 / 2, 0]
  let Wrd : ℕ → Matrix (Fin 1) (Fin 6) ℝ := fun D => !![a D, a D, 1, -(a D), -(a D), -1]
  let brd : ℕ → Fin 1 → ℝ := fun _ _ => 0
  let Nch : (k : ℕ) → Net 6 k := fun k =>
    Nat.rec (motive := fun n => Net 6 n) (Net.base 6 (Wrd (C + 1)) (brd (C + 1)))
      (fun n ih => Net.step 6 (Wref (C - n)) (bref (C - n)) ih) k
  change Net.rhoAux (Nch C) (admissibleIdx Wini bini) ≤ 3
  let Twin : Finset (Fin 6) → Prop := fun J =>
    ¬((0 : Fin 6) ∈ J ∧ (1 : Fin 6) ∈ J) ∧ ¬((3 : Fin 6) ∈ J ∧ (4 : Fin 6) ∈ J)
  let Adm : Finset (Finset (Fin 6)) → Prop := fun J => ∀ J' ∈ J, Twin J'
  let G : (k : ℕ) → ℕ → Net 6 k := fun k =>
    Nat.rec (motive := fun k => ℕ → Net 6 k)
      (fun off => Net.base 6 (Wrd (off + 1)) (brd (off + 1)))
      (fun n ih => fun off => Net.step 6 (Wref (off + 1)) (bref (off + 1)) (ih (off + 1))) k
  have hNchG : Nch C = G C 0 := by
    have hgen : ∀ (k : ℕ), k ≤ C →
        Nat.rec (motive := fun n => Net 6 n) (Net.base 6 (Wrd (C + 1)) (brd (C + 1)))
          (fun n ih => Net.step 6 (Wref (C - n)) (bref (C - n)) ih) k = G k (C - k) := by
      intro k
      induction k with
      | zero =>
        intro _
        show Net.base 6 (Wrd (C + 1)) (brd (C + 1))
          = Net.base 6 (Wrd (C - 0 + 1)) (brd (C - 0 + 1))
        rfl
      | succ k ih =>
        intro hk
        have hk' : k ≤ C := Nat.le_of_succ_le hk
        have hsub : C - (k + 1) + 1 = C - k := by omega
        show Net.step 6 (Wref (C - k)) (bref (C - k))
            (Nat.rec (motive := fun n => Net 6 n) (Net.base 6 (Wrd (C + 1)) (brd (C + 1)))
              (fun n ih => Net.step 6 (Wref (C - n)) (bref (C - n)) ih) k)
          = Net.step 6 (Wref (C - (k + 1) + 1)) (bref (C - (k + 1) + 1))
              (G k (C - (k + 1) + 1))
        rw [hsub, ih hk']
    have h := hgen C le_rfl
    rw [Nat.sub_self] at h
    exact h
  have hpair_ref : ∀ (i : ℕ),
      (Wref i 1, bref i 1) = -(Wref i 0, bref i 0) ∧
      (Wref i 4, bref i 4) = -(Wref i 3, bref i 3) := by
    intro i
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · funext j
      fin_cases j <;> simp [Wref, Pi.neg_apply]
    · simp [bref, Pi.neg_apply]
    · funext j
      fin_cases j <;> simp [Wref, Pi.neg_apply]
    · simp [bref, Pi.neg_apply]
  have hpair_ini : (Wini 1, bini 1) = -(Wini 0, bini 0) ∧
      (Wini 4, bini 4) = -(Wini 3, bini 3) := by
    refine ⟨Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · funext j
      fin_cases j <;> simp [Wini, Pi.neg_apply] <;> norm_num
    · simp [bini, Pi.neg_apply] <;> norm_num
    · funext j
      fin_cases j <;> simp [Wini, Pi.neg_apply] <;> norm_num
    · simp [bini, Pi.neg_apply] <;> norm_num
  have hnotpair : ∀ (n : ℕ) (W : Matrix (Fin 6) (Fin n) ℝ) (b : Fin 6 → ℝ) (I : Finset (Fin 6)),
      (W 1, b 1) = -(W 0, b 0) → (W 4, b 4) = -(W 3, b 3) → I ∈ admissibleIdx W b →
      Twin I := by
    intro n W b I h1 h2 hI
    have hmem : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j) := by
      have hI' := hI
      unfold admissibleIdx at hI'
      rw [Finset.mem_filter] at hI'
      exact hI'.2
    refine ⟨?_, ?_⟩
    · rintro ⟨h0, h1'⟩
      exact hmem 0 h0 1 h1' (by decide) (by rw [h1, neg_neg])
    · rintro ⟨h3, h4⟩
      exact hmem 3 h3 4 h4 (by decide) (by rw [h2, neg_neg])
  have htwin : ∀ (n : ℕ) (W : Matrix (Fin 6) (Fin n) ℝ) (b : Fin 6 → ℝ),
      (W 1, b 1) = -(W 0, b 0) → (W 4, b 4) = -(W 3, b 3) →
      Adm (admissibleIdx W b) :=
    fun n W b h1 h2 J hJ => hnotpair n W b J h1 h2 hJ
  have hssnn : ∀ (n m : ℕ) (Irows : Finset (Finset (Fin n))) (Jcols : Finset (Finset (Fin m)))
      (W : Matrix (Fin n) (Fin m) ℝ), 0 ≤ ssnpNorm Irows Jcols W := by
    intro n m Irows Jcols W
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, hI, J, hJ, rfl⟩
    refine Real.sSup_nonneg ?_
    rintro d ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hrho : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))), 0 ≤ Net.rhoAux N I0 := by
    intro d D N
    induction N with
    | base e W b =>
        intro I0
        exact hssnn 1 e {(Finset.univ : Finset (Fin 1))} I0 W
    | step m W b rest ih =>
        intro I0
        exact mul_nonneg (hssnn m _ (admissibleIdx W b) I0 W) (ih (admissibleIdx W b))
  have hop : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (M : ℝ), 0 ≤ M →
      (∀ (x : κ → ℝ), (∑ j, x j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ M) →
      opNormSpectral A ≤ M := by
    intro ι κ _ _ A M hM h
    refine Real.sSup_le ?_ hM
    rintro c ⟨x, hx, rfl⟩
    exact h x hx
  have hsubsum : ∀ (h : Fin 6 → ℝ) (I : Finset (Fin 6)), (∀ j, 0 ≤ h j) → h 0 = h 1 → h 3 = h 4 →
      ¬((0 : Fin 6) ∈ I ∧ (1 : Fin 6) ∈ I) → ¬((3 : Fin 6) ∈ I ∧ (4 : Fin 6) ∈ I) →
      ∑ i ∈ I, h i ≤ h 0 + h 2 + h 3 + h 5 := by
    intro h I hnn h01 h34 hI1 hI2
    let φ : Fin 6 → Fin 6 := fun j =>
      if j = (1 : Fin 6) then (0 : Fin 6) else if j = 4 then 3 else j
    have hφ : ∀ i, h (φ i) = h i := by
      intro i
      fin_cases i <;> simp [φ, h01, h34]
    have hfib : ∀ x y : Fin 6, φ x = φ y →
        x = y ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 4 ∧ y = 3) ∨ (x = 3 ∧ y = 4) := by
      decide
    have hinj : ∀ x ∈ I, ∀ y ∈ I, φ x = φ y → x = y := by
      intro x hx y hy hxy
      rcases hfib x y hxy with h | h | h | h | h
      · exact h
      · obtain ⟨rfl, rfl⟩ := h
        exact absurd ⟨hy, hx⟩ hI1
      · obtain ⟨rfl, rfl⟩ := h
        exact absurd ⟨hx, hy⟩ hI1
      · obtain ⟨rfl, rfl⟩ := h
        exact absurd ⟨hy, hx⟩ hI2
      · obtain ⟨rfl, rfl⟩ := h
        exact absurd ⟨hx, hy⟩ hI2
    have hmem : I.image φ ⊆ ({0, 2, 3, 5} : Finset (Fin 6)) := by
      intro j hj
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hj ⊢
      obtain ⟨i, hi, rfl⟩ := hj
      fin_cases i <;> simp [φ]
    calc ∑ i ∈ I, h i = ∑ i ∈ I, h (φ i) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          exact (hφ i).symm
      _ = ∑ j ∈ I.image φ, h j := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          exact hinj x hx y hy hxy
      _ ≤ ∑ j ∈ ({0, 2, 3, 5} : Finset (Fin 6)), h j :=
          Finset.sum_le_sum_of_subset_of_nonneg hmem (fun x _ _ => hnn x)
      _ = h 0 + h 2 + h 3 + h 5 := by
          simp
          ring
  have hlayer : ∀ (i : ℕ), 1 ≤ i → ∀ (J : Finset (Finset (Fin 6))), Adm J →
      ssnpNorm (admissibleIdx (Wref i) (bref i)) J (Wref i) ≤ 1 + a i / 2 + (a i) ^ 2 / 4 := by
    intro i hi J hJ
    have hai0 : (0 : ℝ) ≤ a i := by
      show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ i
      positivity
    have hai1 : a i ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ i ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hi
      simpa [a] using h1
    have hM : (0 : ℝ) ≤ 1 + a i / 2 + (a i) ^ 2 / 4 := by
      linarith [hai0, sq_nonneg (a i)]
    have hpos : (0 : ℝ) < a i := by
      show (0 : ℝ) < (1 / 2 : ℝ) ^ i
      positivity
    have hquad : ∀ (P Q : ℝ), P ^ 2 + (a i * P + Q) ^ 2
        ≤ (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 * (P ^ 2 + Q ^ 2) := by
      intro P Q
      have hA : (0 : ℝ) < a i - (a i) ^ 2 / 4 := by
        have hid : a i - (a i) ^ 2 / 4 = a i * (1 - a i / 4) := by ring
        rw [hid]
        exact mul_pos hpos (by linarith)
      have hAB : (a i) ^ 2 ≤ (a i - (a i) ^ 2 / 4) * (a i + 3 * (a i) ^ 2 / 4) := by
        have hid : (a i - (a i) ^ 2 / 4) * (a i + 3 * (a i) ^ 2 / 4) - (a i) ^ 2
            = (a i) ^ 3 * (1 / 2 - 3 * (a i) / 16) := by ring
        have h3 : (0 : ℝ) ≤ (a i) ^ 3 := pow_nonneg hai0 3
        have h4 : (0 : ℝ) ≤ 1 / 2 - 3 * (a i) / 16 := by linarith
        have h5 : (0 : ℝ) ≤ (a i) ^ 3 * (1 / 2 - 3 * (a i) / 16) := mul_nonneg h3 h4
        linarith [hid, h5]
      have hkey : (0 : ℝ) ≤ (a i - (a i) ^ 2 / 4) * P ^ 2 - 2 * (a i) * P * Q
          + (a i + 3 * (a i) ^ 2 / 4) * Q ^ 2 := by
        have hABnn : (0 : ℝ) ≤ (a i - (a i) ^ 2 / 4) * (a i + 3 * (a i) ^ 2 / 4) - (a i) ^ 2 := by
          linarith [hAB]
        have hident : (a i - (a i) ^ 2 / 4) *
              ((a i - (a i) ^ 2 / 4) * P ^ 2 - 2 * (a i) * P * Q
                + (a i + 3 * (a i) ^ 2 / 4) * Q ^ 2)
            = ((a i - (a i) ^ 2 / 4) * P - (a i) * Q) ^ 2
              + ((a i - (a i) ^ 2 / 4) * (a i + 3 * (a i) ^ 2 / 4) - (a i) ^ 2) * Q ^ 2 := by
          ring
        have hnn : (0 : ℝ) ≤ ((a i - (a i) ^ 2 / 4) * P - (a i) * Q) ^ 2
            + ((a i - (a i) ^ 2 / 4) * (a i + 3 * (a i) ^ 2 / 4) - (a i) ^ 2) * Q ^ 2 :=
          add_nonneg (sq_nonneg _) (mul_nonneg hABnn (sq_nonneg Q))
        have hAE : (0 : ℝ) ≤ (a i - (a i) ^ 2 / 4) *
            ((a i - (a i) ^ 2 / 4) * P ^ 2 - 2 * (a i) * P * Q
              + (a i + 3 * (a i) ^ 2 / 4) * Q ^ 2) := by
          rw [hident]
          exact hnn
        by_contra hc
        push_neg at hc
        have hneg : (a i - (a i) ^ 2 / 4) *
            ((a i - (a i) ^ 2 / 4) * P ^ 2 - 2 * (a i) * P * Q
              + (a i + 3 * (a i) ^ 2 / 4) * Q ^ 2) < 0 := mul_neg_of_pos_of_neg hA hc
        linarith [hAE, hneg]
      have h1 : P ^ 2 + (a i * P + Q) ^ 2
          ≤ (1 + a i + 3 * (a i) ^ 2 / 4) * (P ^ 2 + Q ^ 2) := by
        have hid : (1 + a i + 3 * (a i) ^ 2 / 4) * (P ^ 2 + Q ^ 2)
              - (P ^ 2 + (a i * P + Q) ^ 2)
            = (a i - (a i) ^ 2 / 4) * P ^ 2 - 2 * (a i) * P * Q
              + (a i + 3 * (a i) ^ 2 / 4) * Q ^ 2 := by ring
        linarith [hkey, hid]
      have h2 : 1 + a i + 3 * (a i) ^ 2 / 4 ≤ (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 := by
        have hid : (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 - (1 + a i + 3 * (a i) ^ 2 / 4)
            = (a i) ^ 3 * (1 / 4 + a i / 16) := by ring
        have h3 : (0 : ℝ) ≤ (a i) ^ 3 := pow_nonneg hai0 3
        have h4 : (0 : ℝ) ≤ 1 / 4 + a i / 16 := by linarith
        have h5 : (0 : ℝ) ≤ (a i) ^ 3 * (1 / 4 + a i / 16) := mul_nonneg h3 h4
        linarith [hid, h5]
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    refine Real.sSup_le ?_ hM
    rintro c ⟨I, hI, J', hJ', rfl⟩
    have htI : Twin I := hnotpair 6 (Wref i) (bref i) I (hpair_ref i).1 (hpair_ref i).2 hI
    have htJ : Twin J' := hJ J' hJ'
    set A0 : Matrix ↥I ↥J' ℝ :=
      (Wref i).submatrix (fun a1 : ↥I => (a1 : Fin 6)) (fun b1 : ↥J' => (b1 : Fin 6)) with hA0
    refine hop ↥I ↥J' A0 (1 + a i / 2 + (a i) ^ 2 / 4) hM ?_
    intro x hx
    have hs2 : Real.sqrt ((1 + a i / 2 + (a i) ^ 2 / 4) ^ 2) = 1 + a i / 2 + (a i) ^ 2 / 4 := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
    rw [← hs2, Real.sqrt_le_sqrt_iff (by positivity)]
    let y : Fin 6 → ℝ := fun j => if h : j ∈ J' then x ⟨j, h⟩ else 0
    have hyJ : ∀ j : ↥J', y (j : Fin 6) = x j := by
      intro j
      show (if h : (j : Fin 6) ∈ J' then x ⟨(j : Fin 6), h⟩ else 0) = x j
      rw [dif_pos j.2]
    have hy0 : ∀ j : Fin 6, j ∉ J' → y j = 0 := by
      intro j hj
      show (if h : j ∈ J' then x ⟨j, h⟩ else 0) = 0
      rw [dif_neg hj]
    have hy01 : y 0 * y 1 = 0 := by
      by_cases h0 : (0 : Fin 6) ∈ J'
      · have h1 : (1 : Fin 6) ∉ J' := fun h1 => htJ.1 ⟨h0, h1⟩
        rw [hy0 1 h1, mul_zero]
      · rw [hy0 0 h0, zero_mul]
    have hy34 : y 3 * y 4 = 0 := by
      by_cases h3 : (3 : Fin 6) ∈ J'
      · have h4 : (4 : Fin 6) ∉ J' := fun h4 => htJ.2 ⟨h3, h4⟩
        rw [hy0 4 h4, mul_zero]
      · rw [hy0 3 h3, zero_mul]
    have hsum6 : ∀ f : Fin 6 → ℝ, (∑ j : Fin 6, f j) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
      intro f
      have huniv : (Finset.univ : Finset (Fin 6)) = ({0, 1, 2, 3, 4, 5} : Finset (Fin 6)) := by
        ext j
        fin_cases j <;> simp
      rw [huniv]
      simp
      ring
    have hr0 : ∑ j : Fin 6, (Wref i) 0 j * y j = -(y 0 + y 1) := by
      rw [hsum6]
      simp [Wref] <;> ring
    have hr1 : ∑ j : Fin 6, (Wref i) 1 j * y j = y 0 + y 1 := by
      rw [hsum6]
      simp [Wref] <;> ring
    have hr2 : ∑ j : Fin 6, (Wref i) 2 j * y j = a i * (y 0 + y 1) + y 2 := by
      rw [hsum6]
      simp [Wref] <;> ring
    have hr3 : ∑ j : Fin 6, (Wref i) 3 j * y j = -(y 3 + y 4) := by
      rw [hsum6]
      simp [Wref] <;> ring
    have hr4 : ∑ j : Fin 6, (Wref i) 4 j * y j = y 3 + y 4 := by
      rw [hsum6]
      simp [Wref] <;> ring
    have hr5 : ∑ j : Fin 6, (Wref i) 5 j * y j = a i * (y 3 + y 4) + y 5 := by
      rw [hsum6]
      simp [Wref] <;> ring
    have hynorm : (∑ j : Fin 6, y j ^ 2) = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2 := by
      simpa using hsum6 (fun j : Fin 6 => y j ^ 2)
    have hconv : ∀ (f : Fin 6 → ℝ), (∀ j : Fin 6, j ∉ J' → f j = 0) →
        ∑ j : ↥J', f (j : Fin 6) = ∑ j : Fin 6, f j := by
      intro f hf
      rw [Finset.univ_eq_attach]
      rw [Finset.sum_attach (s := J') (f := f)]
      exact Finset.sum_subset (Finset.subset_univ J') (fun x _ hx => hf x hx)
    have hyconv : ∀ (k : Fin 6), (∑ j : ↥J', (Wref i) k (j : Fin 6) * x j)
        = ∑ j : Fin 6, (Wref i) k j * y j := by
      intro k
      have hstep : (∑ j : ↥J', (Wref i) k (j : Fin 6) * x j)
          = ∑ j : ↥J', (Wref i) k (j : Fin 6) * y (j : Fin 6) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hyJ j]
      rw [hstep]
      exact hconv (fun j : Fin 6 => (Wref i) k j * y j) (fun j hj => by
        show (Wref i) k j * y j = 0
        rw [hy0 j hj, mul_zero])
    let hf : Fin 6 → ℝ := fun k => (∑ j : ↥J', (Wref i) k (j : Fin 6) * x j) ^ 2
    have hf0 : hf 0 = (y 0 + y 1) ^ 2 := by
      show (∑ j : ↥J', (Wref i) (0 : Fin 6) (j : Fin 6) * x j) ^ 2 = (y 0 + y 1) ^ 2
      rw [hyconv 0, hr0]
      ring
    have hf1 : hf 1 = (y 0 + y 1) ^ 2 := by
      show (∑ j : ↥J', (Wref i) (1 : Fin 6) (j : Fin 6) * x j) ^ 2 = (y 0 + y 1) ^ 2
      rw [hyconv 1, hr1]
    have hf2 : hf 2 = (a i * (y 0 + y 1) + y 2) ^ 2 := by
      show (∑ j : ↥J', (Wref i) (2 : Fin 6) (j : Fin 6) * x j) ^ 2
        = (a i * (y 0 + y 1) + y 2) ^ 2
      rw [hyconv 2, hr2]
    have hf3 : hf 3 = (y 3 + y 4) ^ 2 := by
      show (∑ j : ↥J', (Wref i) (3 : Fin 6) (j : Fin 6) * x j) ^ 2 = (y 3 + y 4) ^ 2
      rw [hyconv 3, hr3]
      ring
    have hf4 : hf 4 = (y 3 + y 4) ^ 2 := by
      show (∑ j : ↥J', (Wref i) (4 : Fin 6) (j : Fin 6) * x j) ^ 2 = (y 3 + y 4) ^ 2
      rw [hyconv 4, hr4]
    have hf5 : hf 5 = (a i * (y 3 + y 4) + y 5) ^ 2 := by
      show (∑ j : ↥J', (Wref i) (5 : Fin 6) (j : Fin 6) * x j) ^ 2
        = (a i * (y 3 + y 4) + y 5) ^ 2
      rw [hyconv 5, hr5]
    have hrowsum : ∀ i' : ↥I, (∑ j : ↥J', A0 i' j * x j) ^ 2 = hf (i' : Fin 6) := by
      intro i'
      have h1 : (∑ j : ↥J', A0 i' j * x j)
          = ∑ j : ↥J', (Wref i) (i' : Fin 6) (j : Fin 6) * x j := by
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [hA0, Matrix.submatrix_apply]
      rw [h1]
    have hyx : (∑ j : Fin 6, y j ^ 2) = 1 := by
      have h2 : ∀ j : ↥J', y (j : Fin 6) ^ 2 = x j ^ 2 := by
        intro j
        rw [hyJ j]
      have h3 : (∑ j : ↥J', y (j : Fin 6) ^ 2) = 1 := by
        rw [Finset.sum_congr rfl (fun j _ => h2 j)]
        exact hx
      rw [← h3]
      exact (hconv (fun j : Fin 6 => y j ^ 2) (fun j hj => by
        show y j ^ 2 = 0
        rw [hy0 j hj]
        ring)).symm
    have hP : y 0 ^ 2 + y 1 ^ 2 = (y 0 + y 1) ^ 2 := by
      have h : (y 0 + y 1) ^ 2 = y 0 ^ 2 + y 1 ^ 2 + 2 * (y 0 * y 1) := by ring
      rw [h, hy01]
      ring
    have hP' : y 3 ^ 2 + y 4 ^ 2 = (y 3 + y 4) ^ 2 := by
      have h : (y 3 + y 4) ^ 2 = y 3 ^ 2 + y 4 ^ 2 + 2 * (y 3 * y 4) := by ring
      rw [h, hy34]
      ring
    have hexp : (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 * ((y 0 + y 1) ^ 2 + y 2 ^ 2)
          + (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 * ((y 3 + y 4) ^ 2 + y 5 ^ 2)
        = (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2
          * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 + y 4 ^ 2 + y 5 ^ 2) := by
      rw [← hP, ← hP']
      ring
    have hfin : (y 0 + y 1) ^ 2 + (a i * (y 0 + y 1) + y 2) ^ 2 + (y 3 + y 4) ^ 2
        + (a i * (y 3 + y 4) + y 5) ^ 2
        ≤ (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 * ∑ j : Fin 6, y j ^ 2 := by
      rw [hynorm, ← hexp]
      linarith [hquad (y 0 + y 1) (y 2), hquad (y 3 + y 4) (y 5)]
    have hbound : (∑ i' : ↥I, (∑ j : ↥J', A0 i' j * x j) ^ 2)
        ≤ (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 * ∑ j : Fin 6, y j ^ 2 := by
      have hstep1 : (∑ i' : ↥I, (∑ j : ↥J', A0 i' j * x j) ^ 2) = ∑ i' : ↥I, hf (i' : Fin 6) :=
        Finset.sum_congr rfl (fun i' _ => hrowsum i')
      rw [hstep1, Finset.univ_eq_attach]
      rw [Finset.sum_attach (s := I) (f := hf)]
      have hsub := hsubsum hf I
        (fun k => by
          show (0 : ℝ) ≤ (∑ j : ↥J', (Wref i) k (j : Fin 6) * x j) ^ 2
          positivity)
        (by rw [hf0, hf1]) (by rw [hf3, hf4]) htI.1 htI.2
      calc ∑ k ∈ I, hf k
          ≤ hf 0 + hf 2 + hf 3 + hf 5 := hsub
        _ = (y 0 + y 1) ^ 2 + (a i * (y 0 + y 1) + y 2) ^ 2 + (y 3 + y 4) ^ 2
            + (a i * (y 3 + y 4) + y 5) ^ 2 := by rw [hf0, hf2, hf3, hf5]
        _ ≤ (1 + a i / 2 + (a i) ^ 2 / 4) ^ 2 * ∑ j : Fin 6, y j ^ 2 := hfin
    simpa [hyx] using hbound
  have hbase : ∀ (D : ℕ), 1 ≤ D → ∀ (J : Finset (Finset (Fin 6))), Adm J →
      ssnpNorm {(Finset.univ : Finset (Fin 1))} J (Wrd D) ≤ Real.sqrt (5 / 2) := by
    intro D hD J hJ
    have haD : a D ≤ 1 / 2 := by
      have h1 : (1 / 2 : ℝ) ^ D ≤ (1 / 2 : ℝ) ^ 1 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hD
      simpa [a] using h1
    have ha0 : (0 : ℝ) ≤ a D := by
      show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ D
      positivity
    have h2a : 2 * (a D) ^ 2 + 2 ≤ 5 / 2 := by
      have hp : (a D) * (a D) ≤ (1 / 2) * (1 / 2) := mul_le_mul haD haD ha0 (by norm_num)
      have hp' : (a D) * (a D) ≤ 1 / 4 := by linarith [hp]
      linarith [hp']
    have h4val : ((Wrd D) 0 0) ^ 2 + ((Wrd D) 0 2) ^ 2 + ((Wrd D) 0 3) ^ 2
        + ((Wrd D) 0 5) ^ 2 = 2 * (a D) ^ 2 + 2 := by
      simp [Wrd]
      ring
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro c ⟨I, hI, J', hJ', rfl⟩
    have hIuniv : I = (Finset.univ : Finset (Fin 1)) := by simpa using hI
    subst hIuniv
    have htwin : Twin J' := hJ J' hJ'
    have hJsum : ∑ j ∈ J', ((Wrd D) 0 j) ^ 2 ≤ 5 / 2 := by
      have h01 : ((Wrd D) 0 0) ^ 2 = ((Wrd D) 0 1) ^ 2 := by simp [Wrd]
      have h34 : ((Wrd D) 0 3) ^ 2 = ((Wrd D) 0 4) ^ 2 := by simp [Wrd]
      have hres := hsubsum (fun j : Fin 6 => ((Wrd D) 0 j) ^ 2) J'
        (fun j => sq_nonneg _) h01 h34 htwin.1 htwin.2
      linarith [hres, h4val, h2a]
    set A : Matrix ↥(Finset.univ : Finset (Fin 1)) ↥J' ℝ :=
      (Wrd D).submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
        (fun j : ↥J' => (j : Fin 6)) with hA
    refine hop ↥(Finset.univ : Finset (Fin 1)) ↥J' A (Real.sqrt (5 / 2))
      (Real.sqrt_nonneg _) ?_
    intro x hx
    rw [Real.sqrt_le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    have hrow : ∀ (i : ↥(Finset.univ : Finset (Fin 1))) (j : ↥J'), A i j = (Wrd D) 0 (j : Fin 6) := by
      intro i j
      rw [hA, Matrix.submatrix_apply]
      have hz : ((i : Fin 1)) = 0 := Subsingleton.elim ((i : Fin 1)) (0 : Fin 1)
      rw [hz]
    have hstep : ∀ i : ↥(Finset.univ : Finset (Fin 1)),
        (∑ j : ↥J', A i j * x j) ^ 2 ≤ 5 / 2 := by
      intro i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥J')
        (fun j : ↥J' => A i j) (fun j : ↥J' => x j)
      have hsq : ∑ j : ↥J', (A i j) ^ 2 = ∑ j ∈ J', ((Wrd D) 0 j) ^ 2 := by
        trans ∑ j : ↥J', ((Wrd D) 0 (j : Fin 6)) ^ 2
        · exact Finset.sum_congr rfl (fun j _ => by rw [hrow i j])
        · rw [Finset.univ_eq_attach]
          exact Finset.sum_attach (s := J') (f := fun j : Fin 6 => ((Wrd D) 0 j) ^ 2)
      rw [hsq, hx, mul_one] at hcs
      linarith [hcs, hJsum]
    have hfin : ∑ i : ↥(Finset.univ : Finset (Fin 1)), (∑ j : ↥J', A i j * x j) ^ 2
        ≤ ∑ _i : ↥(Finset.univ : Finset (Fin 1)), (5 / 2 : ℝ) :=
      Finset.sum_le_sum (fun i _ => hstep i)
    have hcard : Fintype.card ↥(Finset.univ : Finset (Fin 1)) = 1 := by simp
    have hcard2 : ∑ _i : ↥(Finset.univ : Finset (Fin 1)), (5 / 2 : ℝ) = 5 / 2 := by
      simp [Finset.card_univ, hcard]
    linarith [hfin, hcard2]
  have key : ∀ (k : ℕ) (off : ℕ) (J : Finset (Finset (Fin 6))), Adm J →
      Net.rhoAux (G k off) J ≤
        (∏ j ∈ Finset.range k, (1 + a (off + 1 + j) / 2 + (a (off + 1 + j)) ^ 2 / 4)) *
          Real.sqrt (5 / 2) := by
    intro k
    induction k with
    | zero =>
        intro off J hJ
        rw [Finset.prod_range_zero, one_mul]
        exact hbase (off + 1) (by omega) J hJ
    | succ k ih =>
        intro off J hJ
        have hstep : Net.rhoAux (G (k + 1) off) J =
            ssnpNorm (admissibleIdx (Wref (off + 1)) (bref (off + 1))) J (Wref (off + 1)) *
              Net.rhoAux (G k (off + 1))
                (admissibleIdx (Wref (off + 1)) (bref (off + 1))) := rfl
        rw [hstep]
        have hL : ssnpNorm (admissibleIdx (Wref (off + 1)) (bref (off + 1))) J (Wref (off + 1))
            ≤ 1 + a (off + 1) / 2 + (a (off + 1)) ^ 2 / 4 :=
          hlayer (off + 1) (by omega) J hJ
        have hJ' : Adm (admissibleIdx (Wref (off + 1)) (bref (off + 1))) :=
          htwin 6 (Wref (off + 1)) (bref (off + 1)) (hpair_ref (off + 1)).1
            (hpair_ref (off + 1)).2
        have hR := ih (off + 1) (admissibleIdx (Wref (off + 1)) (bref (off + 1))) hJ'
        have hRn : (0 : ℝ) ≤ Net.rhoAux (G k (off + 1))
            (admissibleIdx (Wref (off + 1)) (bref (off + 1))) :=
          hrho 6 k (G k (off + 1)) (admissibleIdx (Wref (off + 1)) (bref (off + 1)))
        have hfac : (0 : ℝ) ≤ 1 + a (off + 1) / 2 + (a (off + 1)) ^ 2 / 4 := by
          have h1 : (0 : ℝ) ≤ a (off + 1) := by
            show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (off + 1)
            positivity
          nlinarith [h1, sq_nonneg (a (off + 1))]
        have hmul : ssnpNorm (admissibleIdx (Wref (off + 1)) (bref (off + 1))) J (Wref (off + 1)) *
              Net.rhoAux (G k (off + 1)) (admissibleIdx (Wref (off + 1)) (bref (off + 1)))
            ≤ (1 + a (off + 1) / 2 + (a (off + 1)) ^ 2 / 4) *
              ((∏ j ∈ Finset.range k,
                (1 + a (off + 1 + 1 + j) / 2 + (a (off + 1 + 1 + j)) ^ 2 / 4)) *
                Real.sqrt (5 / 2)) :=
          mul_le_mul hL hR hRn hfac
        have hshift : (∏ j ∈ Finset.range k,
              (1 + a (off + 1 + 1 + j) / 2 + (a (off + 1 + 1 + j)) ^ 2 / 4))
            = (∏ j ∈ Finset.range k,
              (1 + a (off + 1 + (j + 1)) / 2 + (a (off + 1 + (j + 1))) ^ 2 / 4)) := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          rw [show off + 1 + 1 + j = off + 1 + (j + 1) from by omega]
        have hgoal : (1 + a (off + 1) / 2 + (a (off + 1)) ^ 2 / 4) *
              ((∏ j ∈ Finset.range k,
                (1 + a (off + 1 + 1 + j) / 2 + (a (off + 1 + 1 + j)) ^ 2 / 4)) *
                Real.sqrt (5 / 2))
            = (∏ j ∈ Finset.range (k + 1),
                (1 + a (off + 1 + j) / 2 + (a (off + 1 + j)) ^ 2 / 4)) * Real.sqrt (5 / 2) := by
          rw [Finset.prod_range_succ', hshift]
          ring
        linarith [hmul, hgoal]
  have hprod : ∀ (off k : ℕ),
      (∏ j ∈ Finset.range k,
        (1 + a (off + 1 + j) / 2 + (a (off + 1 + j)) ^ 2 / 4)) ≤ 7 / 4 := by
    have hpoly : ∀ u : ℝ, 0 ≤ u → (1 - u) * (1 + u / 2 + u ^ 2 / 4) ≤ 1 - u / 2 := by
      intro u hu
      have h1 : (0 : ℝ) ≤ u ^ 2 * (1 + u) := mul_nonneg (sq_nonneg u) (by linarith)
      have hid : (1 - u) * (1 + u / 2 + u ^ 2 / 4) = 1 - u / 2 - (u ^ 2 * (1 + u)) / 4 := by
        ring
      rw [hid]
      linarith [h1]
    have hdouble : ∀ (n : ℕ), a (n + 1) = a n / 2 := by
      intro n
      show (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n / 2
      rw [pow_succ]
      ring
    have hale : ∀ (m n : ℕ), m ≤ n → a n ≤ a m := by
      intro m n hmn
      show (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ m
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn
    have haux : ∀ (n : ℕ),
        (∏ j ∈ Finset.range (n + 1),
          (1 + a (j + 1) / 2 + (a (j + 1)) ^ 2 / 4)) ≤ 7 / 4 * (1 - a (n + 2)) := by
      intro n
      induction n with
      | zero =>
        rw [Finset.prod_range_succ]
        simp only [Finset.prod_range_zero, one_mul]
        show (1 + a 1 / 2 + (a 1) ^ 2 / 4) ≤ 7 / 4 * (1 - a 2)
        show (1 + (1 / 2 : ℝ) ^ 1 / 2 + ((1 / 2 : ℝ) ^ 1) ^ 2 / 4)
          ≤ 7 / 4 * (1 - (1 / 2 : ℝ) ^ 2)
        norm_num
      | succ n ih =>
        rw [Finset.prod_range_succ]
        have hnn : (0 : ℝ) ≤ a (n + 2) := by
          show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 2)
          positivity
        have hgnn : (0 : ℝ) ≤ 1 + a (n + 2) / 2 + (a (n + 2)) ^ 2 / 4 := by
          linarith [hnn, sq_nonneg (a (n + 2))]
        have hstep : (7 / 4 * (1 - a (n + 2))) * (1 + a (n + 2) / 2 + (a (n + 2)) ^ 2 / 4)
            ≤ 7 / 4 * (1 - a (n + 2) / 2) := by
          have hp := hpoly (a (n + 2)) hnn
          calc (7 / 4 * (1 - a (n + 2))) * (1 + a (n + 2) / 2 + (a (n + 2)) ^ 2 / 4)
              = 7 / 4 * ((1 - a (n + 2)) * (1 + a (n + 2) / 2 + (a (n + 2)) ^ 2 / 4)) := by
                ring
            _ ≤ 7 / 4 * (1 - a (n + 2) / 2) :=
                mul_le_mul_of_nonneg_left hp (by norm_num)
        calc (∏ j ∈ Finset.range (n + 1), (1 + a (j + 1) / 2 + (a (j + 1)) ^ 2 / 4))
              * (1 + a (n + 1 + 1) / 2 + (a (n + 1 + 1)) ^ 2 / 4)
            ≤ (7 / 4 * (1 - a (n + 2))) * (1 + a (n + 2) / 2 + (a (n + 2)) ^ 2 / 4) :=
              mul_le_mul_of_nonneg_right ih hgnn
          _ ≤ 7 / 4 * (1 - a (n + 2) / 2) := hstep
          _ = 7 / 4 * (1 - a (n + 1 + 2)) := by
              have hrel : a (n + 1 + 2) = a (n + 2) / 2 := by
                have hidx : n + 1 + 2 = (n + 2) + 1 := by omega
                rw [hidx]
                exact hdouble (n + 2)
              rw [hrel]
    intro off k
    have hle2 : ∀ j ∈ Finset.range k,
        (0 : ℝ) ≤ 1 + a (off + 1 + j) / 2 + (a (off + 1 + j)) ^ 2 / 4 := by
      intro j hj
      have h3 : (0 : ℝ) ≤ a (off + 1 + j) := by
        show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (off + 1 + j)
        positivity
      linarith [h3, sq_nonneg (a (off + 1 + j))]
    have hstep2 : ∀ t s : ℝ, 0 ≤ t → t ≤ s →
        1 + t / 2 + t ^ 2 / 4 ≤ 1 + s / 2 + s ^ 2 / 4 := by
      intro t s ht hts
      have h5 : (0 : ℝ) ≤ s - t := by linarith
      have h6 : (0 : ℝ) ≤ 1 / 2 + (s + t) / 4 := by linarith
      have h7 : (0 : ℝ) ≤ (s - t) * (1 / 2 + (s + t) / 4) := mul_nonneg h5 h6
      have hid : (1 + s / 2 + s ^ 2 / 4) - (1 + t / 2 + t ^ 2 / 4)
          = (s - t) * (1 / 2 + (s + t) / 4) := by ring
      linarith [hid, h7]
    have hle : ∀ j ∈ Finset.range k,
        1 + a (off + 1 + j) / 2 + (a (off + 1 + j)) ^ 2 / 4
          ≤ 1 + a (j + 1) / 2 + (a (j + 1)) ^ 2 / 4 := by
      intro j hj
      have h1 : j + 1 ≤ off + 1 + j := by omega
      have h3 : (0 : ℝ) ≤ a (off + 1 + j) := by
        show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (off + 1 + j)
        positivity
      exact hstep2 (a (off + 1 + j)) (a (j + 1)) h3 (hale (j + 1) (off + 1 + j) h1)
    have hmono : (∏ j ∈ Finset.range k,
          (1 + a (off + 1 + j) / 2 + (a (off + 1 + j)) ^ 2 / 4))
        ≤ (∏ j ∈ Finset.range k, (1 + a (j + 1) / 2 + (a (j + 1)) ^ 2 / 4)) :=
      Finset.prod_le_prod hle2 hle
    have hfin : (∏ j ∈ Finset.range k,
        (1 + a (j + 1) / 2 + (a (j + 1)) ^ 2 / 4)) ≤ 7 / 4 := by
      cases k with
      | zero =>
        rw [Finset.prod_range_zero]
        norm_num
      | succ k =>
        have h1 := haux k
        have h3 : (0 : ℝ) ≤ a (k + 2) := by
          show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 2)
          positivity
        have h2 : 7 / 4 * (1 - a (k + 2)) ≤ 7 / 4 := by linarith [h3]
        exact le_trans h1 h2
    exact le_trans hmono hfin
  have hsqrt : Real.sqrt (5 / 2) ≤ 8 / 5 := by
    have h1 : Real.sqrt (5 / 2) ≤ Real.sqrt ((8 / 5) ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 5)] at h1
    exact h1
  have hmain : Net.rhoAux (G C 0) (admissibleIdx Wini bini) ≤ 3 := by
    have h1 := key C 0 (admissibleIdx Wini bini) (htwin 3 Wini bini hpair_ini.1 hpair_ini.2)
    have h2 := hprod 0 C
    refine le_trans h1 ?_
    have h4 : (∏ j ∈ Finset.range C,
        (1 + a (0 + 1 + j) / 2 + (a (0 + 1 + j)) ^ 2 / 4)) *
        Real.sqrt (5 / 2) ≤ (7 / 4) * (8 / 5) :=
      mul_le_mul h2 hsqrt (Real.sqrt_nonneg _) (by norm_num)
    linarith [h4]
  rw [hNchG]
  exact hmain
  /- @proof-region region.target-node.session.2ac61925af63a928 end -/

end Statlib.Imported

