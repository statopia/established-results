import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3001112230_bb0eece8_e2a33d3f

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
theorem statopia_math_node_2635067395_5a728194 : ∀ (m1 mpre ncols : ℕ) (hm1 : 1 ≤ m1) (hmpre : 1 ≤ mpre) (hn : ncols = mpre + 1)
    (Wpre : Matrix (Fin 1) (Fin mpre) ℝ) (bpre : Fin 1 → ℝ)
    (W1 : Matrix (Fin m1) (Fin 2) ℝ) (b1 : Fin m1 → ℝ)
    (Wb : Matrix (Fin m1) (Fin ncols) ℝ) (bb : Fin m1 → ℝ)
    (hWb : Wb = fun (i : Fin m1) (j : Fin ncols) =>
      ∑ k : Fin 2, W1 i k *
        (if (k : ℕ) = 0 then
          (if h : (j : ℕ) < mpre then Wpre 0 ⟨(j : ℕ), h⟩ else 0)
        else
          (if (j : ℕ) = mpre then (1 : ℝ) else 0)))
    (hbb : bb = fun (i : Fin m1) => W1 i ⟨0, by omega⟩ * bpre 0 + b1 i),
    ssnpNorm (admissibleIdx Wb bb) ((Finset.univ : Finset (Fin ncols)).powerset) Wb ≤
      max 1 (opNormSpectral Wpre) *
        max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by
  /- @proof-region region.target-node.session.1a1ba7202cbe3f28 begin -/
  intro m1 mpre ncols hm1 hmpre hn Wpre bpre W1 b1 Wb bb hWb hbb
  subst hn
  classical
  let R' : Matrix (Fin 2) (Fin (mpre + 1)) ℝ := fun k j =>
    if (k : ℕ) = 0 then (if h : (j : ℕ) < mpre then Wpre 0 ⟨(j : ℕ), h⟩ else 0)
    else (if (j : ℕ) = mpre then (1 : ℝ) else 0)
  let bR' : Fin 2 → ℝ := fun k => if (k : ℕ) = 0 then bpre 0 else 0
  have hWb' : Wb = fun i j => ∑ k : Fin 2, W1 i k * R' k j := hWb
  have hlast0 : R' 0 (Fin.last mpre) = 0 := by
    simp [R', Fin.last]
  have hlast1 : R' 1 (Fin.last mpre) = 1 := by
    simp [R', Fin.last]
  have hbb' : bb = fun i => (∑ k : Fin 2, W1 i k * bR' k) + b1 i := by
    rw [hbb]
    funext i
    have hsum : (∑ k : Fin 2, W1 i k * bR' k) = W1 i (0 : Fin 2) * bpre 0 := by
      rw [Fin.sum_univ_two]
      simp [bR']
    have hfin : (⟨0, by omega⟩ : Fin 2) = 0 := Fin.ext rfl
    rw [hsum, hfin]
  have hcover : ∀ Jc ∈ (Finset.univ : Finset (Fin (mpre + 1))).powerset,
      ∃ Jb ∈ ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2))),
        Jb ∈ admissibleIdx R' bR' ∧
          ({k : Fin 2 | ∃ j ∈ Jc, R' k j ≠ 0} : Set (Fin 2)) ⊆ (Jb : Set (Fin 2)) := by
    intro Jc _
    refine ⟨Finset.univ, by simp, ?_, ?_⟩
    · unfold admissibleIdx
      rw [Finset.mem_filter]
      refine ⟨by simp, ?_⟩
      intro i _ j _ hij hneg
      have hcoord : R' i (Fin.last mpre) = -(R' j (Fin.last mpre)) := by
        have h1 := congrArg (fun p : (Fin (mpre + 1) → ℝ) × ℝ => p.1 (Fin.last mpre)) hneg
        simpa using h1
      fin_cases i <;> fin_cases j <;> simp_all [hlast0, hlast1]
    · intro k _
      simp
  have hbound2 : ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1
      ≤ ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1 := le_refl _
  have hbdd : ∀ {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ),
      BddAbove {d : ℝ | ∃ x : Fin c → ℝ, (∑ j, x j ^ 2) = 1 ∧
        d = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro r c A
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro d ⟨x, hx, rfl⟩
    apply Real.sqrt_le_sqrt
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin c)) (fun j => A i j) x
      _ = ∑ i, ∑ j, A i j ^ 2 := by rw [hx]; simp
  have hunit : ∀ {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℝ) (x : Fin c → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro r c A x hx
    exact le_csSup (hbdd A) ⟨x, hx, rfl⟩
  have hrow : ∑ j : Fin mpre, (Wpre 0 j) ^ 2 ≤ (opNormSpectral Wpre) ^ 2 := by
    have hR0 : (0 : ℝ) ≤ ∑ j : Fin mpre, (Wpre 0 j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    rcases eq_or_lt_of_le hR0 with hR | hR
    · rw [← hR]; exact sq_nonneg _
    · set s : ℝ := Real.sqrt (∑ j : Fin mpre, (Wpre 0 j) ^ 2) with hsdef
      have hs2 : s ^ 2 = ∑ j : Fin mpre, (Wpre 0 j) ^ 2 := by
        rw [hsdef]; exact Real.sq_sqrt hR0
      have hs0 : (0 : ℝ) ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
      have hsne : s ≠ 0 := by
        intro h0
        rw [h0] at hs2
        have h1 : (0 : ℝ) = ∑ j : Fin mpre, (Wpre 0 j) ^ 2 := by rw [← hs2]; norm_num
        linarith
      have hv1 : (∑ j : Fin mpre, (Wpre 0 j / s) ^ 2) = 1 := by
        have hterm : ∀ j : Fin mpre, (Wpre 0 j / s) ^ 2 = (Wpre 0 j) ^ 2 / s ^ 2 := by
          intro j; rw [div_pow]
        rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div, ← hs2]
        exact div_self (by rw [pow_two]; exact mul_ne_zero hsne hsne)
      have hdot : (∑ j : Fin mpre, Wpre 0 j * (Wpre 0 j / s)) = s := by
        have hterm : ∀ j : Fin mpre, Wpre 0 j * (Wpre 0 j / s) = (Wpre 0 j) ^ 2 / s := by
          intro j; ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div, ← hs2]
        first | (field_simp; ring) | field_simp
      have hbound := hunit Wpre (fun j : Fin mpre => Wpre 0 j / s) hv1
      have hsingle : (∑ j : Fin mpre, Wpre 0 j * (Wpre 0 j / s)) ^ 2
          ≤ ∑ i : Fin 1, (∑ j, Wpre i j * (Wpre 0 j / s)) ^ 2 := by
        have h := Finset.single_le_sum (s := Finset.univ)
          (f := fun i : Fin 1 => (∑ j, Wpre i j * (Wpre 0 j / s)) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 1))
        simpa using h
      have hle_s : s ≤ Real.sqrt (∑ i : Fin 1, (∑ j, Wpre i j * (Wpre 0 j / s)) ^ 2) := by
        rw [Real.le_sqrt hs0 (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
        have hdot2 : s ^ 2 = (∑ j : Fin mpre, Wpre 0 j * (Wpre 0 j / s)) ^ 2 := by rw [hdot]
        rw [hdot2]
        exact hsingle
      have hsle : s ≤ opNormSpectral Wpre := le_trans hle_s hbound
      have hσ0 : (0 : ℝ) ≤ opNormSpectral Wpre := le_trans hs0 hsle
      nlinarith [hsle, hs2, hs0, hσ0]
  have hbound1 : ssnpNorm (admissibleIdx R' bR') ((Finset.univ : Finset (Fin (mpre + 1))).powerset) R'
      ≤ max 1 (opNormSpectral Wpre) := by
    have hδ0 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) := le_trans zero_le_one (le_max_left 1 _)
    have hσ0 : (0 : ℝ) ≤ opNormSpectral Wpre := by
      apply Real.sSup_nonneg
      rintro d ⟨x, hx, rfl⟩
      exact Real.sqrt_nonneg _
    have hσ2 : (opNormSpectral Wpre) ^ 2 ≤ (max 1 (opNormSpectral Wpre)) ^ 2 := by
      nlinarith [hσ0, le_max_right 1 (opNormSpectral Wpre)]
    have h1δ : (1 : ℝ) ≤ (max 1 (opNormSpectral Wpre)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ max 1 (opNormSpectral Wpre) := le_max_left 1 _
      nlinarith [h1]
    apply Real.sSup_le _ hδ0
    rintro c ⟨I, hI, J, hJ, rfl⟩
    apply Real.sSup_le _ hδ0
    rintro d ⟨x, hx, rfl⟩
    simp only [Matrix.submatrix_apply]
    have hcore : (∑ i : ↥I, (∑ j : ↥J, R' (i : Fin 2) (j : Fin (mpre + 1)) * x j) ^ 2)
        ≤ (max 1 (opNormSpectral Wpre)) ^ 2 := by
      let u : Fin 2 → ℝ := fun k => ∑ j : ↥J, R' k (j : Fin (mpre + 1)) * x j
      let x0 : ↥J → ℝ := fun j => if ((j : Fin (mpre + 1)) : ℕ) < mpre then x j else 0
      let x1 : ↥J → ℝ := fun j => if ((j : Fin (mpre + 1)) : ℕ) = mpre then x j else 0
      have hstep1 : (∑ i : ↥I, (u (i : Fin 2)) ^ 2) ≤ u 0 ^ 2 + u 1 ^ 2 := by
        have h1 : (∑ i : ↥I, (u (i : Fin 2)) ^ 2) = ∑ k ∈ I, (u k) ^ 2 := by
          rw [Finset.univ_eq_attach]
          exact Finset.sum_attach I (fun k : Fin 2 => (u k) ^ 2)
        rw [h1]
        calc ∑ k ∈ I, (u k) ^ 2 ≤ ∑ k ∈ (Finset.univ : Finset (Fin 2)), (u k) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intro z _ _; exact sq_nonneg _)
          _ = u 0 ^ 2 + u 1 ^ 2 := by rw [Fin.sum_univ_two]
      have hu0 : u 0 = ∑ j : ↥J, R' 0 (j : Fin (mpre + 1)) * x0 j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : ((j : Fin (mpre + 1)) : ℕ) < mpre
        · simp [x0, h]
        · have hz : R' 0 ((j : Fin (mpre + 1))) = 0 := by simp [R', h]
          simp [x0, h, hz]
      have hu1 : u 1 = ∑ j : ↥J, R' 1 (j : Fin (mpre + 1)) * x1 j := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : ((j : Fin (mpre + 1)) : ℕ) = mpre
        · simp [x1, h]
        · have hz : R' 1 ((j : Fin (mpre + 1))) = 0 := by simp [R', h]
          simp [x1, h, hz]
      have hmass : (∑ j : ↥J, (x0 j) ^ 2) + (∑ j : ↥J, (x1 j) ^ 2) = 1 := by
        rw [← Finset.sum_add_distrib]
        have hpt : ∀ j : ↥J, (x0 j) ^ 2 + (x1 j) ^ 2 = (x j) ^ 2 := by
          intro j
          have hle : ((j : Fin (mpre + 1)) : ℕ) ≤ mpre :=
            Nat.lt_succ_iff.mp (j : Fin (mpre + 1)).isLt
          rcases lt_or_eq_of_le hle with h | h
          · have h' : ¬ (((j : Fin (mpre + 1)) : ℕ) = mpre) := by omega
            simp [x0, x1, h, h']
          · have h' : ¬ (((j : Fin (mpre + 1)) : ℕ) < mpre) := by omega
            simp [x0, x1, h, h']
        rw [Finset.sum_congr rfl (fun j _ => hpt j)]
        exact hx
      have hu0sq : (u 0) ^ 2
          ≤ (∑ j : ↥J, (R' 0 (j : Fin (mpre + 1))) ^ 2) * (∑ j : ↥J, (x0 j) ^ 2) := by
        rw [hu0]
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥J)
          (fun j => R' 0 (j : Fin (mpre + 1))) x0
      have hu1sq : (u 1) ^ 2
          ≤ (∑ j : ↥J, (R' 1 (j : Fin (mpre + 1))) ^ 2) * (∑ j : ↥J, (x1 j) ^ 2) := by
        rw [hu1]
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ↥J)
          (fun j => R' 1 (j : Fin (mpre + 1))) x1
      have hr0 : (∑ j : ↥J, (R' 0 (j : Fin (mpre + 1))) ^ 2)
          ≤ (max 1 (opNormSpectral Wpre)) ^ 2 := by
        have h1 : (∑ j : ↥J, (R' 0 (j : Fin (mpre + 1))) ^ 2) ≤ ∑ j : Fin (mpre + 1), (R' 0 j) ^ 2 := by
          rw [Finset.univ_eq_attach]
          refine le_trans (le_of_eq (Finset.sum_attach J (fun k : Fin (mpre + 1) => (R' 0 k) ^ 2))) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intro z _ _; exact sq_nonneg _)
        refine le_trans h1 ?_
        rw [Fin.sum_univ_castSucc]
        have hl : (R' 0 (Fin.last mpre)) ^ 2 = 0 := by rw [hlast0]; ring
        rw [hl, add_zero]
        refine le_trans (le_of_eq ?_) (le_trans hrow hσ2)
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have hcond : ((Fin.castSucc j : Fin (mpre + 1)) : ℕ) < mpre := j.isLt
        have h1' : R' 0 (Fin.castSucc j)
            = Wpre 0 ⟨((Fin.castSucc j : Fin (mpre + 1)) : ℕ), hcond⟩ := by
          simp [R', hcond]
        have h2' : (⟨((Fin.castSucc j : Fin (mpre + 1)) : ℕ), hcond⟩ : Fin mpre) = j := Fin.ext rfl
        rw [h1', h2']
      have hr1 : (∑ j : ↥J, (R' 1 (j : Fin (mpre + 1))) ^ 2) ≤ 1 := by
        have h1 : (∑ j : ↥J, (R' 1 (j : Fin (mpre + 1))) ^ 2) ≤ ∑ j : Fin (mpre + 1), (R' 1 j) ^ 2 := by
          rw [Finset.univ_eq_attach]
          refine le_trans (le_of_eq (Finset.sum_attach J (fun k : Fin (mpre + 1) => (R' 1 k) ^ 2))) ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intro z _ _; exact sq_nonneg _)
        refine le_trans h1 ?_
        rw [Fin.sum_univ_castSucc]
        have hl : (R' 1 (Fin.last mpre)) ^ 2 = 1 := by rw [hlast1]; ring
        rw [hl]
        have hz : (∑ j : Fin mpre, (R' 1 (Fin.castSucc j)) ^ 2) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have hjne : ¬ ((j : ℕ) = mpre) := by
            have := j.isLt
            omega
          simp [R', hjne]
        rw [hz, zero_add]
      have hA0 : (0 : ℝ) ≤ ∑ j : ↥J, (x0 j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hB0 : (0 : ℝ) ≤ ∑ j : ↥J, (x1 j) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hlt1 : (u 0) ^ 2 + (u 1) ^ 2
          ≤ (max 1 (opNormSpectral Wpre)) ^ 2 * (∑ j : ↥J, (x0 j) ^ 2)
            + (max 1 (opNormSpectral Wpre)) ^ 2 * (∑ j : ↥J, (x1 j) ^ 2) := by
        have h2 : (∑ j : ↥J, (R' 0 (j : Fin (mpre + 1))) ^ 2) * (∑ j : ↥J, (x0 j) ^ 2)
            ≤ (max 1 (opNormSpectral Wpre)) ^ 2 * (∑ j : ↥J, (x0 j) ^ 2) :=
          mul_le_mul_of_nonneg_right hr0 hA0
        have h3 : (∑ j : ↥J, (R' 1 (j : Fin (mpre + 1))) ^ 2) * (∑ j : ↥J, (x1 j) ^ 2)
            ≤ 1 * (∑ j : ↥J, (x1 j) ^ 2) := mul_le_mul_of_nonneg_right hr1 hB0
        have h4 : (1 : ℝ) * (∑ j : ↥J, (x1 j) ^ 2)
            ≤ (max 1 (opNormSpectral Wpre)) ^ 2 * (∑ j : ↥J, (x1 j) ^ 2) :=
          mul_le_mul_of_nonneg_right h1δ hB0
        linarith [hu0sq, hu1sq, h2, h3, h4]
      have hfin : (max 1 (opNormSpectral Wpre)) ^ 2 * (∑ j : ↥J, (x0 j) ^ 2)
            + (max 1 (opNormSpectral Wpre)) ^ 2 * (∑ j : ↥J, (x1 j) ^ 2)
          = (max 1 (opNormSpectral Wpre)) ^ 2 := by
        rw [← mul_add, hmass, mul_one]
      linarith [hstep1, hlt1, hfin]
    have hS0 : (0 : ℝ) ≤ ∑ i : ↥I, (∑ j : ↥J, R' (i : Fin 2) (j : Fin (mpre + 1)) * x j) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hnon : (0 : ℝ)
        ≤ Real.sqrt (∑ i : ↥I, (∑ j : ↥J, R' (i : Fin 2) (j : Fin (mpre + 1)) * x j) ^ 2) :=
      Real.sqrt_nonneg _
    have hsq : (Real.sqrt (∑ i : ↥I, (∑ j : ↥J, R' (i : Fin 2) (j : Fin (mpre + 1)) * x j) ^ 2)) ^ 2
        = ∑ i : ↥I, (∑ j : ↥J, R' (i : Fin 2) (j : Fin (mpre + 1)) * x j) ^ 2 :=
      Real.sq_sqrt hS0
    nlinarith [hnon, hsq, hcore, hδ0]
  have hW21 : ∀ (i : Fin m1) (j : Fin (mpre + 1)), Wb i j = ∑ k : Fin 2, W1 i k * R' k j := by
    intro i j
    rw [hWb']
  have hb21 : ∀ i : Fin m1, bb i = (∑ k : Fin 2, W1 i k * bR' k) + b1 i := by
    intro i
    rw [hbb']
  have hmain : ssnpNorm (admissibleIdx Wb bb) ((Finset.univ : Finset (Fin (mpre + 1))).powerset) Wb
      ≤ (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) *
          max 1 (opNormSpectral Wpre) :=
    statopia_math_node_3001112230_bb0eece8 m1 2 (mpre + 1) W1 b1 R' bR' Wb bb hW21 hb21
      ((Finset.univ : Finset (Fin (mpre + 1))).powerset)
      ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2)))
      (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1)
      (max 1 (opNormSpectral Wpre)) hcover hbound2 hbound1
  have hle : (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) *
        max 1 (opNormSpectral Wpre)
      ≤ max 1 (opNormSpectral Wpre) *
          max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by
    have h0 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) := le_trans zero_le_one (le_max_left 1 _)
    calc (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) *
          max 1 (opNormSpectral Wpre)
        ≤ max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) *
            max 1 (opNormSpectral Wpre) :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) h0
      _ = max 1 (opNormSpectral Wpre) *
          max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by ring
  exact le_trans hmain hle
  /- @proof-region region.target-node.session.1a1ba7202cbe3f28 end -/

end Statlib.Imported

