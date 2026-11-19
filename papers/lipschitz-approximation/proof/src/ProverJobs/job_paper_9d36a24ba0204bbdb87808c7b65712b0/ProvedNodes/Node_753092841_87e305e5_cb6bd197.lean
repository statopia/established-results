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
theorem statopia_math_node_753092841_87e305e5 : ∀ (m1 mpre : ℕ) (hm1 : 1 ≤ m1) (hmpre : 1 ≤ mpre)
    (Wpre : Matrix (Fin 1) (Fin mpre) ℝ) (bpre : Fin 1 → ℝ)
    (W1 : Matrix (Fin m1) (Fin 2) ℝ) (b1 : Fin m1 → ℝ),
    let Ki : Fin (2 * mpre) → Fin 2 × Fin mpre :=
      fun j => (finProdFinEquiv (m := 2) (n := mpre)).symm j
    let R : Matrix (Fin 2) (Fin (2 * mpre)) ℝ :=
      fun k j => if (Ki j).1 = k then Wpre 0 (Ki j).2 else 0
    let W : Matrix (Fin m1) (Fin (2 * mpre)) ℝ :=
      fun i j => ∑ k : Fin 2, W1 i k * R k j
    let bW : Fin m1 → ℝ :=
      fun i => (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
    ssnpNorm (admissibleIdx W bW) ((Finset.univ : Finset (Fin (2 * mpre))).powerset) W ≤
      max 1 (opNormSpectral Wpre) *
        max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by
  /- @proof-region region.target-node.session.75efba822e5480a9 begin -/
  intro m1 mpre hm1 hmpre Wpre bpre W1 b1
  classical
  let e : Fin (2 * mpre) ≃ Fin 2 × Fin mpre := (finProdFinEquiv (m := 2) (n := mpre)).symm
  let Ki : Fin (2 * mpre) → Fin 2 × Fin mpre := fun j => e j
  let R : Matrix (Fin 2) (Fin (2 * mpre)) ℝ := fun k j => if (Ki j).1 = k then Wpre 0 (Ki j).2 else 0
  let W : Matrix (Fin m1) (Fin (2 * mpre)) ℝ := fun i j => ∑ k : Fin 2, W1 i k * R k j
  let bW : Fin m1 → ℝ := fun i => (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
  show ssnpNorm (admissibleIdx W bW) ((Finset.univ : Finset (Fin (2 * mpre))).powerset) W
      ≤ max 1 (opNormSpectral Wpre) * max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1)
  set σ : ℝ := opNormSpectral Wpre with hσ
  set r1 : ℝ := ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1 with hr1
  have hop_nonneg : ∀ {ι κ : Sort 1} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ), 0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    unfold opNormSpectral
    refine Real.sSup_nonneg ?_
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hsq_bound : ∀ {ι κ : Sort 1} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A x hx
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
      _ = ∑ i, ∑ j, A i j ^ 2 := by rw [hx]; simp
  have hop_bdd : ∀ {ι κ : Sort 1} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ _ _ A
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    exact hsq_bound A x hx
  have hop_member : ∀ {ι κ : Sort 1} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro ι κ _ _ A x hx
    exact le_csSup (hop_bdd A) ⟨x, hx, rfl⟩
  have hop_scale : ∀ {ι κ : Sort 1} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A * Real.sqrt (∑ j, x j ^ 2) := by
    intro ι κ _ _ A x
    set s : ℝ := Real.sqrt (∑ j, x j ^ 2) with hs
    by_cases hs0 : s = 0
    · have hsum : ∑ j, x j ^ 2 = 0 := by
        have h2 : s ^ 2 = ∑ j, x j ^ 2 := by
          rw [hs, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))]
        rw [← h2, hs0]
        ring
      have hx0 : ∀ j, x j = 0 := by
        intro j
        have h1 : x j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))).mp hsum j (Finset.mem_univ j)
        exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp h1
      have hL : (∑ i, (∑ j, A i j * x j) ^ 2) = 0 := by simp [hx0]
      rw [hL, hs0]
      simp
    · have hs2 : s ^ 2 = ∑ j, x j ^ 2 := by
        rw [hs, Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))]
      have hunit : ∑ j, (x j / s) ^ 2 = 1 := by
        calc ∑ j, (x j / s) ^ 2 = ∑ j, x j ^ 2 / s ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [div_pow]
          _ = (∑ j, x j ^ 2) / s ^ 2 := (Finset.sum_div Finset.univ (fun j => x j ^ 2) (s ^ 2)).symm
          _ = 1 := by rw [← hs2, div_self (pow_ne_zero 2 hs0)]
      have hkey : ∀ i, (∑ j, A i j * x j) = s * ∑ j, A i j * (x j / s) := by
        intro i
        have hterm : ∀ j : κ, A i j * x j = s * (A i j * (x j / s)) := by
          intro j
          field_simp
        calc ∑ j, A i j * x j = ∑ j, s * (A i j * (x j / s)) := Finset.sum_congr rfl fun j _ => hterm j
          _ = s * ∑ j, A i j * (x j / s) := (Finset.mul_sum Finset.univ (fun j => A i j * (x j / s)) s).symm
      have hsq2 : ∑ i, (∑ j, A i j * x j) ^ 2 = s ^ 2 * ∑ i, (∑ j, A i j * (x j / s)) ^ 2 := by
        calc ∑ i, (∑ j, A i j * x j) ^ 2
            = ∑ i, (s * ∑ j, A i j * (x j / s)) ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hkey i]
          _ = ∑ i, s ^ 2 * (∑ j, A i j * (x j / s)) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [mul_pow]
          _ = s ^ 2 * ∑ i, (∑ j, A i j * (x j / s)) ^ 2 := (Finset.mul_sum Finset.univ (fun i => (∑ j, A i j * (x j / s)) ^ 2) (s ^ 2)).symm
      have hmem : Real.sqrt (∑ i, (∑ j, A i j * (x j / s)) ^ 2) ≤ opNormSpectral A :=
        hop_member A (fun j => x j / s) hunit
      have hsnn : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
      calc Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)
          = Real.sqrt (s ^ 2 * ∑ i, (∑ j, A i j * (x j / s)) ^ 2) := by rw [hsq2]
        _ = s * Real.sqrt (∑ i, (∑ j, A i j * (x j / s)) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hsnn]
        _ ≤ s * opNormSpectral A := mul_le_mul_of_nonneg_left hmem hsnn
        _ = opNormSpectral A * Real.sqrt (∑ j, x j ^ 2) := by rw [hs]; ring
  have hop_mul : ∀ {ι κ ν : Sort 1} [Fintype ι] [Fintype κ] [Fintype ν]
      (A : Matrix ι κ ℝ) (B : Matrix κ ν ℝ),
      opNormSpectral (A * B) ≤ opNormSpectral A * opNormSpectral B := by
    intro ι κ ν _ _ _ A B
    unfold opNormSpectral
    refine Real.sSup_le ?_ (mul_nonneg (hop_nonneg A) (hop_nonneg B))
    rintro c ⟨x, hx, rfl⟩
    have h1 : ∀ i, (∑ j, (A * B) i j * x j) = ∑ k, A i k * (∑ j, B k j * x j) := by
      intro i
      calc ∑ j, (A * B) i j * x j
          = ∑ j, (∑ k, A i k * B k j) * x j := by simp only [Matrix.mul_apply]
        _ = ∑ j, ∑ k, (A i k * B k j) * x j := by simp only [Finset.sum_mul]
        _ = ∑ k, ∑ j, (A i k * B k j) * x j := by
            rw [Finset.sum_comm]
        _ = ∑ k, A i k * ∑ j, B k j * x j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
    have hy : Real.sqrt (∑ k, (∑ j, B k j * x j) ^ 2) ≤ opNormSpectral B := hop_member B x hx
    calc Real.sqrt (∑ i, (∑ j, (A * B) i j * x j) ^ 2)
        = Real.sqrt (∑ i, (∑ k, A i k * (∑ j, B k j * x j)) ^ 2) := by simp only [h1]
      _ ≤ opNormSpectral A * Real.sqrt (∑ k, (∑ j, B k j * x j) ^ 2) := hop_scale A _
      _ ≤ opNormSpectral A * opNormSpectral B := mul_le_mul_of_nonneg_left hy (hop_nonneg A)
  have hop_sub_le : ∀ {ι κ : Sort 1} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (I : Finset ι) (J : Finset κ),
      opNormSpectral (A.submatrix (fun i : ↥I => (i : ι)) (fun j : ↥J => (j : κ))) ≤ opNormSpectral A := by
    intro ι κ _ _ A I J
    unfold opNormSpectral
    refine Real.sSup_le ?_ (hop_nonneg A)
    rintro c ⟨y, hy, rfl⟩
    simp only [Matrix.submatrix_apply]
    set x : κ → ℝ := fun k => if h : k ∈ J then y ⟨k, h⟩ else 0 with hx
    have hxunit : ∑ k : κ, x k ^ 2 = 1 := by
      have e1 : ∑ k : κ, x k ^ 2 = ∑ k ∈ J, x k ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ J) ?_).symm
        intro k _ hk
        rw [hx]
        simp [hk]
      rw [e1]
      have e2 : ∑ k ∈ J, x k ^ 2 = ∑ j : ↥J, y j ^ 2 := by
        rw [← Finset.sum_coe_sort J (fun k => x k ^ 2)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hx]
        simp
      rw [e2, hy]
    have hval : ∀ i : ι, (∑ k : κ, A i k * x k) = ∑ j : ↥J, A i (j : κ) * y j := by
      intro i
      have e1 : ∑ k : κ, A i k * x k = ∑ k ∈ J, A i k * x k := by
        refine (Finset.sum_subset (Finset.subset_univ J) ?_).symm
        intro k _ hk
        rw [hx]
        simp [hk]
      rw [e1, ← Finset.sum_coe_sort J (fun k => A i k * x k)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hx]
      simp
    have hcmp : ∑ i : ↥I, (∑ j : ↥J, A (i : ι) (j : κ) * y j) ^ 2 ≤ ∑ i : ι, (∑ k : κ, A i k * x k) ^ 2 := by
      have hcast : ∑ i : ↥I, (∑ j : ↥J, A (i : ι) (j : κ) * y j) ^ 2
          = ∑ i ∈ I, (∑ j : ↥J, A i (j : κ) * y j) ^ 2 :=
        Finset.sum_coe_sort I (fun i => (∑ j : ↥J, A i (j : κ) * y j) ^ 2)
      have hfull : ∑ i : ι, (∑ k : κ, A i k * x k) ^ 2 = ∑ i : ι, (∑ j : ↥J, A i (j : κ) * y j) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hval i]
      have hmono : ∑ i ∈ I, (∑ j : ↥J, A i (j : κ) * y j) ^ 2
          ≤ ∑ i : ι, (∑ j : ↥J, A i (j : κ) * y j) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _ => sq_nonneg _)
      calc ∑ i : ↥I, (∑ j : ↥J, A (i : ι) (j : κ) * y j) ^ 2
          = ∑ i ∈ I, (∑ j : ↥J, A i (j : κ) * y j) ^ 2 := hcast
        _ ≤ ∑ i : ι, (∑ j : ↥J, A i (j : κ) * y j) ^ 2 := hmono
        _ = ∑ i : ι, (∑ k : κ, A i k * x k) ^ 2 := hfull.symm
    calc Real.sqrt (∑ i : ↥I, (∑ j : ↥J, A (i : ι) (j : κ) * y j) ^ 2)
        ≤ Real.sqrt (∑ i : ι, (∑ k : κ, A i k * x k) ^ 2) := Real.sqrt_le_sqrt hcmp
      _ ≤ opNormSpectral A := hop_member A x hxunit
  have htransfer : ∀ {i j : Fin m1}, (W1 i, b1 i) = -(W1 j, b1 j) → (W i, bW i) = -(W j, bW j) := by
    intro i j hneg
    have h2 : (W1 i, b1 i) = (-W1 j, -b1 j) := by
      rw [hneg]
      rfl
    obtain ⟨hrow, hb⟩ := (Prod.mk.injEq _ _ _ _).mp h2
    have hrow' : ∀ k : Fin 2, W1 i k = -W1 j k := fun k => congrFun hrow k
    have hWrow : W i = -W j := by
      show (fun jj : Fin (2 * mpre) => ∑ k : Fin 2, W1 i k * R k jj)
        = -(fun jj : Fin (2 * mpre) => ∑ k : Fin 2, W1 j k * R k jj)
      funext jj
      show (∑ k : Fin 2, W1 i k * R k jj) = -(∑ k : Fin 2, W1 j k * R k jj)
      calc (∑ k : Fin 2, W1 i k * R k jj)
          = ∑ k : Fin 2, (-W1 j k) * R k jj := by
              refine Finset.sum_congr rfl fun k _ => by rw [hrow' k]
        _ = ∑ k : Fin 2, -(W1 j k * R k jj) := by
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = -(∑ k : Fin 2, W1 j k * R k jj) := by simp
    have hbrow : bW i = -bW j := by
      show (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i = -((∑ k : Fin 2, W1 j k) * bpre 0 + b1 j)
      have hsum : (∑ k : Fin 2, W1 i k) = -(∑ k : Fin 2, W1 j k) := by
        calc (∑ k : Fin 2, W1 i k) = ∑ k : Fin 2, -W1 j k := by
              refine Finset.sum_congr rfl fun k _ => hrow' k
          _ = -(∑ k : Fin 2, W1 j k) := by simp
      rw [hsum, hb]
      ring
    calc (W i, bW i) = (-W j, -bW j) := Prod.ext hWrow hbrow
      _ = -(W j, bW j) := rfl
  have hadm : ∀ I : Finset (Fin m1), I ∈ admissibleIdx W bW → I ∈ admissibleIdx W1 b1 := by
    intro I hI
    simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
    refine ⟨fun x _ => Finset.mem_univ x, ?_⟩
    intro i hi j hj hij hcon
    exact hI.2 i hi j hj hij (htransfer hcon)
  have hfac : ∀ (I : Finset (Fin m1)) (J : Finset (Fin (2 * mpre))),
      W.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥J => (j : Fin (2 * mpre)))
        = (W1.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2)))
          * (R.submatrix (fun k : ↥(Finset.univ : Finset (Fin 2)) => (k : Fin 2)) (fun j : ↥J => (j : Fin (2 * mpre)))) := by
    intro I J
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    show (W i) (j : Fin (2 * mpre))
        = ∑ k : ↥(Finset.univ : Finset (Fin 2)), W1 (i : Fin m1) (k : Fin 2) * R (k : Fin 2) (j : Fin (2 * mpre))
    show (∑ k : Fin 2, W1 (i : Fin m1) k * R k (j : Fin (2 * mpre)))
        = ∑ k : ↥(Finset.univ : Finset (Fin 2)), W1 (i : Fin m1) (k : Fin 2) * R (k : Fin 2) (j : Fin (2 * mpre))
    first
      | exact Finset.sum_coe_sort (Finset.univ : Finset (Fin 2)) (fun k => W1 (i : Fin m1) k * R k (j : Fin (2 * mpre)))
      | exact (Finset.sum_coe_sort (Finset.univ : Finset (Fin 2)) (fun k => W1 (i : Fin m1) k * R k (j : Fin (2 * mpre)))).symm
  have hR_le : opNormSpectral R ≤ σ := by
    set w : ℝ := ∑ ip : Fin mpre, Wpre 0 ip ^ 2 with hw
    have hw0 : 0 ≤ w := by
      rw [hw]
      exact Finset.sum_nonneg fun ip _ => sq_nonneg _
    have hsc := hop_scale Wpre (fun ip => Wpre 0 ip)
    have hL : (∑ i : Fin 1, (∑ j : Fin mpre, Wpre i j * Wpre 0 j) ^ 2) = w ^ 2 := by
      have h1 : (∑ i : Fin 1, (∑ j : Fin mpre, Wpre i j * Wpre 0 j) ^ 2)
          = (∑ j : Fin mpre, Wpre 0 j * Wpre 0 j) ^ 2 := Fin.sum_univ_one _
      rw [h1, hw]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hL, ← hw, ← hσ, Real.sqrt_sq hw0] at hsc
    have hsle : Real.sqrt w ≤ σ := by
      have hσ0 : 0 ≤ σ := by rw [hσ]; exact hop_nonneg Wpre
      have hw2 : w ≤ σ ^ 2 := by
        set s : ℝ := Real.sqrt w with hs
        have hs2 : s ^ 2 = w := by rw [hs, Real.sq_sqrt hw0]
        have hwle : w ≤ σ * s := hsc
        nlinarith [hs2, hwle, sq_nonneg (σ - s)]
      calc Real.sqrt w ≤ Real.sqrt (σ ^ 2) := Real.sqrt_le_sqrt hw2
        _ = σ := Real.sqrt_sq hσ0
    unfold opNormSpectral
    refine Real.sSup_le ?_ (by rw [hσ]; exact hop_nonneg Wpre)
    rintro c ⟨y, hy, rfl⟩
    have hRval : ∀ (k : Fin 2) (x : Fin 2) (ip : Fin mpre),
        R k (e.symm (x, ip)) = if x = k then Wpre 0 ip else 0 := by
      intro k x ip
      show (if (Ki (e.symm (x, ip))).1 = k then Wpre 0 (Ki (e.symm (x, ip))).2 else 0)
          = (if x = k then Wpre 0 ip else 0)
      have hKi : Ki (e.symm (x, ip)) = (x, ip) := by
        show e (e.symm (x, ip)) = (x, ip)
        exact e.apply_symm_apply (x, ip)
      rw [hKi]
    have hinner : ∀ k : Fin 2, (∑ j : Fin (2 * mpre), R k j * y j)
        = ∑ ip : Fin mpre, Wpre 0 ip * y (e.symm (k, ip)) := by
      intro k
      have hstep : (∑ x : Fin 2, ∑ ip : Fin mpre, (if x = k then Wpre 0 ip else 0) * y (e.symm (x, ip)))
          = ∑ ip : Fin mpre, Wpre 0 ip * y (e.symm (k, ip)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ip _ => ?_
        have hconv : ∀ x : Fin 2, (if x = k then Wpre 0 ip else 0) * y (e.symm (x, ip))
            = (if k = x then (1 : ℝ) else 0) * (Wpre 0 ip * y (e.symm (x, ip))) := by
          intro x
          by_cases hxk : x = k
          · rw [if_pos hxk, if_pos hxk.symm]
            ring
          · rw [if_neg hxk, if_neg fun hc => hxk hc.symm]
            ring
        rw [Finset.sum_congr rfl fun x _ => hconv x]
        rw [Finset.sum_boole_mul Finset.univ (fun x : Fin 2 => Wpre 0 ip * y (e.symm (x, ip))) k]
        rw [if_pos (Finset.mem_univ k)]
      calc (∑ j : Fin (2 * mpre), R k j * y j)
          = ∑ p : Fin 2 × Fin mpre, R k (e.symm p) * y (e.symm p) :=
              (Equiv.sum_comp e.symm (fun j => R k j * y j)).symm
        _ = ∑ x : Fin 2, ∑ ip : Fin mpre, R k (e.symm (x, ip)) * y (e.symm (x, ip)) :=
              Fintype.sum_prod_type _
        _ = ∑ x : Fin 2, ∑ ip : Fin mpre, (if x = k then Wpre 0 ip else 0) * y (e.symm (x, ip)) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              refine Finset.sum_congr rfl fun ip _ => ?_
              rw [hRval k x ip]
        _ = ∑ ip : Fin mpre, Wpre 0 ip * y (e.symm (k, ip)) := hstep
    have hbound : ∑ k : Fin 2, (∑ j : Fin (2 * mpre), R k j * y j) ^ 2 ≤ w := by
      have h1 : ∑ k : Fin 2, (∑ j : Fin (2 * mpre), R k j * y j) ^ 2
          = ∑ k : Fin 2, (∑ ip : Fin mpre, Wpre 0 ip * y (e.symm (k, ip))) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hinner k]
      have h2 : ∑ k : Fin 2, (∑ ip : Fin mpre, Wpre 0 ip * y (e.symm (k, ip))) ^ 2
          ≤ ∑ k : Fin 2, w * ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact le_of_le_of_eq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ip => Wpre 0 ip) (fun ip => y (e.symm (k, ip)))) (by rw [hw])
      have h3 : ∑ k : Fin 2, w * ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2
          = w * ∑ k : Fin 2, ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2 :=
        (Finset.mul_sum Finset.univ (fun k => ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2) w).symm
      have h4 : ∑ k : Fin 2, ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2 = 1 := by
        have hY' : ∑ k : Fin 2, ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2
            = ∑ p : Fin 2 × Fin mpre, y (e.symm p) ^ 2 := (Fintype.sum_prod_type (fun p : Fin 2 × Fin mpre => y (e.symm p) ^ 2)).symm
        rw [hY', Equiv.sum_comp e.symm (fun j => y j ^ 2), hy]
      calc ∑ k : Fin 2, (∑ j : Fin (2 * mpre), R k j * y j) ^ 2
          = ∑ k : Fin 2, (∑ ip : Fin mpre, Wpre 0 ip * y (e.symm (k, ip))) ^ 2 := h1
        _ ≤ ∑ k : Fin 2, w * ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2 := h2
        _ = w * ∑ k : Fin 2, ∑ ip : Fin mpre, y (e.symm (k, ip)) ^ 2 := h3
        _ = w := by rw [h4, mul_one]
    exact le_trans (Real.sqrt_le_sqrt hbound) hsle
  have hX : ∀ (I : Finset (Fin m1)), I ∈ admissibleIdx W1 b1 →
      opNormSpectral (W1.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2))) ≤ max 1 r1 := by
    intro I hI
    have hbdd_ssnp : BddAbove {c : ℝ | ∃ K ∈ admissibleIdx W1 b1, ∃ J ∈ ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2))),
        c = opNormSpectral (W1.submatrix (fun i : ↥K => (i : Fin m1)) (fun j : ↥J => (j : Fin 2)))} := by
      refine ⟨opNormSpectral W1, ?_⟩
      rintro c ⟨K, _, J, _, rfl⟩
      exact hop_sub_le (ι := Fin m1) (κ := Fin 2) W1 K J
    have hmem : opNormSpectral (W1.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2))) ∈
        {c : ℝ | ∃ K ∈ admissibleIdx W1 b1, ∃ J ∈ ({(Finset.univ : Finset (Fin 2))} : Finset (Finset (Fin 2))),
          c = opNormSpectral (W1.submatrix (fun i : ↥K => (i : Fin m1)) (fun j : ↥J => (j : Fin 2)))} :=
      ⟨I, hI, Finset.univ, Finset.mem_singleton.mpr rfl, rfl⟩
    have h1 : opNormSpectral (W1.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2))) ≤ r1 := by
      rw [hr1]
      unfold ssnpNorm
      exact le_csSup hbdd_ssnp hmem
    exact le_trans h1 (le_max_right 1 r1)
  have hY : ∀ (J : Finset (Fin (2 * mpre))),
      opNormSpectral (R.submatrix (fun k : ↥(Finset.univ : Finset (Fin 2)) => (k : Fin 2)) (fun j : ↥J => (j : Fin (2 * mpre)))) ≤ max 1 σ := by
    intro J
    exact le_trans (hop_sub_le (ι := Fin 2) (κ := Fin (2 * mpre)) R Finset.univ J) (le_trans hR_le (le_max_right 1 σ))
  have hprod : ∀ (I : Finset (Fin m1)) (J : Finset (Fin (2 * mpre))), I ∈ admissibleIdx W bW →
      opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥J => (j : Fin (2 * mpre)))) ≤ max 1 σ * max 1 r1 := by
    intro I J hI
    have hXle := hX I (hadm I hI)
    have hYle := hY J
    calc opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥J => (j : Fin (2 * mpre))))
        = opNormSpectral ((W1.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2)))
            * (R.submatrix (fun k : ↥(Finset.univ : Finset (Fin 2)) => (k : Fin 2)) (fun j : ↥J => (j : Fin (2 * mpre))))) := by
          rw [hfac I J]
      _ ≤ opNormSpectral (W1.submatrix (fun i : ↥I => (i : Fin m1)) (fun j : ↥(Finset.univ : Finset (Fin 2)) => (j : Fin 2)))
            * opNormSpectral (R.submatrix (fun k : ↥(Finset.univ : Finset (Fin 2)) => (k : Fin 2)) (fun j : ↥J => (j : Fin (2 * mpre)))) :=
          hop_mul (ι := ↥I) (κ := ↥(Finset.univ : Finset (Fin 2))) (ν := ↥J) _ _
      _ ≤ max 1 r1 * max 1 σ := mul_le_mul hXle hYle (hop_nonneg (ι := ↥(Finset.univ : Finset (Fin 2))) (κ := ↥J) _) (le_trans zero_le_one (le_max_left 1 r1))
      _ = max 1 σ * max 1 r1 := mul_comm _ _
  unfold ssnpNorm
  refine Real.sSup_le ?_ ?_
  · rintro c ⟨I, hI, J, hJ, rfl⟩; exact hprod I J hI
  · exact mul_nonneg (le_trans zero_le_one (le_max_left 1 σ)) (le_trans zero_le_one (le_max_left 1 r1))
  /- @proof-region region.target-node.session.75efba822e5480a9 end -/

end Statlib.Imported

