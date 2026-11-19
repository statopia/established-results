import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_4125812754_59b5a470_8b2f230b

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
theorem statopia_math_node_1300468336_6aaa357c : ∀ (d D : ℕ) (ι : Type) [Fintype ι] (hι : 0 < Fintype.card ι)
    (Nb : ι → Net d D) (c : ι → ℝ) (Wmax : ℕ) (R : ℝ)
    (hwidth : ∀ i : ι, (Nb i).width ≤ Wmax)
    (hrho : ∀ i : ι, (Nb i).rho ≤ R)
    (hR : 0 ≤ R),
    ∃ N : Net d D,
      N.eval = (fun x : Fin d → ℝ => ∑ i : ι, c i * (Nb i).eval x) ∧
        N.width ≤ Fintype.card ι * Wmax ∧
          N.rho ≤
            Real.sqrt (Fintype.card ι : ℝ) * R * Real.sqrt (∑ i : ι, (c i) ^ 2) := by
  /- @proof-region region.target-node.session.a9982258be3019cc begin -/
  have opNorm_le_of_bound : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (r : ℝ),
      (∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ r) → 0 ≤ r → opNormSpectral A ≤ r := by
    intro ι κ _ _ A r hx hr
    refine Real.sSup_le ?_ hr
    rintro c ⟨x, hx1, rfl⟩
    exact hx x hx1
  have opNorm_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    exact Real.sSup_nonneg (by rintro c ⟨x, hx1, rfl⟩; exact Real.sqrt_nonneg _)
  have opNorm_zero : ∀ {ι κ : Type} [Fintype ι] [Fintype κ],
      opNormSpectral (0 : Matrix ι κ ℝ) = 0 := by
    intro ι κ _ _
    refine le_antisymm ?_ (opNorm_nonneg (0 : Matrix ι κ ℝ))
    refine Real.sSup_le ?_ le_rfl
    rintro c ⟨x, hx, rfl⟩
    have hz : (∑ i, (∑ j, (0 : Matrix ι κ ℝ) i j * x j) ^ 2) = 0 := by simp
    rw [hz, Real.sqrt_zero]
  have ssnp_le : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ) (r : ℝ),
      (∀ I ∈ Irows, ∀ J ∈ Jcols,
        opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols))) ≤ r) → 0 ≤ r → ssnpNorm Irows Jcols W ≤ r := by
    intro ncols nrows Irows Jcols W r h hr
    refine Real.sSup_le ?_ hr
    rintro c ⟨I, hI, J, hJ, rfl⟩
    exact h I hI J hJ
  have ssnp_nonneg : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      0 ≤ ssnpNorm Irows Jcols W := by
    intro ncols nrows Irows Jcols W
    exact Real.sSup_nonneg (by rintro c ⟨I, hI, J, hJ, rfl⟩; exact opNorm_nonneg _)
  have ssnp_zero : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))),
      ssnpNorm Irows Jcols (0 : Matrix (Fin nrows) (Fin ncols) ℝ) = 0 := by
    intro ncols nrows Irows Jcols
    refine le_antisymm ?_ (ssnp_nonneg Irows Jcols (0 : Matrix (Fin nrows) (Fin ncols) ℝ))
    refine Real.sSup_le ?_ le_rfl
    rintro c ⟨I, hI, J, hJ, rfl⟩
    have hsub : (0 : Matrix (Fin nrows) (Fin ncols) ℝ).submatrix
        (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols)) = 0 := by
      ext i j
      simp
    rw [hsub]
    exact le_of_eq opNorm_zero
  have width_ge_d : ∀ {d D : ℕ} (N : Net d D), d ≤ N.width := by
    intro d D N
    cases N with
    | base d W b => simp [Net.width]
    | step m W b rest => simp [Net.width]
  have width_ge_one : ∀ {d D : ℕ} (N : Net d D), 1 ≤ N.width := by
    intro d D N
    induction N with
    | base d W b => simp [Net.width]
    | step m W b rest ih =>
        simp only [Net.width]
        exact le_trans ih (le_max_right _ _)
  have rhoAux_nonneg : ∀ {d D : ℕ} (N : Net d D) (I0 : Finset (Finset (Fin d))),
      0 ≤ Net.rhoAux N I0 := by
    intro d D N
    induction N with
    | base d W b =>
        intro I0
        exact ssnp_nonneg ({Finset.univ} : Finset (Finset (Fin 1))) I0 W
    | step m W b rest ih =>
        intro I0
        exact mul_nonneg (ssnp_nonneg (admissibleIdx W b) I0 W) (ih (admissibleIdx W b))
  have rho_nonneg : ∀ {d D : ℕ} (N : Net d D), 0 ≤ N.rho := by
    intro d D N
    exact rhoAux_nonneg N _
  let fac : (d D : ℕ) → Net d D → Finset (Finset (Fin d)) → (Fin (D + 1) → ℝ) :=
    fun d D N => Net.rec (motive := fun d D _ => Finset (Finset (Fin d)) → (Fin (D + 1) → ℝ))
      (fun d W b I0 _ => ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W)
      (fun m W b rest ih I0 =>
        Fin.cons (ssnpNorm (admissibleIdx W b) I0 W) (ih (admissibleIdx W b))) N
  have rhoAux_eq_prod : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))),
      Net.rhoAux N I0 = ∏ k : Fin (D + 1), fac d D N I0 k := by
    intro d D N
    induction N with
    | base d W b =>
        intro I0
        rw [Fin.prod_univ_one]
        rfl
    | step m W b rest ih =>
        intro I0
        have hstep : Net.rhoAux (Net.step m W b rest) I0
            = ssnpNorm (admissibleIdx W b) I0 W * Net.rhoAux rest (admissibleIdx W b) := rfl
        rw [hstep, ih (admissibleIdx W b)]
        conv_rhs => rw [Fin.prod_univ_succ]
        rfl
  have opNorm_pointwise : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A x hx
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
            (fun j => A i j) (fun j => x j)
      _ = ∑ i, ∑ j, A i j ^ 2 := by
          rw [hx]
          simp
  have opNorm_le_frob : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A
    exact opNorm_le_of_bound A _ (fun x hx => opNorm_pointwise A x hx) (Real.sqrt_nonneg _)
  have opNorm_bddAbove : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ _ _ A
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    exact opNorm_pointwise A x hx
  have opNorm_le_of_mem : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro ι κ _ _ A x hx
    exact le_csSup (opNorm_bddAbove A) ⟨x, hx, rfl⟩
  have ssnp_bddAbove : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      BddAbove {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols)))} := by
    intro ncols nrows Irows Jcols W
    by_cases hprod : (Irows.product Jcols).Nonempty
    · obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (Irows.product Jcols)
        (fun p : Finset (Fin nrows) × Finset (Fin ncols) =>
          opNormSpectral (W.submatrix (fun i : ↥(p.1) => (i : Fin nrows))
            (fun j : ↥(p.2) => (j : Fin ncols)))) hprod
      exact ⟨_, fun c hc => by
        obtain ⟨I, hI, J, hJ, rfl⟩ := hc
        exact hmax (I, J) (Finset.mem_product.mpr ⟨hI, hJ⟩)⟩
    · refine ⟨0, fun c hc => ?_⟩
      obtain ⟨I, hI, J, hJ, -⟩ := hc
      exact absurd ⟨(I, J), Finset.mem_product.mpr ⟨hI, hJ⟩⟩ hprod
  have le_ssnpNorm : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      {I : Finset (Fin nrows)} {J : Finset (Fin ncols)}, I ∈ Irows → J ∈ Jcols →
      opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
        (fun j : ↥J => (j : Fin ncols))) ≤ ssnpNorm Irows Jcols W := by
    intro ncols nrows Irows Jcols W I J hI hJ
    exact le_csSup (ssnp_bddAbove Irows Jcols W) ⟨I, hI, J, hJ, rfl⟩
  have ssnp_mono : ∀ {ncols nrows : ℕ} (Irows Irows' : Finset (Finset (Fin nrows)))
      (Jcols Jcols' : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      Irows ⊆ Irows' → Jcols ⊆ Jcols' → ssnpNorm Irows Jcols W ≤ ssnpNorm Irows' Jcols' W := by
    intro ncols nrows Irows Irows' Jcols Jcols' W hR hC
    refine ssnp_le Irows Jcols W _ ?_ (ssnp_nonneg Irows' Jcols' W)
    intro I hI J hJ
    exact le_ssnpNorm Irows' Jcols' W (hR hI) (hC hJ)
  have admissibleIdx_mem_iff : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) (I : Finset (Fin nrows)),
      I ∈ admissibleIdx W b ↔ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j) := by
    intro ncols nrows W b I
    simp [admissibleIdx]
  have admissibleIdx_subset : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) {I J : Finset (Fin nrows)}, I ⊆ J → J ∈ admissibleIdx W b →
      I ∈ admissibleIdx W b := by
    intro ncols nrows W b I J hIJ hJ
    rw [admissibleIdx_mem_iff] at hJ ⊢
    exact fun i hi j hj hij => hJ i (hIJ hi) j (hIJ hj) hij
  have admissibleIdx_empty : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ), (∅ : Finset (Fin nrows)) ∈ admissibleIdx W b := by
    intro ncols nrows W b
    rw [admissibleIdx_mem_iff]
    intro i hi
    exact absurd hi (Finset.notMem_empty i)
  have smul_ne_neg_iff : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) {t : ℝ}, t ≠ 0 → ∀ i j : Fin nrows,
      (((t • W) i, (t • b) i) = -((t • W) j, (t • b) j) ↔ (W i, b i) = -(W j, b j)) := by
    intro ncols nrows W b t ht i j
    have hiff : ∀ p q : (Fin ncols → ℝ) × ℝ, t • p = -(t • q) ↔ p = -q := by
      intro p q
      rw [← smul_neg]
      constructor
      · intro h
        have h2 : t • (p + q) = 0 := by
          rw [smul_add, h]
          simp
        rcases smul_eq_zero.mp h2 with h3 | h3
        · exact absurd h3 ht
        · rw [eq_neg_iff_add_eq_zero]
          exact h3
      · intro h
        rw [h]
    have hleft : ((t • W) i, (t • b) i) = t • (W i, b i) := rfl
    have hright : ((t • W) j, (t • b) j) = t • (W j, b j) := rfl
    rw [hleft, hright]
    exact hiff _ _
  have admissibleIdx_smul : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) {t : ℝ}, 0 < t →
      admissibleIdx (t • W) (t • b) = admissibleIdx W b := by
    intro ncols nrows W b t ht
    ext I
    rw [admissibleIdx_mem_iff, admissibleIdx_mem_iff]
    constructor
    · intro h i hi j hj hij heq
      exact h i hi j hj hij ((smul_ne_neg_iff W b (ne_of_gt ht) i j).mpr heq)
    · intro h i hi j hj hij heq
      exact h i hi j hj hij ((smul_ne_neg_iff W b (ne_of_gt ht) i j).mp heq)
  have opNorm_smul_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) {t : ℝ}, 0 ≤ t →
      opNormSpectral (t • A) ≤ t * opNormSpectral A := by
    intro ι κ _ _ A t ht
    have hmain : ∀ x : κ → ℝ, (∑ i, (∑ j, (t • A) i j * x j) ^ 2)
        = t ^ 2 * (∑ i, (∑ j, A i j * x j) ^ 2) := by
      intro x
      have h1 : ∀ i, (∑ j, (t • A) i j * x j) = t * (∑ j, A i j * x j) := by
        intro i
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by simp [mul_assoc])
      calc ∑ i, (∑ j, (t • A) i j * x j) ^ 2
          = ∑ i, t ^ 2 * (∑ j, A i j * x j) ^ 2 :=
            Finset.sum_congr rfl (fun i _ => by rw [h1 i]; ring)
        _ = t ^ 2 * ∑ i, (∑ j, A i j * x j) ^ 2 := by
            rw [Finset.mul_sum]
    refine opNorm_le_of_bound (t • A) (t * opNormSpectral A) (fun x hx => ?_)
      (mul_nonneg ht (opNorm_nonneg A))
    rw [hmain x, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (opNorm_le_of_mem A x hx) ht
  have opNorm_smul : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) {t : ℝ}, 0 ≤ t →
      opNormSpectral (t • A) = t * opNormSpectral A := by
    intro ι κ _ _ A t ht
    refine le_antisymm (opNorm_smul_le A ht) ?_
    rcases eq_or_lt_of_le ht with h0 | hpos
    · rw [← h0]
      simp [opNorm_zero]
    · have h1 : opNormSpectral ((1 / t) • (t • A)) ≤ (1 / t) * opNormSpectral (t • A) :=
        opNorm_smul_le (t • A) (by positivity)
      have h2 : (1 / t) • (t • A) = A := by
        rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
      rw [h2] at h1
      have h3 : t * opNormSpectral A ≤ t * ((1 / t) * opNormSpectral (t • A)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      have h4 : t * ((1 / t) * opNormSpectral (t • A)) = opNormSpectral (t • A) := by
        rw [← mul_assoc, one_div, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
      linarith [h3, h4]
  have ssnp_smul_le : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ) {t : ℝ},
      0 ≤ t → ssnpNorm Irows Jcols (t • W) ≤ t * ssnpNorm Irows Jcols W := by
    intro ncols nrows Irows Jcols W t ht
    refine ssnp_le Irows Jcols (t • W) _ ?_ (mul_nonneg ht (ssnp_nonneg Irows Jcols W))
    intro I hI J hJ
    have hsub : (t • W).submatrix (fun i : ↥I => (i : Fin nrows)) (fun j : ↥J => (j : Fin ncols))
        = t • (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols))) := by
      ext i j
      simp
    rw [hsub, opNorm_smul]
    · exact mul_le_mul_of_nonneg_left (le_ssnpNorm Irows Jcols W hI hJ) ht
    · exact ht
  have ssnp_smul : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ) {t : ℝ},
      0 ≤ t → ssnpNorm Irows Jcols (t • W) = t * ssnpNorm Irows Jcols W := by
    intro ncols nrows Irows Jcols W t ht
    refine le_antisymm (ssnp_smul_le Irows Jcols W ht) ?_
    rcases eq_or_lt_of_le ht with h0 | hpos
    · rw [← h0]
      simp [ssnp_zero]
    · have h1 : ssnpNorm Irows Jcols ((1 / t) • (t • W)) ≤
          (1 / t) * ssnpNorm Irows Jcols (t • W) :=
        ssnp_smul_le Irows Jcols (t • W) (by positivity)
      have h2 : (1 / t) • (t • W) = W := by
        rw [smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]
      rw [h2] at h1
      have h3 : t * ssnpNorm Irows Jcols W ≤
          t * ((1 / t) * ssnpNorm Irows Jcols (t • W)) :=
        mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      have h4 : t * ((1 / t) * ssnpNorm Irows Jcols (t • W))
          = ssnpNorm Irows Jcols (t • W) := by
        rw [← mul_assoc, one_div, mul_inv_cancel₀ (ne_of_gt hpos), one_mul]
      linarith [h3, h4]
  have real_smul : ∀ a b : ℝ, a • b = a * b := fun _ _ => rfl
  have smul_ne_neg_iff_diag : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) {γ : ℝ}, γ ≠ 0 → ∀ i j : Fin nrows,
      (((γ • W) i, b i) = -((γ • W) j, b j) ↔ (W i, b i) = -(W j, b j)) := by
    intro ncols nrows W b γ hγ i j
    constructor
    · intro h
      have h1 : (γ • W) i = -((γ • W) j) := congrArg Prod.fst h
      have h2 : b i = -(b j) := congrArg Prod.snd h
      refine Prod.ext ?_ h2
      funext k
      have hk := congrFun h1 k
      have hk2 : γ * W i k = -(γ * W j k) := by simpa using hk
      have hk3 : γ * W i k = γ * (-(W j k)) := by rw [hk2]; ring
      exact mul_left_cancel₀ hγ hk3
    · intro h
      have h1 : W i = -(W j) := congrArg Prod.fst h
      have h2 : b i = -(b j) := congrArg Prod.snd h
      refine Prod.ext ?_ h2
      funext k
      have hk := congrFun h1 k
      have hk2 : W i k = -(W j k) := by simpa using hk
      show γ * W i k = -(γ * W j k)
      rw [hk2]
      ring
  have admissibleIdx_diag : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) {γ : ℝ}, 0 < γ →
      admissibleIdx (γ • W) b = admissibleIdx W b := by
    intro ncols nrows W b γ hγ
    ext I
    rw [admissibleIdx_mem_iff, admissibleIdx_mem_iff]
    constructor
    · intro h i hi j hj hij heq
      exact h i hi j hj hij ((smul_ne_neg_iff_diag W b (ne_of_gt hγ) i j).mpr heq)
    · intro h i hi j hj hij heq
      exact h i hi j hj hij ((smul_ne_neg_iff_diag W b (ne_of_gt hγ) i j).mp heq)
  let gauge : (d D : ℕ) → Net d D → (Fin (D + 1) → ℝ) → ℝ → Net d D :=
    fun d D N =>
      Net.rec (motive := fun d D _ => (Fin (D + 1) → ℝ) → ℝ → Net d D)
        (fun d W b al prev => Net.base d (prev • W) b)
        (fun m W b rest ih al prev =>
          Net.step m ((prev / al 0) • W) ((1 / al 0) • b)
            (ih (fun k => al k.succ) (al 0))) N
  have gauge_width : ∀ (d D : ℕ) (N : Net d D) (al : Fin (D + 1) → ℝ) (prev : ℝ),
      (gauge d D N al prev).width = N.width := by
    intro d D N
    induction N with
    | base d W b => intro al prev; rfl
    | step m W b rest ih =>
        intro al prev
        exact congrArg (max _) (ih (fun k => al k.succ) (al 0))
  have hmax_mul : ∀ {a t : ℝ}, 0 < a → a * max t 0 = max (a * t) 0 := by
    intro a t ha
    rw [max_def, max_def]
    split_ifs with h1 h2
    · ring
    · nlinarith
    · nlinarith
    · ring
  have gauge_eval : ∀ (d D : ℕ) (N : Net d D) (al : Fin (D + 1) → ℝ) (prev : ℝ)
      (y : Fin d → ℝ), (∀ k, 0 < al k) →
      (gauge d D N al prev).eval y = N.eval (fun j => prev * y j) := by
    intro d D N
    induction N with
    | base d W b =>
        intro al prev y _
        show (∑ j, (prev • W) 0 j * y j) + b 0 = (∑ j, W 0 j * (prev * y j)) + b 0
        congr 1
        refine Finset.sum_congr rfl (fun j _ => ?_)
        show prev * W 0 j * y j = W 0 j * (prev * y j)
        ring
    | step m W b rest ih =>
        intro al prev y hpos
        have hpos0 : 0 < al 0 := hpos 0
        have ha0 : al 0 ≠ 0 := ne_of_gt hpos0
        show (gauge m _ rest (fun k => al k.succ) (al 0)).eval
            (fun k => max ((∑ j, ((prev / al 0) • W) k j * y j) + ((1 / al 0) • b) k) 0)
          = rest.eval (fun k => max ((∑ j, W k j * (prev * y j)) + b k) 0)
        rw [ih (fun k => al k.succ) (al 0) _ (fun k => hpos k.succ)]
        congr 1
        funext k
        have hsum : al 0 * (∑ j, ((prev / al 0) • W) k j * y j)
            = ∑ j, W k j * (prev * y j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          show al 0 * ((prev / al 0) * W k j * y j) = W k j * (prev * y j)
          field_simp
        have hb : al 0 * ((1 / al 0) • b) k = b k := by
          show al 0 * ((1 / al 0) * b k) = b k
          field_simp
        rw [hmax_mul hpos0, mul_add, hsum, hb]
  let balAl : (d D : ℕ) → Net d D → Finset (Finset (Fin d)) → ℝ → (Fin (D + 1) → ℝ) :=
    fun d D N =>
      Net.rec (motive := fun d D _ => Finset (Finset (Fin d)) → ℝ → (Fin (D + 1) → ℝ))
        (fun d W b I0 prev => fun _ => 1)
        (fun m W b rest ih I0 prev =>
          Fin.cons (prev * ssnpNorm (admissibleIdx W b) I0 W)
            (ih (admissibleIdx W b) (prev * ssnpNorm (admissibleIdx W b) I0 W))) N
  have balAl_pos : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))) (prev : ℝ)
      (k : Fin (D + 1)), 0 < prev → (∀ j, 0 < fac d D N I0 j) →
      0 < balAl d D N I0 prev k := by
    intro d D N
    induction N with
    | base d W b =>
        intro I0 prev k _ _
        exact one_pos
    | step m W b rest ih =>
        intro I0 prev k hprev h
        refine Fin.cases ?_ ?_ k
        · exact mul_pos hprev (h 0)
        · intro j
          exact ih (admissibleIdx W b) (prev * ssnpNorm (admissibleIdx W b) I0 W) j
            (mul_pos hprev (h 0)) (fun j2 => h j2.succ)
  have bal_width : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))),
      (gauge d D N (balAl d D N I0 1) 1).width = N.width := by
    intro d D N I0
    exact gauge_width d D N _ 1
  have bal_eval : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d)))
      (hf : ∀ j, 0 < fac d D N I0 j) (y : Fin d → ℝ),
      (gauge d D N (balAl d D N I0 1) 1).eval y = N.eval y := by
    intro d D N I0 hf y
    have h := gauge_eval d D N (balAl d D N I0 1) 1 y
      (fun k => balAl_pos d D N I0 1 k one_pos hf)
    simpa using h
  have adm_gauge_scale : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) {al0 prev : ℝ}, 0 < al0 → 0 < prev →
      admissibleIdx ((prev / al0) • W) ((1 / al0) • b) = admissibleIdx W b := by
    intro ncols nrows W b al0 prev hal hprev
    have hs : al0 * (prev / al0) = prev := by field_simp
    have hs2 : al0 * (1 / al0) = 1 := by field_simp
    have hW : al0 • ((prev / al0) • W) = prev • W := by rw [smul_smul, hs]
    have hb : al0 • ((1 / al0) • b) = b := by rw [smul_smul, hs2, one_smul]
    calc admissibleIdx ((prev / al0) • W) ((1 / al0) • b)
        = admissibleIdx (al0 • ((prev / al0) • W)) (al0 • ((1 / al0) • b)) :=
          (admissibleIdx_smul ((prev / al0) • W) ((1 / al0) • b) hal).symm
      _ = admissibleIdx (prev • W) b := by rw [hW, hb]
      _ = admissibleIdx W b := admissibleIdx_diag W b hprev
  have fac_gauge_step : ∀ (d D m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D) (al : Fin (D + 1 + 1) → ℝ) (prev : ℝ)
      (I0 : Finset (Finset (Fin d))), 0 < prev → 0 < al 0 →
      fac d (D + 1) (gauge d (D + 1) (Net.step m W b rest) al prev) I0 0
        = (prev / al 0) * fac d (D + 1) (Net.step m W b rest) I0 0 := by
    intro d D m W b rest al prev I0 hprev hal0
    show ssnpNorm (admissibleIdx ((prev / al 0) • W) ((1 / al 0) • b)) I0
        ((prev / al 0) • W) = (prev / al 0) * ssnpNorm (admissibleIdx W b) I0 W
    rw [adm_gauge_scale W b hal0 hprev]
    have ht : 0 ≤ prev / al 0 := le_of_lt (div_pos hprev hal0)
    rw [ssnp_smul (admissibleIdx W b) I0 W ht]
  have fac_gauge_succ : ∀ (d D m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D) (al : Fin (D + 1 + 1) → ℝ) (prev : ℝ)
      (I0 : Finset (Finset (Fin d))) (j : Fin (D + 1)),
      fac d (D + 1) (gauge d (D + 1) (Net.step m W b rest) al prev) I0 j.succ
        = fac m D (gauge m D rest (fun k => al k.succ) (al 0))
            (admissibleIdx ((prev / al 0) • W) ((1 / al 0) • b)) j := by
    intro d D m W b rest al prev I0 j
    rfl
  have fac_bal : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))) (prev : ℝ),
      0 < prev → (∀ j, 0 < fac d D N I0 j) → ∀ k : Fin (D + 1),
      fac d D (gauge d D N (balAl d D N I0 prev) prev) I0 k
        = if k.val = D then prev * N.rhoAux I0 else 1 := by
    intro d D N
    induction N with
    | base d W b =>
        intro I0 prev hprev h k
        rw [if_pos (by omega : k.val = 0)]
        exact ssnp_smul ({Finset.univ} : Finset (Finset (Fin 1))) I0 W (le_of_lt hprev)
    | step m W b rest ih =>
        intro I0 prev hprev h k
        have hP0 : 0 < prev * ssnpNorm (admissibleIdx W b) I0 W := mul_pos hprev (h 0)
        refine Fin.cases ?_ ?_ k
        · rw [fac_gauge_step _ _ m W b rest
            (balAl _ _ (Net.step m W b rest) I0 prev) prev I0 hprev
            (balAl_pos _ _ (Net.step m W b rest) I0 prev 0 hprev h)]
          split_ifs with hz
          · exfalso
            have h0v : ∀ (n : ℕ), (0 : Fin (n + 1)).val = 0 := fun _ => rfl
            rw [h0v _] at hz
            omega
          · show prev / (prev * ssnpNorm (admissibleIdx W b) I0 W) *
                ssnpNorm (admissibleIdx W b) I0 W = 1
            have h0 : prev ≠ 0 := ne_of_gt hprev
            have h1 : ssnpNorm (admissibleIdx W b) I0 W ≠ 0 := ne_of_gt (h 0)
            field_simp
        · intro j
          rw [fac_gauge_succ _ _ m W b rest
            (balAl _ _ (Net.step m W b rest) I0 prev) prev I0 j]
          have hadm : admissibleIdx
              ((prev / balAl _ _ (Net.step m W b rest) I0 prev 0) • W)
              ((1 / balAl _ _ (Net.step m W b rest) I0 prev 0) • b)
              = admissibleIdx W b :=
            adm_gauge_scale W b
              (balAl_pos _ _ (Net.step m W b rest) I0 prev 0 hprev h) hprev
          rw [hadm]
          have hLHS : fac m _ (gauge m _ rest
                (fun k => (balAl _ _ (Net.step m W b rest) I0 prev) k.succ)
                ((balAl _ _ (Net.step m W b rest) I0 prev) 0)) (admissibleIdx W b) j
              = fac m _ (gauge m _ rest
                (balAl m _ rest (admissibleIdx W b) (prev * ssnpNorm (admissibleIdx W b) I0 W))
                (prev * ssnpNorm (admissibleIdx W b) I0 W)) (admissibleIdx W b) j := rfl
          rw [hLHS, ih (admissibleIdx W b) (prev * ssnpNorm (admissibleIdx W b) I0 W) hP0
            (fun j2 => h j2.succ)]
          split_ifs with h1 h2
          · show (prev * ssnpNorm (admissibleIdx W b) I0 W) * rest.rhoAux (admissibleIdx W b)
              = prev * (ssnpNorm (admissibleIdx W b) I0 W * rest.rhoAux (admissibleIdx W b))
            ring
          · exfalso
            have hsj : (Fin.succ j).val = j.val + 1 := rfl
            omega
          · exfalso
            have hsj : (Fin.succ j).val = j.val + 1 := rfl
            omega
          · rfl
  have bal_fac_one : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d)))
      (hf : ∀ j, 0 < fac d D N I0 j) (k : Fin (D + 1)),
      fac d D (gauge d D N (balAl d D N I0 1) 1) I0 k
        = if k.val = D then N.rhoAux I0 else 1 := by
    intro d D N I0 hf k
    have h := fac_bal d D N I0 1 one_pos hf k
    simpa using h
  have prod_ite_last : ∀ (D : ℕ) (A : ℝ),
      (∏ k : Fin (D + 1), (if k.val = D then A else 1)) = A := by
    intro D
    induction D with
    | zero =>
        intro A
        rw [Fin.prod_univ_one]
        simp
    | succ D ih =>
        intro A
        rw [Fin.prod_univ_succ]
        have h0 : (0 : Fin (D + 1 + 1)).val = 0 := rfl
        rw [if_neg (by omega : ¬ ((0 : Fin (D + 1 + 1)).val = D + 1)), one_mul]
        have h2 : (∏ i : Fin (D + 1), (if (Fin.succ i).val = D + 1 then A else 1))
            = ∏ i : Fin (D + 1), (if i.val = D then A else 1) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          have hsi : (Fin.succ i).val = i.val + 1 := rfl
          by_cases hi : i.val = D
          · rw [if_pos (by omega : (Fin.succ i).val = D + 1), if_pos hi]
          · rw [if_neg (by omega : ¬ ((Fin.succ i).val = D + 1)), if_neg hi]
        rw [h2, ih A]
  have bal_rho : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d)))
      (hf : ∀ j, 0 < fac d D N I0 j),
      (gauge d D N (balAl d D N I0 1) 1).rhoAux I0 = N.rhoAux I0 := by
    intro d D N I0 hf
    rw [rhoAux_eq_prod, rhoAux_eq_prod]
    have hfac : (∏ k : Fin (D + 1), fac d D (gauge d D N (balAl d D N I0 1) 1) I0 k)
        = ∏ k : Fin (D + 1), (if k.val = D then N.rhoAux I0 else 1) := by
      refine Finset.prod_congr rfl (fun k _ => ?_)
      exact bal_fac_one d D N I0 hf k
    rw [hfac, prod_ite_last]
    exact rhoAux_eq_prod d D N I0
  have ssnp_singleton : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (I : Finset (Fin nrows)) (J : Finset (Fin ncols)),
      ssnpNorm ({I} : Finset (Finset (Fin nrows))) ({J} : Finset (Finset (Fin ncols))) W
        = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
            (fun j : ↥J => (j : Fin ncols))) := by
    intro ncols nrows W I J
    refine le_antisymm ?_ ?_
    · refine ssnp_le {I} {J} W _ (fun I' hI' J' hJ' => ?_) (opNorm_nonneg _)
      rw [Finset.mem_singleton] at hI' hJ'
      rw [hI', hJ']
    · exact le_ssnpNorm {I} {J} W (Finset.mem_singleton_self I) (Finset.mem_singleton_self J)
  have opNorm_row : ∀ {ncols : ℕ} (w : Fin ncols → ℝ),
      opNormSpectral (Matrix.of (fun (_ : Fin 1) (j : Fin ncols) => w j))
        = Real.sqrt (∑ j, w j ^ 2) := by
    intro ncols w
    have hnn : 0 ≤ ∑ j, w j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    refine le_antisymm ?_ ?_
    · refine le_trans (opNorm_le_frob _) (le_of_eq ?_)
      rw [Fin.sum_univ_one]
      simp
    · rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0, Real.sqrt_zero]
        exact opNorm_nonneg _
      · set s := Real.sqrt (∑ j, w j ^ 2) with hsdef
        have hsnn : 0 ≤ s := Real.sqrt_nonneg _
        have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hsne)
        have hssq : s ^ 2 = ∑ j, w j ^ 2 := Real.sq_sqrt hnn
        have hx : (∑ j, (w j / s) ^ 2) = 1 := by
          have h1 : (∑ j, (w j / s) ^ 2) = (1 / s ^ 2) * ∑ j, w j ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by
              show (w j / s) ^ 2 = 1 / s ^ 2 * w j ^ 2
              rw [div_pow]
              ring)
          rw [h1, ← hssq, one_div, inv_mul_cancel₀ (ne_of_gt (pow_pos hspos 2))]
        have hrow : (∑ j, (Matrix.of (fun (_ : Fin 1) (j : Fin ncols) => w j)) 0 j
            * (w j / s)) = s := by
          have h1 : (∑ j, (Matrix.of (fun (_ : Fin 1) (j : Fin ncols) => w j)) 0 j
              * (w j / s)) = (1 / s) * ∑ j, w j ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by
              show w j * (w j / s) = 1 / s * w j ^ 2
              ring)
          rw [h1, ← hssq, one_div, pow_two, ← mul_assoc, inv_mul_cancel₀ hsne, one_mul]
        have heq : Real.sqrt (∑ i : Fin 1,
            (∑ j, (Matrix.of (fun (_ : Fin 1) (j : Fin ncols) => w j)) i j
              * (w j / s)) ^ 2) = s := by
          rw [Fin.sum_univ_one, hrow, Real.sqrt_sq_eq_abs, abs_of_nonneg hsnn]
        have hmem := opNorm_le_of_mem (Matrix.of (fun (_ : Fin 1) (j : Fin ncols) => w j))
          (fun j => w j / s) hx
        rw [heq] at hmem
        exact hmem
  have base_row_bound : ∀ {κ : Type} [Fintype κ] {ncols : ℕ} (c : κ → ℝ)
      (w : κ → Fin ncols → ℝ) (R : ℝ),
      (∀ i, Real.sqrt (∑ j, w i j ^ 2) ≤ R) → 0 ≤ R →
      Real.sqrt (∑ j, (∑ i, c i * w i j) ^ 2)
        ≤ Real.sqrt (Fintype.card κ : ℝ) * R * Real.sqrt (∑ i, c i ^ 2) := by
    intro κ _ ncols c w R hw hR
    have hA : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (c i))
    have h4 : ∀ i, ∑ j, w i j ^ 2 ≤ R ^ 2 := by
      intro i
      have hnn : 0 ≤ ∑ j, w i j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (w i j))
      have hs := hw i
      have hsnn : 0 ≤ Real.sqrt (∑ j, w i j ^ 2) := Real.sqrt_nonneg _
      calc ∑ j, w i j ^ 2 = (Real.sqrt (∑ j, w i j ^ 2)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ = (Real.sqrt (∑ j, w i j ^ 2)) * (Real.sqrt (∑ j, w i j ^ 2)) := by rw [pow_two]
        _ ≤ R * R := mul_le_mul hs hs hsnn (le_trans hsnn hs)
        _ = R ^ 2 := by rw [pow_two]
    have hmain : (∑ j, (∑ i, c i * w i j) ^ 2)
        ≤ (∑ i, c i ^ 2) * ((Fintype.card κ : ℝ) * R ^ 2) := by
      have h2 : (∑ j, (∑ i, c i * w i j) ^ 2)
          ≤ (∑ i, c i ^ 2) * ∑ j, ∑ i, w i j ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun j _ =>
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun i => c i)
            (fun i => w i j))
      have h3 : (∑ j, ∑ i, w i j ^ 2) = ∑ i, ∑ j, w i j ^ 2 := Finset.sum_comm
      have h5 : (∑ i, ∑ j, w i j ^ 2) ≤ ∑ i, (R ^ 2) :=
        Finset.sum_le_sum (fun i _ => h4 i)
      have h6 : (∑ i : κ, R ^ 2) = (Fintype.card κ : ℝ) * R ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h7 : (∑ j, ∑ i, w i j ^ 2) ≤ (Fintype.card κ : ℝ) * R ^ 2 := by
        rw [h3]
        exact le_trans h5 h6.le
      exact le_trans h2 (mul_le_mul_of_nonneg_left h7 hA)
    have hsqrt : Real.sqrt (∑ j, (∑ i, c i * w i j) ^ 2)
        ≤ Real.sqrt ((∑ i, c i ^ 2) * ((Fintype.card κ : ℝ) * R ^ 2)) :=
      Real.sqrt_le_sqrt hmain
    have heq : Real.sqrt ((∑ i, c i ^ 2) * ((Fintype.card κ : ℝ) * R ^ 2))
        = Real.sqrt (Fintype.card κ : ℝ) * R * Real.sqrt (∑ i, c i ^ 2) := by
      rw [Real.sqrt_mul hA]
      rw [Real.sqrt_mul (Nat.cast_nonneg (Fintype.card κ))]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hR]
      ring
    rw [heq] at hsqrt
    exact hsqrt
  have net0_cases : ∀ {d : ℕ} (N : Net d 0),
      ∃ (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ), N = Net.base d W b := by
    intro d N
    cases N with
    | base _ W b => exact ⟨W, b, rfl⟩
  have sum_affine_combine : ∀ {d : ℕ} {ι : Type} [Fintype ι]
      (Wf : ι → Matrix (Fin 1) (Fin d) ℝ) (bf : ι → Fin 1 → ℝ) (c : ι → ℝ)
      (x : Fin d → ℝ),
      (∑ j, (∑ i, c i * Wf i 0 j) * x j) + (∑ i, c i * bf i 0)
        = ∑ i, c i * ((∑ j, Wf i 0 j * x j) + bf i 0) := by
    intro d ι _ Wf bf c x
    have h1 : (∑ j, (∑ i, c i * Wf i 0 j) * x j)
        = ∑ i, ∑ j, c i * (Wf i 0 j * x j) := by
      have step1 : ∀ j, (∑ i, c i * Wf i 0 j) * x j = ∑ i, c i * Wf i 0 j * x j := by
        intro j
        rw [Finset.sum_mul]
      calc ∑ j, (∑ i, c i * Wf i 0 j) * x j
          = ∑ j, ∑ i, c i * Wf i 0 j * x j :=
            Finset.sum_congr rfl (fun j _ => step1 j)
        _ = ∑ i, ∑ j, c i * Wf i 0 j * x j := Finset.sum_comm
        _ = ∑ i, ∑ j, c i * (Wf i 0 j * x j) :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    calc (∑ j, (∑ i, c i * Wf i 0 j) * x j) + (∑ i, c i * bf i 0)
        = (∑ i, ∑ j, c i * (Wf i 0 j * x j)) + ∑ i, c i * bf i 0 := by rw [h1]
      _ = ∑ i, ((∑ j, c i * (Wf i 0 j * x j)) + c i * bf i 0) := by
          rw [Finset.sum_add_distrib]
      _ = ∑ i, c i * ((∑ j, Wf i 0 j * x j) + bf i 0) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [mul_add, Finset.mul_sum]
  have width_base_bound : ∀ (d Wmax card : ℕ), 0 < card → max d 1 ≤ Wmax →
      max d 1 ≤ card * Wmax := by
    intro d Wmax card hc hmax
    refine le_trans hmax ?_
    calc Wmax = 1 * Wmax := (one_mul Wmax).symm
      _ ≤ card * Wmax := Nat.mul_le_mul hc le_rfl
  have width_base_combine : ∀ {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ)
      (Wmax card : ℕ), 0 < card → max d 1 ≤ Wmax →
      (Net.base d W b).width ≤ card * Wmax := by
    intro d W b Wmax card hc hmax
    exact width_base_bound d Wmax card hc hmax
  have eval_base_combine : ∀ {d : ℕ} {ι : Type} [Fintype ι]
      (Wf : ι → Matrix (Fin 1) (Fin d) ℝ) (bf : ι → Fin 1 → ℝ) (c : ι → ℝ)
      (Nb : ι → Net d 0), (∀ i, Nb i = Net.base d (Wf i) (bf i)) →
      (Net.base d (fun (_ : Fin 1) (j : Fin d) => ∑ i, c i * Wf i 0 j)
        (fun (_ : Fin 1) => ∑ i, c i * bf i 0)).eval
        = fun x => ∑ i, c i * (Nb i).eval x := by
    intro d ι _ Wf bf c Nb hW
    funext x
    show (∑ j, (∑ i, c i * Wf i 0 j) * x j) + (∑ i, c i * bf i 0)
      = ∑ i, c i * ((Nb i).eval x)
    rw [sum_affine_combine Wf bf c x]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hW i]
    rfl
  have sum_le_card_mul : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (Wmax : ℕ),
      (∀ i, m i ≤ Wmax) → (∑ i, m i) ≤ Fintype.card ι * Wmax := by
    intro ι _ m Wmax h
    calc ∑ i, m i ≤ ∑ _i : ι, Wmax := Finset.sum_le_sum (fun i _ => h i)
      _ = Fintype.card ι * Wmax := by
          simp [Finset.sum_const, Finset.card_univ]
  have sqrt_card_ge_one : ∀ {ι : Type} [Fintype ι], 0 < Fintype.card ι →
      1 ≤ Real.sqrt (Fintype.card ι : ℝ) := by
    intro ι _ h
    have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      have h2 : (1 : ℕ) ≤ Fintype.card ι := h
      exact_mod_cast h2
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) := Real.sqrt_le_sqrt h1
  have rho_base_le : ∀ {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ),
      (Net.base d W b).rho ≤ Real.sqrt (∑ j, W 0 j ^ 2) := by
    intro d W b
    show ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} W
      ≤ Real.sqrt (∑ j, W 0 j ^ 2)
    rw [ssnp_singleton]
    refine le_trans (opNorm_le_frob _) (Real.sqrt_le_sqrt ?_)
    have hfin : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
        ∑ j : ↥(Finset.univ : Finset (Fin d)),
          (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
            (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d)) i j) ^ 2)
        = ∑ j : Fin d, W 0 j ^ 2 := by
      rw [show (∑ i : ↥(Finset.univ : Finset (Fin 1)),
          ∑ j : ↥(Finset.univ : Finset (Fin d)),
            (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
              (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d)) i j) ^ 2)
          = ∑ i : Fin 1, ∑ j : Fin d, W i j ^ 2 from by simp]
      rw [Fin.sum_univ_one]
    exact le_of_eq hfin
  have combine_zero_rows : ∀ {d : ℕ} {κ : Type} [Fintype κ] (hcard : 0 < Fintype.card κ)
      (Wf : κ → Matrix (Fin 1) (Fin d) ℝ) (bf : κ → Fin 1 → ℝ) (c : κ → ℝ)
      (R : ℝ) (Wmax : ℕ),
      (∀ i, Real.sqrt (∑ j, Wf i 0 j ^ 2) ≤ R) → 0 ≤ R → max d 1 ≤ Wmax →
      ∃ N : Net d 0,
        N.eval = (fun x => ∑ i, c i * ((∑ j, Wf i 0 j * x j) + bf i 0)) ∧
          N.width ≤ Fintype.card κ * Wmax ∧
            N.rho ≤ Real.sqrt (Fintype.card κ : ℝ) * R * Real.sqrt (∑ i, c i ^ 2) := by
    intro d κ _ hcard Wf bf c R Wmax hrows hR hwid
    refine ⟨Net.base d (fun (_ : Fin 1) (j : Fin d) => ∑ i, c i * Wf i 0 j)
      (fun (_ : Fin 1) => ∑ i, c i * bf i 0), ?_, ?_, ?_⟩
    · funext x
      exact sum_affine_combine Wf bf c x
    · exact width_base_combine _ _ Wmax (Fintype.card κ) hcard hwid
    · refine le_trans (rho_base_le (fun (_ : Fin 1) (j : Fin d) => ∑ i, c i * Wf i 0 j)
        (fun (_ : Fin 1) => ∑ i, c i * bf i 0)) ?_
      refine le_trans (base_row_bound c (fun i j => Wf i 0 j) R hrows hR) ?_
      exact le_rfl
  have rho_base_ge : ∀ {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ),
      Real.sqrt (∑ j, W 0 j ^ 2) ≤ (Net.base d W b).rho := by
    intro d W b
    have hle : opNormSpectral (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
        (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d)))
        ≤ (Net.base d W b).rho :=
      le_ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} W
        (Finset.mem_singleton_self _) (Finset.mem_singleton_self _)
    refine le_trans ?_ hle
    have hnn : 0 ≤ ∑ j : Fin d, W 0 j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · rw [← h0, Real.sqrt_zero]
      exact opNorm_nonneg _
    · set s := Real.sqrt (∑ j : Fin d, W 0 j ^ 2) with hsdef
      have hsnn : 0 ≤ s := Real.sqrt_nonneg _
      have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hsne)
      have hssq : s ^ 2 = ∑ j : Fin d, W 0 j ^ 2 := Real.sq_sqrt hnn
      have hx1 : (∑ j : Fin d, (W 0 j / s) ^ 2) = 1 := by
        have h1 : (∑ j : Fin d, (W 0 j / s) ^ 2) = (1 / s ^ 2) * ∑ j : Fin d, W 0 j ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by
            show (W 0 j / s) ^ 2 = 1 / s ^ 2 * W 0 j ^ 2
            rw [div_pow]
            ring)
        rw [h1, ← hssq, one_div, inv_mul_cancel₀ (ne_of_gt (pow_pos hspos 2))]
      have hrow1 : (∑ j : Fin d, W 0 j * (W 0 j / s)) = s := by
        have h1 : (∑ j : Fin d, W 0 j * (W 0 j / s)) = (1 / s) * ∑ j : Fin d, W 0 j ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by
            show W 0 j * (W 0 j / s) = 1 / s * W 0 j ^ 2
            ring)
        rw [h1, ← hssq, one_div, pow_two, ← mul_assoc, inv_mul_cancel₀ hsne, one_mul]
      have hx : (∑ j : ↥(Finset.univ : Finset (Fin d)), (W 0 (↑j) / s) ^ 2) = 1 := by
        have h2 : (∑ j : ↥(Finset.univ : Finset (Fin d)), (W 0 (↑j) / s) ^ 2)
            = ∑ j : Fin d, (W 0 j / s) ^ 2 := by simp
        rw [h2]
        exact hx1
      have houter_eq : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
          (∑ j : ↥(Finset.univ : Finset (Fin d)),
            (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
              (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d))) i j
              * (W 0 (↑j) / s)) ^ 2)
          = ∑ i : Fin 1, (∑ j : Fin d, W i j * (W 0 j / s)) ^ 2 := by
        simp
      have hstep2 : (∑ i : Fin 1, (∑ j : Fin d, W i j * (W 0 j / s)) ^ 2) = s ^ 2 := by
        rw [Fin.sum_univ_one, hrow1]
      have heq : Real.sqrt (∑ i : ↥(Finset.univ : Finset (Fin 1)),
          (∑ j : ↥(Finset.univ : Finset (Fin d)),
            (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
              (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d))) i j
              * (W 0 (↑j) / s)) ^ 2) = s := by
        rw [houter_eq, hstep2, Real.sqrt_sq_eq_abs, abs_of_nonneg hsnn]
      have hmem := opNorm_le_of_mem (W.submatrix
          (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
          (fun j : ↥(Finset.univ : Finset (Fin d)) => (j : Fin d)))
        (fun j : ↥(Finset.univ : Finset (Fin d)) => W 0 (↑j) / s) hx
      rw [heq] at hmem
      exact hmem
  have combine_zero : ∀ (d : ℕ) (ι : Type) [Fintype ι] (hcard : 0 < Fintype.card ι)
      (Nb : ι → Net d 0) (c : ι → ℝ) (Wmax : ℕ) (R : ℝ)
      (hwidth : ∀ i, (Nb i).width ≤ Wmax) (hrho : ∀ i, (Nb i).rho ≤ R) (hR : 0 ≤ R),
      ∃ N : Net d 0,
        N.eval = (fun x : Fin d → ℝ => ∑ i, c i * (Nb i).eval x) ∧
          N.width ≤ Fintype.card ι * Wmax ∧
            N.rho ≤ Real.sqrt (Fintype.card ι : ℝ) * R * Real.sqrt (∑ i, c i ^ 2) := by
    intro d ι _ hcard Nb c Wmax R hwidth hrho hR
    classical
    choose Wf bf hW using fun i => net0_cases (Nb i)
    have hne : (Finset.univ : Finset ι).Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
      have hc : Fintype.card ι = 0 := by
        rw [← Finset.card_univ, hemp]
        simp
      omega
    obtain ⟨i0, -⟩ := hne
    have hwid : max d 1 ≤ Wmax :=
      max_le (le_trans (width_ge_d (Nb i0)) (hwidth i0))
        (le_trans (width_ge_one (Nb i0)) (hwidth i0))
    have hrows : ∀ i, Real.sqrt (∑ j, Wf i 0 j ^ 2) ≤ R := by
      intro i
      have h1 : Real.sqrt (∑ j, Wf i 0 j ^ 2) ≤ (Nb i).rho := by
        rw [hW i]
        exact rho_base_ge (Wf i) (bf i)
      exact le_trans h1 (hrho i)
    obtain ⟨N, hN1, hN2, hN3⟩ := combine_zero_rows hcard Wf bf c R Wmax hrows hR hwid
    refine ⟨N, ?_, hN2, hN3⟩
    rw [hN1]
    funext x
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hW i]
    rfl
  have rhoAux_mono : ∀ (d D : ℕ) (N : Net d D) {I0 I0' : Finset (Finset (Fin d))},
      I0 ⊆ I0' → N.rhoAux I0 ≤ N.rhoAux I0' := by
    intro d D N
    induction N with
    | base d W b =>
        intro I0 I0' h
        exact ssnp_mono ({Finset.univ} : Finset (Finset (Fin 1))) {Finset.univ} I0 I0' W
          (fun J hJ => hJ) h
    | step m W b rest ih =>
        intro I0 I0' h
        exact mul_le_mul_of_nonneg_right
          (ssnp_mono (admissibleIdx W b) (admissibleIdx W b) I0 I0' W (fun J hJ => hJ) h)
          (rhoAux_nonneg rest (admissibleIdx W b))
  have fac_step_succ : ∀ (d D m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D) (I0 : Finset (Finset (Fin d))) (j : Fin (D + 1)),
      fac d (D + 1) (Net.step m W b rest) I0 j.succ
        = fac m D rest (admissibleIdx W b) j := fun _ _ _ _ _ _ _ _ => rfl
  have admissibleIdx_singleton : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) (i : Fin nrows), ({i} : Finset (Fin nrows)) ∈ admissibleIdx W b := by
    intro ncols nrows W b i
    rw [admissibleIdx_mem_iff]
    intro i' hi' j' hj' hij
    rw [Finset.mem_singleton] at hi' hj'
    exact absurd (hi'.trans hj'.symm) hij
  have rhoAux_step : ∀ (d D m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D) (I0 : Finset (Finset (Fin d))),
      (Net.step m W b rest).rhoAux I0
        = ssnpNorm (admissibleIdx W b) I0 W * rest.rhoAux (admissibleIdx W b) :=
    fun _ _ _ _ _ _ _ => rfl
  have rhoAux_base : ∀ (d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ)
      (I0 : Finset (Finset (Fin d))),
      (Net.base d W b).rhoAux I0 = ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W :=
    fun _ _ _ _ => rfl
  have width_step : ∀ (d D m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D) (c : ℕ), d ≤ c → rest.width ≤ c → (Net.step m W b rest).width ≤ c := by
    intro d D m W b rest c hd hr
    show max d rest.width ≤ c
    exact max_le hd hr
  have fac_zero_step : ∀ (d D m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D) (I0 : Finset (Finset (Fin d))),
      fac d (D + 1) (Net.step m W b rest) I0 0 = ssnpNorm (admissibleIdx W b) I0 W :=
    fun _ _ _ _ _ _ _ => rfl
  have sigmaFinEquiv : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ),
      (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i) := by
    intro ι _ m
    have h : Fintype.card (Σ i : ι, Fin (m i)) = ∑ i, m i := by
      rw [Fintype.card_sigma]
      simp
    exact h ▸ Fintype.equivFin (Σ i : ι, Fin (m i))
  have sigmaFin_sum : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i)) (f : Fin (∑ i, m i) → ℝ),
      (∑ r : Fin (∑ i, m i), f r) = ∑ i, ∑ j : Fin (m i), f (e ⟨i, j⟩) := by
    intro ι _ m e f
    rw [← e.sum_comp]
    rw [Fintype.sum_sigma]
  have admIdx_vstack : ∀ {d : ℕ} {ι : Type} [Fintype ι] (p : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ) (I : Finset (Fin (∑ i, p i))),
      I ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
          (fun r => a (e.symm r).1 (e.symm r).2) →
      ∀ i, (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I))
        ∈ admissibleIdx (A i) (a i) := by
    intro d ι _ p e A a I hI i
    rw [admissibleIdx_mem_iff] at hI ⊢
    intro j₁ hj₁ j₂ hj₂ hne heq
    have hF1 : ((fun j => A (e.symm (e ⟨i, j₁⟩)).1 (e.symm (e ⟨i, j₁⟩)).2 j),
        a (e.symm (e ⟨i, j₁⟩)).1 (e.symm (e ⟨i, j₁⟩)).2) = (A i j₁, a i j₁) := by
      have h := congrArg (fun s : (Σ i : ι, Fin (p i)) =>
        ((fun j => A s.1 s.2 j), a s.1 s.2))
        (Equiv.symm_apply_apply e (⟨i, j₁⟩ : Σ i : ι, Fin (p i)))
      simpa using h
    have hF2 : ((fun j => A (e.symm (e ⟨i, j₂⟩)).1 (e.symm (e ⟨i, j₂⟩)).2 j),
        a (e.symm (e ⟨i, j₂⟩)).1 (e.symm (e ⟨i, j₂⟩)).2) = (A i j₂, a i j₂) := by
      have h := congrArg (fun s : (Σ i : ι, Fin (p i)) =>
        ((fun j => A s.1 s.2 j), a s.1 s.2))
        (Equiv.symm_apply_apply e (⟨i, j₂⟩ : Σ i : ι, Fin (p i)))
      simpa using h
    refine hI (e ⟨i, j₁⟩) (Finset.mem_filter.mp hj₁).2 (e ⟨i, j₂⟩)
      (Finset.mem_filter.mp hj₂).2 ?_ ?_
    · intro h
      exact hne (Fin.ext (congrArg
        (fun x : (Σ i : ι, Fin (p i)) => (x.2 : ℕ)) (e.injective h)))
    · rw [hF1, hF2]
      exact heq
  have eval_bdiag_base : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (Wf : (i : ι) → Matrix (Fin 1) (Fin (m i)) ℝ)
      (bf : (i : ι) → Fin 1 → ℝ) (c : ι → ℝ),
      (Net.base (∑ i, m i)
        (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
          c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2)
        (fun (_ : Fin 1) => ∑ i, c i * bf i 0)).eval
        = fun x : Fin (∑ i, m i) → ℝ =>
            ∑ i, c i * ((∑ j, Wf i 0 j * x (e ⟨i, j⟩)) + bf i 0) := by
    intro ι _ m e Wf bf c
    funext x
    show (∑ s, (c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2) * x s)
        + (∑ i, c i * bf i 0)
      = ∑ i, c i * ((∑ j, Wf i 0 j * x (e ⟨i, j⟩)) + bf i 0)
    have hG : ∀ (i : ι) (j : Fin (m i)),
        c (e.symm (e ⟨i, j⟩)).1 * Wf (e.symm (e ⟨i, j⟩)).1 0 (e.symm (e ⟨i, j⟩)).2
          = c i * Wf i 0 j := by
      intro i j
      have h := congrArg (fun p : (Σ i : ι, Fin (m i)) => c p.1 * Wf p.1 0 p.2)
        (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (m i)))
      simpa using h
    have h1 : (∑ s, (c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2) * x s)
        = ∑ i, ∑ j : Fin (m i), (c i * Wf i 0 j) * x (e ⟨i, j⟩) := by
      rw [sigmaFin_sum m e
        (fun s => (c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2) * x s)]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      rw [hG i j]
    have h2 : (∑ i, ∑ j : Fin (m i), (c i * Wf i 0 j) * x (e ⟨i, j⟩))
        = ∑ i, c i * ∑ j : Fin (m i), Wf i 0 j * x (e ⟨i, j⟩) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    calc (∑ s, (c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2) * x s)
          + (∑ i, c i * bf i 0)
        = (∑ i, c i * ∑ j : Fin (m i), Wf i 0 j * x (e ⟨i, j⟩)) + ∑ i, c i * bf i 0 := by
          rw [h1, h2]
      _ = ∑ i, c i * ((∑ j : Fin (m i), Wf i 0 j * x (e ⟨i, j⟩)) + bf i 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [mul_add]
  have sum_coe_sort : ∀ {n : ℕ} (J : Finset (Fin n)) (f : Fin n → ℝ),
      (∑ j : ↥J, f (↑j)) = ∑ j ∈ J, f j := by
    intro n J f
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach J f
  have sum_subset_le : ∀ {n : ℕ} (J : Finset (Fin n)) (f : Fin n → ℝ),
      (∀ j, 0 ≤ f j) → (∑ j ∈ J, f j) ≤ ∑ j, f j := by
    intro n J f hf
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun j _ _ => hf j)
  have ssnp_base_row_le : ∀ {ncols : ℕ} (I0 : Finset (Finset (Fin ncols)))
      (W : Matrix (Fin 1) (Fin ncols) ℝ),
      ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W ≤ Real.sqrt (∑ j, W 0 j ^ 2) := by
    intro ncols I0 W
    refine ssnp_le _ _ W _ (fun I hI J hJ => ?_) (Real.sqrt_nonneg _)
    rw [Finset.mem_singleton] at hI
    subst hI
    refine le_trans (opNorm_le_frob _) (Real.sqrt_le_sqrt ?_)
    have h1a : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
        ∑ j : ↥J, (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
          (fun j : ↥J => (j : Fin ncols))) i j ^ 2) = ∑ j : ↥J, W 0 (↑j) ^ 2 := by
      simp
    have hb : (∑ j : ↥J, W 0 (↑j) ^ 2) = ∑ j ∈ J, W 0 j ^ 2 :=
      sum_coe_sort J (fun j => W 0 j ^ 2)
    rw [h1a, hb]
    exact sum_subset_le J (fun j => W 0 j ^ 2) (fun j => sq_nonneg _)
  have row_sq_le_ssnp : ∀ {ncols : ℕ} (I0 : Finset (Finset (Fin ncols)))
      (W : Matrix (Fin 1) (Fin ncols) ℝ) (J : Finset (Fin ncols)), J ∈ I0 →
      (∑ j ∈ J, W 0 j ^ 2) ≤ (ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W) ^ 2 := by
    intro ncols I0 W J hJ
    have hSnn : 0 ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W := ssnp_nonneg _ _ _
    have hle : opNormSpectral (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
        (fun j : ↥J => (j : Fin ncols)))
        ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W :=
      le_ssnpNorm _ _ W (Finset.mem_singleton_self _) hJ
    have hnn : 0 ≤ ∑ j : ↥J, (W 0 (↑j)) ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hcoe : (∑ j ∈ J, W 0 j ^ 2) = ∑ j : ↥J, (W 0 (↑j)) ^ 2 :=
      (sum_coe_sort J (fun j => W 0 j ^ 2)).symm
    have hmain : (∑ j : ↥J, (W 0 (↑j)) ^ 2)
        ≤ (opNormSpectral (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
          (fun j : ↥J => (j : Fin ncols)))) ^ 2 := by
      rcases eq_or_lt_of_le hnn with h0 | hpos
      · rw [← h0]
        exact sq_nonneg _
      · set s := Real.sqrt (∑ j : ↥J, (W 0 (↑j)) ^ 2) with hsdef
        have hsnn : 0 ≤ s := Real.sqrt_nonneg _
        have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        have hspos : 0 < s := lt_of_le_of_ne hsnn (Ne.symm hsne)
        have hssq : s ^ 2 = ∑ j : ↥J, (W 0 (↑j)) ^ 2 := Real.sq_sqrt hnn
        have hx : (∑ j : ↥J, (W 0 (↑j) / s) ^ 2) = 1 := by
          have h1 : (∑ j : ↥J, (W 0 (↑j) / s) ^ 2)
              = (1 / s ^ 2) * ∑ j : ↥J, (W 0 (↑j)) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by
              show (W 0 (↑j) / s) ^ 2 = 1 / s ^ 2 * W 0 (↑j) ^ 2
              rw [div_pow]
              ring)
          rw [h1, ← hssq, one_div, inv_mul_cancel₀ (ne_of_gt (pow_pos hspos 2))]
        have hrow : (∑ j : ↥J, (W 0 (↑j)) * (W 0 (↑j) / s)) = s := by
          have h1 : (∑ j : ↥J, (W 0 (↑j)) * (W 0 (↑j) / s))
              = (1 / s) * ∑ j : ↥J, (W 0 (↑j)) ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by
              show W 0 (↑j) * (W 0 (↑j) / s) = 1 / s * W 0 (↑j) ^ 2
              ring)
          rw [h1, ← hssq, one_div, pow_two, ← mul_assoc, inv_mul_cancel₀ hsne, one_mul]
        have houter_eq : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
            (∑ j : ↥J, (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
              (fun j : ↥J => (j : Fin ncols))) i j * (W 0 (↑j) / s)) ^ 2)
            = ∑ i : Fin 1, (∑ j : ↥J, W i (↑j) * (W 0 (↑j) / s)) ^ 2 := by
          simp
        have hstep2 : (∑ i : Fin 1, (∑ j : ↥J, W i (↑j) * (W 0 (↑j) / s)) ^ 2) = s ^ 2 := by
          rw [Fin.sum_univ_one, hrow]
        have heq : Real.sqrt (∑ i : ↥(Finset.univ : Finset (Fin 1)),
            (∑ j : ↥J, (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
              (fun j : ↥J => (j : Fin ncols))) i j * (W 0 (↑j) / s)) ^ 2) = s := by
          rw [houter_eq, hstep2, Real.sqrt_sq_eq_abs, abs_of_nonneg hsnn]
        have hmem := opNorm_le_of_mem (W.submatrix
            (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
            (fun j : ↥J => (j : Fin ncols)))
          (fun j : ↥J => W 0 (↑j) / s) hx
        rw [heq] at hmem
        have h2 := mul_le_mul hmem hmem hsnn (le_trans hsnn hmem)
        rw [← hssq]
        simpa [pow_two] using h2
    calc (∑ j ∈ J, W 0 j ^ 2) = ∑ j : ↥J, (W 0 (↑j)) ^ 2 := hcoe
      _ ≤ (opNormSpectral (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
            (fun j : ↥J => (j : Fin ncols)))) ^ 2 := hmain
      _ ≤ (ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W) ^ 2 := by
          have h := mul_le_mul hle hle (opNorm_nonneg _) hSnn
          simpa [pow_two] using h
  have sum_filter_ite : ∀ {n : ℕ} (J : Finset (Fin n)) (f : Fin n → ℝ),
      (∑ j ∈ J, f j) = ∑ j : Fin n, (if j ∈ J then f j else 0) := by
    intro n J f
    conv_lhs => rw [show J = Finset.univ.filter (fun j : Fin n => j ∈ J) from by
      ext j
      simp]
    rw [Finset.sum_filter]
  have blkDecomp : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (J : Finset (Fin (∑ i, m i))) (f : Fin (∑ i, m i) → ℝ),
      (∑ s ∈ J, f s)
        = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)),
            f (e ⟨i, j⟩) := by
    intro ι _ m e J f
    rw [sum_filter_ite J f]
    rw [sigmaFin_sum m e (fun s => if s ∈ J then f s else 0)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sum_filter_ite (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J))
      (fun j => f (e ⟨i, j⟩))]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : e ⟨i, j⟩ ∈ J
    · have hjS : j ∈ (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)) := by
        rw [Finset.mem_filter_univ]
        exact h
      simp only [if_pos h, if_pos hjS]
    · have hjS : j ∉ (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)) := by
        rw [Finset.mem_filter_univ]
        exact h
      simp only [if_neg h, if_neg hjS]
  have blkDecomp_sub : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (J : Finset (Fin (∑ i, m i))) (f : Fin (∑ i, m i) → ℝ),
      (∑ s : ↥J, f (↑s))
        = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)),
            f (e ⟨i, j⟩) := by
    intro ι _ m e J f
    rw [sum_coe_sort J f]
    exact blkDecomp m e J f
  have opNorm_row_sub : ∀ {ncols : ℕ} (W : Matrix (Fin 1) (Fin ncols) ℝ)
      (J : Finset (Fin ncols)),
      opNormSpectral (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
        (fun j : ↥J => (j : Fin ncols))) ≤ Real.sqrt (∑ j ∈ J, W 0 j ^ 2) := by
    intro ncols W J
    refine le_trans (opNorm_le_frob _) (Real.sqrt_le_sqrt ?_)
    have h1a : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
        ∑ j : ↥J, (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
          (fun j : ↥J => (j : Fin ncols))) i j ^ 2) = ∑ j : ↥J, W 0 (↑j) ^ 2 := by
      simp
    have hb : (∑ j : ↥J, W 0 (↑j) ^ 2) = ∑ j ∈ J, W 0 j ^ 2 :=
      sum_coe_sort J (fun j => W 0 j ^ 2)
    rw [h1a, hb]
  have final_row_bound : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (w : (i : ι) → Fin (m i) → ℝ) (c r : ι → ℝ)
      (J : Finset (Fin (∑ i, m i))),
      (∀ i, (∑ j ∈ Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J), (w i j) ^ 2)
        ≤ (r i) ^ 2) →
      (∑ s ∈ J, (c (e.symm s).1 * w (e.symm s).1 (e.symm s).2) ^ 2)
        ≤ ∑ i, (c i) ^ 2 * (r i) ^ 2 := by
    intro ι _ m e w c r J hJ
    calc (∑ s ∈ J, (c (e.symm s).1 * w (e.symm s).1 (e.symm s).2) ^ 2)
        = ∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J),
              (c (e.symm (e ⟨i, j⟩)).1 * w (e.symm (e ⟨i, j⟩)).1
                (e.symm (e ⟨i, j⟩)).2) ^ 2 :=
          blkDecomp m e J (fun s => (c (e.symm s).1 * w (e.symm s).1 (e.symm s).2) ^ 2)
      _ ≤ ∑ i, (c i) ^ 2 * (r i) ^ 2 := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          have hval : ∀ j : Fin (m i),
              (c (e.symm (e ⟨i, j⟩)).1 * w (e.symm (e ⟨i, j⟩)).1
                (e.symm (e ⟨i, j⟩)).2) ^ 2 = (c i * w i j) ^ 2 := by
            intro j
            have h := congrArg (fun t : ℝ => t ^ 2)
              (congrArg (fun p : (Σ i : ι, Fin (m i)) => c p.1 * w p.1 p.2)
                (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (m i))))
            simpa using h
          calc (∑ j ∈ Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J),
                (c (e.symm (e ⟨i, j⟩)).1 * w (e.symm (e ⟨i, j⟩)).1
                  (e.symm (e ⟨i, j⟩)).2) ^ 2)
              = ∑ j ∈ Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J),
                  (c i * w i j) ^ 2 := Finset.sum_congr rfl (fun j _ => hval j)
            _ = (c i) ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J),
                  (w i j) ^ 2 := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl (fun j _ => by ring)
            _ ≤ (c i) ^ 2 * (r i) ^ 2 := mul_le_mul_of_nonneg_left (hJ i) (sq_nonneg _)
  have final_row_opNorm : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (w : (i : ι) → Fin (m i) → ℝ) (c r : ι → ℝ)
      (J : Finset (Fin (∑ i, m i))),
      (∀ i, (∑ j ∈ Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J), (w i j) ^ 2)
        ≤ (r i) ^ 2) →
      opNormSpectral ((Matrix.of (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
          c (e.symm s).1 * w (e.symm s).1 (e.symm s).2)).submatrix
        (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
        (fun j : ↥J => (j : Fin (∑ i, m i))))
        ≤ Real.sqrt (∑ i, (c i) ^ 2 * (r i) ^ 2) := by
    intro ι _ m e w c r J hJ
    refine le_trans (opNorm_row_sub
      (Matrix.of (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
        c (e.symm s).1 * w (e.symm s).1 (e.symm s).2)) J) ?_
    exact Real.sqrt_le_sqrt (final_row_bound m e w c r J hJ)
  have vstack_opNorm_le : ∀ {d : ℕ} {ι : Type} [Fintype ι] (p : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ)
      (J0 : Finset (Finset (Fin d))) (g : ℝ), 0 ≤ g →
      (∀ I ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
            (fun r => a (e.symm r).1 (e.symm r).2),
        ∀ J ∈ J0, ∀ i,
          opNormSpectral ((A i).submatrix
            (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)) =>
              (j : Fin (p i)))
            (fun j : ↥J => (j : Fin d))) ≤ g) →
      ssnpNorm (admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
            (fun r => a (e.symm r).1 (e.symm r).2)) J0
          (fun r j => A (e.symm r).1 (e.symm r).2 j)
        ≤ Real.sqrt (Fintype.card ι : ℝ) * g := by
    intro d ι _ p e A a J0 g hg hbound
    have hr : 0 ≤ Real.sqrt (Fintype.card ι : ℝ) * g :=
      mul_nonneg (Real.sqrt_nonneg _) hg
    refine ssnp_le _ _ _ _ (fun I hI J hJ => ?_) hr
    refine opNorm_le_of_bound _ _ (fun x hx => ?_) hr
    have hgoal_eq : (∑ r : ↥I, (∑ j : ↥J,
        (fun r j => A (e.symm r).1 (e.symm r).2 j) (↑r) (↑j) * x j) ^ 2)
        = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)),
            (∑ j' : ↥J, (fun r j => A (e.symm r).1 (e.symm r).2 j) (e ⟨i, j⟩)
              (↑j') * x j') ^ 2 :=
      blkDecomp_sub p e I (fun r => (∑ j : ↥J,
        (fun r j => A (e.symm r).1 (e.symm r).2 j) r (↑j) * x j) ^ 2)
    have hblk : ∀ i, (∑ j ∈ (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)),
        (∑ j' : ↥J, (fun r j => A (e.symm r).1 (e.symm r).2 j) (e ⟨i, j⟩)
          (↑j') * x j') ^ 2) ≤ g ^ 2 := by
      intro i
      set K : Finset (Fin (p i)) :=
        Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I) with hK
      have hpt : ∀ j : Fin (p i), ∀ j' : ↥J,
          (fun r j => A (e.symm r).1 (e.symm r).2 j) (e ⟨i, j⟩) (↑j') = A i j (↑j') := by
        intro j j'
        exact congrArg (fun s : (Σ i : ι, Fin (p i)) => A s.1 s.2 (↑j'))
          (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (p i)))
      have hval : ∀ j : Fin (p i),
          (∑ j' : ↥J, (fun r j => A (e.symm r).1 (e.symm r).2 j) (e ⟨i, j⟩)
            (↑j') * x j') ^ 2 = (∑ j' : ↥J, A i j (↑j') * x j') ^ 2 := by
        intro j
        rw [show (∑ j' : ↥J, (fun r j => A (e.symm r).1 (e.symm r).2 j) (e ⟨i, j⟩)
              (↑j') * x j') = ∑ j' : ↥J, A i j (↑j') * x j' from
          Finset.sum_congr rfl (fun j' _ => by rw [hpt j j'])]
      rw [Finset.sum_congr rfl (fun j _ => hval j)]
      rw [(sum_coe_sort K (fun j => (∑ j' : ↥J, A i j (↑j') * x j') ^ 2)).symm]
      have hSnn : 0 ≤ ∑ j : ↥K, (∑ j' : ↥J, A i ↑j (↑j') * x j') ^ 2 :=
        Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hop := le_trans (opNorm_le_of_mem ((A i).submatrix
        (fun j : ↥K => (j : Fin (p i))) (fun j : ↥J => (j : Fin d))) x hx)
        (hbound I hI J hJ i)
      have h1 := mul_le_mul hop hop (Real.sqrt_nonneg _)
        (le_trans (Real.sqrt_nonneg _) hop)
      have h2 : Real.sqrt (∑ j : ↥K, (∑ j' : ↥J, A i ↑j (↑j') * x j') ^ 2)
          * Real.sqrt (∑ j : ↥K, (∑ j' : ↥J, A i ↑j (↑j') * x j') ^ 2)
          = ∑ j : ↥K, (∑ j' : ↥J, A i ↑j (↑j') * x j') ^ 2 := by
        rw [← pow_two, Real.sq_sqrt hSnn]
      have h1' : Real.sqrt (∑ j : ↥K, (∑ j' : ↥J, A i ↑j (↑j') * x j') ^ 2)
          * Real.sqrt (∑ j : ↥K, (∑ j' : ↥J, A i ↑j (↑j') * x j') ^ 2) ≤ g * g := h1
      rw [h2] at h1'
      simpa [pow_two] using h1'
    have hinner : (∑ r : ↥I, (∑ j : ↥J,
        (fun r j => A (e.symm r).1 (e.symm r).2 j) (↑r) (↑j) * x j) ^ 2)
        ≤ ∑ i : ι, g ^ 2 := by
      rw [hgoal_eq]
      exact Finset.sum_le_sum (fun i _ => hblk i)
    refine le_trans (Real.sqrt_le_sqrt hinner) (le_of_eq ?_)
    have hc : (∑ i : ι, g ^ 2) = (Fintype.card ι : ℝ) * g ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hc, Real.sqrt_mul (Nat.cast_nonneg (Fintype.card ι)), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hg]
  have opNorm_block_mul : ∀ {p q : ℕ} (B : Matrix (Fin p) (Fin q) ℝ) (K : Finset (Fin p))
      (L : Finset (Fin q)) (g : ℝ), 0 ≤ g →
      opNormSpectral (B.submatrix (fun j : ↥K => (j : Fin p))
        (fun j : ↥L => (j : Fin q))) ≤ g →
      ∀ y : Fin q → ℝ,
        (∑ j ∈ K, (∑ r ∈ L, B j r * y r) ^ 2) ≤ g ^ 2 * (∑ r ∈ L, y r ^ 2) := by
    intro p q B K L g hg hop y
    set S : ℝ := ∑ r ∈ L, y r ^ 2 with hS
    set X : ℝ := ∑ j ∈ K, (∑ r ∈ L, B j r * y r) ^ 2 with hXdef
    have hSnn : 0 ≤ S := Finset.sum_nonneg (fun r _ => sq_nonneg (y r))
    rcases eq_or_lt_of_le hSnn with hS0 | hSpos
    · have hy0 : ∀ r ∈ L, y r = 0 := by
        intro r hr
        have h3 : y r ^ 2 ≤ S :=
          Finset.single_le_sum (f := fun r => y r ^ 2) (fun r _ => sq_nonneg (y r)) hr
        have h4 : y r ^ 2 = 0 := by linarith [sq_nonneg (y r)]
        rw [pow_two] at h4
        exact mul_self_eq_zero.mp h4
      have hX0 : X = 0 := by
        rw [hXdef]
        exact Finset.sum_eq_zero (fun j _ => by
          have h5 : (∑ r ∈ L, B j r * y r) = 0 :=
            Finset.sum_eq_zero (fun r hr => by rw [hy0 r hr, mul_zero])
          rw [h5]
          ring)
      rw [hX0, hS0.symm]
      simp
    · set s := Real.sqrt S with hsdef
      have hsne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hSpos)
      have hssq : s ^ 2 = S := Real.sq_sqrt hSnn
      have hScoe : (∑ r : ↥L, y (↑r) ^ 2) = S := by
        rw [hS]
        exact sum_coe_sort L (fun r => y r ^ 2)
      have hu : (∑ r : ↥L, (y (↑r) / s) ^ 2) = 1 := by
        have h1 : (∑ r : ↥L, (y (↑r) / s) ^ 2)
            = (1 / s ^ 2) * ∑ r : ↥L, y (↑r) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun r _ => by
            show (y (↑r) / s) ^ 2 = 1 / s ^ 2 * y (↑r) ^ 2
            rw [div_pow]
            ring)
        rw [h1, hScoe, hssq, one_div, inv_mul_cancel₀ (ne_of_gt hSpos)]
      have hmem := opNorm_le_of_mem (B.submatrix (fun j : ↥K => (j : Fin p))
        (fun j : ↥L => (j : Fin q))) (fun r : ↥L => y (↑r) / s) hu
      have hT : (∑ j : ↥K, (∑ r : ↥L, B (↑j) (↑r) * (y (↑r) / s)) ^ 2)
          = (1 / S) * X := by
        have hrow : ∀ j : ↥K, (∑ r : ↥L, B (↑j) (↑r) * (y (↑r) / s))
            = (1 / s) * (∑ r : ↥L, B (↑j) (↑r) * y (↑r)) := by
          intro j
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun r _ => by ring)
        calc (∑ j : ↥K, (∑ r : ↥L, B (↑j) (↑r) * (y (↑r) / s)) ^ 2)
            = ∑ j : ↥K, (1 / s) ^ 2 * (∑ r : ↥L, B (↑j) (↑r) * y (↑r)) ^ 2 :=
              Finset.sum_congr rfl (fun j _ => by rw [hrow j]; ring)
          _ = (1 / s) ^ 2 * ∑ j : ↥K, (∑ r : ↥L, B (↑j) (↑r) * y (↑r)) ^ 2 := by
              rw [Finset.mul_sum]
          _ = (1 / S) * X := by
              have hcoe : (∑ j : ↥K, (∑ r : ↥L, B (↑j) (↑r) * y (↑r)) ^ 2) = X := by
                rw [hXdef]
                refine Eq.trans
                  (sum_coe_sort K (fun j => (∑ r : ↥L, B j (↑r) * y (↑r)) ^ 2)) ?_
                refine Finset.sum_congr rfl (fun j _ => ?_)
                rw [show (∑ r : ↥L, B j (↑r) * y (↑r)) = ∑ r ∈ L, B j r * y r from
                  sum_coe_sort L (fun r => B j r * y r)]
              have h1s : (1 / s) ^ 2 = 1 / S := by
                rw [div_pow, one_pow, hssq]
              rw [h1s, hcoe]
      have hX : (1 / S) * X ≤ g ^ 2 := by
        rw [← hT]
        exact (Real.sqrt_le_iff.mp (le_trans hmem hop)).2
      have h3 : S * ((1 / S) * X) = X := by
        rw [← mul_assoc, one_div, mul_inv_cancel₀ (ne_of_gt hSpos), one_mul]
      have h2 : X ≤ S * g ^ 2 := by
        have h4 := mul_le_mul_of_nonneg_left hX (le_of_lt hSpos)
        rwa [h3] at h4
      calc X ≤ S * g ^ 2 := h2
        _ = g ^ 2 * S := by ring
  have bdiag_opNorm_le : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (p q : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (f : (Σ i : ι, Fin (q i)) ≃ Fin (∑ i, q i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin (q i)) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ)
      (J0 : Finset (Finset (Fin (∑ i, q i)))) (g : ℝ), 0 ≤ g →
      (∀ I ∈ admissibleIdx (fun r s => if h : (e.symm r).1 = (f.symm s).1 then
            A (e.symm r).1 (e.symm r).2 (Fin.cast (congrArg q h).symm (f.symm s).2)
          else 0)
          (fun r => a (e.symm r).1 (e.symm r).2),
        ∀ J ∈ J0, ∀ i,
          opNormSpectral ((A i).submatrix
            (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)) =>
              (j : Fin (p i)))
            (fun j : ↥(Finset.univ.filter (fun j : Fin (q i) => f ⟨i, j⟩ ∈ J)) =>
              (j : Fin (q i)))) ≤ g) →
      ssnpNorm (admissibleIdx (fun r s => if h : (e.symm r).1 = (f.symm s).1 then
            A (e.symm r).1 (e.symm r).2 (Fin.cast (congrArg q h).symm (f.symm s).2)
          else 0)
          (fun r => a (e.symm r).1 (e.symm r).2)) J0
        (fun r s => if h : (e.symm r).1 = (f.symm s).1 then
          A (e.symm r).1 (e.symm r).2 (Fin.cast (congrArg q h).symm (f.symm s).2)
        else 0)
        ≤ g := by
    intro ι _ _ p q e f A a J0 g hg hbound
    set Wf : Matrix (Fin (∑ i, p i)) (Fin (∑ i, q i)) ℝ :=
      fun r s => if h : (e.symm r).1 = (f.symm s).1 then
        A (e.symm r).1 (e.symm r).2 (Fin.cast (congrArg q h).symm (f.symm s).2)
      else 0 with hWf
    refine ssnp_le _ _ _ _ (fun I hI J hJ => ?_) hg
    refine opNorm_le_of_bound _ _ (fun x hx => ?_) hg
    let X : Fin (∑ i, q i) → ℝ := fun s => if h : s ∈ J then x ⟨s, h⟩ else 0
    have hXcoe : ∀ s : ↥J, X (↑s) = x s := by
      intro s
      show (if h : (↑s : Fin (∑ i, q i)) ∈ J then x ⟨↑s, h⟩ else 0) = x s
      exact dif_pos s.2
    have hgoal_eq : (∑ r : ↥I, (∑ s : ↥J, Wf (↑r) (↑s) * x s) ^ 2)
        = (∑ r : ↥I, (∑ s : ↥J, Wf (↑r) (↑s) * X (↑s)) ^ 2) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [show (∑ s : ↥J, Wf (↑r) (↑s) * x s)
          = ∑ s : ↥J, Wf (↑r) (↑s) * X (↑s) from
        Finset.sum_congr rfl (fun s _ => by rw [hXcoe s])]
    have hpt : ∀ (i i' : ι) (j : Fin (p i)) (r : Fin (q i')),
        Wf (e ⟨i, j⟩) (f ⟨i', r⟩)
          = (if h : i = i' then A i j (Fin.cast (congrArg q h).symm r) else 0) := by
      intro i i' j r
      have h1 : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := Equiv.symm_apply_apply e ⟨i, j⟩
      have h2 : f.symm (f ⟨i', r⟩) = ⟨i', r⟩ := Equiv.symm_apply_apply f ⟨i', r⟩
      simp only [hWf]
      rw [h1, h2]
    have hrow : ∀ (i : ι) (j : Fin (p i)),
        (∑ s : ↥J, Wf (e ⟨i, j⟩) (↑s) * X (↑s))
          = ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
              A i j r * X (f ⟨i, r⟩) := by
      intro i j
      calc (∑ s : ↥J, Wf (e ⟨i, j⟩) (↑s) * X (↑s))
          = ∑ i', ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i') => f ⟨i', r⟩ ∈ J)),
              (if h : i = i' then A i j (Fin.cast (congrArg q h).symm r) else 0)
                * X (f ⟨i', r⟩) := by
            refine Eq.trans (blkDecomp_sub q f J (fun s => Wf (e ⟨i, j⟩) s * X s)) ?_
            refine Finset.sum_congr rfl (fun i' _ => Finset.sum_congr rfl (fun r _ => ?_))
            rw [hpt i i' j r]
        _ = ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
              (if h : i = i then A i j (Fin.cast (congrArg q h).symm r) else 0)
                * X (f ⟨i, r⟩) := by
            refine Finset.sum_eq_single i ?_ ?_
            · intro i' _ hi'
              refine Finset.sum_eq_zero (fun r _ => ?_)
              rw [dif_neg (fun h => hi' h.symm)]
              simp
            · intro hi
              exact absurd (Finset.mem_univ i) hi
        _ = ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
              A i j r * X (f ⟨i, r⟩) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            congr 1
            exact dif_pos rfl
    have hblk : ∀ i, (∑ j ∈ (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)),
        (∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
          A i j r * X (f ⟨i, r⟩)) ^ 2)
        ≤ g ^ 2 * (∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
            X (f ⟨i, r⟩) ^ 2) := by
      intro i
      exact opNorm_block_mul (A i) _ _ g hg (hbound I hI J hJ i) (fun r => X (f ⟨i, r⟩))
    have hcol : (∑ i, ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
          X (f ⟨i, r⟩) ^ 2) = 1 := by
      have h1 : (∑ i, ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
            X (f ⟨i, r⟩) ^ 2) = ∑ s : ↥J, X (↑s) ^ 2 :=
        (blkDecomp_sub q f J (fun s => X s ^ 2)).symm
      rw [h1]
      rw [show (∑ s : ↥J, X (↑s) ^ 2) = ∑ s : ↥J, x s ^ 2 from
        Finset.sum_congr rfl (fun s _ => by rw [hXcoe s])]
      exact hx
    have hmain : (∑ r : ↥I, (∑ s : ↥J, Wf (↑r) (↑s) * X (↑s)) ^ 2) ≤ g ^ 2 := by
      rw [show (∑ r : ↥I, (∑ s : ↥J, Wf (↑r) (↑s) * X (↑s)) ^ 2)
          = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)),
              (∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
                A i j r * X (f ⟨i, r⟩)) ^ 2 from by
        refine Eq.trans
          (blkDecomp_sub p e I (fun r => (∑ s : ↥J, Wf r (↑s) * X (↑s)) ^ 2)) ?_
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hrow i j]]
      refine le_trans (Finset.sum_le_sum (fun i _ => hblk i)) ?_
      refine le_of_eq ?_
      rw [← Finset.mul_sum, hcol, mul_one]
    refine le_trans (le_of_eq (congrArg Real.sqrt hgoal_eq)) ?_
    refine le_trans (Real.sqrt_le_sqrt hmain) (le_of_eq ?_)
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hg]
  have assemble_zero : ∀ {ι : Type} [Fintype ι] (hcard : 0 < Fintype.card ι)
      (m : ι → ℕ) (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (Mb : (i : ι) → Net (m i) 0) (c : ι → ℝ) (Wmax : ℕ) (R : ℝ),
      (∀ i, (Mb i).width ≤ Wmax) → (∀ i, (Mb i).rho ≤ R) → 0 ≤ R →
      ∃ M : Net (∑ i, m i) 0,
        (∀ x : Fin (∑ i, m i) → ℝ,
          M.eval x = ∑ i, c i * (Mb i).eval (fun j => x (e ⟨i, j⟩))) ∧
        M.width ≤ Fintype.card ι * Wmax ∧
        M.rho ≤ Real.sqrt (Fintype.card ι : ℝ) * R * Real.sqrt (∑ i, c i ^ 2) := by
    intro ι _ hcard m e Mb c Wmax R hwidth hrho hR
    classical
    choose Wf bf hW using fun i => net0_cases (Mb i)
    have hne : (Finset.univ : Finset ι).Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
      have hc : Fintype.card ι = 0 := by
        rw [← Finset.card_univ, hemp]
        simp
      omega
    obtain ⟨i0, -⟩ := hne
    have hWmax1 : 1 ≤ Wmax := le_trans (width_ge_one (Mb i0)) (hwidth i0)
    refine ⟨Net.base (∑ i, m i)
      (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
        c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2)
      (fun (_ : Fin 1) => ∑ i, c i * bf i 0), ?_, ?_, ?_⟩
    · intro x
      refine Eq.trans (congrFun (eval_bdiag_base m e Wf bf c) x) ?_
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hW i]
      rfl
    · show max (∑ i, m i) 1 ≤ Fintype.card ι * Wmax
      refine max_le ?_ ?_
      · exact sum_le_card_mul m Wmax (fun i => le_trans (width_ge_d (Mb i)) (hwidth i))
      · calc (1 : ℕ) = 1 * 1 := (Nat.mul_one 1).symm
          _ ≤ Fintype.card ι * Wmax := Nat.mul_le_mul hcard hWmax1
    · have hrow : (∑ s : Fin (∑ i, m i),
          (c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2) ^ 2)
          = ∑ i, (c i) ^ 2 * ∑ j : Fin (m i), (Wf i 0 j) ^ 2 := by
        rw [sigmaFin_sum m e
          (fun s => (c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2) ^ 2)]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hG : ∀ j : Fin (m i),
            (c (e.symm (e ⟨i, j⟩)).1 * Wf (e.symm (e ⟨i, j⟩)).1 0
              (e.symm (e ⟨i, j⟩)).2) ^ 2 = (c i * Wf i 0 j) ^ 2 := by
          intro j
          have h := congrArg (fun p : (Σ i : ι, Fin (m i)) => (c p.1 * Wf p.1 0 p.2) ^ 2)
            (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (m i)))
          simpa using h
        refine Eq.trans (Finset.sum_congr rfl (fun j _ => hG j)) ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have hb : ∀ i, (∑ j : Fin (m i), (Wf i 0 j) ^ 2) ≤ R ^ 2 := by
        intro i
        have h1 : Real.sqrt (∑ j : Fin (m i), (Wf i 0 j) ^ 2) ≤ (Mb i).rho := by
          rw [hW i]
          exact rho_base_ge (Wf i) (bf i)
        exact (Real.sqrt_le_iff.mp (le_trans h1 (hrho i))).2
      have hmainsum : (∑ s : Fin (∑ i, m i),
          (c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2) ^ 2)
          ≤ R ^ 2 * (∑ i, (c i) ^ 2) := by
        rw [hrow]
        refine le_trans (Finset.sum_le_sum (fun i _ =>
          mul_le_mul_of_nonneg_left (hb i) (sq_nonneg _))) ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun i _ => le_of_eq (by ring))
      refine le_trans (rho_base_le
        (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
          c (e.symm s).1 * Wf (e.symm s).1 0 (e.symm s).2)
        (fun (_ : Fin 1) => ∑ i, c i * bf i 0)) ?_
      refine le_trans (Real.sqrt_le_sqrt hmainsum) ?_
      rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq_eq_abs, abs_of_nonneg hR]
      have h1 := sqrt_card_ge_one hcard
      have h2 : 0 ≤ R * Real.sqrt (∑ i, (c i) ^ 2) :=
        mul_nonneg hR (Real.sqrt_nonneg _)
      have hgoal : Real.sqrt (Fintype.card ι : ℝ) * (R * Real.sqrt (∑ i, (c i) ^ 2))
          = Real.sqrt (Fintype.card ι : ℝ) * R * Real.sqrt (∑ i, (c i) ^ 2) := by ring
      rw [← hgoal]
      calc R * Real.sqrt (∑ i, (c i) ^ 2)
          = 1 * (R * Real.sqrt (∑ i, (c i) ^ 2)) := (one_mul _).symm
        _ ≤ Real.sqrt (Fintype.card ι : ℝ) * (R * Real.sqrt (∑ i, (c i) ^ 2)) :=
            mul_le_mul_of_nonneg_right h1 h2
  have vstack_relu : ∀ {d : ℕ} {ι : Type} [Fintype ι] (p : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ) (x : Fin d → ℝ) (i : ι) (j : Fin (p i)),
      max ((∑ j', (fun r j' => A (e.symm r).1 (e.symm r).2 j') (e ⟨i, j⟩) j' * x j')
          + (fun r => a (e.symm r).1 (e.symm r).2) (e ⟨i, j⟩)) 0
        = max ((∑ j', A i j j' * x j') + a i j) 0 := by
    intro d ι _ p e A a x i j
    have h1 : (fun r j' => A (e.symm r).1 (e.symm r).2 j') (e ⟨i, j⟩) = A i j := by
      have h := congrArg (fun s : (Σ i : ι, Fin (p i)) => (fun j' => A s.1 s.2 j'))
        (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (p i)))
      simpa using h
    have h2 : (fun r => a (e.symm r).1 (e.symm r).2) (e ⟨i, j⟩) = a i j := by
      have h := congrArg (fun s : (Σ i : ι, Fin (p i)) => a s.1 s.2)
        (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (p i)))
      simpa using h
    rw [h1, h2]
  have vstack_relu_flat : ∀ {d : ℕ} {ι : Type} [Fintype ι] (p : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ) (x : Fin d → ℝ) (v : (i : ι) → Fin (p i) → ℝ),
      (∀ i j, v i j = max ((∑ j', A i j j' * x j') + a i j) 0) →
      (fun k => max ((∑ j', (fun r j' => A (e.symm r).1 (e.symm r).2 j') k j' * x j')
          + (fun r => a (e.symm r).1 (e.symm r).2) k) 0)
        = fun s => v (e.symm s).1 (e.symm s).2 := by
    intro d ι _ p e A a x v hv
    funext k
    have hk1 : e (e.symm k) = k := Equiv.apply_symm_apply e k
    have hk2 : e.symm (e (e.symm k)) = e.symm k := Equiv.symm_apply_apply e (e.symm k)
    rw [← hk1, hk2]
    refine Eq.trans (vstack_relu p e A a x (e.symm k).1 (e.symm k).2) ?_
    exact (hv (e.symm k).1 (e.symm k).2).symm
  have assemble_step_eval : ∀ {d D : ℕ} {ι : Type} [Fintype ι] (p : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ)
      (rest : (i : ι) → Net (p i) D)
      (Mrest : Net (∑ i, p i) D) (c : ι → ℝ),
      (∀ v : (i : ι) → Fin (p i) → ℝ,
        Mrest.eval (fun s => v (e.symm s).1 (e.symm s).2) = ∑ i, c i * (rest i).eval (v i)) →
      ∀ x : Fin d → ℝ,
        (Net.step (∑ i, p i) (fun r j => A (e.symm r).1 (e.symm r).2 j)
          (fun r => a (e.symm r).1 (e.symm r).2) Mrest).eval x
          = ∑ i, c i * (Net.step (p i) (A i) (a i) (rest i)).eval x := by
    intro d D ι _ p e A a rest Mrest c hM x
    have harg : (fun k => max ((∑ j, (fun r j => A (e.symm r).1 (e.symm r).2 j) k j * x j)
        + (fun r => a (e.symm r).1 (e.symm r).2) k) 0)
        = fun s => (fun i j => max ((∑ j', A i j j' * x j') + a i j) 0) (e.symm s).1
            (e.symm s).2 :=
      vstack_relu_flat p e A a x (fun i j => max ((∑ j', A i j j' * x j') + a i j) 0)
        (fun i j => rfl)
    have hstep : (Net.step (∑ i, p i) (fun r j => A (e.symm r).1 (e.symm r).2 j)
        (fun r => a (e.symm r).1 (e.symm r).2) Mrest).eval x
        = Mrest.eval (fun k => max ((∑ j, (fun r j => A (e.symm r).1 (e.symm r).2 j) k j * x j)
            + (fun r => a (e.symm r).1 (e.symm r).2) k) 0) := rfl
    rw [hstep, harg, hM (fun i j => max ((∑ j', A i j j' * x j') + a i j) 0)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rfl
  have step_rho_le : ∀ {D d : ℕ} {ι : Type} [Fintype ι] (p : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ)
      (Mrest : Net (∑ i, p i) D) (J0 : Finset (Finset (Fin d))) (g B : ℝ), 0 ≤ g →
      (∀ I ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
            (fun r => a (e.symm r).1 (e.symm r).2),
          ∀ J ∈ J0, ∀ i,
            opNormSpectral ((A i).submatrix
              (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)) =>
                (j : Fin (p i)))
              (fun j : ↥J => (j : Fin d))) ≤ g) →
      Mrest.rhoAux (admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
            (fun r => a (e.symm r).1 (e.symm r).2)) ≤ B →
      (Net.step (∑ i, p i) (fun r j => A (e.symm r).1 (e.symm r).2 j)
        (fun r => a (e.symm r).1 (e.symm r).2) Mrest).rhoAux J0
        ≤ Real.sqrt (Fintype.card ι : ℝ) * g * B := by
    intro D d ι _ p e A a Mrest J0 g B hg hbound hrest
    rw [rhoAux_step]
    exact mul_le_mul (vstack_opNorm_le p e A a J0 g hg hbound) hrest
      (rhoAux_nonneg Mrest _) (mul_nonneg (Real.sqrt_nonneg _) hg)
  have assemble_base_inv : ∀ {ι : Type} [Fintype ι] (hcard : 0 < Fintype.card ι)
      (m : ι → ℕ) (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (Mb : (i : ι) → Net (m i) 0) (c r : ι → ℝ) (Wmax : ℕ)
      (K : (i : ι) → Finset (Finset (Fin (m i))))
      (J0 : Finset (Finset (Fin (∑ i, m i)))),
      (∀ i, (Mb i).width ≤ Wmax) →
      (∀ J ∈ J0, ∀ i,
        (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)) ∈ K i) →
      (∀ i, (Mb i).rhoAux (K i) ≤ r i) →
      ∃ M : Net (∑ i, m i) 0,
        (∀ x : Fin (∑ i, m i) → ℝ,
          M.eval x = ∑ i, c i * (Mb i).eval (fun j => x (e ⟨i, j⟩))) ∧
        M.width ≤ Fintype.card ι * Wmax ∧
        M.rhoAux J0 ≤ Real.sqrt (∑ i, (c i * r i) ^ 2) := by
    intro ι _ hcard m e Mb c r Wmax K J0 hwidth hK hfac
    classical
    choose W b hW using fun i => net0_cases (Mb i)
    have hne : (Finset.univ : Finset ι).Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
      have hc : Fintype.card ι = 0 := by
        rw [← Finset.card_univ, hemp]
        simp
      omega
    obtain ⟨i0, -⟩ := hne
    have hWmax1 : 1 ≤ Wmax := le_trans (width_ge_one (Mb i0)) (hwidth i0)
    refine ⟨Net.base (∑ i, m i)
      (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
        c (e.symm s).1 * W (e.symm s).1 0 (e.symm s).2)
      (fun (_ : Fin 1) => ∑ i, c i * b i 0), ?_, ?_, ?_⟩
    · intro x
      refine Eq.trans (congrFun (eval_bdiag_base m e W b c) x) ?_
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hW i]
      rfl
    · show max (∑ i, m i) 1 ≤ Fintype.card ι * Wmax
      refine max_le ?_ ?_
      · exact sum_le_card_mul m Wmax (fun i => le_trans (width_ge_d (Mb i)) (hwidth i))
      · calc (1 : ℕ) = 1 * 1 := (Nat.mul_one 1).symm
          _ ≤ Fintype.card ι * Wmax := Nat.mul_le_mul hcard hWmax1
    · have hG : ∀ (i : ι) (j : Fin (m i)),
          (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
            c (e.symm s).1 * W (e.symm s).1 0 (e.symm s).2) 0 (e ⟨i, j⟩)
            = c i * W i 0 j := by
        intro i j
        have h := congrArg (fun p : (Σ i : ι, Fin (m i)) => c p.1 * W p.1 0 p.2)
          (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (m i)))
        simpa using h
      have hrowbound : ∀ J ∈ J0,
          opNormSpectral ((Matrix.of (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
              c (e.symm s).1 * W (e.symm s).1 0 (e.symm s).2)).submatrix
            (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
            (fun j : ↥J => (j : Fin (∑ i, m i))))
            ≤ Real.sqrt (∑ i, (c i * r i) ^ 2) := by
        intro J hJ
        refine le_trans (opNorm_row_sub _ J) (Real.sqrt_le_sqrt ?_)
        calc (∑ j ∈ J, (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
              c (e.symm s).1 * W (e.symm s).1 0 (e.symm s).2) 0 j ^ 2)
            = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)),
                ((fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
                  c (e.symm s).1 * W (e.symm s).1 0 (e.symm s).2) 0 (e ⟨i, j⟩)) ^ 2 :=
              blkDecomp m e J (fun s => (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
                c (e.symm s).1 * W (e.symm s).1 0 (e.symm s).2) 0 s ^ 2)
          _ = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)),
                (c i * W i 0 j) ^ 2 := by
              refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
              rw [hG i j]
          _ ≤ ∑ i, (c i * r i) ^ 2 := by
              refine Finset.sum_le_sum (fun i _ => ?_)
              have hmem : (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)) ∈ K i :=
                hK J hJ i
              have hsp := ssnp_nonneg ({(Finset.univ : Finset (Fin 1))}) (K i) (W i)
              have h3 : ssnpNorm {(Finset.univ : Finset (Fin 1))} (K i) (W i) ≤ r i := by
                have h4 : (Mb i).rhoAux (K i)
                    = ssnpNorm {(Finset.univ : Finset (Fin 1))} (K i) (W i) := by
                  rw [hW i]
                  exact rhoAux_base (m i) (W i) (b i) (K i)
                rw [← h4]
                exact hfac i
              have h2 : (∑ j ∈ Finset.univ.filter
                    (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J), (W i 0 j) ^ 2) ≤ (r i) ^ 2 := by
                refine le_trans (row_sq_le_ssnp (K i) (W i) _ hmem) ?_
                have h6 := mul_le_mul h3 h3 hsp (le_trans hsp h3)
                simpa [pow_two] using h6
              calc (∑ j ∈ Finset.univ.filter
                    (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J), (c i * W i 0 j) ^ 2)
                  = (c i) ^ 2 * ∑ j ∈ Finset.univ.filter
                      (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J), (W i 0 j) ^ 2 := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl (fun j _ => by ring)
                _ ≤ (c i) ^ 2 * (r i) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
                _ = (c i * r i) ^ 2 := by ring
      refine ssnp_le _ _ _ _ (fun I hI J hJ => ?_) (Real.sqrt_nonneg _)
      rw [Finset.mem_singleton] at hI
      subst hI
      exact hrowbound J hJ
  have final_row_ssnp_le : ∀ {ι : Type} [Fintype ι] (m : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (w : (i : ι) → Fin (m i) → ℝ) (c r : ι → ℝ)
      (J0 : Finset (Finset (Fin (∑ i, m i)))),
      (∀ J ∈ J0, ∀ i, (∑ j ∈ Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J),
          (w i j) ^ 2) ≤ (r i) ^ 2) →
      ssnpNorm {(Finset.univ : Finset (Fin 1))} J0
        (fun (_ : Fin 1) (s : Fin (∑ i, m i)) =>
          c (e.symm s).1 * w (e.symm s).1 (e.symm s).2)
        ≤ Real.sqrt (∑ i, (c i) ^ 2 * (r i) ^ 2) := by
    intro ι _ m e w c r J0 hJ
    refine ssnp_le _ _ _ _ (fun I hI J hJmem => ?_) (Real.sqrt_nonneg _)
    rw [Finset.mem_singleton] at hI
    subst hI
    exact final_row_opNorm m e w c r J (fun i => hJ J hJmem i)
  have step_cases : ∀ {d D : ℕ} (N : Net d (D + 1)),
      ∃ (m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (rest : Net m D),
        N = Net.step m W b rest := by
    intro d D N
    cases N with
    | step m W b rest => exact ⟨m, W, b, rest, rfl⟩
  have assemble_one : ∀ {d : ℕ} {ι : Type} [Fintype ι] (hcard : 0 < Fintype.card ι)
      (p : ι → ℕ) (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ)
      (rest : (i : ι) → Net (p i) 0) (c rc : ι → ℝ) (g : ℝ) (Wmax : ℕ),
      0 ≤ g →
      (∀ i, (Net.step (p i) (A i) (a i) (rest i)).width ≤ Wmax) →
      (∀ I ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
            (fun r => a (e.symm r).1 (e.symm r).2),
        ∀ J ∈ ({Finset.univ} : Finset (Finset (Fin d))), ∀ i,
          opNormSpectral ((A i).submatrix
            (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)) =>
              (j : Fin (p i)))
            (fun j : ↥J => (j : Fin d))) ≤ g) →
      (∀ i, (rest i).rhoAux (admissibleIdx (A i) (a i)) ≤ rc i) →
      ∃ M : Net d 1,
        (∀ x : Fin d → ℝ,
          M.eval x = ∑ i, c i * (Net.step (p i) (A i) (a i) (rest i)).eval x) ∧
        M.width ≤ Fintype.card ι * Wmax ∧
        M.rho ≤ Real.sqrt (Fintype.card ι : ℝ) * g * Real.sqrt (∑ i, (c i * rc i) ^ 2) := by
    intro d ι _ hcard p e A a rest c rc g Wmax hg hwidth hbound hfac
    have hwi : ∀ i, (rest i).width ≤ Wmax := fun i => by
      have h1 : max d (rest i).width ≤ Wmax := hwidth i
      exact le_trans (le_max_right d (rest i).width) h1
    have hK : ∀ J ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
          (fun r => a (e.symm r).1 (e.symm r).2),
        ∀ i, (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ J))
          ∈ admissibleIdx (A i) (a i) := by
      intro J hJ i
      exact admIdx_vstack p e A a J hJ i
    obtain ⟨Mrest, hMeval, hMwidth, hMrho⟩ :=
      assemble_base_inv hcard p e rest c rc Wmax
        (fun i => admissibleIdx (A i) (a i))
        (admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
          (fun r => a (e.symm r).1 (e.symm r).2)) hwi hK hfac
    have hne : (Finset.univ : Finset ι).Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
      have hc : Fintype.card ι = 0 := by
        rw [← Finset.card_univ, hemp]
        simp
      omega
    obtain ⟨i0, -⟩ := hne
    refine ⟨Net.step (∑ i, p i) (fun r j => A (e.symm r).1 (e.symm r).2 j)
      (fun r => a (e.symm r).1 (e.symm r).2) Mrest, ?_, ?_, ?_⟩
    · intro x
      have hMv : ∀ v : (i : ι) → Fin (p i) → ℝ,
          Mrest.eval (fun s => v (e.symm s).1 (e.symm s).2) = ∑ i, c i * (rest i).eval (v i) := by
        intro v
        rw [hMeval]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine congrArg (fun t => c i * t) ?_
        refine congrArg (fun t => (rest i).eval t) ?_
        funext j
        exact congrArg (fun z : (Σ i : ι, Fin (p i)) => v z.1 z.2)
          (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (p i)))
      exact assemble_step_eval p e A a rest Mrest c hMv x
    · refine width_step d 0 (∑ i, p i) _ _ Mrest (Fintype.card ι * Wmax) ?_ hMwidth
      have hdW : d ≤ Wmax :=
        le_trans (width_ge_d (Net.step (p i0) (A i0) (a i0) (rest i0))) (hwidth i0)
      calc d ≤ Wmax := hdW
        _ = 1 * Wmax := (one_mul Wmax).symm
        _ ≤ Fintype.card ι * Wmax := Nat.mul_le_mul hcard le_rfl
    · refine step_rho_le p e A a Mrest ({Finset.univ} : Finset (Finset (Fin d))) g
        (Real.sqrt (∑ i, (c i * rc i) ^ 2)) hg ?_ hMrho
      intro I hI J hJ i
      rw [Finset.mem_singleton] at hJ
      subst hJ
      exact hbound I hI Finset.univ (Finset.mem_singleton_self _) i
  have step_decomp : ∀ {ι : Type} [Fintype ι] {D : ℕ} (m : ι → ℕ)
      (Mb : (i : ι) → Net (m i) (D + 1)),
      ∃ (p : ι → ℕ) (A : (i : ι) → Matrix (Fin (p i)) (Fin (m i)) ℝ)
        (a : (i : ι) → Fin (p i) → ℝ) (rest : (i : ι) → Net (p i) D),
        ∀ i, Mb i = Net.step (p i) (A i) (a i) (rest i) := by
    intro ι _ D m Mb
    choose p A a rest hrest using fun i => step_cases (Mb i)
    exact ⟨p, A, a, rest, hrest⟩
  have top_width_facts : ∀ {d D : ℕ} {ι : Type} [Fintype ι] (hcard : 0 < Fintype.card ι)
      (Nb : ι → Net d D) (Wmax : ℕ), (∀ i, (Nb i).width ≤ Wmax) →
      d ≤ Wmax ∧ 1 ≤ Wmax := by
    intro d D ι _ hcard Nb Wmax hwidth
    classical
    have hne : (Finset.univ : Finset ι).Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
      have hc : Fintype.card ι = 0 := by
        rw [← Finset.card_univ, hemp]
        simp
      omega
    obtain ⟨i0, -⟩ := hne
    exact ⟨le_trans (width_ge_d (Nb i0)) (hwidth i0),
      le_trans (width_ge_one (Nb i0)) (hwidth i0)⟩
  have final_compose : ∀ {ι : Type} [Fintype ι], 0 < Fintype.card ι →
      ∀ (d D : ℕ) (M : Net d D) (A R : ℝ), 0 ≤ R → 0 ≤ A →
      M.rhoAux {(Finset.univ : Finset (Fin d))} ≤ R * A →
      M.rho ≤ Real.sqrt (Fintype.card ι : ℝ) * (R * A) := by
    intro ι _ hcard d D M A R hR hA hB
    have h1 := sqrt_card_ge_one hcard
    have h2 : 0 ≤ R * A := mul_nonneg hR hA
    calc M.rho = M.rhoAux {(Finset.univ : Finset (Fin d))} := rfl
      _ ≤ R * A := hB
      _ = 1 * (R * A) := (one_mul _).symm
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) * (R * A) := mul_le_mul_of_nonneg_right h1 h2
  have bdiag_padded_opNorm_le : ∀ {ι : Type} [Fintype ι] (p q : ι → ℕ)
      (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (f : (Σ i : ι, Fin (q i)) ≃ Fin (∑ i, q i))
      (Wd : (i : ι) → Fin (p i) → Fin (∑ i, q i) → ℝ)
      (B : (i : ι) → Matrix (Fin (p i)) (Fin (q i)) ℝ)
      (hvan : ∀ (i : ι) (j : Fin (p i)) (s : Fin (∑ i, q i)),
        (f.symm s).1 ≠ i → Wd i j s = 0)
      (hblk : ∀ (i : ι) (j : Fin (p i)) (r : Fin (q i)), Wd i j (f ⟨i, r⟩) = B i j r)
      (a : (i : ι) → Fin (p i) → ℝ)
      (J0 : Finset (Finset (Fin (∑ i, q i)))) (g : ℝ), 0 ≤ g →
      (∀ I ∈ admissibleIdx (fun r s => Wd (e.symm r).1 (e.symm r).2 s)
            (fun r => a (e.symm r).1 (e.symm r).2),
        ∀ J ∈ J0, ∀ i,
          opNormSpectral ((B i).submatrix
            (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)) =>
              (j : Fin (p i)))
            (fun j : ↥(Finset.univ.filter (fun j : Fin (q i) => f ⟨i, j⟩ ∈ J)) =>
              (j : Fin (q i)))) ≤ g) →
      ssnpNorm (admissibleIdx (fun r s => Wd (e.symm r).1 (e.symm r).2 s)
            (fun r => a (e.symm r).1 (e.symm r).2)) J0
        (fun r s => Wd (e.symm r).1 (e.symm r).2 s) ≤ g := by
    intro ι _ p q e f Wd B hvan hblk a J0 g hg hbound
    refine ssnp_le _ _ _ _ (fun I hI J hJ => ?_) hg
    refine opNorm_le_of_bound _ _ (fun x hx => ?_) hg
    let X : Fin (∑ i, q i) → ℝ := fun s => if h : s ∈ J then x ⟨s, h⟩ else 0
    have hXcoe : ∀ s : ↥J, X (↑s) = x s := by
      intro s
      show (if h : (↑s : Fin (∑ i, q i)) ∈ J then x ⟨↑s, h⟩ else 0) = x s
      exact dif_pos s.2
    have hgoal_eq : (∑ r : ↥I, (∑ s : ↥J,
        Wd (e.symm (↑r)).1 (e.symm (↑r)).2 (↑s) * x s) ^ 2)
        = (∑ r : ↥I, (∑ s : ↥J,
            Wd (e.symm (↑r)).1 (e.symm (↑r)).2 (↑s) * X (↑s)) ^ 2) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [show (∑ s : ↥J, Wd (e.symm (↑r)).1 (e.symm (↑r)).2 (↑s) * x s)
          = ∑ s : ↥J, Wd (e.symm (↑r)).1 (e.symm (↑r)).2 (↑s) * X (↑s) from
        Finset.sum_congr rfl (fun s _ => by rw [hXcoe s])]
    have hpt : ∀ (i : ι) (j : Fin (p i)) (s : Fin (∑ i, q i)),
        Wd (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 s = Wd i j s := by
      intro i j s
      have h := congrArg (fun z : (Σ i : ι, Fin (p i)) => (fun s' => Wd z.1 z.2 s'))
        (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (p i)))
      simpa using congrFun h s
    have hrow : ∀ (i : ι) (j : Fin (p i)),
        (∑ s : ↥J, Wd (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 (↑s) * X (↑s))
          = ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
              B i j r * X (f ⟨i, r⟩) := by
      intro i j
      calc (∑ s : ↥J, Wd (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 (↑s) * X (↑s))
          = ∑ s : ↥J, Wd i j (↑s) * X (↑s) :=
            Finset.sum_congr rfl (fun s _ => by rw [hpt i j (↑s)])
        _ = ∑ i', ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i') => f ⟨i', r⟩ ∈ J)),
              Wd i j (f ⟨i', r⟩) * X (f ⟨i', r⟩) :=
            blkDecomp_sub q f J (fun s => Wd i j s * X s)
        _ = ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
              Wd i j (f ⟨i, r⟩) * X (f ⟨i, r⟩) := by
            refine Finset.sum_eq_single i ?_ ?_
            · intro i' _ hi'
              refine Finset.sum_eq_zero (fun r _ => ?_)
              have hb : (f.symm (f ⟨i', r⟩)).1 ≠ i := by
                rw [Equiv.symm_apply_apply f ⟨i', r⟩]
                exact hi'
              rw [hvan i j (f ⟨i', r⟩) hb, zero_mul]
            · intro hi
              exact absurd (Finset.mem_univ i) hi
        _ = ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
              B i j r * X (f ⟨i, r⟩) :=
            Finset.sum_congr rfl (fun r _ => by rw [hblk i j r])
    have hblk2 : ∀ i, (∑ j ∈ (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)),
        (∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
          B i j r * X (f ⟨i, r⟩)) ^ 2)
        ≤ g ^ 2 * (∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
            X (f ⟨i, r⟩) ^ 2) := by
      intro i
      exact opNorm_block_mul (B i) _ _ g hg (hbound I hI J hJ i) (fun r => X (f ⟨i, r⟩))
    have hcol : (∑ i, ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
          X (f ⟨i, r⟩) ^ 2) = 1 := by
      have h1 : (∑ i, ∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
            X (f ⟨i, r⟩) ^ 2) = ∑ s : ↥J, X (↑s) ^ 2 :=
        (blkDecomp_sub q f J (fun s => X s ^ 2)).symm
      rw [h1]
      rw [show (∑ s : ↥J, X (↑s) ^ 2) = ∑ s : ↥J, x s ^ 2 from
        Finset.sum_congr rfl (fun s _ => by rw [hXcoe s])]
      exact hx
    have hmain : (∑ r : ↥I,
        (∑ s : ↥J, Wd (e.symm (↑r)).1 (e.symm (↑r)).2 (↑s) * X (↑s)) ^ 2) ≤ g ^ 2 := by
      rw [show (∑ r : ↥I,
            (∑ s : ↥J, Wd (e.symm (↑r)).1 (e.symm (↑r)).2 (↑s) * X (↑s)) ^ 2)
          = ∑ i, ∑ j ∈ (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)),
              (∑ r ∈ (Finset.univ.filter (fun r : Fin (q i) => f ⟨i, r⟩ ∈ J)),
                B i j r * X (f ⟨i, r⟩)) ^ 2 from by
        refine Eq.trans
          (blkDecomp_sub p e I (fun r =>
            (∑ s : ↥J, Wd (e.symm r).1 (e.symm r).2 (↑s) * X (↑s)) ^ 2)) ?_
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [hrow i j]]
      refine le_trans (Finset.sum_le_sum (fun i _ => hblk2 i)) ?_
      refine le_of_eq ?_
      rw [← Finset.mul_sum, hcol, mul_one]
    refine le_trans (le_of_eq (congrArg Real.sqrt hgoal_eq)) ?_
    refine le_trans (Real.sqrt_le_sqrt hmain) (le_of_eq ?_)
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hg]
  have opNorm_cols_le : ∀ {nrows ncols : ℕ} (I : Finset (Fin nrows))
      (J : Finset (Fin ncols)) (M : Matrix (Fin nrows) (Fin ncols) ℝ),
      opNormSpectral (M.submatrix (fun i : ↥I => (i : Fin nrows))
        (fun j : ↥J => (j : Fin ncols)))
        ≤ opNormSpectral (M.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥(Finset.univ : Finset (Fin ncols)) => (j : Fin ncols))) := by
    intro nrows ncols I J M
    refine opNorm_le_of_bound _ _ (fun x hx => ?_) (opNorm_nonneg _)
    set Z : Fin ncols → ℝ := fun j => if h : j ∈ J then x ⟨j, h⟩ else 0 with hZ
    have hZJ : ∀ (j : Fin ncols) (hj : j ∈ J), Z j = x ⟨j, hj⟩ := by
      intro j hj
      rw [hZ]
      exact dif_pos hj
    have hZ0 : ∀ j : Fin ncols, j ∉ J → Z j = 0 := by
      intro j hj
      rw [hZ]
      exact dif_neg hj
    have hbig : (∑ j : ↥(Finset.univ : Finset (Fin ncols)), Z (↑j) ^ 2) = 1 := by
      have h1 : (∑ j : ↥(Finset.univ : Finset (Fin ncols)), Z (↑j) ^ 2)
          = ∑ j : Fin ncols, Z j ^ 2 := by
        rw [sum_coe_sort (Finset.univ : Finset (Fin ncols)) (fun j => Z j ^ 2)]
      have hsub : (∑ j ∈ J, Z j ^ 2) = ∑ j : Fin ncols, Z j ^ 2 := by
        have h := Finset.sum_subset (Finset.subset_univ J)
          (fun j _ hj => by show Z j ^ 2 = 0; rw [hZ0 j hj]; ring) (f := fun j => Z j ^ 2)
        simpa using h
      have hJ : (∑ j ∈ J, Z j ^ 2) = ∑ j : ↥J, x j ^ 2 := by
        rw [show (∑ j ∈ J, Z j ^ 2) = ∑ j : ↥J, Z (↑j) ^ 2 from
          (sum_coe_sort J (fun j => Z j ^ 2)).symm]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hZJ (↑j) j.2]
      rw [h1, ← hsub, hJ, hx]
    have hrow : ∀ i : ↥I, (∑ j : ↥J, (M.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols))) i j * x j)
        = ∑ j : ↥(Finset.univ : Finset (Fin ncols)),
            (M.submatrix (fun i : ↥I => (i : Fin nrows))
              (fun j : ↥(Finset.univ : Finset (Fin ncols)) => (j : Fin ncols))) i j * Z (↑j) := by
      intro i
      have h1 : (∑ j : ↥J, (M.submatrix (fun i : ↥I => (i : Fin nrows))
            (fun j : ↥J => (j : Fin ncols))) i j * x j)
          = ∑ j ∈ J, M (↑i) j * Z j := by
        have hsm : (∑ j : ↥J, (M.submatrix (fun i : ↥I => (i : Fin nrows))
              (fun j : ↥J => (j : Fin ncols))) i j * x j)
            = ∑ j : ↥J, M (↑i) (↑j) * Z (↑j) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [hZJ (↑j) j.2]
          simp [Matrix.submatrix_apply]
        rw [hsm]
        exact sum_coe_sort J (fun j => M (↑i) j * Z j)
      have h2 : (∑ j : ↥(Finset.univ : Finset (Fin ncols)),
            (M.submatrix (fun i : ↥I => (i : Fin nrows))
              (fun j : ↥(Finset.univ : Finset (Fin ncols)) => (j : Fin ncols))) i j * Z (↑j))
          = ∑ j ∈ J, M (↑i) j * Z j := by
        have hsub : (∑ j ∈ J, M (↑i) j * Z j) = ∑ j : Fin ncols, M (↑i) j * Z j := by
          have h := Finset.sum_subset (Finset.subset_univ J)
            (fun j _ hj => by show M (↑i) j * Z j = 0; rw [hZ0 j hj]; ring)
            (f := fun j => M (↑i) j * Z j)
          simpa using h
        rw [hsub]
        rw [show (∑ j : ↥(Finset.univ : Finset (Fin ncols)),
              (M.submatrix (fun i : ↥I => (i : Fin nrows))
                (fun j : ↥(Finset.univ : Finset (Fin ncols)) => (j : Fin ncols))) i j * Z (↑j))
            = ∑ j : ↥(Finset.univ : Finset (Fin ncols)), M (↑i) (↑j) * Z (↑j) from by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [Matrix.submatrix_apply]]
        rw [sum_coe_sort (Finset.univ : Finset (Fin ncols)) (fun j => M (↑i) j * Z j)]
      rw [h1, h2]
    have hmain := opNorm_le_of_mem (M.submatrix (fun i : ↥I => (i : Fin nrows))
      (fun j : ↥(Finset.univ : Finset (Fin ncols)) => (j : Fin ncols)))
      (fun j : ↥(Finset.univ : Finset (Fin ncols)) => Z (↑j)) hbig
    refine le_trans (le_of_eq ?_) hmain
    refine congrArg Real.sqrt ?_
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hrow i]
  have ssnp_cols_le_univ : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (K : Finset (Finset (Fin ncols))) (M : Matrix (Fin nrows) (Fin ncols) ℝ),
      ssnpNorm Irows K M ≤ ssnpNorm Irows {Finset.univ} M := by
    intro ncols nrows Irows K M
    refine ssnp_le Irows K M _ (fun I hI J hJ => ?_) (ssnp_nonneg Irows _ M)
    refine le_trans (opNorm_cols_le I J M) ?_
    exact le_ssnpNorm Irows {Finset.univ} M hI (Finset.mem_singleton_self _)
  have bdiag_padded_relu : ∀ {ι : Type} [Fintype ι] (m p : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (f : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (Wd : (i : ι) → Fin (p i) → Fin (∑ i, m i) → ℝ)
      (A : (i : ι) → Matrix (Fin (p i)) (Fin (m i)) ℝ)
      (hvan : ∀ (i : ι) (j : Fin (p i)) (s : Fin (∑ i, m i)),
        (e.symm s).1 ≠ i → Wd i j s = 0)
      (hblk : ∀ (i : ι) (j : Fin (p i)) (r : Fin (m i)), Wd i j (e ⟨i, r⟩) = A i j r)
      (a : (i : ι) → Fin (p i) → ℝ) (x : Fin (∑ i, m i) → ℝ),
      (fun k => max ((∑ j, Wd (f.symm k).1 (f.symm k).2 j * x j)
          + a (f.symm k).1 (f.symm k).2) 0)
        = fun s => (fun i j => max ((∑ j', A i j j' * x (e ⟨i, j'⟩)) + a i j) 0)
            (f.symm s).1 (f.symm s).2 := by
    intro ι _ m p e f Wd A hvan hblk a x
    have hsum : ∀ (i : ι) (j : Fin (p i)),
        (∑ j' : Fin (∑ k, m k), Wd i j j' * x j')
          = ∑ j' : Fin (m i), A i j j' * x (e ⟨i, j'⟩) := by
      intro i j
      rw [sigmaFin_sum m e (fun s => Wd i j s * x s)]
      refine Eq.trans (Finset.sum_eq_single i ?_ ?_) ?_
      · intro i' _ hi'
        refine Finset.sum_eq_zero (fun r _ => ?_)
        have hb : (e.symm (e ⟨i', r⟩)).1 ≠ i := by
          rw [Equiv.symm_apply_apply]
          exact hi'
        rw [hvan i j (e ⟨i', r⟩) hb, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
      · exact Finset.sum_congr rfl (fun r _ => by rw [hblk i j r])
    funext k
    show max ((∑ j' : Fin (∑ k, m k), Wd (f.symm k).1 (f.symm k).2 j' * x j')
        + a (f.symm k).1 (f.symm k).2) 0
      = max ((∑ j' : Fin (m (f.symm k).1), A (f.symm k).1 (f.symm k).2 j'
          * x (e ⟨(f.symm k).1, j'⟩)) + a (f.symm k).1 (f.symm k).2) 0
    rw [hsum (f.symm k).1 (f.symm k).2]
  have admIdx_bdiag : ∀ {ι : Type} [Fintype ι] (m p : ι → ℕ)
      (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (f : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (Wd : (i : ι) → Fin (p i) → Fin (∑ i, m i) → ℝ)
      (A : (i : ι) → Matrix (Fin (p i)) (Fin (m i)) ℝ)
      (hvan : ∀ (i : ι) (j : Fin (p i)) (s : Fin (∑ i, m i)),
        (e.symm s).1 ≠ i → Wd i j s = 0)
      (hblk : ∀ (i : ι) (j : Fin (p i)) (r : Fin (m i)), Wd i j (e ⟨i, r⟩) = A i j r)
      (a : (i : ι) → Fin (p i) → ℝ) (I : Finset (Fin (∑ i, p i))),
      I ∈ admissibleIdx (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
          (fun r => a (f.symm r).1 (f.symm r).2) →
      ∀ i, (Finset.univ.filter (fun j : Fin (p i) => f ⟨i, j⟩ ∈ I))
        ∈ admissibleIdx (A i) (a i) := by
    intro ι _ m p e f Wd A hvan hblk a I hI i
    rw [admissibleIdx_mem_iff] at hI ⊢
    intro j₁ hj₁ j₂ hj₂ hne heq
    have hrow : ∀ (j : Fin (p i)),
        ((fun s => Wd (f.symm (f ⟨i, j⟩)).1 (f.symm (f ⟨i, j⟩)).2 s),
          a (f.symm (f ⟨i, j⟩)).1 (f.symm (f ⟨i, j⟩)).2)
          = ((fun s => Wd i j s), a i j) := by
      intro j
      have h := congrArg (fun z : (Σ i : ι, Fin (p i)) => ((fun s => Wd z.1 z.2 s), a z.1 z.2))
        (Equiv.symm_apply_apply f (⟨i, j⟩ : Σ i : ι, Fin (p i)))
      simpa using h
    have hfst : A i j₁ = -(A i j₂) := by
      simpa using congrArg Prod.fst heq
    have hsnd : a i j₁ = -(a i j₂) := by
      simpa using congrArg Prod.snd heq
    have hkey : ∀ (t : Σ i : ι, Fin (m i)), Wd i j₁ (e t) = -(Wd i j₂ (e t)) := by
      rintro ⟨i', r⟩
      by_cases h : i' = i
      · subst h
        rw [hblk _ j₁ r, hblk _ j₂ r]
        simp only [hfst, Pi.neg_apply]
      · have h1 : (e.symm (e ⟨i', r⟩)).1 ≠ i := by
          rw [Equiv.symm_apply_apply]
          exact h
        rw [hvan i j₁ (e ⟨i', r⟩) h1, hvan i j₂ (e ⟨i', r⟩) h1]
        simp
    have hW : (fun s => Wd i j₁ s) = -(fun s => Wd i j₂ s) := by
      funext s
      have h := hkey (e.symm s)
      rwa [Equiv.apply_symm_apply] at h
    have hcontra : ((fun s => Wd i j₁ s), a i j₁) = -((fun s => Wd i j₂ s), a i j₂) := by
      refine Prod.ext hW ?_
      simpa using hsnd
    exact hI (f ⟨i, j₁⟩) (Finset.mem_filter.mp hj₁).2 (f ⟨i, j₂⟩) (Finset.mem_filter.mp hj₂).2
      (by intro h
          exact hne (Fin.ext (congrArg
            (fun x : (Σ i : ι, Fin (p i)) => (x.2 : ℕ)) (f.injective h))))
      (by rw [hrow j₁, hrow j₂]; exact hcontra)
  have inv_bdiag : ∀ (D : ℕ) {ι : Type} [Fintype ι] (hcard : 0 < Fintype.card ι)
      (m : ι → ℕ) (e : (Σ i : ι, Fin (m i)) ≃ Fin (∑ i, m i))
      (Mb : (i : ι) → Net (m i) D) (c rc : ι → ℝ) (Wmax : ℕ)
      (K : (i : ι) → Finset (Finset (Fin (m i))))
      (J0 : Finset (Finset (Fin (∑ i, m i)))),
      (∀ i, (Mb i).width ≤ Wmax) →
      (∀ J ∈ J0, ∀ i, (Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)) ∈ K i) →
      (∀ i, ∀ k : Fin (D + 1), k.val < D → fac (m i) D (Mb i) (K i) k ≤ 1) →
      (∀ i, fac (m i) D (Mb i) (K i) ⟨D, Nat.lt_succ_self D⟩ ≤ rc i) →
      ∃ M : Net (∑ i, m i) D,
        (∀ x : Fin (∑ i, m i) → ℝ,
          M.eval x = ∑ i, c i * (Mb i).eval (fun j => x (e ⟨i, j⟩))) ∧
        M.width ≤ Fintype.card ι * Wmax ∧
        M.rhoAux J0 ≤ Real.sqrt (∑ i, (c i * rc i) ^ 2) := by
    intro D
    induction D with
    | zero =>
        intro ι _ hcard m e Mb c rc Wmax K J0 hwidth hK hfac1 hfac2
        have hfac : ∀ i, (Mb i).rhoAux (K i) ≤ rc i := by
          intro i
          obtain ⟨W, b, hW⟩ := net0_cases (Mb i)
          have h2 := hfac2 i
          rw [hW] at h2 ⊢
          show ssnpNorm {(Finset.univ : Finset (Fin 1))} (K i) W ≤ rc i
          exact h2
        exact assemble_base_inv hcard m e Mb c rc Wmax K J0 hwidth hK hfac
    | succ D ih =>
        intro ι _ hcard m e Mb c rc Wmax K J0 hwidth hK hfac1 hfac2
        classical
        obtain ⟨p, A, a, rest, hrest⟩ := step_decomp m Mb
        let f : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i) := sigmaFinEquiv p
        let Wd : (i : ι) → Fin (p i) → Fin (∑ i, m i) → ℝ :=
          fun i j s => if h : (e.symm s).1 = i then
            A i j (Fin.cast (congrArg m h) (e.symm s).2) else 0
        have hvan : ∀ (i : ι) (j : Fin (p i)) (s : Fin (∑ i, m i)),
            (e.symm s).1 ≠ i → Wd i j s = 0 := by
          intro i j s hs
          show (if h : (e.symm s).1 = i then
            A i j (Fin.cast (congrArg m h) (e.symm s).2) else 0) = 0
          exact dif_neg hs
        have hblk : ∀ (i : ι) (j : Fin (p i)) (r : Fin (m i)), Wd i j (e ⟨i, r⟩) = A i j r := by
          intro i j r
          have h1 : (e.symm (e ⟨i, r⟩)).1 = i := by rw [Equiv.symm_apply_apply]
          have h2 : (e.symm (e ⟨i, r⟩)) = (⟨i, r⟩ : Σ k : ι, Fin (m k)) :=
            Equiv.symm_apply_apply e ⟨i, r⟩
          have hcast_eq : Fin.cast (congrArg m h1) (e.symm (e ⟨i, r⟩)).2 = r := by
            refine Fin.ext ?_
            have hh := congrArg (fun u : (Σ k : ι, Fin (m k)) => (u.2 : ℕ)) h2
            simpa using hh
          show (if h : (e.symm (e ⟨i, r⟩)).1 = i then
            A i j (Fin.cast (congrArg m h) (e.symm (e ⟨i, r⟩)).2) else 0) = A i j r
          rw [dif_pos h1]
          rw [hcast_eq]
        have hwid : ∀ i, (rest i).width ≤ Wmax := by
          intro i
          have h := hwidth i
          rw [hrest i] at h
          exact le_trans (le_max_right (m i) (rest i).width) h
        have hK' : ∀ J ∈ admissibleIdx (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
              (fun r => a (f.symm r).1 (f.symm r).2),
            ∀ i, (Finset.univ.filter (fun j : Fin (p i) => f ⟨i, j⟩ ∈ J))
              ∈ admissibleIdx (A i) (a i) := by
          intro J hJ i
          exact admIdx_bdiag m p e f Wd A hvan hblk a J hJ i
        have hfac1' : ∀ i, ∀ k : Fin (D + 1), k.val < D →
            fac (p i) D (rest i) (admissibleIdx (A i) (a i)) k ≤ 1 := by
          intro i k hk
          have hkv : (Fin.succ k).val = k.val + 1 := rfl
          have h := hfac1 i k.succ (by omega)
          rw [hrest i] at h
          rw [fac_step_succ] at h
          exact h
        have hfac2' : ∀ i, fac (p i) D (rest i) (admissibleIdx (A i) (a i))
            ⟨D, Nat.lt_succ_self D⟩ ≤ rc i := by
          intro i
          have h := hfac2 i
          rw [hrest i] at h
          rw [show (⟨D + 1, Nat.lt_succ_self (D + 1)⟩ : Fin (D + 1 + 1))
              = (⟨D, Nat.lt_succ_self D⟩ : Fin (D + 1)).succ from rfl] at h
          rw [fac_step_succ] at h
          exact h
        obtain ⟨Mrest, hMeval, hMwidth, hMrho⟩ :=
          ih hcard p f rest c rc Wmax (fun i => admissibleIdx (A i) (a i))
            (admissibleIdx (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
              (fun r => a (f.symm r).1 (f.symm r).2)) hwid hK' hfac1' hfac2'
        have hbound : ∀ I ∈ admissibleIdx (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
              (fun r => a (f.symm r).1 (f.symm r).2),
            ∀ J ∈ J0, ∀ i,
              opNormSpectral ((A i).submatrix
                (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => f ⟨i, j⟩ ∈ I)) =>
                  (j : Fin (p i)))
                (fun j : ↥(Finset.univ.filter (fun j : Fin (m i) => e ⟨i, j⟩ ∈ J)) =>
                  (j : Fin (m i)))) ≤ 1 := by
          intro I hI J hJ i
          refine le_trans (le_ssnpNorm (admissibleIdx (A i) (a i)) (K i) (A i)
            (hK' I hI i) (hK J hJ i)) ?_
          have h := hfac1 i 0 (by exact Nat.succ_pos D)
          rw [hrest i, fac_zero_step] at h
          exact h
        refine ⟨Net.step (∑ i, p i) (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
          (fun r => a (f.symm r).1 (f.symm r).2) Mrest, ?_, ?_, ?_⟩
        · intro x
          have hMv : ∀ v : (i : ι) → Fin (p i) → ℝ,
              Mrest.eval (fun s => v (f.symm s).1 (f.symm s).2) = ∑ i, c i * (rest i).eval (v i) := by
            intro v
            rw [hMeval]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            refine congrArg (fun t => c i * t) ?_
            refine congrArg (fun t => (rest i).eval t) ?_
            funext j
            exact congrArg (fun z : (Σ i : ι, Fin (p i)) => v z.1 z.2)
              (Equiv.symm_apply_apply f (⟨i, j⟩ : Σ i : ι, Fin (p i)))
          rw [show (Net.step (∑ i, p i) (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
              (fun r => a (f.symm r).1 (f.symm r).2) Mrest).eval x
              = Mrest.eval (fun k => max ((∑ j, Wd (f.symm k).1 (f.symm k).2 j * x j)
                  + a (f.symm k).1 (f.symm k).2) 0) from rfl]
          rw [bdiag_padded_relu m p e f Wd A hvan hblk a x]
          rw [hMv (fun i j => max ((∑ j', A i j j' * x (e ⟨i, j'⟩)) + a i j) 0)]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hrest i]
          rfl
        · show max (∑ i, m i) Mrest.width ≤ Fintype.card ι * Wmax
          exact max_le (sum_le_card_mul m Wmax
            (fun i => le_trans (width_ge_d (Mb i)) (hwidth i))) hMwidth
        · have hstep : (Net.step (∑ i, p i) (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
              (fun r => a (f.symm r).1 (f.symm r).2) Mrest).rhoAux J0
              = ssnpNorm (admissibleIdx (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
                  (fun r => a (f.symm r).1 (f.symm r).2)) J0
                  (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
                * Mrest.rhoAux (admissibleIdx (fun r s => Wd (f.symm r).1 (f.symm r).2 s)
                  (fun r => a (f.symm r).1 (f.symm r).2)) := rfl
          rw [hstep]
          refine le_trans (mul_le_mul
            (bdiag_padded_opNorm_le p m f e Wd A hvan hblk a J0 1 zero_le_one hbound)
            hMrho (rhoAux_nonneg Mrest _) zero_le_one) ?_
          exact le_of_eq (one_mul _)
  have assemble_final_pos : ∀ {d : ℕ} {ι : Type} [Fintype ι] (hcard : 0 < Fintype.card ι)
      (D' : ℕ) (p : ι → ℕ) (e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i))
      (A : (i : ι) → Matrix (Fin (p i)) (Fin d) ℝ)
      (a : (i : ι) → Fin (p i) → ℝ)
      (rest : (i : ι) → Net (p i) D') (c : ι → ℝ) (R : ℝ) (Wmax : ℕ),
      0 ≤ R →
      (∀ i, (Net.step (p i) (A i) (a i) (rest i)).width ≤ Wmax) →
      (∀ I ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
            (fun r => a (e.symm r).1 (e.symm r).2),
        ∀ J ∈ ({Finset.univ} : Finset (Finset (Fin d))), ∀ i,
          opNormSpectral ((A i).submatrix
            (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)) =>
              (j : Fin (p i)))
            (fun j : ↥J => (j : Fin d))) ≤ 1) →
      (∀ i, ∀ k : Fin (D' + 1), k.val < D' →
        fac (p i) D' (rest i) (admissibleIdx (A i) (a i)) k ≤ 1) →
      (∀ i, fac (p i) D' (rest i) (admissibleIdx (A i) (a i))
        ⟨D', Nat.lt_succ_self D'⟩ ≤ R) →
      ∃ M : Net d (D' + 1),
        M.eval = (fun x : Fin d → ℝ =>
          ∑ i, c i * (Net.step (p i) (A i) (a i) (rest i)).eval x) ∧
        M.width ≤ Fintype.card ι * Wmax ∧
        M.rho ≤ Real.sqrt (Fintype.card ι : ℝ) * R * Real.sqrt (∑ i, (c i) ^ 2) := by
    intro d ι _ hcard D' p e A a rest c R Wmax hR hwidth hbound hfac1 hfac2
    have hwi : ∀ i, (rest i).width ≤ Wmax := fun i =>
      le_trans (le_max_right d (rest i).width) (hwidth i)
    have hK : ∀ J ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
          (fun r => a (e.symm r).1 (e.symm r).2),
        ∀ i, (Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ J))
          ∈ admissibleIdx (A i) (a i) := by
      intro J hJ i
      exact admIdx_vstack p e A a J hJ i
    obtain ⟨Mrest, hMeval, hMwidth, hMrho⟩ :=
      inv_bdiag D' hcard p e rest c (fun _ => R) Wmax
        (fun i => admissibleIdx (A i) (a i))
        (admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
          (fun r => a (e.symm r).1 (e.symm r).2)) hwi hK hfac1 hfac2
    have hne : (Finset.univ : Finset ι).Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr (fun hemp => ?_)
      have hc : Fintype.card ι = 0 := by
        rw [← Finset.card_univ, hemp]
        simp
      omega
    obtain ⟨i0, -⟩ := hne
    refine ⟨Net.step (∑ i, p i) (fun r j => A (e.symm r).1 (e.symm r).2 j)
      (fun r => a (e.symm r).1 (e.symm r).2) Mrest, ?_, ?_, ?_⟩
    · funext x
      have hMv : ∀ v : (i : ι) → Fin (p i) → ℝ,
          Mrest.eval (fun s => v (e.symm s).1 (e.symm s).2) = ∑ i, c i * (rest i).eval (v i) := by
        intro v
        rw [hMeval]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        refine congrArg (fun t => c i * t) ?_
        refine congrArg (fun t => (rest i).eval t) ?_
        funext j
        exact congrArg (fun z : (Σ i : ι, Fin (p i)) => v z.1 z.2)
          (Equiv.symm_apply_apply e (⟨i, j⟩ : Σ i : ι, Fin (p i)))
      exact assemble_step_eval p e A a rest Mrest c hMv x
    · refine width_step d D' (∑ i, p i) _ _ Mrest (Fintype.card ι * Wmax) ?_ hMwidth
      have hdW : d ≤ Wmax :=
        le_trans (width_ge_d (Net.step (p i0) (A i0) (a i0) (rest i0))) (hwidth i0)
      calc d ≤ Wmax := hdW
        _ = 1 * Wmax := (one_mul Wmax).symm
        _ ≤ Fintype.card ι * Wmax := Nat.mul_le_mul hcard le_rfl
    · refine le_trans (step_rho_le p e A a Mrest ({Finset.univ} : Finset (Finset (Fin d))) 1
        (Real.sqrt (∑ i, (c i * R) ^ 2)) zero_le_one ?_ hMrho) ?_
      · intro I hI J hJ i
        rw [Finset.mem_singleton] at hJ
        subst hJ
        exact hbound I hI Finset.univ (Finset.mem_singleton_self _) i
      · have h1 : (∑ i, (c i * R) ^ 2) = R ^ 2 * ∑ i, (c i) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [h1, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq_eq_abs, abs_of_nonneg hR]
        exact le_of_eq (by ring)
  have assemble_final : ∀ (D : ℕ) {d : ℕ} {ι : Type} [Fintype ι] (hcard : 0 < Fintype.card ι)
      (Nb Mb : ι → Net d D) (c : ι → ℝ) (Wmax : ℕ) (R : ℝ), 0 ≤ R →
      (∀ i, (Mb i).eval = (Nb i).eval) →
      (∀ i, (Mb i).width ≤ Wmax) →
      (∀ i, ∀ k : Fin (D + 1),
        fac d D (Mb i) ({Finset.univ} : Finset (Finset (Fin d))) k
          ≤ (if k.val = D then R else 1)) →
      ∃ N : Net d D,
        N.eval = (fun x : Fin d → ℝ => ∑ i, c i * (Nb i).eval x) ∧
        N.width ≤ Fintype.card ι * Wmax ∧
        N.rho ≤ Real.sqrt (Fintype.card ι : ℝ) * R * Real.sqrt (∑ i, (c i) ^ 2) := by
    intro D
    rcases D with _ | D'
    · intro d ι _ hcard Nb Mb c Wmax R hR hE hW hF
      have hrho : ∀ i, (Mb i).rho ≤ R := by
        intro i
        have h := hF i 0
        have h0v : (0 : Fin (0 + 1)).val = 0 := rfl
        rw [if_pos h0v] at h
        have hp : (Mb i).rho
            = fac d 0 (Mb i) {(Finset.univ : Finset (Fin d))} (0 : Fin 1) := by
          have h1 : (Mb i).rho
              = (Mb i).rhoAux {(Finset.univ : Finset (Fin d))} := rfl
          rw [h1, rhoAux_eq_prod]
          exact Fin.prod_univ_one _
        rw [hp]
        exact h
      obtain ⟨N, hN1, hN2, hN3⟩ := combine_zero d ι hcard Mb c Wmax R hW hrho hR
      refine ⟨N, ?_, hN2, hN3⟩
      rw [hN1]
      funext x
      exact Finset.sum_congr rfl (fun i _ => by rw [hE i])
    · intro d ι _ hcard Nb Mb c Wmax R hR hE hW hF
      classical
      obtain ⟨p, A, a, rest, hrest⟩ := step_decomp (D := D') (fun _ : ι => d) Mb
      let e : (Σ i : ι, Fin (p i)) ≃ Fin (∑ i, p i) := sigmaFinEquiv p
      have hW' : ∀ i, (Net.step (p i) (A i) (a i) (rest i)).width ≤ Wmax := fun i => by
        rw [← hrest i]
        exact hW i
      have htop : ∀ I ∈ admissibleIdx (fun r j => A (e.symm r).1 (e.symm r).2 j)
            (fun r => a (e.symm r).1 (e.symm r).2),
          ∀ J ∈ ({Finset.univ} : Finset (Finset (Fin d))), ∀ i,
            opNormSpectral ((A i).submatrix
              (fun j : ↥(Finset.univ.filter (fun j : Fin (p i) => e ⟨i, j⟩ ∈ I)) =>
                (j : Fin (p i)))
              (fun j : ↥J => (j : Fin d))) ≤ 1 := by
        intro I hI J hJ i
        rw [Finset.mem_singleton] at hJ
        subst hJ
        have h0v : (0 : Fin (D' + 2)).val = 0 := rfl
        have h := hF i 0
        rw [if_neg (by omega : ¬ ((0 : Fin (D' + 2)).val = D' + 1))] at h
        rw [hrest i, fac_zero_step] at h
        exact le_trans (le_ssnpNorm (admissibleIdx (A i) (a i))
          {Finset.univ} (A i) (admIdx_vstack p e A a I hI i)
          (Finset.mem_singleton_self _)) h
      have hf1 : ∀ i, ∀ k : Fin (D' + 1), k.val < D' →
          fac (p i) D' (rest i) (admissibleIdx (A i) (a i)) k ≤ 1 := by
        intro i k hk
        have hkj : (Fin.succ k).val = k.val + 1 := rfl
        have h := hF i k.succ
        rw [if_neg (by omega : ¬ ((Fin.succ k).val = D' + 1))] at h
        rw [hrest i, fac_step_succ] at h
        exact h
      have hf2 : ∀ i, fac (p i) D' (rest i) (admissibleIdx (A i) (a i))
          ⟨D', Nat.lt_succ_self D'⟩ ≤ R := by
        intro i
        have h := hF i ⟨D' + 1, Nat.lt_succ_self (D' + 1)⟩
        rw [if_pos rfl] at h
        rw [hrest i] at h
        rw [show (⟨D' + 1, Nat.lt_succ_self (D' + 1)⟩ : Fin (D' + 1 + 1))
            = (⟨D', Nat.lt_succ_self D'⟩ : Fin (D' + 1)).succ from rfl] at h
        rw [fac_step_succ] at h
        exact h
      obtain ⟨N, hN1, hN2, hN3⟩ :=
        assemble_final_pos hcard D' p e A a rest c R Wmax hR hW' htop hf1 hf2
      refine ⟨N, ?_, hN2, hN3⟩
      rw [hN1]
      funext x
      exact Finset.sum_congr rfl (fun i _ => by rw [← hrest i, hE i])
  have fac_nonneg : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d)))
      (k : Fin (D + 1)), 0 ≤ fac d D N I0 k := by
    intro d D N
    induction N with
    | base d W b =>
        intro I0 k
        refine Fin.cases ?_ ?_ k
        · exact ssnp_nonneg ({Finset.univ} : Finset (Finset (Fin 1))) I0 W
        · intro j
          exact j.elim0
    | step m W b rest ih =>
        intro I0 k
        refine Fin.cases ?_ ?_ k
        · exact ssnp_nonneg (admissibleIdx W b) I0 W
        · intro j
          exact ih (admissibleIdx W b) j
  have constNet : ∀ (d D : ℕ) (γ : ℝ), ∃ K : Net d D,
      (∀ x : Fin d → ℝ, K.eval x = γ) ∧ K.width ≤ max d 1 ∧
      (∀ (I0 : Finset (Finset (Fin d))) (k : Fin (D + 1)), fac d D K I0 k = 0) := by
    intro d D
    induction D with
    | zero =>
        intro γ
        refine ⟨Net.base d (0 : Matrix (Fin 1) (Fin d) ℝ) (fun _ => γ), ?_, ?_, ?_⟩
        · intro x
          show (∑ j, (0 : Matrix (Fin 1) (Fin d) ℝ) 0 j * x j) + (fun _ : Fin 1 => γ) 0 = γ
          simp
        · show max d 1 ≤ max d 1
          exact le_rfl
        · intro I0 k
          show ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 (0 : Matrix (Fin 1) (Fin d) ℝ) = 0
          exact ssnp_zero _ _
    | succ D ih =>
        intro γ
        obtain ⟨K, hKe, hKw, hKf⟩ := ih γ
        refine ⟨Net.step d (0 : Matrix (Fin d) (Fin d) ℝ) (fun _ : Fin d => (0 : ℝ)) K,
          ?_, ?_, ?_⟩
        · intro x
          have h0 : (fun k => max ((∑ j, (0 : Matrix (Fin d) (Fin d) ℝ) k j * x j)
              + (fun _ : Fin d => (0 : ℝ)) k) 0) = fun _ => (0 : ℝ) := by
            funext k
            simp
          show K.eval (fun k => max ((∑ j, (0 : Matrix (Fin d) (Fin d) ℝ) k j * x j)
            + (fun _ : Fin d => (0 : ℝ)) k) 0) = γ
          rw [h0]
          exact hKe 0
        · show max d K.width ≤ max d 1
          exact max_le (le_max_left d 1) hKw
        · intro I0 k
          refine Fin.cases ?_ ?_ k
          · show ssnpNorm (admissibleIdx (0 : Matrix (Fin d) (Fin d) ℝ)
                (fun _ : Fin d => (0 : ℝ))) I0 (0 : Matrix (Fin d) (Fin d) ℝ) = 0
            exact ssnp_zero _ _
          · intro j
            show fac d D K (admissibleIdx (0 : Matrix (Fin d) (Fin d) ℝ)
              (fun _ : Fin d => (0 : ℝ))) j = 0
            exact hKf _ j





  intro d D ι _ hcard Nb c Wmax R hwidth hrho hR
  classical
  have hbranch : ∀ i : ι, ∃ M : Net d D, (M.eval = (Nb i).eval) ∧ (M.width ≤ Wmax) ∧
      (∀ k : Fin (D + 1), fac d D M ({Finset.univ} : Finset (Finset (Fin d))) k
        ≤ (if k.val = D then R else 1)) := by
    intro i
    by_cases hz : (Nb i).rho = 0
    · obtain ⟨K, hKe, hKw, hKf⟩ := constNet d D ((Nb i).eval 0)
      obtain ⟨hdW, h1W⟩ := top_width_facts (D := D) hcard Nb Wmax hwidth
      refine ⟨K, ?_, le_trans hKw (max_le hdW h1W), ?_⟩
      · funext x
        rw [hKe x]
        exact (statopia_math_node_4125812754_59b5a470 d D (Nb i) hz x).symm
      · intro k
        rw [hKf ({Finset.univ} : Finset (Finset (Fin d))) k]
        by_cases hk : k.val = D
        · rw [if_pos hk]
          exact hR
        · rw [if_neg hk]
          exact zero_le_one
    · have hpos : 0 < (Nb i).rho := by
        rcases lt_or_eq_of_le (rho_nonneg (Nb i)) with h | h
        · exact h
        · exact absurd h.symm hz
      have hprod : (∏ k : Fin (D + 1),
            fac d D (Nb i) ({Finset.univ} : Finset (Finset (Fin d))) k) = (Nb i).rho := by
        rw [← rhoAux_eq_prod]
        rfl
      have hf : ∀ j, 0 < fac d D (Nb i) ({Finset.univ} : Finset (Finset (Fin d))) j := by
        intro j
        refine lt_of_le_of_ne (fac_nonneg d D (Nb i) _ j) ?_
        intro h0
        have hzero : (∏ k : Fin (D + 1),
              fac d D (Nb i) ({Finset.univ} : Finset (Finset (Fin d))) k) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) h0.symm
        rw [hprod] at hzero
        exact hz hzero
      refine ⟨gauge d D (Nb i) (balAl d D (Nb i)
        ({Finset.univ} : Finset (Finset (Fin d))) 1) 1, ?_, ?_, ?_⟩
      · funext x
        exact bal_eval d D (Nb i) ({Finset.univ} : Finset (Finset (Fin d))) hf x
      · rw [bal_width d D (Nb i) ({Finset.univ} : Finset (Finset (Fin d)))]
        exact hwidth i
      · intro k
        rw [bal_fac_one d D (Nb i) ({Finset.univ} : Finset (Finset (Fin d))) hf k]
        by_cases hk : k.val = D
        · rw [if_pos hk, if_pos hk]
          exact hrho i
        · rw [if_neg hk, if_neg hk]
  choose Mb hM using hbranch
  have hMe : ∀ i, (Mb i).eval = (Nb i).eval := fun i => (hM i).1
  have hMw : ∀ i, (Mb i).width ≤ Wmax := fun i => (hM i).2.1
  have hMf : ∀ i, ∀ k : Fin (D + 1),
      fac d D (Mb i) ({Finset.univ} : Finset (Finset (Fin d))) k
        ≤ (if k.val = D then R else 1) := fun i => (hM i).2.2
  exact assemble_final D hcard Nb Mb c Wmax R hR hMe hMw hMf
  /- @proof-region region.target-node.session.a9982258be3019cc end -/

end Statlib.Imported

