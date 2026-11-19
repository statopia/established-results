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
theorem statopia_math_node_4125812754_59b5a470 : ∀ (d D : ℕ) (N : Net d D) (h : N.rho = 0),
    ∀ x : Fin d → ℝ, N.eval x = N.eval 0 := by
  /- @proof-region region.target-node.session.9647c743bd728566 begin -/
  intro d D
  classical
  have sqrt_nonneg : ∀ {y : ℝ}, 0 ≤ y → 0 ≤ Real.sqrt y := by
    intro y hy
    exact (Real.le_sqrt le_rfl hy).mpr (by simpa using hy)

  have bddAbove_opNorm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ hι hκ A
    letI : Fintype ι := hι
    letI : Fintype κ := hκ
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    have hx' : (∑ j : κ, x j ^ 2) = 1 := hx
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
            (fun j => A i j) (fun j => x j)
      _ = ∑ i, ∑ j, A i j ^ 2 := by
          simp [hx']
  have opNorm_le_of_sum_sq_one : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro ι κ hι hκ A x hx
    letI : Fintype ι := hι
    letI : Fintype κ := hκ
    have hx' : (∑ j : κ, x j ^ 2) = 1 := hx
    rw [opNormSpectral]
    exact le_csSup (bddAbove_opNorm A) ⟨x, hx', rfl⟩
  have opNorm_eq_zero_imp : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (A : Matrix ι κ ℝ), opNormSpectral A = 0 → ∀ (i : ι) (j : κ), A i j = 0 := by
    intro ι κ hι hκ A hzero i j
    letI : Fintype ι := hι
    letI : Fintype κ := hκ
    have hzero' : opNormSpectral A = 0 := hzero
    have hu1 : (∑ k : κ, (if k = j then (1 : ℝ) else 0) ^ 2) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hj
        simp at hj
    have hrow : ∀ a : ι, (∑ k : κ, A a k * (if k = j then (1 : ℝ) else 0)) = A a j := by
      intro a
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hk
        simp [hk]
      · intro hj
        simp at hj
    have hle : Real.sqrt (∑ a, A a j ^ 2) ≤ opNormSpectral A := by
      have h := opNorm_le_of_sum_sq_one A (fun k => if k = j then (1 : ℝ) else 0) hu1
      simpa only [hrow] using h
    rw [hzero'] at hle
    have hnn : 0 ≤ Real.sqrt (∑ a, A a j ^ 2) :=
      sqrt_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg (A a j))
    have hz : (∑ a, A a j ^ 2) = 0 :=
      (Real.sqrt_eq_zero (Finset.sum_nonneg fun a _ => sq_nonneg (A a j))).mp
        (le_antisymm hle hnn)
    have hterm : A i j ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (A a j))).mp hz i
        (Finset.mem_univ i)
    exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hterm
  have ssnpNorm_le_of_mem : ∀ {nrows ncols : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (Irows : Finset (Finset (Fin nrows))) (Jcols : Finset (Finset (Fin ncols)))
      (I : Finset (Fin nrows)) (J : Finset (Fin ncols)), I ∈ Irows → J ∈ Jcols →
      opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
        (fun j : ↥J => (j : Fin ncols))) ≤ ssnpNorm Irows Jcols W := by
    intro nrows ncols W Irows Jcols I J hI hJ
    have hbdd : BddAbove {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols)))} := by
      have hrange : Set.Finite (Set.range (fun q : ↥(Irows.product Jcols) =>
          opNormSpectral (W.submatrix (fun i : ↥((q.1 : Finset (Fin nrows) × Finset (Fin ncols)).1) =>
              (i : Fin nrows))
            (fun j : ↥((q.1 : Finset (Fin nrows) × Finset (Fin ncols)).2) => (j : Fin ncols))))) :=
        Set.finite_range _
      refine Set.Finite.bddAbove (Set.Finite.subset hrange ?_)
      rintro c ⟨I', hI', J', hJ', rfl⟩
      exact ⟨⟨(I', J'), by simp [Finset.mem_product, hI', hJ']⟩, rfl⟩
    rw [ssnpNorm]
    exact le_csSup hbdd ⟨I, hI, J, hJ, rfl⟩
  have key_sub : ∀ {nrows ncols : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (Irows : Finset (Finset (Fin nrows))) (Jcols : Finset (Finset (Fin ncols))),
      ssnpNorm Irows Jcols W = 0 →
      ∀ (I : Finset (Fin nrows)) (J : Finset (Fin ncols)) (i : Fin nrows) (j : Fin ncols),
        I ∈ Irows → J ∈ Jcols → i ∈ I → j ∈ J → W i j = 0 := by
    intro nrows ncols W Irows Jcols hzero I J i j hI hJ hi hj
    have hle := ssnpNorm_le_of_mem W Irows Jcols I J hI hJ
    rw [hzero] at hle
    have hnn : 0 ≤ opNormSpectral (W.submatrix (fun a : ↥I => (a : Fin nrows))
        (fun b : ↥J => (b : Fin ncols))) := by
      rw [opNormSpectral]
      exact Real.sSup_nonneg (by
        rintro c ⟨x, hx, rfl⟩
        exact sqrt_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _))
    have h0 : opNormSpectral (W.submatrix (fun a : ↥I => (a : Fin nrows))
        (fun b : ↥J => (b : Fin ncols))) = 0 := le_antisymm hle hnn
    have hzj := opNorm_eq_zero_imp (W.submatrix (fun a : ↥I => (a : Fin nrows))
      (fun b : ↥J => (b : Fin ncols))) h0 ⟨i, hi⟩ ⟨j, hj⟩
    simpa using hzj
  have adm_mem : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ) (b : Fin nrows → ℝ)
      (I : Finset (Fin nrows)),
      I ∈ admissibleIdx W b ↔ ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (W i, b i) ≠ -(W j, b j) := by
    intro ncols nrows W b I
    rw [admissibleIdx]
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨Finset.subset_univ I, h⟩
  have adm_pairwise : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) (y : Fin ncols → ℝ) (i j : Fin nrows), i ≠ j →
      0 < (∑ k, W i k * y k) + b i → 0 < (∑ k, W j k * y k) + b j →
      (W i, b i) ≠ -(W j, b j) := by
    intro ncols nrows W b y i j hij hpi hpj hneg
    have hrow : W i = -W j := by
      have h := congrArg Prod.fst hneg
      simpa using h
    have hsum : (∑ k, W i k * y k) = -(∑ k, W j k * y k) := by
      rw [hrow]
      simp [Pi.neg_apply, Finset.sum_neg_distrib, neg_mul]
    have hb : b i = -b j := by
      have h := congrArg Prod.snd hneg
      simpa using h
    linarith

  have key : ∀ D : ℕ, ∀ (d : ℕ) (N : Paper9d36.Net d D) (I0 : Finset (Finset (Fin d))),
      N.rhoAux I0 = 0 →
      ∀ y y' : Fin d → ℝ,
        (∃ J ∈ I0, ∀ j, y j ≠ 0 → j ∈ J) →
        (∃ J ∈ I0, ∀ j, y' j ≠ 0 → j ∈ J) →
        N.eval y = N.eval y' := by
    intro D
    induction D with
    | zero =>
      intro d N I0 h y y' hy hy'
      cases N with
      | base dd W b =>
        obtain ⟨Jy, hJy, hsuppy⟩ := hy
        obtain ⟨Jy', hJy', hsuppy'⟩ := hy'
        have hz : ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W = 0 := h
        have hW : ∀ (J : Finset (Fin d)), J ∈ I0 → ∀ j ∈ J, W 0 j = 0 := fun J hJ j hj =>
          key_sub W {(Finset.univ : Finset (Fin 1))} I0 hz Finset.univ J 0 j
            (by simp) hJ (by simp) hj
        have hWy : (∑ j, W 0 j * y j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h0 : y j = 0
          · simp [h0]
          · rw [hW Jy hJy j (hsuppy j h0), zero_mul]
        have hWy' : (∑ j, W 0 j * y' j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases h0 : y' j = 0
          · simp [h0]
          · rw [hW Jy' hJy' j (hsuppy' j h0), zero_mul]
        simp only [Net.eval]
        rw [hWy, hWy']
    | succ D ih =>
      intro d N I0 h y y' hy hy'
      cases N with
      | step m W b rest =>
        obtain ⟨Jy, hJy, hsuppy⟩ := hy
        obtain ⟨Jy', hJy', hsuppy'⟩ := hy'
        have hsplit : ssnpNorm (admissibleIdx W b) I0 W * rest.rhoAux (admissibleIdx W b) = 0 := h
        have hsingle : ∀ (i : Fin m), ({i} : Finset (Fin m)) ∈ admissibleIdx W b := by
          intro i
          refine (adm_mem W b {i}).mpr ?_
          intro a ha c hc hac
          rw [Finset.mem_singleton] at ha hc
          exact absurd (ha.trans hc.symm) hac
        rcases mul_eq_zero.mp hsplit with h1 | h2
        · have hzero : ∀ (J : Finset (Fin d)), J ∈ I0 → ∀ (i : Fin m), ∀ j ∈ J, W i j = 0 := by
            intro J hJ i j hj
            exact key_sub W (admissibleIdx W b) I0 h1 {i} J i j (hsingle i) hJ (by simp) hj
          have hWy : ∀ k : Fin m, (∑ j, W k j * y j) + b k = b k := by
            intro k
            have hrow : (∑ j, W k j * y j) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases h0 : y j = 0
              · simp [h0]
              · rw [hzero Jy hJy k j (hsuppy j h0), zero_mul]
            rw [hrow, zero_add]
          have hWy' : ∀ k : Fin m, (∑ j, W k j * y' j) + b k = b k := by
            intro k
            have hrow : (∑ j, W k j * y' j) = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              by_cases h0 : y' j = 0
              · simp [h0]
              · rw [hzero Jy' hJy' k j (hsuppy' j h0), zero_mul]
            rw [hrow, zero_add]
          simp only [Net.eval]
          simp only [hWy, hWy']
        · have hne : ∀ z : Fin d → ℝ, ∃ J ∈ admissibleIdx W b, ∀ j,
              (fun k => max ((∑ i, W k i * z i) + b k) 0) j ≠ 0 → j ∈ J := by
            intro z
            refine ⟨Finset.univ.filter (fun k => 0 < (∑ i, W k i * z i) + b k), ?_, ?_⟩
            · refine (adm_mem W b _).mpr ?_
              intro i hi j hj hij
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
              exact adm_pairwise W b z i j hij hi hj
            · intro j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              intro h0
              by_contra hle
              exact h0 (max_eq_right (not_lt.mp hle))
          simp only [Net.eval]
          exact ih m rest (admissibleIdx W b) h2 _ _ (hne y) (hne y')
  intro N h x
  exact key D d N {(Finset.univ : Finset (Fin d))} h x 0
    ⟨Finset.univ, by simp, by simp⟩ ⟨Finset.univ, by simp, by simp⟩
  /- @proof-region region.target-node.session.9647c743bd728566 end -/

end Statlib.Imported

