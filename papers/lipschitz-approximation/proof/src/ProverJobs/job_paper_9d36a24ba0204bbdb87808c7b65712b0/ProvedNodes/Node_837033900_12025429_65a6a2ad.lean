import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1473930285_81eec7d7_94e9f955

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
theorem statopia_math_node_837033900_12025429 : ∀ (ns d D : ℕ) (N : Net d D) (E : ℕ) (cont : Net ns E) (γ P : ℝ)
    (hγ : 0 ≤ γ) (hNrho : 0 < N.rho) (hrho : N.rho ≤ γ)
    (hcont : ∀ I0 : Finset (Finset (Fin ns)), cont.rhoAux I0 ≤ P) (hP : 0 ≤ P),
    ∃ (Enew : ℕ) (A : Net (ns + d) Enew),
      Enew = E + (D + 1) ∧
      A.width ≤ max cont.width (ns + N.width) ∧
      (∀ (hns : 0 < ns) (y : Fin (ns + d) → ℝ) (v : ℝ),
        (∀ k : Fin ns, 0 ≤ y (Fin.castAdd d k)) →
        0 ≤ y (Fin.castAdd d ⟨0, hns⟩) + v →
        N.eval (fun j : Fin d => y (Fin.natAdd ns j)) = v →
        A.eval y = cont.eval (fun k : Fin ns =>
          if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v
          else y (Fin.castAdd d k))) ∧
      (∀ I0 : Finset (Finset (Fin (ns + d))), A.rhoAux I0 ≤ (1 + γ) * P) := by
  /- @proof-region region.target-node.session.1a4e3d579100eefe begin -/
  intro ns d D N E cont gam P hgamma hrho_pos hrho_le hcont hP
  have opNorm_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    unfold opNormSpectral
    exact Real.sSup_nonneg (by rintro c ⟨x, hx, rfl⟩; exact Real.sqrt_nonneg _)
  have ssnp_nonneg : ∀ {nr nc : ℕ} (Ir : Finset (Finset (Fin nr))) (Jc : Finset (Finset (Fin nc)))
      (W : Matrix (Fin nr) (Fin nc) ℝ), 0 ≤ ssnpNorm Ir Jc W := by
    intro nr nc Ir Jc W
    unfold ssnpNorm
    exact Real.sSup_nonneg (by rintro c ⟨I, hI, J, hJ, rfl⟩; exact opNorm_nonneg _)
  have opNorm_elem_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A x hx
    have hXY : (∑ i, (∑ j, A i j * x j) ^ 2) ≤ ∑ i, ∑ j, A i j ^ 2 := by
      calc ∑ i, (∑ j, A i j * x j) ^ 2
          ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) :=
            Finset.sum_le_sum (fun i _ =>
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j))
        _ = ∑ i, ∑ j, A i j ^ 2 := by rw [hx]; simp
    have hX0 : 0 ≤ ∑ i, (∑ j, A i j * x j) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hY0 : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
    nlinarith [Real.sq_sqrt hX0, Real.sq_sqrt hY0,
      Real.sqrt_nonneg (∑ i, (∑ j, A i j * x j) ^ 2), Real.sqrt_nonneg (∑ i, ∑ j, A i j ^ 2)]
  have opNorm_set_bddAbove : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ _ _ A
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    exact opNorm_elem_le A x hx
  have opNorm_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A
    unfold opNormSpectral
    exact Real.sSup_le
      (fun c hc => by obtain ⟨x, hx, rfl⟩ := hc; exact opNorm_elem_le A x hx)
      (Real.sqrt_nonneg _)
  have le_opNorm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro ι κ _ _ A x hx
    exact le_csSup (opNorm_set_bddAbove A) ⟨x, hx, rfl⟩
  have opNorm_scale : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (c : ℝ),
      0 ≤ c → opNormSpectral (Matrix.of (fun i j => c * A i j)) ≤ c * opNormSpectral A := by
    intro ι κ _ _ A c hc
    refine Real.sSup_le ?_ (mul_nonneg hc (opNorm_nonneg A))
    rintro e ⟨x, hx, rfl⟩
    have hrow : ∀ i, (∑ j, (Matrix.of (fun i j => c * A i j)) i j * x j)
        = c * ∑ j, A i j * x j := by
      intro i
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => mul_assoc c (A i j) (x j))
    have hsq : (∑ i, (∑ j, (Matrix.of (fun i j => c * A i j)) i j * x j) ^ 2)
        = c ^ 2 * ∑ i, (∑ j, A i j * x j) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hrow i, mul_pow])
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (le_opNorm A x hx) hc
  have ssnp_bddAbove : ∀ {nr nc : ℕ} (Ir : Finset (Finset (Fin nr)))
      (Jc : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
      BddAbove {c : ℝ | ∃ I ∈ Ir, ∃ J ∈ Jc,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
          (fun j : ↥J => (j : Fin nc)))} := by
    intro nr nc Ir Jc W
    let F : ↥Ir × ↥Jc → ℝ := fun p =>
      opNormSpectral (W.submatrix (fun i : ↥((p.1 : Finset (Fin nr))) => (i : Fin nr))
        (fun j : ↥((p.2 : Finset (Fin nc))) => (j : Fin nc)))
    have hsub : {c : ℝ | ∃ I ∈ Ir, ∃ J ∈ Jc,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
          (fun j : ↥J => (j : Fin nc)))} ⊆ Set.range F := by
      rintro c ⟨I, hI, J, hJ, rfl⟩
      exact ⟨(⟨I, hI⟩, ⟨J, hJ⟩), rfl⟩
    exact Set.Finite.bddAbove ((Set.finite_range F).subset hsub)
  have le_ssnp : ∀ {nr nc : ℕ} (Ir : Finset (Finset (Fin nr)))
      (Jc : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ)
      (I : Finset (Fin nr)) (J : Finset (Fin nc)), I ∈ Ir → J ∈ Jc →
      opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
        (fun j : ↥J => (j : Fin nc))) ≤ ssnpNorm Ir Jc W := by
    intro nr nc Ir Jc W I J hI hJ
    exact le_csSup (ssnp_bddAbove Ir Jc W) ⟨I, hI, J, hJ, rfl⟩
  have opNorm_submatrix_le : ∀ {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
      (A : Matrix ι κ' ℝ) (φ : κ → κ'), Function.Injective φ →
      opNormSpectral (A.submatrix id φ) ≤ opNormSpectral A := by
    intro ι κ κ' _ _ _ A φ hφ
    refine Real.sSup_le ?_ (opNorm_nonneg A)
    rintro e ⟨x, hx, rfl⟩
    classical
    set y : κ' → ℝ := fun k' => if h : ∃ k, φ k = k' then x (Classical.choose h) else 0 with hydef
    have hyapply : ∀ k', y k'
        = if h : ∃ k, φ k = k' then x (Classical.choose h) else 0 := fun k' => rfl
    have hzero : ∀ k', ¬ (∃ k, φ k = k') → y k' = 0 := by
      intro k' hne
      rw [hyapply k', dif_neg hne]
    have hyval : ∀ k, y (φ k) = x k := by
      intro k
      rw [hyapply (φ k)]
      have hex : ∃ k', φ k' = φ k := ⟨k, rfl⟩
      rw [dif_pos hex]
      exact congrArg x (hφ (Classical.choose_spec hex))
    have hysum : (∑ k', y k' ^ 2) = 1 := by
      have h1 : (∑ k' ∈ (Finset.univ.image φ), y k' ^ 2) = ∑ k', y k' ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro k' _ hk'
        rw [hzero k']
        · simp
        · rintro ⟨k, hk⟩
          exact hk' (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      have h2 : (∑ k' ∈ (Finset.univ.image φ), y k' ^ 2) = ∑ k, y (φ k) ^ 2 := by
        refine Finset.sum_image ?_
        intro a _ b _ hab
        exact hφ hab
      rw [← h1, h2]
      simp only [hyval, hx]
    have hyA : ∀ i, (∑ k', A i k' * y k') = ∑ k, (A.submatrix id φ) i k * x k := by
      intro i
      have h1 : (∑ k' ∈ (Finset.univ.image φ), A i k' * y k') = ∑ k', A i k' * y k' := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro k' _ hk'
        rw [hzero k']
        · simp
        · rintro ⟨k, hk⟩
          exact hk' (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
      have h2 : (∑ k' ∈ (Finset.univ.image φ), A i k' * y k')
          = ∑ k, A i (φ k) * y (φ k) := by
        refine Finset.sum_image ?_
        intro a _ b _ hab
        exact hφ hab
      rw [← h1, h2]
      simp only [hyval, Matrix.submatrix_apply, id_eq]
    have hmain : (∑ i, (∑ k', A i k' * y k') ^ 2)
        = ∑ i, (∑ k, (A.submatrix id φ) i k * x k) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by rw [hyA i])
    rw [← hmain]
    exact le_opNorm A y hysum
  have ssnp_scale : ∀ {nr nc : ℕ} (Ir : Finset (Finset (Fin nr)))
      (Jc : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ) (c : ℝ), 0 ≤ c →
      ssnpNorm Ir Jc (Matrix.of (fun i j => c * W i j)) ≤ c * ssnpNorm Ir Jc W := by
    intro nr nc Ir Jc W c hc
    refine Real.sSup_le ?_ (mul_nonneg hc (ssnp_nonneg Ir Jc W))
    rintro e ⟨I, hI, J, hJ, rfl⟩
    have h1 : opNormSpectral ((Matrix.of (fun i j => c * W i j)).submatrix
        (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc)))
        ≤ c * opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
          (fun j : ↥J => (j : Fin nc))) :=
      opNorm_scale (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc))) c hc
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_ssnp Ir Jc W I J hI hJ) hc)
  have opNorm_rows_le : ∀ {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
      (A : Matrix ι' κ ℝ) (ψ : ι → ι'), Function.Injective ψ →
      opNormSpectral (A.submatrix ψ id) ≤ opNormSpectral A := by
    intro ι ι' κ _ _ _ A ψ hψ
    refine Real.sSup_le ?_ (opNorm_nonneg A)
    rintro e ⟨x, hx, rfl⟩
    classical
    have hgoal : (∑ i, (∑ j, (A.submatrix ψ id) i j * x j) ^ 2)
        = ∑ i, (∑ j, A (ψ i) j * x j) ^ 2 :=
      Finset.sum_congr rfl (fun i _ => by simp only [Matrix.submatrix_apply, id_eq])
    have hX0 : 0 ≤ ∑ i, (∑ j, A (ψ i) j * x j) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have hY0 : 0 ≤ ∑ i', (∑ j, A i' j * x j) ^ 2 :=
      Finset.sum_nonneg (fun i' _ => sq_nonneg _)
    have hle : (∑ i, (∑ j, A (ψ i) j * x j) ^ 2)
        ≤ ∑ i', (∑ j, A i' j * x j) ^ 2 := by
      have h1 : (∑ i, (∑ j, A (ψ i) j * x j) ^ 2)
          = ∑ i' ∈ (Finset.univ.image ψ), (∑ j, A i' j * x j) ^ 2 :=
        (Finset.sum_image (f := fun i' => (∑ j, A i' j * x j) ^ 2)
          (fun a _ b _ hab => hψ hab)).symm
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i' _ _ => sq_nonneg _)
    rw [hgoal]
    nlinarith [Real.sq_sqrt hX0, Real.sq_sqrt hY0,
      Real.sqrt_nonneg (∑ i, (∑ j, A (ψ i) j * x j) ^ 2),
      Real.sqrt_nonneg (∑ i', (∑ j, A i' j * x j) ^ 2), le_opNorm A x hx]
  have ssnp_rows_univ : ∀ {nr nc : ℕ} (Ir : Finset (Finset (Fin nr)))
      (Jc : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
      ssnpNorm Ir Jc W ≤ ssnpNorm {Finset.univ} Jc W := by
    intro nr nc Ir Jc W
    refine Real.sSup_le ?_ (ssnp_nonneg _ Jc W)
    rintro e ⟨I, hI, J, hJ, rfl⟩
    refine le_trans ?_ (le_ssnp ({Finset.univ} : Finset (Finset (Fin nr))) Jc W Finset.univ J
      (by simp) hJ)
    exact opNorm_rows_le
      (W.submatrix (fun i : ↥(Finset.univ : Finset (Fin nr)) => (i : Fin nr))
        (fun j : ↥J => (j : Fin nc)))
      (fun i : ↥I => (⟨(i : Fin nr), Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin nr))))
      (fun a b hab => Subtype.ext
        (congrArg (fun x : ↥(Finset.univ : Finset (Fin nr)) => (x : Fin nr)) hab))
  have ssnp_cols_univ : ∀ {nr nc : ℕ} (Ir : Finset (Finset (Fin nr)))
      (Jc : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
      ssnpNorm Ir Jc W ≤ ssnpNorm Ir {Finset.univ} W := by
    intro nr nc Ir Jc W
    refine Real.sSup_le ?_ (ssnp_nonneg Ir _ W)
    rintro e ⟨I, hI, J, hJ, rfl⟩
    refine le_trans ?_ (le_ssnp Ir ({Finset.univ} : Finset (Finset (Fin nc))) W I Finset.univ hI
      (by simp))
    exact opNorm_submatrix_le
      (W.submatrix (fun i : ↥I => (i : Fin nr))
        (fun j : ↥(Finset.univ : Finset (Fin nc)) => (j : Fin nc)))
      (fun j : ↥J => (⟨(j : Fin nc), Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin nc))))
      (fun a b hab => Subtype.ext
        (congrArg (fun x : ↥(Finset.univ : Finset (Fin nc)) => (x : Fin nc)) hab))
  have adm_scale : ∀ {nr nc : ℕ} (W : Matrix (Fin nr) (Fin nc) ℝ) (b : Fin nr → ℝ)
      (c c' : ℝ), c ≠ 0 → c' ≠ 0 →
      admissibleIdx (Matrix.of (fun i j => c * W i j)) (fun i => c' * b i)
        = admissibleIdx W b := by
    intro nr nc W b c c' hc hc'
    unfold admissibleIdx
    refine Finset.filter_congr ?_
    intro I _
    have hfun : ∀ u v : Fin nr,
        ((Matrix.of (fun i j => c * W i j)) u
            = -((Matrix.of (fun i j => c * W i j)) v)) ↔ W u = -W v := by
      intro u v
      constructor
      · intro h
        funext k
        have hk : c * W u k = -(c * W v k) := congrFun h k
        have hk2 : c * W u k = c * (-(W v k)) := by rw [mul_neg]; exact hk
        rcases mul_eq_mul_left_iff.mp hk2 with h' | h'
        · exact h'
        · exact absurd h' hc
      · intro h
        funext k
        have hk : W u k = -W v k := congrFun h k
        show c * W u k = -(c * W v k)
        rw [hk, mul_neg]
    have hbb : ∀ u v : Fin nr, (c' * b u = -(c' * b v)) ↔ b u = -(b v) := by
      intro u v
      constructor
      · intro h
        have h2 : c' * b u = c' * (-(b v)) := by rw [mul_neg]; exact h
        rcases mul_eq_mul_left_iff.mp h2 with h' | h'
        · exact h'
        · exact absurd h' hc'
      · intro h
        rw [h, mul_neg]
    have hpt : ∀ i j : Fin nr,
        ((Matrix.of (fun i j => c * W i j)) i, c' * b i)
            = -((Matrix.of (fun i j => c * W i j)) j, c' * b j) ↔
          (W i, b i) = -(W j, b j) := by
      intro i j
      have hneg : -((Matrix.of (fun i j => c * W i j)) j, c' * b j)
          = (-((Matrix.of (fun i j => c * W i j)) j), -(c' * b j)) := rfl
      have hneg2 : -((W j), b j) = (-(W j), -(b j)) := rfl
      rw [hneg, hneg2, Prod.mk.injEq, Prod.mk.injEq, hfun i j, hbb i j]
    constructor
    · intro h i hi j hj hne hcon
      exact h i hi j hj hne ((hpt i j).mpr hcon)
    · intro h i hi j hj hne hcon
      exact h i hi j hj hne ((hpt i j).mp hcon)
  let hidProj : (d : ℕ) → Finset (Fin (ns + d)) → Finset (Fin d) :=
    fun d J => (J.filter (fun (c : Fin (ns + d)) => ns ≤ (c : ℕ))).attach.image (fun c =>
      (⟨(c.1 : ℕ) - ns, by
        have hc : (c.1 : ℕ) < ns + d := c.1.isLt
        have h1 : ns ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
        omega⟩ : Fin d))
  let padH : (m d : ℕ) → Matrix (Fin m) (Fin d) ℝ → Matrix (Fin (ns + m)) (Fin (ns + d)) ℝ :=
    fun m d W => Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d)) =>
      if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
      else if h2 : ns ≤ (r : ℕ) then
        W ⟨(r : ℕ) - ns, by have hr := r.isLt; omega⟩
          ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩
      else 0
  let padB : (m : ℕ) → (Fin m → ℝ) → (Fin (ns + m) → ℝ) :=
    fun m b => fun (r : Fin (ns + m)) =>
      if h2 : ns ≤ (r : ℕ) then b ⟨(r : ℕ) - ns, by have hr := r.isLt; omega⟩ else 0
  let padRW : (d : ℕ) → Matrix (Fin 1) (Fin d) ℝ → Matrix (Fin ns) (Fin (ns + d)) ℝ :=
    fun d W => Matrix.of fun (r : Fin ns) (c : Fin (ns + d)) =>
      if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
      else if (r : ℕ) = 0 then W 0 ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩
      else 0
  let padRB : (d : ℕ) → (Fin 1 → ℝ) → (Fin ns → ℝ) :=
    fun d b => fun (r : Fin ns) => if (r : ℕ) = 0 then b 0 else 0
  let Q : (d D : ℕ) → Net d D → ℝ → Finset (Finset (Fin d)) → Net (ns + d) (E + D + 1) :=
    fun d D N => Net.rec
      (motive := fun (d D : ℕ) (_ : Net d D) =>
        ℝ → Finset (Finset (Fin d)) → Net (ns + d) (E + D + 1))
      (fun (d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ) =>
        fun (lam : ℝ) (_ : Finset (Finset (Fin d))) =>
          Net.step ns (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j))
            (padRB d b) cont)
      (fun {d D : ℕ} (m : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) (rest : Net m D)
          (ih : ℝ → Finset (Finset (Fin m)) → Net (ns + m) (E + D + 1)) =>
        fun (lam : ℝ) (Iprev : Finset (Finset (Fin d))) =>
          Net.step (ns + m)
            (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j))
            (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))
            (ih (lam / ssnpNorm (admissibleIdx W b) Iprev W) (admissibleIdx W b)))
      N
  have hW : ∀ (d D : ℕ) (N : Net d D) (lam : ℝ) (Iprev : Finset (Finset (Fin d))),
      (Q d D N lam Iprev).width ≤ max cont.width (ns + N.width) := by
    intro d D N
    refine Net.rec (motive := fun (d D : ℕ) (N : Net d D) =>
      ∀ (lam : ℝ) (Iprev : Finset (Finset (Fin d))),
        (Q d D N lam Iprev).width ≤ max cont.width (ns + N.width)) ?_ ?_ N
    · intro d W b lam Iprev
      show max (ns + d) cont.width ≤ max cont.width (ns + max d 1)
      exact max_le (le_trans (Nat.add_le_add_left (le_max_left d 1) ns) (le_max_right _ _))
        (le_max_left _ _)
    · intro d D m W b rest ih lam Iprev
      show max (ns + d)
          (Q m D rest (lam / ssnpNorm (admissibleIdx W b) Iprev W) (admissibleIdx W b)).width
        ≤ max cont.width (ns + max d (Net.width rest))
      have h1 := ih (lam / ssnpNorm (admissibleIdx W b) Iprev W) (admissibleIdx W b)
      refine le_trans (max_le (le_max_left _ _) (le_trans h1 (le_max_right _ _))) ?_
      exact max_le
        (le_trans (Nat.add_le_add_left (le_max_left d (Net.width rest)) ns) (le_max_right _ _))
        (max_le (le_max_left _ _)
          (le_trans (Nat.add_le_add_left (le_max_right d (Net.width rest)) ns) (le_max_right _ _)))
  have rhoAux_nonneg : ∀ (d D : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))),
      0 ≤ N.rhoAux I0 := by
    intro d D N
    refine Net.rec (motive := fun (d D : ℕ) (N : Net d D) =>
      ∀ (I0 : Finset (Finset (Fin d))), 0 ≤ N.rhoAux I0) ?_ ?_ N
    · intro d W b I0
      exact ssnp_nonneg {(Finset.univ : Finset (Fin 1))} I0 W
    · intro d D m W b rest ih I0
      exact mul_nonneg (ssnp_nonneg (admissibleIdx W b) I0 W) (ih (admissibleIdx W b))

  have val_castAdd : ∀ (n m : ℕ) (k : Fin m), ((Fin.castAdd n k : Fin (m + n)) : ℕ) = (k : ℕ) :=
    fun n m k => by simp [Fin.castAdd] <;> omega
  have val_natAdd : ∀ (n m : ℕ) (j : Fin m), ((Fin.natAdd n j : Fin (n + m)) : ℕ) = n + (j : ℕ) :=
    fun n m j => by simp [Fin.natAdd] <;> omega
  have pat : ∀ (m d : ℕ) (G : Fin (ns + m) → Fin d → ℝ) (x : Fin (ns + d) → ℝ)
      (r : Fin (ns + m)),
      (∑ c : Fin (ns + d),
        (Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d)) =>
          if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
          else G r ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩) r c * x c)
        = (if hr : (r : ℕ) < ns then x ⟨(r : ℕ), by omega⟩ else 0)
          + ∑ j : Fin d, G r j * x (Fin.natAdd ns j) := by
    intro m d G x r
    classical
    have hsplit : (∑ c : Fin (ns + d),
        (Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d)) =>
          if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
          else G r ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩) r c * x c)
        = (∑ c : Fin (ns + d),
            (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * x c else 0))
          + ∑ c : Fin (ns + d),
            (if h : (c : ℕ) < ns then 0
              else G r ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩ * x c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : (c : ℕ) < ns
      · show (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else G r ⟨(c : ℕ) - ns, by have hc2 := c.isLt; omega⟩) * x c
          = (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * x c else 0)
            + (if h : (c : ℕ) < ns then 0
              else G r ⟨(c : ℕ) - ns, by have hc2 := c.isLt; omega⟩ * x c)
        rw [dif_pos hc, dif_pos hc, dif_pos hc] <;> ring
      · show (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else G r ⟨(c : ℕ) - ns, by have hc2 := c.isLt; omega⟩) * x c
          = (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * x c else 0)
            + (if h : (c : ℕ) < ns then 0
              else G r ⟨(c : ℕ) - ns, by have hc2 := c.isLt; omega⟩ * x c)
        rw [dif_neg hc, dif_neg hc, dif_neg hc] <;> ring
    rw [hsplit]
    have hst : (∑ c : Fin (ns + d),
        (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * x c else 0))
        = (if hr : (r : ℕ) < ns then x ⟨(r : ℕ), by omega⟩ else 0) := by
      by_cases hr : (r : ℕ) < ns
      · have hpt : ∀ c : Fin (ns + d),
            (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * x c else 0)
            = (if (⟨(r : ℕ), by omega⟩ : Fin (ns + d)) = c then (1 : ℝ) else 0) * x c := by
          intro c
          by_cases hc : (c : ℕ) < ns
          · by_cases hcc : (r : ℕ) = (c : ℕ)
            · have hic : (⟨(r : ℕ), by omega⟩ : Fin (ns + d)) = c := by
                apply Fin.ext
                show (r : ℕ) = (c : ℕ)
                exact hcc
              rw [dif_pos hc, if_pos hcc, if_pos hic] <;> ring
            · have hne : ¬ ((⟨(r : ℕ), by omega⟩ : Fin (ns + d)) = c) := by
                intro h
                have hv : ((⟨(r : ℕ), by omega⟩ : Fin (ns + d)) : ℕ) = (r : ℕ) := rfl
                exact hcc (by rw [← hv]; exact congrArg Fin.val h)
              rw [dif_pos hc, if_neg hcc, if_neg hne] <;> ring
          · have hne : ¬ ((⟨(r : ℕ), by omega⟩ : Fin (ns + d)) = c) := by
              intro h
              have hv : ((⟨(r : ℕ), by omega⟩ : Fin (ns + d)) : ℕ) = (r : ℕ) := rfl
              have h2 : (c : ℕ) = (r : ℕ) := by rw [← hv]; exact (congrArg Fin.val h).symm
              have hlt : (r : ℕ) < ns := hr
              omega
            rw [dif_neg hc, if_neg hne] <;> ring
        rw [Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_boole_mul, dif_pos hr]
        simp
      · have hpt : ∀ c : Fin (ns + d),
            (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0) * x c else 0) = 0 := by
          intro c
          by_cases hc : (c : ℕ) < ns
          · have hne : ¬ ((r : ℕ) = (c : ℕ)) := by omega
            rw [dif_pos hc, if_neg hne, zero_mul]
          · rw [dif_neg hc]
        rw [Finset.sum_congr rfl (fun c _ => hpt c), dif_neg hr]
        simp
    have hhd : (∑ c : Fin (ns + d),
        (if h : (c : ℕ) < ns then 0
          else G r ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩ * x c))
        = ∑ j : Fin d, G r j * x (Fin.natAdd ns j) := by
      have hzero : ∀ c ∈ (Finset.univ : Finset (Fin (ns + d))),
          c ∉ Finset.univ.image (Fin.natAdd ns) →
          (if h : (c : ℕ) < ns then (0 : ℝ)
            else G r ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩ * x c) = 0 := by
        intro c _ hc
        have hlt : (c : ℕ) < ns := by
          by_contra hge
          have hcd : (c : ℕ) < ns + d := c.isLt
          refine hc (Finset.mem_image.mpr ⟨⟨(c : ℕ) - ns, by omega⟩, Finset.mem_univ _,
            Fin.ext ?_⟩)
          show ns + ((c : ℕ) - ns) = (c : ℕ)
          omega
        rw [dif_pos hlt]
      have hinj : Set.InjOn (fun j : Fin d => (Fin.natAdd ns j : Fin (ns + d)))
          ↑(Finset.univ : Finset (Fin d)) := by
        intro a _ b _ hab
        have h3 : ns + (a : ℕ) = ns + (b : ℕ) := by
          rw [← val_natAdd ns d a, ← val_natAdd ns d b]
          exact congrArg Fin.val hab
        exact Fin.ext (by omega)
      rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_image hinj]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hlt : ¬ (((Fin.natAdd ns j : Fin (ns + d))) : ℕ) < ns := by
        rw [val_natAdd]; omega
      have hidx : (⟨(((Fin.natAdd ns j : Fin (ns + d))) : ℕ) - ns, by
          have h1 := (Fin.natAdd ns j : Fin (ns + d)).isLt
          omega⟩ : Fin d) = j := by
        apply Fin.ext
        show (((Fin.natAdd ns j : Fin (ns + d))) : ℕ) - ns = (j : ℕ)
        have h1 : ((Fin.natAdd ns j : Fin (ns + d)) : ℕ) = ns + (j : ℕ) := val_natAdd ns d j
        omega
      rw [dif_neg hlt, hidx]
    rw [hst, hhd]
  have hrelu : ∀ (c A : ℝ), 0 ≤ c → c * max A 0 = max (c * A) 0 := by
    intro c A hc
    by_cases hA : 0 ≤ A
    · have h1 : 0 ≤ c * A := mul_nonneg hc hA
      have h2 : max A 0 = A := le_antisymm (max_le le_rfl hA) (le_max_left _ _)
      have h3 : max (c * A) 0 = c * A := le_antisymm (max_le le_rfl h1) (le_max_left _ _)
      rw [h2, h3]
    · have hlt : A ≤ 0 := le_of_lt (not_le.mp hA)
      have h2 : max A 0 = 0 := le_antisymm (max_le hlt le_rfl) (le_max_right _ _)
      have hlt2 : c * A ≤ 0 := by nlinarith
      have h3 : max (c * A) 0 = 0 := le_antisymm (max_le hlt2 le_rfl) (le_max_right _ _)
      rw [h2, h3, mul_zero]
  have hrowS : ∀ (m d' : ℕ) (G : Fin (ns + m) → Fin d' → ℝ) (x : Fin (ns + d') → ℝ)
      (k : Fin ns), (∀ j : Fin d', G (Fin.castAdd m k) j = 0) →
      (∑ c : Fin (ns + d'), (Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d')) =>
        if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else G r ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩) (Fin.castAdd m k) c * x c)
      = x (Fin.castAdd d' k) := by
    intro m d' G x k hG0
    have hpat := pat m d' G x (Fin.castAdd m k)
    rw [dif_pos (show ((Fin.castAdd m k : Fin (ns + m)) : ℕ) < ns from by
      rw [val_castAdd]; exact k.isLt)] at hpat
    have hzero : (∑ j : Fin d', G (Fin.castAdd m k) j * x (Fin.natAdd ns j)) = 0 := by
      rw [Finset.sum_congr rfl (fun j _ => by rw [hG0 j, zero_mul])]
      simp
    rw [hzero, add_zero] at hpat
    exact hpat
  have hrowH : ∀ (m d' : ℕ) (G : Fin (ns + m) → Fin d' → ℝ) (x : Fin (ns + d') → ℝ)
      (j : Fin m),
      (∑ c : Fin (ns + d'), (Matrix.of fun (r : Fin (ns + m)) (c : Fin (ns + d')) =>
        if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else G r ⟨(c : ℕ) - ns, by have hc := c.isLt; omega⟩) (Fin.natAdd ns j) c * x c)
      = ∑ j' : Fin d', G (Fin.natAdd ns j) j' * x (Fin.natAdd ns j') := by
    intro m d' G x j
    have hpat := pat m d' G x (Fin.natAdd ns j)
    rw [dif_neg (show ¬ ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) < ns from by
      rw [val_natAdd]; omega)] at hpat
    rw [zero_add] at hpat
    exact hpat
  have hE : ∀ (d D : ℕ) (N : Net d D) (hns : 0 < ns) (lam : ℝ), 0 < lam →
      ∀ (Iprev : Finset (Finset (Fin d))) (x : Fin (ns + d) → ℝ),
      (∀ k : Fin ns, 0 ≤ x (Fin.castAdd d k)) → 0 < N.rhoAux Iprev →
      0 ≤ x (Fin.castAdd d ⟨0, hns⟩) + N.eval (fun j => (1 / lam) * x (Fin.natAdd ns j)) →
      (Q d D N lam Iprev).eval x = cont.eval (fun k : Fin ns =>
        if k = ⟨0, hns⟩ then x (Fin.castAdd d ⟨0, hns⟩) + N.eval (fun j => (1 / lam) * x (Fin.natAdd ns j))
        else x (Fin.castAdd d k)) := by
    intro d D N
    refine Net.rec (motive := fun (d D : ℕ) (N : Net d D) => ∀ (hns : 0 < ns) (lam : ℝ), 0 < lam →
      ∀ (Iprev : Finset (Finset (Fin d))) (x : Fin (ns + d) → ℝ),
      (∀ k : Fin ns, 0 ≤ x (Fin.castAdd d k)) → 0 < N.rhoAux Iprev →
      0 ≤ x (Fin.castAdd d ⟨0, hns⟩) + N.eval (fun j => (1 / lam) * x (Fin.natAdd ns j)) →
      (Q d D N lam Iprev).eval x = cont.eval (fun k : Fin ns =>
        if k = ⟨0, hns⟩ then x (Fin.castAdd d ⟨0, hns⟩) + N.eval (fun j => (1 / lam) * x (Fin.natAdd ns j))
        else x (Fin.castAdd d k))) ?_ ?_ N
    · intro d W b hns lam hlam Iprev x hx hpos hNv
      have hrow : ∀ k : Fin ns,
          max ((∑ c : Fin (ns + d), (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j)) k c * x c)
              + (if (k : ℕ) = 0 then b 0 else 0)) 0
            = if k = ⟨0, hns⟩ then
                x (Fin.castAdd d ⟨0, hns⟩) + ((∑ j : Fin d, W 0 j * ((1 / lam) * x (Fin.natAdd ns j))) + b 0)
              else x (Fin.castAdd d k) := by
        intro k
        have hT : (∑ j : Fin d, W 0 j * ((1 / lam) * x (Fin.natAdd ns j)))
            = (1 / lam) * ∑ j : Fin d, W 0 j * x (Fin.natAdd ns j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        by_cases hk : k = ⟨0, hns⟩
        · have hk0 : (k : ℕ) = 0 := by rw [hk]
          have hS1 : (∑ j : Fin d, (fun (r : Fin (ns + 0)) (j : Fin d) => if (r : ℕ) = 0 then (1 / lam) * W 0 j else 0) k j * x (Fin.natAdd ns j))
              = (1 / lam) * ∑ j : Fin d, W 0 j * x (Fin.natAdd ns j) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun j _ => by
              show (if (k : ℕ) = 0 then (1 / lam) * W 0 j else 0) * x (Fin.natAdd ns j)
                = (1 / lam) * (W 0 j * x (Fin.natAdd ns j))
              rw [if_pos hk0]; ring)
          have hsum : (∑ c : Fin (ns + d), (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j)) k c * x c)
              = x (Fin.castAdd d k) + (1 / lam) * ∑ j : Fin d, W 0 j * x (Fin.natAdd ns j) := by
            have hpat := pat 0 d (fun (r : Fin (ns + 0)) (j : Fin d) => if (r : ℕ) = 0 then (1 / lam) * W 0 j else 0) x k
            rw [dif_pos k.isLt] at hpat
            rw [hS1] at hpat
            exact hpat
          rw [hsum, if_pos hk0, if_pos hk, hT, hk]
          have h1 : 0 ≤ (x (Fin.castAdd d ⟨0, hns⟩)
              + (1 / lam) * (∑ j : Fin d, W 0 j * x (Fin.natAdd ns j))) + b 0 := by
            have h3 : 0 ≤ x (Fin.castAdd d ⟨0, hns⟩)
                + ((∑ j : Fin d, W 0 j * ((1 / lam) * x (Fin.natAdd ns j))) + b 0) := hNv
            rw [hT] at h3
            linarith [h3]
          rw [le_antisymm (max_le le_rfl h1) (le_max_left _ _)]
          ring
        · have hk0 : ¬ ((k : ℕ) = 0) := by
            intro h
            exact hk (Fin.ext (by rw [h]))
          have hS : (∑ c : Fin (ns + d), (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j)) k c * x c)
              = x (Fin.castAdd d k) :=
            hrowS 0 d (fun (r : Fin (ns + 0)) (j : Fin d) => if (r : ℕ) = 0 then (1 / lam) * W 0 j else 0) x k
              (fun j => by
                show (if (((Fin.castAdd 0 k : Fin (ns + 0))) : ℕ) = 0 then (1 / lam) * W 0 j else 0) = 0
                rw [show ((Fin.castAdd 0 k : Fin (ns + 0)) : ℕ) = (k : ℕ) from val_castAdd 0 ns k]
                exact if_neg hk0)
          rw [hS, if_neg hk0, if_neg hk, add_zero]
          exact le_antisymm (max_le le_rfl (hx k)) (le_max_left _ _)
      show cont.eval (fun k : Fin ns => max ((∑ c : Fin (ns + d),
          (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j)) k c * x c)
            + (if (k : ℕ) = 0 then b 0 else 0)) 0)
        = cont.eval (fun k : Fin ns => if k = ⟨0, hns⟩ then
            x (Fin.castAdd d ⟨0, hns⟩) + ((∑ j : Fin d, W 0 j * ((1 / lam) * x (Fin.natAdd ns j))) + b 0)
          else x (Fin.castAdd d k))
      exact congrArg cont.eval (funext hrow)
    · intro d D m W b rest ih hns lam hlam Iprev x hx hpos hNv
      have hs : 0 < ssnpNorm (admissibleIdx W b) Iprev W := by
        have h1 : 0 ≤ ssnpNorm (admissibleIdx W b) Iprev W := ssnp_nonneg _ Iprev W
        have h2 : 0 ≤ Net.rhoAux rest (admissibleIdx W b) := rhoAux_nonneg m D rest _
        have hp : 0 < ssnpNorm (admissibleIdx W b) Iprev W
            * Net.rhoAux rest (admissibleIdx W b) := hpos
        nlinarith [hp, h1, h2]
      have hpr : 0 < Net.rhoAux rest (admissibleIdx W b) := by
        have h1 : 0 ≤ ssnpNorm (admissibleIdx W b) Iprev W := ssnp_nonneg _ Iprev W
        have h2 : 0 ≤ Net.rhoAux rest (admissibleIdx W b) := rhoAux_nonneg m D rest _
        have hp : 0 < ssnpNorm (admissibleIdx W b) Iprev W
            * Net.rhoAux rest (admissibleIdx W b) := hpos
        nlinarith [hp, h1, h2]
      have hslam : (0 : ℝ) < lam / ssnpNorm (admissibleIdx W b) Iprev W := div_pos hlam hs
      have hsinv : (0 : ℝ) < 1 / ssnpNorm (admissibleIdx W b) Iprev W := div_pos one_pos hs
      have hstart : (Q d (D + 1) (Net.step m W b rest) lam Iprev).eval x
          = (Q m D rest (lam / ssnpNorm (admissibleIdx W b) Iprev W) (admissibleIdx W b)).eval
            (fun (i : Fin (ns + m)) => max ((∑ c : Fin (ns + d),
              (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)) i c * x c)
              + (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i)) i) 0) :=
        rfl
      rw [hstart]
      set Zfun : Fin (ns + m) → ℝ := (fun (i : Fin (ns + m)) => max ((∑ c : Fin (ns + d),
              (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)) i c * x c)
              + (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i)) i) 0)
        with hZdef
      have hzS : ∀ k : Fin ns, Zfun (Fin.castAdd m k) = x (Fin.castAdd d k) := by
        intro k
        show max ((∑ c : Fin (ns + d), (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)) (Fin.castAdd m k) c * x c)
            + (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))
              (Fin.castAdd m k)) 0 = x (Fin.castAdd d k)
        have hlt : ¬ (ns ≤ ((Fin.castAdd m k : Fin (ns + m)) : ℕ)) := by
          rw [val_castAdd m ns k]
          exact not_le.mpr k.isLt
        have hS0 : (∑ c : Fin (ns + d), (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)) (Fin.castAdd m k) c * x c)
            = x (Fin.castAdd d k) :=
          hrowS m d (fun (r : Fin (ns + m)) (j : Fin d) =>
            if h2 : ns ≤ (r : ℕ) then
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) *
                W ⟨(r : ℕ) - ns, by have hr := r.isLt; omega⟩ j
            else 0) x k (fun j => dif_neg hlt)
        have hB0 : (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))
            (Fin.castAdd m k) = 0 := dif_neg hlt
        rw [hS0, hB0, add_zero]
        exact le_antisymm (max_le le_rfl (hx k)) (le_max_left _ _)
      have hzH : ∀ j : Fin m, Zfun (Fin.natAdd ns j)
          = (1 / ssnpNorm (admissibleIdx W b) Iprev W)
            * max ((∑ c : Fin d, W j c * x (Fin.natAdd ns c)) + lam * b j) 0 := by
        intro j
        show max ((∑ c : Fin (ns + d), (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)) (Fin.natAdd ns j) c * x c)
            + (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))
              (Fin.natAdd ns j)) 0
          = (1 / ssnpNorm (admissibleIdx W b) Iprev W)
            * max ((∑ c : Fin d, W j c * x (Fin.natAdd ns c)) + lam * b j) 0
        have hle : ns ≤ ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) := by
          rw [val_natAdd ns m j]
          omega
        have hS0 : (∑ c : Fin (ns + d), (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)) (Fin.natAdd ns j) c * x c)
            = (1 / ssnpNorm (admissibleIdx W b) Iprev W)
              * ∑ c : Fin d, W j c * x (Fin.natAdd ns c) := by
          refine Eq.trans (hrowH m d (fun (r : Fin (ns + m)) (j : Fin d) =>
            if h2 : ns ≤ (r : ℕ) then
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) *
                W ⟨(r : ℕ) - ns, by have hr := r.isLt; omega⟩ j
            else 0) x j) ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j' _ => ?_)
          show (if h2 : ns ≤ ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) then
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) *
                W ⟨((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns, by
                  have hr := (Fin.natAdd ns j : Fin (ns + m)).isLt
                  have h2' := val_natAdd ns m j
                  omega⟩ j' else 0) * x (Fin.natAdd ns j')
            = (1 / ssnpNorm (admissibleIdx W b) Iprev W) * (W j j' * x (Fin.natAdd ns j'))
          rw [dif_pos hle]
          have hidx : (⟨((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns, by
              have hr := (Fin.natAdd ns j : Fin (ns + m)).isLt
              have h2' := val_natAdd ns m j
              omega⟩ : Fin m) = j := by
            apply Fin.ext
            show ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns = (j : ℕ)
            have h2' := val_natAdd ns m j
            omega
          rw [hidx]
          ring
        have hB0 : (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))
            (Fin.natAdd ns j) = (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b j := by
          show (if h2 : ns ≤ ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) then
            (lam / ssnpNorm (admissibleIdx W b) Iprev W) *
              b ⟨((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns, by
                have hr := (Fin.natAdd ns j : Fin (ns + m)).isLt
                have h2' := val_natAdd ns m j
                omega⟩ else 0) = (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b j
          rw [dif_pos hle]
          rw [show (⟨((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns, by
              have hr := (Fin.natAdd ns j : Fin (ns + m)).isLt
              have h2' := val_natAdd ns m j
              omega⟩ : Fin m) = j from by
            apply Fin.ext
            show ((Fin.natAdd ns j : Fin (ns + m)) : ℕ) - ns = (j : ℕ)
            have h2' := val_natAdd ns m j
            omega]
        rw [hS0, hB0,
          hrelu (1 / ssnpNorm (admissibleIdx W b) Iprev W)
            ((∑ c : Fin d, W j c * x (Fin.natAdd ns c)) + lam * b j) (le_of_lt hsinv)]
        congr 1
        rw [mul_add]
        congr 1
        field_simp
      have hzarg : ∀ j : Fin m,
          (1 / (lam / ssnpNorm (admissibleIdx W b) Iprev W)) * Zfun (Fin.natAdd ns j)
            = max ((∑ c : Fin d, W j c * ((1 / lam) * x (Fin.natAdd ns c))) + b j) 0 := by
        intro j
        rw [hzH j]
        rw [show (1 / (lam / ssnpNorm (admissibleIdx W b) Iprev W))
              * ((1 / ssnpNorm (admissibleIdx W b) Iprev W)
                * max ((∑ c : Fin d, W j c * x (Fin.natAdd ns c)) + lam * b j) 0)
            = (1 / lam) * max ((∑ c : Fin d, W j c * x (Fin.natAdd ns c)) + lam * b j) 0 from by
          rw [← mul_assoc]
          congr 1
          field_simp]
        rw [hrelu (1 / lam) ((∑ c : Fin d, W j c * x (Fin.natAdd ns c)) + lam * b j)
          (le_of_lt (div_pos one_pos hlam))]
        congr 1
        rw [mul_add]
        congr 1
        · rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c _ => by ring)
        · field_simp
      have hstepEval : (Net.step m W b rest).eval (fun j : Fin d => (1 / lam) * x (Fin.natAdd ns j))
          = rest.eval (fun j : Fin m =>
              max ((∑ c : Fin d, W j c * ((1 / lam) * x (Fin.natAdd ns c))) + b j) 0) := rfl
      have h2arg : (fun j : Fin m => (1 / (lam / ssnpNorm (admissibleIdx W b) Iprev W))
            * Zfun (Fin.natAdd ns j))
          = (fun j : Fin m => max ((∑ c : Fin d, W j c * ((1 / lam) * x (Fin.natAdd ns c))) + b j) 0) :=
        funext hzarg
      have hNvz : 0 ≤ Zfun (Fin.castAdd m ⟨0, hns⟩)
          + rest.eval (fun j : Fin m => (1 / (lam / ssnpNorm (admissibleIdx W b) Iprev W))
            * Zfun (Fin.natAdd ns j)) := by
        have h1 : Zfun (Fin.castAdd m ⟨0, hns⟩) = x (Fin.castAdd d ⟨0, hns⟩) := hzS ⟨0, hns⟩
        rw [h1, h2arg, ← hstepEval]
        exact hNv
      have hIH := ih hns (lam / ssnpNorm (admissibleIdx W b) Iprev W) hslam (admissibleIdx W b)
        Zfun (fun k => by rw [hzS k]; exact hx k) hpr hNvz
      rw [hIH]
      refine congrArg cont.eval (funext (fun k => ?_))
      by_cases hk : k = ⟨0, hns⟩
      · rw [if_pos hk, if_pos hk, hzS ⟨0, hns⟩, h2arg, hstepEval]
      · rw [if_neg hk, if_neg hk, hzS k]
  have sqrt_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.sqrt a ≤ Real.sqrt b := by
    intro a b ha hab
    have hb : 0 ≤ b := le_trans ha hab
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  have hRgen : ∀ (d D : ℕ) (N : Net d D) (lam : ℝ), 0 < lam →
      ∀ (Iprev : Finset (Finset (Fin d))) (I0 : Finset (Finset (Fin (ns + d)))),
      0 < N.rhoAux Iprev → (∀ J ∈ I0, hidProj d J ∈ Iprev) →
      (Q d D N lam Iprev).rhoAux I0 ≤ Real.sqrt (1 + (N.rhoAux Iprev / lam) ^ 2) * P := by
    intro d D N
    refine Net.rec (motive := fun (d D : ℕ) (N : Net d D) => ∀ (lam : ℝ), 0 < lam →
      ∀ (Iprev : Finset (Finset (Fin d))) (I0 : Finset (Finset (Fin (ns + d)))),
      0 < N.rhoAux Iprev → (∀ J ∈ I0, hidProj d J ∈ Iprev) →
      (Q d D N lam Iprev).rhoAux I0 ≤ Real.sqrt (1 + (N.rhoAux Iprev / lam) ^ 2) * P) ?_ ?_ N
    · intro d W b lam hlam Iprev I0 hpos hhyp
      have hpos1 : (0 : ℝ) < 1 / lam := div_pos one_pos hlam
      have hAdm : admissibleIdx (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j) b
          = admissibleIdx W b := by
        have h := adm_scale W b (1 / lam) 1 (ne_of_gt hpos1) one_ne_zero
        simpa only [one_mul] using h
      have hXle : ssnpNorm (admissibleIdx (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j) b)
            Iprev (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j)
          ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} Iprev W / lam := by
        rw [hAdm]
        refine le_trans (ssnp_scale (admissibleIdx W b) Iprev W (1 / lam) (le_of_lt hpos1)) ?_
        refine le_trans
          (mul_le_mul_of_nonneg_left (ssnp_rows_univ (admissibleIdx W b) Iprev W) (le_of_lt hpos1))
          (le_of_eq ?_)
        ring
      have h4 := (statopia_math_node_1473930285_81eec7d7 ns).2.2.2 d
        (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j) b I0 Iprev hhyp
      have hfac : ssnpNorm (admissibleIdx
            (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j)) (padRB d b)) I0
            (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j))
          ≤ Real.sqrt (1 + (ssnpNorm {(Finset.univ : Finset (Fin 1))} Iprev W / lam) ^ 2) := by
        refine le_trans h4 (sqrt_mono (by positivity) ?_)
        have hXnn : 0 ≤ ssnpNorm (admissibleIdx
              (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j) b)
            Iprev (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j) :=
          ssnp_nonneg _ Iprev _
        have hYnn : 0 ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} Iprev W / lam :=
          div_nonneg (ssnp_nonneg _ Iprev W) (le_of_lt hlam)
        nlinarith [hXle, hXnn, hYnn]
      calc (Q d 0 (Net.base d W b) lam Iprev).rhoAux I0
          = ssnpNorm (admissibleIdx
                (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j))
                (padRB d b)) I0
              (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j))
            * cont.rhoAux (admissibleIdx
                (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / lam) * W i j))
                (padRB d b)) := rfl
        _ ≤ Real.sqrt (1 + (ssnpNorm {(Finset.univ : Finset (Fin 1))} Iprev W / lam) ^ 2) * P :=
            mul_le_mul hfac (hcont _) (rhoAux_nonneg _ _ _ _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 + ((Net.base d W b).rhoAux Iprev / lam) ^ 2) * P := rfl
    · intro d D m W b rest ih lam hlam Iprev I0 hpos hhyp
      have hs : 0 < ssnpNorm (admissibleIdx W b) Iprev W := by
        have h1 : 0 ≤ ssnpNorm (admissibleIdx W b) Iprev W := ssnp_nonneg _ Iprev W
        have h2 : 0 ≤ Net.rhoAux rest (admissibleIdx W b) := rhoAux_nonneg m D rest _
        have hp : 0 < ssnpNorm (admissibleIdx W b) Iprev W
            * Net.rhoAux rest (admissibleIdx W b) := hpos
        nlinarith [hp, h1, h2]
      have hsn : ssnpNorm (admissibleIdx W b) Iprev W ≠ 0 := ne_of_gt hs
      have hpos2 : (0 : ℝ) < lam / ssnpNorm (admissibleIdx W b) Iprev W := div_pos hlam hs
      have hpos1 : (0 : ℝ) < 1 / ssnpNorm (admissibleIdx W b) Iprev W := div_pos one_pos hs
      have hAdm : admissibleIdx (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)
          (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i)
          = admissibleIdx W b :=
        adm_scale W b (1 / ssnpNorm (admissibleIdx W b) Iprev W)
          (lam / ssnpNorm (admissibleIdx W b) Iprev W) (ne_of_gt hpos1) (ne_of_gt hpos2)
      have hX : ssnpNorm (admissibleIdx (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)
            (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i)) Iprev
          (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j) ≤ 1 := by
        rw [hAdm]
        refine le_trans (ssnp_scale (admissibleIdx W b) Iprev W
          (1 / ssnpNorm (admissibleIdx W b) Iprev W) (le_of_lt hpos1)) (le_of_eq ?_)
        field_simp
      have h3 := (statopia_math_node_1473930285_81eec7d7 ns).2.2.1 m d
        (Matrix.of fun (i : Fin m) (j : Fin d) =>
          (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)
        (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i) I0 Iprev hhyp
      have hfac : ssnpNorm (admissibleIdx
            (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j))
            (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))) I0
            (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)) ≤ 1 :=
        le_trans h3 (max_le le_rfl hX)
      have hpr : 0 < Net.rhoAux rest (admissibleIdx W b) := by
        have h1 : 0 ≤ ssnpNorm (admissibleIdx W b) Iprev W := ssnp_nonneg _ Iprev W
        have h2 : 0 ≤ Net.rhoAux rest (admissibleIdx W b) := rhoAux_nonneg m D rest _
        have hp : 0 < ssnpNorm (admissibleIdx W b) Iprev W
            * Net.rhoAux rest (admissibleIdx W b) := hpos
        nlinarith [hp, h1, h2]
      have hhyp' : ∀ J ∈ admissibleIdx
            (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j))
            (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i)),
          hidProj m J ∈ admissibleIdx W b := by
        intro J hJ
        have h1 := (statopia_math_node_1473930285_81eec7d7 ns).1 m d
          (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j)
          (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i) J hJ
        rwa [hAdm] at h1
      have htail := ih (lam / ssnpNorm (admissibleIdx W b) Iprev W) hpos2
        (admissibleIdx W b)
        (admissibleIdx
          (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j))
          (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i)))
        hpr hhyp'
      calc (Q d (D + 1) (Net.step m W b rest) lam Iprev).rhoAux I0
          = ssnpNorm (admissibleIdx
                (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                  (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j))
                (padB m (fun i => (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))) I0
              (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j))
            * (Q m D rest (lam / ssnpNorm (admissibleIdx W b) Iprev W) (admissibleIdx W b)).rhoAux
                (admissibleIdx
                  (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                    (1 / ssnpNorm (admissibleIdx W b) Iprev W) * W i j))
                  (padB m (fun i =>
                    (lam / ssnpNorm (admissibleIdx W b) Iprev W) * b i))) := rfl
        _ ≤ 1 * (Real.sqrt (1 + (Net.rhoAux rest (admissibleIdx W b)
                / (lam / ssnpNorm (admissibleIdx W b) Iprev W)) ^ 2) * P) :=
            mul_le_mul hfac htail
              (rhoAux_nonneg _ _
                (Q m D rest (lam / ssnpNorm (admissibleIdx W b) Iprev W) (admissibleIdx W b)) _)
              zero_le_one
        _ = Real.sqrt (1 + ((Net.step m W b rest).rhoAux Iprev / lam) ^ 2) * P := by
            rw [one_mul]
            have hstep : (Net.step m W b rest).rhoAux Iprev
                = ssnpNorm (admissibleIdx W b) Iprev W
                  * Net.rhoAux rest (admissibleIdx W b) := rfl
            rw [hstep]
            have harith : Net.rhoAux rest (admissibleIdx W b)
                / (lam / ssnpNorm (admissibleIdx W b) Iprev W)
                = (ssnpNorm (admissibleIdx W b) Iprev W
                  * Net.rhoAux rest (admissibleIdx W b)) / lam := by
              have hln : lam ≠ 0 := ne_of_gt hlam
              field_simp
            rw [harith]
  have hR : ∀ (d D : ℕ) (N : Net d D),
      0 < N.rhoAux {(Finset.univ : Finset (Fin d))} →
      ∀ (I0 : Finset (Finset (Fin (ns + d)))),
      (Q d D N 1 {(Finset.univ : Finset (Fin d))}).rhoAux I0
        ≤ Real.sqrt (1 + (N.rhoAux {(Finset.univ : Finset (Fin d))}) ^ 2) * P := by
    intro d D N
    refine Net.rec (motive := fun (d D : ℕ) (N : Net d D) =>
      0 < N.rhoAux {(Finset.univ : Finset (Fin d))} →
      ∀ (I0 : Finset (Finset (Fin (ns + d)))),
      (Q d D N 1 {(Finset.univ : Finset (Fin d))}).rhoAux I0
        ≤ Real.sqrt (1 + (N.rhoAux {(Finset.univ : Finset (Fin d))}) ^ 2) * P) ?_ ?_ N
    · intro d W b hpos I0
      have hpos1 : (0 : ℝ) < 1 / (1 : ℝ) := by norm_num
      have hI0' : ∀ J ∈ I0, hidProj d J ∈ I0.image (hidProj d) := by
        intro J hJ
        exact Finset.mem_image.mpr ⟨J, hJ, rfl⟩
      have hAdm : admissibleIdx (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j) b
          = admissibleIdx W b := by
        have h := adm_scale W b (1 / 1) 1 (ne_of_gt hpos1) one_ne_zero
        simpa only [one_mul] using h
      have hX : ssnpNorm (admissibleIdx
            (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j) b)
            (I0.image (hidProj d))
            (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j)
          ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} W := by
        rw [hAdm]
        refine le_trans (ssnp_scale (admissibleIdx W b) (I0.image (hidProj d)) W (1 / 1)
          (le_of_lt hpos1)) ?_
        calc (1 / 1) * ssnpNorm (admissibleIdx W b) (I0.image (hidProj d)) W
            = ssnpNorm (admissibleIdx W b) (I0.image (hidProj d)) W := by rw [div_one, one_mul]
          _ ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} (I0.image (hidProj d)) W :=
              ssnp_rows_univ (admissibleIdx W b) (I0.image (hidProj d)) W
          _ ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} W :=
              ssnp_cols_univ {(Finset.univ : Finset (Fin 1))} (I0.image (hidProj d)) W
      have h4 := (statopia_math_node_1473930285_81eec7d7 ns).2.2.2 d
        (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j) b I0
        (I0.image (hidProj d)) hI0'
      have hfac : ssnpNorm (admissibleIdx
            (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j)) (padRB d b)) I0
            (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j))
          ≤ Real.sqrt (1 + (ssnpNorm {(Finset.univ : Finset (Fin 1))}
            {(Finset.univ : Finset (Fin d))} W) ^ 2) := by
        refine le_trans h4 (sqrt_mono (by positivity) ?_)
        have hXnn : 0 ≤ ssnpNorm (admissibleIdx
              (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j) b)
            (I0.image (hidProj d))
            (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j) :=
          ssnp_nonneg _ _ _
        have hTnn : 0 ≤ ssnpNorm {(Finset.univ : Finset (Fin 1))}
            {(Finset.univ : Finset (Fin d))} W := ssnp_nonneg _ _ _
        nlinarith [hX, hXnn, hTnn]
      calc (Q d 0 (Net.base d W b) 1 {(Finset.univ : Finset (Fin d))}).rhoAux I0
          = ssnpNorm (admissibleIdx
                (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j))
                (padRB d b)) I0
              (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j))
            * cont.rhoAux (admissibleIdx
                (padRW d (Matrix.of fun (i : Fin 1) (j : Fin d) => (1 / 1) * W i j))
                (padRB d b)) := rfl
        _ ≤ Real.sqrt (1 + (ssnpNorm {(Finset.univ : Finset (Fin 1))}
              {(Finset.univ : Finset (Fin d))} W) ^ 2) * P :=
            mul_le_mul hfac (hcont _) (rhoAux_nonneg _ _ _ _) (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 + ((Net.base d W b).rhoAux {(Finset.univ : Finset (Fin d))}) ^ 2) * P :=
            rfl
    · intro d D m W b rest ih hpos I0
      have hs : 0 < ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W := by
        have h1 : 0 ≤ ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W :=
          ssnp_nonneg _ _ W
        have h2 : 0 ≤ Net.rhoAux rest (admissibleIdx W b) := rhoAux_nonneg m D rest _
        have hp : 0 < ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W
            * Net.rhoAux rest (admissibleIdx W b) := hpos
        nlinarith [hp, h1, h2]
      have hsn : ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W ≠ 0 :=
        ne_of_gt hs
      have hpos1 : (0 : ℝ) < 1 / ssnpNorm (admissibleIdx W b)
          {(Finset.univ : Finset (Fin d))} W := div_pos one_pos hs
      have hpr : 0 < Net.rhoAux rest (admissibleIdx W b) := by
        have h1 : 0 ≤ ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W :=
          ssnp_nonneg _ _ W
        have h2 : 0 ≤ Net.rhoAux rest (admissibleIdx W b) := rhoAux_nonneg m D rest _
        have hp : 0 < ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W
            * Net.rhoAux rest (admissibleIdx W b) := hpos
        nlinarith [hp, h1, h2]
      have hI0' : ∀ J ∈ I0, hidProj d J ∈ I0.image (hidProj d) := by
        intro J hJ
        exact Finset.mem_image.mpr ⟨J, hJ, rfl⟩
      have hAdm : admissibleIdx (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j)
          (fun i => (1 / ssnpNorm (admissibleIdx W b)
            {(Finset.univ : Finset (Fin d))} W) * b i)
          = admissibleIdx W b :=
        adm_scale W b (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W)
          (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W)
          (ne_of_gt hpos1) (ne_of_gt hpos1)
      have hX : ssnpNorm (admissibleIdx (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j)
            (fun i => (1 / ssnpNorm (admissibleIdx W b)
              {(Finset.univ : Finset (Fin d))} W) * b i))
          (I0.image (hidProj d))
          (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j) ≤ 1 := by
        rw [hAdm]
        refine le_trans (ssnp_scale (admissibleIdx W b) (I0.image (hidProj d)) W
          (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W)
          (le_of_lt hpos1)) ?_
        refine le_trans (mul_le_mul_of_nonneg_left
          (ssnp_cols_univ (admissibleIdx W b) (I0.image (hidProj d)) W) (le_of_lt hpos1)) ?_
        refine le_of_eq ?_
        field_simp
      have h3 := (statopia_math_node_1473930285_81eec7d7 ns).2.2.1 m d
        (Matrix.of fun (i : Fin m) (j : Fin d) =>
          (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j)
        (fun i => (1 / ssnpNorm (admissibleIdx W b)
          {(Finset.univ : Finset (Fin d))} W) * b i) I0 (I0.image (hidProj d)) hI0'
      have hfac : ssnpNorm (admissibleIdx
            (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j))
            (padB m (fun i => (1 / ssnpNorm (admissibleIdx W b)
              {(Finset.univ : Finset (Fin d))} W) * b i))) I0
            (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j)) ≤ 1 :=
        le_trans h3 (max_le le_rfl hX)
      have hhyp' : ∀ J ∈ admissibleIdx
            (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
              (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j))
            (padB m (fun i => (1 / ssnpNorm (admissibleIdx W b)
              {(Finset.univ : Finset (Fin d))} W) * b i)),
          hidProj m J ∈ admissibleIdx W b := by
        intro J hJ
        have h1 := (statopia_math_node_1473930285_81eec7d7 ns).1 m d
          (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j)
          (fun i => (1 / ssnpNorm (admissibleIdx W b)
            {(Finset.univ : Finset (Fin d))} W) * b i) J hJ
        rwa [hAdm] at h1
      have htail := hRgen m D rest
        (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) hpos1
        (admissibleIdx W b)
        (admissibleIdx
          (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
            (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j))
          (padB m (fun i => (1 / ssnpNorm (admissibleIdx W b)
            {(Finset.univ : Finset (Fin d))} W) * b i)))
        hpr hhyp'
      calc (Q d (D + 1) (Net.step m W b rest) 1 {(Finset.univ : Finset (Fin d))}).rhoAux I0
          = ssnpNorm (admissibleIdx
                (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                  (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j))
                (padB m (fun i => (1 / ssnpNorm (admissibleIdx W b)
                  {(Finset.univ : Finset (Fin d))} W) * b i))) I0
              (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W) * W i j))
            * (Q m D rest (1 / ssnpNorm (admissibleIdx W b)
                {(Finset.univ : Finset (Fin d))} W) (admissibleIdx W b)).rhoAux
                (admissibleIdx
                  (padH m d (Matrix.of fun (i : Fin m) (j : Fin d) =>
                    (1 / ssnpNorm (admissibleIdx W b)
                      {(Finset.univ : Finset (Fin d))} W) * W i j))
                  (padB m (fun i => (1 / ssnpNorm (admissibleIdx W b)
                    {(Finset.univ : Finset (Fin d))} W) * b i))) := rfl
        _ ≤ 1 * (Real.sqrt (1 + (Net.rhoAux rest (admissibleIdx W b)
                / (1 / ssnpNorm (admissibleIdx W b)
                  {(Finset.univ : Finset (Fin d))} W)) ^ 2) * P) :=
            mul_le_mul hfac htail
              (rhoAux_nonneg _ _
                (Q m D rest (1 / ssnpNorm (admissibleIdx W b)
                  {(Finset.univ : Finset (Fin d))} W) (admissibleIdx W b)) _)
              zero_le_one
        _ = Real.sqrt (1 + ((Net.step m W b rest).rhoAux
              {(Finset.univ : Finset (Fin d))}) ^ 2) * P := by
            rw [one_mul]
            have hstep : (Net.step m W b rest).rhoAux {(Finset.univ : Finset (Fin d))}
                = ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W
                  * Net.rhoAux rest (admissibleIdx W b) := rfl
            rw [hstep]
            have harith : Net.rhoAux rest (admissibleIdx W b)
                / (1 / ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W)
                = ssnpNorm (admissibleIdx W b) {(Finset.univ : Finset (Fin d))} W
                  * Net.rhoAux rest (admissibleIdx W b) := by
              field_simp
            rw [harith]
  refine ⟨E + (D + 1), Q d D N 1 {(Finset.univ : Finset (Fin d))}, rfl,
    hW d D N 1 {(Finset.univ : Finset (Fin d))}, ?_, ?_⟩
  · intro hns y v hy hvy hv
    have hposE : 0 < N.rhoAux {(Finset.univ : Finset (Fin d))} := hrho_pos
    have hEval1 : N.eval (fun j : Fin d => (1 / 1) * y (Fin.natAdd ns j)) = v := by
      simpa only [div_one, one_mul] using hv
    have hNv1 : 0 ≤ y (Fin.castAdd d ⟨0, hns⟩)
        + N.eval (fun j : Fin d => (1 / 1) * y (Fin.natAdd ns j)) := by
      rw [hEval1]
      exact hvy
    have h1 := hE d D N hns 1 one_pos {(Finset.univ : Finset (Fin d))} y hy hposE hNv1
    simp only [div_one, one_mul] at h1
    rw [h1, hv]
  · intro I0
    have hpos : 0 < N.rhoAux {(Finset.univ : Finset (Fin d))} := hrho_pos
    have h := hR d D N hpos I0
    have hr : N.rhoAux {(Finset.univ : Finset (Fin d))} = N.rho := rfl
    have hsq : Real.sqrt (1 + (N.rhoAux {(Finset.univ : Finset (Fin d))}) ^ 2) ^ 2
        = 1 + (N.rhoAux {(Finset.univ : Finset (Fin d))}) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hle1 : Real.sqrt (1 + (N.rhoAux {(Finset.univ : Finset (Fin d))}) ^ 2) ≤ 1 + gam := by
      nlinarith [hsq, Real.sqrt_nonneg (1 + (N.rhoAux {(Finset.univ : Finset (Fin d))}) ^ 2),
        rhoAux_nonneg d D N {(Finset.univ : Finset (Fin d))}, hrho_le, hr]
    exact le_trans h (mul_le_mul_of_nonneg_right hle1 hP)
  /- @proof-region region.target-node.session.1a4e3d579100eefe end -/

end Statlib.Imported

