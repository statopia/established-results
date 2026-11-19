import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_3897af8a9bb44618b9dd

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
theorem statopia_math_node_1934135322_0d71b4a5 : ∀ (d D W : ℕ) (G : ℝ)
    (f : (Fin d → ℝ) → ℝ)
    (hf : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN
      D W d G f),
    f ∈ Paper9d36.SSNN d D W G := by
  /- @proof-region region.target-node.session.839ccba7a9f3e318 begin -/
  intro d D W G f hf
  unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.SSNN at hf
  obtain ⟨N, h0, h1, hIsFNN, hrho, heval⟩ := hf
  have norm_sq : ∀ {n : Type} [Fintype n] (y : n → ℝ),
      ‖(WithLp.toLp (2 : ENNReal) y : EuclideanSpace ℝ n)‖ = Real.sqrt (∑ i, y i ^ 2) := by
    intro n _ y
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
  have opNorm_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      (A : Matrix ι κ ℝ),
      opNormSpectral A
        ≤ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm A := by
    intro ι κ _ _ _ _ A
    refine Real.sSup_le (fun c hc => ?_) (norm_nonneg _)
    obtain ⟨x, hx, rfl⟩ := hc
    calc Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)
        = ‖(WithLp.toLp (2 : ENNReal) (A.mulVec x) : EuclideanSpace ℝ ι)‖ :=
          (norm_sq (A.mulVec x)).symm
      _ = ‖(A.toEuclideanLin).toContinuousLinearMap
            (WithLp.toLp (2 : ENNReal) x : EuclideanSpace ℝ κ)‖ := by
          congr 1
      _ ≤ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm A
            * ‖(WithLp.toLp (2 : ENNReal) x : EuclideanSpace ℝ κ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm A := by
          rw [norm_sq x, hx, Real.sqrt_one, mul_one]
  unfold PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.IsFNN at hIsFNN
  obtain ⟨-, hWbd, -⟩ := hIsFNN
  let tall : (n : ℕ) →
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net (n + 1) →
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net n :=
    fun n N => ⟨fun t => N.dims (t + 1),
      fun t => N.W ⟨(t : ℕ) + 1, by omega⟩,
      fun t => N.b ⟨(t : ℕ) + 1, by omega⟩⟩
  have ssnp_le : ∀ {nc nr : ℕ} (Wm : Matrix (Fin nr) (Fin nc) ℝ)
      (K : Finset (Finset (Fin nr))) (K' : Set (Finset (Fin nr)))
      (J : Finset (Finset (Fin nc))) (J' : Set (Finset (Fin nc))),
      (∀ I, I ∈ K → I ∈ K') → (∀ J0, J0 ∈ J → J0 ∈ J') →
      ssnpNorm K J Wm ≤ sSup {y : ℝ | ∃ I ∈ K', ∃ J'' ∈ J',
        y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          (Wm.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J'' => (j : Fin nc)))} := by
    intro nc nr Wm K K' J J' hK hJ
    refine Real.sSup_le (fun c hc => ?_) (Real.sSup_nonneg (fun y hy => ?_))
    · obtain ⟨I, hI, J'', hJ'', rfl⟩ := hc
      refine le_trans (opNorm_le _) (le_csSup ?_ ⟨I, hK I hI, J'', hJ J'' hJ'', rfl⟩)
      refine ⟨∑ p ∈ (Finset.univ : Finset (Finset (Fin nr))) ×ˢ
          (Finset.univ : Finset (Finset (Fin nc))),
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          (Wm.submatrix (fun i : ↥p.1 => (i : Fin nr)) (fun j : ↥p.2 => (j : Fin nc))), ?_⟩
      rintro y ⟨I₂, hI₂, J₂, hJ₂, rfl⟩
      have hterm := Finset.sum_boole_mul
        ((Finset.univ : Finset (Finset (Fin nr))) ×ˢ (Finset.univ : Finset (Finset (Fin nc))))
        (fun p : Finset (Fin nr) × Finset (Fin nc) =>
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
            (Wm.submatrix (fun i : ↥p.1 => (i : Fin nr)) (fun j : ↥p.2 => (j : Fin nc)))) (I₂, J₂)
      rw [if_pos (Finset.mk_mem_product (Finset.mem_univ I₂) (Finset.mem_univ J₂))] at hterm
      rw [← hterm]
      refine Finset.sum_le_sum (fun p _ => ?_)
      by_cases hp' : (I₂, J₂) = p
      · rw [if_pos hp', one_mul]
      · rw [if_neg hp', zero_mul]
        exact norm_nonneg _
    · obtain ⟨I, hI, J'', hJ'', rfl⟩ := hy
      exact norm_nonneg _
  have adm_sub : ∀ {nc nr : ℕ} (Wm : Matrix (Fin nr) (Fin nc) ℝ) (bb : Fin nr → ℝ),
      ∀ I, I ∈ admissibleIdx Wm bb →
        I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible Wm bb := by
    intro nc nr Wm bb I hI
    simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hI
    simpa only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.admissible,
      Set.mem_setOf_eq] using hI.2
  have hfps_aux : True := trivial
  have fps : ∀ {M : Type} [CommMonoid M] (n : ℕ) (f : Fin (n + 1) → M),
      ∏ t : Fin (n + 1), f t = f 0 * ∏ t : Fin n, f (Fin.succ t) := by
    intro M _ n f
    rw [Fin.prod_univ_succ]
  have hIrows_tall : ∀ (n : ℕ) (N : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net (n + 1)) (s : ℕ) (hs : s ≤ n),
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows (tall n N) s hs
        = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (s + 1) (by omega) := by
    intro n N s hs
    simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows]
    split_ifs with h h'
    · rfl
    · omega
    · omega
    · simp only [tall]
  have hIcols_tall : ∀ (n : ℕ) (N : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net (n + 1)) (s : ℕ) (hs : s + 1 ≤ n),
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols (tall n N) (s + 1) hs
        = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (s + 2) (by omega) := by
    intro n N s hs
    simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols]
    simp only [tall]
  have hAt : ∀ (n : ℕ) (N : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net (n + 1)) (t : Fin n),
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt (tall n N) (Fin.succ t)
        = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ (Fin.succ t)) := by
    intro n N t
    have hr : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows (tall n N) (↑(Fin.succ t)) (by omega)
        = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (↑(Fin.succ (Fin.succ t))) (by omega) :=
      hIrows_tall n N ↑(Fin.succ t) (by omega)
    have hc : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols (tall n N) (↑(Fin.succ t)) (by omega)
        = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (↑(Fin.succ (Fin.succ t))) (by omega) :=
      hIcols_tall n N ↑t (by omega)
    have hm : (tall n N).W (Fin.succ t) = N.W (Fin.succ (Fin.succ t)) := by
      simp only [tall]
      congr 1
    simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt]
    simp only [hr, hc, hm]
    rfl
  have peel : ∀ (nn : ℕ) (N : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net (nn + 1))
      (j : ℕ) (hj : j + 1 ≤ nn + 1 + 1) (x : Fin (N.dims 0) → ℝ),
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux N (j + 1) hj x =
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux (tall nn N) j (by omega)
          (fun i => max (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap
            (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩) x i) 0) := by
    intro nn N j
    induction j with
    | zero =>
      intro hj x
      simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux]
      rw [if_neg (by omega)]
    | succ j ih =>
      intro hj x
      simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux] at ih ⊢
      by_cases hc : j + 1 = nn + 1
      · rw [if_pos (by omega : (j + 1) + 1 = (nn + 1) + 1), if_pos hc]
        funext i
        rw [ih (by omega) x]
      · rw [if_neg (by omega : ¬ ((j + 1) + 1 = (nn + 1) + 1)), if_neg hc]
        funext i
        rw [ih (by omega) x]
  have opNorm_equiv : ∀ {ι ι' κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
      (e₁ : ι' ≃ ι) (e₂ : κ' ≃ κ) (A : Matrix ι κ ℝ),
      opNormSpectral (A.submatrix e₁ e₂) = opNormSpectral A := by
    intro ι ι' κ κ' _ _ _ _ e₁ e₂ A
    have hset : {c : ℝ | ∃ x : κ' → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A (e₁ i) (e₂ j) * x j) ^ 2)} =
        {c : ℝ | ∃ y : κ → ℝ, (∑ j, y j ^ 2) = 1 ∧
          c = Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2)} := by
      ext c
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨fun j => x (e₂.symm j), ?_, ?_⟩
        · rw [← hx, ← Equiv.sum_comp e₂.symm (fun j => x j ^ 2)]
        · congr 1
          rw [← Equiv.sum_comp e₁ (fun i : ι => (∑ j : κ, A i j * x (e₂.symm j)) ^ 2)]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          congr 1
          rw [← Equiv.sum_comp e₂ (fun j : κ => A (e₁ i) j * x (e₂.symm j))]
          simp
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun j => y (e₂ j), ?_, ?_⟩
        · rw [← hy, ← Equiv.sum_comp e₂ (fun j => y j ^ 2)]
        · congr 1
          rw [← Equiv.sum_comp e₁ (fun i : ι => (∑ j : κ, A i j * y j) ^ 2)]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          congr 1
          rw [← Equiv.sum_comp e₂ (fun j : κ => A (e₁ i) j * y j)]
    simp only [opNormSpectral, Matrix.submatrix_apply]
    rw [hset]
  subst h0
  have ssnpAt_nonneg : ∀ (n : ℕ) (N : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net n) (t : Fin (n + 1)),
      0 ≤ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N t := by
    intro n N t
    refine Real.sSup_nonneg (fun y hy => ?_)
    obtain ⟨I, hI, J, hJ, rfl⟩ := hy
    exact norm_nonneg _
  have bddAbove_pair : ∀ {nc nr : ℕ} (Wm : Matrix (Fin nr) (Fin nc) ℝ)
      (K' : Set (Finset (Fin nr))) (J' : Set (Finset (Fin nc))),
      BddAbove {y : ℝ | ∃ I ∈ K', ∃ J'' ∈ J',
        y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          (Wm.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J'' => (j : Fin nc)))} := by
    intro nc nr Wm K' J'
    refine ⟨∑ p ∈ (Finset.univ : Finset (Finset (Fin nr))) ×ˢ
        (Finset.univ : Finset (Finset (Fin nc))),
      PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
        (Wm.submatrix (fun i : ↥p.1 => (i : Fin nr)) (fun j : ↥p.2 => (j : Fin nc))), ?_⟩
    rintro y ⟨I₂, hI₂, J₂, hJ₂, rfl⟩
    have hterm := Finset.sum_boole_mul
      ((Finset.univ : Finset (Finset (Fin nr))) ×ˢ (Finset.univ : Finset (Finset (Fin nc))))
      (fun p : Finset (Fin nr) × Finset (Fin nc) =>
        PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          (Wm.submatrix (fun i : ↥p.1 => (i : Fin nr)) (fun j : ↥p.2 => (j : Fin nc)))) (I₂, J₂)
    rw [if_pos (Finset.mk_mem_product (Finset.mem_univ I₂) (Finset.mem_univ J₂))] at hterm
    rw [← hterm]
    refine Finset.sum_le_sum (fun p _ => ?_)
    by_cases hp' : (I₂, J₂) = p
    · rw [if_pos hp', one_mul]
    · rw [if_neg hp', zero_mul]
      exact norm_nonneg _
  have key : ∀ (n : ℕ) (N : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Net n)
      (h1 : N.dims (n + 1) = 1) (Wd : ℕ), (∀ t ≤ n + 1, N.dims t ≤ Wd) →
      ∃ M : Net (N.dims 0) n,
        M.width ≤ Wd ∧
          (∀ x : Fin (N.dims 0) → ℝ,
            M.eval x = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar N h1 x) ∧
          (∀ (I0 : Finset (Finset (Fin (N.dims 0)))) (J0 : Set (Finset (Fin (N.dims 0)))),
            (∀ J, J ∈ I0 → J ∈ J0) →
            Net.rhoAux M I0 ≤
              sSup {y : ℝ | ∃ I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (0 : ℕ) (by omega),
                ∃ J ∈ J0,
                y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
                  ((N.W ⟨0, Nat.succ_pos n⟩).submatrix
                    (fun i : ↥I => (i : Fin (N.dims (0 + 1))))
                    (fun j : ↥J => (j : Fin (N.dims 0))))} *
              ∏ t : Fin n, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t)) := by
    intro n
    induction n with
    | zero =>
      intro N h1 Wd hWbd
      refine ⟨Net.base (N.dims 0) ((N.W ⟨0, Nat.succ_pos 0⟩).submatrix (Fin.cast h1.symm) id)
        (fun i => N.b ⟨0, Nat.succ_pos 0⟩ (Fin.cast h1.symm i)), ?_, ?_, ?_⟩
      · show max (N.dims 0) 1 ≤ Wd
        refine max_le (hWbd 0 (by omega)) ?_
        have h2 : N.dims (0 + 1) ≤ Wd := hWbd (0 + 1) (by omega)
        omega
      · intro x
        have hpos : 0 < N.dims (0 + 1) := by omega
        have hcast : (Fin.cast h1.symm (0 : Fin 1) : Fin (N.dims (0 + 1))) = ⟨0, hpos⟩ :=
          Fin.ext rfl
        simp [Net.eval, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar,
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalAux,
          PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap,
          Matrix.submatrix_apply, Matrix.mulVec, dotProduct, hcast]
      · intro I0 J0 hJ0
        show ssnpNorm {(Finset.univ : Finset (Fin 1))} I0
            ((N.W ⟨0, Nat.succ_pos 0⟩).submatrix (Fin.cast h1.symm) id) ≤
          sSup {y : ℝ | ∃ I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (0 : ℕ) (by omega),
            ∃ J ∈ J0,
            y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
              ((N.W ⟨0, Nat.succ_pos 0⟩).submatrix
                (fun i : ↥I => (i : Fin (N.dims (0 + 1))))
                (fun j : ↥J => (j : Fin (N.dims 0))))} *
          ∏ t : Fin 0, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t)
        have h0p : (∏ t : Fin 0,
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t)) = 1 := by
          simp
        rw [h0p, mul_one]
        refine Real.sSup_le (fun c hc => ?_) (Real.sSup_nonneg (fun y hy => ?_))
        · obtain ⟨I, hI, J, hJ, rfl⟩ := hc
          simp only [Finset.mem_singleton] at hI
          subst hI
          have huniv : (Finset.univ : Finset (Fin (N.dims (0 + 1)))) ∈
              PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (0 : ℕ) (by omega) := by
            simp [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows]
          let e : ↥(Finset.univ : Finset (Fin 1)) ≃
              ↥(Finset.univ : Finset (Fin (N.dims (0 + 1)))) :=
            { toFun := fun i => ⟨Fin.cast h1.symm (i : Fin 1), Finset.mem_univ _⟩
              invFun := fun j => ⟨Fin.cast h1 (j : Fin (N.dims (0 + 1))), Finset.mem_univ _⟩
              left_inv := fun i => rfl
              right_inv := fun j => rfl }
          have hconv : opNormSpectral
                (((N.W ⟨0, Nat.succ_pos 0⟩).submatrix (Fin.cast h1.symm) id).submatrix
                  (fun i : ↥(Finset.univ : Finset (Fin 1)) => (i : Fin 1))
                  (fun j : ↥J => (j : Fin (N.dims 0))))
              = opNormSpectral ((N.W ⟨0, Nat.succ_pos 0⟩).submatrix
                  (fun i : ↥(Finset.univ : Finset (Fin (N.dims (0 + 1)))) => (i : Fin (N.dims (0 + 1))))
                  (fun j : ↥J => (j : Fin (N.dims 0)))) := by
            rw [← opNorm_equiv (e₁ := e) (e₂ := Equiv.refl ↥J)
              (A := (N.W ⟨0, Nat.succ_pos 0⟩).submatrix
                (fun i : ↥(Finset.univ : Finset (Fin (N.dims (0 + 1)))) => (i : Fin (N.dims (0 + 1))))
                (fun j : ↥J => (j : Fin (N.dims 0))))]
            congr 1
          refine le_trans (le_of_eq hconv) (le_trans (opNorm_le _) (le_csSup ?_ ?_))
          · exact bddAbove_pair (N.W ⟨0, Nat.succ_pos 0⟩) _ J0
          · exact ⟨Finset.univ, huniv, J, hJ0 J hJ, rfl⟩
        · obtain ⟨I, hI, J, hJ, rfl⟩ := hy
          exact norm_nonneg _
    | succ n ih =>
      intro N h1 Wd hWbd
      obtain ⟨M', hM'w, hM'e, hM'r⟩ := ih (tall n N) h1 Wd (fun t ht => hWbd (t + 1) (by omega))
      refine ⟨Net.step (N.dims 1) (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩) M', ?_, ?_, ?_⟩
      · show max (N.dims 0) M'.width ≤ Wd
        exact max_le (hWbd 0 (by omega)) hM'w
      · intro x
        show M'.eval (fun k => max ((∑ j, (N.W ⟨0, by omega⟩) k j * x j) + (N.b ⟨0, by omega⟩) k) 0)
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar N h1 x
        rw [hM'e]
        simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.evalScalar]
        rw [peel n N (n + 1) (by omega) x]
        simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.layerMap,
          Matrix.mulVec, dotProduct]
      · intro I0 J0 hJ0
        have opNormSpectral_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
            0 ≤ opNormSpectral A := by
          intro ι κ _ _ A
          refine Real.sSup_nonneg (fun z hz => ?_)
          obtain ⟨x, _, rfl⟩ := hz
          exact Real.sqrt_nonneg _
        have rhoAux_nonneg : ∀ {d D : ℕ} (M : Net d D) (I0 : Finset (Finset (Fin d))),
            0 ≤ Net.rhoAux M I0 := by
          intro d D M
          induction M with
          | base d W b =>
            intro I0
            refine Real.sSup_nonneg (fun y hy => ?_)
            obtain ⟨I, hI, J, hJ, rfl⟩ := hy
            exact opNormSpectral_nonneg _
          | step m W b rest ih =>
            intro I0
            show 0 ≤ ssnpNorm (admissibleIdx W b) I0 W * Net.rhoAux rest (admissibleIdx W b)
            exact mul_nonneg (Real.sSup_nonneg (fun y hy => by
              obtain ⟨I, hI, J, hJ, rfl⟩ := hy
              exact opNormSpectral_nonneg _)) (ih (admissibleIdx W b))
        have hK : ∀ I : Finset (Fin (N.dims 1)),
            I ∈ admissibleIdx (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩) →
            I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (0 : ℕ) (by omega) := by
          intro I hI
          have hadm := adm_sub (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩) I hI
          simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows]
          split_ifs <;> first | exact hadm | (exfalso; assumption)
        have hSsub : ∀ J : Finset (Fin (N.dims 1)),
            J ∈ admissibleIdx (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩) →
            J ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (1 : ℕ) (by omega) := by
          intro J hJ
          simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols]
          exact adm_sub (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩) J hJ
        have hf1 : ssnpNorm (admissibleIdx (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩)) I0
            (N.W ⟨0, by omega⟩) ≤
            sSup {y : ℝ | ∃ I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (0 : ℕ) (by omega),
              ∃ J ∈ J0,
              y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
                ((N.W ⟨0, Nat.succ_pos (n + 1)⟩).submatrix
                  (fun i : ↥I => (i : Fin (N.dims (0 + 1))))
                  (fun j : ↥J => (j : Fin (N.dims 0))))} :=
          ssnp_le (N.W ⟨0, by omega⟩)
            (admissibleIdx (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩)) _ I0 J0 hK hJ0
        have htail := hM'r (admissibleIdx (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩))
          (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (1 : ℕ) (by omega)) hSsub
        have hAtail : sSup {y : ℝ | ∃ I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows (tall n N) (0 : ℕ) (by omega),
            ∃ J ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (1 : ℕ) (by omega),
            y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
              (((tall n N).W ⟨0, Nat.succ_pos n⟩).submatrix
                (fun i : ↥I => (i : Fin ((tall n N).dims (0 + 1))))
                (fun j : ↥J => (j : Fin ((tall n N).dims 0))))} =
            PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨1, by omega⟩ := by
          rw [hIrows_tall n N 0 (by omega)]
          rw [show (tall n N).W ⟨0, Nat.succ_pos n⟩ = N.W ⟨1, by omega⟩ from by
            simp only [tall]]
          simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt]
          refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
          · rintro x ⟨I, hI, J, hJ, rfl⟩
            exact ⟨_, ⟨I, hI, J, hJ, rfl⟩, le_rfl⟩
          · rintro y ⟨I, hI, J, hJ, rfl⟩
            exact ⟨_, ⟨I, hI, J, hJ, rfl⟩, le_rfl⟩
        have hprod : (∏ t : Fin n, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt (tall n N) (Fin.succ t))
            = ∏ t : Fin n, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ (Fin.succ t)) :=
          Finset.prod_congr rfl (fun t _ => hAt n N t)
        have hsucc0 : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ (0 : Fin (n + 1)))
            = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨1, by omega⟩ := by
          congr 1
        simp only [Net.rhoAux]
        rw [fps n (fun t => PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t))]
        rw [hsucc0]
        refine le_trans (mul_le_mul hf1 htail
          (rhoAux_nonneg M' (admissibleIdx (N.W ⟨0, by omega⟩) (N.b ⟨0, by omega⟩)))
          (Real.sSup_nonneg (fun y hy => ?_))) ?_
        · obtain ⟨I, hI, J, hJ, rfl⟩ := hy
          exact norm_nonneg _
        · rw [hAtail, hprod]
  obtain ⟨M, hMw, hMe, hMr⟩ := key D N h1 W hWbd
  have hMf : M.eval = f := by
    funext x
    rw [hMe, heval]
  have hMrho : M.rho ≤ G := by
    have hJ0 : ∀ J, J ∈ ({(Finset.univ : Finset (Fin (N.dims 0)))} : Finset (Finset (Fin (N.dims 0)))) →
        J ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (0 : ℕ) (by omega) := by
      intro J hJ
      simp only [Finset.mem_singleton] at hJ
      subst hJ
      simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols]
      simp
    have hinst := hMr {(Finset.univ : Finset (Fin (N.dims 0)))}
      (PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (0 : ℕ) (by omega)) hJ0
    have hsplit : PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N
        = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨0, Nat.succ_pos D⟩ *
          ∏ t : Fin D, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t) := by
      rw [show PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N
          = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (0 : Fin (D + 1)) *
            ∏ t : Fin D, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t) from ?_]
      · congr 1
      · simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho]
        exact fps D (fun t => PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N t)
    have hfirst : sSup {y : ℝ | ∃ I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (0 : ℕ) (by omega),
        ∃ J ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (0 : ℕ) (by omega),
        y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          ((N.W ⟨0, Nat.succ_pos D⟩).submatrix
            (fun i : ↥I => (i : Fin (N.dims (0 + 1))))
            (fun j : ↥J => (j : Fin (N.dims 0))))}
        = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨0, Nat.succ_pos D⟩ := by
      simp only [PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt]
      refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
      · rintro x ⟨I, hI, J, hJ, rfl⟩
        exact ⟨PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          ((N.W ⟨0, Nat.succ_pos D⟩).submatrix (fun i : ↥I => (i : Fin (N.dims (0 + 1))))
            (fun j : ↥J => (j : Fin (N.dims 0)))), ⟨I, hI, J, hJ, rfl⟩, le_rfl⟩
      · rintro y ⟨I, hI, J, hJ, rfl⟩
        exact ⟨PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
          ((N.W ⟨0, Nat.succ_pos D⟩).submatrix (fun i : ↥I => (i : Fin (N.dims (0 + 1))))
            (fun j : ↥J => (j : Fin (N.dims 0)))), ⟨I, hI, J, hJ, rfl⟩, le_rfl⟩
    have hmain : M.rho ≤ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N := by
      calc M.rho
          ≤ sSup {y : ℝ | ∃ I ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Irows N (0 : ℕ) (by omega),
              ∃ J ∈ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.Icols N (0 : ℕ) (by omega),
              y = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.matOpNorm
                ((N.W ⟨0, Nat.succ_pos D⟩).submatrix
                  (fun i : ↥I => (i : Fin (N.dims (0 + 1))))
                  (fun j : ↥J => (j : Fin (N.dims 0))))} *
            ∏ t : Fin D, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t) := hinst
        _ = PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N ⟨0, Nat.succ_pos D⟩ *
            ∏ t : Fin D, PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.ssnpAt N (Fin.succ t) := by rw [hfirst]
        _ ≤ PaperProofTasks.job_paper_d74d92e956af485fba4679cc0a460516.Statlib.Imported.ReLUNet.rho N := le_of_eq hsplit.symm
    exact le_trans hmain hrho
  exact ⟨⟨M, hMw, hMf⟩, M, hMw, hMf, hMrho⟩
  /- @proof-region region.target-node.session.839ccba7a9f3e318 end -/

end Statlib.Imported

