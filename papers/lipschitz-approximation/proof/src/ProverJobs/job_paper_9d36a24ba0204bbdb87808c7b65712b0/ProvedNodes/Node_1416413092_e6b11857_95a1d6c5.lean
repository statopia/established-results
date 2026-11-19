import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1473930285_81eec7d7_94e9f955
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2924043733_caabb2e6_1fbdbea8
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3151547171_294579a2_26aeeae0
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3492451661_41f598e4_92fa4217
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3577097875_7c235d89_33cc3dbf
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_378375295_79099a67_184c5576
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3957089184_849d6482_4960e3f3
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_510363450_e312b24d_e4c2ecf2
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_534568513_b4ddae02_f2f6ef13
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_536651873_64565cb9_a7674424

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
theorem statopia_math_node_1416413092_e6b11857 : ∀ (d D Es W : ℕ) (N : Net d D) (As : Net (d + 1) Es) (gamma P : ℝ)
    (hgamma : 0 ≤ gamma) (hrho : N.rho ≤ gamma) (hwidthN : N.width ≤ W)
    (hwidthAs : As.width ≤ (d + 1) + W) (hP : 0 ≤ P)
    (hAsRho : ∀ I0 : Finset (Finset (Fin (d + 1))), As.rhoAux I0 ≤ P),
    ∃ A : Net (d + 1) (Es + (D + 1)),
      A.width ≤ (d + 1) + W ∧
      (∀ I0 : Finset (Finset (Fin (d + 1))), A.rhoAux I0 ≤ (1 + gamma) * P) ∧
      (∀ (x : Fin d → ℝ) (S : ℝ) (y : Fin (d + 1) → ℝ),
        y 0 = S →
        (∀ j : Fin d, y ⟨(j : ℕ) + 1, by omega⟩ = x j) →
        (∀ j : Fin d, 0 ≤ x j) →
        0 ≤ S →
        0 ≤ S + N.eval x →
        A.eval y = As.eval (fun r : Fin (d + 1) =>
          if h : (r : ℕ) = 0 then S + N.eval x
          else x ⟨(r : ℕ) - 1, by omega⟩)) := by
  /- @proof-region region.target-node.session.ebf2a1e50d41fb4a begin -/
  intro d D Es W N As γ P hgamma hrho hwidth hAsWidth hP hAsRho
  have opN_nonneg : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    unfold opNormSpectral
    apply Real.sSup_nonneg
    intro c hc
    obtain ⟨x, -, rfl⟩ := hc
    exact Real.sqrt_nonneg _
  have ssnp_nonneg : ∀ (ncols nrows : ℕ) (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      0 ≤ ssnpNorm Irows Jcols W := by
    intro ncols nrows Irows Jcols W
    unfold ssnpNorm
    apply Real.sSup_nonneg
    intro c hc
    obtain ⟨I, -, J, -, rfl⟩ := hc
    exact opN_nonneg _ _ _
  have rhoAux_nonneg : ∀ {dd DD : ℕ} (M : Net dd DD) (I0 : Finset (Finset (Fin dd))),
      0 ≤ M.rhoAux I0 := by
    intro dd DD M
    induction M with
    | base d W b =>
        intro I0
        exact ssnp_nonneg d 1 {(Finset.univ : Finset (Fin 1))} I0 W
    | step m W b rest ih =>
        intro I0
        exact mul_nonneg (ssnp_nonneg _ m (admissibleIdx W b) I0 W) (ih (admissibleIdx W b))
  have sub_le : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (I J : Finset (Fin n)),
      opNormSpectral (M.submatrix (fun i : ↥I => (i : Fin n)) (fun j : ↥J => (j : Fin n)))
        ≤ opNormSpectral M := by
    intro n M I J
    have hBdd : BddAbove {c : ℝ | ∃ x : Fin n → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, M i j * x j) ^ 2)} := by
      refine ⟨Real.sqrt (∑ i, ∑ j, M i j ^ 2), ?_⟩
      rintro c ⟨x, hx, rfl⟩
      apply Real.sqrt_le_sqrt
      calc ∑ i, (∑ j, M i j * x j) ^ 2
          ≤ ∑ i, (∑ j, M i j ^ 2) * (∑ j, x j ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) (fun j => x j)
        _ = ∑ i, ∑ j, M i j ^ 2 := by rw [hx]; simp
    unfold opNormSpectral
    apply Real.sSup_le
    · rintro c ⟨x, hx, rfl⟩
      set xt : Fin n → ℝ := fun k => if hk : k ∈ J then x ⟨k, hk⟩ else 0 with hxtdef
      have hxt : (∑ k, xt k ^ 2) = 1 := by
        have e1 : (∑ k : Fin n, xt k ^ 2) = ∑ k ∈ J, xt k ^ 2 :=
          (Finset.sum_subset (Finset.subset_univ J) (by
            intro k _ hk
            simp [hxtdef, hk])).symm
        have key : (∑ k : Fin n, xt k ^ 2) = ∑ j : ↥J, x j ^ 2 := by
          rw [e1, ← Finset.sum_attach]
          apply Finset.sum_congr rfl
          intro j _
          simp only [hxtdef]
          split_ifs with h
          · rw [show (⟨↑j, h⟩ : ↥J) = j from Subtype.ext rfl]
          · exact absurd j.2 h
        rw [key, hx]
      have hle : (∑ i : ↥I, (∑ j : ↥J, M (i : Fin n) (j : Fin n) * x j) ^ 2)
          ≤ ∑ i : Fin n, (∑ k : Fin n, M i k * xt k) ^ 2 := by
        have hrow : ∀ i : Fin n, (∑ j : ↥J, M i (j : Fin n) * x j)
            = ∑ k : Fin n, M i k * xt k := by
          intro i
          have f1 : (∑ k : Fin n, M i k * xt k) = ∑ k ∈ J, M i k * xt k :=
            (Finset.sum_subset (Finset.subset_univ J) (by
              intro k _ hk
              simp [hxtdef, hk])).symm
          calc ∑ j : ↥J, M i (j : Fin n) * x j
              = ∑ j : ↥J, M i (j : Fin n) * xt (j : Fin n) := by
                apply Finset.sum_congr rfl
                intro j _
                simp only [hxtdef]
                split_ifs with h
                · rw [show (⟨↑j, h⟩ : ↥J) = j from Subtype.ext rfl]
                · exact absurd j.2 h
            _ = ∑ k ∈ J, M i k * xt k := Finset.sum_attach J (fun k => M i k * xt k)
            _ = ∑ k : Fin n, M i k * xt k := f1.symm
        calc (∑ i : ↥I, (∑ j : ↥J, M (i : Fin n) (j : Fin n) * x j) ^ 2)
            = ∑ i : ↥I, (∑ k : Fin n, M (i : Fin n) k * xt k) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hrow (i : Fin n)]
          _ = ∑ i ∈ I, (∑ k : Fin n, M i k * xt k) ^ 2 :=
              Finset.sum_attach I (fun i => (∑ k : Fin n, M i k * xt k) ^ 2)
          _ ≤ ∑ i : Fin n, (∑ k : Fin n, M i k * xt k) ^ 2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
              intro i _ _
              exact sq_nonneg _
      have hmem : Real.sqrt (∑ i : Fin n, (∑ k : Fin n, M i k * xt k) ^ 2) ∈
          {c : ℝ | ∃ x : Fin n → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, M i j * x j) ^ 2)} :=
        ⟨xt, hxt, rfl⟩
      exact le_trans (Real.sqrt_le_sqrt hle) (le_csSup hBdd hmem)
    · exact opN_nonneg _ _ M
  have ssnp_scale : ∀ (ncols nrows : ℕ) (W : Matrix (Fin nrows) (Fin ncols) ℝ) (c : ℝ),
      0 ≤ c → ∀ (Irows : Finset (Finset (Fin nrows))) (Jcols : Finset (Finset (Fin ncols))),
      ssnpNorm Irows Jcols (Matrix.of fun r s => c * W r s) = c * ssnpNorm Irows Jcols W := by
    intro ncols nrows W c hc Irows Jcols
    exact (statopia_math_node_536651873_64565cb9 nrows ncols W c hc).2 Irows Jcols
  have adm_scale : ∀ (nrows ncols : ℕ) (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) (c : ℝ), 0 < c →
      admissibleIdx (Matrix.of fun r s => c * W r s) (fun r => c * b r) = admissibleIdx W b := by
    intro nrows ncols W b c hc
    exact statopia_math_node_510363450_e312b24d nrows ncols W b c hc
  have ssnp_scale_adm : ∀ (ncols nrows : ℕ) (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) (c : ℝ), 0 < c →
      ∀ (Jcols : Finset (Finset (Fin ncols))),
      ssnpNorm (admissibleIdx (Matrix.of fun r s => c * W r s) (fun r => c * b r))
        Jcols (Matrix.of fun r s => c * W r s)
        = c * ssnpNorm (admissibleIdx W b) Jcols W := by
    intro ncols nrows W b c hc Jcols
    rw [adm_scale nrows ncols W b c hc,
      ssnp_scale ncols nrows W c (le_of_lt hc) (admissibleIdx W b) Jcols]
  have reindex_hidden : ∀ (ns m' : ℕ) (G : Fin (ns + m') → ℝ),
      ((Finset.univ : Finset (Fin (ns + m'))).filter (fun (c : Fin (ns + m')) => ns ≤ (c : ℕ))).sum G
        = ∑ k : Fin m', G ⟨ns + (k : ℕ), by omega⟩ := by
    intro ns m' G
    refine Finset.sum_bij (fun c hc => ⟨(c : ℕ) - ns, by
        have h2 : ns ≤ (c : ℕ) := (Finset.mem_filter.mp hc).2
        have hlt := c.isLt
        omega⟩) ?_ ?_ ?_ ?_
    · intro c hc; exact Finset.mem_univ _
    · intro c1 h1 c2 h2 heq
      apply Fin.ext
      have h1' : ns ≤ (c1 : ℕ) := (Finset.mem_filter.mp h1).2
      have h2' : ns ≤ (c2 : ℕ) := (Finset.mem_filter.mp h2).2
      have e : ((c1 : ℕ) - ns) = ((c2 : ℕ) - ns) := by
        simpa using congrArg (fun x : Fin m' => (x : ℕ)) heq
      show (c1 : ℕ) = (c2 : ℕ)
      omega
    · intro k _
      refine ⟨⟨ns + (k : ℕ), by have := k.isLt; omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show ns ≤ ns + (k : ℕ); omega⟩
      · apply Fin.ext
        show (ns + (k : ℕ)) - ns = (k : ℕ)
        omega
    · intro c hc
      dsimp only
      congr 1
      apply Fin.ext
      show (c : ℕ) = ns + ((c : ℕ) - ns)
      have h2 : ns ≤ (c : ℕ) := (Finset.mem_filter.mp hc).2
      omega


  let idM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun r s => if r = s then (1 : ℝ) else 0
  have idPadB : ∀ (n : ℕ) (X : Net (d + 1) Es),
      { P : Net (d + 1) (Es + n) //
        (∀ (w : Fin (d + 1) → ℝ), (∀ i, 0 ≤ w i) → P.eval w = X.eval w) ∧
        (∀ (I : Finset (Finset (Fin (d + 1)))),
          P.rhoAux I ≤ max (X.rhoAux I) (X.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset)) ∧
        (P.width ≤ max (d + 1) X.width) } := by
    intro n
    induction n with
    | zero =>
        intro X
        exact ⟨X, ⟨fun w _ => rfl, fun I => le_max_left _ _, le_max_right _ _⟩⟩
    | succ k ih =>
        intro X
        obtain ⟨Pk, hPeval, hPrho, hPwidth⟩ := ih X
        refine ⟨Net.step (d + 1) idM (fun _ => (0 : ℝ)) Pk, ⟨?_, ?_, ?_⟩⟩
        · intro w hw
          show Pk.eval (fun j => max ((∑ i, idM j i * w i) + (0 : ℝ)) 0) = X.eval w
          have hw' : (fun j => max ((∑ i, idM j i * w i) + (0 : ℝ)) 0) = w := by
            funext j
            have hsum : (∑ i, idM j i * w i) = w j := by
              simp only [idM]
              rw [Finset.sum_boole_mul]
              simp
            rw [hsum, add_zero, max_eq_left (hw j)]
          rw [hw']
          exact hPeval w hw
        · intro I
          show ssnpNorm (admissibleIdx idM (fun _ => (0 : ℝ))) I idM
              * Pk.rhoAux (admissibleIdx idM (fun _ => (0 : ℝ)))
              ≤ max (X.rhoAux I) (X.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset)
          have hadm : admissibleIdx idM (fun _ => (0 : ℝ))
              = (Finset.univ : Finset (Fin (d + 1))).powerset :=
            (statopia_math_node_3577097875_7c235d89 (d + 1) (fun _ => (0 : ℝ))).1
          rw [hadm]
          have hssnp : ssnpNorm (Finset.univ : Finset (Fin (d + 1))).powerset I idM ≤ 1 :=
            (statopia_math_node_3577097875_7c235d89 (d + 1) (fun _ => (0 : ℝ))).2.1
              (Finset.univ : Finset (Fin (d + 1))).powerset I
          have hchain : Pk.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset
              ≤ max (X.rhoAux I) (X.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset) :=
            le_trans (hPrho (Finset.univ : Finset (Fin (d + 1))).powerset)
              (max_le (le_max_right _ _) (le_max_right _ _))
          calc ssnpNorm (Finset.univ : Finset (Fin (d + 1))).powerset I idM
                * Pk.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset
              ≤ 1 * Pk.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset :=
                mul_le_mul_of_nonneg_right hssnp (rhoAux_nonneg Pk _)
            _ = Pk.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset := one_mul _
            _ ≤ max (X.rhoAux I) (X.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset) := hchain
        · show max (d + 1) Pk.width ≤ max (d + 1) X.width
          exact max_le (le_max_left _ _) hPwidth
  have keyW : ∀ (bspike : Fin (d + 1) → ℝ) (n : ℕ),
      (Net.step (d + 1) idM bspike (idPadB n As).val).width ≤ (d + 1) + W := by
    intro bspike n
    show max (d + 1) (idPadB n As).val.width ≤ (d + 1) + W
    exact max_le (by omega) (le_trans (idPadB n As).2.2.2 (max_le (by omega) hAsWidth))
  have keyR : ∀ (bspike : Fin (d + 1) → ℝ) (n : ℕ) (I0 : Finset (Finset (Fin (d + 1)))),
      (Net.step (d + 1) idM bspike (idPadB n As).val).rhoAux I0 ≤ (1 + γ) * P := by
    intro bspike n I0
    have hunf : (Net.step (d + 1) idM bspike (idPadB n As).val).rhoAux I0
        = ssnpNorm (admissibleIdx idM bspike) I0 idM
          * (idPadB n As).val.rhoAux (admissibleIdx idM bspike) := rfl
    rw [hunf]
    have hadm : admissibleIdx idM bspike = (Finset.univ : Finset (Fin (d + 1))).powerset :=
      (statopia_math_node_3577097875_7c235d89 (d + 1) bspike).1
    rw [hadm]
    have h1 : ssnpNorm (Finset.univ : Finset (Fin (d + 1))).powerset I0 idM ≤ 1 :=
      (statopia_math_node_3577097875_7c235d89 (d + 1) bspike).2.1
        (Finset.univ : Finset (Fin (d + 1))).powerset I0
    have h2 : (idPadB n As).val.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset ≤ P :=
      le_trans ((idPadB n As).2.2.1 (Finset.univ : Finset (Fin (d + 1))).powerset)
        (max_le (hAsRho _) (hAsRho _))
    calc ssnpNorm (Finset.univ : Finset (Fin (d + 1))).powerset I0 idM
          * (idPadB n As).val.rhoAux (Finset.univ : Finset (Fin (d + 1))).powerset
        ≤ 1 * P := mul_le_mul h1 h2 (rhoAux_nonneg _ _) zero_le_one
      _ = P := one_mul P
      _ ≤ (1 + γ) * P := by nlinarith [hP, hgamma]
  have keyE : ∀ (c : ℝ) (n : ℕ) (x : Fin d → ℝ) (S : ℝ) (y : Fin (d + 1) → ℝ),
      y 0 = S →
      (∀ j : Fin d, y ⟨(j : ℕ) + 1, by omega⟩ = x j) →
      (∀ j : Fin d, 0 ≤ x j) →
      0 ≤ S → 0 ≤ S + c →
      (Net.step (d + 1) idM (fun r => if (r : ℕ) = 0 then c else 0) (idPadB n As).val).eval y
        = As.eval (fun r : Fin (d + 1) =>
            if h : (r : ℕ) = 0 then S + c
            else x ⟨(r : ℕ) - 1, by have hr := r.isLt; have h1 : 0 < (r : ℕ) := Nat.pos_of_ne_zero h; omega⟩) := by
    intro c n x S y hyS hxy hxpos hS hSc
    have difP : ∀ {p : Prop} [Decidable p] {t : p → ℝ} {e : ¬p → ℝ}, (h : p) → dite p t e = t h := by
      intro p inst t e h
      cases inst with
      | isTrue h' => exact congrArg t (Subsingleton.elim h' h)
      | isFalse h' => exact absurd h h'
    have difN : ∀ {p : Prop} [Decidable p] {t : p → ℝ} {e : ¬p → ℝ}, (h : ¬p) → dite p t e = e h := by
      intro p inst t e h
      cases inst with
      | isTrue h' => exact absurd h' h
      | isFalse h' => exact congrArg e (Subsingleton.elim h' h)
    show (idPadB n As).val.eval
        (fun k : Fin (d + 1) => max ((∑ j : Fin (d + 1), idM k j * y j) + (if (k : ℕ) = 0 then c else 0)) 0)
        = As.eval (fun r : Fin (d + 1) =>
            if h : (r : ℕ) = 0 then S + c
            else x ⟨(r : ℕ) - 1, by have hr := r.isLt; have h1 : 0 < (r : ℕ) := Nat.pos_of_ne_zero h; omega⟩)
    have harg : (fun k : Fin (d + 1) => max ((∑ j : Fin (d + 1), idM k j * y j) + (if (k : ℕ) = 0 then c else 0)) 0)
        = (fun r : Fin (d + 1) =>
            if h : (r : ℕ) = 0 then S + c
            else x ⟨(r : ℕ) - 1, by have hr := r.isLt; have h1 : 0 < (r : ℕ) := Nat.pos_of_ne_zero h; omega⟩) := by
      funext r
      have hsum : (∑ j : Fin (d + 1), idM r j * y j) = y r := by
        simp only [idM]; rw [Finset.sum_boole_mul]; simp
      rw [hsum]
      by_cases hr : (r : ℕ) = 0
      · rw [if_pos hr, difP hr]
        rw [show y r = S from by rw [show r = (0 : Fin (d + 1)) from Fin.ext (by simpa using hr)]; exact hyS]
        rw [max_eq_left hSc]
      · rw [if_neg hr, difN hr, add_zero]
        rw [show y r = x ⟨(r : ℕ) - 1, by have hr' := r.isLt; have h1 : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr; omega⟩ from by
          have h1m := hxy ⟨(r : ℕ) - 1, by have hr' := r.isLt; have h1 : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr; omega⟩
          rw [← h1m]; congr 1; apply Fin.ext; show (r : ℕ) = (r : ℕ) - 1 + 1; omega]
        rw [max_eq_left (hxpos _)]
    rw [harg]
    have hargnn : ∀ i : Fin (d + 1), 0 ≤ (fun r : Fin (d + 1) =>
        if h : (r : ℕ) = 0 then S + c
        else x ⟨(r : ℕ) - 1, by have hr := r.isLt; have h1 : 0 < (r : ℕ) := Nat.pos_of_ne_zero h; omega⟩) i := by
      intro i
      show 0 ≤ (if h : (i : ℕ) = 0 then S + c
        else x ⟨(i : ℕ) - 1, by have hr := i.isLt; have h1 : 0 < (i : ℕ) := Nat.pos_of_ne_zero h; omega⟩)
      by_cases hi : (i : ℕ) = 0
      · rw [difP hi]; exact hSc
      · rw [difN hi]; exact hxpos _
    exact (idPadB n As).2.1 _ hargnn
  cases N with
  | base d Wm bm =>
    let Wf : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun (r : Fin (d + 1)) (c : Fin (d + 1)) =>
        if (r : ℕ) = 0 then (Fin.cons (1 : ℝ) (fun j : Fin d => Wm 0 j) : Fin (d + 1) → ℝ) c
        else (if r = c then (1 : ℝ) else 0)
    let bf : Fin (d + 1) → ℝ := fun (r : Fin (d + 1)) => if (r : ℕ) = 0 then bm 0 else 0
    refine ⟨Net.step (d + 1) Wf bf As, ?_, ?_, ?_⟩
    · show max (d + 1) (Net.width As) ≤ (d + 1) + W
      exact max_le (by omega) hAsWidth
    · intro I0
      have hssnp : ssnpNorm (admissibleIdx Wf bf) I0 Wf ≤ 1 + (Net.base d Wm bm).rho := by
        have hρeq : (Net.base d Wm bm).rho
            = ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} Wm := rfl
        have hbr : ssnpNorm (admissibleIdx Wf bf) I0 Wf ≤ opNormSpectral Wf := by
          unfold ssnpNorm
          apply Real.sSup_le
          · intro c hc
            obtain ⟨I, -, J, -, rfl⟩ := hc
            exact sub_le (d + 1) Wf I J
          · exact opN_nonneg _ _ Wf
        have hWM : Wf = (Matrix.of fun (r c : Fin (d + 1)) =>
            if (r : ℕ) = 0 then
              (if h2 : (c : ℕ) = 0 then (1 : ℝ) else Wm 0 ⟨(c : ℕ) - 1, by omega⟩)
            else (if (c : ℕ) = (r : ℕ) then 1 else 0)) := by
          ext r c
          show (if (r : ℕ) = 0 then (Fin.cons (1 : ℝ) (fun j : Fin d => Wm 0 j) : Fin (d + 1) → ℝ) c else (if r = c then (1 : ℝ) else 0))
              = (if (r : ℕ) = 0 then (if h2 : (c : ℕ) = 0 then (1 : ℝ) else Wm 0 ⟨(c : ℕ) - 1, by omega⟩) else (if (c : ℕ) = (r : ℕ) then 1 else 0))
          by_cases hr : (r : ℕ) = 0
          · rw [if_pos hr, if_pos hr]
            split_ifs with h2
            · have hc0 : c = 0 := Fin.ext (by simpa using h2)
              rw [hc0]; simp
            · have hcs : c = (⟨(c : ℕ) - 1, by have := c.isLt; omega⟩ : Fin d).succ := by
                apply Fin.ext
                show (c : ℕ) = ((c : ℕ) - 1) + 1
                omega
              conv_lhs => rw [hcs]
              rw [Fin.cons_succ]
          · rw [if_neg hr, if_neg hr]
            by_cases hce : r = c
            · rw [if_pos hce, if_pos (by rw [hce])]
            · rw [if_neg hce, if_neg (fun h => hce (Fin.ext h.symm))]
        have hop : opNormSpectral Wf
            ≤ 1 + ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} Wm := by
          rw [hWM]
          exact statopia_math_node_378375295_79099a67 d Wm
        rw [hρeq]; linarith [hbr, hop]
      have hA : 0 ≤ As.rhoAux (admissibleIdx Wf bf) := rhoAux_nonneg As (admissibleIdx Wf bf)
      have hρ0 : 0 ≤ (Net.base d Wm bm).rho :=
        rhoAux_nonneg (Net.base d Wm bm) {(Finset.univ : Finset (Fin d))}
      calc (Net.step (d + 1) Wf bf As).rhoAux I0
          = ssnpNorm (admissibleIdx Wf bf) I0 Wf * As.rhoAux (admissibleIdx Wf bf) := rfl
        _ ≤ (1 + (Net.base d Wm bm).rho) * As.rhoAux (admissibleIdx Wf bf) :=
            mul_le_mul_of_nonneg_right hssnp hA
        _ ≤ (1 + (Net.base d Wm bm).rho) * P :=
            mul_le_mul_of_nonneg_left (hAsRho (admissibleIdx Wf bf)) (by linarith)
        _ ≤ (1 + γ) * P := mul_le_mul_of_nonneg_right (by linarith) hP
    · intro x S y hyS hxy hxpos hS hSN
      have hxe : Net.eval (Net.base d Wm bm) x = (∑ j, Wm 0 j * x j) + bm 0 := rfl
      show As.eval (fun k : Fin (d + 1) => max ((∑ j, Wf k j * y j) + bf k) 0)
        = As.eval (fun r : Fin (d + 1) =>
            if h : (r : ℕ) = 0 then S + Net.eval (Net.base d Wm bm) x
            else x ⟨(r : ℕ) - 1, by have hr := r.isLt; have h1 : 0 < (r : ℕ) := Nat.pos_of_ne_zero h; omega⟩)
      congr 1
      funext k
      split_ifs with hk
      · have hbfk : bf k = bm 0 := by simp only [bf]; exact if_pos hk
        have hsum : (∑ j : Fin (d + 1), Wf k j * y j) = S + ∑ i : Fin d, Wm 0 i * x i := by
          rw [Fin.sum_univ_succ]
          have h0 : Wf k (0 : Fin (d + 1)) * y 0 = S := by
            have h1 : Wf k (0 : Fin (d + 1)) = 1 := by
              simp only [Wf]
              rw [if_pos hk]
              simp
            rw [h1, hyS]; ring
          have hsucc : (∑ i : Fin d, Wf k i.succ * y i.succ) = ∑ i : Fin d, Wm 0 i * x i := by
            apply Finset.sum_congr rfl
            intro i _
            have hWi : Wf k i.succ = Wm 0 i := by
              simp only [Wf]
              rw [if_pos hk]
              simp
            rw [hWi]
            have hyi : y i.succ = x i := by simpa using hxy i
            rw [hyi]
          rw [h0, hsucc]
        have hSN2 : 0 ≤ (S + ∑ i : Fin d, Wm 0 i * x i) + bm 0 := by
          rw [hxe] at hSN; linarith [hSN]
        rw [hsum, hbfk, hxe, max_eq_left hSN2]
        ring
      · have hbfk : bf k = 0 := by simp only [bf]; exact if_neg hk
        have hrow : ∀ j : Fin (d + 1), Wf k j = (if k = j then (1 : ℝ) else 0) := by
          intro j
          simp only [Wf]
          rw [if_neg hk]
        have hsumk : (∑ j : Fin (d + 1), Wf k j * y j) = y k := by
          simp only [hrow]
          rw [Finset.sum_boole_mul]
          simp
        have hyk : y k = x ⟨(k : ℕ) - 1, by have hr := k.isLt; have h1 : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk; omega⟩ := by
          have h1m := hxy ⟨(k : ℕ) - 1, by have hr := k.isLt; have h1 : 0 < (k : ℕ) := Nat.pos_of_ne_zero hk; omega⟩
          rw [← h1m]
          congr 1
          apply Fin.ext
          show (k : ℕ) = (k : ℕ) - 1 + 1
          omega
        rw [hsumk, hbfk]
        rw [add_zero]
        rw [hyk]
        rw [max_eq_left (hxpos _)]
  | step m Wm bm rest =>
    have padAux : ∀ (D' : ℕ), ∀ (m' : ℕ), (R : Net m' D') → Net.width R ≤ W →
        { P : Net ((d + 1) + m') (Es + D' + 1) // P.width ≤ (d + 1) + W } :=
      fun D' => Nat.rec
        (motive := fun D' => ∀ (m' : ℕ), (R : Net m' D') → Net.width R ≤ W →
          { P : Net ((d + 1) + m') (Es + D' + 1) // P.width ≤ (d + 1) + W })
        (fun (m' : ℕ) (R : Net m' 0) (hR : Net.width R ≤ W) => by
          cases R with
          | base _ Wr br =>
            refine ⟨Net.step (d + 1)
              (Matrix.of fun (r : Fin (d + 1)) (c : Fin ((d + 1) + m')) =>
                if (r : ℕ) = 0 then
                  (if (c : ℕ) = 0 then (1 : ℝ)
                   else if h : d + 1 ≤ (c : ℕ) then Wr 0 ⟨(c : ℕ) - (d + 1), by omega⟩ else 0)
                else (if (c : ℕ) = (r : ℕ) then 1 else 0))
              (fun (r : Fin (d + 1)) => if (r : ℕ) = 0 then br 0 else 0)
              As, ?_⟩
            show max ((d + 1) + m') (Net.width As) ≤ (d + 1) + W
            have hw : (Net.base m' Wr br).width = max m' 1 := rfl
            rw [hw] at hR
            exact max_le (by omega) hAsWidth)
        (fun (D'' : ℕ) (prev : ∀ (m' : ℕ), (R : Net m' D'') → Net.width R ≤ W →
            { P : Net ((d + 1) + m') (Es + D'' + 1) // P.width ≤ (d + 1) + W }) =>
          fun (m' : ℕ) (R : Net m' (D'' + 1)) (hR : Net.width R ≤ W) => by
            cases R with
            | step m₀ W' b' R' =>
              have hw : (Net.step m₀ W' b' R').width = max m' (Net.width R') := rfl
              rw [hw] at hR
              have hR' : Net.width R' ≤ W := by omega
              refine ⟨Net.step ((d + 1) + m₀)
                (Matrix.of fun (r : Fin ((d + 1) + m₀)) (c : Fin ((d + 1) + m')) =>
                  if hr : (r : ℕ) < d + 1 then (if (c : ℕ) = (r : ℕ) then (1 : ℝ) else 0)
                  else (if hc : d + 1 ≤ (c : ℕ) then
                    W' ⟨(r : ℕ) - (d + 1), by omega⟩ ⟨(c : ℕ) - (d + 1), by omega⟩ else 0))
                (fun (r : Fin ((d + 1) + m₀)) =>
                  if hr : (r : ℕ) < d + 1 then 0 else b' ⟨(r : ℕ) - (d + 1), by omega⟩)
                (prev m₀ R' hR').val, ?_⟩
              show max ((d + 1) + m') (Net.width (prev m₀ R' hR').val) ≤ (d + 1) + W
              exact max_le (by omega) (prev m₀ R' hR').property)
        D'
    have hRw : Net.width rest ≤ W := by
      have hw : (Net.step m Wm bm rest).width = max d (Net.width rest) := rfl
      rw [hw] at hwidth; omega

    have hZeroConst : (Net.step m Wm bm rest).rho = 0 →
        ∃ c : ℝ, ∀ x : Fin d → ℝ, (Net.step m Wm bm rest).eval x = c :=
      fun h => statopia_math_node_534568513_b4ddae02 d _ (Net.step m Wm bm rest) h
    have hPos : (Net.step m Wm bm rest).rho ≠ 0 → 0 < (Net.step m Wm bm rest).rho :=
      fun h => lt_of_le_of_ne
        (rhoAux_nonneg (Net.step m Wm bm rest) {(Finset.univ : Finset (Fin d))}) (Ne.symm h)
    have hρfac : (Net.step m Wm bm rest).rho
        = ssnpNorm (admissibleIdx Wm bm) {(Finset.univ : Finset (Fin d))} Wm
          * rest.rhoAux (admissibleIdx Wm bm) := rfl
    have hρle : ssnpNorm (admissibleIdx Wm bm) {(Finset.univ : Finset (Fin d))} Wm
        * rest.rhoAux (admissibleIdx Wm bm) ≤ γ := by
      rw [← hρfac]; exact hrho
    have hTpos : (Net.step m Wm bm rest).rho ≠ 0 →
        0 < ssnpNorm (admissibleIdx Wm bm) {(Finset.univ : Finset (Fin d))} Wm := by
      intro hne
      have hprod : ssnpNorm (admissibleIdx Wm bm) {(Finset.univ : Finset (Fin d))} Wm
          * rest.rhoAux (admissibleIdx Wm bm) ≠ 0 := by rw [← hρfac]; exact hne
      refine lt_of_le_of_ne
        (ssnp_nonneg _ _ (admissibleIdx Wm bm) {(Finset.univ : Finset (Fin d))} Wm) ?_
      intro h0t
      exact hprod (by rw [← h0t]; exact zero_mul _)
    have hRpos : (Net.step m Wm bm rest).rho ≠ 0 →
        0 < rest.rhoAux (admissibleIdx Wm bm) := by
      intro hne
      have hprod : ssnpNorm (admissibleIdx Wm bm) {(Finset.univ : Finset (Fin d))} Wm
          * rest.rhoAux (admissibleIdx Wm bm) ≠ 0 := by rw [← hρfac]; exact hne
      refine lt_of_le_of_ne (rhoAux_nonneg rest (admissibleIdx Wm bm)) ?_
      intro h0R
      exact hprod (by rw [← h0R]; exact mul_zero _)
    have gauge_layer_bound : ∀ (ν : ℝ), 0 < ν → ∀ (I0 : Finset (Finset (Fin (d + 1)))),
        ssnpNorm
          (admissibleIdx
            (fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
              if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
              else if h2 : (c : ℕ) = 0 then 0
              else ν * Wm ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
                      ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩)
            (fun (r : Fin ((d + 1) + m)) =>
              if h : (r : ℕ) < d + 1 then 0
              else ν * bm ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩))
          I0
          (fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
            if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
            else if h2 : (c : ℕ) = 0 then 0
            else ν * Wm ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
                    ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩)
        ≤ Real.sqrt (1 + (ν * ssnpNorm (admissibleIdx Wm bm) (Finset.univ : Finset (Finset (Fin d))) Wm) ^ 2) := by
      intro ν hνpos I0
      have hB := (statopia_math_node_2924043733_caabb2e6 d m
        (Matrix.of fun k i => ν * Wm k i) (fun k => ν * bm k)).2 I0
        (Finset.univ : Finset (Finset (Fin d))) (fun J _ => Finset.mem_univ _)
      have hsc : ssnpNorm (admissibleIdx (Matrix.of fun k i => ν * Wm k i) (fun k => ν * bm k))
          (Finset.univ : Finset (Finset (Fin d))) (Matrix.of fun k i => ν * Wm k i)
          = ν * ssnpNorm (admissibleIdx Wm bm) (Finset.univ : Finset (Finset (Fin d))) Wm :=
        ssnp_scale_adm d m Wm bm ν hνpos (Finset.univ : Finset (Finset (Fin d)))
      rw [hsc] at hB
      exact hB

    obtain ⟨E', Pnet, hE', hPnetW, hPneteval, _⟩ :=
      statopia_math_node_3492451661_41f598e4 (d + 1) m _ rest Es As rest.rho P
        (rhoAux_nonneg rest ({(Finset.univ : Finset (Fin m))} : Finset (Finset (Fin m)))) le_rfl hAsRho hP
    subst hE'
    let Mc : Matrix (Fin ((d + 1) + m)) (Fin (d + 1)) ℝ :=
      fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
        if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
        else if h2 : (c : ℕ) = 0 then 0
        else Wm ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
                ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩
    let bc : Fin ((d + 1) + m) → ℝ := fun (r : Fin ((d + 1) + m)) =>
      if h : (r : ℕ) < d + 1 then 0 else bm ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
    by_cases hρ0 : (Net.step m Wm bm rest).rho = 0
    · obtain ⟨c, hc⟩ := hZeroConst hρ0
      refine ⟨Net.step (d + 1) idM (fun r => if (r : ℕ) = 0 then c else 0) (idPadB _ As).val, ?_, ?_, ?_⟩
      · exact keyW (fun r => if (r : ℕ) = 0 then c else 0) _
      · exact keyR (fun r => if (r : ℕ) = 0 then c else 0) _
      · intro x S y hyS hxy hxpos hS hSN
        have hSc : 0 ≤ S + c := by rw [hc x] at hSN; exact hSN
        rw [hc x]
        exact keyE c _ x S y hyS hxy hxpos hS hSc
    · let s0 : ℝ := ssnpNorm (admissibleIdx Wm bm) {(Finset.univ : Finset (Fin d))} Wm
      let R : ℝ := rest.rhoAux (admissibleIdx Wm bm)
      let ν : ℝ := Real.sqrt (Net.rho (Net.step m Wm bm rest)) / s0
      have hs0pos : 0 < s0 := hTpos hρ0
      have hRpos' : 0 < R := hRpos hρ0
      have hνpos : 0 < ν := div_pos (Real.sqrt_pos_of_pos (hPos hρ0)) hs0pos
      obtain ⟨Pseg, hPsegW, hPsegρ, hPsegeval⟩ :=
        statopia_math_node_3957089184_849d6482 (d + 1) m _ rest Es As P ν
          (admissibleIdx Wm bm) hνpos hP (hRpos hρ0) hAsRho
      let McG : Matrix (Fin ((d + 1) + m)) (Fin (d + 1)) ℝ :=
        fun (r : Fin ((d + 1) + m)) (c : Fin (d + 1)) =>
          if h : (r : ℕ) < d + 1 then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
          else if h2 : (c : ℕ) = 0 then 0
          else ν * Wm ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
                  ⟨(c : ℕ) - 1, by have hc := c.isLt; omega⟩
      let bcG : Fin ((d + 1) + m) → ℝ := fun (r : Fin ((d + 1) + m)) =>
        if h : (r : ℕ) < d + 1 then 0 else ν * bm ⟨(r : ℕ) - (d + 1), by have hr := r.isLt; omega⟩
      have hbr : ssnpNorm (admissibleIdx Wm bm) (Finset.univ : Finset (Finset (Fin d))) Wm
          = s0 :=
        (statopia_math_node_3151547171_294579a2 m d Wm Wm (admissibleIdx Wm bm) ∅ ∅ ∅ ∅ ∅).2.2.1
      have hνs0 : ν * s0 = Real.sqrt (Net.rho (Net.step m Wm bm rest)) := by
        have hs0ne : s0 ≠ 0 := ne_of_gt hs0pos
        simp only [ν]
        field_simp
      have hRν : R / ν = Real.sqrt (Net.rho (Net.step m Wm bm rest)) := by
        have hRs0 : R * s0 = Net.rho (Net.step m Wm bm rest) := by rw [hρfac]; ring
        have hsqr : Real.sqrt (Net.rho (Net.step m Wm bm rest)) ^ 2 = Net.rho (Net.step m Wm bm rest) := Real.sq_sqrt (le_of_lt (hPos hρ0))
        have hs0ne : s0 ≠ 0 := ne_of_gt hs0pos
        have hsqrpos : Real.sqrt (Net.rho (Net.step m Wm bm rest)) ≠ 0 := ne_of_gt (Real.sqrt_pos_of_pos (hPos hρ0))
        simp only [ν]
        field_simp
        nlinarith [hRs0, hsqr]
      have hA_rho : ∀ I0 : Finset (Finset (Fin (d + 1))),
          (Net.step ((d + 1) + m) McG bcG Pseg).rhoAux I0 ≤ (1 + γ) * P := by
        intro I0
        have hunfr : (Net.step ((d + 1) + m) McG bcG Pseg).rhoAux I0
            = ssnpNorm (admissibleIdx McG bcG) I0 McG * Pseg.rhoAux (admissibleIdx McG bcG) := rfl
        rw [hunfr]
        have hMcg : ssnpNorm (admissibleIdx McG bcG) I0 McG
            ≤ Real.sqrt (1 + Net.rho (Net.step m Wm bm rest)) := by
          have h1 := gauge_layer_bound ν hνpos I0
          rw [show ν * ssnpNorm (admissibleIdx Wm bm) (Finset.univ : Finset (Finset (Fin d))) Wm
              = Real.sqrt (Net.rho (Net.step m Wm bm rest)) from by rw [hbr, hνs0]] at h1
          rw [Real.sq_sqrt (le_of_lt (hPos hρ0))] at h1
          exact h1
        have hPsegB : Pseg.rhoAux (admissibleIdx McG bcG)
            ≤ Real.sqrt (1 + Net.rho (Net.step m Wm bm rest)) * P := by
          have hhide : ∀ K ∈ admissibleIdx McG bcG,
              ((K.filter (fun c : Fin ((d + 1) + m) => d + 1 ≤ (c : ℕ))).attach.image (fun c =>
                (⟨(c.1 : ℕ) - (d + 1), by
                  have hc : (c.1 : ℕ) < (d + 1) + m := c.1.isLt
                  have h1 : d + 1 ≤ (c.1 : ℕ) := (Finset.mem_filter.mp c.2).2
                  omega⟩ : Fin m))) ∈ admissibleIdx Wm bm := by
            intro K hK
            rw [← adm_scale m d Wm bm ν hνpos]
            exact (statopia_math_node_2924043733_caabb2e6 d m (Matrix.of fun k i => ν * Wm k i) (fun k => ν * bm k)).1 K hK
          have h := hPsegρ (admissibleIdx McG bcG) hhide
          rw [hRν, Real.sq_sqrt (le_of_lt (hPos hρ0))] at h
          exact h
        have hρnn : 0 ≤ Net.rho (Net.step m Wm bm rest) :=
          rhoAux_nonneg (Net.step m Wm bm rest) {(Finset.univ : Finset (Fin d))}
        have hrootsq : Real.sqrt (1 + Net.rho (Net.step m Wm bm rest))
            * Real.sqrt (1 + Net.rho (Net.step m Wm bm rest)) = 1 + Net.rho (Net.step m Wm bm rest) := by
          rw [← pow_two]
          exact Real.sq_sqrt (by linarith [hρnn])
        calc ssnpNorm (admissibleIdx McG bcG) I0 McG * Pseg.rhoAux (admissibleIdx McG bcG)
            ≤ Real.sqrt (1 + Net.rho (Net.step m Wm bm rest))
                * (Real.sqrt (1 + Net.rho (Net.step m Wm bm rest)) * P) :=
              mul_le_mul hMcg hPsegB (rhoAux_nonneg Pseg _) (Real.sqrt_nonneg _)
          _ = (1 + Net.rho (Net.step m Wm bm rest)) * P := by rw [← mul_assoc, hrootsq]
          _ ≤ (1 + γ) * P := by
              apply mul_le_mul_of_nonneg_right _ hP
              linarith [hrho]
      refine ⟨Net.step ((d + 1) + m) McG bcG Pseg, ?_, ?_, ?_⟩
      · show max (d + 1) (Net.width Pseg) ≤ (d + 1) + W
        exact max_le (by omega) (le_trans hPsegW (max_le hAsWidth (by omega)))
      · exact hA_rho
      · intro x S y hyS hxy hxpos hS hSN
        have hunf : (Net.step ((d + 1) + m) McG bcG Pseg).eval y
            = Pseg.eval (fun k : Fin ((d + 1) + m) => max ((∑ j, McG k j * y j) + bcG k) 0) := rfl
        rw [hunf]
        have hNeval : (Net.step m Wm bm rest).eval x
            = rest.eval (fun k : Fin m => max ((∑ j, Wm k j * x j) + bm k) 0) := rfl
        rw [hNeval]
        have hSrest : 0 ≤ S + rest.eval (fun k : Fin m => max ((∑ j, Wm k j * x j) + bm k) 0) := by
          rw [← hNeval]; exact hSN
        have hbc0 : bcG (0 : Fin ((d + 1) + m)) = 0 := by
          simp only [bcG]
          split_ifs with h
          · rfl
          · have e0 : ((0 : Fin ((d + 1) + m)) : ℕ) = 0 := by simp
            exfalso; omega
        have hrow0 : ∀ c : Fin (d + 1),
            McG (0 : Fin ((d + 1) + m)) c = (if (0 : Fin (d + 1)) = c then (1 : ℝ) else 0) := by
          intro c
          have e0 : ((0 : Fin ((d + 1) + m)) : ℕ) = 0 := by simp
          by_cases hc : (0 : Fin (d + 1)) = c
          · rw [if_pos hc]
            have ec : (c : ℕ) = 0 := by rw [← hc]; simp
            simp only [McG, Matrix.of]
            split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)
          · rw [if_neg hc]
            have ec : (c : ℕ) ≠ 0 := by
              intro h
              apply hc
              apply Fin.ext
              have h0 : ((0 : Fin (d + 1)) : ℕ) = 0 := by simp
              omega
            simp only [McG, Matrix.of]
            split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)
        have hsum0 : (∑ j : Fin (d + 1), McG (0 : Fin ((d + 1) + m)) j * y j) = y 0 := by
          simp only [hrow0]
          rw [Finset.sum_boole_mul]
          simp
        have hlift0 : max ((∑ j : Fin (d + 1), McG (0 : Fin ((d + 1) + m)) j * y j)
            + bcG (0 : Fin ((d + 1) + m))) 0 = S := by
          rw [hsum0, hbc0, add_zero, hyS, max_eq_left hS]
        have hliftx : ∀ j : Fin d,
            (fun k : Fin ((d + 1) + m) => max ((∑ c : Fin (d + 1), McG k c * y c) + bcG k) 0)
              ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ = x j := by
          intro j
          have e0 : ((⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ : Fin ((d + 1) + m)) : ℕ) = (j : ℕ) + 1 := rfl
          have hbcj : bcG ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ = 0 := by
            simp only [bcG]
            split_ifs with h
            · rfl
            · exfalso; omega
          have hrowj : ∀ c : Fin (d + 1),
              McG ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ c
                = (if (⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ : Fin (d + 1)) = c then (1 : ℝ) else 0) := by
            intro c
            by_cases hc : (⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ : Fin (d + 1)) = c
            · rw [if_pos hc]
              have ec : (c : ℕ) = (j : ℕ) + 1 := by rw [← hc]
              simp only [McG, Matrix.of]
              split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)
            · rw [if_neg hc]
              have ec : (c : ℕ) ≠ (j : ℕ) + 1 := by
                intro h; exact hc (Fin.ext h.symm)
              simp only [McG, Matrix.of]
              split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)
          have hsumj : (∑ c : Fin (d + 1), McG ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ c * y c)
              = y ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ := by
            simp only [hrowj]
            rw [Finset.sum_boole_mul]
            simp
          show max ((∑ c : Fin (d + 1), McG ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ c * y c)
              + bcG ⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩) 0 = x j
          rw [hsumj, hbcj, add_zero, hxy j, max_eq_left (hxpos j)]
        have hlifth : ∀ k : Fin m,
            (fun (r : Fin ((d + 1) + m)) => max ((∑ c : Fin (d + 1), McG r c * y c) + bcG r) 0)
              ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩
              = ν * max ((∑ j : Fin d, Wm k j * x j) + bm k) 0 := by
          intro k
          have e0 : ((⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ : Fin ((d + 1) + m)) : ℕ) = d + 1 + (k : ℕ) := rfl
          have e0c : ((0 : Fin (d + 1)) : ℕ) = 0 := rfl
          have hbck : bcG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ = ν * bm k := by
            simp only [bcG]
            split_ifs with h
            · exfalso; omega
            · congr 1
              congr 1
              apply Fin.ext
              show d + 1 + (k : ℕ) - (d + 1) = (k : ℕ)
              omega
          have hsumh : (∑ c : Fin (d + 1), McG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ c * y c)
              = ν * ∑ i : Fin d, Wm k i * x i := by
            rw [Fin.sum_univ_succ]
            have h0 : McG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ (0 : Fin (d + 1)) * y 0 = 0 := by
              have hM0 : McG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ (0 : Fin (d + 1)) = 0 := by
                simp only [McG, Matrix.of]
                split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; omega)
              rw [hM0, zero_mul]
            rw [h0, zero_add, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            have hMc : McG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ i.succ = ν * Wm k i := by
              have hcore : McG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ i.succ
                  = ν * Mc ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ i.succ := by
                simp only [McG, Mc, Matrix.of]
                split_ifs <;> first | (exfalso; omega) | rfl | ring
              have hbase : Mc ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ i.succ = Wm k i := by
                have hcol : ((i.succ : Fin (d + 1)) : ℕ) ≠ 0 := by
                  intro h
                  have h' : (i : ℕ) + 1 = 0 := h
                  omega
                simp only [Mc]
                split_ifs with h1 h2 h3 <;>
                  first | (exfalso; omega) |
                    (congr 2 <;> omega)
              rw [hcore, hbase]
            rw [hMc, show y i.succ = x i from by simpa using hxy i]
            ring
          show max ((∑ c : Fin (d + 1), McG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩ c * y c)
              + bcG ⟨d + 1 + (k : ℕ), by have hk := k.isLt; omega⟩) 0
              = ν * max ((∑ j : Fin d, Wm k j * x j) + bm k) 0
          rw [hsumh, hbck, ← mul_add]
          by_cases h : ((∑ j : Fin d, Wm k j * x j) + bm k) ≤ 0
          · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hνpos) h), max_eq_right h, mul_zero]
          · push_neg at h
            rw [max_eq_left (le_of_lt (mul_pos hνpos h)), max_eq_left (le_of_lt h)]
        have hns : 0 < d + 1 := by omega
        have hY0 : (fun k : Fin ((d + 1) + m) => max ((∑ j' : Fin (d + 1), McG k j' * y j') + bcG k) 0)
            (Fin.castAdd m ⟨0, hns⟩) = S := by
          rw [show Fin.castAdd m ⟨0, hns⟩ = (0 : Fin ((d + 1) + m)) from Fin.ext (by simp [Fin.castAdd])]
          exact hlift0
        have hYsucc : ∀ j : Fin d,
            (fun k : Fin ((d + 1) + m) => max ((∑ j' : Fin (d + 1), McG k j' * y j') + bcG k) 0)
              (Fin.castAdd m j.succ) = x j := by
          intro j
          rw [show Fin.castAdd m j.succ = (⟨(j : ℕ) + 1, by have hj := j.isLt; omega⟩ : Fin ((d + 1) + m)) from Fin.ext (by simp [Fin.castAdd])]
          exact hliftx j
        have hYnat : ∀ j : Fin m,
            (fun k : Fin ((d + 1) + m) => max ((∑ j' : Fin (d + 1), McG k j' * y j') + bcG k) 0)
              (Fin.natAdd (d + 1) j) = ν * max ((∑ j' : Fin d, Wm j j' * x j') + bm j) 0 := by
          intro j
          rw [show Fin.natAdd (d + 1) j = (⟨d + 1 + (j : ℕ), by have hk := j.isLt; omega⟩ : Fin ((d + 1) + m)) from Fin.ext (by simp [Fin.natAdd])]
          exact hlifth j
        have hPe := hPsegeval hns
          (fun k : Fin ((d + 1) + m) => max ((∑ j' : Fin (d + 1), McG k j' * y j') + bcG k) 0)
          (rest.eval (fun k : Fin m => max ((∑ j' : Fin d, Wm k j' * x j') + bm k) 0))
          (fun _ => le_max_right _ _)
          (by rw [hY0]; exact hSrest)
          (by
            have hfun : (fun j : Fin m => (fun k : Fin ((d + 1) + m) => max ((∑ j' : Fin (d + 1), McG k j' * y j') + bcG k) 0) (Fin.natAdd (d + 1) j) / ν)
                = (fun k : Fin m => max ((∑ j' : Fin d, Wm k j' * x j') + bm k) 0) := by
              funext j
              have hνne : ν ≠ 0 := ne_of_gt hνpos
              rw [hYnat j]
              field_simp
            rw [hfun])
        rw [hPe]
        have difP : ∀ {p : Prop} [Decidable p] {t : p → ℝ} {e : ¬p → ℝ}, (h : p) → dite p t e = t h := by
          intro p inst t e h
          cases inst with
          | isTrue h' => exact congrArg t (Subsingleton.elim h' h)
          | isFalse h' => exact absurd h h'
        have difN : ∀ {p : Prop} [Decidable p] {t : p → ℝ} {e : ¬p → ℝ}, (h : ¬p) → dite p t e = e h := by
          intro p inst t e h
          cases inst with
          | isTrue h' => exact absurd h' h
          | isFalse h' => exact congrArg e (Subsingleton.elim h' h)
        congr 1
        funext k
        obtain ⟨v, hv⟩ := k
        cases v with
        | zero =>
          rw [if_pos (show (⟨0, hv⟩ : Fin (d + 1)) = ⟨0, hns⟩ from Fin.ext rfl), hY0]
          rw [difP (show ((⟨0, hv⟩ : Fin (d + 1)) : ℕ) = 0 from rfl)]
        | succ n =>
          rw [if_neg (show (⟨n + 1, hv⟩ : Fin (d + 1)) ≠ ⟨0, hns⟩ from by
            intro h
            have e := congrArg (fun x : Fin (d + 1) => (x : ℕ)) h
            simp only [Fin.val_mk] at e
            omega)]
          rw [show (fun k' : Fin ((d + 1) + m) => max ((∑ j' : Fin (d + 1), McG k' j' * y j') + bcG k') 0) (Fin.castAdd m ⟨n + 1, hv⟩)
              = x ⟨n, by omega⟩ from by
            rw [show Fin.castAdd m ⟨n + 1, hv⟩ = (⟨(n : ℕ) + 1, by omega⟩ : Fin ((d + 1) + m)) from Fin.ext rfl]
            exact hYsucc ⟨n, by omega⟩]
          rw [difN (show ¬(((⟨n + 1, hv⟩ : Fin (d + 1)) : ℕ) = 0) from by simp)]
          congr 1
  /- @proof-region region.target-node.session.ebf2a1e50d41fb4a end -/

end Statlib.Imported

