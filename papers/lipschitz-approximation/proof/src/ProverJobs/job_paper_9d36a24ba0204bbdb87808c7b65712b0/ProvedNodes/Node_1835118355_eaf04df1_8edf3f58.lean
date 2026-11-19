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
theorem statopia_math_node_1835118355_eaf04df1 : ∀ (ns d D : ℕ) (N : Net d D) (E : ℕ) (cont : Net ns E) (γ P : ℝ)
    (hγ : 0 ≤ γ) (hrho : N.rho ≤ 0)
    (hcont : ∀ I0 : Finset (Finset (Fin ns)), cont.rhoAux I0 ≤ P)
    (hP : 0 ≤ P),
    ∃ (E' : ℕ) (A : Net (ns + d) E'),
      E' = E + (D + 1) ∧
      A.width ≤ max cont.width (ns + N.width) ∧
      (∀ (hns : 0 < ns) (y : Fin (ns + d) → ℝ) (v : ℝ),
        (∀ k : Fin ns, 0 ≤ y (Fin.castAdd d k)) →
        0 ≤ y (Fin.castAdd d ⟨0, hns⟩) + v →
        N.eval (fun j : Fin d => y (Fin.natAdd ns j)) = v →
        A.eval y = cont.eval (fun k : Fin ns =>
          if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v
          else y (Fin.castAdd d k))) ∧
      (∀ I0 : Finset (Finset (Fin (ns + d))), A.rhoAux I0 ≤ (1 + γ) * P) := by
  /- @proof-region region.target-node.session.beff767cd6aa03d2 begin -/
  intro ns d D N E cont gamma P hgamma hrho hcont hP
  have hconst : ∃ c : ℝ, ∀ x : Fin d → ℝ, N.eval x = c := by
    have opNorm_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ), 0 ≤ opNormSpectral A := by
      intro ι κ _ _ A
      unfold opNormSpectral
      apply Real.sSup_nonneg
      rintro c ⟨x, hx, rfl⟩
      exact Real.sqrt_nonneg _
    have opNorm_bdd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
        BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
      intro ι κ _ _ A
      refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
      rintro c ⟨x, hx, rfl⟩
      apply Real.sqrt_le_sqrt
      calc ∑ i, (∑ j, A i j * x j) ^ 2
          ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ = ∑ i, (∑ j, A i j ^ 2) * 1 := by rw [hx]
        _ = ∑ i, ∑ j, A i j ^ 2 := by simp
    have opNorm_entry : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
        opNormSpectral A = 0 → ∀ i j, A i j = 0 := by
      intro ι κ _ _ A h0 i j
      classical
      set x : κ → ℝ := fun k => if k = j then 1 else 0 with hxdef
      have hxsum : ∑ k, x k ^ 2 = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [hxdef]
        · intro k _ hkj; simp [hxdef, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hle : Real.sqrt (∑ i', (∑ k, A i' k * x k) ^ 2) ≤ opNormSpectral A := by
        rw [opNormSpectral]
        exact le_csSup (opNorm_bdd A) ⟨x, hxsum, rfl⟩
      rw [h0] at hle
      have hnn : (0:ℝ) ≤ ∑ i', (∑ k, A i' k * x k) ^ 2 := Finset.sum_nonneg (fun i' _ => sq_nonneg _)
      have hsum0 : ∑ i', (∑ k, A i' k * x k) ^ 2 = 0 := by
        have hsqrt : Real.sqrt (∑ i', (∑ k, A i' k * x k) ^ 2) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
        rw [← Real.sq_sqrt hnn, hsqrt]; ring
      have hterm_le : (∑ k, A i k * x k) ^ 2 ≤ ∑ i', (∑ k, A i' k * x k) ^ 2 :=
        Finset.single_le_sum (fun i' _ => sq_nonneg (∑ k, A i' k * x k)) (Finset.mem_univ i)
      have hterm : (∑ k, A i k * x k) ^ 2 = 0 := by
        rw [hsum0] at hterm_le
        exact le_antisymm hterm_le (sq_nonneg _)
      have hz : ∑ k, A i k * x k = 0 := by
        rw [sq] at hterm
        exact mul_self_eq_zero.mp hterm
      have hcol : ∑ k, A i k * x k = A i j := by
        rw [Finset.sum_eq_single j]
        · simp [hxdef]
        · intro k _ hkj; simp [hxdef, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hcol] at hz
      exact hz
    have ssnp_nonneg : ∀ {nc nr : ℕ} (Irows : Finset (Finset (Fin nr))) (Jcols : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
        0 ≤ ssnpNorm Irows Jcols W := by
      intro nc nr Irows Jcols W
      unfold ssnpNorm
      apply Real.sSup_nonneg
      rintro c ⟨I, hI, J, hJ, rfl⟩
      exact opNorm_nonneg _
    have ssnp_bdd : ∀ {nc nr : ℕ} (Irows : Finset (Finset (Fin nr))) (Jcols : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
        BddAbove {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols, c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc)))} := by
      intro nc nr Irows Jcols W
      refine ⟨∑ I ∈ Irows, ∑ J ∈ Jcols, opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc))), ?_⟩
      rintro c ⟨I, hI, J, hJ, rfl⟩
      have hin : ∀ I' ∈ Irows, (0:ℝ) ≤ ∑ J' ∈ Jcols, opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin nr)) (fun j : ↥J' => (j : Fin nc))) :=
        fun I' _ => Finset.sum_nonneg (fun J' _ => opNorm_nonneg _)
      calc opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc)))
          ≤ ∑ J' ∈ Jcols, opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J' => (j : Fin nc))) :=
            Finset.single_le_sum (fun (J' : Finset (Fin nc)) _ => opNorm_nonneg (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J' => (j : Fin nc)))) hJ
        _ ≤ ∑ I' ∈ Irows, ∑ J' ∈ Jcols, opNormSpectral (W.submatrix (fun i : ↥I' => (i : Fin nr)) (fun j : ↥J' => (j : Fin nc))) :=
            Finset.single_le_sum hin hI
    have ssnp_factor_zero : ∀ {nc nr : ℕ} (Irows : Finset (Finset (Fin nr))) (Jcols : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
        ssnpNorm Irows Jcols W = 0 → ∀ I ∈ Irows, ∀ J ∈ Jcols, opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc))) = 0 := by
      intro nc nr Irows Jcols W h0 I hI J hJ
      have hmem : opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc))) ∈
          {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols, c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc)))} :=
        ⟨I, hI, J, hJ, rfl⟩
      have hle : opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc))) ≤ ssnpNorm Irows Jcols W := by
        unfold ssnpNorm
        exact le_csSup (ssnp_bdd Irows Jcols W) hmem
      rw [h0] at hle
      exact le_antisymm hle (opNorm_nonneg _)
    have adm_singleton : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ) (b : Fin nrows → ℝ) (i : Fin nrows),
        ({i} : Finset (Fin nrows)) ∈ admissibleIdx W b := by
      intro ncols nrows W b i
      classical
      unfold admissibleIdx
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_powerset]
        exact Finset.singleton_subset_iff.mpr (Finset.mem_univ i)
      · intro a ha c hc hac
        rw [Finset.mem_singleton] at ha hc
        exact absurd (ha.trans hc.symm) hac
    have h_nonneg : ∀ (d D : ℕ) (M : Net d D) (I0 : Finset (Finset (Fin d))), 0 ≤ M.rhoAux I0 := by
      intro d D M
      induction M with
      | base dd W b =>
        intro I0
        exact ssnp_nonneg {(Finset.univ : Finset (Fin 1))} I0 W
      | step m W b rest ih =>
        intro I0
        exact mul_nonneg (ssnp_nonneg (admissibleIdx W b) I0 W) (ih (admissibleIdx W b))
    have h_main : ∀ (d D : ℕ) (M : Net d D) (I0 : Finset (Finset (Fin d))),
        (Finset.univ ∈ I0 ∨ ∀ i, ({i} : Finset (Fin d)) ∈ I0) → M.rhoAux I0 = 0 → ∃ c, ∀ x, M.eval x = c := by
      intro d D M
      induction M with
      | base dd W b =>
        intro I0 hinv h0
        have hW0 : ∀ j : Fin dd, W 0 j = 0 := by
          intro j
          have hJ : ∃ J ∈ I0, j ∈ J := by
            rcases hinv with huniv | hall
            · exact ⟨Finset.univ, huniv, Finset.mem_univ j⟩
            · exact ⟨{j}, hall j, Finset.mem_singleton_self j⟩
          obtain ⟨J, hJ, hjJ⟩ := hJ
          have hsub : opNormSpectral (W.submatrix (fun a : ↥(Finset.univ : Finset (Fin 1)) => (a : Fin 1)) (fun k : ↥J => (k : Fin dd))) = 0 :=
            ssnp_factor_zero _ _ W h0 Finset.univ (Finset.mem_singleton_self _) J hJ
          have hentry := opNorm_entry (W.submatrix (fun a : ↥(Finset.univ : Finset (Fin 1)) => (a : Fin 1)) (fun k : ↥J => (k : Fin dd))) hsub ⟨0, Finset.mem_univ _⟩ ⟨j, hjJ⟩
          simpa using hentry
        refine ⟨b 0, ?_⟩
        intro x
        change (∑ j, W 0 j * x j) + b 0 = b 0
        simp [hW0]
      | step m W b rest ih =>
        intro I0 hinv h0
        have hadm_sing : ∀ i, ({i} : Finset (Fin m)) ∈ admissibleIdx W b := fun i => adm_singleton W b i
        have h0' : ssnpNorm (admissibleIdx W b) I0 W * rest.rhoAux (admissibleIdx W b) = 0 := h0
        rcases mul_eq_zero.mp h0' with hs | hr
        · have hW0 : ∀ i j, W i j = 0 := by
            intro i j
            have hJ : ∃ J ∈ I0, j ∈ J := by
              rcases hinv with huniv | hall
              · exact ⟨Finset.univ, huniv, Finset.mem_univ j⟩
              · exact ⟨{j}, hall j, Finset.mem_singleton_self j⟩
            obtain ⟨J, hJ, hjJ⟩ := hJ
            have hsub : opNormSpectral (W.submatrix (fun a : ↥({i} : Finset (Fin m)) => (a : Fin m)) (fun k : ↥J => k.val)) = 0 :=
              ssnp_factor_zero (admissibleIdx W b) I0 W hs {i} (hadm_sing i) J hJ
            have hentry := opNorm_entry (W.submatrix (fun a : ↥({i} : Finset (Fin m)) => (a : Fin m)) (fun k : ↥J => k.val)) hsub ⟨i, Finset.mem_singleton_self i⟩ ⟨j, hjJ⟩
            simpa using hentry
          refine ⟨rest.eval (fun k => max (b k) 0), ?_⟩
          intro x
          change rest.eval (fun k => max ((∑ j, W k j * x j) + b k) 0) = rest.eval (fun k => max (b k) 0)
          congr 1
          funext k
          rw [Finset.sum_eq_zero (fun j _ => by rw [hW0 k j, zero_mul])]
          simp
        · have hinv' : Finset.univ ∈ admissibleIdx W b ∨ ∀ i, ({i} : Finset (Fin m)) ∈ admissibleIdx W b := Or.inr hadm_sing
          obtain ⟨c, hc⟩ := ih (admissibleIdx W b) hinv' hr
          refine ⟨c, ?_⟩
          intro x
          change rest.eval (fun k => max ((∑ j, W k j * x j) + b k) 0) = c
          exact hc _
    have h2 : N.rhoAux {(Finset.univ : Finset (Fin d))} ≤ 0 := hrho
    exact h_main d D N {(Finset.univ : Finset (Fin d))} (Or.inl (Finset.mem_singleton_self _))
      (le_antisymm h2 (h_nonneg d D N _))
  obtain ⟨c₀, hc₀⟩ := hconst
  have hpad : ∃ (A : Net (ns + d) (E + D + 1)),
      A.width ≤ max cont.width (ns + N.width) ∧
      (∀ (hns : 0 < ns) (y : Fin (ns + d) → ℝ) (v : ℝ),
        (∀ k : Fin ns, 0 ≤ y (Fin.castAdd d k)) →
        0 ≤ y (Fin.castAdd d ⟨0, hns⟩) + v →
        N.eval (fun j : Fin d => y (Fin.natAdd ns j)) = v →
        A.eval y = cont.eval (fun k : Fin ns =>
          if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d k))) ∧
      (∀ I0 : Finset (Finset (Fin (ns + d))), A.rhoAux I0 ≤ (1 + gamma) * P) := by
    have hNWd : d ≤ N.width := by
      have key : ∀ (d D : ℕ) (M : Net d D), d ≤ M.width := by
        intro d D M
        induction M with
        | base dd W b => exact le_max_left _ _
        | step m W b rest ih => exact le_max_left _ _
      exact key d D N
    have hNW1 : 1 ≤ N.width := by
      have key : ∀ (d D : ℕ) (M : Net d D), 1 ≤ M.width := by
        intro d D M
        induction M with
        | base dd W b => exact le_max_right _ _
        | step m W b rest ih => exact le_trans ih (le_max_right _ _)
      exact key d D N
    have opNorm_le_one : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℝ),
        (∀ i j, M i j = 0 ∨ M i j = 1) →
        (∀ i, ∑ j, M i j ≤ 1) → (∀ j, ∑ i, M i j ≤ 1) → opNormSpectral M ≤ 1 := by
      intro ι κ _ _ M h01 hrow hcol
      unfold opNormSpectral
      apply Real.sSup_le
      · rintro c ⟨x, hx, rfl⟩
        have hrowcs : ∀ i, (∑ j, M i j * x j) ^ 2 ≤ (∑ j, M i j) * (∑ j, M i j * x j ^ 2) := by
          intro i
          exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul (s := Finset.univ)
            (r := fun j => M i j * x j) (f := fun j => M i j) (g := fun j => M i j * x j ^ 2)
            (fun j _ => by rcases h01 i j with h | h <;> simp only [h, zero_mul, one_mul] <;> positivity)
            (fun j _ => by rcases h01 i j with h | h <;> simp only [h, zero_mul, one_mul] <;> positivity)
            (fun j _ => by rcases h01 i j with h | h <;> simp only [h] <;> ring)
        have hbound : ∑ i, (∑ j, M i j * x j) ^ 2 ≤ 1 := by
          calc ∑ i, (∑ j, M i j * x j) ^ 2
              ≤ ∑ i, (∑ j, M i j) * (∑ j, M i j * x j ^ 2) := Finset.sum_le_sum (fun i _ => hrowcs i)
            _ ≤ ∑ i, 1 * (∑ j, M i j * x j ^ 2) := by
                apply Finset.sum_le_sum
                intro i _
                exact mul_le_mul_of_nonneg_right (hrow i)
                  (Finset.sum_nonneg (fun j _ => by rcases h01 i j with h | h <;> simp only [h, zero_mul, one_mul] <;> positivity))
            _ = ∑ i, ∑ j, M i j * x j ^ 2 := by simp
            _ = ∑ j, (∑ i, M i j) * x j ^ 2 := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro j _
                rw [Finset.sum_mul]
            _ ≤ ∑ j, 1 * x j ^ 2 := by
                apply Finset.sum_le_sum
                intro j _
                exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
            _ = 1 := by simp only [one_mul]; exact hx
        calc Real.sqrt (∑ i, (∑ j, M i j * x j) ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hbound
          _ = 1 := Real.sqrt_one
      · exact zero_le_one
    have ssnp_le_one : ∀ {nc nr : ℕ} (Irows : Finset (Finset (Fin nr))) (Jcols : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
        (∀ I ∈ Irows, ∀ J ∈ Jcols, opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc))) ≤ 1) →
        ssnpNorm Irows Jcols W ≤ 1 := by
      intro nc nr Irows Jcols W h
      unfold ssnpNorm
      apply Real.sSup_le
      · rintro c ⟨I, hI, J, hJ, rfl⟩
        exact h I hI J hJ
      · norm_num
    have aux : ∀ k : ℕ, ∃ Q : Net ns (E + k),
        Q.width ≤ max cont.width ns ∧
        (∀ z : Fin ns → ℝ, (∀ i, 0 ≤ z i) → Q.eval z = cont.eval z) ∧
        (∀ I : Finset (Finset (Fin ns)), Q.rhoAux I ≤ P) := by
      intro k
      induction k with
      | zero =>
        refine ⟨cont, le_max_left _ _, ?_, ?_⟩
        · intro z _; rfl
        · intro I; exact hcont I
      | succ k ih =>
        obtain ⟨Q, hw, hev, hr⟩ := ih
        refine ⟨Net.step ns (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ)) Q, ?_, ?_, ?_⟩
        · show max ns Q.width ≤ max cont.width ns
          omega
        · intro z hz
          change Q.eval (fun i => max ((∑ j, (1 : Matrix (Fin ns) (Fin ns) ℝ) i j * z j) + 0) 0) = cont.eval z
          have harg : (fun i => max ((∑ j, (1 : Matrix (Fin ns) (Fin ns) ℝ) i j * z j) + 0) 0) = z := by
            funext i
            have hone : (∑ j, (1 : Matrix (Fin ns) (Fin ns) ℝ) i j * z j) = z i := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; rw [Matrix.one_apply, if_neg (fun h => hji h.symm), zero_mul]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [hone, add_zero, max_eq_left (hz i)]
          rw [harg]
          exact hev z hz
        · intro I
          have hid : ∀ (I' J' : Finset (Fin ns)),
              opNormSpectral ((1 : Matrix (Fin ns) (Fin ns) ℝ).submatrix (fun i : ↥I' => (i : Fin ns)) (fun j : ↥J' => (j : Fin ns))) ≤ 1 := by
            intro I' J'
            apply opNorm_le_one
            · intro i j
              simp only [Matrix.submatrix_apply, Matrix.one_apply]
              by_cases h : (↑i : Fin ns) = (↑j : Fin ns)
              · exact Or.inr (by simp [h])
              · exact Or.inl (by simp [h])
            · intro i
              simp only [Matrix.submatrix_apply, Matrix.one_apply]
              rw [Finset.sum_boole]
              have hc : ((Finset.univ : Finset ↥J').filter (fun (j : ↥J') => (↑i : Fin ns) = (↑j : Fin ns))).card ≤ 1 := by
                rw [Finset.card_le_one]
                intro a ha b hb
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                exact Subtype.ext (ha.symm.trans hb)
              exact_mod_cast hc
            · intro j
              simp only [Matrix.submatrix_apply, Matrix.one_apply]
              rw [Finset.sum_boole]
              have hc : ((Finset.univ : Finset ↥I').filter (fun (i : ↥I') => (↑i : Fin ns) = (↑j : Fin ns))).card ≤ 1 := by
                rw [Finset.card_le_one]
                intro a ha b hb
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
                exact Subtype.ext (ha.trans hb.symm)
              exact_mod_cast hc
          have hs_le : ssnpNorm (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) I (1 : Matrix (Fin ns) (Fin ns) ℝ) ≤ 1 :=
            ssnp_le_one _ _ _ (fun I' _ J' _ => hid I' J')
          have hrQ : Q.rhoAux (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) ≤ P := hr _
          show ssnpNorm (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) I (1 : Matrix (Fin ns) (Fin ns) ℝ)
              * Q.rhoAux (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) ≤ P
          by_cases hrpos : 0 ≤ Q.rhoAux (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ)))
          · calc ssnpNorm (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) I (1 : Matrix (Fin ns) (Fin ns) ℝ)
                * Q.rhoAux (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ)))
                ≤ 1 * Q.rhoAux (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) := mul_le_mul_of_nonneg_right hs_le hrpos
              _ = Q.rhoAux (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) := one_mul _
              _ ≤ P := hrQ
          · push_neg at hrpos
            have hs_nn : 0 ≤ ssnpNorm (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) I (1 : Matrix (Fin ns) (Fin ns) ℝ) := by
              unfold ssnpNorm
              apply Real.sSup_nonneg
              rintro c ⟨I', _, J', _, rfl⟩
              unfold opNormSpectral
              apply Real.sSup_nonneg
              rintro d ⟨x, _, rfl⟩
              exact Real.sqrt_nonneg _
            calc ssnpNorm (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ))) I (1 : Matrix (Fin ns) (Fin ns) ℝ)
                * Q.rhoAux (admissibleIdx (1 : Matrix (Fin ns) (Fin ns) ℝ) (fun _ => (0:ℝ)))
                ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_nn (le_of_lt hrpos)
              _ ≤ P := hP
    obtain ⟨padD, hwP, hevP, hrP⟩ := aux D
    let Wr : Matrix (Fin ns) (Fin (ns + d)) ℝ := Matrix.of fun i j => if j = Fin.castAdd d i then (1:ℝ) else 0
    let br : Fin ns → ℝ := fun i => if (i:ℕ) = 0 then c₀ else 0
    refine ⟨Net.step ns Wr br padD, ?_, ?_, ?_⟩
    · show max (ns + d) padD.width ≤ max cont.width (ns + N.width)
      omega
    · intro hns y v hy hposv hveq
      have hvc : v = c₀ := hveq.symm.trans (hc₀ _)
      have hWr : ∀ i : Fin ns, (∑ j, Wr i j * y j) = y (Fin.castAdd d i) := by
        intro i
        have hcongr : (∑ j, Wr i j * y j) = ∑ j, (if j = Fin.castAdd d i then (1:ℝ) else 0) * y j := by
          apply Finset.sum_congr rfl
          intro j _
          rfl
        rw [hcongr, Finset.sum_eq_single (Fin.castAdd d i) (fun j _ hji => by rw [if_neg hji, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        simp
      have hbr : ∀ i : Fin ns, br i = if i = ⟨0, hns⟩ then c₀ else 0 := by
        intro i
        show (if (i:ℕ) = 0 then c₀ else 0) = if i = ⟨0, hns⟩ then c₀ else 0
        by_cases hi : i = ⟨0, hns⟩
        · subst hi; simp
        · have hval : (i:ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
          rw [if_neg hi, if_neg hval]
      have harg : (fun i : Fin ns => max ((∑ j, Wr i j * y j) + br i) 0) = (fun k : Fin ns => if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d k)) := by
        funext i
        show max ((∑ j, Wr i j * y j) + br i) 0 = (if i = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d i))
        rw [hWr i, hbr i]
        by_cases hi : i = ⟨0, hns⟩
        · subst hi
          rw [if_pos rfl, if_pos rfl, ← hvc]
          exact max_eq_left hposv
        · rw [if_neg hi, if_neg hi, add_zero]
          exact max_eq_left (hy i)
      change padD.eval (fun i => max ((∑ j, Wr i j * y j) + br i) 0) = cont.eval (fun k => if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d k))
      rw [harg]
      exact hevP (fun k : Fin ns => if k = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d k)) (by
        intro i
        change 0 ≤ (if i = ⟨0, hns⟩ then y (Fin.castAdd d ⟨0, hns⟩) + v else y (Fin.castAdd d i))
        by_cases hi : i = ⟨0, hns⟩
        · rw [if_pos hi]; exact hposv
        · rw [if_neg hi]; exact hy i)
    · intro I0
      have castAdd_inj : ∀ (a b : Fin ns), Fin.castAdd d a = Fin.castAdd d b → a = b := by
        intro a b h
        have hv : Fin.val (Fin.castAdd d a) = Fin.val (Fin.castAdd d b) := congrArg Fin.val h
        exact Fin.ext (by simpa using hv)
      have hid_Wr : ∀ (I' : Finset (Fin ns)) (J' : Finset (Fin (ns + d))),
          opNormSpectral (Wr.submatrix (fun i : ↥I' => (i : Fin ns)) (fun j : ↥J' => (j : Fin (ns + d)))) ≤ 1 := by
        intro I' J'
        apply opNorm_le_one
        · intro i j
          simp only [Matrix.submatrix_apply]
          change (if (↑j : Fin (ns + d)) = Fin.castAdd d (↑i) then (1:ℝ) else 0) = 0 ∨ (if (↑j : Fin (ns + d)) = Fin.castAdd d (↑i) then (1:ℝ) else 0) = 1
          by_cases h : (↑j : Fin (ns + d)) = Fin.castAdd d (↑i)
          · exact Or.inr (by simp [h])
          · exact Or.inl (by simp [h])
        · intro i
          have hsum : ∑ j : ↥J', Wr.submatrix (fun i : ↥I' => (i : Fin ns)) (fun j : ↥J' => (j : Fin (ns + d))) i j = ∑ j : ↥J', (if (↑j : Fin (ns + d)) = Fin.castAdd d (↑i) then (1:ℝ) else 0) :=
            Finset.sum_congr rfl (fun j _ => rfl)
          rw [hsum, Finset.sum_boole]
          have hc : ((Finset.univ : Finset ↥J').filter (fun (j : ↥J') => (↑j : Fin (ns + d)) = Fin.castAdd d (↑i))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Subtype.ext (ha.trans hb.symm)
          exact_mod_cast hc
        · intro j
          have hsum : ∑ i : ↥I', Wr.submatrix (fun i : ↥I' => (i : Fin ns)) (fun j : ↥J' => (j : Fin (ns + d))) i j = ∑ i : ↥I', (if (↑j : Fin (ns + d)) = Fin.castAdd d (↑i) then (1:ℝ) else 0) :=
            Finset.sum_congr rfl (fun i _ => rfl)
          rw [hsum, Finset.sum_boole]
          have hc : ((Finset.univ : Finset ↥I').filter (fun (i : ↥I') => (↑j : Fin (ns + d)) = Fin.castAdd d (↑i))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            exact Subtype.ext (castAdd_inj (↑a) (↑b) (ha.symm.trans hb))
          exact_mod_cast hc
      have hs_le : ssnpNorm (admissibleIdx Wr br) I0 Wr ≤ 1 :=
        ssnp_le_one _ _ _ (fun I' _ J' _ => hid_Wr I' J')
      have hrpad : padD.rhoAux (admissibleIdx Wr br) ≤ P := hrP _
      show ssnpNorm (admissibleIdx Wr br) I0 Wr * padD.rhoAux (admissibleIdx Wr br) ≤ (1 + gamma) * P
      have hs_nn : 0 ≤ ssnpNorm (admissibleIdx Wr br) I0 Wr := by
        unfold ssnpNorm
        apply Real.sSup_nonneg
        rintro c ⟨I', _, J', _, rfl⟩
        unfold opNormSpectral
        apply Real.sSup_nonneg
        rintro c2 ⟨x, _, rfl⟩
        exact Real.sqrt_nonneg _
      have hprod : ssnpNorm (admissibleIdx Wr br) I0 Wr * padD.rhoAux (admissibleIdx Wr br) ≤ P := by
        by_cases hp : 0 ≤ padD.rhoAux (admissibleIdx Wr br)
        · calc ssnpNorm (admissibleIdx Wr br) I0 Wr * padD.rhoAux (admissibleIdx Wr br)
              ≤ 1 * padD.rhoAux (admissibleIdx Wr br) := mul_le_mul_of_nonneg_right hs_le hp
            _ = padD.rhoAux (admissibleIdx Wr br) := one_mul _
            _ ≤ P := hrpad
        · push_neg at hp
          calc ssnpNorm (admissibleIdx Wr br) I0 Wr * padD.rhoAux (admissibleIdx Wr br)
              ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_nn (le_of_lt hp)
            _ ≤ P := hP
      calc ssnpNorm (admissibleIdx Wr br) I0 Wr * padD.rhoAux (admissibleIdx Wr br)
          ≤ P := hprod
        _ ≤ (1 + gamma) * P := by
            calc P = 1 * P := (one_mul P).symm
              _ ≤ (1 + gamma) * P := mul_le_mul_of_nonneg_right (by linarith) hP
  obtain ⟨A, hw, hev, hr⟩ := hpad
  exact ⟨E + D + 1, A, rfl, hw, hev, hr⟩
  /- @proof-region region.target-node.session.beff767cd6aa03d2 end -/

end Statlib.Imported

