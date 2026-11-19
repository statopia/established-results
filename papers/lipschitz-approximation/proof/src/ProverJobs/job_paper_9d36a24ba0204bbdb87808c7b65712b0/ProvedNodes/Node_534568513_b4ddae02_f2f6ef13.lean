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
theorem statopia_math_node_534568513_b4ddae02 : ∀ (d D : ℕ) (N : Net d D) (hN : N.rho = 0),
    ∃ c : ℝ, ∀ x : Fin d → ℝ, N.eval x = c := by
  /- @proof-region region.target-node.session.67c589f863539089 begin -/
  have h_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    apply Real.sSup_nonneg
    intro c hc
    obtain ⟨x, hx, hc⟩ := hc
    rw [hc]
    exact Real.sqrt_nonneg (∑ i, (∑ j, A i j * x j) ^ 2)
  have h_abs_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (a : ι) (b : κ),
      |A a b| ≤ opNormSpectral A := by
    classical
    intro ι κ _ _ A a b
    have hbdd : BddAbove {c : ℝ | ∃ x : κ → ℝ,
        (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
      refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
      rintro c ⟨x, hx, rfl⟩
      apply Real.sqrt_le_sqrt
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hle : |∑ j, A i j * x j| ≤ ∑ j, |A i j| * |x j| := by
        calc |∑ j, A i j * x j| ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j, |A i j| * |x j| := by
              apply Finset.sum_congr rfl; intro j _; rw [abs_mul]
      have hcs' := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ) (fun j => |A i j|) (fun j => |x j|)
      have h2 : Real.sqrt (∑ j, |A i j| ^ 2) * Real.sqrt (∑ j, |x j| ^ 2)
          = Real.sqrt (∑ j, A i j ^ 2) := by
        rw [show (∑ j, |A i j| ^ 2) = ∑ j, A i j ^ 2 from
              Finset.sum_congr rfl (fun j _ => by rw [sq_abs])]
        rw [show (∑ j, |x j| ^ 2) = ∑ j, x j ^ 2 from
              Finset.sum_congr rfl (fun j _ => by rw [sq_abs])]
        rw [hx, Real.sqrt_one, mul_one]
      have hcs : |∑ j, A i j * x j| ≤ Real.sqrt (∑ j, A i j ^ 2) := by
        calc |∑ j, A i j * x j| ≤ ∑ j, |A i j| * |x j| := hle
          _ ≤ Real.sqrt (∑ j, |A i j| ^ 2) * Real.sqrt (∑ j, |x j| ^ 2) := hcs'
          _ = Real.sqrt (∑ j, A i j ^ 2) := h2
      rw [← sq_abs (∑ j, A i j * x j)]
      have hsq : |∑ j, A i j * x j| ^ 2 ≤ Real.sqrt (∑ j, A i j ^ 2) ^ 2 := by
        nlinarith [hcs, abs_nonneg (∑ j, A i j * x j), Real.sqrt_nonneg (∑ j, A i j ^ 2)]
      rwa [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))] at hsq
    have hinner : ∀ i, (∑ j, A i j * (if j = b then (1:ℝ) else 0)) = A i b := by
      intro i
      have hterm : ∀ j, A i j * (if j = b then (1:ℝ) else 0) = (if b = j then (1:ℝ) else 0) * A i j := by
        intro j
        by_cases h : j = b
        · rw [if_pos h, if_pos h.symm, mul_one, one_mul]
        · rw [if_neg h, if_neg (Ne.symm h), mul_zero, zero_mul]
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      rw [Finset.sum_boole_mul (Finset.univ) (fun j => A i j) b]
      simp
    have hxnorm : (∑ j, (if j = b then (1:ℝ) else 0) ^ 2) = 1 := by
      have hterm : ∀ j, (if j = b then (1:ℝ) else 0) ^ 2 = (if b = j then (1:ℝ) else 0) * (1:ℝ) := by
        intro j
        by_cases h : j = b
        · rw [if_pos h, if_pos h.symm]; ring
        · rw [if_neg h, if_neg (Ne.symm h)]; ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      rw [Finset.sum_boole_mul (Finset.univ) (fun _ => (1:ℝ)) b]
      simp
    have hmemS : Real.sqrt (∑ i, A i b ^ 2) ∈ {c : ℝ | ∃ x : κ → ℝ,
        (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
      refine ⟨fun j => if j = b then (1:ℝ) else 0, hxnorm, ?_⟩
      congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [hinner i]
    have h1 : |A a b| ≤ Real.sqrt (∑ i, A i b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      exact Finset.single_le_sum (fun i _ => sq_nonneg (A i b)) (Finset.mem_univ a)
    calc |A a b| ≤ Real.sqrt (∑ i, A i b ^ 2) := h1
      _ ≤ opNormSpectral A := le_csSup hbdd hmemS
  have singleton_admissible : ∀ {ncols nrows : ℕ} (W : Matrix (Fin nrows) (Fin ncols) ℝ)
      (b : Fin nrows → ℝ) (i : Fin nrows),
      ({i} : Finset (Fin nrows)) ∈ admissibleIdx W b := by
    intro ncols nrows W b i
    unfold admissibleIdx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · rw [Finset.singleton_subset_iff]; exact Finset.mem_univ i
    · intro a ha c hc hac
      rw [Finset.mem_singleton] at ha hc
      exact absurd (ha.trans hc.symm) hac
  have entry : ∀ {nr nc : ℕ} (Irows : Finset (Finset (Fin nr)))
      (Jcols : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
      (∀ i : Fin nr, ∃ I ∈ Irows, i ∈ I) →
      (∀ j : Fin nc, ∃ J ∈ Jcols, j ∈ J) →
      ssnpNorm Irows Jcols W = 0 → W = 0 := by
    intro nr nc Irows Jcols W hrow hcol hnorm
    have hBdd : BddAbove {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
          (fun j : ↥J => (j : Fin nc)))} := by
      have hS : {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
          c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
            (fun j : ↥J => (j : Fin nc)))}
          = ↑((Irows.product Jcols).image (fun p : Finset (Fin nr) × Finset (Fin nc) =>
            opNormSpectral (W.submatrix (fun i : ↥p.1 => (i : Fin nr))
              (fun j : ↥p.2 => (j : Fin nc))))) := by
        ext c
        constructor
        · rintro ⟨I, hI, J, hJ, rfl⟩
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(I, J), Finset.mem_product.mpr ⟨hI, hJ⟩, rfl⟩)
        · intro hc
          rw [Finset.mem_coe, Finset.mem_image] at hc
          obtain ⟨p, hp, rfl⟩ := hc
          obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
          exact ⟨p.1, hp1, p.2, hp2, rfl⟩
      rw [hS]
      exact (Finset.finite_toSet _).bddAbove
    ext i j
    obtain ⟨I, hI, hiI⟩ := hrow i
    obtain ⟨J, hJ, hjJ⟩ := hcol j
    have hmem : opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
        (fun j : ↥J => (j : Fin nc))) ∈ {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
          (fun j : ↥J => (j : Fin nc)))} := ⟨I, hI, J, hJ, rfl⟩
    have h2 : sSup {c : ℝ | ∃ I ∈ Irows, ∃ J ∈ Jcols,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
          (fun j : ↥J => (j : Fin nc)))} = 0 := hnorm
    have hle : opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
        (fun j : ↥J => (j : Fin nc))) ≤ 0 := by
      have h1 := le_csSup hBdd hmem
      rwa [h2] at h1
    have hge : 0 ≤ opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
        (fun j : ↥J => (j : Fin nc))) := h_nonneg _
    have hzero : opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
        (fun j : ↥J => (j : Fin nc))) = 0 := le_antisymm hle hge
    have habs := h_abs_le (W.submatrix (fun i : ↥I => (i : Fin nr))
      (fun j : ↥J => (j : Fin nc))) ⟨i, hiI⟩ ⟨j, hjJ⟩
    rw [hzero] at habs
    have hsub : W.submatrix (fun i : ↥I => (i : Fin nr)) (fun j : ↥J => (j : Fin nc))
        ⟨i, hiI⟩ ⟨j, hjJ⟩ = W i j := rfl
    rw [hsub] at habs
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  suffices main : ∀ (D d : ℕ) (N : Net d D) (I0 : Finset (Finset (Fin d))),
      (∀ j : Fin d, ∃ J ∈ I0, j ∈ J) →
      Net.rhoAux N I0 = 0 → ∃ c : ℝ, ∀ x : Fin d → ℝ, N.eval x = c by
    intro d D N hN
    exact main D d N {(Finset.univ : Finset (Fin d))}
      (fun j => ⟨Finset.univ, Finset.mem_singleton.mpr rfl, Finset.mem_univ j⟩) hN
  intro D
  refine Nat.strongRecOn D ?_
  intro D' ih d N I0 hcover hN
  cases N with
  | base _ W b =>
    have hW : W = 0 := entry {(Finset.univ : Finset (Fin 1))} I0 W
      (fun i => ⟨Finset.univ, Finset.mem_singleton.mpr rfl, Finset.mem_univ i⟩) hcover hN
    refine ⟨b 0, fun x => ?_⟩
    change (∑ j, W 0 j * x j) + b 0 = b 0
    simp [hW]
  | step m W b rest =>
    have hsplit : ssnpNorm (admissibleIdx W b) I0 W * Net.rhoAux rest (admissibleIdx W b) = 0 := hN
    rcases mul_eq_zero.mp hsplit with hs | hrs
    · have hW : W = 0 := entry (admissibleIdx W b) I0 W
          (fun i => ⟨{i}, singleton_admissible W b i, Finset.mem_singleton.mpr rfl⟩) hcover hs
      refine ⟨rest.eval (fun k => max (b k) 0), fun x => ?_⟩
      change rest.eval (fun k => max ((∑ j, W k j * x j) + b k) 0)
        = rest.eval (fun k => max (b k) 0)
      congr 1
      funext k
      have hsum : (∑ j, W k j * x j) = 0 := by simp [hW]
      rw [hsum, zero_add]
    · obtain ⟨c, hc⟩ := ih _ (Nat.lt_succ_self _) m rest (admissibleIdx W b)
          (fun j => ⟨{j}, singleton_admissible W b j, Finset.mem_singleton.mpr rfl⟩) hrs
      refine ⟨c, fun x => ?_⟩
      change rest.eval (fun k => max ((∑ j, W k j * x j) + b k) 0) = c
      exact hc (fun k => max ((∑ j, W k j * x j) + b k) 0)
  /- @proof-region region.target-node.session.67c589f863539089 end -/

end Statlib.Imported

