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
theorem statopia_math_node_378375295_79099a67 : ∀ (d : ℕ) (W : Matrix (Fin 1) (Fin d) ℝ),
    opNormSpectral (Matrix.of fun (r c : Fin (d + 1)) =>
        if h : (r : ℕ) = 0 then
          (if h2 : (c : ℕ) = 0 then (1 : ℝ) else W 0 ⟨(c : ℕ) - 1, by omega⟩)
        else if h3 : (c : ℕ) = (r : ℕ) then 1 else 0) ≤
      1 + ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} W := by
  /- @proof-region region.target-node.session.6041bb52bd80586d begin -/
  intro d W
  classical
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun (r c : Fin (d + 1)) =>
      if h : (r : ℕ) = 0 then
        (if h2 : (c : ℕ) = 0 then (1 : ℝ) else W 0 ⟨(c : ℕ) - 1, by omega⟩)
      else if h3 : (c : ℕ) = (r : ℕ) then 1 else 0 with hM
  set ρ : ℝ := ssnpNorm {(Finset.univ : Finset (Fin 1))} {(Finset.univ : Finset (Fin d))} W with hρ
  have opNorm_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    apply Real.sSup_nonneg
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hρ_nonneg : 0 ≤ ρ := by
    rw [hρ]
    apply Real.sSup_nonneg
    rintro c ⟨I, hI, J, hJ, rfl⟩
    apply Real.sSup_nonneg
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_nonneg _
  have hbdd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ,
        (∑ j, x j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ _ _ A
    refine ⟨Real.sqrt (∑ i, ∑ j, (A i j) ^ 2), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun j => A i j) (fun j => x j)
    have hx' : (∑ j ∈ (Finset.univ : Finset κ), x j ^ 2) = 1 := by simpa using hx
    rw [hx', mul_one] at h
    simpa using h
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro ι κ _ _ A x hx
    have hmem : Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ∈ {c : ℝ | ∃ y : κ → ℝ,
        (∑ j, y j ^ 2) = 1 ∧ c = Real.sqrt (∑ i, (∑ j, A i j * y j) ^ 2)} := ⟨x, hx, rfl⟩
    exact (Real.isLUB_sSup ⟨_, hmem⟩ (hbdd A)).1 hmem
  set W' : Matrix (↥(Finset.univ : Finset (Fin 1))) (↥(Finset.univ : Finset (Fin d))) ℝ :=
    W.submatrix (fun i => (i : Fin 1)) (fun j => (j : Fin d)) with hW'
  have hb_ssnp : BddAbove {c : ℝ |
      ∃ I ∈ ({(Finset.univ : Finset (Fin 1))} : Finset (Finset (Fin 1))),
      ∃ J ∈ ({(Finset.univ : Finset (Fin d))} : Finset (Finset (Fin d))),
      c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin 1)) (fun j : ↥J => (j : Fin d)))} := by
    refine ⟨opNormSpectral W', ?_⟩
    rintro c ⟨I, hI, J, hJ, rfl⟩
    rw [Finset.mem_singleton] at hI hJ
    subst hI
    subst hJ
    simp [hW']
  have hW'mem : opNormSpectral W' ∈ {c : ℝ |
      ∃ I ∈ ({(Finset.univ : Finset (Fin 1))} : Finset (Finset (Fin 1))),
      ∃ J ∈ ({(Finset.univ : Finset (Fin d))} : Finset (Finset (Fin d))),
      c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin 1)) (fun j : ↥J => (j : Fin d)))} := by
    refine ⟨Finset.univ, by simp, Finset.univ, by simp, ?_⟩
    simp [hW']
  have hW'le : opNormSpectral W' ≤ ρ := by
    rw [hρ]
    exact (Real.isLUB_sSup ⟨opNormSpectral W', hW'mem⟩ hb_ssnp).1 hW'mem
  have hreindex : ∀ (f : Fin d → ℝ),
      (∑ j : ↥(Finset.univ : Finset (Fin d)), f (↑j)) = ∑ j : Fin d, f j := by
    intro f
    rw [Finset.univ_eq_attach (Finset.univ : Finset (Fin d))]
    exact Finset.sum_attach (Finset.univ : Finset (Fin d)) f
  have hrow : ∀ v : Fin d → ℝ,
      (∑ j : Fin d, W 0 j * v j) ^ 2 ≤ ρ ^ 2 * ∑ j : Fin d, v j ^ 2 := by
    have hS_le : (∑ j : Fin d, (W 0 j) ^ 2) ≤ ρ ^ 2 := by
      set S : ℝ := ∑ j : Fin d, (W 0 j) ^ 2 with hS
      have hSnn : 0 ≤ S := by
        rw [hS]
        exact Finset.sum_nonneg (fun j _ => by positivity)
      set s : ℝ := Real.sqrt S with hs
      have hsnn : 0 ≤ s := Real.sqrt_nonneg S
      have hssq : s ^ 2 = S := Real.sq_sqrt hSnn
      by_cases hs0 : s = 0
      · rw [← hssq, hs0]
        simpa using sq_nonneg ρ
      · set u : ↥(Finset.univ : Finset (Fin d)) → ℝ := fun j => W 0 (↑j) / s with hu
        have hu2 : ∀ j : ↥(Finset.univ : Finset (Fin d)), (u j) ^ 2 = (W 0 (↑j)) ^ 2 / s ^ 2 := by
          intro j
          simp only [hu]
          exact div_pow (W 0 (↑j)) s 2
        have hy : (∑ j : ↥(Finset.univ : Finset (Fin d)), (u j) ^ 2) = 1 := by
          rw [Finset.sum_congr rfl (fun j _ => hu2 j)]
          rw [← Finset.sum_div]
          rw [hreindex (fun j => (W 0 j) ^ 2), ← hS, ← hssq]
          exact div_self (by simpa [pow_two] using mul_ne_zero hs0 hs0)
        have hin : (∑ j : ↥(Finset.univ : Finset (Fin d)),
            W' (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1))) j * u j) = s := by
          have h1 : ∀ j : ↥(Finset.univ : Finset (Fin d)),
              W' (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1))) j * u j
                = (W 0 (↑j)) ^ 2 / s := by
            intro j
            have hWij :
                W' (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1))) j = W 0 (↑j) := by
              rw [hW', Matrix.submatrix_apply]
            rw [hWij]
            simp only [hu, div_eq_mul_inv]
            ring
          rw [Finset.sum_congr rfl (fun j _ => h1 j)]
          rw [← Finset.sum_div]
          rw [hreindex (fun j => (W 0 j) ^ 2), ← hS, ← hssq]
          field_simp
        have huniv_sing : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 1))) =
            {(⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1)))} := by
          rw [Finset.eq_singleton_iff_unique_mem]
          refine ⟨Finset.mem_univ _, ?_⟩
          intro x _
          apply Subtype.ext
          apply Fin.ext
          have hx := x.1.isLt
          omega
        have hsum_sing : (∑ i : ↥(Finset.univ : Finset (Fin 1)),
            (∑ j : ↥(Finset.univ : Finset (Fin d)), W' i j * u j) ^ 2)
            = (∑ j : ↥(Finset.univ : Finset (Fin d)),
                W' (⟨0, Finset.mem_univ 0⟩ : ↥(Finset.univ : Finset (Fin 1))) j * u j) ^ 2 := by
          rw [huniv_sing]
          simp
        have hsqrt : Real.sqrt (∑ i : ↥(Finset.univ : Finset (Fin 1)),
            (∑ j : ↥(Finset.univ : Finset (Fin d)), W' i j * u j) ^ 2) = s := by
          have h1 := hsum_sing.trans (congrArg (fun t => t ^ 2) hin)
          rw [h1]
          exact Real.sqrt_sq hsnn
        have hs_le : s ≤ ρ := by
          have h1 : s ≤ opNormSpectral W' := by
            rw [← hsqrt]
            exact hle W' u hy
          exact le_trans h1 hW'le
        rw [← hssq]
        have h2 := mul_le_mul hs_le hs_le hsnn (le_trans hsnn hs_le)
        simpa [pow_two] using h2
    intro v
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun j => W 0 j) (fun j => v j)
    have hv : (0 : ℝ) ≤ ∑ j ∈ (Finset.univ : Finset (Fin d)), v j ^ 2 :=
      Finset.sum_nonneg (fun j _ => by positivity)
    calc (∑ j : Fin d, W 0 j * v j) ^ 2
        ≤ (∑ j : Fin d, (W 0 j) ^ 2) * ∑ j : Fin d, v j ^ 2 := h
      _ ≤ ρ ^ 2 * ∑ j : Fin d, v j ^ 2 := mul_le_mul_of_nonneg_right hS_le hv
  apply Real.sSup_le
  · rintro c ⟨z, hz, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ℝ, (∑ j : Fin d, W 0 j * z (Fin.succ j)) = w := ⟨_, rfl⟩
    obtain ⟨a, ha⟩ : ∃ a : ℝ, z 0 = a := ⟨_, rfl⟩
    obtain ⟨U, hU⟩ : ∃ U : ℝ, (∑ i : Fin d, (z (Fin.succ i)) ^ 2) = U := ⟨_, rfl⟩
    have h0 : ((0 : Fin (d + 1)) : ℕ) = 0 := rfl
    have hM00 : M 0 0 = 1 := by
      rw [hM, Matrix.of_apply, dif_pos h0, dif_pos h0]
    have hM0s : ∀ j : Fin d, M 0 (Fin.succ j) = W 0 j := by
      intro j
      have hv : ((Fin.succ j : Fin (d + 1)) : ℕ) = (j : ℕ) + 1 := rfl
      have hj0 : ((Fin.succ j : Fin (d + 1)) : ℕ) ≠ 0 := by omega
      have hfin : (⟨((Fin.succ j : Fin (d + 1)) : ℕ) - 1, by omega⟩ : Fin d) = j := by
        apply Fin.ext
        simp
      rw [hM, Matrix.of_apply, dif_pos h0, dif_neg hj0]
      exact congrArg (W 0) hfin
    have hMs0 : ∀ i : Fin d, M (Fin.succ i) 0 = 0 := by
      intro i
      have hv : ((Fin.succ i : Fin (d + 1)) : ℕ) = (i : ℕ) + 1 := rfl
      have hi0 : ((Fin.succ i : Fin (d + 1)) : ℕ) ≠ 0 := by omega
      have hni : ¬ (((0 : Fin (d + 1)) : ℕ) = ((Fin.succ i : Fin (d + 1)) : ℕ)) := by omega
      rw [hM, Matrix.of_apply, dif_neg hi0, dif_neg hni]
    have hMss : ∀ i j : Fin d, M (Fin.succ i) (Fin.succ j) = if i = j then (1 : ℝ) else 0 := by
      intro i j
      by_cases h : i = j
      · subst h
        rw [hM, Matrix.of_apply, dif_neg (by
          have hv : ((Fin.succ i : Fin (d + 1)) : ℕ) = (i : ℕ) + 1 := rfl
          omega)]
        rw [dif_pos rfl]
        simp
      · rw [hM, Matrix.of_apply, dif_neg (by
          have hv : ((Fin.succ i : Fin (d + 1)) : ℕ) = (i : ℕ) + 1 := rfl
          omega)]
        rw [dif_neg (by
          intro hh
          apply h
          apply Fin.ext
          have hh' : (i : ℕ) + 1 = (j : ℕ) + 1 := hh.symm
          omega)]
        simp [h]
    have hrow0 : (∑ j : Fin (d + 1), M 0 j * z j) = a + w := by
      rw [Fin.sum_univ_succ]
      rw [hM00, one_mul]
      have htail : (∑ j : Fin d, M 0 (Fin.succ j) * z (Fin.succ j)) = w := by
        rw [← hw]
        simp only [hM0s]
      rw [htail, ← ha]
    have hrowS : ∀ i : Fin d, (∑ j : Fin (d + 1), M (Fin.succ i) j * z j) = z (Fin.succ i) := by
      intro i
      rw [Fin.sum_univ_succ]
      rw [hMs0 i, zero_mul, zero_add]
      have hpt : ∀ j ∈ (Finset.univ : Finset (Fin d)),
          M (Fin.succ i) (Fin.succ j) * z (Fin.succ j)
            = (if i = j then (1 : ℝ) else 0) * z (Fin.succ j) := fun j _ => by rw [hMss i j]
      have hsingle : (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * z (Fin.succ j))
          = (if i = i then (1 : ℝ) else 0) * z (Fin.succ i) := by
        refine Finset.sum_eq_single i ?_ ?_
        · intro b _ hb
          have hbi : ¬ (i = b) := fun hh => hb hh.symm
          simp [hbi]
        · intro hh
          exact absurd (Finset.mem_univ i) hh
      rw [Finset.sum_congr rfl hpt, hsingle]
      simp
    have hsum : (∑ i : Fin (d + 1), (∑ j : Fin (d + 1), M i j * z j) ^ 2)
        = (a + w) ^ 2 + U := by
      rw [Fin.sum_univ_succ]
      have htail : (∑ i : Fin d, (∑ j : Fin (d + 1), M (Fin.succ i) j * z j) ^ 2) = U := by
        rw [← hU]
        have hpt : ∀ i ∈ (Finset.univ : Finset (Fin d)),
            (∑ j : Fin (d + 1), M (Fin.succ i) j * z j) ^ 2 = (z (Fin.succ i)) ^ 2 :=
          fun i _ => by rw [hrowS i]
        exact Finset.sum_congr rfl hpt
      simp only [hrow0, htail]
    have haU : a ^ 2 + U = 1 := by
      have hs1 := Fin.sum_univ_succ (fun j : Fin (d + 1) => z j ^ 2)
      rw [hz] at hs1
      rw [← ha, ← hU]
      linarith [hs1]
    have hU_nn : 0 ≤ U := by
      rw [← hU]
      exact Finset.sum_nonneg (fun i _ => by positivity)
    have hw2 : w ^ 2 ≤ ρ ^ 2 * U := by
      rw [← hw, ← hU]
      exact hrow (fun j => z (Fin.succ j))
    obtain ⟨s, hs⟩ : ∃ s : ℝ, Real.sqrt U = s := ⟨_, rfl⟩
    have hsnn : 0 ≤ s := by
      rw [← hs]
      exact Real.sqrt_nonneg U
    have hssq : s ^ 2 = U := by
      rw [← hs]
      exact Real.sq_sqrt hU_nn
    have hρs_nn : 0 ≤ ρ * s := mul_nonneg hρ_nonneg hsnn
    have hsqρs : (ρ * s) ^ 2 = ρ ^ 2 * U := by
      rw [mul_pow, hssq]
    have hw2' : w ^ 2 ≤ (ρ * s) ^ 2 := by
      rw [hsqρs]
      exact hw2
    have hwabs : |w| ≤ ρ * s := by
      have key : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ (ρ * s) ^ 2 → x ≤ ρ * s := by
        intro x hx hx2
        have h1 : x ≤ Real.sqrt ((ρ * s) ^ 2) := (Real.le_sqrt hx (by positivity)).mpr hx2
        rwa [Real.sqrt_sq hρs_nn] at h1
      by_cases hwpos : 0 ≤ w
      · rw [abs_of_nonneg hwpos]
        exact key w hwpos hw2'
      · have hwneg : w < 0 := not_le.mp hwpos
        have hneg : 0 ≤ -w := by linarith [hwneg]
        have h2 : (-w) ^ 2 ≤ (ρ * s) ^ 2 := by
          have he : (-w) ^ 2 = w ^ 2 := by ring
          rw [he]
          exact hw2'
        have h3 : -w ≤ ρ * s := key (-w) hneg h2
        rw [abs_of_neg hwneg]
        exact h3
    have habs2 : |a| ^ 2 = a ^ 2 := by
      rw [pow_two, pow_two, ← abs_mul, abs_of_nonneg (mul_self_nonneg a)]
    have hB : (0 : ℝ) ≤ |a| + ρ * s := by linarith [abs_nonneg a, hρs_nn]
    have hAB : |a + w| ≤ |a| + ρ * s := by
      have hab := abs_le.mp (abs_add_le a w)
      rw [abs_le]
      constructor
      · linarith [hab.1, hwabs]
      · linarith [hab.2, hwabs]
    have hsq1 : (a + w) ^ 2 ≤ (|a| + ρ * s) ^ 2 := by
      have h2 := abs_le.mp hAB
      nlinarith [h2.1, h2.2, hB]
    have hAM : 2 * (|a| * s) ≤ 1 := by
      nlinarith [sq_nonneg (|a| - s), habs2, hssq, haU]
    have hU1 : U ≤ 1 := by nlinarith [sq_nonneg a, haU]
    have hfin : (|a| + ρ * s) ^ 2 + U ≤ (1 + ρ) ^ 2 := by
      have hAMρ : 2 * ρ * (|a| * s) ≤ ρ := by
        have h := mul_le_mul_of_nonneg_left hAM hρ_nonneg
        linarith [h]
      have hUρ : ρ ^ 2 * U ≤ ρ ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hU1 (sq_nonneg ρ)
        linarith [h]
      have hexp : (|a| + ρ * s) ^ 2 + U = 1 + 2 * ρ * (|a| * s) + ρ ^ 2 * U := by
        calc (|a| + ρ * s) ^ 2 + U
            = |a| ^ 2 + 2 * |a| * (ρ * s) + (ρ * s) ^ 2 + U := by ring
          _ = a ^ 2 + 2 * |a| * (ρ * s) + (ρ * s) ^ 2 + U := by rw [habs2]
          _ = a ^ 2 + 2 * ρ * (|a| * s) + (ρ * s) ^ 2 + U := by ring
          _ = a ^ 2 + 2 * ρ * (|a| * s) + ρ ^ 2 * U + U := by rw [hsqρs]
          _ = 1 + 2 * ρ * (|a| * s) + ρ ^ 2 * U := by linarith [haU, hU_nn]
      have hstep : 1 + 2 * ρ * (|a| * s) + ρ ^ 2 * U ≤ 1 + ρ + ρ ^ 2 := by
        linarith [hAMρ, hUρ]
      have hlast : 1 + ρ + ρ ^ 2 ≤ (1 + ρ) ^ 2 := by
        have e : (1 + ρ) ^ 2 = 1 + 2 * ρ + ρ ^ 2 := by ring
        rw [e]
        linarith [hρ_nonneg]
      linarith [hexp, hstep, hlast]
    have hsqrt : Real.sqrt ((a + w) ^ 2 + U) ≤ 1 + ρ := by
      have h1 : Real.sqrt ((a + w) ^ 2 + U) ≤ Real.sqrt ((1 + ρ) ^ 2) := by
        apply Real.sqrt_le_sqrt
        have hsq2 : (a + w) ^ 2 + U ≤ (|a| + ρ * s) ^ 2 + U := by linarith [hsq1]
        exact le_trans hsq2 hfin
      rwa [Real.sqrt_sq (by linarith [hρ_nonneg] : (0 : ℝ) ≤ 1 + ρ)] at h1
    calc Real.sqrt (∑ i : Fin (d + 1), (∑ j : Fin (d + 1), M i j * z j) ^ 2)
        = Real.sqrt ((a + w) ^ 2 + U) := by rw [hsum]
      _ ≤ 1 + ρ := hsqrt
  · linarith [hρ_nonneg]
  /- @proof-region region.target-node.session.6041bb52bd80586d end -/

end Statlib.Imported

