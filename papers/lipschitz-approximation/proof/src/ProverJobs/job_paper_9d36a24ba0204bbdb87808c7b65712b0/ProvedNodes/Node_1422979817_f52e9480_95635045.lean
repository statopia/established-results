import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2474027427_60c35deb_d427d512
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_252593682_92220724_b4fe0d2f
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3090801207_12b25601_75db920d
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3173013762_bd8dc6eb_d2b94c6c
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_36a9184c347446de8caf
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_0ecc8f6b80624bd38efc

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
theorem statopia_math_node_1422979817_f52e9480 : ∀ (d : ℕ) (hd : 0 < d) (K : ℕ) (hK : 2 ≤ K)
    (u : ℕ) (hu : 1 ≤ u)
    (m : ℕ) (hm : m = Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)))
    (b : ℕ) (hb : 1 ≤ b)
    (M : ℕ) (hM : 1 ≤ M)
    (alpha : Fin d → ℕ) (halpha_low : d + 1 ≤ miSum alpha)
    (halpha_up : miSum alpha ≤ u)
    (f : (Fin d → ℝ) → ℝ)
    (ha : ∀ (tau : {tau : Fin d → ℕ // tau ∈ vertIdx K d}),
      |multiDeriv alpha f (xGrid K tau.1) / (miFact alpha : ℝ)| ≤ 1)
    (Nf : {tau : Fin d → ℕ // tau ∈ vertIdx K d} → Net d (m * (M + b) + 3))
    (hwidth : ∀ (tau : {tau : Fin d → ℕ // tau ∈ vertIdx K d}),
      (Nf tau).width ≤ 10 * (d + u) * 2 ^ d)
    (hrho : ∀ (tau : {tau : Fin d → ℕ // tau ∈ vertIdx K d}),
      (Nf tau).rho ≤
        (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ m *
            |multiDeriv alpha f (xGrid K tau.1) / (miFact alpha : ℝ)| *
              (1 / (K : ℝ)) ^ (miSum alpha - 1))
    (herror : ∀ (tau : {tau : Fin d → ℕ // tau ∈ vertIdx K d}) (x : Fin d → ℝ),
      x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
        |(Nf tau).eval x -
            (multiDeriv alpha f (xGrid K tau.1) / (miFact alpha : ℝ)) *
              Psi K tau.1 x * miPow (x - xGrid K tau.1) alpha| ≤
          |multiDeriv alpha f (xGrid K tau.1) / (miFact alpha : ℝ)| *
            (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))))
    (hvanish : ∀ (tau : {tau : Fin d → ℕ // tau ∈ vertIdx K d}) (x : Fin d → ℝ),
      x ∈ Set.Icc (0 : Fin d → ℝ) 1 → Psi K tau.1 x = 0 → (Nf tau).eval x = 0),
    ∃ (D : ℕ) (N : Net d D),
      D ≤ (K + 1) ^ d * (m * (M + b) + 5) ∧
        N.width ≤ 10 * (d + u) * 2 ^ d + d + 1 ∧
          N.rho ≤ Real.exp ((2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
            (6 * Real.sqrt (2 * Real.exp 1)) ^ m * (3 / 2 : ℝ) ^ d) ∧
            (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
              |N.eval x - TKalpha K f alpha x| ≤
                (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) *
                  (2 : ℝ) ^ (-(2 * (M : ℤ)))) ∧
              (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
                -(3 / 8 : ℝ) ≤ N.eval x ∧ N.eval x ≤ (3 / 8 : ℝ)) := by
  /- @proof-region region.target-node.session.513b3c19d0b5904e begin -/
  intro d hd K hK u hu m hm b hb M hM alpha halpha_low halpha_up f ha Nf hw hrho herr hzero
  subst hm
  let a : {v : Fin d → ℕ // v ∈ vertIdx K d} → ℝ :=
    fun tau => multiDeriv alpha f (xGrid K tau.1) / (miFact alpha : ℝ)
  have ha_def : ∀ (tau : {v : Fin d → ℕ // v ∈ vertIdx K d}),
      a tau = multiDeriv alpha f (xGrid K tau.1) / (miFact alpha : ℝ) := fun _ => rfl
  obtain ⟨E, A, hE, hAw, hArho, hAeval⟩ :=
    statopia_math_node_3173013762_bd8dc6eb
      (d := d)
      (D := Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) * (M + b) + 3)
      (W := 10 * (d + u) * 2 ^ d)
      (s := (vertIdx K d).attach)
      (Nf := Nf)
      (Γf := fun tau => (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
        |a tau| * (1 / (K : ℝ)) ^ (miSum alpha - 1))
      (hwidth := fun tau => hw tau)
      (hrho := fun tau => hrho tau)
      (hGamma := fun tau => by
        have hC : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
            (6 * Real.sqrt (2 * Real.exp 1)) ^
              (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) := by positivity
        have h1 : (0 : ℝ) ≤ |a tau| := abs_nonneg _
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
        have h2 : (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (miSum alpha - 1) :=
          pow_nonneg (div_nonneg (by norm_num) hKpos.le) _
        exact mul_nonneg (mul_nonneg hC h1) h2)
  have hTK_bound : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |TKalpha K f alpha x| ≤ (1 / (K : ℝ)) ^ (miSum alpha) := by
    intro x hx
    have h1r : 1 ≤ miSum alpha := by omega
    have ha1 : ∀ τ ∈ vertIdx K d,
        |multiDeriv alpha f (xGrid K τ) / (miFact alpha : ℝ)| ≤ 1 := by
      intro τ hτ
      exact ha ⟨τ, hτ⟩
    obtain ⟨-, -, -, hii⟩ :=
      statopia_math_node_3090801207_12b25601 d hd K (by omega : 0 < K) x hx
    exact hii (vertIdx K d) (by intro w hwv; exact hwv) alpha h1r
      (fun τ => multiDeriv alpha f (xGrid K τ) / (miFact alpha : ℝ)) ha1

  have hmargin : ∀ (x : Fin d → ℝ), x ∈ Set.Icc (0 : Fin d → ℝ) 1 →
      ∀ R : Finset {v : Fin d → ℕ // v ∈ vertIdx K d}, R ⊆ (vertIdx K d).attach →
      0 ≤ 1 + ∑ i ∈ R, (Nf i).eval x := by
    intro x hx R hR
    obtain ⟨hPsi01, -, hcard, hii⟩ :=
      statopia_math_node_3090801207_12b25601 d hd K (by omega : 0 < K) x hx
    have hT : |∑ i ∈ R, a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha| ≤
        (1 / (K : ℝ)) ^ (miSum alpha) := by
      have h1r : 1 ≤ miSum alpha := by omega
      have hR' : R.image (fun i => i.1) ⊆ vertIdx K d := by
        intro τ hτ
        rw [Finset.mem_image] at hτ
        obtain ⟨i, _, hfi⟩ := hτ
        rw [← hfi]
        exact i.2
      have ha' : ∀ τ ∈ R.image (fun i => i.1),
          |(if h : τ ∈ vertIdx K d then a ⟨τ, h⟩ else 0)| ≤ 1 := by
        intro τ hτ
        rw [Finset.mem_image] at hτ
        obtain ⟨i, _, hfi⟩ := hτ
        rw [← hfi, dif_pos i.2]
        exact ha i
      have hsum : ∑ τ ∈ R.image (fun i => i.1),
          (if h : τ ∈ vertIdx K d then a ⟨τ, h⟩ else 0) * Psi K τ x *
            miPow (x - xGrid K τ) alpha
          = ∑ i ∈ R, a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha := by
        rw [Finset.sum_image (fun i _ j _ h => Subtype.ext h)]
        apply Finset.sum_congr rfl
        intro i _
        simp only [dif_pos i.2]
      rw [← hsum]
      exact hii (R.image (fun i => i.1)) hR' alpha h1r
        (fun τ => if h : τ ∈ vertIdx K d then a ⟨τ, h⟩ else 0) ha'
    have hD : |∑ i ∈ R,
        ((Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha)| ≤
        (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) *
          (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
      have hper : ∀ i ∈ R,
          |(Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha| ≤
            (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
              (if Psi K i.1 x = 0 then 0 else 1) := by
        intro i _
        by_cases hP : Psi K i.1 x = 0
        · rw [if_pos hP, mul_zero]
          have hz := hzero i x hx hP
          rw [hz, hP]
          simp
        · rw [if_neg hP]
          have he := herr i x hx
          have hai : |a i| ≤ 1 := ha i
          have hbase : (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (miSum alpha) := by positivity
          have he2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) := by positivity
          calc |(Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha|
              ≤ |a i| * (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) := he
            _ ≤ 1 * (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
                apply mul_le_mul_of_nonneg_right _ he2
                exact mul_le_mul_of_nonneg_right hai hbase
            _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) * 1 := by ring
      calc |∑ i ∈ R,
            ((Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha)|
          ≤ ∑ i ∈ R,
              |(Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ R, (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
              (if Psi K i.1 x = 0 then 0 else 1) := Finset.sum_le_sum hper
        _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
              ∑ i ∈ R, (if Psi K i.1 x = 0 then 0 else 1) := by rw [Finset.mul_sum]
        _ ≤ (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
              ∑ i ∈ (vertIdx K d).attach, (if Psi K i.1 x = 0 then 0 else 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hR (fun i _ _ => by positivity)
        _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
              ∑ τ ∈ vertIdx K d, (if Psi K τ x = 0 then 0 else 1) := by
            rw [Finset.sum_attach (vertIdx K d)
              (fun τ => if Psi K τ x = 0 then 0 else 1)]
        _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
              (↑((vertIdx K d).filter (fun τ => Psi K τ x ≠ 0)).card) := by
            congr 1
            rw [Finset.natCast_card_filter]
            apply Finset.sum_congr rfl
            intro τ _
            by_cases hP : Psi K τ x = 0
            · rw [if_pos hP, if_neg (fun h => h hP)]
            · rw [if_neg hP, if_pos hP]
        _ ≤ (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) * (2 : ℝ) ^ d := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hnn : ((vertIdx K d).filter (fun τ => Psi K τ x ≠ 0)).card ≤ 2 ^ d := by
              calc ((vertIdx K d).filter (fun τ => Psi K τ x ≠ 0)).card
                  ≤ ((vertIdx K d).filter (fun τ => 0 < Psi K τ x)).card := by
                    apply Finset.card_le_card
                    intro τ hτ
                    rw [Finset.mem_filter] at hτ ⊢
                    exact ⟨hτ.1, lt_of_le_of_ne (hPsi01 τ hτ.1).1 (Ne.symm hτ.2)⟩
                _ ≤ 2 ^ d := hcard
            exact_mod_cast hnn
        _ = (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) := by ring
    have hnum : (1 / (K : ℝ)) ^ (miSum alpha) +
        (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) *
          (2 : ℝ) ^ (-(2 * (M : ℤ))) ≤ 1 := by
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hPn : (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (miSum alpha) := by positivity
      have hDP_le : (1 / (K : ℝ)) ^ (miSum alpha) ≤
          (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) := by
        have h1D : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
          have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.zero_le d)
          simpa using h
        calc (1 / (K : ℝ)) ^ (miSum alpha)
            = 1 * (1 / (K : ℝ)) ^ (miSum alpha) := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) :=
              mul_le_mul_of_nonneg_right h1D hPn
      have hB : (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) ≤ 1 / 2 := by
        have hKr : (2 : ℝ) ^ (d + 1) ≤ (K : ℝ) ^ (miSum alpha) := by
          calc (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (miSum alpha) :=
                pow_le_pow_right₀ (by norm_num) halpha_low
            _ ≤ (K : ℝ) ^ (miSum alpha) :=
                pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hK2 (miSum alpha)
        have hinv : (1 / (K : ℝ)) ^ (miSum alpha) = ((K : ℝ) ^ (miSum alpha))⁻¹ := by
          rw [one_div, inv_pow]
        rw [hinv]
        have hstep1 : ((K : ℝ) ^ (miSum alpha))⁻¹ ≤ ((2 : ℝ) ^ (d + 1))⁻¹ := by
          rw [← one_div, ← one_div]
          exact one_div_le_one_div_of_le (by positivity) hKr
        calc (2 : ℝ) ^ d * ((K : ℝ) ^ (miSum alpha))⁻¹
            ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ (d + 1))⁻¹ :=
              mul_le_mul_of_nonneg_left hstep1 (by positivity)
          _ = 1 / 2 := by
              rw [pow_succ]
              field_simp
      have hZ : (2 : ℝ) ^ (-(2 * (M : ℤ))) ≤ 1 / 4 := by
        have hle : -(2 * (M : ℤ)) ≤ -(2 : ℤ) := by omega
        calc (2 : ℝ) ^ (-(2 * (M : ℤ))) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
              zpow_le_zpow_right₀ (by norm_num) hle
          _ = 1 / 4 := by norm_num
      have hZ5 : 1 + (2 : ℝ) ^ (-(2 * (M : ℤ))) ≤ 5 / 4 := by linarith [hZ]
      have h1Z : (0 : ℝ) ≤ 1 + (2 : ℝ) ^ (-(2 * (M : ℤ))) := by positivity
      have hBZ2 : (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) *
          (1 + (2 : ℝ) ^ (-(2 * (M : ℤ)))) ≤ 5 / 8 := by
        have h := mul_le_mul hB hZ5 h1Z (by norm_num : (0 : ℝ) ≤ 1 / 2)
        nlinarith [h]
      nlinarith [hDP_le, hBZ2]
    have hsplit : ∑ i ∈ R, (Nf i).eval x =
        (∑ i ∈ R, a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha) +
        ∑ i ∈ R,
          ((Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hsplit]
    have h1 := (abs_le.mp hT).1
    have h2 := (abs_le.mp hD).1
    linarith
  set W0 : Matrix (Fin (d + 1)) (Fin d) ℝ :=
    Matrix.of (fun k j => if (k : ℕ) = 0 then 0 else if (j : ℕ) + 1 = (k : ℕ) then 1 else 0)
    with hW0
  set b0 : Fin (d + 1) → ℝ := fun k => if (k : ℕ) = 0 then 1 else 0 with hb0
  have hW0a : ∀ (k : Fin (d + 1)) (j : Fin d),
      W0 k j = if (k : ℕ) = 0 then 0 else if (j : ℕ) + 1 = (k : ℕ) then 1 else 0 := by
    intro k j
    rw [hW0]
    rfl
  have hN_eval : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      (Net.step (d + 1) W0 b0 A).eval x = ∑ i ∈ (vertIdx K d).attach, (Nf i).eval x := by
    intro x hx
    have hxnn : ∀ j : Fin d, 0 ≤ x j := fun j => (Set.mem_Icc.mp hx).1 j
    have hy0 : (fun k : Fin (d + 1) => max ((∑ j, W0 k j * x j) + b0 k) 0) 0 = 1 := by
      show max ((∑ j, W0 0 j * x j) + b0 0) 0 = 1
      have hsum0 : (∑ j : Fin d, W0 0 j * x j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hW0a 0 j]
        simp
      have hb00 : b0 0 = 1 := by rw [hb0]; simp
      rw [hsum0, hb00]
      simp
    have hyj : ∀ j : Fin d,
        (fun k : Fin (d + 1) => max ((∑ j', W0 k j' * x j') + b0 k) 0)
          ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ = x j := by
      intro j
      show max ((∑ j', W0 ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ j' * x j') +
        b0 ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩) 0 = x j
      have hrow : ∀ j' : Fin d,
          W0 ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ j' = if j = j' then 1 else 0 := by
        intro j'
        rw [hW0a]
        rw [show ((⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (d + 1)) : ℕ) = (j : ℕ) + 1 from rfl]
        rw [if_neg (Nat.succ_ne_zero (j : ℕ))]
        by_cases h : (j' : ℕ) + 1 = (j : ℕ) + 1
        · rw [if_pos h, if_pos (Fin.ext (Nat.succ.inj h)).symm]
        · rw [if_neg h, if_neg (fun he => h (by rw [he]))]
      have hsumj : (∑ j' : Fin d, W0 ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ j' * x j') = x j := by
        have hc : (∑ j' : Fin d, W0 ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ j' * x j')
            = ∑ j' : Fin d, (if j = j' then 1 else 0) * x j' := by
          apply Finset.sum_congr rfl
          intro j' _
          rw [hrow j']
        rw [hc, Finset.sum_boole_mul]
        simp
      have hb0s : b0 ⟨(j : ℕ) + 1, Nat.succ_lt_succ j.isLt⟩ = 0 := by rw [hb0]; simp
      rw [hsumj, hb0s]
      rw [add_zero, max_eq_left (hxnn j)]
    have hmain := hAeval x 1 (fun k : Fin (d + 1) => max ((∑ j, W0 k j * x j) + b0 k) 0)
      hy0 hyj hxnn (fun R hR => hmargin x hx R hR)
    calc (Net.step (d + 1) W0 b0 A).eval x
        = A.eval (fun k : Fin (d + 1) => max ((∑ j, W0 k j * x j) + b0 k) 0) := rfl
      _ = (1 - 1) + ∑ i ∈ (vertIdx K d).attach, (Nf i).eval x := hmain
      _ = ∑ i ∈ (vertIdx K d).attach, (Nf i).eval x := by ring
  have hErrN : ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
      |(Net.step (d + 1) W0 b0 A).eval x - TKalpha K f alpha x| ≤
        (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
    intro x hx
    rw [hN_eval x hx]
    obtain ⟨hPsi01, -, hcard, -⟩ :=
      statopia_math_node_3090801207_12b25601 d hd K (by omega : 0 < K) x hx
    have hTK : TKalpha K f alpha x =
        ∑ i ∈ (vertIdx K d).attach, a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha := by
      rw [TKalpha]
      rw [← Finset.sum_attach (vertIdx K d)
        (fun τ => multiDeriv alpha f (xGrid K τ) / (miFact alpha : ℝ) * Psi K τ x *
          miPow (x - xGrid K τ) alpha)]
    rw [hTK, ← Finset.sum_sub_distrib]
    have hper : ∀ i ∈ (vertIdx K d).attach,
        |(Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha| ≤
          (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
            (if Psi K i.1 x = 0 then 0 else 1) := by
      intro i _
      by_cases hP : Psi K i.1 x = 0
      · rw [if_pos hP, mul_zero]
        have hz := hzero i x hx hP
        rw [hz, hP]
        simp
      · rw [if_neg hP]
        have he := herr i x hx
        have hai : |a i| ≤ 1 := ha i
        have hbase : (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (miSum alpha) := by positivity
        have he2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))) := by positivity
        calc |(Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha|
            ≤ |a i| * (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) := he
          _ ≤ 1 * (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) := by
              apply mul_le_mul_of_nonneg_right _ he2
              exact mul_le_mul_of_nonneg_right hai hbase
          _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) * 1 := by ring
    calc |∑ i ∈ (vertIdx K d).attach,
          ((Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha)|
        ≤ ∑ i ∈ (vertIdx K d).attach,
            |(Nf i).eval x - a i * Psi K i.1 x * miPow (x - xGrid K i.1) alpha| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ (vertIdx K d).attach, (1 / (K : ℝ)) ^ (miSum alpha) *
            (2 : ℝ) ^ (-(2 * (M : ℤ))) * (if Psi K i.1 x = 0 then 0 else 1) :=
          Finset.sum_le_sum hper
      _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
            ∑ i ∈ (vertIdx K d).attach, (if Psi K i.1 x = 0 then 0 else 1) := by
          rw [Finset.mul_sum]
      _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
            ∑ τ ∈ vertIdx K d, (if Psi K τ x = 0 then 0 else 1) := by
          rw [Finset.sum_attach (vertIdx K d) (fun τ => if Psi K τ x = 0 then 0 else 1)]
      _ = (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) *
            (↑((vertIdx K d).filter (fun τ => Psi K τ x ≠ 0)).card) := by
          congr 1
          rw [Finset.natCast_card_filter]
          apply Finset.sum_congr rfl
          intro τ _
          by_cases hP : Psi K τ x = 0
          · rw [if_pos hP, if_neg (fun h => h hP)]
          · rw [if_neg hP, if_pos hP]
      _ ≤ (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) * (2 : ℝ) ^ d := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hnn : ((vertIdx K d).filter (fun τ => Psi K τ x ≠ 0)).card ≤ 2 ^ d := by
            calc ((vertIdx K d).filter (fun τ => Psi K τ x ≠ 0)).card
                ≤ ((vertIdx K d).filter (fun τ => 0 < Psi K τ x)).card := by
                  apply Finset.card_le_card
                  intro τ hτ
                  rw [Finset.mem_filter] at hτ ⊢
                  exact ⟨hτ.1, lt_of_le_of_ne (hPsi01 τ hτ.1).1 (Ne.symm hτ.2)⟩
              _ ≤ 2 ^ d := hcard
          exact_mod_cast hnn
      _ = (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) * (2 : ℝ) ^ (-(2 * (M : ℤ))) := by ring


  refine ⟨E + 1, Net.step (d + 1) W0 b0 A, ?_, ?_, ?_, ?_, ?_⟩
  · have hscard : (vertIdx K d).attach.card = (K + 1) ^ d := by
      rw [Finset.card_attach]
      unfold vertIdx
      rw [Fintype.card_piFinset]
      simp
    have hE' : E ≤ (K + 1) ^ d *
        (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) * (M + b) + 4) := by
      calc E ≤ (vertIdx K d).attach.card *
            (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) * (M + b) + 3 + 1) := hE
        _ = (K + 1) ^ d * (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) * (M + b) + 4) := by
            rw [hscard]
    have hP : 1 ≤ (K + 1) ^ d := by
      have h : 0 < (K + 1) ^ d := by positivity
      omega
    calc E + 1 ≤ (K + 1) ^ d *
          (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) * (M + b) + 4) + 1 := by omega
      _ ≤ (K + 1) ^ d *
          (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) * (M + b) + 4) + (K + 1) ^ d :=
            Nat.add_le_add_left hP _
      _ = (K + 1) ^ d * (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ)) * (M + b) + 5) := by ring
  · show max d (A.width) ≤ 10 * (d + u) * 2 ^ d + d + 1
    rw [max_le_iff]
    constructor
    · omega
    · calc A.width ≤ (d + 1) + 10 * (d + u) * 2 ^ d := hAw
        _ = 10 * (d + u) * 2 ^ d + d + 1 := by ring
  · have hssnp : ssnpNorm (admissibleIdx W0 b0) {(Finset.univ : Finset (Fin d))} W0 ≤ 1 := by
      apply Real.sSup_le
      · rintro c ⟨I, hI, J, hJ, rfl⟩
        obtain rfl : J = (Finset.univ : Finset (Fin d)) := by simpa using hJ
        apply Real.sSup_le
        · rintro c ⟨x, hx1, rfl⟩
          rw [Real.sqrt_le_one]
          have h1 : ∑ i : ↥I,
              (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 (↑i) (↑j) * x j) ^ 2
              = ∑ k ∈ I,
                (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2 :=
            Finset.sum_attach I
              (fun k => (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2)
          have h2 : ∑ k ∈ I,
              (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2
              ≤ ∑ k : Fin (d + 1),
                (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            intro k _ _
            positivity
          have h3 : ∑ k : Fin (d + 1),
              (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2
              = ∑ j : ↥(Finset.univ : Finset (Fin d)), x j ^ 2 := by
            have hG_eq : ∀ k : Fin (d + 1),
                (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j)
                = ∑ j : Fin d, W0 k j * x ⟨j, Finset.mem_univ j⟩ := by
              intro k
              exact Finset.sum_attach (Finset.univ : Finset (Fin d))
                (fun j : Fin d => W0 k j * x ⟨j, Finset.mem_univ j⟩)
            have hleft : ∑ k : Fin (d + 1),
                (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2
                = ∑ k : Fin (d + 1),
                  (∑ j : Fin d, W0 k j * x ⟨j, Finset.mem_univ j⟩) ^ 2 := by
              apply Finset.sum_congr rfl
              intro k _
              rw [hG_eq k]
            have hright : ∑ j : ↥(Finset.univ : Finset (Fin d)), x j ^ 2
                = ∑ j : Fin d, (x ⟨j, Finset.mem_univ j⟩) ^ 2 :=
              Finset.sum_attach (Finset.univ : Finset (Fin d))
                (fun j : Fin d => (x ⟨j, Finset.mem_univ j⟩) ^ 2)
            have hC : ∑ k : Fin (d + 1),
                (∑ j : Fin d, W0 k j * x ⟨j, Finset.mem_univ j⟩) ^ 2
                = ∑ j : Fin d, (x ⟨j, Finset.mem_univ j⟩) ^ 2 := by
              have hrow : ∀ t : Fin d, ∀ j : Fin d,
                  W0 t.succ j = if t = j then 1 else 0 := by
                intro t j
                rw [hW0a]
                rw [show ((t.succ : Fin (d + 1)) : ℕ) = (t : ℕ) + 1 from rfl]
                rw [if_neg (by omega : ¬ ((t : ℕ) + 1 = 0))]
                by_cases h : t = j
                · rw [if_pos (by rw [h]), if_pos h]
                · rw [if_neg (by intro he; exact h (Fin.ext (Nat.succ.inj he)).symm),
                    if_neg h]
              have hst : ∀ t : Fin d,
                  (∑ j : Fin d, W0 t.succ j * x ⟨j, Finset.mem_univ j⟩)
                  = x ⟨t, Finset.mem_univ t⟩ := by
                intro t
                have hc : (∑ j : Fin d, W0 t.succ j * x ⟨j, Finset.mem_univ j⟩)
                    = ∑ j : Fin d,
                        (if t = j then 1 else 0) * x ⟨j, Finset.mem_univ j⟩ := by
                  apply Finset.sum_congr rfl
                  intro j _
                  rw [hrow t j]
                rw [hc, Finset.sum_boole_mul]
                simp
              have h0 : (∑ j : Fin d, W0 0 j * x ⟨j, Finset.mem_univ j⟩) = 0 := by
                apply Finset.sum_eq_zero
                intro j _
                rw [show W0 0 j = 0 from by rw [hW0a 0 j]; simp]
                ring
              rw [Fin.sum_univ_succ]
              have hS0 : (∑ j : Fin d, W0 0 j * x ⟨j, Finset.mem_univ j⟩) ^ 2 = 0 := by
                rw [h0]; ring
              rw [hS0, zero_add]
              apply Finset.sum_congr rfl
              intro t _
              rw [hst t]
            rw [hleft, hright]
            exact hC
          calc ∑ i : ↥I,
                (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 (↑i) (↑j) * x j) ^ 2
              = ∑ k ∈ I,
                  (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2 := h1
            _ ≤ ∑ k : Fin (d + 1),
                  (∑ j : ↥(Finset.univ : Finset (Fin d)), W0 k (↑j) * x j) ^ 2 := h2
            _ = ∑ j : ↥(Finset.univ : Finset (Fin d)), x j ^ 2 := h3
            _ = 1 := hx1
        · norm_num
      · norm_num
    have hssnp_nn : (0 : ℝ) ≤
        ssnpNorm (admissibleIdx W0 b0) {(Finset.univ : Finset (Fin d))} W0 := by
      apply Real.sSup_nonneg
      rintro c ⟨I, hI, J, hJ, rfl⟩
      apply Real.sSup_nonneg
      rintro c ⟨x, hx, rfl⟩
      exact Real.sqrt_nonneg _
    have hNrho : (Net.step (d + 1) W0 b0 A).rho =
        ssnpNorm (admissibleIdx W0 b0) {(Finset.univ : Finset (Fin d))} W0 *
          Net.rhoAux A (admissibleIdx W0 b0) := rfl
    have hprod_nn : (0 : ℝ) ≤ ∏ i ∈ (vertIdx K d).attach,
        (1 + (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
          |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) := by
      apply Finset.prod_nonneg
      intro i _
      have hC : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) := by
        positivity
      have h1 : (0 : ℝ) ≤ |a i| := abs_nonneg _
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have h2 : (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (miSum alpha - 1) :=
        pow_nonneg (div_nonneg (by norm_num) hKpos.le) _
      have hg : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
          |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1) := mul_nonneg (mul_nonneg hC h1) h2
      linarith

    have hprod : ∏ i ∈ (vertIdx K d).attach,
        (1 + (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
          |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) ≤
        Real.exp ((2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
          (3 / 2 : ℝ) ^ d) := by
      set Cs : ℝ := (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) with hCs
      have hCs_nn : (0 : ℝ) ≤ Cs := by rw [hCs]; positivity
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hbase_nn : (0 : ℝ) ≤ (1 / (K : ℝ)) ^ (miSum alpha - 1) :=
        pow_nonneg (div_nonneg (by norm_num) (le_of_lt hKpos)) _
      have hle1 : ∏ i ∈ (vertIdx K d).attach,
          (1 + Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) ≤
          ∏ i ∈ (vertIdx K d).attach,
            Real.exp (Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) := by
        apply Finset.prod_le_prod
        · intro i _
          have h1 : (0 : ℝ) ≤ |a i| := abs_nonneg _
          have h3 : (0 : ℝ) ≤ Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1) :=
            mul_nonneg (mul_nonneg hCs_nn h1) hbase_nn
          linarith
        · intro i _
          have := Real.add_one_le_exp (Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1))
          linarith
      have hle2 : ∏ i ∈ (vertIdx K d).attach,
            Real.exp (Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1))
          = Real.exp (∑ i ∈ (vertIdx K d).attach,
              Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) := by
        rw [Real.exp_sum]
      have hcard : (vertIdx K d).attach.card = (K + 1) ^ d := by
        rw [Finset.card_attach]
        unfold vertIdx
        rw [Fintype.card_piFinset]
        simp
      have hcast : (((K + 1) ^ d : ℕ) : ℝ) = ((K : ℝ) + 1) ^ d := by
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      have hsum_abs : ∑ i ∈ (vertIdx K d).attach, |a i| ≤ ((K : ℝ) + 1) ^ d := by
        calc ∑ i ∈ (vertIdx K d).attach, |a i|
            ≤ ∑ i ∈ (vertIdx K d).attach, (1 : ℝ) := Finset.sum_le_sum (fun i _ => ha i)
          _ = ((vertIdx K d).attach.card : ℝ) := by rw [Finset.sum_const]; simp
          _ = (((K + 1) ^ d : ℕ) : ℝ) := by rw [hcard]
          _ = ((K : ℝ) + 1) ^ d := hcast
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by linarith
      have hr1 : d ≤ miSum alpha - 1 := by omega
      have hKpow : (K : ℝ) ^ d ≤ (K : ℝ) ^ (miSum alpha - 1) :=
        pow_le_pow_right₀ hK1 hr1
      have hKp_pos : (0 : ℝ) < (K : ℝ) ^ (miSum alpha - 1) := pow_pos hKpos _
      have hmul : (1 / (K : ℝ)) ^ (miSum alpha - 1) * (K : ℝ) ^ d ≤ 1 := by
        have hinv : (1 / (K : ℝ)) ^ (miSum alpha - 1) = ((K : ℝ) ^ (miSum alpha - 1))⁻¹ := by
          rw [one_div, inv_pow]
        rw [hinv]
        calc ((K : ℝ) ^ (miSum alpha - 1))⁻¹ * (K : ℝ) ^ d
            ≤ ((K : ℝ) ^ (miSum alpha - 1))⁻¹ * (K : ℝ) ^ (miSum alpha - 1) :=
              mul_le_mul_of_nonneg_left hKpow (by positivity)
          _ = 1 := by rw [inv_mul_cancel₀ (ne_of_gt hKp_pos)]
      have hKp1_le : (K : ℝ) + 1 ≤ (3 / 2 : ℝ) * (K : ℝ) := by nlinarith [hK2]
      have hKp1d : ((K : ℝ) + 1) ^ d ≤ ((3 / 2 : ℝ) * (K : ℝ)) ^ d :=
        pow_le_pow_left₀ (by positivity) hKp1_le d
      have hexpand : ((3 / 2 : ℝ) * (K : ℝ)) ^ d = (3 / 2 : ℝ) ^ d * (K : ℝ) ^ d := by
        rw [mul_pow]
      have hkey_main : (1 / (K : ℝ)) ^ (miSum alpha - 1) * ((K : ℝ) + 1) ^ d ≤
          (3 / 2 : ℝ) ^ d := by
        calc (1 / (K : ℝ)) ^ (miSum alpha - 1) * ((K : ℝ) + 1) ^ d
            ≤ (1 / (K : ℝ)) ^ (miSum alpha - 1) * ((3 / 2 : ℝ) ^ d * (K : ℝ) ^ d) := by
              rw [← hexpand]
              exact mul_le_mul_of_nonneg_left hKp1d hbase_nn
          _ = (3 / 2 : ℝ) ^ d * ((1 / (K : ℝ)) ^ (miSum alpha - 1) * (K : ℝ) ^ d) := by ring
          _ ≤ (3 / 2 : ℝ) ^ d * 1 := by
              apply mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = (3 / 2 : ℝ) ^ d := by ring
      have hsum_bound : ∑ i ∈ (vertIdx K d).attach,
          Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1) ≤ Cs * (3 / 2 : ℝ) ^ d := by
        have hfactor : (Cs * (1 / (K : ℝ)) ^ (miSum alpha - 1)) *
              ∑ i ∈ (vertIdx K d).attach, |a i|
            = ∑ i ∈ (vertIdx K d).attach,
                Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [← hfactor]
        have hb : (0 : ℝ) ≤ Cs * (1 / (K : ℝ)) ^ (miSum alpha - 1) :=
          mul_nonneg hCs_nn hbase_nn
        calc (Cs * (1 / (K : ℝ)) ^ (miSum alpha - 1)) *
              ∑ i ∈ (vertIdx K d).attach, |a i|
            ≤ (Cs * (1 / (K : ℝ)) ^ (miSum alpha - 1)) * ((K : ℝ) + 1) ^ d :=
              mul_le_mul_of_nonneg_left hsum_abs hb
          _ = Cs * ((1 / (K : ℝ)) ^ (miSum alpha - 1) * ((K : ℝ) + 1) ^ d) := by ring
          _ ≤ Cs * (3 / 2 : ℝ) ^ d := mul_le_mul_of_nonneg_left hkey_main hCs_nn
      calc ∏ i ∈ (vertIdx K d).attach,
            (1 + Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1))
          ≤ ∏ i ∈ (vertIdx K d).attach,
              Real.exp (Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) := hle1
        _ = Real.exp (∑ i ∈ (vertIdx K d).attach,
              Cs * |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) := hle2
        _ ≤ Real.exp (Cs * (3 / 2 : ℝ) ^ d) := Real.exp_le_exp.mpr hsum_bound

    rw [hNrho]
    calc ssnpNorm (admissibleIdx W0 b0) {(Finset.univ : Finset (Fin d))} W0 *
          Net.rhoAux A (admissibleIdx W0 b0)
        ≤ ssnpNorm (admissibleIdx W0 b0) {(Finset.univ : Finset (Fin d))} W0 *
            ∏ i ∈ (vertIdx K d).attach,
              (1 + (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
                (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
                |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) :=
          mul_le_mul_of_nonneg_left (hArho (admissibleIdx W0 b0)) hssnp_nn
      _ ≤ 1 * ∏ i ∈ (vertIdx K d).attach,
              (1 + (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
                (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
                |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) :=
          mul_le_mul_of_nonneg_right hssnp hprod_nn
      _ = ∏ i ∈ (vertIdx K d).attach,
              (1 + (2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
                (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
                |a i| * (1 / (K : ℝ)) ^ (miSum alpha - 1)) := one_mul _
      _ ≤ Real.exp ((2 : ℝ) ^ (d + 2) * Real.sqrt ((d + u : ℕ) : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ (Nat.ceil (Real.logb 2 ((d + u : ℕ) : ℝ))) *
          (3 / 2 : ℝ) ^ d) := hprod


  · exact fun x hx => hErrN x hx
  · intro x hx
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hKr : (2 : ℝ) ^ (d + 1) ≤ (K : ℝ) ^ (miSum alpha) := by
      calc (2 : ℝ) ^ (d + 1) ≤ (2 : ℝ) ^ (miSum alpha) :=
            pow_le_pow_right₀ (by norm_num) halpha_low
        _ ≤ (K : ℝ) ^ (miSum alpha) :=
            pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hK2 (miSum alpha)
    have hb2 : (1 / (K : ℝ)) ^ (miSum alpha) ≤ 1 / 4 := by
      have hinv : (1 / (K : ℝ)) ^ (miSum alpha) = ((K : ℝ) ^ (miSum alpha))⁻¹ := by
        rw [one_div, inv_pow]
      rw [hinv]
      have hstep1 : ((K : ℝ) ^ (miSum alpha))⁻¹ ≤ ((2 : ℝ) ^ (d + 1))⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hKr
      have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by
        have hd2 : 2 ≤ d + 1 := by omega
        have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hd2
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (d + 1) := h
      have hstep2 : ((2 : ℝ) ^ (d + 1))⁻¹ ≤ 1 / 4 := by
        have h := one_div_le_one_div_of_le (show (0 : ℝ) < 4 by norm_num) h4
        rwa [one_div] at h
      exact le_trans hstep1 hstep2
    have hB : (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) ≤ 1 / 2 := by
      have hinv : (1 / (K : ℝ)) ^ (miSum alpha) = ((K : ℝ) ^ (miSum alpha))⁻¹ := by
        rw [one_div, inv_pow]
      rw [hinv]
      have hstep1 : ((K : ℝ) ^ (miSum alpha))⁻¹ ≤ ((2 : ℝ) ^ (d + 1))⁻¹ := by
        rw [← one_div, ← one_div]
        exact one_div_le_one_div_of_le (by positivity) hKr
      calc (2 : ℝ) ^ d * ((K : ℝ) ^ (miSum alpha))⁻¹
          ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ (d + 1))⁻¹ :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = 1 / 2 := by
            rw [pow_succ]
            field_simp
    have hZ : (2 : ℝ) ^ (-(2 * (M : ℤ))) ≤ 1 / 4 := by
      have hle : -(2 * (M : ℤ)) ≤ -(2 : ℤ) := by omega
      calc (2 : ℝ) ^ (-(2 * (M : ℤ))) ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
            zpow_le_zpow_right₀ (by norm_num) hle
        _ = 1 / 4 := by norm_num
    have hb1 : (2 : ℝ) ^ d * (1 / (K : ℝ)) ^ (miSum alpha) *
        (2 : ℝ) ^ (-(2 * (M : ℤ))) ≤ 1 / 8 := by
      have h := mul_le_mul hB hZ
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(2 * (M : ℤ))))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      nlinarith [h]
    have hkey : |(Net.step (d + 1) W0 b0 A).eval x| ≤ 3 / 8 := by
      have h1 := hErrN x hx
      have h2 := hTK_bound x hx
      calc |(Net.step (d + 1) W0 b0 A).eval x|
          = |((Net.step (d + 1) W0 b0 A).eval x - TKalpha K f alpha x) +
              TKalpha K f alpha x| := by rw [sub_add_cancel]
        _ ≤ |(Net.step (d + 1) W0 b0 A).eval x - TKalpha K f alpha x| +
              |TKalpha K f alpha x| := abs_add_le _ _
        _ ≤ 1 / 8 + 1 / 4 := add_le_add (le_trans h1 hb1) (le_trans h2 hb2)
        _ = 3 / 8 := by norm_num
    exact abs_le.mp hkey

  /- @proof-region region.target-node.session.513b3c19d0b5904e end -/

end Statlib.Imported

