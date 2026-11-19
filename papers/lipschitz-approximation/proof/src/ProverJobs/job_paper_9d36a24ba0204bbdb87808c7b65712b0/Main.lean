import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ExternalNodes.Node_36a9184c347446de8caf
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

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

theorem paper_9d36a24ba0204bbdb87808c7b65712b0
    (d : ℕ) (hd : 0 < d) (s : ℝ) (hs : (d : ℝ) / 2 + 1 < s) :
    ∃ A c : ℝ, ∃ W : ℕ, ∃ Γ : ℝ,
      1 ≤ A ∧ 0 < c ∧ 0 < W ∧ 1 ≤ Γ ∧
        (∀ (J : ℕ), 0 < J →
          ∀ (f : (Fin d → ℝ) → ℝ), HolderClass d s (Nat.ceil s - 1) 1 f →
            ∀ (α : Fin d → ℕ), d + 1 ≤ miSum α → miSum α ≤ Nat.ceil s - 1 →
              ∀ (L : ℕ), A * ((2 : ℝ) ^ J) ^ d ≤ (L : ℝ) →
                ∃ Φ : (Fin d → ℝ) → ℝ, Φ ∈ SSNN d L W Γ ∧
                  ∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
                    |Φ x - TKalpha (2 ^ J) f α x| ≤
                      (2 : ℝ) ^ (d + 2) * ((2 : ℝ) ^ J) ^ (-(miSum α : ℤ)) *
                        (2 : ℝ) ^ (-(c * (L : ℝ) / ((2 : ℝ) ^ J) ^ d)))
:= by
  /- @proof-region region.root.66f5714fa9a9 begin -/
  classical
  by_cases hvac : d + 1 ≤ Nat.ceil s - 1
  · set u : ℕ := Nat.ceil s - 1 with hu
    set n : ℕ := d + u with hn
    set m : ℕ := Nat.ceil (Real.logb 2 (n : ℝ)) with hm
    set bb : ℕ := Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1))) with hb
    set B : ℝ := (3 / 2 : ℝ) ^ d * ((m : ℝ) * ((bb : ℝ) + 1) + 5) with hB
    have hB1 : (1 : ℝ) ≤ B := by
      rw [hB]
      have h1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (m : ℝ) * ((bb : ℝ) + 1) + 5 := by
        have h0 : (0 : ℝ) ≤ (m : ℝ) * ((bb : ℝ) + 1) := by positivity
        linarith
      simpa using mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 1) (le_trans zero_le_one h1)
    refine ⟨2 * B, B⁻¹, 10 * n * 2 ^ d + d + 1,
      Real.exp ((2 : ℝ) ^ (d + 2) * Real.sqrt (n : ℝ) *
        (6 * Real.sqrt (2 * Real.exp 1)) ^ m * (3 / 2 : ℝ) ^ d), ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · exact inv_pos.mpr (by linarith)
    · exact Nat.succ_pos _
    · have hpos : 0 ≤ (2 : ℝ) ^ (d + 2) * Real.sqrt (n : ℝ) *
          (6 * Real.sqrt (2 * Real.exp 1)) ^ m * (3 / 2 : ℝ) ^ d := by positivity
      calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
        _ ≤ Real.exp ((2 : ℝ) ^ (d + 2) * Real.sqrt (n : ℝ) *
              (6 * Real.sqrt (2 * Real.exp 1)) ^ m * (3 / 2 : ℝ) ^ d) :=
            Real.exp_le_exp.mpr hpos
    · intro J hJ f hf α hα1 hα2 L hL
      set K : ℕ := 2 ^ J with hK
      have hK2 : 2 ≤ K := by
        rw [hK]
        calc (2 : ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hJ
      have hKpos : (0 : ℝ) < (K : ℝ) := by
        have h0 : 0 < K := by omega
        exact_mod_cast h0
      have hKcast : ((2 : ℝ) ^ J) = (K : ℝ) := by
        rw [hK]; push_cast; ring
      have hu1 : 1 ≤ u := by omega
      have hα2u : miSum α ≤ u := by omega
      have hlogpos : 0 < Real.logb 2 (n : ℝ) := by
        have hn0 : (0 : ℝ) < (n : ℝ) := by
          have h0 : 0 < n := by omega
          exact_mod_cast h0
        have h2n : (1 : ℝ) < (2 : ℝ) ^ Real.logb 2 (n : ℝ) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hn0]
          have h1n : (1 : ℝ) < (n : ℝ) := by
            have h1 : 1 < n := by omega
            exact_mod_cast h1
          linarith
        rcases (Real.one_lt_rpow_iff_of_pos (x := (2 : ℝ))
          (y := Real.logb 2 (n : ℝ)) (by norm_num)).mp h2n with h | h
        · exact h.2
        · linarith [h.1]
      have hm1 : 1 ≤ m := by
        rw [hm]
        have hle := Nat.le_ceil (Real.logb 2 (n : ℝ))
        have hpos : (0 : ℝ) < (Nat.ceil (Real.logb 2 (n : ℝ)) : ℝ) := by linarith
        have hpos' : 0 < Nat.ceil (Real.logb 2 (n : ℝ)) := by exact_mod_cast hpos
        omega
      have hm2 : (2 : ℝ) ≤ (2.1 : ℝ) ^ m := by
        have hsplit : (2.1 : ℝ) ^ (m - 1) * 2.1 = (2.1 : ℝ) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel hm1]
        rw [← hsplit]
        have h1 : (1 : ℝ) ≤ (2.1 : ℝ) ^ (m - 1) := one_le_pow₀ (by norm_num)
        nlinarith
      have hX1 : (1 : ℝ) < 90 * ((2.1 : ℝ) ^ m - 1) := by linarith
      have hX0 : (0 : ℝ) < 90 * ((2.1 : ℝ) ^ m - 1) := by linarith
      have hb1 : 1 ≤ bb := by
        rw [hb]
        have hlogX : 0 < Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1)) := by
          have h1 : (1 : ℝ) < (2 : ℝ) ^ Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1)) := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) hX0]
            linarith
          rcases (Real.one_lt_rpow_iff_of_pos (x := (2 : ℝ))
            (y := Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1))) (by norm_num)).mp h1 with h' | h'
          · exact h'.2
          · linarith [h'.1]
        have hle := Nat.le_ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1)))
        have hpos : (0 : ℝ) < (Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1))) : ℝ) := by
          linarith
        have hpos' : 0 < Nat.ceil (Real.logb 2 (90 * ((2.1 : ℝ) ^ m - 1))) := by
          exact_mod_cast hpos
        omega
      have hBpos : (0 : ℝ) < B := lt_of_lt_of_le zero_lt_one hB1
      have hden : (0 : ℝ) < 2 * B * (K : ℝ) ^ d := by
        exact mul_pos (mul_pos (by norm_num) hBpos) (pow_pos hKpos d)
      have hBKpos : (0 : ℝ) < B * (K : ℝ) ^ d :=
        mul_pos hBpos (pow_pos hKpos d)
      have hL' : 2 * B * (K : ℝ) ^ d ≤ (L : ℝ) := by
        rw [← hKcast]
        simpa using hL
      have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
      have hquot1 : (1 : ℝ) ≤ (L : ℝ) / (2 * B * (K : ℝ) ^ d) := by
        rw [le_div_iff₀ hden]
        simpa using hL'
      set M : ℕ := Nat.floor ((L : ℝ) / (2 * B * (K : ℝ) ^ d)) with hMdef
      have hfloor : (M : ℝ) ≤ (L : ℝ) / (2 * B * (K : ℝ) ^ d) := by
        rw [hMdef]
        exact Nat.floor_le (le_of_lt (div_pos hLpos hden))
      have hMlt : (L : ℝ) / (2 * B * (K : ℝ) ^ d) < (M : ℝ) + 1 := by
        rw [hMdef]
        exact Nat.lt_floor_add_one _
      have hM : 1 ≤ M := by
        have h1 : (0 : ℝ) < (M : ℝ) := by linarith
        have h2 : M ≠ 0 := by
          intro h
          rw [h] at h1
          norm_num at h1
        omega
      have hdiv2 : (L : ℝ) / (B * (K : ℝ) ^ d) = 2 * ((L : ℝ) / (2 * B * (K : ℝ) ^ d)) := by
        field_simp
      have hXle : (L : ℝ) / (B * (K : ℝ) ^ d) ≤ 2 * (M : ℝ) + 2 := by
        rw [hdiv2]; linarith
      have htauM : ∀ τ ∈ vertIdx K d, ∀ j : Fin d, τ j ≤ K := by
        intro τ hτ j
        have hall : ∀ j : Fin d, τ j ∈ Finset.range (K + 1) := by
          simpa [vertIdx] using hτ
        have hlt := Finset.mem_range.mp (hall j)
        omega
      have hxmem : ∀ τ ∈ vertIdx K d, xGrid K τ ∈ Set.Icc (0 : Fin d → ℝ) 1 := by
        intro τ hτ
        have htau := htauM τ hτ
        constructor
        · intro j
          simp only [xGrid]
          show (0 : ℝ) ≤ (τ j : ℝ) / (K : ℝ)
          exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hKpos)
        · intro j
          simp only [xGrid]
          show (τ j : ℝ) / (K : ℝ) ≤ 1
          rw [div_le_one hKpos]
          exact_mod_cast htau j
      have hfact : (1 : ℝ) ≤ (miFact α : ℝ) := by
        have h0 : 0 < miFact α := by
          unfold miFact
          exact Finset.prod_pos (fun j _ => Nat.factorial_pos _)
        exact_mod_cast h0
      have ha : ∀ τ ∈ vertIdx K d,
          |multiDeriv α f (xGrid K τ) / (miFact α : ℝ)| ≤ 1 := by
        intro τ hτ
        have hderiv : |multiDeriv α f (xGrid K τ)| ≤ 1 :=
          hf.1 α hα2 (xGrid K τ) (hxmem τ hτ)
        rw [abs_div]
        have hpos : (0 : ℝ) < |(miFact α : ℝ)| := by
          rw [abs_of_pos (by linarith : (0 : ℝ) < (miFact α : ℝ))]
          linarith
        rw [div_le_iff₀ hpos]
        rw [abs_of_pos (by linarith : (0 : ℝ) < (miFact α : ℝ))]
        linarith
      have hloc : ∀ tau : {v : Fin d → ℕ // v ∈ vertIdx K d},
          ∃ Nτ : Net d (m * (M + bb) + 3),
            Nτ.width ≤ 10 * (d + u) * 2 ^ d ∧
            Nτ.rho ≤ ((2 : ℝ) ^ (d + 2) * Real.sqrt (n : ℝ) *
                (6 * Real.sqrt (2 * Real.exp 1)) ^ m) *
              |multiDeriv α f (xGrid K tau.1) / (miFact α : ℝ)| *
                (1 / (K : ℝ)) ^ (miSum α - 1) ∧
            (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1,
              |Nτ.eval x - (multiDeriv α f (xGrid K tau.1) / (miFact α : ℝ)) *
                  Psi K tau.1 x * miPow (x - xGrid K tau.1) α| ≤
                |multiDeriv α f (xGrid K tau.1) / (miFact α : ℝ)| *
                  (1 / (K : ℝ)) ^ (miSum α) * (2 : ℝ) ^ (-(2 * (M : ℤ)))) ∧
            (∀ x ∈ Set.Icc (0 : Fin d → ℝ) 1, Psi K tau.1 x = 0 → Nτ.eval x = 0) := by
        intro tau
        have hb0 := statopia_math_node_2474027427_60c35deb d hd K hK2 u hu1 m hm bb hb M hM
          α hα1 hα2u tau.1 tau.2
          (multiDeriv α f (xGrid K tau.1) / (miFact α : ℝ)) (ha tau.1 tau.2)
        obtain ⟨N, hw, hr, herr, hz, -, -, -, -, -, -, -⟩ := hb0
        exact ⟨N, hw, hr, herr, hz⟩
      choose Nf hNfw hNfr hNferr hNfz using hloc
      obtain ⟨D, N, hDle1, hNwidth, hNrho, hErr, hBdd⟩ :=
        statopia_math_node_1422979817_f52e9480 d hd K hK2 u hu1 m hm bb hb1 M hM α hα1 hα2u f
          (fun tau => ha tau.1 tau.2) Nf hNfw hNfr hNferr hNfz
      clear hf ha hα1 hα2 hα2u htauM hxmem hfact hB1 hNfw hNfr hNferr hNfz
      have hKle : (K : ℝ) + 1 ≤ (3 / 2) * (K : ℝ) := by
        have h3 : (1 : ℝ) ≤ (K : ℝ) / 2 := by
          rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have h2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
          simpa using h2
        calc (K : ℝ) + 1 ≤ (K : ℝ) + (K : ℝ) / 2 := add_le_add_right h3 (K : ℝ)
          _ = (3 / 2) * (K : ℝ) := by ring
      have hstep1 : ((K : ℝ) + 1) ^ d ≤ (3 / 2 : ℝ) ^ d * (K : ℝ) ^ d := by
        have h := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (K : ℝ) + 1) hKle d
        rwa [mul_pow] at h
      have hstep2 : (m : ℝ) * ((M : ℝ) + (bb : ℝ)) + 5 ≤
          ((m : ℝ) * ((bb : ℝ) + 1) + 5) * ((M : ℝ) + 1) := by
        have hdecomp : ((m : ℝ) * ((bb : ℝ) + 1) + 5) * ((M : ℝ) + 1)
            = ((m : ℝ) * ((M : ℝ) + (bb : ℝ)) + 5) +
              ((m : ℝ) * (bb : ℝ) * (M : ℝ) + (m : ℝ) + 5 * (M : ℝ)) := by
          ring
        rw [hdecomp]
        exact le_add_of_nonneg_right (by positivity)
      have hprod : (M : ℝ) * (2 * B * (K : ℝ) ^ d) ≤ (L : ℝ) := (le_div_iff₀ hden).mp hfloor
      have hq2 : 2 * B * (K : ℝ) ^ d ≤ (L : ℝ) := by
        have h := (le_div_iff₀ hden).mp hquot1
        simpa using h
      have hhalf1 : (M : ℝ) * (B * (K : ℝ) ^ d) ≤ (L : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc (M : ℝ) * (B * (K : ℝ) ^ d) * 2 = (M : ℝ) * (2 * B * (K : ℝ) ^ d) := by ring
          _ ≤ (L : ℝ) := hprod
      have hhalf2 : B * (K : ℝ) ^ d ≤ (L : ℝ) / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        calc B * (K : ℝ) ^ d * 2 = 2 * B * (K : ℝ) ^ d := by ring
          _ ≤ (L : ℝ) := hq2
      have hchain : ((K : ℝ) + 1) ^ d * ((m : ℝ) * ((M : ℝ) + (bb : ℝ)) + 5) ≤ (L : ℝ) := by
        have hmul := mul_le_mul hstep1 hstep2 (by positivity) (by positivity)
        have hBeq : ((3 / 2 : ℝ) ^ d * (K : ℝ) ^ d) *
            (((m : ℝ) * ((bb : ℝ) + 1) + 5) * ((M : ℝ) + 1))
            = (M : ℝ) * (B * (K : ℝ) ^ d) + B * (K : ℝ) ^ d := by
          rw [hB]; ring
        rw [hBeq] at hmul
        have hsum : (M : ℝ) * (B * (K : ℝ) ^ d) + B * (K : ℝ) ^ d ≤ (L : ℝ) := by
          have h3 := add_le_add hhalf1 hhalf2
          have h4 : (L : ℝ) / 2 + (L : ℝ) / 2 = (L : ℝ) := by ring
          rwa [h4] at h3
        exact le_trans hmul hsum
      have hDL : D ≤ L := by
        have hNat : D ≤ (K + 1) ^ d * (m * (M + bb) + 5) := hDle1
        have hcast : (D : ℝ) ≤ (((K + 1) ^ d * (m * (M + bb) + 5) : ℕ) : ℝ) := by
          exact_mod_cast hNat
        have hpush : (((K + 1) ^ d * (m * (M + bb) + 5) : ℕ) : ℝ)
            = ((K : ℝ) + 1) ^ d * ((m : ℝ) * ((M : ℝ) + (bb : ℝ)) + 5) := by
          push_cast
          try ring
        rw [hpush] at hcast
        have hreal : (D : ℝ) ≤ (L : ℝ) := le_trans hcast hchain
        exact_mod_cast hreal
      have hEq : D + (L - D) = L := by
        rw [Nat.add_comm]
        exact Nat.sub_add_cancel hDL
      obtain ⟨N', hN'w, hN'r, hN'e⟩ :=
        statopia_math_node_2846251202_0ad4045f d D N (L - D) (fun x hx => (hBdd x hx).1)
      rw [← hEq]
      refine ⟨N'.eval, ⟨⟨N', ?_, rfl⟩, N', ?_, rfl, ?_⟩, ?_⟩
      · exact le_trans hN'w hNwidth
      · exact le_trans hN'w hNwidth
      · exact le_trans hN'r hNrho
      · intro x hx
        rw [hN'e x hx]
        have hpowK : ((2 : ℝ) ^ J) ^ (-(↑(miSum α) : ℤ)) =
            ((1 : ℝ) / (K : ℝ)) ^ (miSum α) := by
          rw [hKcast, zpow_neg, zpow_natCast, one_div, inv_pow]
        obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ,
            Z = -(B⁻¹ * (((D + (L - D) : ℕ) : ℝ) / ((2 : ℝ) ^ J) ^ d)) := ⟨_, rfl⟩
        have hZle : B⁻¹ * (((D + (L - D) : ℕ) : ℝ) / ((2 : ℝ) ^ J) ^ d) ≤
            2 * (M : ℝ) + 2 := by
          have hYK : ((2 : ℝ) ^ J) ^ d = (K : ℝ) ^ d := by rw [hKcast]
          have hXL : (((D + (L - D) : ℕ) : ℝ)) = (L : ℝ) := by rw [hEq]
          have h1 : B⁻¹ * (((D + (L - D) : ℕ) : ℝ) / ((2 : ℝ) ^ J) ^ d) =
              (L : ℝ) / (B * (K : ℝ) ^ d) := by
            rw [hYK, hXL, ← div_eq_inv_mul, div_div, mul_comm ((K : ℝ) ^ d) B]
          rw [h1]
          exact hXle
        have hZlow : -(2 * (M : ℝ) + 2) ≤ Z := by
          rw [hZdef]
          linarith
        have hMc : (Int.cast (-(2 * (M : ℤ))) : ℝ) = -(2 * (M : ℝ)) := by simp
        have hmono : (2 : ℝ) ^ (Int.cast (-(2 * (M : ℤ))) : ℝ) ≤ (2 : ℝ) ^ (2 + Z) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by rw [hMc]; linarith)
        have hfour : (2 : ℝ) ^ (2 + Z) = 4 * (2 : ℝ) ^ Z := by
          rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          have h4 : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
          rw [h4]
        have hzM : (2 : ℝ) ^ (-(2 * (M : ℤ))) =
            (2 : ℝ) ^ (Int.cast (-(2 * (M : ℤ))) : ℝ) :=
          (Real.rpow_intCast 2 (-(2 * (M : ℤ)))).symm
        have hkey := mul_le_mul_of_nonneg_left (le_trans hmono (le_of_eq hfour))
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ d * ((1 : ℝ) / (K : ℝ)) ^ (miSum α))
        rw [← hzM] at hkey
        have hdd : (2 : ℝ) ^ (d + 2) = (2 : ℝ) ^ d * 4 := by
          rw [pow_add]
          norm_num
        have hfin : (2 : ℝ) ^ d * ((1 : ℝ) / (K : ℝ)) ^ (miSum α) * (4 * (2 : ℝ) ^ Z) =
            (2 : ℝ) ^ (d + 2) * ((1 : ℝ) / (K : ℝ)) ^ (miSum α) * (2 : ℝ) ^ Z := by
          rw [hdd]
          ring
        have hZeq : -(B⁻¹ * (((D + (L - D) : ℕ) : ℝ)) / ((2 : ℝ) ^ J) ^ d) = Z := by
          rw [hZdef]
          ring
        rw [hpowK, hZeq]
        exact le_trans (hErr x hx) (le_trans hkey (le_of_eq hfin))
  · exact ⟨1, 1, 1, 1, le_rfl, one_pos, one_pos, le_rfl,
      fun J _ f _ α h1 h2 => absurd (h1.trans h2) hvac⟩
  /- @proof-region region.root.66f5714fa9a9 end -/

end Statlib.Imported

-- Paper root revision dbb11cbc-44f8-4f4e-8f47-fcbe3adc1314

