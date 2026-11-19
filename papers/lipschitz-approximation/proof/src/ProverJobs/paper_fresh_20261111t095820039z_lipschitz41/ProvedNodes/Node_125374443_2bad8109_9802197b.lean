import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_2456598134_3fe877b6_ba996475
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_3761079257_fbd58149_81f2f417

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_125374443_2bad8109 : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s),
    ∃ C2 : ℝ, 0 < C2 ∧
      ∀ B : ℝ, 0 ≤ B →
        ∀ f : (Fin d → ℝ) → ℝ, LNN.holderClass d s B f →
          ∀ J : ℕ, 1 ≤ J →
            LNN.supNormOn (LNN.cube d)
              (fun x : Fin d → ℝ =>
                f x - (∑ τ ∈ Fintype.piFinset
                    (fun _ : Fin d => Finset.range (2 ^ J + 1)),
                  LNN.gridWeight d (2 ^ J) τ x *
                    (∑ alpha ∈ (Fintype.piFinset
                        (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
                        (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
                      (LNN.multiDeriv alpha (LNN.cube d) f
                          (LNN.gridVertex d (2 ^ J) τ) /
                        (∏ j, (Nat.factorial (alpha j) : ℝ))) *
                        (∏ j,
                          (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (alpha j)))))
              ≤ C2 * B * ((2 : ℝ) ^ J) ^ (-s) := by
  /- @proof-region region.target-node.session.2c173ad1027e4d65 begin -/
  intro d hd s hs
  obtain ⟨C1, hC1pos, hTaylor⟩ := statopia_math_node_2456598134_3fe877b6 d hd s hs
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hs0 : 0 ≤ s := by
    have h2 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
    linarith
  have hsqrts : 0 < (Real.sqrt (d : ℝ)) ^ s :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hdpos) s
  refine ⟨C1 * (Real.sqrt (d : ℝ)) ^ s, mul_pos hC1pos hsqrts, ?_⟩
  intro B hB f hf J hJ
  have hK1 : 1 ≤ 2 ^ J := by
    have h : 0 < 2 ^ J := by positivity
    omega
  obtain ⟨hψnn, hψsum, hψsupp, _⟩ :=
    statopia_math_node_3761079257_fbd58149 d (2 ^ J) hd hK1
  have hcast : ((2 ^ J : ℕ) : ℝ) = (2 : ℝ) ^ J := Nat.cast_pow 2 J
  have hKposR : (0 : ℝ) < ((2 ^ J : ℕ) : ℝ) := by
    exact_mod_cast (by positivity : (0 : ℕ) < 2 ^ J)
  have hbnonneg : (0 : ℝ) ≤ C1 * (Real.sqrt (d : ℝ)) ^ s * B * ((2 : ℝ) ^ J) ^ (-s) := by
    have h1 : (0 : ℝ) ≤ C1 * (Real.sqrt (d : ℝ)) ^ s * B :=
      mul_nonneg (mul_pos hC1pos hsqrts).le hB
    exact mul_nonneg h1 (Real.rpow_pos_of_pos (by positivity) (-s)).le
  have key : ∀ x ∈ LNN.cube d,
      |f x - (∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (2 ^ J + 1)),
          LNN.gridWeight d (2 ^ J) τ x *
            (∑ alpha ∈ (Fintype.piFinset
                (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
                (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
              (LNN.multiDeriv alpha (LNN.cube d) f (LNN.gridVertex d (2 ^ J) τ) /
                  (∏ j, (Nat.factorial (alpha j) : ℝ))) *
                (∏ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (alpha j))))|
      ≤ C1 * (Real.sqrt (d : ℝ)) ^ s * B * ((2 : ℝ) ^ J) ^ (-s) := by
    intro x hx
    have hsplit : ∀ (S : Finset (Fin d → ℕ)) (Ψ Φ : (Fin d → ℕ) → ℝ),
        (∑ τ ∈ S, Ψ τ) = 1 →
        f x - ∑ τ ∈ S, Ψ τ * Φ τ = ∑ τ ∈ S, Ψ τ * (f x - Φ τ) := by
      intro S Ψ Φ hS1
      rw [Finset.sum_congr rfl (fun τ (_ : τ ∈ S) => mul_sub (Ψ τ) (f x) (Φ τ)),
        Finset.sum_sub_distrib, ← Finset.sum_mul, hS1, one_mul]
    have hsumle : ∀ (S : Finset (Fin d → ℕ)) (Ψ Φ : (Fin d → ℕ) → ℝ) (c : ℝ),
        (∑ τ ∈ S, Ψ τ) = 1 → (∀ τ ∈ S, 0 ≤ Ψ τ) →
        (∀ τ ∈ S, Ψ τ ≠ 0 → |f x - Φ τ| ≤ c) →
        |∑ τ ∈ S, Ψ τ * (f x - Φ τ)| ≤ c := by
      intro S Ψ Φ c hS1 hS2 hS3
      calc |∑ τ ∈ S, Ψ τ * (f x - Φ τ)| ≤ ∑ τ ∈ S, |Ψ τ * (f x - Φ τ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ τ ∈ S, Ψ τ * c := by
            refine Finset.sum_le_sum (fun τ hτ => ?_)
            rw [abs_mul, abs_of_nonneg (hS2 τ hτ)]
            by_cases h0 : Ψ τ = 0
            · rw [h0, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hS3 τ hτ h0) (hS2 τ hτ)
        _ = c := by rw [← Finset.sum_mul, hS1, one_mul]
    have hPsi1 : (∑ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (2 ^ J + 1)),
        LNN.gridWeight d (2 ^ J) τ x) = 1 := hψsum x hx
    have hbd : ∀ τ ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (2 ^ J + 1)),
        LNN.gridWeight d (2 ^ J) τ x ≠ 0 →
        |f x - (∑ alpha ∈ (Fintype.piFinset
              (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
              (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
            (LNN.multiDeriv alpha (LNN.cube d) f (LNN.gridVertex d (2 ^ J) τ) /
                (∏ j, (Nat.factorial (alpha j) : ℝ))) *
              (∏ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (alpha j)))|
          ≤ C1 * B * ((Real.sqrt (d : ℝ)) ^ s * ((2 ^ J : ℕ) : ℝ) ^ (-s)) := by
      intro τ hτ hne
      have hτle : ∀ j, τ j ≤ 2 ^ J := fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hτ) j))
      have hvertex : LNN.gridVertex d (2 ^ J) τ ∈ LNN.cube d := by
        intro j _
        show (0 : ℝ) ≤ (τ j : ℝ) / ((2 ^ J : ℕ) : ℝ) ∧
          (τ j : ℝ) / ((2 ^ J : ℕ) : ℝ) ≤ 1
        refine ⟨by positivity, ?_⟩
        rw [div_le_one hKposR]
        exact_mod_cast hτle j
      have hsupp := hψsupp x hx τ hτle hne
      have hcoord : ∀ j, |x j - LNN.gridVertex d (2 ^ J) τ j| ≤
          1 / ((2 ^ J : ℕ) : ℝ) := fun j => (hsupp.1 j).le
      have hnorm : LNN.euclidNorm (x - LNN.gridVertex d (2 ^ J) τ) ≤
          Real.sqrt (d : ℝ) / ((2 ^ J : ℕ) : ℝ) := by
        have h1 : LNN.euclidNorm (x - LNN.gridVertex d (2 ^ J) τ) ≤
            Real.sqrt ((d : ℝ) * (1 / ((2 ^ J : ℕ) : ℝ)) ^ 2) := by
          unfold LNN.euclidNorm
          refine Real.sqrt_le_sqrt ?_
          calc ∑ j, (x - LNN.gridVertex d (2 ^ J) τ) j ^ 2
              = ∑ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ 2 := by
                simp only [Pi.sub_apply]
            _ ≤ ∑ _j : Fin d, (1 / ((2 ^ J : ℕ) : ℝ)) ^ 2 := by
                refine Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => ?_)
                obtain ⟨hlo, hhi⟩ := abs_le.mp (hcoord j)
                have h1' : (0 : ℝ) ≤ 1 / ((2 ^ J : ℕ) : ℝ) -
                    (x j - LNN.gridVertex d (2 ^ J) τ j) := by linarith
                have h2' : (0 : ℝ) ≤ 1 / ((2 ^ J : ℕ) : ℝ) +
                    (x j - LNN.gridVertex d (2 ^ J) τ j) := by linarith
                nlinarith [mul_nonneg h1' h2']
            _ = (d : ℝ) * (1 / ((2 ^ J : ℕ) : ℝ)) ^ 2 := by
                simp
        refine h1.trans (le_of_eq ?_)
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), div_eq_mul_inv]
        ring
      have hstep : (LNN.euclidNorm (x - LNN.gridVertex d (2 ^ J) τ)) ^ s ≤
          (Real.sqrt (d : ℝ)) ^ s * ((2 ^ J : ℕ) : ℝ) ^ (-s) := by
        have hnn : (0 : ℝ) ≤ LNN.euclidNorm (x - LNN.gridVertex d (2 ^ J) τ) := by
          unfold LNN.euclidNorm
          exact Real.sqrt_nonneg _
        have h1 : (LNN.euclidNorm (x - LNN.gridVertex d (2 ^ J) τ)) ^ s ≤
            (Real.sqrt (d : ℝ) / ((2 ^ J : ℕ) : ℝ)) ^ s :=
          Real.rpow_le_rpow hnn hnorm hs0
        have h2 : (Real.sqrt (d : ℝ) / ((2 ^ J : ℕ) : ℝ)) ^ s =
            (Real.sqrt (d : ℝ)) ^ s * ((2 ^ J : ℕ) : ℝ) ^ (-s) := by
          rw [div_eq_mul_inv,
            Real.mul_rpow (Real.sqrt_nonneg _) (inv_nonneg.mpr hKposR.le),
            Real.inv_rpow hKposR.le, ← Real.rpow_neg hKposR.le]
        rw [h2] at h1
        exact h1
      have hT := hTaylor B hB f hf (LNN.gridVertex d (2 ^ J) τ) hvertex x hx
      refine hT.trans ?_
      exact mul_le_mul_of_nonneg_left hstep (mul_nonneg hC1pos.le hB)
    have hmain := hsplit (Fintype.piFinset (fun _ : Fin d => Finset.range (2 ^ J + 1)))
      (fun τ => LNN.gridWeight d (2 ^ J) τ x)
      (fun τ => ∑ alpha ∈ (Fintype.piFinset
            (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
            (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
          (LNN.multiDeriv alpha (LNN.cube d) f (LNN.gridVertex d (2 ^ J) τ) /
              (∏ j, (Nat.factorial (alpha j) : ℝ))) *
            (∏ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (alpha j)))
      hPsi1
    rw [hmain]
    have hfin := hsumle (Fintype.piFinset (fun _ : Fin d => Finset.range (2 ^ J + 1)))
      (fun τ => LNN.gridWeight d (2 ^ J) τ x)
      (fun τ => ∑ alpha ∈ (Fintype.piFinset
            (fun _ : Fin d => Finset.range (Nat.ceil s - 1 + 1))).filter
            (fun alpha => (∑ j, alpha j) ≤ Nat.ceil s - 1),
          (LNN.multiDeriv alpha (LNN.cube d) f (LNN.gridVertex d (2 ^ J) τ) /
              (∏ j, (Nat.factorial (alpha j) : ℝ))) *
            (∏ j, (x j - LNN.gridVertex d (2 ^ J) τ j) ^ (alpha j)))
      (C1 * B * ((Real.sqrt (d : ℝ)) ^ s * ((2 ^ J : ℕ) : ℝ) ^ (-s)))
      hPsi1
      (fun τ hτ => (hψnn x hx τ (fun j =>
        Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hτ) j)))).1)
      hbd
    refine hfin.trans (le_of_eq ?_)
    rw [hcast]
    ring
  unfold LNN.supNormOn
  refine Real.sSup_le ?_ hbnonneg
  rintro _ ⟨x, hx, rfl⟩
  exact key x hx
  /- @proof-region region.target-node.session.2c173ad1027e4d65 end -/

end Statlib.Imported

