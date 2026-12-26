import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Vocabulary
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ProvedNodes.Node_4131564736_8cf8ef2f_98f48a59
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ExternalNodes.Node_db4d645b77957b8d955d
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.ExternalNodes.Node_4e38c0b212aeaf238af1

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem uniform_clique_overlap_moment_bound_ceb39b98 : ∀ (m k D : ℕ) (μ : ℝ)
    (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hμ : 0 < μ),
    letI : MeasurableSpace (Set (Edge m)) := ⊤
    let ν : Measure (Set (Edge m)) :=
      (Fintype.card (Equiv.Perm (Fin m)) : ENNReal)⁻¹ •
        ∑ π : Equiv.Perm (Fin m), Measure.dirac (cliqueEdges m k π)
    IsProbabilityMeasure ν ∧
      (∫ S, ∫ S', (∑ d ∈ Finset.range (D + 1),
        μ ^ (2 * d) * ((S ∩ S').ncard : ℝ) ^ d / (Nat.factorial d : ℝ)) ∂ν ∂ν)
        ≤ 1 + ∑ d ∈ Finset.Icc 1 D,
          ((2 : ℝ) ^ d * μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
            ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d) := by
  /- @proof-region region.target-node.session.2551fd015d8fe485 begin -/
  intro m k D μ hm hk1 hkm hμ
  letI : MeasurableSpace (Set (Edge m)) := ⊤
  dsimp only
  constructor
  · constructor
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin m)) :=
      Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
    have h0 : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ 0 := by
      exact_mod_cast hpos.ne'
    have ht : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
    simp [Measure.coe_finset_sum, ENNReal.inv_mul_cancel h0 ht]
  · let ν : Measure (Set (Edge m)) :=
      (Fintype.card (Equiv.Perm (Fin m)) : ENNReal)⁻¹ •
        ∑ π : Equiv.Perm (Fin m), Measure.dirac (cliqueEdges m k π)
    change (∫ S, ∫ S', (∑ d ∈ Finset.range (D + 1),
        μ ^ (2 * d) * ((S ∩ S').ncard : ℝ) ^ d / (Nat.factorial d : ℝ)) ∂ν ∂ν)
        ≤ 1 + ∑ d ∈ Finset.Icc 1 D,
          ((2 : ℝ) ^ d * μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
            ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d)
    have hInt :
        (∫ S, ∫ S', (∑ d ∈ Finset.range (D + 1),
          μ ^ (2 * d) * ((S ∩ S').ncard : ℝ) ^ d / (Nat.factorial d : ℝ)) ∂ν ∂ν)
          = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
            ((Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
              ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
                (∑ d ∈ Finset.range (D + 1),
                  μ ^ (2 * d) *
                    ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                      (Nat.factorial d : ℝ))) := by
      simp [ν, integral_smul_measure, integral_finset_sum_measure, integral_dirac]
      rw [← Finset.mul_sum]
    rw [hInt]
    set N : ℕ := Fintype.card (Equiv.Perm (Fin m)) with hNdef
    set c : ℝ := (N : ℝ)⁻¹ with hcdef
    have hAcomm :
        (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ∑ d ∈ Finset.range (D + 1),
            μ ^ (2 * d) *
              ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                (Nat.factorial d : ℝ))
        = ∑ d ∈ Finset.range (D + 1),
          ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
            μ ^ (2 * d) *
              ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                (Nat.factorial d : ℝ) := by
      calc
        (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          ∑ d ∈ Finset.range (D + 1),
            μ ^ (2 * d) *
              ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                (Nat.factorial d : ℝ))
          = ∑ σ : Equiv.Perm (Fin m), ∑ π : Equiv.Perm (Fin m),
              ∑ d ∈ Finset.range (D + 1),
                μ ^ (2 * d) *
                  ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                    (Nat.factorial d : ℝ) := Finset.sum_comm
        _ = ∑ σ : Equiv.Perm (Fin m), ∑ d ∈ Finset.range (D + 1),
              ∑ π : Equiv.Perm (Fin m),
                μ ^ (2 * d) *
                  ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                    (Nat.factorial d : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro σ _
              exact Finset.sum_comm
        _ = ∑ d ∈ Finset.range (D + 1),
              ∑ σ : Equiv.Perm (Fin m), ∑ π : Equiv.Perm (Fin m),
                μ ^ (2 * d) *
                  ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                    (Nat.factorial d : ℝ) := Finset.sum_comm
        _ = ∑ d ∈ Finset.range (D + 1),
              ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
                μ ^ (2 * d) *
                  ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                    (Nat.factorial d : ℝ) := by
              refine Finset.sum_congr rfl ?_
              intro d _
              exact Finset.sum_comm
    rw [hAcomm]
    have hrange : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    have hNpos : 0 < N := by
      rw [hNdef]
      exact Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
    have hNfact : N = m.factorial := by
      rw [hNdef]
      simpa using (Fintype.card_perm (α := Fin m))
    have hNne : (N : ℝ) ≠ 0 := by
      exact_mod_cast hNpos.ne'
    have hcc : c * c = (1 : ℝ) / ((m.factorial : ℝ) ^ 2) := by
      rw [hcdef]
      have hNcast : (N : ℝ) = (m.factorial : ℝ) := by exact_mod_cast hNfact
      rw [hNcast, one_div, ← inv_pow]
      ring
    have hF0 :
        (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          μ ^ (2 * 0) *
            ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ 0 /
              (Nat.factorial 0 : ℝ)) = (N : ℝ) ^ 2 := by
      simp [hNdef, pow_two]
    have hzero :
        c * (c * (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          μ ^ (2 * 0) *
            ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ 0 /
              (Nat.factorial 0 : ℝ))) = 1 := by
      rw [hF0, hcdef]
      field_simp [hNne]
    have hFbound (d : ℕ) (hd : 1 ≤ d) :
        c * (c * (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          μ ^ (2 * d) *
            ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
              (Nat.factorial d : ℝ)))
        ≤ ((2 : ℝ) ^ d * μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
            ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d) := by
      let a : ℝ := μ ^ (2 * d) / (Nat.factorial d : ℝ)
      let S : ℝ := ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d
      have hsumfac :
          (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
            μ ^ (2 * d) *
              ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
                (Nat.factorial d : ℝ)) = a * S := by
        dsimp [a, S]
        simp only [div_eq_mul_inv]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro π _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro σ _
        ring
      have hfacpos : 0 < (Nat.factorial d : ℝ) := by
        exact_mod_cast Nat.factorial_pos d
      have ha : 0 ≤ a := by
        dsimp [a]
        exact div_nonneg (pow_nonneg hμ.le (2 * d)) hfacpos.le
      have hchild := permutation_clique_overlap_moment_bound_8cf8ef2f m k d hm hk1 hkm hd
      calc
        c * (c * (∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
          μ ^ (2 * d) *
            ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
              (Nat.factorial d : ℝ)))
            = c * (c * (a * S)) := by rw [hsumfac]
        _ = a * (c * c * S) := by ring
        _ = a * ((1 : ℝ) / ((m.factorial : ℝ) ^ 2) * S) := by rw [hcc]
        _ ≤ a * ((2 : ℝ) ^ d *
              ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d)) := by
              exact mul_le_mul_of_nonneg_left hchild ha
        _ = ((2 : ℝ) ^ d * μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
              ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d) := by
              ring
    let G : ℕ → ℝ := fun d =>
      ∑ π : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        μ ^ (2 * d) *
          ((cliqueEdges m k π ∩ cliqueEdges m k σ).ncard : ℝ) ^ d /
            (Nat.factorial d : ℝ)
    let B : ℕ → ℝ := fun d =>
      ((2 : ℝ) ^ d * μ ^ (2 * d) / (Nat.factorial d : ℝ)) *
        ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) * (m : ℝ) / (k : ℝ) ^ 2)) ^ (2 * d)
    have hdistG :
        c * (c * (∑ d ∈ Finset.Icc 1 D, G d))
          = ∑ d ∈ Finset.Icc 1 D, c * (c * G d) := by
      calc
        c * (c * (∑ d ∈ Finset.Icc 1 D, G d))
            = (c * c) * (∑ d ∈ Finset.Icc 1 D, G d) := by ring
        _ = ∑ d ∈ Finset.Icc 1 D, (c * c) * G d := by rw [Finset.mul_sum]
        _ = ∑ d ∈ Finset.Icc 1 D, c * (c * G d) := by
              refine Finset.sum_congr rfl ?_
              intro d _
              ring
    have hsumIcc :
        c * (c * (∑ d ∈ Finset.Icc 1 D, G d))
          ≤ ∑ d ∈ Finset.Icc 1 D, B d := by
      rw [hdistG]
      refine Finset.sum_le_sum ?_
      intro d hd
      exact hFbound d (Finset.mem_Icc.mp hd).1
    have hzeroG : c * (c * G 0) = 1 := hzero
    change c * (c * (G 0 + ∑ d ∈ Finset.Icc 1 D, G d))
      ≤ 1 + ∑ d ∈ Finset.Icc 1 D, B d
    calc
      c * (c * (G 0 + ∑ d ∈ Finset.Icc 1 D, G d))
          = c * (c * G 0) + c * (c * (∑ d ∈ Finset.Icc 1 D, G d)) := by ring
      _ ≤ 1 + ∑ d ∈ Finset.Icc 1 D, B d := by
            rw [hzeroG]
            exact add_le_add (le_refl 1) hsumIcc
  /- @proof-region region.target-node.session.2551fd015d8fe485 end -/

end Statlib.Imported

