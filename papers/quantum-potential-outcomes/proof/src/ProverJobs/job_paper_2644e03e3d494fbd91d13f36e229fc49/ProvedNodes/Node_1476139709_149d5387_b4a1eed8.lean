import Lean
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Vocabulary
import ProverJobs.job_paper_2644e03e3d494fbd91d13f36e229fc49.Base

namespace PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2644e03e3d494fbd91d13f36e229fc49.Statlib.Imported
open scoped BigOperators ComplexOrder

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder

set_option autoImplicit false in
theorem density_population_realization_149d5387 : ∀ {d n : ℕ} {S R : Type*} [Fintype S] [Fintype R] {Outcome : R → Type*}
    [∀ r : R, Fintype (Outcome r)]
    (D : ATEIdentificationDesign d n S R Outcome) (s : S)
    (rho : ATEMatrix d) (h_rho : rho ∈ ATEDensitySet d),
    ∃ Q : ATEPopulation D, ATEAverageState Q s = rho := by
  /- @proof-region region.target-node.session.4d1ce8a33c62c877 begin -/
  intro d n S R _ _ Outcome _ D s rho hrho
  classical
  obtain ⟨hpsd, htr⟩ : rho.PosSemidef ∧ rho.trace = 1 := hrho
  have hnonneg (r : R) (y : Outcome r) : 0 ≤ ATETracePair ((D.povm r).effect y) rho := by
    obtain ⟨T, hT⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hpsd
    let M := (D.povm r).effect y
    have hpos : (T * M * T.conjTranspose).PosSemidef :=
      ((D.povm r).positive y).mul_mul_conjTranspose_same T
    have hcyc : (M * (T.conjTranspose * T)).trace = (T * M * T.conjTranspose).trace := by
      rw [← mul_assoc, Matrix.trace_mul_comm (M * T.conjTranspose) T, mul_assoc]
    change 0 ≤ (M * rho).trace.re
    rw [hT, hcyc]
    exact (Complex.nonneg_iff.mp hpos.trace_nonneg).1
  have htotal (r : R) : (∑ y : Outcome r, ATETracePair ((D.povm r).effect y) rho) = 1 := by
    unfold ATETracePair
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, (D.povm r).normalized,
      one_mul, htr]
    simp
  let K (r : R) : PMF (Outcome r) := PMF.ofFintype
    (fun y => ENNReal.ofReal (ATETracePair ((D.povm r).effect y) rho)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hnonneg r y), htotal]
      simp)
  have hK (r : R) (y : Outcome r) : (K r y).toReal = ATETracePair ((D.povm r).effect y) rho := by
    unfold K
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hnonneg r y)]
  have hmass : (∑ gamma : ATEAllocation n D.arms, D.assignment gamma) = 1 := by
    simpa only [tsum_fintype] using D.assignment.tsum_coe
  have hassignment : (∑ gamma : ATEAllocation n D.arms, (D.assignment gamma).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun gamma _ => D.assignment.apply_ne_top gamma), hmass]
    simp
  have hmarginal (r : R) (y : Outcome r) :
      (∑ gamma : ATEAllocation n D.arms, (D.assignment gamma).toReal * (K r y).toReal) =
        (K r y).toReal := by
    rw [← Finset.sum_mul, hassignment, one_mul]
  let Q : ATEPopulation D := {
    potentialState := fun _ _ => ⟨rho, ⟨hpsd, htr⟩⟩
    potential := fun _ _ r _ => K r
    observed := fun _ g _ _ => K g.val.2
    born := fun _ _ r y => (hmarginal r y).trans (hK r y)
    randomized := fun _ g _ _ y => (hmarginal g.val.2 y).symm
    consistency := fun _ _ _ _ _ => rfl }
  have hQ : ATEAverageState Q s = rho := by
    change (n : ℝ)⁻¹ • (∑ _i : Fin n, rho) = rho
    rw [Finset.sum_const]
    change (n : ℝ)⁻¹ • (Fintype.card (Fin n) • rho) = rho
    rw [Fintype.card_fin]
    have hsmul : n • rho = (n : ℝ) • rho := by norm_cast
    rw [hsmul]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt D.pop_pos)) rho
  exact ⟨Q, hQ⟩
  /- @proof-region region.target-node.session.4d1ce8a33c62c877 end -/

end Statlib.Imported

