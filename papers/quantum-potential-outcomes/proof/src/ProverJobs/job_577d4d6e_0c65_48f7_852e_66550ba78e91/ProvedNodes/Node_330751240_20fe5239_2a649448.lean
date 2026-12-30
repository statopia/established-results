import Lean
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Vocabulary
import ProverJobs.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Base

namespace PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumInterior then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumInterior))
open _root_.PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported.QuantumInterior
open QuantumInterior

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumInterior then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumInterior))
open _root_.PaperProofTasks.job_577d4d6e_0c65_48f7_852e_66550ba78e91.Statlib.Imported.QuantumInterior

set_option autoImplicit false in
theorem compatible_difference_span_20fe5239 : ∀ {d m : ℕ}
    (E : Fin m → Square d) (p : Fin m → ℝ)
    (hPos : ∃ rho0 : Square d, rho0 ∈ compatibleStates E p ∧ rho0.PosDef),
    (↑(Submodule.span ℝ {H : Square d | ∃ rho1 : Square d,
      rho1 ∈ compatibleStates E p ∧ ∃ rho2 : Square d,
        rho2 ∈ compatibleStates E p ∧ H = rho1 - rho2}) : Set (Square d)) =
      {H : Square d | H.IsHermitian ∧ H.trace = (0 : ℂ) ∧
        measurementMap E H = (0 : Fin m → ℝ)} := by
  /- @proof-region region.target-node.session.204ab7a116a4f76d begin -/
  classical
  intro d m E p hPos
  let S : Set (Square d) := {H | ∃ rho1 ∈ compatibleStates E p,
    ∃ rho2 ∈ compatibleStates E p, H = rho1 - rho2}
  have compat : ∀ {X : Square d}, X ∈ compatibleStates E p ↔
      X.PosSemidef ∧ X.trace = 1 ∧ measurementMap E X = p := by
    intro X
    change (X.PosSemidef ∧ X.trace = 1) ∧ measurementMap E X = p ↔ _
    tauto
  have measAdd (X Y : Square d) :
      measurementMap E (X + Y) = measurementMap E X + measurementMap E Y := by
    funext j
    simp [measurementMap, response, mul_add, Matrix.trace_add, Complex.add_re]
  have measSub (X Y : Square d) :
      measurementMap E (X - Y) = measurementMap E X - measurementMap E Y := by
    funext j
    simp [measurementMap, response, mul_sub, Matrix.trace_sub, Complex.sub_re]
  have measSmul (r : ℝ) (X : Square d) :
      measurementMap E (r • X) = r • measurementMap E X := by
    funext j
    simp [measurementMap, response, Matrix.trace_smul]
  have perturb (A H : Square d) (hA : A.PosDef) (hH : H.IsHermitian) :
      ∃ t : ℝ, 0 < t ∧ (A + t • H).PosSemidef := by
    have shiftPSD (X : Square d) (hX : X.IsHermitian) (a b : ℝ)
        (hab : ∀ i, 0 ≤ a + b * hX.eigenvalues i) :
        (a • (1 : Square d) + b • X).PosSemidef := by
      let D : Square d := Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)
      let U := hX.eigenvectorUnitary
      let f := Unitary.conjStarAlgAut ℝ (Square d) U
      have hXf : X = f D := hX.spectral_theorem
      have hDiag : a • (1 : Square d) + b • D =
          Matrix.diagonal (fun i => ((a + b * hX.eigenvalues i : ℝ) : ℂ)) := by
        rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, show D = _ from rfl,
          ← Matrix.diagonal_smul, Matrix.diagonal_add]
        congr 1
        funext i
        simp [Complex.real_smul]
      have hPSD : (a • (1 : Square d) + b • D).PosSemidef := by
        rw [hDiag, Matrix.posSemidef_diagonal_iff]
        intro i
        exact RCLike.ofReal_nonneg.mpr (hab i)
      have hf : f (a • (1 : Square d) + b • D) = a • (1 : Square d) + b • X := by
        simp [hXf]
      rw [← hf]
      simpa only [f, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hPSD.mul_mul_conjTranspose_same (U : Square d)
    let hAh := hA.isHermitian
    have hEig : ∀ i, 0 < hAh.eigenvalues i := hAh.posDef_iff_eigenvalues_pos.mp hA
    obtain ⟨δ, hδ, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ hAh.eigenvalues i := by
      by_cases hd : Nonempty (Fin d)
      · letI := hd
        obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ hAh.eigenvalues Finset.univ_nonempty
        exact ⟨_, hEig i, fun j => hi j (by simp)⟩
      · exact ⟨1, by norm_num, fun i => (hd ⟨i⟩).elim⟩
    let c : ℝ := 1 + ∑ i, |hH.eigenvalues i|
    have hc : 0 < c := by
      have hn : 0 ≤ ∑ i, |hH.eigenvalues i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      dsimp [c]
      linarith
    have hHshift : (c • (1 : Square d) + H).PosSemidef := by
      simpa using shiftPSD H hH c 1 (fun i => by
        have hi : |hH.eigenvalues i| ≤ ∑ j, |hH.eigenvalues j| :=
          Finset.single_le_sum (fun j _ => abs_nonneg (hH.eigenvalues j)) (by simp)
        have hlo := neg_abs_le (hH.eigenvalues i)
        dsimp [c]
        linarith)
    have hAshift : (A - δ • (1 : Square d)).PosSemidef := by
      have hs := shiftPSD A hAh (-δ) 1 (fun i => by linarith [hδA i])
      simpa [sub_eq_add_neg, add_comm] using hs
    let t := δ / c
    have ht : 0 < t := div_pos hδ hc
    have htc : t * c = δ := by
      dsimp [t]
      field_simp [ne_of_gt hc]
    refine ⟨t, ht, ?_⟩
    have hs := hAshift.add (hHshift.smul ht.le)
    rw [smul_add, smul_smul, htc] at hs
    convert hs using 1 <;> abel
  change (↑(Submodule.span ℝ S) : Set (Square d)) = _
  apply Set.Subset.antisymm
  · intro H hH
    change H.IsHermitian ∧ H.trace = 0 ∧ measurementMap E H = 0
    refine Submodule.span_induction (p := fun X _ =>
      X.IsHermitian ∧ X.trace = 0 ∧ measurementMap E X = 0) ?_ ?_ ?_ ?_ hH
    · rintro X ⟨A, hA, B, hB, rfl⟩
      obtain ⟨hAs, hAt, hAm⟩ := compat.mp hA
      obtain ⟨hBs, hBt, hBm⟩ := compat.mp hB
      exact ⟨hAs.isHermitian.sub hBs.isHermitian,
        by simp [Matrix.trace_sub, hAt, hBt], by simp [measSub, hAm, hBm]⟩
    · refine ⟨by simp [Matrix.IsHermitian], by simp, ?_⟩
      funext j
      simp [measurementMap, response]
    · rintro X Y _ _ ⟨hX, hXt, hXm⟩ ⟨hY, hYt, hYm⟩
      exact ⟨hX.add hY, by simp [Matrix.trace_add, hXt, hYt],
        by simp [measAdd, hXm, hYm]⟩
    · rintro r X _ ⟨hX, hXt, hXm⟩
      refine ⟨?_, by simp [Matrix.trace_smul, hXt], by simp [measSmul, hXm]⟩
      change (r • X).conjTranspose = r • X
      have hX' : X.conjTranspose = X := hX
      have hs : (r • X).conjTranspose = r • X.conjTranspose := by
        ext i j
        simp [Matrix.conjTranspose]
      rw [hs, hX']
  · intro H hH
    obtain ⟨hHh, hHt, hHm⟩ := hH
    obtain ⟨A, hAc, hA⟩ := hPos
    obtain ⟨t, ht, hAtH⟩ := perturb A H hA hHh
    obtain ⟨_, hAt, hAm⟩ := compat.mp hAc
    have hC : A + t • H ∈ compatibleStates E p :=
      compat.mpr ⟨hAtH, by simp [Matrix.trace_add, Matrix.trace_smul, hAt, hHt],
        by simp [measAdd, measSmul, hAm, hHm]⟩
    have hGen : t • H ∈ S := ⟨A + t • H, hC, A, hAc, by abel⟩
    have hSpan := (Submodule.span ℝ S).smul_mem t⁻¹ (Submodule.subset_span hGen)
    simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using hSpan
  /- @proof-region region.target-node.session.204ab7a116a4f76d end -/

end Statlib.Imported

