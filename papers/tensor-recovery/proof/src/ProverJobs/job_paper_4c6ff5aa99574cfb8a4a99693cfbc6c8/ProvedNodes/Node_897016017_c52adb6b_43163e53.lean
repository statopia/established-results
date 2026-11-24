import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_2914098575_3a47d45b_6cfa7b73
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3919153483_19d29008_2846efa2

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8


open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem statopia_math_node_897016017_c52adb6b : ∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
    (Ω : Type*) [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (c : Fin m → ℝ) (K : ℝ) (hK : 0 < K)
    (Z : Fin m → Ω → Fin d1 → Fin d2 → ℝ)
    (hZmeas : ∀ i, Measurable (Z i))
    (hZpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (Z i ω)) mu ≤ ENNReal.ofReal K),
    ∀ i : Fin m,
      wobPsi1Norm (fun ω =>
        sSup {r : ℝ | ∃ u : (Sum (Fin d1) (Fin d2)) → ℝ, u ≠ 0 ∧
          r = (∑ s : Sum (Fin d1) (Fin d2),
                (∑ t : Sum (Fin d1) (Fin d2),
                  (match s, t with
                    | Sum.inl a, Sum.inr b => c i * Z i ω a b
                    | Sum.inr b, Sum.inl a => c i * Z i ω a b
                    | _, _ => 0) * u t) * u s)
              / (∑ s : Sum (Fin d1) (Fin d2), u s * u s)}) mu
      ≤ ENNReal.ofReal (K * wobCoeffLinf c) := by
  /- @proof-region region.target-node.session.26c774131750c9ad begin -/
  intro d1 d2 m hd1 hd2 hm Omega _ mu _ c K hK Z hZmeas hZpsi i
  let X : Fin m → Omega → (Sum (Fin d1) (Fin d2)) → (Sum (Fin d1) (Fin d2)) → ℝ :=
    fun i' ω' s t => match s, t with
      | Sum.inl a, Sum.inr b => c i' * Z i' ω' a b
      | Sum.inr b, Sum.inl a => c i' * Z i' ω' a b
      | _, _ => 0
  let opN : ((Sum (Fin d1) (Fin d2)) → (Sum (Fin d1) (Fin d2)) → ℝ) → ℝ :=
    fun S => sSup {r : ℝ | ∃ u : (Sum (Fin d1) (Fin d2)) → ℝ, u ≠ 0 ∧
      r = (∑ s, (∑ t, S s t * u t) * u s) / (∑ s, u s * u s)}
  change wobPsi1Norm (fun ω => opN (X i ω)) mu ≤ ENNReal.ofReal (K * wobCoeffLinf c)
  have hblock : ∀ ω, opN (X i ω) = wobMatOpNorm (fun a b => c i * Z i ω a b) := by
    intro ω
    have hdep := statopia_math_node_2914098575_3a47d45b d1 d2 hd1 hd2 (fun a b => c i * Z i ω a b)
    obtain ⟨_, _, _, _, hlast⟩ := hdep
    have hsum : ∀ u : Sum (Fin d1) (Fin d2) → ℝ,
        (∑ s, (∑ t, (X i ω) s t * u t) * u s)
          = ∑ s, (match s with
              | Sum.inl a => ∑ b, (c i * Z i ω a b) * u (Sum.inr b)
              | Sum.inr b => ∑ a, (c i * Z i ω a b) * u (Sum.inl a)) * u s := by
      intro u
      have h1 : ∀ a : Fin d1, (∑ t, (X i ω) (Sum.inl a) t * u t)
          = ∑ b, (c i * Z i ω a b) * u (Sum.inr b) := by
        intro a
        rw [Fintype.sum_sum_type (f := fun t => (X i ω) (Sum.inl a) t * u t)]
        simp [X]
      have h2 : ∀ b : Fin d2, (∑ t, (X i ω) (Sum.inr b) t * u t)
          = ∑ a, (c i * Z i ω a b) * u (Sum.inl a) := by
        intro b
        rw [Fintype.sum_sum_type (f := fun t => (X i ω) (Sum.inr b) t * u t)]
        simp [X]
      rw [Fintype.sum_sum_type (f := fun s => (∑ t, (X i ω) s t * u t) * u s),
        Fintype.sum_sum_type (f := fun s => (match s with
            | Sum.inl a => ∑ b, (c i * Z i ω a b) * u (Sum.inr b)
            | Sum.inr b => ∑ a, (c i * Z i ω a b) * u (Sum.inl a)) * u s)]
      simp only [h1, h2]
    have hEq : ∀ u : Sum (Fin d1) (Fin d2) → ℝ,
        (∑ s, (∑ t, (X i ω) s t * u t) * u s)
          = ∑ s, Sum.elim (fun a => ∑ b, c i * Z i ω a b * u (Sum.inr b))
              (fun b => ∑ a, c i * Z i ω a b * u (Sum.inl a)) s * u s := by
      intro u
      rw [hsum u]
      apply Finset.sum_congr rfl
      intro s _
      congr 1
      cases s with
      | inl a => simp [Sum.elim]
      | inr b => simp [Sum.elim]
    rw [← hlast]
    simp only [opN, hEq]
  have hscale : ∀ ω, wobMatOpNorm (fun a b => c i * Z i ω a b) = |c i| * wobMatOpNorm (Z i ω) := by
    intro ω
    simp only [wobMatOpNorm]
    rw [Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2,
      Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
    have hsmul : ((fun a b => c i * Z i ω a b) : Matrix (Fin d1) (Fin d2) ℝ)
        = c i • (Z i ω : Matrix (Fin d1) (Fin d2) ℝ) := by
      ext a b
      simp [smul_eq_mul]
    rw [hsmul]
    simp only [map_smul]
    rw [norm_smul, Real.norm_eq_abs]
  have hfun : (fun ω => opN (X i ω)) = (fun ω => |c i| * wobMatOpNorm (Z i ω)) := by
    funext ω
    rw [hblock ω, hscale ω]
  have hhom : wobPsi1Norm (fun ω => |c i| * wobMatOpNorm (Z i ω)) mu
      ≤ ENNReal.ofReal |c i| * wobPsi1Norm (fun ω => wobMatOpNorm (Z i ω)) mu :=
    statopia_math_node_3919153483_19d29008 Omega mu (|c i|) (abs_nonneg (c i))
      (fun ω => wobMatOpNorm (Z i ω))
  calc wobPsi1Norm (fun ω => opN (X i ω)) mu
      = wobPsi1Norm (fun ω => |c i| * wobMatOpNorm (Z i ω)) mu := by rw [hfun]
    _ ≤ ENNReal.ofReal |c i| * wobPsi1Norm (fun ω => wobMatOpNorm (Z i ω)) mu := hhom
    _ ≤ ENNReal.ofReal |c i| * ENNReal.ofReal K := by
        gcongr
        exact hZpsi i
    _ = ENNReal.ofReal (|c i| * K) := (ENNReal.ofReal_mul (abs_nonneg (c i))).symm
    _ ≤ ENNReal.ofReal (K * wobCoeffLinf c) := by
        apply ENNReal.ofReal_mono
        have hle : |c i| ≤ wobCoeffLinf c := by
          unfold wobCoeffLinf
          exact le_ciSup (Set.finite_range (fun j : Fin m => |c j|)).bddAbove i
        rw [mul_comm (|c i|) K]
        exact mul_le_mul_of_nonneg_left hle (le_of_lt hK)

  /- @proof-region region.target-node.session.26c774131750c9ad end -/

end Statlib.Imported
end

