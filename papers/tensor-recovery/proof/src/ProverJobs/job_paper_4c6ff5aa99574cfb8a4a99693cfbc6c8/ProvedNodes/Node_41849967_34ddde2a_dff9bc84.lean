import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_1365592862_2597849b_0b3d0670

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
theorem statopia_math_node_41849967_34ddde2a : ∀ (C1 C : ℝ) (hC1pos : 0 < C1) (hCpos : 0 < C) (hC1ge4 : 4 ≤ C1) (hCge128 : 128 ≤ C)
    (m : ℕ) (hm : 0 < m)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    (Omega : Type*) [MeasurableSpace Omega]
    (mu : Measure Omega) [IsProbabilityMeasure mu]
    (c : Fin m → ℝ) (hc : c ≠ 0)
    (K sigma : ℝ) (hK : 0 < K) (hsigma : 0 < sigma)
    (Z : Fin m → Omega → H)
    (hZmeas : ∀ i, Measurable (Z i))
    (hZindep : iIndepFun (fun i => Z i) mu)
    (hZint : ∀ i, Integrable (Z i) mu)
    (hZ2 : ∀ i, MemLp (Z i) 2 mu)
    (hZsq : ∀ i, Integrable (fun omega => ‖Z i omega‖ ^ 2) mu)
    (hZcenter : ∀ i, ∫ omega, Z i omega ∂mu = 0)
    (hZpsi : ∀ i, wobPsi1Norm (fun omega => ‖Z i omega‖) mu ≤ ENNReal.ofReal K)
    (hZsecond : ∀ i, ∫ omega, ‖Z i omega‖ ^ 2 ∂mu ≤ sigma ^ 2)
    (hZzero : sigma = 0 → ∀ i, ∀ᵐ omega ∂mu, Z i omega = 0)
    (u : ℝ) (hu : 1 ≤ u),
    mu {omega | C * (sigma * wobCoeffL2 c * Real.sqrt u
            + K * wobEll C1 K sigma * wobCoeffLinf c * u)
          < ‖∑ i, c i • Z i omega‖}
      ≤ ENNReal.ofReal (2 * Real.exp (-u)) := by
  /- @proof-region region.target-node.session.0662f35eca2bcac1 begin -/
  intro C1 C hC1pos hCpos hC1ge4 hCge128 m hm H iH1 iH2 iH3 iH4 iH5 Ω iΩ mu imu c hc K σ hK
    hσpos Z hZmeas hZindep hZint hZ2 hZsq hZcenter hZpsi hZsecond hZzero u hu
  set B : ℝ := σ * wobCoeffL2 c with hBdef
  set D : ℝ := K * wobEll C1 K σ * wobCoeffLinf c with hDdef
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hex : ∃ i, c i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hc (funext h)
  obtain ⟨i0, hi0⟩ := hex
  have hsumpos : 0 < ∑ i, c i ^ 2 := by
    have hsingle : c i0 ^ 2 ≤ ∑ i, c i ^ 2 :=
      Finset.single_le_sum (s := Finset.univ) (f := fun i => c i ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ i0)
    have hpos_i : 0 < c i0 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi0))
    linarith
  have hell : 0 < wobEll C1 K σ := by
    unfold wobEll wobLogPlus
    rw [if_neg (ne_of_gt hσpos)]
    have h : (0:ℝ) ≤ max (Real.log (C1 * K / σ)) 0 := le_max_right (Real.log (C1 * K / σ)) 0
    linarith
  have hLinf : 0 < wobCoeffLinf c := by
    rw [wobCoeffLinf]
    have h1 : (0:ℝ) < |c i0| := abs_pos.mpr hi0
    have hbdd : BddAbove (Set.range fun i => |c i|) := by
      refine ⟨(∑ i, |c i|) + 1, fun y hy => ?_⟩
      obtain ⟨i, rfl⟩ := hy
      have hle : |c i| ≤ ∑ j, |c j| :=
        Finset.single_le_sum (s := Finset.univ) (f := fun j => |c j|)
          (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)
      linarith
    have h2 : |c i0| ≤ ⨆ i, |c i| := le_ciSup hbdd i0
    linarith
  have hBpos : 0 < B := by
    rw [hBdef, wobCoeffL2]
    exact mul_pos hσpos (Real.sqrt_pos.2 hsumpos)
  have hDpos : 0 < D := by
    rw [hDdef]
    exact mul_pos (mul_pos hK hell) hLinf
  have hbern : ∀ x : ℝ, 0 < x → mu {ω | x ≤ ‖∑ i, c i • Z i ω‖}
      ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (2 * (B ^ 2 + 32 * D * x))))) := by
    intro x hx
    have h := statopia_math_node_1365592862_2597849b C1 K σ hC1ge4 hK hσpos m hm H Ω mu c hc Z
      hZmeas hZindep hZint hZ2 hZsq hZcenter hZpsi hZsecond x hx
    simpa [hBdef, hDdef] using h
  have hu0 : (0:ℝ) ≤ u := by linarith
  have hxpos : 0 < C * (B * Real.sqrt u + D * u) := by
    have h3 : 0 < Real.sqrt u := Real.sqrt_pos.2 (by linarith)
    have h2 : 0 < B * Real.sqrt u + D * u := by
      have h4 : 0 < B * Real.sqrt u := mul_pos hBpos h3
      have h5 : 0 < D * u := mul_pos hDpos (by linarith)
      linarith
    exact mul_pos hCpos h2
  have hkey : u ≤ (C * (B * Real.sqrt u + D * u)) ^ 2
      / (2 * (B ^ 2 + 32 * D * (C * (B * Real.sqrt u + D * u)))) := by
    set x : ℝ := C * (B * Real.sqrt u + D * u) with hxdef
    have hx0 : 0 < x := hxpos
    have hx1 : C * B * Real.sqrt u ≤ x := by
      have hCDu0 : (0:ℝ) ≤ C * D * u := mul_nonneg (mul_nonneg hCpos.le hDpos.le) hu0
      rw [hxdef]
      nlinarith
    have hx2 : 128 * D * u ≤ x := by
      have hCDu : C * D * u ≤ C * (B * Real.sqrt u + D * u) := by
        have hCB0 : (0:ℝ) ≤ C * B * Real.sqrt u :=
          mul_nonneg (mul_nonneg hCpos.le hBpos.le) (Real.sqrt_nonneg u)
        nlinarith
      have hprod : 128 * (D * u) ≤ C * (D * u) :=
        mul_le_mul_of_nonneg_right hCge128 (mul_nonneg hDpos.le hu0)
      rw [hxdef]
      nlinarith
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (B ^ 2 + 32 * D * x))]
    by_cases hcase : 32 * D * x ≤ B ^ 2
    · have hm1 : u * (32 * D * x) ≤ u * B ^ 2 := mul_le_mul_of_nonneg_left hcase hu0
      have hsq : C ^ 2 * (B ^ 2 * u) ≤ x * x := by
        have h1 : (0:ℝ) ≤ C * B * Real.sqrt u := by positivity
        have h := mul_self_le_mul_self h1 hx1
        have hs : Real.sqrt u * Real.sqrt u = u := by
          simpa [pow_two] using Real.sq_sqrt hu0
        have hfac : (C * B * Real.sqrt u) * (C * B * Real.sqrt u) = C ^ 2 * (B ^ 2 * u) := by
          calc (C * B * Real.sqrt u) * (C * B * Real.sqrt u)
              = (C ^ 2 * B ^ 2) * (Real.sqrt u * Real.sqrt u) := by ring
            _ = C ^ 2 * (B ^ 2 * u) := by rw [hs]; ring
        linarith [h, hfac]
      have h4 : 4 * (B ^ 2 * u) ≤ C ^ 2 * (B ^ 2 * u) := by
        have hC2 : (4:ℝ) ≤ C ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_right hC2 (by positivity)
      nlinarith
    · push_neg at hcase
      have hle : B ^ 2 + 32 * D * x ≤ 2 * (32 * D * x) := by linarith
      have hm2 : u * (B ^ 2 + 32 * D * x) ≤ u * (2 * (32 * D * x)) :=
        mul_le_mul_of_nonneg_left hle hu0
      have hprod : (128 * D * u) * x ≤ x * x := mul_le_mul_of_nonneg_right hx2 hx0.le
      nlinarith
  have hsub : {ω | C * (σ * wobCoeffL2 c * Real.sqrt u + K * wobEll C1 K σ * wobCoeffLinf c * u)
        < ‖∑ i, c i • Z i ω‖}
      ⊆ {ω | C * (B * Real.sqrt u + D * u) ≤ ‖∑ i, c i • Z i ω‖} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [hBdef, hDdef]
    exact le_of_lt hω
  calc mu {ω | C * (σ * wobCoeffL2 c * Real.sqrt u + K * wobEll C1 K σ * wobCoeffLinf c * u) < ‖∑ i, c i • Z i ω‖}
      ≤ mu {ω | C * (B * Real.sqrt u + D * u) ≤ ‖∑ i, c i • Z i ω‖} := measure_mono hsub
    _ ≤ ENNReal.ofReal (2 * Real.exp (-((C * (B * Real.sqrt u + D * u)) ^ 2
          / (2 * (B ^ 2 + 32 * D * (C * (B * Real.sqrt u + D * u)))))))
        := hbern (C * (B * Real.sqrt u + D * u)) hxpos
    _ ≤ ENNReal.ofReal (2 * Real.exp (-u)) := by
        refine ENNReal.ofReal_mono ?_
        have hexp : Real.exp (-((C * (B * Real.sqrt u + D * u)) ^ 2
            / (2 * (B ^ 2 + 32 * D * (C * (B * Real.sqrt u + D * u)))))) ≤ Real.exp (-u) :=
          Real.exp_le_exp_of_le (by linarith [hkey])
        exact mul_le_mul_of_nonneg_left hexp (by norm_num : (0:ℝ) ≤ 2)
  /- @proof-region region.target-node.session.0662f35eca2bcac1 end -/

end Statlib.Imported
end

