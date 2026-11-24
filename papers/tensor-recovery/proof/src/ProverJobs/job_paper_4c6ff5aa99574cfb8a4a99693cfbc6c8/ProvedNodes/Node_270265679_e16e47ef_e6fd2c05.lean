import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_1685456425_42639640_b5072b57
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes.Node_3733173030_11c0de51_8262791c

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
theorem statopia_math_node_270265679_e16e47ef : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    (Ω : Type*) [MeasurableSpace Ω]
    (mu : Measure Ω) [IsProbabilityMeasure mu]
    (m : ℕ) (hm : 0 < m)
    (X : Fin m → Ω → H)
    (A L : ℝ) (hA : 0 < A) (hL : 0 < L)
    (hmeas : ∀ i, Measurable (X i))
    (hindep : iIndepFun X mu)
    (hint : ∀ i, Integrable (X i) mu)
    (hcenter : ∀ i, ∫ ω, X i ω ∂mu = 0)
    (hmomFin : ∀ (i : Fin m) (q : ℕ), 2 ≤ q → Integrable (fun ω => ‖X i ω‖ ^ q) mu)
    (hmom : ∀ q : ℕ, 2 ≤ q →
      ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ q ∂mu ≤ (q.factorial : ℝ) / 2 * A * L ^ (q - 2))
    (lam : ℝ) (hlam : 0 < lam) (hlamL : lam * L < 1),
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖∑ i : Fin m, X i ω‖)) ∂mu
      ≤ ENNReal.ofReal (2 * Real.exp (lam ^ 2 * A / (2 * (1 - lam * L)))) := by
  /- @proof-region region.target-node.session.efe8cd18d73276de begin -/
  intro H _ _ _ _ _ Ω _ mu _ m hm X A L hA hL hmeas hindep hint hcenter hmomFin hmom lam hlam hlamL
  have hexp_le_two_cosh : ∀ t : ℝ, Real.exp t ≤ 2 * Real.cosh t := by
    intro t
    have hcs : 2 * Real.cosh t = Real.exp t + Real.exp (-t) := by
      rw [Real.cosh_eq]
      ring
    rw [hcs]
    linarith [Real.exp_pos (-t)]
  have htwo : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (2 * x) = 2 * ENNReal.ofReal x := by
    intro x hx
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hcosh_series : ∀ (i : Fin m) (ω : Ω),
      ENNReal.ofReal (Real.cosh (lam * ‖X i ω‖))
        = ∑' k : ℕ,
            ENNReal.ofReal ((lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    intro i ω
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (f := fun k : ℕ => (lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ))
      (fun k => by positivity) (Real.hasSum_cosh (lam * ‖X i ω‖)).summable]
    rw [← (Real.hasSum_cosh (lam * ‖X i ω‖)).tsum_eq]
  have hexpint : ∀ i : Fin m, Integrable (fun ω => Real.exp (lam * ‖X i ω‖)) mu := by
    intro i
    have hcosh_bd : ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * ‖X i ω‖)) ∂mu
        ≤ ENNReal.ofReal ((A / (2 * L ^ 2) + 1) * (1 - (lam * L) ^ 2)⁻¹) := by
      have hr0 : 0 ≤ (lam * L) ^ 2 := sq_nonneg _
      have hr1 : (lam * L) ^ 2 < 1 := by
        have hpos : 0 < lam * L := mul_pos hlam hL
        nlinarith
      have hseries : ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * ‖X i ω‖)) ∂mu
          = ∑' k : ℕ,
              ∫⁻ ω, ENNReal.ofReal ((lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂mu := by
        simp only [hcosh_series i]
        exact MeasureTheory.lintegral_tsum (fun k => by measurability)
      have hterm : ∀ k : ℕ,
          ∫⁻ ω, ENNReal.ofReal ((lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂mu
            ≤ ENNReal.ofReal ((A / (2 * L ^ 2) + 1) * ((lam * L) ^ 2) ^ k) := by
        intro k
        rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk
          have h1 : ∫⁻ ω, ENNReal.ofReal ((lam * ‖X i ω‖) ^ (2 * 0) / ((2 * 0).factorial : ℝ)) ∂mu
              = ENNReal.ofReal 1 := by
            simp
          rw [h1]
          refine ENNReal.ofReal_le_ofReal ?_
          have hA : 0 < A / (2 * L ^ 2) := by positivity
          nlinarith
        · have h2k : 2 ≤ 2 * k := by omega
          have hfun : (fun ω => (lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ))
              = fun ω => (lam ^ (2 * k) / ((2 * k).factorial : ℝ)) * ‖X i ω‖ ^ (2 * k) := by
            funext ω
            rw [mul_pow]
            ring
          have hInt : Integrable (fun ω => (lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ)) mu := by
            rw [hfun]
            exact (hmomFin i (2 * k) h2k).const_mul _
          have hnn : 0 ≤ᵐ[mu] fun ω => (lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ) :=
            Filter.Eventually.of_forall fun ω => by positivity
          rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hnn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hfun, MeasureTheory.integral_const_mul]
          have hM : ∫ ω, ‖X i ω‖ ^ (2 * k) ∂mu
              ≤ ((2 * k).factorial : ℝ) / 2 * A * L ^ (2 * k - 2) := by
            have hsingle : ∫ ω, ‖X i ω‖ ^ (2 * k) ∂mu
                ≤ ∑ j : Fin m, ∫ ω, ‖X j ω‖ ^ (2 * k) ∂mu := by
              refine Finset.single_le_sum (f := fun j => ∫ ω, ‖X j ω‖ ^ (2 * k) ∂mu) (fun j _ => ?_)
                (Finset.mem_univ i)
              exact MeasureTheory.integral_nonneg fun ω => by positivity
            linarith [hmom (2 * k) h2k]
          have hcoef : 0 ≤ lam ^ (2 * k) / ((2 * k).factorial : ℝ) := by positivity
          refine le_trans (mul_le_mul_of_nonneg_left hM hcoef) ?_
          have hEq : (lam ^ (2 * k) / ((2 * k).factorial : ℝ))
                * (((2 * k).factorial : ℝ) / 2 * A * L ^ (2 * k - 2))
              = (A / 2) * lam ^ (2 * k) * L ^ (2 * k - 2) := by
            have hfac : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hEq]
          have hkey : (A / 2) * lam ^ (2 * k) * L ^ (2 * k - 2)
              ≤ (A / (2 * L ^ 2) + 1) * ((lam * L) ^ 2) ^ k := by
            have hL2 : L ^ 2 ≠ 0 := by positivity
            have hp : L ^ (2 * k) = L ^ (2 * k - 2) * L ^ 2 := by
              rw [← pow_add]
              congr 1
              omega
            have hRHS : (A / (2 * L ^ 2) + 1) * ((lam * L) ^ 2) ^ k
                = (A / 2 + L ^ 2) * (lam ^ (2 * k) * L ^ (2 * k - 2)) := by
              rw [← pow_mul, mul_pow, hp]
              field_simp
            rw [hRHS]
            have hX : (0:ℝ) ≤ lam ^ (2 * k) * L ^ (2 * k - 2) := by positivity
            nlinarith [hX, sq_nonneg L, mul_nonneg hX (sq_nonneg L)]
          exact hkey
      rw [hseries]

      calc ∑' k : ℕ,
              ∫⁻ ω, ENNReal.ofReal ((lam * ‖X i ω‖) ^ (2 * k) / ((2 * k).factorial : ℝ)) ∂mu
          ≤ ∑' k : ℕ, ENNReal.ofReal ((A / (2 * L ^ 2) + 1) * ((lam * L) ^ 2) ^ k) :=
            ENNReal.tsum_le_tsum hterm
        _ = ENNReal.ofReal ((A / (2 * L ^ 2) + 1) * (1 - (lam * L) ^ 2)⁻¹) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (f := fun k : ℕ => (A / (2 * L ^ 2) + 1) * ((lam * L) ^ 2) ^ k)
              (fun k => by positivity)
              (summable_geometric_of_lt_one hr0 hr1 |>.mul_left _)]
            congr 1
            rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

    refine (MeasureTheory.lintegral_ofReal_ne_top_iff_integrable ?_ ?_).mp ?_
    · measurability
    · exact Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
    · have hfin : ENNReal.ofReal (2 * ((A / (2 * L ^ 2) + 1) * (1 - (lam * L) ^ 2)⁻¹)) ≠ ⊤ :=
        fun h => ENNReal.ofReal_ne_top h
      exact ne_top_of_le_ne_top hfin <|
        calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖X i ω‖)) ∂mu
            ≤ ∫⁻ ω, 2 * ENNReal.ofReal (Real.cosh (lam * ‖X i ω‖)) ∂mu := by
              refine lintegral_mono fun ω => ?_
              rw [← htwo _ (Real.cosh_pos _).le]
              exact ENNReal.ofReal_le_ofReal (hexp_le_two_cosh _)
          _ = 2 * ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * ‖X i ω‖)) ∂mu := by
              rw [MeasureTheory.lintegral_const_mul' 2 _ (by simp)]
          _ ≤ 2 * ENNReal.ofReal ((A / (2 * L ^ 2) + 1) * (1 - (lam * L) ^ 2)⁻¹) :=
              mul_le_mul_left' hcosh_bd 2
          _ = ENNReal.ofReal (2 * ((A / (2 * L ^ 2) + 1) * (1 - (lam * L) ^ 2)⁻¹)) := by
              rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
              norm_num


  have hmomc : ∑ i : Fin m, ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu
      ≤ lam ^ 2 * A / (2 * (1 - lam * L)) :=
    statopia_math_node_3733173030_11c0de51 H Ω mu m X A L hA hL hmeas hint hmomFin hmom lam
      hlam hlamL hexpint
  have hcosh : ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * ‖∑ i : Fin m, X i ω‖)) ∂mu
      ≤ ENNReal.ofReal (Real.exp (lam ^ 2 * A / (2 * (1 - lam * L)))) := by
    refine le_trans
      (statopia_math_node_1685456425_42639640 mu m X lam hlam hmeas hindep hint hcenter hexpint
        Finset.univ)
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    simpa using hmomc
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * ‖∑ i : Fin m, X i ω‖)) ∂mu
      ≤ ∫⁻ ω, 2 * ENNReal.ofReal (Real.cosh (lam * ‖∑ i : Fin m, X i ω‖)) ∂mu :=
        lintegral_mono fun ω => by
          rw [← htwo _ (Real.cosh_pos _).le]
          exact ENNReal.ofReal_le_ofReal (hexp_le_two_cosh _)
    _ = 2 * ∫⁻ ω, ENNReal.ofReal (Real.cosh (lam * ‖∑ i : Fin m, X i ω‖)) ∂mu :=
        MeasureTheory.lintegral_const_mul' 2 _ (by simp)


    _ ≤ 2 * ENNReal.ofReal (Real.exp (lam ^ 2 * A / (2 * (1 - lam * L)))) :=
        mul_le_mul_left' hcosh 2
    _ = ENNReal.ofReal (2 * Real.exp (lam ^ 2 * A / (2 * (1 - lam * L)))) :=
        (htwo _ (Real.exp_pos _).le).symm




  /- @proof-region region.target-node.session.efe8cd18d73276de end -/

end Statlib.Imported
end

