import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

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
theorem statopia_math_node_3733173030_11c0de51 : ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
    (Ω : Type*) [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    (m : ℕ) (X : Fin m → Ω → H)
    (A L : ℝ) (hA : 0 < A) (hL : 0 < L)
    (hmeas : ∀ i : Fin m, Measurable (X i))
    (hint : ∀ i : Fin m, Integrable (X i) mu)
    (hmomFin : ∀ (i : Fin m) (q : ℕ), 2 ≤ q → Integrable (fun ω => ‖X i ω‖ ^ q) mu)
    (hmom : ∀ q : ℕ, 2 ≤ q →
      ∑ i : Fin m, ∫ ω, ‖X i ω‖ ^ q ∂mu ≤ (q.factorial : ℝ) / 2 * A * L ^ (q - 2))
    (lam : ℝ) (hlam : 0 < lam) (hlamL : lam * L < 1)
    (hexpint : ∀ i : Fin m, Integrable (fun ω => Real.exp (lam * ‖X i ω‖)) mu),
    ∑ i : Fin m, ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu
      ≤ lam ^ 2 * A / (2 * (1 - lam * L)) := by
  /- @proof-region region.target-node.session.e1feba173fa79fa1 begin -/
  intro H _ _ _ _ _ Ω _ mu _ m X A L hA hL hmeas hint hmomFin hmom lam hlam hlamL hexpint
  have h1mL : (0 : ℝ) < 1 - lam * L := by linarith
  have hlamLn : (0 : ℝ) ≤ lam * L := mul_nonneg hlam.le hL.le
  have hb2 : (Real.exp : ℝ → ℝ) = NormedSpace.exp := Real.exp_eq_exp_ℝ
  have hcx : (Complex.exp : ℂ → ℂ) = NormedSpace.exp := Complex.exp_eq_exp_ℂ
  have hexpA : ∀ t : ℝ, Real.exp t = ∑' n : ℕ, t ^ n / (n.factorial : ℝ) := by
    intro t
    exact (congrFun hb2 t).trans (congrFun NormedSpace.exp_eq_tsum_div t)
  have hexp_tsum : ∀ t : ℝ, Real.exp t - 1 - t = ∑' k : ℕ, t ^ (k + 2) / ((k + 2).factorial : ℝ) := by
    intro t
    have hs : Summable (fun n : ℕ => t ^ n / (n.factorial : ℝ)) := Real.summable_pow_div_factorial t
    have hsplit := hs.sum_add_tsum_nat_add 2
    have h2 : (∑ i ∈ Finset.range 2, t ^ i / (i.factorial : ℝ)) = 1 + t := by
      simp [Finset.sum_range_succ]
    rw [h2] at hsplit
    rw [hexpA t]
    linarith
  have hgeo0 : Summable (fun k : ℕ => (lam * L) ^ k) := summable_geometric_of_lt_one hlamLn hlamL
  have hgeo : Summable (fun k : ℕ => (A * lam ^ 2 / 2) * (lam * L) ^ k) :=
    hgeo0.mul_left (A * lam ^ 2 / 2)
  have hgeo_eq : (∑' k : ℕ, (A * lam ^ 2 / 2) * (lam * L) ^ k) = A * lam ^ 2 / 2 * (1 - lam * L)⁻¹ := by
    rw [Summable.tsum_mul_left (A * lam ^ 2 / 2) hgeo0, tsum_geometric_of_lt_one hlamLn hlamL]
  have hfin : A * lam ^ 2 / 2 * (1 - lam * L)⁻¹ = lam ^ 2 * A / (2 * (1 - lam * L)) := by
    have hne : (1 - lam * L) ≠ 0 := ne_of_gt h1mL
    field_simp
  have hterm : ∀ (i : Fin m) (k : ℕ),
      ∫ ω, (lam * ‖X i ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ) ∂mu
        = (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu := by
    intro i k
    have hfe : (fun ω => (lam * ‖X i ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ))
        = fun ω => (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ‖X i ω‖ ^ (k + 2) := by
      funext ω
      rw [mul_pow, div_mul_eq_mul_div]
    rw [hfe, MeasureTheory.integral_const_mul]
  have hFint : ∀ (i : Fin m) (k : ℕ),
      Integrable (fun ω => (lam * ‖X i ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ)) mu := by
    intro i k
    have hq : 2 ≤ k + 2 := by omega
    refine ((hmomFin i (k + 2) hq).const_mul (lam ^ (k + 2) / ((k + 2).factorial : ℝ))).congr ?_
    filter_upwards with ω
    rw [mul_pow, div_mul_eq_mul_div]
  have hTnn : ∀ (i : Fin m) (k : ℕ),
      (0 : ℝ) ≤ (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu := by
    intro i k
    exact mul_nonneg (by positivity) (integral_nonneg (fun ω => by positivity))
  have hbnd : ∀ (i : Fin m) (k : ℕ),
      (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu
        ≤ (A * lam ^ 2 / 2) * (lam * L) ^ k := by
    intro i k
    have hq : 2 ≤ k + 2 := by omega
    have hcoef : (0 : ℝ) ≤ lam ^ (k + 2) / ((k + 2).factorial : ℝ) := by positivity
    have hsingle : ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu ≤ ∑ j : Fin m, ∫ ω, ‖X j ω‖ ^ (k + 2) ∂mu :=
      Finset.single_le_sum (f := fun j : Fin m => ∫ ω, ‖X j ω‖ ^ (k + 2) ∂mu)
        (fun j _ => integral_nonneg (fun ω => by positivity)) (Finset.mem_univ i)
    have hsum : ∑ j : Fin m, ∫ ω, ‖X j ω‖ ^ (k + 2) ∂mu ≤ ((k + 2).factorial : ℝ) / 2 * A * L ^ k := by
      simpa [Nat.add_sub_cancel] using hmom (k + 2) hq
    have hfac : ((k + 2).factorial : ℝ) ≠ 0 := by
      have hp := Nat.factorial_pos (k + 2)
      positivity
    calc (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu
        ≤ (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * (((k + 2).factorial : ℝ) / 2 * A * L ^ k) :=
          mul_le_mul_of_nonneg_left (le_trans hsingle hsum) hcoef
      _ = (A * lam ^ 2 / 2) * (lam * L) ^ k := by
          rw [mul_pow, pow_add]
          field_simp
  have hkbound : ∀ k : ℕ,
      ∑ i : Fin m, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu
        ≤ (A * lam ^ 2 / 2) * (lam * L) ^ k := by
    intro k
    have hq : 2 ≤ k + 2 := by omega
    have hcoef : (0 : ℝ) ≤ lam ^ (k + 2) / ((k + 2).factorial : ℝ) := by positivity
    have hsum : ∑ j : Fin m, ∫ ω, ‖X j ω‖ ^ (k + 2) ∂mu ≤ ((k + 2).factorial : ℝ) / 2 * A * L ^ k := by
      simpa [Nat.add_sub_cancel] using hmom (k + 2) hq
    have hfac : ((k + 2).factorial : ℝ) ≠ 0 := by
      have hp := Nat.factorial_pos (k + 2)
      positivity
    calc ∑ i : Fin m, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu
        = (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∑ j : Fin m, ∫ ω, ‖X j ω‖ ^ (k + 2) ∂mu := by
          rw [Finset.mul_sum]
      _ ≤ (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * (((k + 2).factorial : ℝ) / 2 * A * L ^ k) :=
          mul_le_mul_of_nonneg_left hsum hcoef
      _ = (A * lam ^ 2 / 2) * (lam * L) ^ k := by
          rw [mul_pow, pow_add]
          field_simp
  have hTsumm : ∀ i : Fin m,
      Summable (fun k : ℕ => (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu) :=
    fun i => Summable.of_nonneg_of_le (fun k => hTnn i k) (fun k => hbnd i k) hgeo
  have hper : ∀ i : Fin m,
      ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu
        = ∑' k : ℕ, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu := by
    intro i
    have hnorm : ∀ k : ℕ, ∫ ω, ‖(lam * ‖X i ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ)‖ ∂mu
        = (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu := by
      intro k
      rw [← hterm i k]
      congr 1
      funext ω
      rw [Real.norm_eq_abs, abs_of_nonneg]
      positivity
    have hsumm : Summable (fun k : ℕ =>
        ∫ ω, ‖(lam * ‖X i ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ)‖ ∂mu) :=
      Summable.of_nonneg_of_le (fun k => integral_nonneg (fun ω => by positivity))
        (fun k => by rw [hnorm k]; exact hbnd i k) hgeo
    have hstep := MeasureTheory.integral_tsum_of_summable_integral_norm
      (F := fun (k : ℕ) (ω : Ω) => (lam * ‖X i ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ))
      (fun k => hFint i k) hsumm
    rw [show (fun ω => Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖)
        = fun ω => ∑' k : ℕ, (lam * ‖X i ω‖) ^ (k + 2) / ((k + 2).factorial : ℝ) from
      funext (fun ω => hexp_tsum (lam * ‖X i ω‖))]
    rw [← hstep]
    exact tsum_congr (fun k => hterm i k)
  have hswap : (∑' k : ℕ, ∑ i : Fin m, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu)
      = ∑ i : Fin m, ∑' k : ℕ, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu := by
    have key : ∀ s : Finset (Fin m),
        Summable (fun k : ℕ => ∑ i ∈ s, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu)
          ∧ (∑' k : ℕ, ∑ i ∈ s, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu)
            = ∑ i ∈ s, ∑' k : ℕ, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu := by
      intro s
      induction s using Finset.induction with
      | empty => exact ⟨summable_zero, by simp⟩
      | insert a s ha ih =>
          have hsum : HasSum (fun k : ℕ => ∑ i ∈ insert a s, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu)
              (∑ i ∈ insert a s, ∑' k : ℕ, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu) := by
            have h := (hTsumm a).hasSum.add ih.1.hasSum
            rw [ih.2] at h
            simpa [Finset.sum_insert ha] using h
          exact ⟨hsum.summable, hsum.tsum_eq⟩
    exact (key Finset.univ).2
  have hbigsumm : Summable (fun k : ℕ =>
      ∑ i : Fin m, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu) :=
    Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg (fun i _ => hTnn i k)) hkbound hgeo
  calc ∑ i : Fin m, ∫ ω, (Real.exp (lam * ‖X i ω‖) - 1 - lam * ‖X i ω‖) ∂mu
      = ∑ i : Fin m, ∑' k : ℕ, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu :=
        Finset.sum_congr rfl (fun i _ => hper i)
    _ = ∑' k : ℕ, ∑ i : Fin m, (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * ∫ ω, ‖X i ω‖ ^ (k + 2) ∂mu :=
        hswap.symm
    _ ≤ ∑' k : ℕ, (A * lam ^ 2 / 2) * (lam * L) ^ k := Summable.tsum_le_tsum hkbound hbigsumm hgeo
    _ = A * lam ^ 2 / 2 * (1 - lam * L)⁻¹ := hgeo_eq
    _ = lam ^ 2 * A / (2 * (1 - lam * L)) := hfin
  /- @proof-region region.target-node.session.e1feba173fa79fa1 end -/

end Statlib.Imported
end

