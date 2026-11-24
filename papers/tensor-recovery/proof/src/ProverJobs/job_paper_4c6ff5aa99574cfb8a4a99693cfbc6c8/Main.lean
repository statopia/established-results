import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ExternalNodes.Node_4e38c0b212aeaf238af1
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Vocabulary
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.ProvedNodes
import ProverJobs.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Base

namespace PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8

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

theorem paper_4c6ff5aa99574cfb8a4a99693cfbc6c8 :
    ∃ C1 C : ℝ, 0 < C1 ∧ 0 < C ∧
      (∀ (d1 d2 m : ℕ) (hd1 : 0 < d1) (hd2 : 0 < d2) (hm : 0 < m)
          (Ω : Type u) [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
          (c : Fin m → ℝ) (K σ : ℝ) (hK : 0 < K) (hσ : 0 ≤ σ)
          (Z : Fin m → Ω → Fin d1 → Fin d2 → ℝ)
          (hZmeas : ∀ i, Measurable (Z i))
          (hZindep : iIndepFun (fun i => Z i) mu)
          (hZint : ∀ i, Integrable (Z i) mu)
          (hZ2 : ∀ i, MemLp (Z i) 2 mu)
          (hZcenter : ∀ i, ∫ ω, Z i ω ∂mu = 0)
          (hZpsi : ∀ i, wobPsi1Norm (fun ω => wobMatOpNorm (Z i ω)) mu ≤ ENNReal.ofReal K)
          (hZgramL : ∀ i, Integrable (fun ω => wobMatMulTranspose (Z i ω) (Z i ω)) mu)
          (hZgramR : ∀ i, Integrable (fun ω => wobMatTransposeMul (Z i ω) (Z i ω)) mu)
          (hZsecond : ∀ i,
            max (wobMatOpNorm (∫ ω, wobMatMulTranspose (Z i ω) (Z i ω) ∂mu))
              (wobMatOpNorm (∫ ω, wobMatTransposeMul (Z i ω) (Z i ω) ∂mu)) ≤ σ ^ 2)
          (hZzero : σ = 0 → ∀ i, ∀ᵐ ω ∂mu, Z i ω = 0),
          ∀ u : ℝ, 1 ≤ u →
            mu {ω | C * (σ * wobCoeffL2 c * Real.sqrt u
                    + K * wobEll C1 K σ * wobCoeffLinf c * u)
                  < wobMatOpNorm (fun a b => ∑ i, c i * Z i ω a b)}
              ≤ ENNReal.ofReal (((d1 : ℝ) + (d2 : ℝ)) * Real.exp (-u))) ∧
      (∀ (m : ℕ) (hm : 0 < m)
          (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
          [MeasurableSpace H] [BorelSpace H] [CompleteSpace H]
          (Ω : Type u) [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
          (c : Fin m → ℝ) (K σ : ℝ) (hK : 0 < K) (hσ : 0 ≤ σ)
          (Z : Fin m → Ω → H)
          (hZmeas : ∀ i, Measurable (Z i))
          (hZindep : iIndepFun (fun i => Z i) mu)
          (hZint : ∀ i, Integrable (Z i) mu)
          (hZ2 : ∀ i, MemLp (Z i) 2 mu)
          (hZsq : ∀ i, Integrable (fun ω => ‖Z i ω‖ ^ 2) mu)
          (hZcenter : ∀ i, ∫ ω, Z i ω ∂mu = 0)
          (hZpsi : ∀ i, wobPsi1Norm (fun ω => ‖Z i ω‖) mu ≤ ENNReal.ofReal K)
          (hZsecond : ∀ i, ∫ ω, ‖Z i ω‖ ^ 2 ∂mu ≤ σ ^ 2)
          (hZzero : σ = 0 → ∀ i, ∀ᵐ ω ∂mu, Z i ω = 0),
          ∀ u : ℝ, 1 ≤ u →
            mu {ω | C * (σ * wobCoeffL2 c * Real.sqrt u
                    + K * wobEll C1 K σ * wobCoeffLinf c * u)
                  < ‖∑ i, c i • Z i ω‖}
              ≤ ENNReal.ofReal (2 * Real.exp (-u)))
:= by
  /- @proof-region region.root.96535ce7d097 begin -/
  classical
  obtain ⟨C1eng, Ceng, hC1eng_pos, hCeng_pos, heng⟩ := ext_model_2.{u}
  have hC1ge4 : (4 : ℝ) ≤ max 4 C1eng := le_max_left 4 C1eng
  have hC1pos : 0 < max 4 C1eng := lt_of_lt_of_le (by norm_num) hC1ge4
  have hCge128 : (128 : ℝ) ≤ max 128 (4 * Ceng) := le_max_left 128 (4 * Ceng)
  have hCpos : 0 < max 128 (4 * Ceng) := lt_of_lt_of_le (by norm_num) hCge128
  have hC1sup : C1eng ≤ max 4 C1eng := le_max_right 4 C1eng
  have hCsup : 4 * Ceng ≤ max 128 (4 * Ceng) := le_max_right 128 (4 * Ceng)
  have hCsq : 4 * Ceng ≤ (max 128 (4 * Ceng)) ^ 2 := by
    have h3 : (0 : ℝ) ≤ 4 * Ceng := by linarith
    have h4 : (0 : ℝ) ≤ max 128 (4 * Ceng) := by linarith
    have h5 := mul_le_mul (show (1 : ℝ) ≤ max 128 (4 * Ceng) by linarith) hCsup h3 h4
    nlinarith [h5]
  have hengu := fun (D1 D2 Mm : ℕ) (hD1 : 0 < D1) (hD2 : 0 < D2) (hMm : 0 < Mm)
      (OmEng : Type u) [MeasurableSpace OmEng] (nuEng : Measure OmEng)
      [IsProbabilityMeasure nuEng]
      (Xs : Fin Mm → OmEng → Fin (D1 + D2) → Fin (D1 + D2) → ℝ) =>
    heng D1 D2 Mm hD1 hD2 hMm OmEng nuEng Xs
  refine ⟨max 4 C1eng, max 128 (4 * Ceng), hC1pos, hCpos, ?_, ?_⟩
  · intro d1 d2 m hd1 hd2 hm Ω _ mu _ c K σ hK hσ Z hZmeas hZindep hZint hZ2 hZcenter hZpsi
      hZgramL hZgramR hZsecond hZzero u hu
    have hop : wobMatOpNorm (0 : Fin d1 → Fin d2 → ℝ) = 0 := by
      rw [wobMatOpNorm, Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, Matrix.l2_opNorm_def]
      simp
    have hthr0 : 0 ≤ max 128 (4 * Ceng) *
        (0 * wobCoeffL2 c * Real.sqrt u
          + K * wobEll (max 4 C1eng) K 0 * wobCoeffLinf c * u) := by
      have hLc : 0 ≤ wobCoeffLinf c := by
        have hbdd : BddAbove (Set.range (fun i : Fin m => |c i|)) :=
          (Set.finite_range (fun i : Fin m => |c i|)).bddAbove
        have h1 : |c ⟨0, hm⟩| ≤ wobCoeffLinf c := by
          simpa [wobCoeffLinf] using le_ciSup hbdd ⟨0, hm⟩
        exact le_trans (abs_nonneg (c ⟨0, hm⟩)) h1
      have hell : wobEll (max 4 C1eng) K 0 = 1 := by simp [wobEll]
      rw [hell]
      have hu0 : (0 : ℝ) < u := by linarith
      have hprod : 0 ≤ K * 1 * wobCoeffLinf c * u :=
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K * 1) hLc) (le_of_lt hu0)
      nlinarith [hprod, hCpos.le]
    by_cases hσ0 : σ = 0
    · subst hσ0
      have haezero : ∀ᵐ ω ∂mu, ∀ i, Z i ω = 0 := by
        have key : ∀ (s : Finset (Fin m)), ∀ᵐ ω ∂mu, ∀ i ∈ s, Z i ω = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards with ω i hi
            simp at hi
          | insert a s ha ih =>
            filter_upwards [ih, hZzero rfl a] with ω h1 h2
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hmem
            · exact h2
            · exact h1 i hmem
        simpa using key Finset.univ
      have hbad : mu {ω | ¬ ∀ i, Z i ω = 0} = 0 := MeasureTheory.ae_iff.mp haezero
      refine le_trans (le_of_eq (MeasureTheory.measure_mono_null ?_ hbad)) (zero_le _)
      intro ω hω hall
      have hS : (fun a b => ∑ i, c i * Z i ω a b) = 0 := by
        funext a b
        simp [hall]
      simp only [Set.mem_setOf_eq, hS, hop] at hω
      exact absurd hω (not_lt.mpr hthr0)
    · have hσpos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      by_cases hc : c = 0
      · subst hc
        haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        have hL2 : wobCoeffL2 (0 : Fin m → ℝ) = 0 := by simp [wobCoeffL2]
        have hin : wobCoeffLinf (0 : Fin m → ℝ) = 0 := by
          rw [wobCoeffLinf]
          simp only [Pi.zero_apply, abs_zero]
          exact ciSup_const
        have hthr : max 128 (4 * Ceng) *
            (σ * wobCoeffL2 (0 : Fin m → ℝ) * Real.sqrt u
              + K * wobEll (max 4 C1eng) K σ * wobCoeffLinf (0 : Fin m → ℝ) * u) = 0 := by
          rw [hL2, hin]
          ring
        have hb0 : mu (∅ : Set Ω) = 0 := measure_empty
        refine le_trans (le_of_eq (MeasureTheory.measure_mono_null ?_ hb0)) (zero_le _)
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        have hS : (fun a b => ∑ i, (0 : Fin m → ℝ) i * Z i ω a b) = 0 := by
          funext a b
          simp
        rw [hthr, hS, hop] at hω
        exact absurd hω (lt_irrefl 0)
      · exact statopia_math_node_3319749998_a1fe21ec d1 d2 m hd1 hd2 hm Ω mu c hc K σ hK hσpos
          (max 4 C1eng) (max 128 (4 * Ceng)) C1eng Ceng hC1pos hCpos hC1eng_pos hCeng_pos
          Z hZmeas hZindep hZint hZ2 hZcenter hZpsi hZgramL hZgramR hZsecond hengu hC1sup hCsq
          hCsup u hu
  · intro m hm H _ _ _ _ _ Ω _ mu _ c K σ hK hσ Z hZmeas hZindep hZint hZ2 hZsq hZcenter hZpsi
      hZsecond hZzero u hu
    have hthr0 : 0 ≤ max 128 (4 * Ceng) *
        (0 * wobCoeffL2 c * Real.sqrt u
          + K * wobEll (max 4 C1eng) K 0 * wobCoeffLinf c * u) := by
      have hLc : 0 ≤ wobCoeffLinf c := by
        have hbdd : BddAbove (Set.range (fun i : Fin m => |c i|)) :=
          (Set.finite_range (fun i : Fin m => |c i|)).bddAbove
        have h1 : |c ⟨0, hm⟩| ≤ wobCoeffLinf c := by
          simpa [wobCoeffLinf] using le_ciSup hbdd ⟨0, hm⟩
        exact le_trans (abs_nonneg (c ⟨0, hm⟩)) h1
      have hell : wobEll (max 4 C1eng) K 0 = 1 := by simp [wobEll]
      rw [hell]
      have hu0 : (0 : ℝ) < u := by linarith
      have hprod : 0 ≤ K * 1 * wobCoeffLinf c * u :=
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K * 1) hLc) (le_of_lt hu0)
      nlinarith [hprod, hCpos.le]
    by_cases hσ0 : σ = 0
    · subst hσ0
      have haezero : ∀ᵐ ω ∂mu, ∀ i, Z i ω = 0 := by
        have key : ∀ (s : Finset (Fin m)), ∀ᵐ ω ∂mu, ∀ i ∈ s, Z i ω = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards with ω i hi
            simp at hi
          | insert a s ha ih =>
            filter_upwards [ih, hZzero rfl a] with ω h1 h2
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hmem
            · exact h2
            · exact h1 i hmem
        simpa using key Finset.univ
      have hbad : mu {ω | ¬ ∀ i, Z i ω = 0} = 0 := MeasureTheory.ae_iff.mp haezero
      refine le_trans (le_of_eq (MeasureTheory.measure_mono_null ?_ hbad)) (zero_le _)
      intro ω hω hall
      simp only [Set.mem_setOf_eq] at hω
      have hS : (∑ i, c i • Z i ω) = 0 := by
        simp [hall]
      rw [hS, norm_zero] at hω
      exact absurd hω (not_lt.mpr hthr0)
    · have hσpos : 0 < σ := lt_of_le_of_ne hσ (Ne.symm hσ0)
      by_cases hc : c = 0
      · subst hc
        haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
        have hL2 : wobCoeffL2 (0 : Fin m → ℝ) = 0 := by simp [wobCoeffL2]
        have hin : wobCoeffLinf (0 : Fin m → ℝ) = 0 := by
          rw [wobCoeffLinf]
          simp only [Pi.zero_apply, abs_zero]
          exact ciSup_const
        have hthr : max 128 (4 * Ceng) *
            (σ * wobCoeffL2 (0 : Fin m → ℝ) * Real.sqrt u
              + K * wobEll (max 4 C1eng) K σ * wobCoeffLinf (0 : Fin m → ℝ) * u) = 0 := by
          rw [hL2, hin]
          ring
        have hb0 : mu (∅ : Set Ω) = 0 := measure_empty
        refine le_trans (le_of_eq (MeasureTheory.measure_mono_null ?_ hb0)) (zero_le _)
        intro ω hω
        simp only [Set.mem_setOf_eq] at hω
        have hS : (∑ i, (0 : Fin m → ℝ) i • Z i ω) = 0 := by simp
        rw [hthr, hS, norm_zero] at hω
        exact absurd hω (lt_irrefl 0)
      · exact statopia_math_node_41849967_34ddde2a (max 4 C1eng) (max 128 (4 * Ceng))
          hC1pos hCpos hC1ge4 hCge128 m hm H Ω mu c hc K σ hK hσpos Z hZmeas hZindep hZint hZ2
          hZsq hZcenter hZpsi hZsecond hZzero u hu
  /- @proof-region region.root.96535ce7d097 end -/

end Statlib.Imported

-- Paper root revision 54934722-5c4b-4a1b-bd38-687c2c87269f

