import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_3328477324_ffa20c63_db51f831
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ExternalNodes.Node_2432a31a352d451faa8b

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46


run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46.Statlib.Imported
open MeasureTheory ProbabilityTheory

universe u_3 u_4
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem statopia_math_node_1727062961_87744279 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
    (hnrow : ∀ r : Fin k, 0 < F.nrows r)
    (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
    (hX : ∀ j, Measurable (X j)) (hy : ∀ j, Measurable (y j))
    (hYX : ∀ j ∈ Jidx D, Integrable (fun ω => y j ω • X j ω) P)
    (hU2 : ∀ j ∈ Jidx D, MemLp (centeredScore D X y P j) 2 P)
    (hindep : iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
      centeredScore D X y P (j : HetIdx D)) P)
    (hJ : (Jidx D).Nonempty)
    (hafun_nn : ∀ j ∈ Jidx D, 0 ≤ afun D j)
    (hafun_sum : ∑ j ∈ Jidx D, afun D j = 1)
    (KLRl : Fin k → ℝ)
    (C1o Co : ℝ) (hC1o : 0 < C1o) (hCo : 0 < Co)
    (hmatM : ∀ (d1 d2 m : ℕ), 0 < d1 → 0 < d2 → 0 < m →
      ∀ (c : Fin m → ℝ) (K sigma : ℝ), 0 < K → 0 ≤ sigma →
      ∀ (Z : Fin m → Ω → Fin d1 → Fin d2 → ℝ),
        (∀ i, Measurable (Z i)) →
        iIndepFun (fun i => Z i) P →
        (∀ i, Integrable (Z i) P) →
        (∀ i, MemLp (Z i) 2 P) →
        (∀ i, (∫ ω, Z i ω ∂P) = 0) →
        (∀ i, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobPsi1Norm
          (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm (Z i ω)) P
          ≤ ENNReal.ofReal K) →
        (∀ i, Integrable (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω)) P) →
        (∀ i, Integrable (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω)) P) →
        (∀ i, max (PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm
              (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) ∂P))
            (PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm
              (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) ∂P)) ≤ sigma ^ 2) →
        (sigma = 0 → ∀ i, ∀ᵐ ω ∂P, Z i ω = 0) →
        ∀ u : ℝ, 1 ≤ u →
          P {ω | Co * (sigma
                  * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c
                  * Real.sqrt u
                + K * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll C1o K sigma
                    * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c
                    * u)
              < PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm
                  (fun a b => ∑ i, c i * Z i ω a b)}
            ≤ ENNReal.ofReal ((↑d1 + ↑d2) * Real.exp (-u)))
    (hsigma : ∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D →
      max
        (Statlib.HighDim.MatrixAnalysis.opNorm (fun i i' : Fin (F.nrows l) =>
          (∫ ω, (∑ c : Fin (F.ncols l),
            (F.unf l (centeredScore D X y P j ω)) i c
              * (F.unf l (centeredScore D X y P j ω)) i' c) ∂P)))
        (Statlib.HighDim.MatrixAnalysis.opNorm (fun c c' : Fin (F.ncols l) =>
          (∫ ω, (∑ i : Fin (F.nrows l),
            (F.unf l (centeredScore D X y P j ω)) i c
              * (F.unf l (centeredScore D X y P j ω)) i c') ∂P)))
      ≤ (sigmaLR D F.toTensorFrame X y P l) ^ 2),
    ∀ l : Fin k,
      (∀ j ∈ Jidx D,
        psiOne (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
          (F.unf l (centeredScore D X y P j ω))) P ≤ ENNReal.ofReal (KLRl l)) →
      0 < sigmaLR D F.toTensorFrame X y P l → 0 < KLRl l →
      ∀ u : ℝ, 1 ≤ u →
        P {ω | Co * (sigmaLR D F.toTensorFrame X y P l * Real.sqrt (u / mEff D)
                  + KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l))
                      * aMax D * u)
              < Statlib.HighDim.MatrixAnalysis.opNorm
                  (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
                    ∑ j ∈ Jidx D, afun D j * (F.unf l (centeredScore D X y P j ω)) a b)}
          ≤ ENNReal.ofReal ((↑(F.nrows l) + ↑(F.ncols l)) * Real.exp (-u)) := by
  /- @proof-region region.target-node.session.6283f69977537930 begin -/
  intro k d E i1 i2 i3 i4 i5 Ω i6 P i7 D F hk hnrow X y hX hy hYX hU2 hindep hJ hafun_nn
    hafun_sum KLRl C1o Co hC1o hCo hmatM hsigma l hpsi hsigpos hKpos u hu
  classical
  have hfin : FiniteDimensional ℝ E := by
    have h₀ : E ≃ₗ[ℝ] Matrix (Fin (F.nrows ⟨0, hk⟩)) (Fin (F.ncols ⟨0, hk⟩)) ℝ :=
      F.unf ⟨0, hk⟩
    exact FiniteDimensional.of_injective h₀.toLinearMap h₀.injective
  haveI : FiniteDimensional ℝ E := hfin
  let S := {j : HetIdx D // j ∈ Jidx D}
  haveI : Fintype S := inferInstance
  let m : ℕ := Fintype.card S
  let e : S ≃ Fin m := Fintype.equivFin S
  have hm : 0 < m := by
    have hne : Nonempty S := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
    simpa [m] using Fintype.card_pos_iff.2 hne
  let c : Fin m → ℝ := fun i => afun D (e.symm i).1
  let Z : Fin m → Ω → Fin (F.nrows l) → Fin (F.ncols l) → ℝ :=
    fun i ω a b => (F.unf l (centeredScore D X y P (e.symm i).1 ω)) a b
  have hnr : 0 < F.nrows l := hnrow l
  have hnc : 0 < F.ncols l := by
    have h := F.frame_dim l
    have hprod : 0 < ∏ r, F.nrows r := Finset.prod_pos (fun r _ => hnrow r)
    by_cases h0 : F.ncols l = 0
    · rw [h0, Nat.mul_zero] at h
      omega
    · exact Nat.pos_of_ne_zero h0
  have hZmeas : ∀ i : Fin m, Measurable (Z i) := by
    intro i
    have hY : Measurable (fun ω => y (e.symm i).1 ω • X (e.symm i).1 ω) :=
      (hy _).smul (hX _)
    have hsub : Measurable (fun ω => y (e.symm i).1 ω • X (e.symm i).1 ω
        - ∫ ω', y (e.symm i).1 ω' • X (e.symm i).1 ω' ∂P) :=
      hY.sub measurable_const
    have hcs : Measurable (centeredScore D X y P (e.symm i).1) := hsub
    have hg : Measurable (fun v : E => fun a b => (F.unf l v) a b) :=
      (LinearMap.toContinuousLinearMap (F.unf l).toLinearMap : E →L[ℝ]
        (Fin (F.nrows l) → Fin (F.ncols l) → ℝ)).continuous.measurable
    exact hg.comp hcs
  let Ll : E →L[ℝ] (Fin (F.nrows l) → Fin (F.ncols l) → ℝ) :=
    LinearMap.toContinuousLinearMap (F.unf l).toLinearMap
  have hLl : ∀ v : E, Ll v = F.unf l v := fun v => rfl
  have hZindep : iIndepFun (fun i : Fin m => Z i) P := by
    have h1 : iIndepFun (fun i : Fin m => centeredScore D X y P ((e.symm i : S) : HetIdx D)) P :=
      hindep.precomp e.symm.injective
    have hg : ∀ _ : Fin m, Measurable (fun v : E => fun a b => (F.unf l v) a b) := by
      intro _
      exact Ll.continuous.measurable
    exact h1.comp (fun _ => fun v a b => (F.unf l v) a b) hg
  have hZL2 : ∀ i : Fin m, MemLp (Z i) 2 P := by
    intro i
    have hUi : MemLp (centeredScore D X y P (e.symm i).1) 2 P := hU2 _ (e.symm i).2
    have hcomp := hUi.continuousLinearMap_comp Ll
    simpa [Z, hLl] using hcomp
  have hZint : ∀ i : Fin m, Integrable (Z i) P := by
    intro i
    exact (hZL2 i).integrable (by norm_num)
  obtain ⟨hcenter0, hL2ent, hOp2, hGramRow, hGramCol⟩ :=
    statopia_math_node_3328477324_ffa20c63 D F hk X y hX hy hYX hU2
  have hZcenter : ∀ i : Fin m, (∫ ω, Z i ω ∂P) = 0 := by
    intro i
    have hcoordI : ∀ a : Fin (F.nrows l), Integrable (fun ω => Z i ω a) P :=
      MeasureTheory.integrable_pi_iff.mp (hZint i)
    have h1 : ∀ a : Fin (F.nrows l), (∫ ω, Z i ω a ∂P) = (∫ ω, Z i ω ∂P) a := by
      intro a
      have hcomm := ContinuousLinearMap.integral_comp_comm
        (L := (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (F.nrows l) => Fin (F.ncols l) → ℝ) a))
        (φ := fun ω => Z i ω) (hZint i)
      simpa using hcomm
    funext a b
    rw [← h1 a]
    have h2 : (∫ ω, Z i ω a ∂P) b = (∫ ω, Z i ω a b ∂P) := by
      have hcomm := ContinuousLinearMap.integral_comp_comm
        (L := (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (F.ncols l) => ℝ) b))
        (φ := fun ω => Z i ω a) (hcoordI a)
      simpa using hcomm.symm
    rw [h2]
    exact hcenter0 (e.symm i).1 (e.symm i).2 l a b
  have hZpsi : ∀ i : Fin m,
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobPsi1Norm
        (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm (Z i ω)) P
        ≤ ENNReal.ofReal (KLRl l) := by
    intro i
    exact hpsi (e.symm i).1 (e.symm i).2
  have hZg1 : ∀ i : Fin m,
      Integrable (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω)) P := by
    intro i
    have key : Integrable (fun ω (a : Fin (F.nrows l)) (b : Fin (F.nrows l)) =>
        ∑ k : Fin (F.ncols l), Z i ω a k * Z i ω b k) P := by
      refine MeasureTheory.integrable_pi_iff.mpr (fun a => ?_)
      refine MeasureTheory.integrable_pi_iff.mpr (fun b => ?_)
      simpa [Z] using hGramRow l (e.symm i).1 (e.symm i).2 a b
    exact key
  have hZg2 : ∀ i : Fin m,
      Integrable (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω)) P := by
    intro i
    have key : Integrable (fun ω (a : Fin (F.ncols l)) (b : Fin (F.ncols l)) =>
        ∑ k : Fin (F.nrows l), Z i ω k a * Z i ω k b) P := by
      refine MeasureTheory.integrable_pi_iff.mpr (fun a => ?_)
      refine MeasureTheory.integrable_pi_iff.mpr (fun b => ?_)
      simpa [Z] using hGramCol l (e.symm i).1 (e.symm i).2 a b
    exact key
  have hZsup : ∀ i : Fin m,
      max
          (PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm
            (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) ∂P))
          (PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm
            (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) ∂P))
        ≤ (sigmaLR D F.toTensorFrame X y P l) ^ 2 := by
    intro i
    have hMT : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (a b : Fin m),
        PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose A B a b
          = ∑ k : Fin n, A a k * B b k := fun A B a b => rfl
    have hTM : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (c c' : Fin n),
        PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul A B c c'
          = ∑ k : Fin m, A k c * B k c' := fun A B c c' => rfl
    have hG1 : (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) ∂P)
        = (fun a b : Fin (F.nrows l) => ∫ ω, (∑ c : Fin (F.ncols l),
            (F.unf l (centeredScore D X y P (e.symm i).1 ω)) a c
              * (F.unf l (centeredScore D X y P (e.symm i).1 ω)) b c) ∂P) := by
      funext a b
      have hI : Integrable (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) a) P :=
        MeasureTheory.integrable_pi_iff.mp (hZg1 i) a
      have hc1 : (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) a ∂P)
          = (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) ∂P) a := by
        have hcomm := ContinuousLinearMap.integral_comp_comm
          (L := (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (F.nrows l) => Fin (F.nrows l) → ℝ) a))
          (φ := fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω)) (hZg1 i)
        simpa using hcomm
      rw [← hc1]
      have hc2 : (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) a ∂P) b
          = (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) a b ∂P) := by
        have hcomm := ContinuousLinearMap.integral_comp_comm
          (L := (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (F.nrows l) => ℝ) b))
          (φ := fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose (Z i ω) (Z i ω) a) hI
        simpa using hcomm.symm
      rw [hc2]
      simp only [hMT, Z]
    have hG2 : (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) ∂P)
        = (fun c c' : Fin (F.ncols l) => ∫ ω, (∑ a : Fin (F.nrows l),
            (F.unf l (centeredScore D X y P (e.symm i).1 ω)) a c
              * (F.unf l (centeredScore D X y P (e.symm i).1 ω)) a c') ∂P) := by
      funext c c'
      have hI : Integrable (fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) c) P :=
        MeasureTheory.integrable_pi_iff.mp (hZg2 i) c
      have hc1 : (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) c ∂P)
          = (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) ∂P) c := by
        have hcomm := ContinuousLinearMap.integral_comp_comm
          (L := (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (F.ncols l) => Fin (F.ncols l) → ℝ) c))
          (φ := fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω)) (hZg2 i)
        simpa using hcomm
      rw [← hc1]
      have hc2 : (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) c ∂P) c'
          = (∫ ω, PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) c c' ∂P) := by
        have hcomm := ContinuousLinearMap.integral_comp_comm
          (L := (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin (F.ncols l) => ℝ) c'))
          (φ := fun ω => PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul (Z i ω) (Z i ω) c) hI
        simpa using hcomm.symm
      rw [hc2]
      simp only [hTM, Z]
    rw [hG1, hG2]
    exact hsigma l (e.symm i).1 (e.symm i).2
  have hZdeg : sigmaLR D F.toTensorFrame X y P l = 0 →
      ∀ i : Fin m, ∀ᵐ ω ∂P, Z i ω = 0 :=
    fun h0 => absurd h0 (ne_of_gt hsigpos)
  have hmain := hmatM (F.nrows l) (F.ncols l) m hnr hnc hm c (KLRl l)
    (sigmaLR D F.toTensorFrame X y P l) hKpos (Real.sqrt_nonneg _) Z
    hZmeas hZindep hZint hZL2 hZcenter hZpsi hZg1 hZg2 hZsup hZdeg u hu
  have pCoeffL2 : ∀ (c' : Fin 3 → ℝ),
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c'
        = Real.sqrt (∑ i : Fin 3, c' i ^ 2) := fun c' => rfl
  have pLogPlus : ∀ x : ℝ, logPlus x = max (Real.log x) 0 := fun x => rfl
  have pMulTranspose : ∀ (A B : Matrix (Fin 2) (Fin 3) ℝ) (i j : Fin 2),
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatMulTranspose A B i j
        = ∑ k : Fin 3, A i k * B j k := fun A B i j => rfl
  have pTransposeMul : ∀ (A B : Matrix (Fin 2) (Fin 3) ℝ) (c c' : Fin 3),
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatTransposeMul A B c c'
        = ∑ k : Fin 2, A k c * B k c' := fun A B c c' => rfl
  have pLinf : ∀ (c' : Fin 3 → ℝ),
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c'
        = ⨆ i : Fin 3, |c' i| := fun c' => rfl
  have hmono : ∀ ω : Ω,
      Co * (sigmaLR D F.toTensorFrame X y P l
              * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c
              * Real.sqrt u
            + KLRl l * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll C1o (KLRl l) (sigmaLR D F.toTensorFrame X y P l)
                * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c
                * u)
        ≤ Co * (sigmaLR D F.toTensorFrame X y P l * Real.sqrt (u / mEff D)
            + KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l))
                * aMax D * u) := by
    intro ω
    have hwobLog : ∀ x : ℝ,
        PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobLogPlus x
          = max (Real.log x) 0 := fun x => rfl
    have hlogPlus : ∀ x : ℝ, logPlus x = max (Real.log x) 0 := fun x => rfl
    have hell : PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll C1o (KLRl l) (sigmaLR D F.toTensorFrame X y P l)
        = 1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l) := by
      have h1 : PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll C1o (KLRl l) (sigmaLR D F.toTensorFrame X y P l)
          = 1 + PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobLogPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l) := by
        show (if sigmaLR D F.toTensorFrame X y P l = 0 then (1:ℝ)
            else 1 + PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobLogPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l))
          = 1 + PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobLogPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l)
        rw [if_neg (ne_of_gt hsigpos)]
      rw [h1]
      exact congrArg (fun t : ℝ => 1 + t) (hwobLog _)
    have hS : ∑ i : Fin m, (c i) ^ 2 = ∑ j ∈ Jidx D, (afun D j) ^ 2 := by
      refine Finset.sum_bij (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => (e.symm i : HetIdx D))
        ?_ ?_ ?_ ?_
      · intro i _
        exact (e.symm i).2
      · intro i₁ i₂ _ _ h
        exact e.symm.injective (Subtype.ext h)
      · intro j hj
        exact ⟨e ⟨j, hj⟩, Finset.mem_univ _, by simp⟩
      · intro i _
        simp [c]
    have hL2eq : PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c
        = Real.sqrt (∑ i : Fin m, (c i) ^ 2) := rfl
    have hmEff : mEff D = (∑ j ∈ Jidx D, (afun D j) ^ 2)⁻¹ := rfl
    have hSn : 0 ≤ ∑ j ∈ Jidx D, (afun D j) ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg (afun D j))
    have hsqrt : PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c
        * Real.sqrt u = Real.sqrt (u / mEff D) := by
      rw [hL2eq, hS, hmEff, div_eq_mul_inv, inv_inv,
        mul_comm u (∑ j ∈ Jidx D, (afun D j) ^ 2), Real.sqrt_mul hSn]
    have hLinfle : PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c
        ≤ aMax D := by
      have hL : PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c
          = ⨆ i : Fin m, |c i| := rfl
      have hA : aMax D = ⨆ j ∈ Jidx D, afun D j := rfl
      rw [hL, hA]
      haveI hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      refine ciSup_le (fun i => ?_)
      have hj : (e.symm i).1 ∈ Jidx D := (e.symm i).2
      have hnn : 0 ≤ afun D (e.symm i).1 := hafun_nn _ hj
      have hUp : afun D (e.symm i).1 ≤ ⨆ j ∈ Jidx D, afun D j := by
        have hb1 : BddAbove (Set.range (fun _ : (e.symm i).1 ∈ Jidx D => afun D (e.symm i).1)) :=
          ⟨afun D (e.symm i).1, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
        have h1 : afun D (e.symm i).1
            ≤ ⨆ (_ : (e.symm i).1 ∈ Jidx D), afun D (e.symm i).1 := le_ciSup hb1 hj
        have hb2 : BddAbove (Set.range (fun j : HetIdx D => ⨆ (_ : j ∈ Jidx D), afun D j)) := by
          have hiSup : ∀ (p : Prop) (x : ℝ),
              (⨆ (_ : p), x) = sSup (Set.range (fun _ : p => x)) := fun p x => rfl
          refine ⟨max (∑ j ∈ Jidx D, afun D j) (⨆ (_ : False), (0 : ℝ)), ?_⟩
          rintro _ ⟨j, rfl⟩
          by_cases hjj : j ∈ Jidx D
          · haveI : Nonempty (j ∈ Jidx D) := ⟨hjj⟩
            exact le_trans (ciSup_le (fun _ => le_rfl))
              (le_trans (Finset.single_le_sum (f := fun j => afun D j)
                (fun i hi => hafun_nn i hi) hjj) (le_max_left _ _))
          · have hjr : Set.range (fun _ : (j ∈ Jidx D) => afun D j) = (∅ : Set ℝ) := by
              ext x
              simp [hjj]
            have h0r : Set.range (fun _ : False => (0 : ℝ)) = (∅ : Set ℝ) := by
              ext x
              simp
            have heq : (⨆ (_ : j ∈ Jidx D), afun D j) = (⨆ (_ : False), (0 : ℝ)) := by
              rw [hiSup, hiSup, hjr, h0r]
            change (⨆ (_ : j ∈ Jidx D), afun D j)
              ≤ max (∑ j ∈ Jidx D, afun D j) (⨆ (_ : False), (0 : ℝ))
            rw [heq]
            exact le_max_right _ _
        exact le_trans h1 (le_ciSup hb2 (e.symm i).1)
      rw [show c i = afun D (e.symm i).1 from rfl]
      exact abs_le.mpr ⟨by linarith, hUp⟩
    have hsigA : sigmaLR D F.toTensorFrame X y P l
        * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c
        * Real.sqrt u
        = sigmaLR D F.toTensorFrame X y P l * Real.sqrt (u / mEff D) := by
      rw [mul_assoc, hsqrt]
    rw [hsigA, hell]
    have hLnn : 0 ≤ logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l) := by
      rw [hlogPlus]
      exact le_max_right _ _
    have hu0 : 0 ≤ u := by linarith
    have hKLnn : 0 ≤ KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l)) := by
      have h1 : (0 : ℝ) ≤ 1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l) := by
        linarith
      exact mul_nonneg (le_of_lt hKpos) h1
    have hB : KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l))
          * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c
        ≤ KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l)) * aMax D :=
      mul_le_mul_of_nonneg_left hLinfle hKLnn
    have hA : KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l))
          * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c * u
        ≤ KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l)) * aMax D * u :=
      mul_le_mul_of_nonneg_right hB hu0
    have hstep : sigmaLR D F.toTensorFrame X y P l * Real.sqrt (u / mEff D)
          + KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l))
              * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c * u
        ≤ sigmaLR D F.toTensorFrame X y P l * Real.sqrt (u / mEff D)
          + KLRl l * (1 + logPlus (C1o * KLRl l / sigmaLR D F.toTensorFrame X y P l))
              * aMax D * u := by
      linarith
    exact mul_le_mul_of_nonneg_left hstep (le_of_lt hCo)
  have hop : ∀ ω : Ω,
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobMatOpNorm
          (fun a b => ∑ i, c i * Z i ω a b)
        = Statlib.HighDim.MatrixAnalysis.opNorm
            (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
              ∑ j ∈ Jidx D, afun D j * (F.unf l (centeredScore D X y P j ω)) a b) := by
    intro ω
    have hmat : (fun a b => ∑ i : Fin m, c i * Z i ω a b)
        = (fun a b => ∑ j ∈ Jidx D, afun D j * (F.unf l (centeredScore D X y P j ω)) a b) := by
      funext a b
      refine Finset.sum_bij (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => (e.symm i : HetIdx D))
        ?_ ?_ ?_ ?_
      · intro i _
        exact (e.symm i).2
      · intro i₁ i₂ _ _ h
        exact e.symm.injective (Subtype.ext h)
      · intro j hj
        exact ⟨e ⟨j, hj⟩, Finset.mem_univ _, by simp⟩
      · intro i _
        simp [c, Z]
    rw [hmat]
    rfl
  refine le_trans (measure_mono ?_) hmain
  intro ω hω
  exact lt_of_le_of_lt (hmono ω) (by rw [hop ω]; exact hω)

  /- @proof-region region.target-node.session.6283f69977537930 end -/

end Statlib.Imported

