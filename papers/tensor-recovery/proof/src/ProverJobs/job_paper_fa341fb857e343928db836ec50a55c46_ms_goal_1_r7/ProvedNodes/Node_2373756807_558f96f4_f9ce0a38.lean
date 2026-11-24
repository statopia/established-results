import Statlib.HighDim.Concentration.HansonWright
import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_1489401021_bd1f5bde_f9647c8a
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_2791428716_9fa4571d_1ff01a9e
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_4024672141_2c685f23_1ede5982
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
theorem statopia_math_node_2373756807_558f96f4 : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
    (hnrow : ∀ r : Fin k, 0 < F.nrows r)
    (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
    (I_LR : Finset (Fin k)) (KLRl : Fin k → ℝ)
    (c1 c0 C1 C : ℝ) (hc1 : 0 < c1) (hc0 : 0 < c0) (hC1 : 0 < C1) (hC : 0 < C)
    (hC1_eq : C1 = c1)
    (t : ℝ) (ht : 1 ≤ t)
    (hJ : (Jidx D).Nonempty)
    (ha_nn : ∀ j ∈ Jidx D, 0 ≤ afun D j)
    (ha_sum : ∑ j ∈ Jidx D, afun D j = 1)
    (hindep : iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
      centeredScore D X y P (j : HetIdx D)) P)
    (hcenter : ∀ j ∈ Jidx D, ∀ l : Fin k, ∀ i : Fin (F.nrows l), ∀ c : Fin (F.ncols l),
      (∫ ω, ((F.unf l (centeredScore D X y P j ω)) i c) ∂P) = 0)
    (hL2 : ∀ j ∈ Jidx D, ∀ l : Fin k, ∀ i : Fin (F.nrows l), ∀ c : Fin (F.ncols l),
      MemLp (fun ω => (F.unf l (centeredScore D X y P j ω)) i c) 2 P)
    (hOp2 : ∀ j ∈ Jidx D, ∀ l : Fin k,
      Integrable (fun ω =>
        (Statlib.HighDim.MatrixAnalysis.opNorm
          (F.unf l (centeredScore D X y P j ω))) ^ 2) P)
    (hGramRow : ∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D → ∀ i i' : Fin (F.nrows l),
      Integrable (fun ω => (∑ c : Fin (F.ncols l),
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i' c)) P)
    (hGramCol : ∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D → ∀ c c' : Fin (F.ncols l),
      Integrable (fun ω => (∑ i : Fin (F.nrows l),
        (F.unf l (centeredScore D X y P j ω)) i c
          * (F.unf l (centeredScore D X y P j ω)) i c')) P)
    (hsigma_nn : ∀ l : Fin k, 0 ≤ sigmaLR D F.toTensorFrame X y P l)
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
        ≤ (sigmaLR D F.toTensorFrame X y P l) ^ 2)
    (hKLR : ∀ l ∈ I_LR, 0 ≤ KLRl l ∧ ∀ j ∈ Jidx D,
      psiOne (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
        (F.unf l (centeredScore D X y P j ω))) P ≤ ENNReal.ofReal (KLRl l))
    (hZ : ∀ ω : Ω,
      Zscore D X y P ω
        = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω)
    (hZunf : ∀ (ω : Ω) (l : Fin k),
      F.unf l (Zscore D X y P ω)
        = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • F.unf l (centeredScore D X y P j ω))
    (hWLR : ∀ (I : Finset (Fin k)) (z : E),
      WLR F.toTensorFrame I z
        = ⨆ l ∈ I, Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l z))
    (hrad : ∀ l ∈ I_LR,
      0 ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t
      ∧ (0 < sigmaLR D F.toTensorFrame X y P l →
          2 * c0 * (sigmaLR D F.toTensorFrame X y P l
                * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l t / mEff D)
              + KLRl l * (1 + logPlus (c1 * KLRl l / sigmaLR D F.toTensorFrame X y P l))
                  * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l t)
            ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t))
    (htail : ∀ l : Fin k, 0 < sigmaLR D F.toTensorFrame X y P l → 0 < KLRl l →
      ∀ u : ℝ, 1 ≤ u →
      P {ω | c0 * (sigmaLR D F.toTensorFrame X y P l * Real.sqrt (u / mEff D)
                + KLRl l * (1 + logPlus (c1 * KLRl l / sigmaLR D F.toTensorFrame X y P l))
                    * aMax D * u)
              < Statlib.HighDim.MatrixAnalysis.opNorm
                  (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
                    ∑ j ∈ Jidx D, afun D j * (F.unf l (centeredScore D X y P j ω)) a b)}
        ≤ ENNReal.ofReal (((F.nrows l : ℝ) + (F.ncols l : ℝ)) * Real.exp (-u)))
    (hI_LR : I_LR.Nonempty),
    P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω)
          > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t}
      ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-t)) := by
  /- @proof-region region.target-node.session.d7f811e12001c11d begin -/
  intro k d E _ _ _ _ _ Ω _ P _ D F hk hnrow X y I_LR KLRl c1 c0 C1 C hc1 hc0 hC1 hC hC1_eq t ht hJ ha_nn ha_sum hindep hcenter hL2 hOp2 hGramRow hGramCol hsigma_nn hsigma hKLR hZ hZunf hWLR hrad htail hI_LR
  classical
  obtain ⟨l0, hl0⟩ := hI_LR
  have hω0 : 0 ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t := (hrad l0 hl0).1
  have hsub : {x | WLR F.toTensorFrame I_LR (Zscore D X y P x)
        > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t} ⊆
      ⋃ l ∈ I_LR, {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
        > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t} := by
    intro x hx
    by_contra hcon
    have hcon' : ∀ l, l ∈ I_LR →
        Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
          ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t := by
      intro l hl
      by_contra hlt
      exact hcon (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hl, not_le.mp hlt⟩⟩)
    have hle : WLR F.toTensorFrame I_LR (Zscore D X y P x)
        ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t := by
      rw [hWLR]
      exact Real.iSup_le (fun l => Real.iSup_le (fun hl => hcon' l hl) hω0) hω0
    exact absurd hx (not_lt.mpr hle)
  have hcard : 0 < I_LR.card := Finset.card_pos.mpr ⟨l0, hl0⟩
  have hmode : ∀ l ∈ I_LR,
      P {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
            > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t}
        ≤ ENNReal.ofReal (Real.exp (-t) / (2 * (I_LR.card : ℝ))) := by
    intro l hl
    by_cases hσ : 0 < sigmaLR D F.toTensorFrame X y P l
    · by_cases hK : 0 < KLRl l
      · have hcpos : (0 : ℝ) < (I_LR.card : ℝ) := Nat.cast_pos.mpr hcard
        have hnpos : (0 : ℝ) < (F.nrows l : ℝ) := Nat.cast_pos.mpr (hnrow l)
        have hqnn : (0 : ℝ) ≤ (F.ncols l : ℝ) := Nat.cast_nonneg (F.ncols l)
        have hmpos : (0 : ℝ) < (F.nrows l : ℝ) + (F.ncols l : ℝ) := by linarith
        have hc1' : (1 : ℝ) ≤ (I_LR.card : ℝ) := by
          have h : ((1 : ℕ) : ℝ) ≤ (I_LR.card : ℝ) := Nat.cast_le.mpr hcard
          simpa using h
        have hn1 : (1 : ℝ) ≤ (F.nrows l : ℝ) := by
          have h : ((1 : ℕ) : ℝ) ≤ (F.nrows l : ℝ) := Nat.cast_le.mpr (hnrow l)
          simpa using h
        have hq0 : (0 : ℝ) ≤ (qdim F.toTensorFrame l : ℝ) := Nat.cast_nonneg _
        have hmq : (0 : ℝ) < (F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ) := by linarith
        have hposq : (0 : ℝ) < 2 * (I_LR.card : ℝ)
            * ((F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ)) := by
          nlinarith [hcpos, hmq]
        have huval : uLR F.toTensorFrame (I_LR.card : ℝ) l t
            = t + Real.log (2 * (I_LR.card : ℝ)
                * ((F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ))) := by
          unfold uLR
          rfl
        have hu1 : 1 ≤ uLR F.toTensorFrame (I_LR.card : ℝ) l t := by
          rw [huval]
          have hlog : 0 ≤ Real.log
              (2 * (I_LR.card : ℝ)
                * ((F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ))) := by
            apply Real.log_nonneg
            nlinarith [hc1', hn1, hq0]
          linarith
        have hbudget : ((F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ))
              * Real.exp (-(uLR F.toTensorFrame (I_LR.card : ℝ) l t))
            = Real.exp (-t) / (2 * (I_LR.card : ℝ)) := by
          rw [huval, show -(t + Real.log
                (2 * (I_LR.card : ℝ) * ((F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ))))
              = -t + -(Real.log
                (2 * (I_LR.card : ℝ)
                  * ((F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ)))) by ring]
          simp only [Real.exp_add, Real.exp_neg, Real.exp_log hposq]
          have hcne : (I_LR.card : ℝ) ≠ 0 := ne_of_gt hcpos
          have hmne : (F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ) ≠ 0 := ne_of_gt hmq
          field_simp
          try ring
        have hqb : (F.nrows l : ℝ) + (F.ncols l : ℝ)
            = (F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ) := by
          have hnat : F.ncols l = qdim F.toTensorFrame l := by
            have hdim : F.nrows l * F.ncols l = ∏ r, F.nrows r := F.frame_dim l
            simp only [qdim, Ntot]
            rw [← hdim]
            exact (Nat.mul_div_right (F.ncols l) (hnrow l)).symm
          rw [hnat]
        have hop : ∀ x : Ω,
            Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
              = 2 * Statlib.HighDim.MatrixAnalysis.opNorm
                  (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
                    ∑ j ∈ Jidx D, afun D j
                      * (F.unf l (centeredScore D X y P j x)) a b) := by
          intro x
          rw [hZunf x l]
          rw [show (∑ j ∈ Jidx D, (afun D j) • F.unf l (centeredScore D X y P j x))
              = (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
                  ∑ j ∈ Jidx D, afun D j
                    * (F.unf l (centeredScore D X y P j x)) a b) from by
            funext a b
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]]
          unfold Statlib.HighDim.MatrixAnalysis.opNorm
          simp only [map_smul]
          rw [norm_smul, Real.norm_eq_abs]
          norm_num
        have hBle := (hrad l hl).2 hσ
        have hincl : {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
              > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t} ⊆
            {x | c0 * (sigmaLR D F.toTensorFrame X y P l
                    * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l t / mEff D)
                  + KLRl l * (1 + logPlus (c1 * KLRl l / sigmaLR D F.toTensorFrame X y P l))
                      * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l t)
                < Statlib.HighDim.MatrixAnalysis.opNorm
                    (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
                      ∑ j ∈ Jidx D, afun D j
                        * (F.unf l (centeredScore D X y P j x)) a b)} := by
          intro x hx
          have hx' : Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
              > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t := hx
          show c0 * (sigmaLR D F.toTensorFrame X y P l
                    * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l t / mEff D)
                  + KLRl l * (1 + logPlus (c1 * KLRl l / sigmaLR D F.toTensorFrame X y P l))
                      * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l t)
                < Statlib.HighDim.MatrixAnalysis.opNorm
                    (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
                      ∑ j ∈ Jidx D, afun D j
                        * (F.unf l (centeredScore D X y P j x)) a b)
          linarith [hBle, hx', hop x]
        refine le_trans (measure_mono hincl) ?_
        have hT := htail l hσ hK (uLR F.toTensorFrame (I_LR.card : ℝ) l t) hu1
        rw [hqb, hbudget] at hT
        exact hT
      · have hK0 : KLRl l = 0 := le_antisymm (not_lt.mp hK) (hKLR l hl).1
        have hpsi : ∀ j ∈ Jidx D, psiOne (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
            (F.unf l (centeredScore D X y P j ω))) P = 0 := by
          intro j hj
          have h := (hKLR l hl).2 j hj
          rw [hK0] at h
          simp only [ENNReal.ofReal_zero] at h
          exact le_antisymm h (zero_le _)
        have hAE : ∀ j ∈ Jidx D, AEStronglyMeasurable (fun ω =>
            Statlib.HighDim.MatrixAnalysis.opNorm
              (F.unf l (centeredScore D X y P j ω))) P := by
          intro j hj
          have h2 : AEStronglyMeasurable (fun ω =>
              (Statlib.HighDim.MatrixAnalysis.opNorm
                (F.unf l (centeredScore D X y P j ω))) ^ 2) P :=
            (hOp2 j hj l).aestronglyMeasurable
          have h3 : AEStronglyMeasurable (fun ω => Real.sqrt
              ((Statlib.HighDim.MatrixAnalysis.opNorm
                (F.unf l (centeredScore D X y P j ω))) ^ 2)) P :=
            Real.continuous_sqrt.comp_aestronglyMeasurable h2
          refine h3.congr ?_
          filter_upwards with ω
          exact Real.sqrt_sq (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _)
        have key : ∀ (q : ℕ) (s : Finset (Fin q)) (f : Fin q → ℝ),
            (∀ c ∈ s, 0 ≤ f c) → (∑ c ∈ s, f c = 0) → ∀ c ∈ s, f c = 0 := by
          intro q s
          refine Finset.induction_on s ?_ ?_
          · intro f _ _ c hc
            exact absurd hc (by simp)
          · intro a s ha ih f hnn hs c hc
            rw [Finset.sum_insert ha] at hs
            have h1 : 0 ≤ f a := hnn a (Finset.mem_insert_self a s)
            have h2 : 0 ≤ ∑ x ∈ s, f x :=
              Finset.sum_nonneg (fun x hx => hnn x (Finset.mem_insert_of_mem hx))
            have hfa : f a = 0 := by linarith
            have hs0 : ∑ x ∈ s, f x = 0 := by linarith
            rcases Finset.mem_insert.mp hc with rfl | hc'
            · exact hfa
            · exact ih f (fun x hx => hnn x (Finset.mem_insert_of_mem hx)) hs0 c hc'
        have hzero : ∀ j ∈ Jidx D,
            ∀ᵐ x ∂P, F.unf l (centeredScore D X y P j x) = 0 := by
          intro j hj
          have hop : (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
              (F.unf l (centeredScore D X y P j ω))) =ᵐ[P] 0 :=
            statopia_math_node_4024672141_2c685f23 _ (hAE j hj) (hpsi j hj)
          filter_upwards [hop] with x hx
          simp only [Pi.zero_apply] at hx
          have hcomp : ∀ (i : Fin (F.nrows l)) (c : Fin (F.ncols l)),
              ((Matrix.toEuclideanLin (F.unf l (centeredScore D X y P j x)).transpose)
                (EuclideanSpace.single i 1)).ofLp c
                = (F.unf l (centeredScore D X y P j x)) i c := by
            intro i c
            rw [Matrix.piLp_ofLp_toEuclideanLin, EuclideanSpace.ofLp_single,
              Matrix.toLin'_apply, Matrix.mulVec_single_one]
            simp
          have hentry : ∀ (i : Fin (F.nrows l)) (c : Fin (F.ncols l)),
              (F.unf l (centeredScore D X y P j x)) i c = 0 := by
            intro i c
            have hb := Statlib.HighDim.MatrixAnalysis.opNorm_transpose_vec_le
              (F.unf l (centeredScore D X y P j x)) (EuclideanSpace.single i 1)
            rw [hx, zero_mul] at hb
            have hv : ‖(Matrix.toEuclideanLin
                (F.unf l (centeredScore D X y P j x)).transpose)
                (EuclideanSpace.single i 1)‖ = 0 := le_antisymm hb (norm_nonneg _)
            have hsq : ‖(Matrix.toEuclideanLin
                (F.unf l (centeredScore D X y P j x)).transpose)
                (EuclideanSpace.single i 1)‖ ^ 2
                = ∑ c' : Fin (F.ncols l),
                    ((F.unf l (centeredScore D X y P j x)) i c') ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl ?_
              intro c' _
              rw [hcomp i c']
              simp
            have hsum0 : ∑ c' : Fin (F.ncols l),
                ((F.unf l (centeredScore D X y P j x)) i c') ^ 2 = 0 := by
              rw [← hsq, hv]
              norm_num
            have h2 := key (F.ncols l) Finset.univ
              (fun c' => ((F.unf l (centeredScore D X y P j x)) i c') ^ 2)
              (fun c' _ => sq_nonneg _) hsum0 c (Finset.mem_univ c)
            exact sq_eq_zero_iff.mp h2
          funext i c
          simpa using hentry i c
        have keyC : ∀ {α : Type} (s : Finset α) (p : α → Ω → Prop),
            (∀ a ∈ s, ∀ᵐ x ∂P, p a x) → ∀ᵐ x ∂P, ∀ a ∈ s, p a x := by
          intro α s
          refine Finset.induction_on s ?_ ?_
          · intro p _
            filter_upwards with x a ha
            exact absurd ha (by simp)
          · intro a s ha ih p hp
            have h1 : ∀ᵐ x ∂P, p a x := hp a (Finset.mem_insert_self a s)
            have h2 : ∀ᵐ x ∂P, ∀ b ∈ s, p b x :=
              ih p (fun b hb => hp b (Finset.mem_insert_of_mem hb))
            filter_upwards [h1, h2] with x hx1 hx2 b hb
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact hx1
            · exact hx2 b hb'
        have hsum : (fun x => ∑ j ∈ Jidx D, (afun D j)
              • F.unf l (centeredScore D X y P j x)) =ᵐ[P] 0 := by
          filter_upwards [keyC (Jidx D)
            (fun j x => F.unf l (centeredScore D X y P j x) = 0) hzero] with x hx
          simp only [Pi.zero_apply]
          exact Finset.sum_eq_zero (fun j hj => by rw [hx j hj, smul_zero])
        have hz : (fun x => F.unf l (Zscore D X y P x)) =ᵐ[P] 0 := by
          filter_upwards [hsum] with x hx
          simp only [Pi.zero_apply] at hx ⊢
          rw [hZunf x l, hx, smul_zero]
        have hopZ : Statlib.HighDim.MatrixAnalysis.opNorm
            (0 : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ) = 0 := by
          unfold Statlib.HighDim.MatrixAnalysis.opNorm
          simp
        have hnull : P {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
              > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t} = 0 := by
          have h1 : ∀ᵐ x ∂P, ¬ (omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t
              < Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))) := by
            filter_upwards [hz] with x hx
            simp only [Pi.zero_apply] at hx ⊢
            rw [hx, hopZ]
            exact not_lt.mpr hω0
          rw [MeasureTheory.ae_iff] at h1
          simpa only [not_not] using h1
        rw [hnull]
        exact zero_le _
    · have hopZ : Statlib.HighDim.MatrixAnalysis.opNorm
          (0 : Matrix (Fin (F.nrows l)) (Fin (F.ncols l)) ℝ) = 0 := by
        unfold Statlib.HighDim.MatrixAnalysis.opNorm
        simp
      have key : ∀ (q : ℕ) (s : Finset (Fin q)) (f : Fin q → ℝ),
          (∀ c ∈ s, 0 ≤ f c) → (∑ c ∈ s, f c = 0) → ∀ c ∈ s, f c = 0 := by
        intro q s
        refine Finset.induction_on s ?_ ?_
        · intro f _ _ c hc
          exact absurd hc (by simp)
        · intro a s ha ih f hnn hs c hc
          rw [Finset.sum_insert ha] at hs
          have h1 : 0 ≤ f a := hnn a (Finset.mem_insert_self a s)
          have h2 : 0 ≤ ∑ x ∈ s, f x :=
            Finset.sum_nonneg (fun x hx => hnn x (Finset.mem_insert_of_mem hx))
          have hfa : f a = 0 := by linarith
          have hs0 : ∑ x ∈ s, f x = 0 := by linarith
          rcases Finset.mem_insert.mp hc with rfl | hc'
          · exact hfa
          · exact ih f (fun x hx => hnn x (Finset.mem_insert_of_mem hx)) hs0 c hc'
      have keyFin : ∀ {α : Type} (s : Finset α) (p : α → Ω → Prop),
          (∀ a ∈ s, ∀ᵐ x ∂P, p a x) → ∀ᵐ x ∂P, ∀ a ∈ s, p a x := by
        intro α s
        refine Finset.induction_on s ?_ ?_
        · intro p _
          filter_upwards with x a ha
          exact absurd ha (by simp)
        · intro a s ha ih p hp
          have h1 : ∀ᵐ x ∂P, p a x := hp a (Finset.mem_insert_self a s)
          have h2 : ∀ᵐ x ∂P, ∀ b ∈ s, p b x :=
            ih p (fun b hb => hp b (Finset.mem_insert_of_mem hb))
          filter_upwards [h1, h2] with x hx1 hx2 b hb
          rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hx1
          · exact hx2 b hb'
      have hsum : (fun x => ∑ j ∈ Jidx D, (afun D j)
            • F.unf l (centeredScore D X y P j x)) =ᵐ[P] 0 := by
        have hzero : ∀ j ∈ Jidx D,
            ∀ᵐ x ∂P, F.unf l (centeredScore D X y P j x) = 0 := by
          intro j hj
          have hσ0 : sigmaLR D F.toTensorFrame X y P l = 0 :=
            le_antisymm (not_lt.mp hσ) (hsigma_nn l)
          set G : Matrix (Fin (F.nrows l)) (Fin (F.nrows l)) ℝ :=
            (fun i i' : Fin (F.nrows l) =>
              (∫ x, (∑ c : Fin (F.ncols l),
                (F.unf l (centeredScore D X y P j x)) i c
                  * (F.unf l (centeredScore D X y P j x)) i' c) ∂P)) with hGdef
          have hG0 : Statlib.HighDim.MatrixAnalysis.opNorm G = 0 := by
            refine le_antisymm ?_ (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg G)
            have hh := hsigma l j hj
            rw [hσ0, show ((0 : ℝ) ^ 2) = 0 from by norm_num] at hh
            exact le_trans (le_max_left _ _) hh
          have hdiag : ∀ i : Fin (F.nrows l), G i i = 0 := by
            intro i
            have h1 : |G i i| ≤ ‖G‖ :=
              Statlib.HighDim.Concentration.matrix_entry_abs_le_l2_opNorm G i i
            rw [← Statlib.HighDim.MatrixAnalysis.opNorm_eq_l2, hG0] at h1
            exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _))
          have hrowi : ∀ i : Fin (F.nrows l),
              (fun x => ∑ c : Fin (F.ncols l),
                (F.unf l (centeredScore D X y P j x)) i c
                  * (F.unf l (centeredScore D X y P j x)) i c) =ᵐ[P] 0 := by
            intro i
            refine (MeasureTheory.integral_eq_zero_iff_of_nonneg ?_
              (hGramRow l j hj i i)).mp ?_
            · intro x
              exact Finset.sum_nonneg (fun c _ => mul_self_nonneg _)
            · exact hdiag i
          have hentry : ∀ i : Fin (F.nrows l), ∀ᵐ x ∂P, ∀ c : Fin (F.ncols l),
              F.unf l (centeredScore D X y P j x) i c = 0 := by
            intro i
            have hkey := keyFin Finset.univ (fun c x =>
              F.unf l (centeredScore D X y P j x) i c = 0) (fun c _ => by
                filter_upwards [hrowi i] with x hx
                simp only [Pi.zero_apply] at hx
                have h0 := key (F.ncols l) Finset.univ
                  (fun c' => F.unf l (centeredScore D X y P j x) i c'
                    * F.unf l (centeredScore D X y P j x) i c')
                  (fun c' _ => mul_self_nonneg _) (by simpa using hx) c
                  (Finset.mem_univ c)
                rwa [mul_self_eq_zero] at h0)
            simpa using hkey
          have hall : ∀ᵐ x ∂P, ∀ i : Fin (F.nrows l), ∀ c : Fin (F.ncols l),
              F.unf l (centeredScore D X y P j x) i c = 0 := by
            have h := keyFin Finset.univ (fun i x => ∀ c : Fin (F.ncols l),
              F.unf l (centeredScore D X y P j x) i c = 0) (fun i _ => hentry i)
            simpa using h
          filter_upwards [hall] with x hx
          funext i c
          simpa using hx i c
        filter_upwards [keyFin (Jidx D)
          (fun j x => F.unf l (centeredScore D X y P j x) = 0) hzero] with x hx
        simp only [Pi.zero_apply]
        exact Finset.sum_eq_zero (fun j hj => by rw [hx j hj, smul_zero])
      have hz : (fun x => F.unf l (Zscore D X y P x)) =ᵐ[P] 0 := by
        filter_upwards [hsum] with x hx
        simp only [Pi.zero_apply] at hx ⊢
        rw [hZunf x l, hx, smul_zero]
      have hnull : P {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
            > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t} = 0 := by
        have h1 : ∀ᵐ x ∂P, ¬ (omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t
            < Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))) := by
          filter_upwards [hz] with x hx
          simp only [Pi.zero_apply] at hx ⊢
          rw [hx, hopZ]
          exact not_lt.mpr hω0
        rw [MeasureTheory.ae_iff] at h1
        simpa only [not_not] using h1
      rw [hnull]
      exact zero_le _
  have hconst : ∑ l ∈ I_LR, ENNReal.ofReal (Real.exp (-t) / (2 * (I_LR.card : ℝ)))
      = ENNReal.ofReal (Real.exp (-t) / 2) := by
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hc : (I_LR.card : ℝ) ≠ 0 := by
      have hp : 0 < (I_LR.card : ℝ) := Nat.cast_pos.mpr hcard
      linarith
    field_simp
  have hUnion :
      P (⋃ l ∈ I_LR, {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
            > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t})
        ≤ ENNReal.ofReal (Real.exp (-t) / 2) := by
    refine le_trans (measure_biUnion_finset_le I_LR (fun l =>
      {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
            > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t})) ?_
    calc ∑ l ∈ I_LR, P {x |
            Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
              > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t}
        ≤ ∑ l ∈ I_LR, ENNReal.ofReal (Real.exp (-t) / (2 * (I_LR.card : ℝ))) :=
          Finset.sum_le_sum hmode
      _ = ENNReal.ofReal (Real.exp (-t) / 2) := hconst
  calc P {x | WLR F.toTensorFrame I_LR (Zscore D X y P x)
          > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t}
      ≤ P (⋃ l ∈ I_LR, {x | Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l (Zscore D X y P x))
          > omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t}) := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-t) / 2) := hUnion
    _ = ENNReal.ofReal ((1 / 2) * Real.exp (-t)) := by
        congr 1
        ring
  /- @proof-region region.target-node.session.d7f811e12001c11d end -/

end Statlib.Imported

