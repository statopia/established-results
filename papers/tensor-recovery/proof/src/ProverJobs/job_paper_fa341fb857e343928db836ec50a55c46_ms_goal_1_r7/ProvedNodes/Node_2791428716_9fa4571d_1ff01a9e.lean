import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base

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
theorem statopia_math_node_2791428716_9fa4571d : ∃ M : ℝ, 1 ≤ M ∧
      ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [MeasurableSpace E] [BorelSpace E]
        {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
        (hnrow : ∀ r : Fin k, 0 < F.nrows r)
        (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
        (hJ : (Jidx D).Nonempty)
        (hafun_nn : ∀ j ∈ Jidx D, 0 ≤ afun D j)
        (hafun_sum : ∑ j ∈ Jidx D, afun D j = 1)
        (hInt : ∀ j ∈ Jidx D, Integrable (fun ω => y j ω • X j ω) P)
        (I_LR I_SP : Finset (Fin k)) (KLRl KSPp : Fin k → ℝ) (KF t : ℝ)
        (ht : 1 ≤ t)
        (hKLR : ∀ l ∈ I_LR, 0 ≤ KLRl l)
        (hKSP : ∀ p ∈ I_SP, 0 ≤ KSPp p)
        (c1 c0 : ℝ) (hc1 : 0 < c1) (hc0 : 0 < c0),
        
        (∀ ω : Ω,
            Zscore D X y P ω
              = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω)
        ∧ (∀ (I : Finset (Fin k)) (z : E),
            WLR F.toTensorFrame I z
              = ⨆ l ∈ I, Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l z))
        ∧ (∀ (I : Finset (Fin k)) (z : E),
            WSP F.toTensorFrame I z
              = ⨆ p ∈ I, ⨆ r : Fin (F.nrows p),
                  Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2))
        ∧ (∀ (ω : Ω) (l : Fin k),
            F.unf l (Zscore D X y P ω)
              = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • F.unf l (centeredScore D X y P j ω))
        
        ∧ (∀ l ∈ I_LR,
            0 ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl (M * c0) c1 t
            ∧ (0 < sigmaLR D F.toTensorFrame X y P l →
                2 * c0 * (sigmaLR D F.toTensorFrame X y P l
                      * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l t / mEff D)
                    + KLRl l * (1 + logPlus (c1 * KLRl l / sigmaLR D F.toTensorFrame X y P l))
                        * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l t)
                  ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl (M * c0) c1 t))
        
        ∧ (∀ p ∈ I_SP,
            0 ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp (M * c0) c1 t
            ∧ (0 < sigmaSP D F.toTensorFrame X y P p →
                2 * c0 * (sigmaSP D F.toTensorFrame X y P p
                      * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
                    + KSPp p * (1 + logPlus (c1 * KSPp p / sigmaSP D F.toTensorFrame X y P p))
                        * aMax D * vSP F.toTensorFrame (I_SP.card : ℝ) p t)
                  ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp (M * c0) c1 t))
        
        ∧ (0 ≤ KF →
            0 ≤ omegaF D F.toTensorFrame X y P KF (M * c0) c1 t
            ∧ (0 < sigmaF D F.toTensorFrame X y P →
                2 * c0 * (sigmaF D F.toTensorFrame X y P * Real.sqrt (t / mEff D)
                    + KF * (1 + logPlus (c1 * KF / sigmaF D F.toTensorFrame X y P)) * aMax D * t)
                  ≤ omegaF D F.toTensorFrame X y P KF (M * c0) c1 t))
        
        ∧ (omegaLR D F.toTensorFrame X y P ∅ KLRl (M * c0) c1 t = 0
            ∧ omegaSP D F.toTensorFrame X y P ∅ KSPp (M * c0) c1 t = 0) := by
  /- @proof-region region.target-node.session.6f31ba5b340a83b7 begin -/
  refine ⟨2, by norm_num, ?_⟩
  intro k d E hE1 hE2 hE3 hE4 Ω hmΩ P hP D F hk hnrow X y hJ hafun_nn hafun_sum hInt I_LR I_SP
    KLRl KSPp KF t ht hKLR hKSP c1 c0 hc1 hc0
  have key : ∀ (ι : Type) (s : Finset ι) (g : ι → ℝ) (b : ι), b ∈ s → g b ≤ ⨆ i ∈ s, g i := by
    intro ι s g b hb
    have hinner : g b ≤ ⨆ (_ : b ∈ s), g b :=
      le_ciSup ⟨g b, by rintro _ ⟨i, rfl⟩; exact le_refl _⟩ hb
    have hbdd : BddAbove (Set.range (fun i => ⨆ (_ : i ∈ s), g i)) := by
      refine ⟨max 0 (s.sup' ⟨b, hb⟩ g), ?_⟩
      rintro _ ⟨i, rfl⟩
      refine Real.iSup_le (fun hi => ?_) (le_max_left _ _)
      exact le_trans (Finset.le_sup' g hi) (le_max_right _ _)
    exact le_trans hinner (le_ciSup hbdd b)
  have hZ : ∀ ω : Ω,
      Zscore D X y P ω = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω := by
    intro om
    have hex : ∫ ω, ∑ j ∈ Jidx D, (afun D j) • (y j ω • X j ω) ∂P
        = ∑ j ∈ Jidx D, (afun D j) • ∫ ω, y j ω • X j ω ∂P := by
      rw [MeasureTheory.integral_finset_sum (Jidx D)]
      · refine Finset.sum_congr rfl (fun j hj => ?_)
        exact MeasureTheory.Integrable.integral_smul (afun D j) (hInt j hj)
      · intro j hj
        obtain ⟨hmeas, hfin⟩ := hInt j hj
        exact ⟨hmeas.const_smul' (afun D j),
          MeasureTheory.HasFiniteIntegral.smul (afun D j) hfin⟩
    simp only [Zscore, Bhat, BhatBar, centeredScore]
    simp only [← smul_smul]
    rw [hex]
    simp only [smul_sub, Finset.sum_sub_distrib]
  refine ⟨hZ, fun I z => ?_, fun I z => ?_, fun om l => ?_, fun l hl => ?_,
    fun p hp => ?_, fun hKF => ?_, ?_, ?_⟩
  · simp only [WLR]
    by_cases hI : I.Nonempty
    · obtain ⟨b0, hb0⟩ := hI
      rw [dif_pos ⟨b0, hb0⟩]
      have h0 : (0 : ℝ) ≤ I.sup' ⟨b0, hb0⟩
          (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l z)) :=
        le_trans (Statlib.HighDim.MatrixAnalysis.opNorm_nonneg (F.unf b0 z))
          (Finset.le_sup' (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l z)) hb0)
      refine le_antisymm ?_ ?_
      · exact (Finset.sup'_le_iff ⟨b0, hb0⟩
          (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l z))).mpr
          (fun b hb => key (Fin k) I (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l z)) b hb)
      · refine Real.iSup_le (fun l => ?_) h0
        exact Real.iSup_le
          (fun hl => Finset.le_sup' (fun l => Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l z)) hl) h0
    · rw [dif_neg hI]
      have hIe : I = ∅ := by
        ext a
        constructor
        · intro h
          exact absurd ⟨a, h⟩ hI
        · simp
      rw [hIe]
      simp
  ·
    have hln : ∀ (p : Fin k), l2InfNorm ((F.unf p) z)
        = ⨆ r : Fin (F.nrows p), Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2) := by
      intro p
      have hrow : ∀ (i : Fin (F.nrows p)),
          rowL2 ((F.unf p) z i) = Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) i c) ^ 2) := by
        intro i
        unfold rowL2
        rfl
      have hun : (Finset.univ : Finset (Fin (F.nrows p))).Nonempty :=
        ⟨⟨0, hnrow p⟩, Finset.mem_univ _⟩
      unfold l2InfNorm
      rw [dif_pos hun]
      simp only [hrow]
      have h0 : (0 : ℝ) ≤ (Finset.univ : Finset (Fin (F.nrows p))).sup' hun
          (fun i => Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) i c) ^ 2)) :=
        le_trans (Real.sqrt_nonneg _)
          (Finset.le_sup' (fun i => Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) i c) ^ 2))
            (Finset.mem_univ ⟨0, hnrow p⟩))
      refine le_antisymm ?_ ?_
      · refine (Finset.sup'_le_iff hun
          (fun i => Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) i c) ^ 2))).mpr (fun b _ => ?_)
        exact le_ciSup (Set.finite_range (fun i : Fin (F.nrows p) =>
          Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) i c) ^ 2))).bddAbove b
      · exact Real.iSup_le (fun i => Finset.le_sup'
          (fun i => Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) i c) ^ 2))
          (Finset.mem_univ i)) h0
    have hnn : ∀ (p : Fin k), 0 ≤ ⨆ r : Fin (F.nrows p),
        Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2) := by
      intro p
      have hb : BddAbove (Set.range (fun r : Fin (F.nrows p) =>
          Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2))) :=
        (Set.finite_range _).bddAbove
      exact le_trans (Real.sqrt_nonneg _) (le_ciSup hb (⟨0, hnrow p⟩ : Fin (F.nrows p)))
    simp only [WSP, hln]
    by_cases hI : I.Nonempty
    · obtain ⟨b0, hb0⟩ := hI
      rw [dif_pos ⟨b0, hb0⟩]
      have h0 : (0 : ℝ) ≤ I.sup' ⟨b0, hb0⟩ (fun p => ⨆ r : Fin (F.nrows p),
          Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2)) :=
        le_trans (hnn b0) (Finset.le_sup' (fun p => ⨆ r : Fin (F.nrows p),
          Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2)) hb0)
      refine le_antisymm ?_ ?_
      · exact (Finset.sup'_le_iff ⟨b0, hb0⟩ (fun p => ⨆ r : Fin (F.nrows p),
          Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2))).mpr
          (fun b hb => key (Fin k) I (fun p => ⨆ r : Fin (F.nrows p),
            Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2)) b hb)
      · refine Real.iSup_le (fun p => ?_) h0
        exact Real.iSup_le (fun hp => Finset.le_sup' (fun p => ⨆ r : Fin (F.nrows p),
          Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2)) hp) h0
    · rw [dif_neg hI]
      have hIe : I = ∅ := by
        ext a
        constructor
        · intro h
          exact absurd ⟨a, h⟩ hI
        · simp
      rw [hIe]
      simp
  ·
    rw [hZ om]
    simp only [map_smul, map_sum]
  · have hσ : 0 ≤ sigmaLR D F.toTensorFrame X y P l := by
      unfold sigmaLR
      exact Real.sqrt_nonneg _
    have hell : 1 ≤ ellFactor c1 (KLRl l) (sigmaLR D F.toTensorFrame X y P l) := by
      unfold ellFactor
      split_ifs with h
      · exact le_rfl
      · have hx : 0 ≤ logPlus (c1 * KLRl l / sigmaLR D F.toTensorFrame X y P l) := by
          unfold logPlus
          exact le_max_right _ _
        linarith
    have haM : 0 ≤ aMax D := by
      obtain ⟨j0, hj0⟩ := hJ
      have h1 : afun D j0 ≤ aMax D := by
        unfold aMax
        exact key (HetIdx D) (Jidx D) (fun j => afun D j) j0 hj0
      linarith [hafun_nn j0 hj0]
    have hu : 0 ≤ uLR F.toTensorFrame (I_LR.card : ℝ) l t := by
      unfold uLR
      have hlog : 0 ≤ Real.log (2 * (I_LR.card : ℝ)
          * ((F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ))) := by
        rcases Nat.eq_zero_or_pos I_LR.card with hc | hc
        · rw [hc]
          simp
        · have h1 : (1 : ℝ) ≤ (I_LR.card : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hc : 1 ≤ I_LR.card)
          have h2 : (1 : ℝ) ≤ (F.nrows l : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt (hnrow l) : 1 ≤ F.nrows l)
          have h3 : (0 : ℝ) ≤ (qdim F.toTensorFrame l : ℝ) := by positivity
          have h4 : (1 : ℝ) ≤ (F.nrows l : ℝ) + (qdim F.toTensorFrame l : ℝ) := by linarith
          exact Real.log_nonneg (by nlinarith [h1, h4])
      linarith
    have homega : omegaLR D F.toTensorFrame X y P I_LR KLRl (2 * c0) c1 t
        = 2 * c0 * ⨆ l' ∈ I_LR, (sigmaLR D F.toTensorFrame X y P l'
            * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l' t / mEff D)
          + KLRl l' * ellFactor c1 (KLRl l') (sigmaLR D F.toTensorFrame X y P l')
            * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l' t) := by
      simp only [omegaLR]
    have hkey := key (Fin k) I_LR (fun l' => sigmaLR D F.toTensorFrame X y P l'
            * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l' t / mEff D)
          + KLRl l' * ellFactor c1 (KLRl l') (sigmaLR D F.toTensorFrame X y P l')
            * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l' t) l hl
    constructor
    · rw [homega]
      refine mul_nonneg (by linarith) ?_
      have hbase : 0 ≤ sigmaLR D F.toTensorFrame X y P l
          * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l t / mEff D) :=
        mul_nonneg hσ (Real.sqrt_nonneg _)
      have hKp : 0 ≤ KLRl l * ellFactor c1 (KLRl l) (sigmaLR D F.toTensorFrame X y P l)
          * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l t :=
        mul_nonneg (mul_nonneg (mul_nonneg (hKLR l hl) (by linarith)) haM) hu
      have hnn : 0 ≤ sigmaLR D F.toTensorFrame X y P l
            * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l t / mEff D)
          + KLRl l * ellFactor c1 (KLRl l) (sigmaLR D F.toTensorFrame X y P l)
            * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l t := by
        linarith
      exact le_trans hnn hkey
    · intro hσpos
      have hell' : ellFactor c1 (KLRl l) (sigmaLR D F.toTensorFrame X y P l)
          = 1 + logPlus (c1 * KLRl l / sigmaLR D F.toTensorFrame X y P l) := by
        unfold ellFactor
        split_ifs with h
        · exact absurd h (by linarith)
        · rfl
      rw [homega]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [← hell']
      exact hkey
  · have hσ : 0 ≤ sigmaSP D F.toTensorFrame X y P p := by
      unfold sigmaSP
      exact Real.sqrt_nonneg _
    have hell : 1 ≤ ellFactor c1 (KSPp p) (sigmaSP D F.toTensorFrame X y P p) := by
      unfold ellFactor
      split_ifs with h
      · exact le_rfl
      · have hx : 0 ≤ logPlus (c1 * KSPp p / sigmaSP D F.toTensorFrame X y P p) := by
          unfold logPlus
          exact le_max_right _ _
        linarith
    have haM : 0 ≤ aMax D := by
      obtain ⟨j0, hj0⟩ := hJ
      have h1 : afun D j0 ≤ aMax D := by
        unfold aMax
        exact key (HetIdx D) (Jidx D) (fun j => afun D j) j0 hj0
      linarith [hafun_nn j0 hj0]
    have hu : 0 ≤ vSP F.toTensorFrame (I_SP.card : ℝ) p t := by
      unfold vSP
      have hlog : 0 ≤ Real.log (2 * (I_SP.card : ℝ) * (F.nrows p : ℝ)) := by
        rcases Nat.eq_zero_or_pos I_SP.card with hc | hc
        · rw [hc]
          simp
        · have h1 : (1 : ℝ) ≤ (I_SP.card : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt hc : 1 ≤ I_SP.card)
          have h2 : (1 : ℝ) ≤ (F.nrows p : ℝ) := by
            exact_mod_cast (Nat.succ_le_of_lt (hnrow p) : 1 ≤ F.nrows p)
          exact Real.log_nonneg (by nlinarith [h1, h2])
      linarith
    have homega : omegaSP D F.toTensorFrame X y P I_SP KSPp (2 * c0) c1 t
        = 2 * c0 * ⨆ p' ∈ I_SP, (sigmaSP D F.toTensorFrame X y P p'
            * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p' t / mEff D)
          + KSPp p' * ellFactor c1 (KSPp p') (sigmaSP D F.toTensorFrame X y P p')
            * aMax D * vSP F.toTensorFrame (I_SP.card : ℝ) p' t) := by
      simp only [omegaSP]
    have hkey := key (Fin k) I_SP (fun p' => sigmaSP D F.toTensorFrame X y P p'
            * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p' t / mEff D)
          + KSPp p' * ellFactor c1 (KSPp p') (sigmaSP D F.toTensorFrame X y P p')
            * aMax D * vSP F.toTensorFrame (I_SP.card : ℝ) p' t) p hp
    constructor
    · rw [homega]
      refine mul_nonneg (by linarith) ?_
      have hbase : 0 ≤ sigmaSP D F.toTensorFrame X y P p
          * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D) :=
        mul_nonneg hσ (Real.sqrt_nonneg _)
      have hKp : 0 ≤ KSPp p * ellFactor c1 (KSPp p) (sigmaSP D F.toTensorFrame X y P p)
          * aMax D * vSP F.toTensorFrame (I_SP.card : ℝ) p t :=
        mul_nonneg (mul_nonneg (mul_nonneg (hKSP p hp) (by linarith)) haM) hu
      have hnn : 0 ≤ sigmaSP D F.toTensorFrame X y P p
            * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
          + KSPp p * ellFactor c1 (KSPp p) (sigmaSP D F.toTensorFrame X y P p)
            * aMax D * vSP F.toTensorFrame (I_SP.card : ℝ) p t := by
        linarith
      exact le_trans hnn hkey
    · intro hσpos
      have hell' : ellFactor c1 (KSPp p) (sigmaSP D F.toTensorFrame X y P p)
          = 1 + logPlus (c1 * KSPp p / sigmaSP D F.toTensorFrame X y P p) := by
        unfold ellFactor
        split_ifs with h
        · exact absurd h (by linarith)
        · rfl
      rw [homega]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [← hell']
      exact hkey
  · have hσ : 0 ≤ sigmaF D F.toTensorFrame X y P := by
      unfold sigmaF
      exact Real.sqrt_nonneg _
    have hell : 1 ≤ ellFactor c1 KF (sigmaF D F.toTensorFrame X y P) := by
      unfold ellFactor
      split_ifs with h
      · exact le_rfl
      · have hx : 0 ≤ logPlus (c1 * KF / sigmaF D F.toTensorFrame X y P) := by
          unfold logPlus
          exact le_max_right _ _
        linarith
    have haM : 0 ≤ aMax D := by
      obtain ⟨j0, hj0⟩ := hJ
      have h1 : afun D j0 ≤ aMax D := by
        unfold aMax
        exact key (HetIdx D) (Jidx D) (fun j => afun D j) j0 hj0
      linarith [hafun_nn j0 hj0]
    have homega : omegaF D F.toTensorFrame X y P KF (2 * c0) c1 t
        = 2 * c0 * (sigmaF D F.toTensorFrame X y P * Real.sqrt (t / mEff D)
          + KF * ellFactor c1 KF (sigmaF D F.toTensorFrame X y P) * aMax D * t) := by
      simp only [omegaF]
    constructor
    · rw [homega]
      refine mul_nonneg (by linarith) ?_
      have hbase : 0 ≤ sigmaF D F.toTensorFrame X y P * Real.sqrt (t / mEff D) :=
        mul_nonneg hσ (Real.sqrt_nonneg _)
      have hKp : 0 ≤ KF * ellFactor c1 KF (sigmaF D F.toTensorFrame X y P) * aMax D * t :=
        mul_nonneg (mul_nonneg (mul_nonneg hKF (by linarith)) haM) (by linarith)
      linarith
    · intro hσpos
      have hell' : ellFactor c1 KF (sigmaF D F.toTensorFrame X y P)
          = 1 + logPlus (c1 * KF / sigmaF D F.toTensorFrame X y P) := by
        unfold ellFactor
        split_ifs with h
        · exact absurd h (by linarith)
        · rfl
      rw [homega]
      simp only [hell']
      exact le_rfl
  · simp [omegaLR]
  · simp [omegaSP]
  /- @proof-region region.target-node.session.6f31ba5b340a83b7 end -/

end Statlib.Imported

