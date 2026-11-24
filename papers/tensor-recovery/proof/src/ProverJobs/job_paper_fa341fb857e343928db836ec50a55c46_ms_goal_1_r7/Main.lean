import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Statlib.HighDim.MatrixAnalysis.WedinSinTheta
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ExternalNodes.Node_2432a31a352d451faa8b
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base

namespace PaperProofTasks.job_paper_fa341fb857e343928db836ec50a55c46

set_option maxHeartbeats 1000000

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

theorem statlean_file_goal_1_707a6373b26a :
    ∃ C1 C : ℝ, 0 < C1 ∧ 0 < C ∧
      ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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
        (I_LR I_SP : Finset (Fin k)) (KLRl KSPp : Fin k → ℝ) (KF : ℝ)
        (hKLR : ∀ l ∈ I_LR, 0 ≤ KLRl l ∧ ∀ j ∈ Jidx D,
          psiOne (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
            (F.unf l (centeredScore D X y P j ω))) P ≤ ENNReal.ofReal (KLRl l))
        (hKSP : ∀ p ∈ I_SP, 0 ≤ KSPp p ∧ ∀ j ∈ Jidx D, ∀ r : Fin (F.nrows p),
          psiOne (fun ω => Real.sqrt (∑ c : Fin (F.ncols p),
            (((F.unf p (centeredScore D X y P j ω)) r c) ^ 2))) P
            ≤ ENNReal.ofReal (KSPp p))
        (t : ℝ) (ht : 1 ≤ t),
          (I_LR.Nonempty →
            P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) >
                  omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t}
                ≤ ENNReal.ofReal ((1 / 2) * Real.exp (-t)))
          ∧ (I_SP.Nonempty →
            P {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) >
                  omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t}
                ≤ ENNReal.ofReal (Real.exp (-t)))
          ∧ ((0 ≤ KF ∧ ∀ j ∈ Jidx D,
                psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
              P {ω | ‖Zscore D X y P ω‖ > omegaF D F.toTensorFrame X y P KF C C1 t}
                ≤ ENNReal.ofReal (2 * Real.exp (-t)))
          ∧ ((0 ≤ KF ∧ ∀ j ∈ Jidx D,
                psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
              I_LR.Nonempty → I_SP.Nonempty →
              ENNReal.ofReal (1 - 7 / 2 * Real.exp (-t)) ≤
                P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω)
                        ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t
                      ∧ WSP F.toTensorFrame I_SP (Zscore D X y P ω)
                        ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t
                      ∧ ‖Zscore D X y P ω‖ ≤ omegaF D F.toTensorFrame X y P KF C C1 t})
          ∧ (0 < I_LR.card + I_SP.card →
              ENNReal.ofReal (1 - 2 * Real.exp (-t)) ≤
                P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω)
                        ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl C C1 t
                      ∧ WSP F.toTensorFrame I_SP (Zscore D X y P ω)
                        ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t})
          ∧ (I_LR.card + I_SP.card = 0 →
              (0 ≤ KF ∧ ∀ j ∈ Jidx D,
                psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
              ENNReal.ofReal (1 - 2 * Real.exp (-t)) ≤
                P {ω | ‖Zscore D X y P ω‖ ≤ omegaF D F.toTensorFrame X y P KF C C1 t})
:= by
  /- @proof-region region.root.09a9e2f0667d begin -/
  obtain ⟨M, hM1, hM⟩ := statopia_math_node_2791428716_9fa4571d
  obtain ⟨C1o, Co, hC1o, hCo, hmat, hhil⟩ :=
    PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.paper_4c6ff5aa99574cfb8a4a99693cfbc6c8
  refine ⟨C1o, M * Co, hC1o, mul_pos (lt_of_lt_of_le zero_lt_one hM1) hCo, ?_⟩
  intro k d E _ _ _ _ _ Ω _ P _ D F hk hnrow X y hX hy hYX hU2 hindep I_LR I_SP KLRl KSPp KF hKLR hKSP t ht
  have hmat6 := fun (d1 d2 m : ℕ) (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < m) =>
    hmat d1 d2 m h1 h2 h3 (Ω := Ω)
  have hhil6 := fun (m : ℕ) (hm : 0 < m) => hhil m hm (H := E) (Ω := Ω)
  have hKLRnn : ∀ l ∈ I_LR, 0 ≤ KLRl l := fun l hl => (hKLR l hl).1
  have hKLRpsi : ∀ l ∈ I_LR, ∀ j ∈ Jidx D,
      psiOne (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
        (F.unf l (centeredScore D X y P j ω))) P ≤ ENNReal.ofReal (KLRl l) :=
    fun l hl j hj => (hKLR l hl).2 j hj
  have hKSPnn : ∀ p ∈ I_SP, 0 ≤ KSPp p := fun p hp => (hKSP p hp).1
  have hKSPpsi : ∀ p ∈ I_SP, ∀ j ∈ Jidx D, ∀ r : Fin (F.nrows p),
      psiOne (fun ω => Real.sqrt (∑ c : Fin (F.ncols p),
        ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2)) P ≤ ENNReal.ofReal (KSPp p) :=
    fun p hp j hj r => (hKSP p hp).2 j hj r
  have hsigmaF_nn : 0 ≤ sigmaF D F.toTensorFrame X y P := Real.sqrt_nonneg _
  have hwt_nn : ∀ x : Fin d → ℝ, 0 ≤ wt D x := by
    intro x
    unfold wt
    by_cases h : D.loc = {D.s}
    · rw [if_pos h]
      norm_num
    · rw [if_neg h]
      exact div_nonneg (D.6 _) (Finset.sum_nonneg (fun u _ => D.6 _))
  have hwt_sum : ∑ v ∈ D.loc, wt D v = 1 := by
    by_cases h : D.loc = {D.s}
    · rw [h, Finset.sum_singleton]
      unfold wt
      exact if_pos h
    · have hW : (∑ u ∈ D.loc, D.K (fun i => (u i - D.s i) / D.h)) ≠ 0 := D.9 h
      have hcongr : ∑ v ∈ D.loc, wt D v
          = ∑ v ∈ D.loc, D.K (fun i => (v i - D.s i) / D.h)
              / (∑ u ∈ D.loc, D.K (fun i => (u i - D.s i) / D.h)) :=
        Finset.sum_congr rfl (fun v _ => by unfold wt; exact if_neg h)
      rw [hcongr, ← Finset.sum_div, div_self hW]
  have hafun_nn : ∀ j ∈ Jidx D, 0 ≤ afun D j := by
    intro j _
    unfold afun
    exact div_nonneg (hwt_nn _) (Nat.cast_nonneg _)
  have hsig : ∑ j ∈ (D.loc.attach.sigma (fun v => (Finset.univ : Finset (Fin (D.mc v))))),
      afun D j = 1 := by
    first
      | rw [← Finset.sum_sigma]
      | rw [Finset.sum_sigma]
    have hinner : ∀ a : ↥D.loc,
        (∑ i ∈ (Finset.univ : Finset (Fin (D.mc a))), afun D ⟨a, i⟩) = wt D ↑a := by
      intro a
      have hstep : ∀ i : Fin (D.mc a), afun D ⟨a, i⟩ = wt D ↑a / (D.mc a : ℝ) :=
        fun i => rfl
      rw [Finset.sum_congr rfl (fun i _ => hstep i), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hne : (D.mc a : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.pos_iff_ne_zero.mp (D.11 a))
      rw [mul_comm, div_mul_cancel₀ _ hne]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_attach]
    exact hwt_sum
  have hafun_sum : ∑ j ∈ Jidx D, afun D j = 1 := by
    rw [← hsig]
    refine Finset.sum_subset ?_ ?_
    · intro x hx
      rw [Jidx] at hx
      exact (Finset.mem_filter.mp hx).1
    · intro x hx hxnot
      rw [Jidx, Finset.mem_filter] at hxnot
      have hnp : ¬ (0 < wt D ↑x.fst) := fun hc => hxnot ⟨hx, hc⟩
      have hzero : wt D ↑x.fst = 0 := le_antisymm (not_lt.mp hnp) (hwt_nn _)
      unfold afun
      rw [hzero, zero_div]
  have hJ : (Jidx D).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hafun_sum
    simp at hafun_sum
  have hAsq_pos : 0 < ∑ j ∈ Jidx D, (afun D j) ^ 2 := by
    have hex : ∃ j ∈ Jidx D, 0 < afun D j := by
      by_contra h
      push_neg at h
      have hzero : ∀ j ∈ Jidx D, afun D j = 0 :=
        fun j hj => le_antisymm (h j hj) (hafun_nn j hj)
      rw [Finset.sum_congr rfl hzero] at hafun_sum
      simp at hafun_sum
    obtain ⟨j0, hj0, hpos⟩ := hex
    exact lt_of_lt_of_le (pow_pos hpos 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg _) hj0)
  have hmEff_pos : 0 < mEff D := by
    unfold mEff
    exact inv_pos.mpr hAsq_pos
  have haMax_nn : 0 ≤ aMax D := by
    obtain ⟨j0, hj0⟩ := hJ
    classical
    have h1 : afun D j0 ≤ ⨆ (_ : j0 ∈ Jidx D), afun D j0 :=
      le_ciSup (f := fun (_ : j0 ∈ Jidx D) => afun D j0)
        (Set.finite_range _ |>.bddAbove) hj0
    have h2 : (⨆ (_ : j0 ∈ Jidx D), afun D j0) ≤ aMax D := by
      unfold aMax
      exact le_ciSup (f := fun j => ⨆ (_ : j ∈ Jidx D), afun D j)
        (Set.finite_range _ |>.bddAbove) j0
    exact le_trans (hafun_nn j0 hj0) (le_trans h1 h2)
  
  obtain ⟨hid, hWLR, hWSP, hunf, hradLR, hradSP, hradF, hempty⟩ :=
    hM D F hk hnrow X y hJ hafun_nn hafun_sum hYX I_LR I_SP KLRl KSPp KF t ht
      hKLRnn hKSPnn C1o Co hC1o hCo
  have hmean : ∀ j ∈ Jidx D, ∫ ω, centeredScore D X y P j ω ∂P = 0 := by
    intro j hj
    show ∫ ω, (y j ω • X j ω - ∫ ω', y j ω' • X j ω' ∂P) ∂P = 0
    rw [integral_sub (hYX j hj) (integrable_const _)]
    simp
  
  have hpsi_bridge : ∀ (f : Ω → ℝ), psiOne f P =
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobPsi1Norm f P :=
    fun f => rfl
  have hlogplus_bridge : ∀ x : ℝ, logPlus x =
      PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobLogPlus x :=
    fun x => rfl
  
  have hWLRe : ∀ z : E, WLR F.toTensorFrame (∅ : Finset (Fin k)) z = 0 := by
    intro z
    simp only [WLR]
    rw [dif_neg (by simp)]
  have hWSRe : ∀ z : E, WSP F.toTensorFrame (∅ : Finset (Fin k)) z = 0 := by
    intro z
    simp only [WSP]
    rw [dif_neg (by simp)]
  have hcompl_bound : ∀ (s : Set Ω) (r : ℝ), 0 ≤ r → P sᶜ ≤ ENNReal.ofReal r →
      ENNReal.ofReal (1 - r) ≤ P s := by
    intro s r hr hbad
    have hunion : (1 : ENNReal) ≤ P s + P sᶜ := by
      have huniv : s ∪ sᶜ = Set.univ := by
        ext ω
        simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ]
        tauto
      calc (1 : ENNReal) = P Set.univ := by rw [measure_univ]
        _ = P (s ∪ sᶜ) := by rw [huniv]
        _ ≤ P s + P sᶜ := measure_union_le s sᶜ
    have h2 : (1 : ENNReal) ≤ P s + ENNReal.ofReal r :=
      le_trans hunion (add_le_add_right hbad (P s))
    have h3 : (1 : ENNReal) - ENNReal.ofReal r ≤ P s := tsub_le_iff_right.mpr h2
    calc ENNReal.ofReal (1 - r) = ENNReal.ofReal 1 - ENNReal.ofReal r :=
          ENNReal.ofReal_sub 1 hr
      _ = (1 : ENNReal) - ENNReal.ofReal r := by rw [ENNReal.ofReal_one]
      _ ≤ P s := h3
  have hcomp2 : ∀ a b : Set Ω, P (a ∩ b)ᶜ ≤ P aᶜ + P bᶜ := by
    intro a b
    have hsub : (a ∩ b)ᶜ ⊆ aᶜ ∪ bᶜ := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
      tauto
    calc P (a ∩ b)ᶜ ≤ P (aᶜ ∪ bᶜ) := measure_mono hsub
      _ ≤ P aᶜ + P bᶜ := measure_union_le aᶜ bᶜ
  have hcomp3 : ∀ a b c : Set Ω, P (a ∩ b ∩ c)ᶜ ≤ P aᶜ + P bᶜ + P cᶜ := by
    intro a b c
    have hsub : (a ∩ b ∩ c)ᶜ ⊆ aᶜ ∪ bᶜ ∪ cᶜ := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hω ⊢
      tauto
    calc P (a ∩ b ∩ c)ᶜ ≤ P (aᶜ ∪ bᶜ ∪ cᶜ) := measure_mono hsub
      _ ≤ P (aᶜ ∪ bᶜ) + P cᶜ := measure_union_le (aᶜ ∪ bᶜ) cᶜ
      _ ≤ (P aᶜ + P bᶜ) + P cᶜ := add_le_add_left (measure_union_le aᶜ bᶜ) (P cᶜ)
  
  have hLRt : I_LR.Nonempty →
      P {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) >
            omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t}
        ≤ ENNReal.ofReal (1 / 2 * Real.exp (-t)) := by
    intro hne
    obtain ⟨hcenter, hL2, hOp2, hGramRow, hGramCol⟩ :=
      statopia_math_node_3328477324_ffa20c63 D F hk X y hX hy hYX hU2
    have hsigma_nn : ∀ l : Fin k, 0 ≤ sigmaLR D F.toTensorFrame X y P l :=
      fun l => Real.sqrt_nonneg _
    have hsigma : ∀ (l : Fin k) (j : HetIdx D), j ∈ Jidx D →
        max
          (Statlib.HighDim.MatrixAnalysis.opNorm (fun i i' : Fin (F.nrows l) =>
            (∫ ω, (∑ c : Fin (F.ncols l),
              (F.unf l (centeredScore D X y P j ω)) i c
                * (F.unf l (centeredScore D X y P j ω)) i' c) ∂P)))
          (Statlib.HighDim.MatrixAnalysis.opNorm (fun c c' : Fin (F.ncols l) =>
            (∫ ω, (∑ i : Fin (F.nrows l),
              (F.unf l (centeredScore D X y P j ω)) i c
                * (F.unf l (centeredScore D X y P j ω)) i c') ∂P)))
          ≤ (sigmaLR D F.toTensorFrame X y P l) ^ 2 := by
      intro l j hj
      classical
      let g : HetIdx D → ℝ := fun jj => max
        (Statlib.HighDim.MatrixAnalysis.opNorm (fun i i' : Fin (F.nrows l) =>
          (∫ ω, (∑ c : Fin (F.ncols l),
            (F.unf l (centeredScore D X y P jj ω)) i c
              * (F.unf l (centeredScore D X y P jj ω)) i' c) ∂P)))
        (Statlib.HighDim.MatrixAnalysis.opNorm (fun c c' : Fin (F.ncols l) =>
          (∫ ω, (∑ i : Fin (F.nrows l),
            (F.unf l (centeredScore D X y P jj ω)) i c
              * (F.unf l (centeredScore D X y P jj ω)) i c') ∂P)))
      show g j ≤ (sigmaLR D F.toTensorFrame X y P l) ^ 2
      have hterm_nn : (0 : ℝ) ≤ g j := by
        have h1 : (0 : ℝ) ≤ Statlib.HighDim.MatrixAnalysis.opNorm
            (fun i i' : Fin (F.nrows l) => (∫ ω, (∑ c : Fin (F.ncols l),
              (F.unf l (centeredScore D X y P j ω)) i c
                * (F.unf l (centeredScore D X y P j ω)) i' c) ∂P)) :=
          Statlib.HighDim.MatrixAnalysis.opNorm_nonneg _
        exact le_trans h1 (le_max_left _ _)
      have hinner : g j ≤ ⨆ (_ : j ∈ Jidx D), g j :=
        le_ciSup (f := fun (_ : j ∈ Jidx D) => g j) (Set.finite_range _ |>.bddAbove) hj
      have houter : (⨆ (_ : j ∈ Jidx D), g j) ≤ ⨆ jj, ⨆ (_ : jj ∈ Jidx D), g jj :=
        le_ciSup (f := fun jj => ⨆ (_ : jj ∈ Jidx D), g jj) (Set.finite_range _ |>.bddAbove) j
      have hsup : g j ≤ ⨆ jj ∈ Jidx D, g jj := le_trans hinner houter
      have hnn : (0 : ℝ) ≤ ⨆ jj ∈ Jidx D, g jj := le_trans hterm_nn hsup
      rw [show sigmaLR D F.toTensorFrame X y P l
            = Real.sqrt (⨆ jj ∈ Jidx D, g jj) from rfl, Real.sq_sqrt hnn]
      exact hsup
    set KLRl' : Fin k → ℝ := fun l => if l ∈ I_LR then KLRl l else 0 with hKLRl'_def
    have hKLRl'_eq : ∀ l ∈ I_LR, KLRl' l = KLRl l := by
      intro l hl
      rw [hKLRl'_def]
      exact if_pos hl
    have hKLR' : ∀ l ∈ I_LR, 0 ≤ KLRl' l ∧ ∀ j ∈ Jidx D,
        psiOne (fun ω => Statlib.HighDim.MatrixAnalysis.opNorm
          (F.unf l (centeredScore D X y P j ω))) P ≤ ENNReal.ofReal (KLRl' l) := by
      intro l hl
      rw [hKLRl'_eq l hl]
      exact hKLR l hl
    have htail' : ∀ l : Fin k, 0 < sigmaLR D F.toTensorFrame X y P l → 0 < KLRl' l →
        ∀ u : ℝ, 1 ≤ u →
        P {ω | Co * (sigmaLR D F.toTensorFrame X y P l * Real.sqrt (u / mEff D)
                  + KLRl' l * (1 + logPlus (C1o * KLRl' l / sigmaLR D F.toTensorFrame X y P l))
                      * aMax D * u)
                < Statlib.HighDim.MatrixAnalysis.opNorm
                    (fun (a : Fin (F.nrows l)) (b : Fin (F.ncols l)) =>
                      ∑ j ∈ Jidx D, afun D j * (F.unf l (centeredScore D X y P j ω)) a b)}
          ≤ ENNReal.ofReal ((↑(F.nrows l) + ↑(F.ncols l)) * Real.exp (-u)) := by
      intro l hσl hKl u hu
      have hl : l ∈ I_LR := by
        by_contra h
        have h0 : KLRl' l = 0 := by
          rw [hKLRl'_def]
          simp only [if_neg h]
        rw [h0] at hKl
        exact lt_irrefl 0 hKl
      rw [hKLRl'_eq l hl] at hKl ⊢
      exact statopia_math_node_1727062961_87744279 D F hk hnrow X y hX hy hYX hU2 hindep hJ
        hafun_nn hafun_sum KLRl C1o Co hC1o hCo
        (fun d1 d2 m h1 h2 h3 c K sg hK hsg Z hmeas hind hInt hMem hZmean hpsi hGramT hGramT'
            hvar hdeg u' hu' =>
          hmat6 d1 d2 m h1 h2 h3 P c K sg hK hsg Z hmeas hind hInt hMem hZmean hpsi hGramT
            hGramT' hvar hdeg u' hu')
        hsigma l (fun j hj => hKLRpsi l hl j hj) hσl hKl u hu
    have homega_eq : omegaLR D F.toTensorFrame X y P I_LR KLRl' (M * Co) C1o t
        = omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t := by
      unfold omegaLR
      congr 1
      refine iSup_congr (fun l => iSup_congr (fun hl => ?_))
      rw [hKLRl'_eq l hl]
    have hrad' : ∀ l ∈ I_LR,
        0 ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl' (M * Co) C1o t
        ∧ (0 < sigmaLR D F.toTensorFrame X y P l →
            2 * Co * (sigmaLR D F.toTensorFrame X y P l
                  * Real.sqrt (uLR F.toTensorFrame (I_LR.card : ℝ) l t / mEff D)
                + KLRl' l * (1 + logPlus (C1o * KLRl' l / sigmaLR D F.toTensorFrame X y P l))
                    * aMax D * uLR F.toTensorFrame (I_LR.card : ℝ) l t)
              ≤ omegaLR D F.toTensorFrame X y P I_LR KLRl' (M * Co) C1o t) := by
      intro l hl
      obtain ⟨h1, h2⟩ := hradLR l hl
      refine ⟨?_, ?_⟩
      · rw [homega_eq]
        exact h1
      · rw [homega_eq]
        intro hσ
        rw [hKLRl'_eq l hl]
        exact h2 hσ
    have hnode := statopia_math_node_2373756807_558f96f4 D F hk hnrow X y I_LR KLRl'
      C1o Co C1o (M * Co) hC1o hCo hC1o (mul_pos (lt_of_lt_of_le zero_lt_one hM1) hCo) rfl
      t ht hJ hafun_nn hafun_sum hindep hcenter hL2 hOp2 hGramRow hGramCol hsigma_nn hsigma
      hKLR' hid hunf hWLR hrad' htail' hne
    rw [homega_eq] at hnode
    exact hnode
  have hSPt : I_SP.Nonempty →
      P {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) >
            omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t}
        ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro hne
    obtain ⟨hrowA, hrowInd, hrowC, hdegenR, hpaperR⟩ :=
      statopia_math_node_2368642167_6f13b3ae D F hk hnrow X y I_SP KSPp t ht C1o Co hC1o hCo
        hJ hafun_nn hafun_sum hX hy hYX hU2 hindep hKSP
        (fun m hm H _i1 _i2 _i3 _i4 _i5 c K sg hK hsg Z hmeas hind hInt hMem hInt2 hvar hmean hpsi
            hdeg u hu =>
          hhil m (Nat.lt_of_lt_of_le Nat.zero_lt_one hm) (H := H) (Ω := Ω) P c K sg hK hsg
            Z hmeas hind hInt hMem hInt2 hmean hpsi hvar hdeg u hu)
    exact statopia_math_node_4252681239_ce9a15ac D F hk hnrow X y hJ hafun_nn hafun_sum
      I_LR I_SP KLRl KSPp t ht Co C1o C1o (M * Co) C1o Co hCo hC1o hC1o
      (mul_pos (lt_of_lt_of_le zero_lt_one hM1) hCo) hC1o hCo rfl
      (sigmaSP D F.toTensorFrame X y P) (fun p => Real.sqrt_nonneg _)
      (fun j hj p r => (hrowA j hj p r).1)
      (fun j hj p r => (hrowA j hj p r).2.1)
      (fun j hj p r => (hrowA j hj p r).2.2.1)
      (fun j hj p r => (hrowA j hj p r).2.2.2)
      hrowInd
      (fun j hj p r => (hrowC j hj p r).1)
      (fun j hj p r => (hrowC j hj p r).2)
      hKSPnn hKSPpsi hdegenR
      (by
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hpaperR)
      (fun p hp => (hradSP p hp).2) (fun p hp => (hradSP p hp).1)
      (fun p hp hσ => (hradSP p hp).2 hσ)
      hid hunf hWSP hne
  have hFt : (0 ≤ KF ∧ ∀ j ∈ Jidx D,
        psiOne (fun ω => ‖centeredScore D X y P j ω‖) P ≤ ENNReal.ofReal KF) →
      P {ω | ‖Zscore D X y P ω‖ > omegaF D F.toTensorFrame X y P KF (M * Co) C1o t}
        ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
    intro hKFenv
    have hvarF : ∀ j ∈ Jidx D, (∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P)
        ≤ (sigmaF D F.toTensorFrame X y P) ^ 2 := by
      intro j hj
      have hterm_nn : (0 : ℝ) ≤ ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P :=
        integral_nonneg (fun ω => by positivity)
      classical
      have hinner : (∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P)
          ≤ ⨆ (_ : j ∈ Jidx D), ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P :=
        le_ciSup (f := fun (_ : j ∈ Jidx D) =>
          ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P) (Set.finite_range _ |>.bddAbove) hj
      have houter : (⨆ (_ : j ∈ Jidx D), ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P)
          ≤ ⨆ j, ⨆ (_ : j ∈ Jidx D), ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P :=
        le_ciSup (f := fun j => ⨆ (_ : j ∈ Jidx D),
          ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P) (Set.finite_range _ |>.bddAbove) j
      have hsup : (∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P)
          ≤ ⨆ j ∈ Jidx D, ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P := le_trans hinner houter
      have hnn : (0 : ℝ) ≤ ⨆ j ∈ Jidx D, ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P :=
        le_trans hterm_nn hsup
      rw [show sigmaF D F.toTensorFrame X y P
            = Real.sqrt (⨆ j ∈ Jidx D, ∫ ω, ‖centeredScore D X y P j ω‖ ^ 2 ∂P) from rfl,
          Real.sq_sqrt hnn]
      exact hsup
    exact statopia_math_node_3686617235_26e3f5ac D F hk hnrow X y I_LR I_SP KLRl KSPp KF t ht
      C1o Co C1o (M * Co) hC1o hCo hC1o
      (mul_pos (lt_of_lt_of_le zero_lt_one hM1) hCo) rfl
      (sigmaF D F.toTensorFrame X y P) hsigmaF_nn hJ hafun_nn hafun_sum hmean hU2 hindep
      hvarF (hradF hKFenv.1).1 (hradF hKFenv.1).2 hid
        (by
          intro hσ
          classical
          set m : ℕ := Fintype.card {j : HetIdx D // j ∈ Jidx D} with hm_def
          set e : {j : HetIdx D // j ∈ Jidx D} ≃ Fin m :=
            Fintype.equivFin {j : HetIdx D // j ∈ Jidx D} with he_def
          have hm : 0 < m := by
            obtain ⟨j0, hj0⟩ := hJ
            rw [hm_def]
            exact Fintype.card_pos_iff.mpr ⟨⟨j0, hj0⟩⟩
          set c : Fin m → ℝ := fun i => afun D (e.symm i).1 with hc_def
          set Z : Fin m → Ω → E := fun i ω => centeredScore D X y P (e.symm i).1 ω with hZ_def
          have hsumZ : ∀ ω : Ω, (∑ i : Fin m, c i • Z i ω)
              = ∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω := by
            intro ω
            have hbridge : (∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω)
                = ∑ x : {j : HetIdx D // j ∈ Jidx D},
                    (fun j : HetIdx D => (afun D j) • centeredScore D X y P j ω) x := by
              rw [Finset.univ_eq_attach (Jidx D)]
              exact Eq.symm (Finset.sum_attach (s := Jidx D)
                (f := fun j : HetIdx D => (afun D j) • centeredScore D X y P j ω))
            rw [hbridge]
            exact Fintype.sum_equiv e.symm (fun i : Fin m => c i • Z i ω)
              (fun x : {j : HetIdx D // j ∈ Jidx D} =>
                (fun j : HetIdx D => (afun D j) • centeredScore D X y P j ω) x)
              (fun i => rfl)
          have hsumSq : (∑ i : Fin m, (c i) ^ 2) = ∑ j ∈ Jidx D, (afun D j) ^ 2 := by
            have hbridge : (∑ j ∈ Jidx D, (afun D j) ^ 2)
                = ∑ x : {j : HetIdx D // j ∈ Jidx D},
                    (fun j : HetIdx D => (afun D j) ^ 2) x := by
              rw [Finset.univ_eq_attach (Jidx D)]
              exact Eq.symm (Finset.sum_attach (s := Jidx D)
                (f := fun j : HetIdx D => (afun D j) ^ 2))
            rw [hbridge]
            exact Fintype.sum_equiv e.symm (fun i : Fin m => (c i) ^ 2)
              (fun x : {j : HetIdx D // j ∈ Jidx D} => (fun j : HetIdx D => (afun D j) ^ 2) x)
              (fun i => rfl)
          have hZmean : ∀ i : Fin m, ∫ ω, Z i ω ∂P = 0 :=
            fun i => hmean (e.symm i).1 (e.symm i).2
          have hZvar : ∀ i : Fin m, ∫ ω, ‖Z i ω‖ ^ 2 ∂P ≤
              (sigmaF D F.toTensorFrame X y P) ^ 2 :=
            fun i => hvarF (e.symm i).1 (e.symm i).2
          have hZmemLp : ∀ i : Fin m, MemLp (Z i) 2 P :=
            fun i => hU2 (e.symm i).1 (e.symm i).2
          have hZpsi : ∀ i : Fin m,
              PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobPsi1Norm
                (fun ω => ‖Z i ω‖) P ≤ ENNReal.ofReal KF := by
            intro i
            rw [← hpsi_bridge]
            exact hKFenv.2 (e.symm i).1 (e.symm i).2
          have hZint : ∀ i : Fin m, Integrable (Z i) P := by
            intro i
            show Integrable (fun ω => y (e.symm i).1 ω • X (e.symm i).1 ω -
              ∫ ω', y (e.symm i).1 ω' • X (e.symm i).1 ω' ∂P) P
            exact (hYX (e.symm i).1 (e.symm i).2).sub (integrable_const _)
          have hZint2 : ∀ i : Fin m, Integrable (fun ω => ‖Z i ω‖ ^ 2) P := by
            intro i
            have h := (hZmemLp i).integrable_norm_rpow (by norm_num) (by norm_num)
            simpa using h
          have hwL2 :
              PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c
                = Real.sqrt (∑ i : Fin m, (c i) ^ 2) := rfl
          have hwLinf :
              PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c
                = ⨆ i : Fin m, |c i| := rfl
          have haMax_ge : ∀ j ∈ Jidx D, afun D j ≤ aMax D := by
            intro j hj
            have h1 : afun D j ≤ ⨆ (_ : j ∈ Jidx D), afun D j :=
              le_ciSup (f := fun (_ : j ∈ Jidx D) => afun D j)
                (Set.finite_range _ |>.bddAbove) hj
            have h2 : (⨆ (_ : j ∈ Jidx D), afun D j) ≤ aMax D := by
              unfold aMax
              exact le_ciSup (f := fun j => ⨆ (_ : j ∈ Jidx D), afun D j)
                (Set.finite_range _ |>.bddAbove) j
            exact le_trans h1 h2
          have hLinf_le : (⨆ i : Fin m, |c i|) ≤ aMax D := by
            haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
            refine ciSup_le (fun i => ?_)
            rw [abs_of_nonneg (hafun_nn (e.symm i).1 (e.symm i).2)]
            exact haMax_ge _ (e.symm i).2
          have hS_eq : (∑ i : Fin m, (c i) ^ 2) = (mEff D)⁻¹ := by
            rw [show mEff D = (∑ j ∈ Jidx D, (afun D j) ^ 2)⁻¹ from rfl, inv_inv]
            exact hsumSq
          have hSqrt : Real.sqrt (∑ i : Fin m, (c i) ^ 2) * Real.sqrt t
              = Real.sqrt (t / mEff D) := by
            rw [← Real.sqrt_mul (show (0 : ℝ) ≤ ∑ i : Fin m, (c i) ^ 2 by positivity) t]
            congr 1
            rw [hS_eq, div_eq_mul_inv, mul_comm]
          have hZmeas : ∀ i : Fin m, Measurable (Z i) := by
            haveI : FiniteDimensional ℝ E :=
              FiniteDimensional.of_injective ((F.unf ⟨0, hk⟩)).toLinearMap
                (F.unf ⟨0, hk⟩).injective
            intro i
            show Measurable (fun ω => y (e.symm i).1 ω • X (e.symm i).1 ω -
              ∫ ω', y (e.symm i).1 ω' • X (e.symm i).1 ω' ∂P)
            exact ((hy (e.symm i).1).smul (hX (e.symm i).1)).sub measurable_const
          have hZindep : iIndepFun (fun i : Fin m => Z i) P := by
            have hA : ∀ i : Fin m, AEMeasurable (Z i) P := fun i => (hZmeas i).aemeasurable
            have hB : ∀ j : {j : HetIdx D // j ∈ Jidx D},
                AEMeasurable (fun ω => centeredScore D X y P (j : HetIdx D) ω) P := by
              intro j
              simpa [hZ_def] using (hZmeas (e j)).aemeasurable
            set Φ : ({j : HetIdx D // j ∈ Jidx D} → E) → (Fin m → E) :=
              ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin m => E) e) with hΦ_def
            have hcoe : ∀ (v : {j : HetIdx D // j ∈ Jidx D} → E) (i : Fin m),
                Φ v i = v (e.symm i) := by
              intro v i
              rw [hΦ_def]
              have h := MeasurableEquiv.piCongrLeft_apply_apply (e := e)
                (β := fun _ : Fin m => E) v (e.symm i)
              rwa [Equiv.apply_symm_apply] at h
            have hΦmeas : Measurable Φ := by
              rw [hΦ_def]
              exact (MeasurableEquiv.piCongrLeft (fun _ : Fin m => E) e).measurable
            have hGmeas : Measurable (fun ω (j : {j : HetIdx D // j ∈ Jidx D}) =>
                centeredScore D X y P (j : HetIdx D) ω) := by
              rw [measurable_pi_iff]
              intro j
              simpa [hZ_def] using (hZmeas (e j))
            have hpiG : Measure.map (fun ω (j : {j : HetIdx D // j ∈ Jidx D}) =>
                  centeredScore D X y P (j : HetIdx D) ω) P
                = Measure.pi (fun j : {j : HetIdx D // j ∈ Jidx D} =>
                    Measure.map (fun ω => centeredScore D X y P (j : HetIdx D) ω) P) :=
              (iIndepFun_iff_map_fun_eq_pi_map hB).mp hindep
            have hν : ∀ j : {j : HetIdx D // j ∈ Jidx D},
                Measure.map (Z (e j)) P
                  = Measure.map (fun ω => centeredScore D X y P (j : HetIdx D) ω) P := by
              intro j
              rw [show Z (e j) = (fun ω => centeredScore D X y P (j : HetIdx D) ω) from by
                funext ω
                simp [hZ_def]]
            have hpi : Measure.map Φ
                (Measure.pi (fun j : {j : HetIdx D // j ∈ Jidx D} =>
                  Measure.map (fun ω => centeredScore D X y P (j : HetIdx D) ω) P))
                = Measure.pi (fun i : Fin m => Measure.map (Z i) P) := by
              rw [show (fun j : {j : HetIdx D // j ∈ Jidx D} =>
                    Measure.map (fun ω => centeredScore D X y P (j : HetIdx D) ω) P)
                  = (fun j => Measure.map (Z (e j)) P) from by
                funext j
                exact (hν j).symm]
              rw [hΦ_def]
              exact Measure.pi_map_piCongrLeft (e := e)
                (μ := fun i : Fin m => Measure.map (Z i) P)
            have hcomp : (fun ω (i : Fin m) => Z i ω)
                = Φ ∘ (fun ω (j : {j : HetIdx D // j ∈ Jidx D}) =>
                    centeredScore D X y P (j : HetIdx D) ω) := by
              funext ω i
              show Z i ω = Φ (fun j : {j : HetIdx D // j ∈ Jidx D} =>
                centeredScore D X y P (j : HetIdx D) ω) i
              exact (hcoe (fun j : {j : HetIdx D // j ∈ Jidx D} =>
                centeredScore D X y P (j : HetIdx D) ω) i).symm
            refine (iIndepFun_iff_map_fun_eq_pi_map hA).mpr ?_
            calc Measure.map (fun ω (i : Fin m) => Z i ω) P
                = Measure.map (Φ ∘ (fun ω (j : {j : HetIdx D // j ∈ Jidx D}) =>
                    centeredScore D X y P (j : HetIdx D) ω)) P := by rw [hcomp]
              _ = Measure.map Φ (Measure.map (fun ω (j : {j : HetIdx D // j ∈ Jidx D}) =>
                    centeredScore D X y P (j : HetIdx D) ω) P) := by
                  rw [Measure.map_map hΦmeas hGmeas]
              _ = Measure.map Φ (Measure.pi (fun j : {j : HetIdx D // j ∈ Jidx D} =>
                    Measure.map (fun ω => centeredScore D X y P (j : HetIdx D) ω) P)) := by
                  rw [hpiG]
              _ = Measure.pi (fun i : Fin m => Measure.map (Z i) P) := hpi
          have hZdegen : sigmaF D F.toTensorFrame X y P = 0 →
              ∀ i : Fin m, ∀ᵐ ω ∂P, Z i ω = 0 := by
            intro hσ0 i
            have hzero : (∫ ω, ‖Z i ω‖ ^ 2 ∂P) = 0 := by
              have h1 := hZvar i
              rw [hσ0] at h1
              rw [show (0 : ℝ) ^ 2 = 0 by norm_num] at h1
              exact le_antisymm h1 (integral_nonneg (fun ω => by positivity))
            have haeR : AEMeasurable (fun ω => ‖Z i ω‖ ^ 2) P :=
              (hZint2 i).aestronglyMeasurable.aemeasurable
            have hae : AEMeasurable (fun ω => ENNReal.ofReal (‖Z i ω‖ ^ 2)) P :=
              Measurable.comp_aemeasurable (f := fun ω => ‖Z i ω‖ ^ 2) (g := ENNReal.ofReal)
                ENNReal.measurable_ofReal haeR
            have hlin : (∫⁻ ω, ENNReal.ofReal (‖Z i ω‖ ^ 2) ∂P) = 0 := by
              rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hZint2 i)
                (Filter.Eventually.of_forall (fun ω => by positivity))]
              rw [hzero]
              simp
            have h0 : (fun ω => ENNReal.ofReal (‖Z i ω‖ ^ 2)) =ᵐ[P] 0 :=
              (MeasureTheory.lintegral_eq_zero_iff' hae).mp hlin
            filter_upwards [h0] with ω hω
            have h2 : ‖Z i ω‖ ^ 2 = 0 := by
              have h3 : ‖Z i ω‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hω
              exact le_antisymm h3 (sq_nonneg _)
            have h4 : ‖Z i ω‖ = 0 := by
              by_contra h
              have h5 : 0 < ‖Z i ω‖ := lt_of_le_of_ne (norm_nonneg (Z i ω)) (Ne.symm h)
              have h6 : 0 < ‖Z i ω‖ ^ 2 := pow_pos h5 2
              linarith
            exact norm_eq_zero.mp h4
          have hKFpos : 0 < KF :=
            statopia_math_node_212248587_a6a84b86 D F X y KF
              (fun j hj => (hU2 j hj).aestronglyMeasurable.norm)
              hKFenv.1 hKFenv.2 hσ
          have hpaper := hhil6 m hm P c KF (sigmaF D F.toTensorFrame X y P) hKFpos
            hsigmaF_nn Z hZmeas hZindep hZint hZmemLp hZint2 hZmean hZpsi hZvar hZdegen t ht
          have hEll :
              PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll
                C1o KF (sigmaF D F.toTensorFrame X y P)
                = 1 + logPlus (C1o * KF / sigmaF D F.toTensorFrame X y P) := by
            unfold PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll
            rw [if_neg (ne_of_gt hσ)]
            rw [← hlogplus_bridge]
          have hterm1 : (sigmaF D F.toTensorFrame X y P
                * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c)
                * Real.sqrt t
              = sigmaF D F.toTensorFrame X y P * Real.sqrt (t / mEff D) := by
            rw [hwL2, mul_assoc, hSqrt]
          have hterm2 : ((KF
                * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll
                    C1o KF (sigmaF D F.toTensorFrame X y P))
                * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c)
                * t
              ≤ KF * (1 + logPlus (C1o * KF / sigmaF D F.toTensorFrame X y P)) * aMax D * t := by
            rw [hEll, hwLinf]
            have h0 : (0 : ℝ) ≤ 1 + logPlus (C1o * KF / sigmaF D F.toTensorFrame X y P) := by
              have h0' : (0 : ℝ) ≤ logPlus (C1o * KF / sigmaF D F.toTensorFrame X y P) := by
                unfold logPlus
                exact le_max_right _ _
              linarith
            have hk : (0 : ℝ) ≤ KF * (1 + logPlus (C1o * KF / sigmaF D F.toTensorFrame X y P)) :=
              mul_nonneg hKFenv.1 h0
            have ht0 : (0 : ℝ) ≤ t := by linarith
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLinf_le hk) ht0
          have hthr : Co * ((sigmaF D F.toTensorFrame X y P
                * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffL2 c)
                  * Real.sqrt t
                + ((KF * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobEll
                      C1o KF (sigmaF D F.toTensorFrame X y P))
                  * PaperProofTasks.job_paper_4c6ff5aa99574cfb8a4a99693cfbc6c8.Statlib.Imported.wobCoeffLinf c) * t)
              ≤ Co * (sigmaF D F.toTensorFrame X y P * Real.sqrt (t / mEff D)
                  + KF * (1 + logPlus (C1o * KF / sigmaF D F.toTensorFrame X y P)) * aMax D * t) :=
            mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hterm1) hterm2) (le_of_lt hCo)
          refine le_trans (measure_mono ?_) hpaper
          intro ω hω
          simp only [Set.mem_setOf_eq] at hω ⊢
          rw [hsumZ ω]
          exact lt_of_le_of_lt hthr hω) hKFenv
  refine ⟨hLRt, hSPt, hFt, ?_, ?_, ?_⟩
  · intro hKFenv hneLR hneSP
    have hA : P ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
          omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} : Set Ω)ᶜ
        ≤ ENNReal.ofReal (1 / 2 * Real.exp (-t)) := by
      rw [show ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
            omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} : Set Ω)ᶜ
          = {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) >
              omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} from by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]]
      exact hLRt hneLR
    have hB : P ({ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
          omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω)ᶜ
        ≤ ENNReal.ofReal (Real.exp (-t)) := by
      rw [show ({ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
            omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω)ᶜ
          = {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) >
              omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} from by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]]
      exact hSPt hneSP
    have hC : P ({ω | ‖Zscore D X y P ω‖ ≤
          omegaF D F.toTensorFrame X y P KF (M * Co) C1o t} : Set Ω)ᶜ
        ≤ ENNReal.ofReal (2 * Real.exp (-t)) := by
      rw [show ({ω | ‖Zscore D X y P ω‖ ≤
            omegaF D F.toTensorFrame X y P KF (M * Co) C1o t} : Set Ω)ᶜ
          = {ω | ‖Zscore D X y P ω‖ >
              omegaF D F.toTensorFrame X y P KF (M * Co) C1o t} from by
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]]
      exact hFt hKFenv
    have hset : ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
            omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t ∧
          WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
              omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t ∧
            ‖Zscore D X y P ω‖ ≤ omegaF D F.toTensorFrame X y P KF (M * Co) C1o t} : Set Ω)
        = ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
              omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} : Set Ω) ∩
            ({ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
              omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω) ∩
              ({ω | ‖Zscore D X y P ω‖ ≤
                omegaF D F.toTensorFrame X y P KF (M * Co) C1o t} : Set Ω) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    have hr : (0 : ℝ) ≤ 7 / 2 * Real.exp (-t) := by positivity
    refine hcompl_bound _ _ hr ?_
    rw [hset]
    refine le_trans (hcomp3 _ _ _) ?_
    refine le_trans (add_le_add (add_le_add hA hB) hC) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro hcard
    have hr : (0 : ℝ) ≤ 2 * Real.exp (-t) := by positivity
    refine hcompl_bound _ _ hr ?_
    have hset : ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
            omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t ∧
          WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
            omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω)
        = ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
              omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} : Set Ω) ∩
            ({ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
              omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω) := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
    have hA : P ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
          omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} : Set Ω)ᶜ
        ≤ ENNReal.ofReal (1 / 2 * Real.exp (-t)) := by
      by_cases hne : I_LR.Nonempty
      · rw [show ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
              omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} : Set Ω)ᶜ
            = {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) >
                omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} from by
          ext ω
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]]
        exact hLRt hne
      · have hz : I_LR = ∅ := by
          by_contra h
          exact hne (Finset.nonempty_iff_ne_empty.mpr h)
        have huniv : ({ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤
            omegaLR D F.toTensorFrame X y P I_LR KLRl (M * Co) C1o t} : Set Ω)
            = Set.univ := by
          rw [hz]
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          rw [hWLRe, hempty.1]
        rw [huniv]
        have hc : (Set.univ : Set Ω)ᶜ = ∅ := by
          ext ω
          simp
        rw [hc, measure_empty]
        exact zero_le _
    have hB : P ({ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
          omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω)ᶜ
        ≤ ENNReal.ofReal (Real.exp (-t)) := by
      by_cases hne : I_SP.Nonempty
      · rw [show ({ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
              omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω)ᶜ
            = {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) >
                omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} from by
          ext ω
          simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]]
        exact hSPt hne
      · have hz : I_SP = ∅ := by
          by_contra h
          exact hne (Finset.nonempty_iff_ne_empty.mpr h)
        have huniv : ({ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤
            omegaSP D F.toTensorFrame X y P I_SP KSPp (M * Co) C1o t} : Set Ω)
            = Set.univ := by
          rw [hz]
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
          rw [hWSRe, hempty.2]
        rw [huniv]
        have hc : (Set.univ : Set Ω)ᶜ = ∅ := by
          ext ω
          simp
        rw [hc, measure_empty]
        exact zero_le _
    rw [hset]
    refine le_trans (hcomp2 _ _) ?_
    refine le_trans (add_le_add hA hB) ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-t)])
  · intro hcard hKFenv
    have hr : (0 : ℝ) ≤ 2 * Real.exp (-t) := by positivity
    refine hcompl_bound _ _ hr ?_
    rw [show ({ω | ‖Zscore D X y P ω‖ ≤
          omegaF D F.toTensorFrame X y P KF (M * Co) C1o t} : Set Ω)ᶜ
        = {ω | ‖Zscore D X y P ω‖ >
            omegaF D F.toTensorFrame X y P KF (M * Co) C1o t} from by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]]
    exact hFt hKFenv
  /- @proof-region region.root.09a9e2f0667d end -/

end Statlib.Imported

