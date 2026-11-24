import Statlib.HighDim.MatrixAnalysis.NuclearNormProperties
import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_1215582164_4fd9845a_166f2d41
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_4112307054_afd53032_7c6e5def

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
theorem statopia_math_node_1489401021_bd1f5bde : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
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
    (ha_nn : ∀ j ∈ Jidx D, 0 ≤ afun D j)
    (ha_sum : ∑ j ∈ Jidx D, afun D j = 1)
    (kappa : Fin k → ℝ) (hkappa_nn : ∀ l : Fin k, 0 ≤ kappa l)
    (hkappa : ∀ (l : Fin k) (v : E),
      Statlib.HighDim.MatrixAnalysis.opNorm (F.unf l v) ≤ kappa l * ‖v‖),
    
    (Jidx D).Nonempty ∧
    (∀ j ∈ Jidx D, 0 ≤ afun D j) ∧
    (0 < (∑ j ∈ Jidx D, (afun D j) ^ 2)⁻¹) ∧
    ((∑ j ∈ Jidx D, (afun D j) ^ 2)⁻¹ * (∑ j ∈ Jidx D, (afun D j) ^ 2) = 1) ∧
    (0 ≤ sSup ((fun j => afun D j) '' ((Jidx D : Finset (HetIdx D)) : Set (HetIdx D)))) ∧
    (Real.sqrt (∑ j ∈ Jidx D, (afun D j) ^ 2)
      = ((∑ j ∈ Jidx D, (afun D j) ^ 2)⁻¹) ^ (-(1 / 2) : ℝ)) ∧
    (sSup ((fun j => |afun D j|) '' ((Jidx D : Finset (HetIdx D)) : Set (HetIdx D)))
      = sSup ((fun j => afun D j) '' ((Jidx D : Finset (HetIdx D)) : Set (HetIdx D)))) ∧
    
    (∀ j ∈ Jidx D, ∫ ω, centeredScore D X y P j ω ∂P = 0) ∧
    (iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
      centeredScore D X y P (j : HetIdx D)) P) ∧
    (∀ j ∈ Jidx D, Integrable (fun ω => ‖centeredScore D X y P j ω‖ ^ 2) P) ∧
    
    (∀ (j : HetIdx D), j ∈ Jidx D → ∀ l : Fin k,
      Measurable (fun ω (r : Fin (F.nrows l)) (c : Fin (F.ncols l)) =>
        F.unf l (centeredScore D X y P j ω) r c) ∧
      Integrable (fun ω => (Statlib.HighDim.MatrixAnalysis.opNorm
        (F.unf l (centeredScore D X y P j ω))) ^ 2) P ∧
      ((∫ ω, (Statlib.HighDim.MatrixAnalysis.opNorm
            (F.unf l (centeredScore D X y P j ω))) ^ 2 ∂P)
        ≤ kappa l ^ 2 * (∫ ω, (‖centeredScore D X y P j ω‖ ^ 2) ∂P)) ∧
      (∀ r : Fin (F.nrows l),
        Measurable (fun ω (c : Fin (F.ncols l)) =>
          F.unf l (centeredScore D X y P j ω) r c) ∧
        Integrable (fun ω => ∑ c : Fin (F.ncols l),
          (F.unf l (centeredScore D X y P j ω) r c) ^ 2) P ∧
        ((∫ ω, (∑ c : Fin (F.ncols l),
              (F.unf l (centeredScore D X y P j ω) r c) ^ 2) ∂P)
          ≤ kappa l ^ 2 * (∫ ω, (‖centeredScore D X y P j ω‖ ^ 2) ∂P)))) ∧
    
    (∀ (I_LR I_SP : Finset (Fin k)),
      Measurable (fun ω => WLR F.toTensorFrame I_LR (Zscore D X y P ω)) ∧
      Measurable (fun ω => WSP F.toTensorFrame I_SP (Zscore D X y P ω)) ∧
      (∀ t1 : ℝ, MeasurableSet {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) > t1}) ∧
      (∀ t1 : ℝ, MeasurableSet {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤ t1}) ∧
      (∀ t2 : ℝ, MeasurableSet {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) > t2}) ∧
      (∀ t2 : ℝ, MeasurableSet {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤ t2}) ∧
      (∀ (L : List (Set Ω)) (t1 t2 : ℝ),
        (∀ s ∈ L,
            s = {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) > t1} ∨
            s = {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤ t1} ∨
            s = {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) > t2} ∨
            s = {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤ t2}) →
        MeasurableSet {ω | ∀ s ∈ L, ω ∈ s})) ∧
    
    AEMeasurable (fun ω => ‖Zscore D X y P ω‖) P ∧
    (∃ g : Ω → ℝ, Measurable g ∧ ∀ᵐ ω ∂P, ‖Zscore D X y P ω‖ = g ω) ∧
    (∀ t3 : ℝ, ∃ s' : Set Ω, MeasurableSet s' ∧
      (∀ᵐ ω ∂P, (‖Zscore D X y P ω‖ > t3 ↔ ω ∈ s')) ∧
      P {ω | ‖Zscore D X y P ω‖ > t3} = P s') ∧
    (∀ t3 : ℝ, ∃ s' : Set Ω, MeasurableSet s' ∧
      (∀ᵐ ω ∂P, (‖Zscore D X y P ω‖ ≤ t3 ↔ ω ∈ s')) ∧
      P {ω | ‖Zscore D X y P ω‖ ≤ t3} = P s') ∧
    (∀ (L : List (Set Ω)) (I_LR I_SP : Finset (Fin k)) (t1 t2 t3 : ℝ),
      (∀ s ∈ L,
          s = {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) > t1} ∨
          s = {ω | WLR F.toTensorFrame I_LR (Zscore D X y P ω) ≤ t1} ∨
          s = {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) > t2} ∨
          s = {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) ≤ t2} ∨
          s = {ω | ‖Zscore D X y P ω‖ > t3} ∨
          s = {ω | ‖Zscore D X y P ω‖ ≤ t3}) →
      ∃ s' : Set Ω, MeasurableSet s' ∧
        (∀ᵐ ω ∂P, ((∀ s ∈ L, ω ∈ s) ↔ ω ∈ s')) ∧
        P {ω | ∀ s ∈ L, ω ∈ s} = P s') := by
  /- @proof-region region.target-node.session.d1a0eef5d668dff8 begin -/
  intro k d E i1 i2 i3 i4 i5 Ω i6 P i7 D F hk hnrow X y hX hy hYX hU2 hindep ha_nn ha_sum
    kappa hkappa_nn hkappa
  have ha2pos : 0 < ∑ j ∈ Jidx D, (afun D j) ^ 2 := by
    have hex : ∃ j ∈ Jidx D, 0 < afun D j := by
      by_contra hcon
      push_neg at hcon
      have hle : ∑ j ∈ Jidx D, afun D j ≤ 0 := Finset.sum_nonpos fun j hj => hcon j hj
      linarith
    obtain ⟨j0, hj0mem, hj0pos⟩ := hex
    have h1 : (0:ℝ) < (afun D j0) ^ 2 := by positivity
    have h2 : (afun D j0) ^ 2 ≤ ∑ j ∈ Jidx D, (afun D j) ^ 2 :=
      Finset.single_le_sum (fun i (_ : i ∈ Jidx D) => sq_nonneg (afun D i)) hj0mem
    linarith
  have haes_Bhat : AEStronglyMeasurable (Bhat D X y) P := by
    have hterm : ∀ j ∈ Jidx D, AEStronglyMeasurable (fun ω => (afun D j * y j ω) • X j ω) P := by
      intro j hj
      simpa only [smul_smul] using (hYX j hj).aestronglyMeasurable.const_smul' (afun D j)
    refine (Finset.aestronglyMeasurable_sum (Jidx D) hterm).congr ?_
    filter_upwards with ω
    simp only [Bhat, Finset.sum_apply, smul_smul]
  have haes_Z : AEStronglyMeasurable (fun ω => Zscore D X y P ω) P := by
    have hB : AEStronglyMeasurable (fun _ : Ω => BhatBar D X y P) P :=
      (integrable_const (BhatBar D X y P)).aestronglyMeasurable
    have h6 : AEStronglyMeasurable
        (fun ω => (-2 : ℝ) • (Bhat D X y ω - BhatBar D X y P)) P :=
      (haes_Bhat.sub hB).const_smul' (-2 : ℝ)
    simpa only [Zscore, smul_sub, Pi.sub_apply, Pi.smul_apply] using h6
  have hae_Z : AEMeasurable (fun ω => ‖Zscore D X y P ω‖) P :=
    haes_Z.norm.aemeasurable
  have hncol : ∀ l : Fin k, 0 < F.ncols l := by
    intro l
    have hprod : 0 < ∏ r : Fin k, F.nrows r := Finset.prod_pos (fun r _ => hnrow r)
    have h := F.frame_dim l
    have h1 : 0 < F.nrows l * F.ncols l := by rw [h]; exact hprod
    exact Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h1)
  have hae_measure_eq : ∀ {s t : Set Ω}, (∀ᵐ ω ∂P, (ω ∈ s ↔ ω ∈ t)) → P s = P t := by
    intro s t hst
    have hnull : P {ω | ¬(ω ∈ s ↔ ω ∈ t)} = 0 := MeasureTheory.ae_iff.mp hst
    have h₁ : P (s ∩ tᶜ) = 0 :=
      measure_mono_null (fun x hx => by
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff] at hx ⊢
        tauto) hnull
    have h₂ : P (t ∩ sᶜ) = 0 :=
      measure_mono_null (fun x hx => by
        simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_compl_iff] at hx ⊢
        tauto) hnull
    have hle₁ : P s ≤ P t := by
      have hsplit : s = (s ∩ t) ∪ (s ∩ tᶜ) := by
        ext x
        by_cases hx : x ∈ t
        · simp [hx]
        · simp [hx]
      rw [hsplit]
      calc P ((s ∩ t) ∪ (s ∩ tᶜ)) ≤ P (s ∩ t) + P (s ∩ tᶜ) := measure_union_le _ _
        _ = P (s ∩ t) := by rw [h₁, add_zero]
        _ ≤ P t := measure_mono Set.inter_subset_right
    have hle₂ : P t ≤ P s := by
      have hsplit : t = (t ∩ s) ∪ (t ∩ sᶜ) := by
        ext x
        by_cases hx : x ∈ s
        · simp [hx]
        · simp [hx]
      rw [hsplit]
      calc P ((t ∩ s) ∪ (t ∩ sᶜ)) ≤ P (t ∩ s) + P (t ∩ sᶜ) := measure_union_le _ _
        _ = P (t ∩ s) := by rw [h₂, add_zero]
        _ ≤ P s := measure_mono Set.inter_subset_right
    exact le_antisymm hle₁ hle₂
  have hJne : (Jidx D).Nonempty := by
    by_contra hJ
    rw [Finset.not_nonempty_iff_eq_empty] at hJ
    rw [hJ, Finset.sum_empty] at ha_sum
    exact zero_ne_one ha_sum
  obtain ⟨jZ, hjZ⟩ := hJne
  have hentryX : ∀ (l : Fin k) (j : HetIdx D) (r : Fin (F.nrows l)) (c : Fin (F.ncols l)),
      Measurable fun ω => F.unf l (X j ω) r c := by
    intro l j r c
    have h1 := (statopia_math_node_4112307054_afd53032 (F.nrows l) (F.ncols l) (hnrow l)
      (hncol l) (kappa l) (hkappa_nn l) (F.unf l).toLinearMap (hkappa l) (X j) (hX j)
      (fun _ => (1:ℝ)) measurable_const (0 : E) (centeredScore D X y P jZ) (hU2 jZ hjZ)).1
    have h2 := measurable_pi_iff.mp (measurable_pi_iff.mp h1 r) c
    simpa only [one_smul, sub_zero] using h2
  have hentryBhat : ∀ (l : Fin k) (r : Fin (F.nrows l)) (c : Fin (F.ncols l)),
      Measurable fun ω => ∑ j ∈ Jidx D, (afun D j * y j ω) * (F.unf l (X j ω) r c) := by
    intro l r c
    refine Finset.measurable_sum _ (fun j hj => ?_)
    exact ((hy j).const_mul (afun D j)).mul (hentryX l j r c)
  have hentryZ : ∀ (l : Fin k) (r : Fin (F.nrows l)) (c : Fin (F.ncols l)),
      Measurable fun ω => F.unf l (Zscore D X y P ω) r c := by
    intro l r c
    have hb : Measurable fun ω => F.unf l (Bhat D X y ω) r c := by
      have hfun : (fun ω => F.unf l (Bhat D X y ω) r c)
          = fun ω => ∑ j ∈ Jidx D, (afun D j * y j ω) * (F.unf l (X j ω) r c) := by
        funext ω
        simp only [Bhat, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hfun]
      exact hentryBhat l r c
    have hfun : (fun ω => F.unf l (Zscore D X y P ω) r c)
        = fun ω => (-2 : ℝ) *
            ((F.unf l (Bhat D X y ω)) r c - (F.unf l (BhatBar D X y P)) r c) := by
      funext ω
      simp only [Zscore, map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hfun]
    exact measurable_const.mul (hb.sub measurable_const)
  have hmatZ : ∀ l : Fin k, Measurable fun ω => F.unf l (Zscore D X y P ω) := by
    intro l
    exact measurable_pi_iff.mpr (fun r => measurable_pi_iff.mpr (fun c => hentryZ l r c))
  have hrowZ : ∀ (p : Fin k) (i : Fin (F.nrows p)),
      Measurable fun ω => rowL2 ((F.unf p (Zscore D X y P ω)) i) := by
    intro p i
    have hfun : (fun ω => rowL2 ((F.unf p (Zscore D X y P ω)) i))
        = fun ω => Real.sqrt (∑ j, ((F.unf p (Zscore D X y P ω)) i j) ^ 2) := by
      funext ω
      unfold rowL2
      rfl
    rw [hfun]
    exact Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ (fun j _ =>
        (measurable_pi_iff.mp (measurable_pi_iff.mp (hmatZ p) i) j).pow_const 2))
  have hl2Z : ∀ p : Fin k, Measurable fun ω => l2InfNorm (F.unf p (Zscore D X y P ω)) := by
    intro p
    unfold l2InfNorm
    by_cases hm : (Finset.univ : Finset (Fin (F.nrows p))).Nonempty
    · simp only [dif_pos hm]
      refine measurable_of_Iic (fun t => ?_)
      have hset : (fun ω => (Finset.univ : Finset (Fin (F.nrows p))).sup' hm
            (fun i => rowL2 ((F.unf p (Zscore D X y P ω)) i))) ⁻¹' Set.Iic t
          = ⋂ i, (fun ω => rowL2 ((F.unf p (Zscore D X y P ω)) i)) ⁻¹' Set.Iic t := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Finset.sup'_le_iff,
          Finset.mem_univ, true_implies]
      rw [hset]
      exact MeasurableSet.iInter (fun i => hrowZ p i (measurableSet_Iic (a := t)))
    · simp only [dif_neg hm]
      exact measurable_const
  have hopZ : ∀ l : Fin k, Measurable fun ω =>
      Statlib.HighDim.MatrixAnalysis.opNorm (F.toTensorFrame.unf l (Zscore D X y P ω)) :=
    fun l => statopia_math_node_1215582164_4fd9845a
      (fun ω => F.toTensorFrame.unf l (Zscore D X y P ω)) (hmatZ l)
  have hWLRgen : ∀ I : Finset (Fin k),
      Measurable fun ω => WLR F.toTensorFrame I (Zscore D X y P ω) := by
    intro I
    unfold WLR
    by_cases hne : I.Nonempty
    · simp only [dif_pos hne]
      refine measurable_of_Iic (fun t => ?_)
      have hset : (fun ω => I.sup' hne (fun l =>
            Statlib.HighDim.MatrixAnalysis.opNorm (F.toTensorFrame.unf l (Zscore D X y P ω))))
          ⁻¹' Set.Iic t
          = ⋂ l ∈ I, (fun ω =>
            Statlib.HighDim.MatrixAnalysis.opNorm (F.toTensorFrame.unf l (Zscore D X y P ω)))
            ⁻¹' Set.Iic t := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Finset.sup'_le_iff]
      rw [hset]
      exact MeasurableSet.iInter (fun l => MeasurableSet.iInter (fun _ =>
        hopZ l (measurableSet_Iic (a := t))))
    · simp only [dif_neg hne]
      exact measurable_const
  have hWSPgen : ∀ I : Finset (Fin k),
      Measurable fun ω => WSP F.toTensorFrame I (Zscore D X y P ω) := by
    intro I
    unfold WSP
    by_cases hne : I.Nonempty
    · simp only [dif_pos hne]
      refine measurable_of_Iic (fun t => ?_)
      have hset : (fun ω => I.sup' hne (fun p => l2InfNorm (F.unf p (Zscore D X y P ω))))
            ⁻¹' Set.Iic t
          = ⋂ p ∈ I, (fun ω => l2InfNorm (F.unf p (Zscore D X y P ω))) ⁻¹' Set.Iic t := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Finset.sup'_le_iff]
      rw [hset]
      exact MeasurableSet.iInter (fun p => MeasurableSet.iInter (fun _ =>
        hl2Z p (measurableSet_Iic (a := t))))
    · simp only [dif_neg hne]
      exact measurable_const
  have key : ∀ (L : List (Set Ω)), (∀ s ∈ L, MeasurableSet s) →
      MeasurableSet {ω | ∀ s ∈ L, ω ∈ s} := by
    intro L
    induction L with
    | nil =>
        intro _
        simpa using MeasurableSet.univ
    | cons s L ih =>
        intro h
        have hs : MeasurableSet s := h s List.mem_cons_self
        have hL' : ∀ t ∈ L, MeasurableSet t := fun t ht => h t (List.mem_cons_of_mem s ht)
        have hset : {ω | ∀ t ∈ s :: L, ω ∈ t} = s ∩ {ω | ∀ t ∈ L, ω ∈ t} := by
          ext ω
          simp only [Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp, Set.mem_inter_iff]
        rw [hset]
        exact hs.inter (ih hL')
  refine ⟨?_, ha_nn, ?_, ?_, ?_, ?_, ?_, ?_, hindep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hJ
    rw [Finset.not_nonempty_iff_eq_empty] at hJ
    rw [hJ, Finset.sum_empty] at ha_sum
    exact zero_ne_one ha_sum
  · exact inv_pos.mpr ha2pos
  · exact inv_mul_cancel₀ (ne_of_gt ha2pos)
  · exact Real.sSup_nonneg (by rintro _ ⟨j, hj, rfl⟩; exact ha_nn j (by simpa using hj))
  · have hS : (0:ℝ) < ∑ j ∈ Jidx D, (afun D j) ^ 2 := ha2pos
    rw [Real.sqrt_eq_rpow,
      ← Real.rpow_neg_one (x := ∑ j ∈ Jidx D, (afun D j) ^ 2),
      ← Real.rpow_mul (le_of_lt hS) (-1) (-(1/2))]
    norm_num
  · have himg : (fun j => |afun D j|) '' ((Jidx D : Finset (HetIdx D)) : Set (HetIdx D))
        = (fun j => afun D j) '' ((Jidx D : Finset (HetIdx D)) : Set (HetIdx D)) := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, (abs_of_nonneg (ha_nn j (by simpa using hj))).symm⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨j, hj, abs_of_nonneg (ha_nn j (by simpa using hj))⟩
    rw [himg]
  · intro j hj
    have hY := hYX j hj
    have hcs : centeredScore D X y P j
        = fun ω => y j ω • X j ω - ∫ ω', y j ω' • X j ω' ∂P := rfl
    rw [hcs, integral_sub hY (integrable_const _), integral_const]
    simp
  · intro j hj
    exact (hU2 j hj).integrable_norm_pow (by norm_num)
  · intro j hj l
    exact statopia_math_node_4112307054_afd53032 (F.nrows l) (F.ncols l) (hnrow l) (hncol l)
      (kappa l) (hkappa_nn l) (F.unf l).toLinearMap (hkappa l) (X j) (hX j) (y j) (hy j)
      (∫ ω', y j ω' • X j ω' ∂P) (centeredScore D X y P j) (hU2 j hj)
  · intro I_LR I_SP
    refine ⟨hWLRgen I_LR, hWSPgen I_SP, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t1 => hWLRgen I_LR (measurableSet_Ioi (a := t1))
    · exact fun t1 => hWLRgen I_LR (measurableSet_Iic (a := t1))
    · exact fun t2 => hWSPgen I_SP (measurableSet_Ioi (a := t2))
    · exact fun t2 => hWSPgen I_SP (measurableSet_Iic (a := t2))
    · intro L t1 t2 hL
      have hmem : ∀ s ∈ L, MeasurableSet s := by
        intro s hs
        rcases hL s hs with h | h | h | h
        · rw [h]; exact hWLRgen I_LR (measurableSet_Ioi (a := t1))
        · rw [h]; exact hWLRgen I_LR (measurableSet_Iic (a := t1))
        · rw [h]; exact hWSPgen I_SP (measurableSet_Ioi (a := t2))
        · rw [h]; exact hWSPgen I_SP (measurableSet_Iic (a := t2))
      exact key L hmem
  · exact hae_Z
  · exact hae_Z
  · intro t3
    obtain ⟨g, hg, hge⟩ := hae_Z
    refine ⟨{ω | g ω > t3}, hg (measurableSet_Ioi (a := t3)), ?_, ?_⟩
    · filter_upwards [hge] with ω hω
      simp only [Set.mem_setOf_eq, hω]
    · exact hae_measure_eq (by
        filter_upwards [hge] with ω hω
        simp only [Set.mem_setOf_eq, hω])
  · intro t3
    obtain ⟨g, hg, hge⟩ := hae_Z
    refine ⟨{ω | g ω ≤ t3}, hg (measurableSet_Iic (a := t3)), ?_, ?_⟩
    · filter_upwards [hge] with ω hω
      simp only [Set.mem_setOf_eq, hω]
    · exact hae_measure_eq (by
        filter_upwards [hge] with ω hω
        simp only [Set.mem_setOf_eq, hω])
  · intro L I_LR I_SP t1 t2 t3 hL
    obtain ⟨g, hg, hge⟩ := hae_Z
    have hsingle : ∀ s ∈ L, ∃ u : Set Ω, MeasurableSet u ∧ ∀ᵐ ω ∂P, (ω ∈ s ↔ ω ∈ u) := by
      intro s hs
      rcases hL s hs with h | h | h | h | h | h
      · exact ⟨s, by rw [h]; exact hWLRgen I_LR (measurableSet_Ioi (a := t1)),
          by rw [h]; filter_upwards with ω; exact Iff.rfl⟩
      · exact ⟨s, by rw [h]; exact hWLRgen I_LR (measurableSet_Iic (a := t1)),
          by rw [h]; filter_upwards with ω; exact Iff.rfl⟩
      · exact ⟨s, by rw [h]; exact hWSPgen I_SP (measurableSet_Ioi (a := t2)),
          by rw [h]; filter_upwards with ω; exact Iff.rfl⟩
      · exact ⟨s, by rw [h]; exact hWSPgen I_SP (measurableSet_Iic (a := t2)),
          by rw [h]; filter_upwards with ω; exact Iff.rfl⟩
      · refine ⟨{ω | g ω > t3}, hg (measurableSet_Ioi (a := t3)), ?_⟩
        rw [h]
        filter_upwards [hge] with ω hω
        simp only [Set.mem_setOf_eq, hω]
      · refine ⟨{ω | g ω ≤ t3}, hg (measurableSet_Iic (a := t3)), ?_⟩
        rw [h]
        filter_upwards [hge] with ω hω
        simp only [Set.mem_setOf_eq, hω]
    have hmain : ∀ (M : List (Set Ω)),
        (∀ s ∈ M, ∃ u : Set Ω, MeasurableSet u ∧ ∀ᵐ ω ∂P, (ω ∈ s ↔ ω ∈ u)) →
        ∃ s' : Set Ω, MeasurableSet s' ∧
          (∀ᵐ ω ∂P, ((∀ s ∈ M, ω ∈ s) ↔ ω ∈ s')) ∧
          P {ω | ∀ s ∈ M, ω ∈ s} = P s' := by
      intro M
      induction M with
      | nil =>
          intro _
          refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
          · filter_upwards with ω
            simp
          · exact hae_measure_eq (by filter_upwards with ω; simp)
      | cons s M ih =>
          intro h
          obtain ⟨u, hu_meas, hu_ae⟩ := h s List.mem_cons_self
          obtain ⟨v, hv_meas, hv_ae, _⟩ := ih (fun t ht => h t (List.mem_cons_of_mem s ht))
          have hiff : ∀ᵐ ω ∂P, (ω ∈ {ω : Ω | ∀ t ∈ s :: M, ω ∈ t} ↔ ω ∈ u ∩ v) := by
            filter_upwards [hu_ae, hv_ae] with ω h1 h2
            simp only [Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp, Set.mem_inter_iff]
            exact and_congr h1 h2
          exact ⟨u ∩ v, hu_meas.inter hv_meas, hiff, hae_measure_eq hiff⟩
    exact hmain L hsingle
  /- @proof-region region.target-node.session.d1a0eef5d668dff8 end -/

end Statlib.Imported

