import Lean
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Vocabulary
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Base
import ProverJobs.job_475e6dd0_7871_4375_b1af_45e30c2f82af.ExternalNodes.Node_6541b493aae199e08410

namespace PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_475e6dd0_7871_4375_b1af_45e30c2f82af.Statlib.Imported
open MeasureTheory ProbabilityTheory
open Classical

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem interval_gram_and_variance_positivity_fa317d89 : ∀ (p : ℕ) (hp : 1 ≤ p)
    (f : ℝ) (hf : 0 < f)
    (K : ℝ → ℝ)
    (hK_nonneg : ∀ u : ℝ, 0 ≤ K u)
    (hK_cont : ContinuousOn K (Set.Icc (-1 : ℝ) 1))
    (hK_support : closure (Function.support K) = Set.Icc (-1 : ℝ) 1)
    (I : Set ℝ)
    (hI : I = Set.Icc (-1 : ℝ) 1 ∨ I = Set.Icc (-1 : ℝ) 0 ∨ I = Set.Icc (0 : ℝ) 1)
    (A B : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (hA : ∀ i j : Fin (p + 1),
      A i j = f * ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u)
    (hB : ∀ i j : Fin (p + 1),
      B i j = f ^ (3 : ℕ) *
        ∫ u in I, ∫ v in I,
          min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v),
    Matrix.PosDef A ∧ A.det ≠ 0 ∧
      ∃ q : Fin (p + 1) → ℝ,
        A.mulVec q = slopeSelector p ∧
        (∀ q' : Fin (p + 1) → ℝ, A.mulVec q' = slopeSelector p → q' = q) ∧
        q ⬝ᵥ (B.mulVec q) =
          -((f ^ (3 : ℕ) / (2 : ℝ)) *
            ∫ u : ℝ, ∫ v : ℝ,
              |u - v| *
                (if u ∈ I then K u * (∑ j : Fin (p + 1), q j * u ^ (j : ℕ)) else (0 : ℝ)) *
                (if v ∈ I then K v * (∑ j : Fin (p + 1), q j * v ^ (j : ℕ)) else (0 : ℝ))) ∧
        0 < q ⬝ᵥ (B.mulVec q) := by
  /- @proof-region region.target-node.session.bc4953c4263a9e0d begin -/
  intro p hp f hf K hK_nonneg hK_cont hK_support I hI A B hA hB
  have hI_sub : I ⊆ Set.Icc (-1 : ℝ) 1 := by
    rcases hI with rfl | rfl | rfl <;>
      intro u hu
    all_goals simp only [Set.mem_Icc] at hu ⊢; constructor <;> linarith
  have hI_compact : IsCompact I := by
    rcases hI with rfl | rfl | rfl <;> exact isCompact_Icc
  have hI_meas : MeasurableSet I := by
    rcases hI with rfl | rfl | rfl <;> exact measurableSet_Icc
  have hK_I_cont : ContinuousOn K I := hK_cont.mono hI_sub
  have hK_I_int : IntegrableOn K I :=
    ContinuousOn.integrableOn_compact hI_compact hK_I_cont
  have hHerm : A.IsHermitian := by
    change Matrix.conjTranspose A = A
    ext i j
    simp [Matrix.conjTranspose_apply, hA i j, hA j i, add_comm]
  have hP_cont : ∀ c : Fin (p + 1) → ℝ,
      ContinuousOn (fun u : ℝ => ∑ j : Fin (p + 1), c j * u ^ (j : ℕ)) I := by
    intro c
    exact continuousOn_finset_sum _ (fun j _ =>
      continuousOn_const.mul (continuousOn_id.pow _))
  have hP_int : ∀ c : Fin (p + 1) → ℝ,
      IntegrableOn (fun u : ℝ =>
        (∑ j : Fin (p + 1), c j * u ^ (j : ℕ)) ^ 2 * K u) I := by
    intro c
    have hc : ContinuousOn (fun u : ℝ =>
        (∑ j : Fin (p + 1), c j * u ^ (j : ℕ)) ^ 2 * K u) I :=
      (hP_cont c).pow 2 |>.mul hK_I_cont
    exact ContinuousOn.integrableOn_compact hI_compact hc
  have hpos : Matrix.PosDef A := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm ?_
    intro x hx
    have hquad : star x ⬝ᵥ (A.mulVec x) =
        f * ∫ u in I, (∑ j : Fin (p + 1), x j * u ^ (j : ℕ)) ^ 2 * K u := by
      have hpow_int : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ n * K u) I := by
        intro n
        have hc : ContinuousOn (fun u : ℝ => u ^ n * K u) I :=
          (continuousOn_id.pow n).mul hK_I_cont
        exact ContinuousOn.integrableOn_compact hI_compact hc
      let T : Fin (p + 1) → Fin (p + 1) → ℝ → ℝ :=
        fun i j u => x i * x j * (u ^ ((i : ℕ) + (j : ℕ)) * K u)
      have hT_cont : ∀ i j, ContinuousOn (T i j) I := by
        intro i j
        exact continuousOn_const.mul ((continuousOn_id.pow _).mul hK_I_cont)
      have hT_int : ∀ i j, IntegrableOn (T i j) I := by
        intro i j
        exact ContinuousOn.integrableOn_compact hI_compact (hT_cont i j)
      have hTsum_cont : ∀ i, ContinuousOn (fun u => ∑ j : Fin (p + 1), T i j u) I := by
        intro i
        exact continuousOn_finset_sum _ (fun j _ => hT_cont i j)
      have hTsum_int : ∀ i, IntegrableOn (fun u => ∑ j : Fin (p + 1), T i j u) I := by
        intro i
        exact ContinuousOn.integrableOn_compact hI_compact (hTsum_cont i)
      have hpoint : ∀ u : ℝ,
          (∑ j : Fin (p + 1), x j * u ^ (j : ℕ)) ^ 2 * K u =
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j u := by
        intro u
        simp only [T, sq, Finset.sum_mul, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      have houter :
          (∫ u in I, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j u) =
            ∑ i : Fin (p + 1), ∫ u in I, ∑ j : Fin (p + 1), T i j u := by
        exact MeasureTheory.integral_finset_sum Finset.univ
          (fun i _ => hTsum_int i)
      have hinner : ∀ i : Fin (p + 1),
          (∫ u in I, ∑ j : Fin (p + 1), T i j u) =
            ∑ j : Fin (p + 1), ∫ u in I, T i j u := by
        intro i
        exact MeasureTheory.integral_finset_sum Finset.univ
          (fun j _ => hT_int i j)
      have hT_eval : ∀ i j : Fin (p + 1),
          (∫ u in I, T i j u) =
            (x i * x j) * ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u := by
        intro i j
        exact MeasureTheory.integral_const_mul (x i * x j)
          (fun u : ℝ => u ^ ((i : ℕ) + (j : ℕ)) * K u)
      have hleft :
          (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              x i * (f * ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u) * x j) =
            f * ∫ u in I, (∑ j : Fin (p + 1), x j * u ^ (j : ℕ)) ^ 2 * K u := by
        have hfun : (fun u : ℝ =>
            (∑ j : Fin (p + 1), x j * u ^ (j : ℕ)) ^ 2 * K u) =
            fun u => ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j u :=
          funext hpoint
        rw [hfun]
        rw [houter]
        simp_rw [hinner]
        simp_rw [hT_eval]
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp only [star_trivial]
      rw [← hleft]
      simp only [dotProduct, Matrix.mulVec, hA]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hquad]
    apply mul_pos hf
    let P : ℝ → ℝ := fun u => ∑ j : Fin (p + 1), x j * u ^ (j : ℕ)
    let Ppoly : Polynomial ℝ :=
      ∑ j : Fin (p + 1), Polynomial.C (x j) * Polynomial.X ^ (j : ℕ)
    have hPpoly_eval : ∀ u : ℝ, Polynomial.eval u Ppoly = P u := by
      intro u
      simp only [Ppoly, P, Polynomial.eval_finset_sum, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hx_exists : ∃ k : Fin (p + 1), x k ≠ 0 := by
      by_contra h
      push_neg at h
      apply hx
      funext k
      exact h k
    obtain ⟨k, hk⟩ := hx_exists
    have hPpoly_ne : Ppoly ≠ 0 := by
      intro hzero
      have hc : Ppoly.coeff (k : ℕ) = x k := by
        simp [Ppoly]
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          have hval : (k : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          simp [hval]
        · intro hknot
          exact False.elim (hknot (Finset.mem_univ k))
      rw [hzero, Polynomial.coeff_zero] at hc
      exact hk hc.symm
    have hP_global : Continuous P := by
      simpa only [hPpoly_eval] using (Polynomial.continuous Ppoly)
    have hexJ : ∃ a b : ℝ, a < b ∧ Set.Ioo a b ⊆ I := by
      rcases hI with rfl | rfl | rfl
      · refine ⟨(-1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, ?_⟩
        intro u hu
        simp only [Set.mem_Ioo, Set.mem_Icc] at hu ⊢
        constructor <;> linarith
      · refine ⟨(-3 / 4 : ℝ), (-1 / 4 : ℝ), by norm_num, ?_⟩
        intro u hu
        simp only [Set.mem_Ioo, Set.mem_Icc] at hu ⊢
        constructor <;> linarith
      · refine ⟨(1 / 4 : ℝ), (3 / 4 : ℝ), by norm_num, ?_⟩
        intro u hu
        simp only [Set.mem_Ioo, Set.mem_Icc] at hu ⊢
        constructor <;> linarith
    obtain ⟨a, b, hab, hJI⟩ := hexJ
    have hfin : {u : ℝ | Ppoly.IsRoot u}.Finite :=
      Polynomial.finite_setOf_isRoot hPpoly_ne
    obtain ⟨y, hyJ, hy_notroot⟩ :=
      (Set.Ioo_infinite hab).exists_notMem_finite hfin
    have hyP : P y ≠ 0 := by
      intro hzero
      apply hy_notroot
      change Polynomial.eval y Ppoly = 0
      rw [hPpoly_eval y]
      exact hzero
    let U : Set ℝ := Set.Ioo a b ∩ {u : ℝ | P u ≠ 0}
    have hUne : U.Nonempty := ⟨y, hyJ, hyP⟩
    have hP_ne_open : IsOpen {u : ℝ | P u ≠ 0} := by
      exact hP_global.isOpen_preimage ({0} : Set ℝ)ᶜ isOpen_compl_singleton
    have hU_open : IsOpen U := isOpen_Ioo.inter hP_ne_open
    have hy_closure : y ∈ closure (Function.support K) := by
      rw [hK_support]
      exact hI_sub (hJI hyJ)
    have hInterNonempty : (closure (Function.support K) ∩ U).Nonempty :=
      ⟨y, hy_closure, hyJ, hyP⟩
    obtain ⟨z, hz_supp, hzU⟩ :=
      (closure_inter_open_nonempty_iff hU_open).1 hInterNonempty
    have hzI : z ∈ I := hJI hzU.1
    have hzP : P z ≠ 0 := hzU.2
    have hKz_pos : 0 < K z :=
      lt_of_le_of_ne (hK_nonneg z) (Ne.symm hz_supp)
    let F : ℝ → ℝ := fun u => P u ^ 2 * K u
    have hF_nonneg : 0 ≤ F := fun u =>
      mul_nonneg (sq_nonneg (P u)) (hK_nonneg u)
    have hF_cont : ContinuousOn F I :=
      (hP_cont x).pow 2 |>.mul hK_I_cont
    have hF_int : Integrable F (volume.restrict I) := hP_int x
    have hFz_pos : 0 < F z := mul_pos (sq_pos_of_ne_zero hzP) hKz_pos
    have hsup_pos : 0 < (volume.restrict I) (Function.support F) := by
      have hpre : F ⁻¹' Set.Ioi (0 : ℝ) ∈ nhdsWithin z I :=
        (hF_cont z hzI).preimage_mem_nhdsWithin (isOpen_Ioi.mem_nhds hFz_pos)
      rw [mem_nhdsWithin] at hpre
      obtain ⟨O, hO_open, hzO, hOsub⟩ := hpre
      let W : Set ℝ := O ∩ U
      have hW_open : IsOpen W := hO_open.inter hU_open
      have hzW : z ∈ W := ⟨hzO, hzU⟩
      have hW_subsetI : W ⊆ I := fun u hu => hJI hu.2.1
      have hW_support : W ⊆ Function.support F := by
        intro u hu
        have huI : u ∈ I := hW_subsetI hu
        have huF : F u ∈ Set.Ioi (0 : ℝ) := hOsub ⟨hu.1, huI⟩
        exact ne_of_gt huF
      have hW_meas : MeasurableSet W := hW_open.measurableSet
      have hW_restrict : (volume.restrict I) W = volume W := by
        rw [MeasureTheory.Measure.restrict_apply hW_meas]
        rw [Set.inter_eq_left.mpr hW_subsetI]
      have hW_vol_pos : 0 < volume W :=
        IsOpen.measure_pos (volume : Measure ℝ) hW_open ⟨z, hzW⟩
      have hW_res_pos : 0 < (volume.restrict I) W := by
        rw [hW_restrict]
        exact hW_vol_pos
      exact lt_of_lt_of_le hW_res_pos (measure_mono hW_support)
    exact (MeasureTheory.integral_pos_iff_support_of_nonneg hF_nonneg hF_int).2 hsup_pos
  refine ⟨hpos, ?hdet, ?hex⟩
  · exact ne_of_gt (Matrix.PosDef.det_pos hpos)
  · let hdetA : A.det ≠ 0 := ne_of_gt (Matrix.PosDef.det_pos hpos)
    have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdetA
    let q : Fin (p + 1) → ℝ := A⁻¹.mulVec (slopeSelector p)
    have hAq : A.mulVec q = slopeSelector p := by
      simp only [q]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAunit]
      simp
    have huniq : ∀ q' : Fin (p + 1) → ℝ, A.mulVec q' = slopeSelector p → q' = q := by
      intro q' hq'
      haveI : Invertible A := Matrix.invertibleOfIsUnitDet A hAunit
      have hinv := Matrix.inv_mulVec_eq_vec (A := A) (u := slopeSelector p) (v := q') hq'.symm
      simpa only [q] using hinv.symm
    let φ : ℝ → ℝ := fun u => ∑ j : Fin (p + 1), q j * u ^ (j : ℕ)
    let g : ℝ → ℝ := fun u => if u ∈ I then K u * φ u else 0
    have hterm_int : ∀ (i j : Fin (p + 1)), IntegrableOn
        (fun u : ℝ => q j * (u ^ ((i : ℕ) + (j : ℕ)) * K u)) I := by
      intro i j
      have hc : ContinuousOn (fun u : ℝ =>
          q j * (u ^ ((i : ℕ) + (j : ℕ)) * K u)) I :=
        continuousOn_const.mul ((continuousOn_id.pow _).mul hK_I_cont)
      exact ContinuousOn.integrableOn_compact hI_compact hc
    have hcoord : ∀ i : Fin (p + 1),
        f * ∫ u in I, u ^ (i : ℕ) * φ u * K u = slopeSelector p i := by
      intro i
      rw [← congrFun hAq i]
      symm
      calc
        (A.mulVec q) i = ∑ j : Fin (p + 1),
            (f * ∫ u in I, u ^ ((i : ℕ) + (j : ℕ)) * K u) * q j := by
          simp [Matrix.mulVec, dotProduct, hA]
        _ = ∑ j : Fin (p + 1),
            f * ∫ u in I, q j * (u ^ ((i : ℕ) + (j : ℕ)) * K u) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [MeasureTheory.integral_const_mul]
          ring
        _ = f * ∑ j : Fin (p + 1),
            ∫ u in I, q j * (u ^ ((i : ℕ) + (j : ℕ)) * K u) := by
          rw [Finset.mul_sum]
        _ = f * ∫ u in I, ∑ j : Fin (p + 1),
            q j * (u ^ ((i : ℕ) + (j : ℕ)) * K u) := by
          congr 1
          exact (MeasureTheory.integral_finset_sum Finset.univ
            (fun j _ => hterm_int i j)).symm
        _ = f * ∫ u in I, u ^ (i : ℕ) * φ u * K u := by
          congr 1
          have hpt : (fun u : ℝ => ∑ j : Fin (p + 1),
              q j * (u ^ ((i : ℕ) + (j : ℕ)) * K u)) =
              fun u => u ^ (i : ℕ) * φ u * K u := by
            funext u
            simp only [φ]
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro j _
            rw [pow_add]
            ring
          rw [hpt]
    let i0 : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
    let i1 : Fin (p + 1) := ⟨1, Nat.lt_succ_of_le hp⟩
    have hKφ_int : IntegrableOn (fun u : ℝ => K u * φ u) I := by
      have hc : ContinuousOn (fun u : ℝ => K u * φ u) I :=
        hK_I_cont.mul (hP_cont q)
      exact ContinuousOn.integrableOn_compact hI_compact hc
    have hg_eq_ind : g = I.indicator (fun u : ℝ => K u * φ u) := rfl
    have hg_int : Integrable g volume := by
      rw [hg_eq_ind]
      exact hKφ_int.integrable_indicator hI_meas
    have hg_zero : ∫ u : ℝ, g u = 0 := by
      have h0 := hcoord i0
      simp only [i0, Fin.val_mk, pow_zero, one_mul, slopeSelector, if_true] at h0
      have hint : ∫ u in I, K u * φ u = 0 := by
        have h0' : ∫ u in I, K u * φ u = 0 := by
          have hcomm : ∫ u in I, φ u * K u = ∫ u in I, K u * φ u := by
            congr 1
            funext u
            ring
          rw [← hcomm]
          exact (mul_eq_zero.mp h0).resolve_left hf.ne'
        exact h0'
      rw [hg_eq_ind, MeasureTheory.integral_indicator hI_meas]
      exact hint
    have hg_first : ∫ u : ℝ, u * g u = 1 / f := by
      have h1 := hcoord i1
      simp only [i1, Fin.val_mk, pow_one, slopeSelector, if_true] at h1
      have hint : ∫ u in I, u * (K u * φ u) = 1 / f := by
        have heq : (fun u : ℝ => u * (K u * φ u)) =
            fun u => u * φ u * K u := by
          funext u
          ring
        rw [heq, eq_div_iff hf.ne']
        rw [mul_comm]
        exact h1
      have hug_ind : (fun u : ℝ => u * g u) =
          I.indicator (fun u : ℝ => u * (K u * φ u)) := by
        funext u
        by_cases hu : u ∈ I <;> simp [g, Set.indicator, hu]
      rw [hug_ind, MeasureTheory.integral_indicator hI_meas]
      exact hint
    have hI_prod_compact : IsCompact (I ×ˢ I) := hI_compact.prod hI_compact
    let μprod : Measure (ℝ × ℝ) := (volume.restrict I).prod (volume.restrict I)
    let G : Fin (p + 1) → Fin (p + 1) → ℝ × ℝ → ℝ :=
      fun i j z => min z.1 z.2 * z.1 ^ (i : ℕ) * z.2 ^ (j : ℕ) * K z.1 * K z.2
    let T : Fin (p + 1) → Fin (p + 1) → ℝ × ℝ → ℝ :=
      fun i j z => q i * q j * G i j z
    have hK_fst : ContinuousOn (fun z : ℝ × ℝ => K z.1) (I ×ˢ I) :=
      hK_I_cont.comp continuous_fst.continuousOn (fun z hz => hz.1)
    have hK_snd : ContinuousOn (fun z : ℝ × ℝ => K z.2) (I ×ˢ I) :=
      hK_I_cont.comp continuous_snd.continuousOn (fun z hz => hz.2)
    have hG_cont : ∀ i j, ContinuousOn (G i j) (I ×ˢ I) := by
      intro i j
      have hbase : ContinuousOn (fun z : ℝ × ℝ =>
          min z.1 z.2 * z.1 ^ (i : ℕ) * z.2 ^ (j : ℕ)) (I ×ˢ I) :=
        ((((continuous_fst.min continuous_snd).mul
          (continuous_fst.pow (i : ℕ))).mul
          (continuous_snd.pow (j : ℕ))).continuousOn)
      exact (hbase.mul hK_fst).mul hK_snd
    have hμ_eq : μprod = volume.restrict (I ×ˢ I) := by
      change (volume.restrict I).prod (volume.restrict I) =
        volume.restrict (I ×ˢ I)
      rw [MeasureTheory.Measure.prod_restrict,
        ← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    have hG_prod_int : ∀ i j, Integrable (G i j) μprod := by
      intro i j
      have hint : IntegrableOn (G i j) (I ×ˢ I) volume :=
        ContinuousOn.integrableOn_compact hI_prod_compact (hG_cont i j)
      rw [hμ_eq]
      exact hint
    have hG_fubini : ∀ i j,
        (∫ z : ℝ × ℝ, G i j z ∂μprod) =
          ∫ u in I, ∫ v in I, min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v := by
      intro i j
      have h := MeasureTheory.integral_prod (μ := volume.restrict I)
        (ν := volume.restrict I) (f := G i j) (hG_prod_int i j)
      simpa [G, μprod] using h
    have hT_cont : ∀ i j, ContinuousOn (T i j) (I ×ˢ I) := by
      intro i j
      exact continuousOn_const.mul (hG_cont i j)
    have hT_prod_int : ∀ i j, Integrable (T i j) μprod := by
      intro i j
      have hint : IntegrableOn (T i j) (I ×ˢ I) volume :=
        ContinuousOn.integrableOn_compact hI_prod_compact (hT_cont i j)
      rw [hμ_eq]
      exact hint
    have hTsum_cont : ∀ i, ContinuousOn
        (fun z : ℝ × ℝ => ∑ j : Fin (p + 1), T i j z) (I ×ˢ I) := by
      intro i
      exact continuousOn_finset_sum _ (fun j _ => hT_cont i j)
    have hTsum_prod_int : ∀ i, Integrable
        (fun z : ℝ × ℝ => ∑ j : Fin (p + 1), T i j z) μprod := by
      intro i
      have hint : IntegrableOn (fun z : ℝ × ℝ => ∑ j : Fin (p + 1), T i j z)
          (I ×ˢ I) volume :=
        ContinuousOn.integrableOn_compact hI_prod_compact (hTsum_cont i)
      rw [hμ_eq]
      exact hint
    have hTsum_point : ∀ z : ℝ × ℝ,
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j z) =
          min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2) := by
      intro z
      let u := z.1
      let v := z.2
      let C := min u v * K u * K v
      have h1 : (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j z) =
          ∑ i : Fin (p + 1), (q i * u ^ (i : ℕ)) *
            ((∑ j : Fin (p + 1), q j * v ^ (j : ℕ)) * C) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          (∑ j : Fin (p + 1), T i j z) =
              ∑ j : Fin (p + 1),
                (q i * u ^ (i : ℕ)) * ((q j * v ^ (j : ℕ)) * C) := by
            apply Finset.sum_congr rfl
            intro j _
            simp only [T, G, C, u, v]
            ring
          _ = (q i * u ^ (i : ℕ)) *
              ((∑ j : Fin (p + 1), q j * v ^ (j : ℕ)) * C) := by
            rw [Finset.sum_mul, Finset.mul_sum]
      calc
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j z) =
            (∑ i : Fin (p + 1), q i * u ^ (i : ℕ)) *
              ((∑ j : Fin (p + 1), q j * v ^ (j : ℕ)) * C) := by
          rw [h1, ← Finset.sum_mul]
        _ = min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2) := by
          simp only [φ, u, v, C]
          ring
    have hφ_fst : ContinuousOn (fun z : ℝ × ℝ => φ z.1) (I ×ˢ I) :=
      (hP_cont q).comp continuous_fst.continuousOn (fun z hz => hz.1)
    have hφ_snd : ContinuousOn (fun z : ℝ × ℝ => φ z.2) (I ×ˢ I) :=
      (hP_cont q).comp continuous_snd.continuousOn (fun z hz => hz.2)
    have hmin_cont : ContinuousOn (fun z : ℝ × ℝ => min z.1 z.2) (I ×ˢ I) :=
      (continuous_fst.min continuous_snd).continuousOn
    have hH_cont : ContinuousOn (fun z : ℝ × ℝ =>
        min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2)) (I ×ˢ I) := by
      have h1 : ContinuousOn (fun z : ℝ × ℝ => K z.1 * φ z.1) (I ×ˢ I) :=
        hK_fst.mul hφ_fst
      have h2 : ContinuousOn (fun z : ℝ × ℝ => K z.2 * φ z.2) (I ×ˢ I) :=
        hK_snd.mul hφ_snd
      exact (hmin_cont.mul h1).mul h2
    have hH_prod_int : Integrable (fun z : ℝ × ℝ =>
        min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2)) μprod := by
      have hint : IntegrableOn (fun z : ℝ × ℝ =>
          min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2)) (I ×ˢ I) volume :=
        ContinuousOn.integrableOn_compact hI_prod_compact hH_cont
      rw [hμ_eq]
      exact hint
    have hH_fubini :
        (∫ z : ℝ × ℝ,
          min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2) ∂μprod) =
        ∫ u in I, ∫ v in I, min u v * (K u * φ u) * (K v * φ v) := by
      have h := MeasureTheory.integral_prod (μ := volume.restrict I)
        (ν := volume.restrict I)
        (f := fun z : ℝ × ℝ =>
          min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2)) hH_prod_int
      simpa [μprod] using h
    have hT_eval : ∀ i j : Fin (p + 1),
        (∫ z : ℝ × ℝ, T i j z ∂μprod) =
          (q i * q j) * ∫ z : ℝ × ℝ, G i j z ∂μprod := by
      intro i j
      exact MeasureTheory.integral_const_mul (μ := μprod) (q i * q j) (G i j)
    have hinner_int : ∀ i : Fin (p + 1),
        (∫ z : ℝ × ℝ, ∑ j : Fin (p + 1), T i j z ∂μprod) =
          ∑ j : Fin (p + 1), ∫ z : ℝ × ℝ, T i j z ∂μprod := by
      intro i
      exact MeasureTheory.integral_finset_sum Finset.univ
        (fun j _ => hT_prod_int i j)
    have houter_int :
        (∫ z : ℝ × ℝ, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j z ∂μprod) =
          ∑ i : Fin (p + 1), ∫ z : ℝ × ℝ,
            ∑ j : Fin (p + 1), T i j z ∂μprod := by
      exact MeasureTheory.integral_finset_sum Finset.univ
        (fun i _ => hTsum_prod_int i)
    have hsum_int_eq :
        (∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
          ∫ z : ℝ × ℝ, T i j z ∂μprod) =
        ∫ z : ℝ × ℝ, ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j z ∂μprod := by
      rw [houter_int]
      apply Finset.sum_congr rfl
      intro i _
      exact (hinner_int i).symm
    have hQB_I : q ⬝ᵥ (B.mulVec q) =
        f ^ (3 : ℕ) * ∫ u in I, ∫ v in I,
          min u v * (K u * φ u) * (K v * φ v) := by
      calc
        q ⬝ᵥ (B.mulVec q) =
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
              q i * (B i j * q j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            f ^ (3 : ℕ) * (q i * q j *
              (∫ u in I, ∫ v in I,
                min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hB i j]
          ring
        _ = f ^ (3 : ℕ) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            q i * q j *
              (∫ u in I, ∫ v in I,
                min u v * u ^ (i : ℕ) * v ^ (j : ℕ) * K u * K v) := by
          rw [Finset.mul_sum]
          simp_rw [Finset.mul_sum]
        _ = f ^ (3 : ℕ) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            q i * q j * ∫ z : ℝ × ℝ, G i j z ∂μprod := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hG_fubini i j]
        _ = f ^ (3 : ℕ) * ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
            ∫ z : ℝ × ℝ, T i j z ∂μprod := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [hT_eval i j]
        _ = f ^ (3 : ℕ) * ∫ z : ℝ × ℝ,
            ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), T i j z ∂μprod := by
          rw [hsum_int_eq]
        _ = f ^ (3 : ℕ) * ∫ z : ℝ × ℝ,
            min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2) ∂μprod := by
          congr 1
          exact MeasureTheory.integral_congr_ae
            (Filter.Eventually.of_forall hTsum_point)
        _ = f ^ (3 : ℕ) * ∫ u in I, ∫ v in I,
            min u v * (K u * φ u) * (K v * φ v) := by
          rw [hH_fubini]
    have hmin_global :
        (∫ u in I, ∫ v in I, min u v * (K u * φ u) * (K v * φ v)) =
          ∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v := by
      let innerSet : ℝ → ℝ := fun u =>
        ∫ v in I, min u v * (K u * φ u) * (K v * φ v)
      have hfun : (fun u : ℝ => ∫ v : ℝ, min u v * g u * g v) =
          I.indicator innerSet := by
        funext u
        by_cases hu : u ∈ I
        · have hIn : (∫ v : ℝ, min u v * g u * g v) = innerSet u := by
            have hvfun : (fun v : ℝ => min u v * g u * g v) =
                I.indicator (fun v : ℝ =>
                  min u v * (K u * φ u) * (K v * φ v)) := by
              funext v
              by_cases hv : v ∈ I <;> simp [g, Set.indicator, hu, hv]
            simp only [innerSet]
            rw [hvfun, MeasureTheory.integral_indicator hI_meas]
          simp [Set.indicator, hu, hIn]
        · have h0 : (∫ v : ℝ, min u v * g u * g v) = 0 := by
            have : (fun v : ℝ => min u v * g u * g v) = fun _ => 0 := by
              funext v
              simp [g, hu]
            rw [this]
            simp
          simp [Set.indicator, hu, h0]
      rw [hfun, MeasureTheory.integral_indicator hI_meas]
    have hQB_global : q ⬝ᵥ (B.mulVec q) =
        f ^ (3 : ℕ) * ∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v := by
      rw [hQB_I, hmin_global]
    let μall : Measure (ℝ × ℝ) := volume.prod volume
    have hμbase : μprod = μall.restrict (I ×ˢ I) := by
      rw [hμ_eq]
      change volume.restrict (I ×ˢ I) =
        (volume.prod volume).restrict (I ×ˢ I)
      rw [← MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
    let Hmin : ℝ × ℝ → ℝ := fun z => min z.1 z.2 * g z.1 * g z.2
    let Habs : ℝ × ℝ → ℝ := fun z => |z.1 - z.2| * g z.1 * g z.2
    let Hu : ℝ × ℝ → ℝ := fun z => (z.1 * g z.1) * g z.2
    let Hv : ℝ × ℝ → ℝ := fun z => g z.1 * (z.2 * g z.2)
    have hmeas_prod : MeasurableSet (I ×ˢ I) := hI_meas.prod hI_meas
    have hFmin_restrict : Integrable (fun z : ℝ × ℝ =>
        min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2))
        (μall.restrict (I ×ˢ I)) := by
      rw [← hμbase]
      exact hH_prod_int
    have hHmin_ind : Hmin = (I ×ˢ I).indicator (fun z : ℝ × ℝ =>
        min z.1 z.2 * (K z.1 * φ z.1) * (K z.2 * φ z.2)) := by
      funext z
      by_cases hz1 : z.1 ∈ I <;> by_cases hz2 : z.2 ∈ I <;>
        simp [Hmin, Set.indicator, g, hz1, hz2]
    have hHmin_int : Integrable Hmin μall := by
      rw [hHmin_ind]
      exact MeasureTheory.IntegrableOn.integrable_indicator hFmin_restrict hmeas_prod
    have hFabs_cont : ContinuousOn (fun z : ℝ × ℝ =>
        |z.1 - z.2| * (K z.1 * φ z.1) * (K z.2 * φ z.2)) (I ×ˢ I) := by
      have hbase : ContinuousOn (fun z : ℝ × ℝ => |z.1 - z.2|) (I ×ˢ I) :=
        (continuous_fst.sub continuous_snd).abs.continuousOn
      have h1 : ContinuousOn (fun z : ℝ × ℝ => K z.1 * φ z.1) (I ×ˢ I) :=
        hK_fst.mul hφ_fst
      have h2 : ContinuousOn (fun z : ℝ × ℝ => K z.2 * φ z.2) (I ×ˢ I) :=
        hK_snd.mul hφ_snd
      exact (hbase.mul h1).mul h2
    have hFabs_restrict : Integrable (fun z : ℝ × ℝ =>
        |z.1 - z.2| * (K z.1 * φ z.1) * (K z.2 * φ z.2))
        (μall.restrict (I ×ˢ I)) := by
      have hint : IntegrableOn (fun z : ℝ × ℝ =>
          |z.1 - z.2| * (K z.1 * φ z.1) * (K z.2 * φ z.2)) (I ×ˢ I) volume :=
        ContinuousOn.integrableOn_compact hI_prod_compact hFabs_cont
      simpa [μall, MeasureTheory.Measure.volume_eq_prod ℝ ℝ] using hint
    have hHabs_ind : Habs = (I ×ˢ I).indicator (fun z : ℝ × ℝ =>
        |z.1 - z.2| * (K z.1 * φ z.1) * (K z.2 * φ z.2)) := by
      funext z
      by_cases hz1 : z.1 ∈ I <;> by_cases hz2 : z.2 ∈ I <;>
        simp [Habs, Set.indicator, g, hz1, hz2]
    have hHabs_int : Integrable Habs μall := by
      rw [hHabs_ind]
      exact MeasureTheory.IntegrableOn.integrable_indicator hFabs_restrict hmeas_prod
    have hug_int : Integrable (fun u : ℝ => u * g u) volume := by
      have hc : ContinuousOn (fun u : ℝ => u * (K u * φ u)) I :=
        continuousOn_id.mul (hK_I_cont.mul (hP_cont q))
      have hbase : IntegrableOn (fun u : ℝ => u * (K u * φ u)) I volume :=
        ContinuousOn.integrableOn_compact hI_compact hc
      have h_ind : (fun u : ℝ => u * g u) =
          I.indicator (fun u : ℝ => u * (K u * φ u)) := by
        funext u
        by_cases hu : u ∈ I <;> simp [g, Set.indicator, hu]
      rw [h_ind]
      exact hbase.integrable_indicator hI_meas
    have hHu_int : Integrable Hu μall := by
      have h := MeasureTheory.Integrable.mul_prod (μ := volume) (ν := volume)
        hug_int hg_int
      simpa [μall, Hu] using h
    have hHv_int : Integrable Hv μall := by
      have h := MeasureTheory.Integrable.mul_prod (μ := volume) (ν := volume)
        hg_int hug_int
      simpa [μall, Hv] using h
    have hHu_integral : (∫ z : ℝ × ℝ, Hu z ∂μall) = 0 := by
      have h := MeasureTheory.integral_prod_mul (μ := volume) (ν := volume)
        (f := fun u : ℝ => u * g u) (g := g)
      have h' : (∫ z : ℝ × ℝ, Hu z ∂μall) =
          (∫ u : ℝ, u * g u) * ∫ v : ℝ, g v := by
        simpa [μall, Hu] using h
      rw [h', hg_first, hg_zero]
      ring
    have hHv_integral : (∫ z : ℝ × ℝ, Hv z ∂μall) = 0 := by
      have h := MeasureTheory.integral_prod_mul (μ := volume) (ν := volume)
        (f := g) (g := fun v : ℝ => v * g v)
      have h' : (∫ z : ℝ × ℝ, Hv z ∂μall) =
          (∫ u : ℝ, g u) * ∫ v : ℝ, v * g v := by
        simpa [μall, Hv] using h
      rw [h', hg_zero, hg_first]
      ring
    have habs_min : ∀ u v : ℝ, |u - v| = u + v - 2 * min u v := by
      intro u v
      rcases le_total u v with huv | hvu
      · rw [abs_of_nonpos (sub_nonpos.mpr huv), min_eq_left huv]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr hvu), min_eq_right hvu]
        ring
    have habs_point : ∀ z : ℝ × ℝ,
        Habs z = Hu z + Hv z - 2 * Hmin z := by
      intro z
      simp only [Habs, Hu, Hv, Hmin]
      rw [habs_min z.1 z.2]
      ring
    have h2Hmin_int : Integrable (fun z : ℝ × ℝ => 2 * Hmin z) μall := by
      have h := hHmin_int.add hHmin_int
      simpa [two_mul] using h
    have hHabs_integral :
        (∫ z : ℝ × ℝ, Habs z ∂μall) =
          (∫ z : ℝ × ℝ, Hu z ∂μall) + (∫ z : ℝ × ℝ, Hv z ∂μall) -
            2 * ∫ z : ℝ × ℝ, Hmin z ∂μall := by
      have hfun : Habs = fun z : ℝ × ℝ => (Hu z + Hv z) - 2 * Hmin z :=
        funext habs_point
      have hHuv_int : Integrable (fun z : ℝ × ℝ => Hu z + Hv z) μall :=
        hHu_int.add hHv_int
      rw [hfun]
      change (∫ z : ℝ × ℝ, (Hu z + Hv z) - 2 * Hmin z ∂μall) =
        (∫ z : ℝ × ℝ, Hu z ∂μall) + (∫ z : ℝ × ℝ, Hv z ∂μall) -
          2 * ∫ z : ℝ × ℝ, Hmin z ∂μall
      rw [MeasureTheory.integral_sub (μ := μall)
          (f := fun z : ℝ × ℝ => Hu z + Hv z)
          (g := fun z : ℝ × ℝ => 2 * Hmin z) hHuv_int h2Hmin_int,
        MeasureTheory.integral_add (μ := μall) (f := Hu) (g := Hv) hHu_int hHv_int,
        MeasureTheory.integral_const_mul (μ := μall) (2 : ℝ) Hmin]
    have hHabs_eq :
        (∫ z : ℝ × ℝ, Habs z ∂μall) = -2 * ∫ z : ℝ × ℝ, Hmin z ∂μall := by
      rw [hHabs_integral, hHu_integral, hHv_integral]
      ring
    have hHmin_half :
        (∫ z : ℝ × ℝ, Hmin z ∂μall) =
          -(1 / 2 : ℝ) * ∫ z : ℝ × ℝ, Habs z ∂μall := by
      linarith
    have hHmin_fubini :
        (∫ z : ℝ × ℝ, Hmin z ∂μall) =
          ∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v := by
      have h := MeasureTheory.integral_prod (μ := volume) (ν := volume)
        (f := Hmin) hHmin_int
      simpa [μall, Hmin] using h
    have hHabs_fubini :
        (∫ z : ℝ × ℝ, Habs z ∂μall) =
          ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v := by
      have h := MeasureTheory.integral_prod (μ := volume) (ν := volume)
        (f := Habs) hHabs_int
      simpa [μall, Habs] using h
    have hmin_half_nested :
        (∫ u : ℝ, ∫ v : ℝ, min u v * g u * g v) =
          -(1 / 2 : ℝ) * ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v := by
      rw [← hHmin_fubini, ← hHabs_fubini, hHmin_half]
    have hQB_abs : q ⬝ᵥ (B.mulVec q) =
        -((f ^ (3 : ℕ) / 2) *
          ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v) := by
      rw [hQB_global, hmin_half_nested]
      ring
    refine ⟨q, hAq, huniq, ?_, ?_⟩
    · simpa [g, φ] using hQB_abs
    · have hg_compact : Function.support g ⊆ Set.Icc (-1 : ℝ) 1 := by
        intro u hu
        by_cases huI : u ∈ I
        · exact hI_sub huI
        · simp [g, huI] at hu
      have hg_not_ae : ¬ ∀ᵐ u ∂volume, g u = 0 := by
        intro hae
        have hg_ug_zero : (fun u : ℝ => u * g u) =ᵐ[volume] fun _ => 0 := by
          filter_upwards [hae] with u hu
          simp [hu]
        have hint0 : (∫ u : ℝ, u * g u) = 0 := by
          rw [MeasureTheory.integral_congr_ae hg_ug_zero]
          simp
        rw [hg_first] at hint0
        exact (one_div_ne_zero hf.ne') hint0
      let ĝ : ℝ → ℂ := fun ξ =>
        ∫ u : ℝ, (g u : ℂ) * Complex.exp (-(Complex.I * ξ * u))
      have hĝ : ∀ ξ : ℝ, ĝ ξ =
          ∫ u : ℝ, (g u : ℂ) * Complex.exp (-(Complex.I * ξ * u)) := by
        intro ξ
        rfl
      have hext := ExternalRevision_73201e3fa3882a65eeac08b6413cc4e6ffe99e2882d1841613000d4a167e342b.citation
        g hg_compact hg_int hg_zero ĝ hĝ
      rcases hext with ⟨c0, hc0, hEq, hnonneg, hpos_iff⟩
      have h_abs_pos : 0 < -(1 / 2 : ℝ) *
          ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v :=
        hpos_iff.mpr hg_not_ae
      have hf3pos : 0 < f ^ (3 : ℕ) := pow_pos hf 3
      have hRhs_pos : 0 < -((f ^ (3 : ℕ) / 2) *
          ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v) := by
        have hEq2 : -((f ^ (3 : ℕ) / 2) *
            ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v) =
            f ^ (3 : ℕ) * (-(1 / 2 : ℝ) *
              ∫ u : ℝ, ∫ v : ℝ, |u - v| * g u * g v) := by
          ring
        rw [hEq2]
        exact mul_pos hf3pos h_abs_pos
      rw [hQB_abs]
      exact hRhs_pos
  /- @proof-region region.target-node.session.bc4953c4263a9e0d end -/

end Statlib.Imported

