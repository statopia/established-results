import Lean
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Vocabulary
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.Base
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_1489401021_bd1f5bde_f9647c8a
import ProverJobs.job_paper_fa341fb857e343928db836ec50a55c46_ms_goal_1_r7.ProvedNodes.Node_2791428716_9fa4571d_1ff01a9e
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
theorem statopia_math_node_4252681239_ce9a15ac : ∀ {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (D : HetDesign d) (F : SourceTensorFrame k E) (hk : 0 < k)
    (hnrow : ∀ r : Fin k, 0 < F.nrows r)
    (X : HetIdx D → Ω → E) (y : HetIdx D → Ω → ℝ)
    (hJ : (Jidx D).Nonempty)
    (hafun_nn : ∀ j ∈ Jidx D, 0 ≤ afun D j)
    (hafun_sum : ∑ j ∈ Jidx D, afun D j = 1)
    (I_LR I_SP : Finset (Fin k)) (KLRl KSPp : Fin k → ℝ)
    (t : ℝ) (ht : 1 ≤ t)
    (c0 c1 C1 C C1p Cp : ℝ)
    (hc0 : 0 < c0) (hc1 : 0 < c1) (hC1 : 0 < C1) (hC : 0 < C)
    (hC1p : 0 < C1p) (hCp : 0 < Cp) (hC1_eq : C1 = c1)
    (sigma : Fin k → ℝ) (hsigma_nn : ∀ p : Fin k, 0 ≤ sigma p)
    (hrow_meas : ∀ j ∈ Jidx D, ∀ p : Fin k, ∀ r : Fin (F.nrows p),
      Measurable (fun ω => (F.unf p (centeredScore D X y P j ω)) r))
    (hrow_memLp : ∀ j ∈ Jidx D, ∀ p : Fin k, ∀ r : Fin (F.nrows p),
      MemLp (fun ω => (F.unf p (centeredScore D X y P j ω)) r) 2 P)
    (hrow_int : ∀ j ∈ Jidx D, ∀ p : Fin k, ∀ r : Fin (F.nrows p),
      Integrable (fun ω => (F.unf p (centeredScore D X y P j ω)) r) P)
    (hrow_mean : ∀ j ∈ Jidx D, ∀ p : Fin k, ∀ r : Fin (F.nrows p),
      (∫ ω, (F.unf p (centeredScore D X y P j ω)) r ∂P) = 0)
    (hindep : ∀ p : Fin k, ∀ r : Fin (F.nrows p),
      iIndepFun (fun j : {j : HetIdx D // j ∈ Jidx D} =>
        fun ω => (F.unf p (centeredScore D X y P (j : HetIdx D) ω)) r) P)
    (hvar_int : ∀ j ∈ Jidx D, ∀ p : Fin k, ∀ r : Fin (F.nrows p),
      Integrable (fun ω => ∑ c : Fin (F.ncols p),
        ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) P)
    (hvar : ∀ j ∈ Jidx D, ∀ p : Fin k, ∀ r : Fin (F.nrows p),
      (∫ ω, (∑ c : Fin (F.ncols p),
          ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2) ∂P) ≤ (sigma p) ^ 2)
    (hKSP_nn : ∀ p ∈ I_SP, 0 ≤ KSPp p)
    (hpsi : ∀ p ∈ I_SP, ∀ j ∈ Jidx D, ∀ r : Fin (F.nrows p),
      psiOne (fun ω => Real.sqrt (∑ c : Fin (F.ncols p),
        ((F.unf p (centeredScore D X y P j ω)) r c) ^ 2)) P
        ≤ ENNReal.ofReal (KSPp p))
    (hdegen : ∀ p ∈ I_SP, (sigma p = 0 ∨ KSPp p = 0) → ∀ j ∈ Jidx D,
      ∀ r : Fin (F.nrows p),
        (∀ᵐ ω ∂P, (F.unf p (centeredScore D X y P j ω)) r = 0))
    (hpaper : ∀ p ∈ I_SP, 0 < KSPp p → ∀ r : Fin (F.nrows p),
      P {ω | Cp * (sigma p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
                + KSPp p * (1 + logPlus (C1p * KSPp p / sigma p)) * aMax D
                    * vSP F.toTensorFrame (I_SP.card : ℝ) p t)
              < Real.sqrt (∑ c : Fin (F.ncols p),
                  ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) c) ^ 2)}
        ≤ ENNReal.ofReal (2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t))))
    (hbridge : ∀ p ∈ I_SP, 0 < sigma p →
      2 * Cp * (sigma p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
            + KSPp p * (1 + logPlus (C1p * KSPp p / sigma p)) * aMax D
                * vSP F.toTensorFrame (I_SP.card : ℝ) p t)
        ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t)
    (hradius_nn : ∀ p ∈ I_SP, 0 ≤ omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t)
    (hradius_lb : ∀ p ∈ I_SP, 0 < sigma p →
      omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t
        ≥ 2 * c0 * (sigma p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
            + KSPp p * (1 + logPlus (c1 * KSPp p / sigma p)) * aMax D
                * vSP F.toTensorFrame (I_SP.card : ℝ) p t))
    (hZscore : ∀ ω : Ω,
      Zscore D X y P ω = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • centeredScore D X y P j ω)
    (hunf_Z : ∀ (ω : Ω) (p : Fin k),
      F.unf p (Zscore D X y P ω)
        = (-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • F.unf p (centeredScore D X y P j ω))
    (hWSP : ∀ (I : Finset (Fin k)) (z : E),
      WSP F.toTensorFrame I z
        = ⨆ p ∈ I, ⨆ r : Fin (F.nrows p),
            Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p z) r c) ^ 2)),
    I_SP.Nonempty →
      P {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) >
            omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t}
        ≤ ENNReal.ofReal (Real.exp (-t)) := by
  /- @proof-region region.target-node.session.a67772816ec28c4d begin -/
  intro k d E _ _ _ _ _ Ω _ P _ D F hk hnrow X y hJ hafun_nn hafun_sum I_LR I_SP KLRl KSPp t ht c0 c1 C1 C C1p Cp hc0 hc1 hC1 hC hC1p hCp hC1_eq sigma hsigma_nn hrow_meas hrow_memLp hrow_int hrow_mean hindep hvar_int hvar hKSP_nn hpsi hdegen hpaper hbridge hradius_nn hradius_lb hZscore hunf_Z hWSP hI
  classical
  set ω₀ : ℝ := omegaSP D F.toTensorFrame X y P I_SP KSPp C C1 t with hω₀
  obtain ⟨p₁, hp₁⟩ := hI
  have hω₀nn : 0 ≤ ω₀ := by
    rw [hω₀]
    exact hradius_nn p₁ hp₁
  set S : (p : Fin k) → Fin (F.nrows p) → Ω → ℝ := fun p r ω =>
    Real.sqrt (∑ c : Fin (F.ncols p),
      ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) c) ^ 2) with hS
  have key : ∀ (p : Fin k) (r : Fin (F.nrows p)) (ω : Ω) (s : Finset (HetIdx D))
      (c : Fin (F.ncols p)),
      ((∑ j ∈ s, (afun D j) • (F.unf p (centeredScore D X y P j ω))) r) c
        = ((∑ j ∈ s, (afun D j) • ((F.unf p (centeredScore D X y P j ω)) r)) c) := by
    intro p r ω s
    induction s using Finset.induction_on with
    | empty =>
      intro c
      simp
    | insert a s ha ih =>
      intro c
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      show (afun D a) * ((F.unf p (centeredScore D X y P a ω)) r c)
            + ((∑ j ∈ s, (afun D j) • (F.unf p (centeredScore D X y P j ω))) r) c
          = (afun D a) * ((F.unf p (centeredScore D X y P a ω)) r c)
            + ((∑ j ∈ s, (afun D j) • ((F.unf p (centeredScore D X y P j ω)) r))) c
      rw [ih c]
  have hrow : ∀ (p : Fin k) (r : Fin (F.nrows p)) (c : Fin (F.ncols p)) (ω : Ω),
      (F.unf p (Zscore D X y P ω)) r c
        = -2 * ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) c) := by
    intro p r c ω
    have h := congrFun (congrFun (hunf_Z ω p) r) c
    have h2 : ((-2 : ℝ) • ∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω))) r c
        = -2 * ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) c) := by
      show (-2 : ℝ) • ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω))) r c)
          = -2 * ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) c)
      rw [key p r ω (Jidx D) c, smul_eq_mul]
    rw [h2] at h
    exact h
  have hZrow : ∀ (p : Fin k) (r : Fin (F.nrows p)) (ω : Ω),
      Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (Zscore D X y P ω)) r c) ^ 2)
        = 2 * S p r ω := by
    intro p r ω
    have hsqrt4 : Real.sqrt 4 = 2 := by
      have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)
      have h3 := Real.sqrt_nonneg (4 : ℝ)
      nlinarith
    have hsum : (∑ c : Fin (F.ncols p), ((F.unf p (Zscore D X y P ω)) r c) ^ 2)
        = 4 * (∑ c : Fin (F.ncols p),
            ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) c) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [hrow p r c ω]
      ring
    rw [hsum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]


  have hsup_le : ∀ (f : (p : Fin k) → Fin (F.nrows p) → ℝ),
      (∀ p ∈ I_SP, ∀ r, f p r ≤ ω₀) →
      (⨆ p ∈ I_SP, ⨆ r : Fin (F.nrows p), f p r) ≤ ω₀ := by
    intro f hf
    refine Real.iSup_le (fun p => ?_) hω₀nn
    refine Real.iSup_le (fun hp => ?_) hω₀nn
    exact Real.iSup_le (fun r => hf p hp r) hω₀nn
  have hBR : ∀ p ∈ I_SP, ∀ r : Fin (F.nrows p),
      P {ω | ω₀ < 2 * S p r ω}
        ≤ ENNReal.ofReal (2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t))) := by
    intro p hp r
    by_cases hdeg : sigma p = 0 ∨ KSPp p = 0
    · have hU0 : P (⋃ j ∈ Jidx D, {ω | (F.unf p (centeredScore D X y P j ω)) r ≠ 0}) = 0 := by

        refine le_antisymm ?_ (zero_le _)
        have hb : P (⋃ j ∈ Jidx D, {ω | (F.unf p (centeredScore D X y P j ω)) r ≠ 0})
            ≤ ∑ j ∈ Jidx D, P {ω | (F.unf p (centeredScore D X y P j ω)) r ≠ 0} :=
          measure_biUnion_finset_le _ _
        rw [Finset.sum_eq_zero (fun j hj => ae_iff.mp (hdegen p hp hdeg j hj r))] at hb
        exact hb
      have hsub' : {ω | ω₀ < 2 * S p r ω}
          ⊆ ⋃ j ∈ Jidx D, {ω | (F.unf p (centeredScore D X y P j ω)) r ≠ 0} := by
        intro ω hω
        by_contra hcon
        have h0 : ∀ j ∈ Jidx D, (F.unf p (centeredScore D X y P j ω)) r = 0 := by
          intro j hj
          by_contra hne
          exact hcon (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hne⟩⟩)
        have hzv : (∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          rw [h0 j hj, smul_zero]
        have hS0 : S p r ω = 0 := by
          show Real.sqrt (∑ c : Fin (F.ncols p),
            ((∑ j ∈ Jidx D, (afun D j) • (F.unf p (centeredScore D X y P j ω)) r) c) ^ 2) = 0
          rw [hzv]
          simp
        have hω' : ω₀ < 2 * S p r ω := hω
        rw [hS0] at hω'
        norm_num at hω'
        linarith
      rw [measure_mono_null hsub' hU0]
      exact zero_le _
    · push_neg at hdeg
      have hσpos : 0 < sigma p := lt_of_le_of_ne (hsigma_nn p) (Ne.symm hdeg.1)
      have hKpos : 0 < KSPp p := lt_of_le_of_ne (hKSP_nn p hp) (Ne.symm hdeg.2)
      have hbd := hbridge p hp hσpos
      refine le_trans (measure_mono ?_) (hpaper p hp hKpos r)
      intro ω hω
      have hω' : ω₀ < 2 * S p r ω := hω
      have h2 : 2 * (Cp * (sigma p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
            + KSPp p * (1 + logPlus (C1p * KSPp p / sigma p)) * aMax D
                * vSP F.toTensorFrame (I_SP.card : ℝ) p t)) < 2 * S p r ω := by
        rw [← mul_assoc]
        exact lt_of_le_of_lt hbd hω'
      have hlt : Cp * (sigma p * Real.sqrt (vSP F.toTensorFrame (I_SP.card : ℝ) p t / mEff D)
            + KSPp p * (1 + logPlus (C1p * KSPp p / sigma p)) * aMax D
                * vSP F.toTensorFrame (I_SP.card : ℝ) p t) < S p r ω := by
        first
          | linarith [h2]
          | exact (mul_lt_mul_left (by norm_num : (0 : ℝ) < 2)).mp h2
      simpa [hS] using hlt
  have hsubmain : {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) > ω₀}
      ⊆ ⋃ p ∈ I_SP, ⋃ r : Fin (F.nrows p), {ω | ω₀ < 2 * S p r ω} := by
    intro ω hω
    have hlt : ω₀ < ⨆ p ∈ I_SP, ⨆ r : Fin (F.nrows p),
        Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (Zscore D X y P ω)) r c) ^ 2) := by
      rw [← hWSP I_SP (Zscore D X y P ω)]
      exact hω
    by_contra hcon
    have hle : ∀ p ∈ I_SP, ∀ r : Fin (F.nrows p), 2 * S p r ω ≤ ω₀ := by
      intro p hp r
      by_contra hgt
      exact hcon (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp,
        Set.mem_iUnion.mpr ⟨r, not_le.mp hgt⟩⟩⟩)
    have hf : ∀ p ∈ I_SP, ∀ r : Fin (F.nrows p),
        Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (Zscore D X y P ω)) r c) ^ 2) ≤ ω₀ := by
      intro p hp r
      rw [hZrow p r ω]
      exact hle p hp r
    have hsup := hsup_le (fun p r =>
      Real.sqrt (∑ c : Fin (F.ncols p), ((F.unf p (Zscore D X y P ω)) r c) ^ 2)) hf
    exact absurd hsup (not_le.mpr hlt)
  have hexp : ∀ p : Fin k,
      Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t))
        = Real.exp (-t) / (2 * (I_SP.card : ℝ) * (F.nrows p : ℝ)) := by
    intro p
    have hcpos : (0 : ℝ) < (I_SP.card : ℝ) := by
      have h := Finset.card_pos.mpr ⟨p₁, hp₁⟩
      exact_mod_cast h
    have hnpos : (0 : ℝ) < (F.nrows p : ℝ) := by
      have h := hnrow p
      exact_mod_cast h
    have hy : (0 : ℝ) < 2 * (I_SP.card : ℝ) * (F.nrows p : ℝ) :=
      mul_pos (mul_pos two_pos hcpos) hnpos
    have hv : vSP F.toTensorFrame (I_SP.card : ℝ) p t
        = t + Real.log (2 * (I_SP.card : ℝ) * (F.nrows p : ℝ)) := rfl
    have harg : -(vSP F.toTensorFrame (I_SP.card : ℝ) p t)
        = -t + -(Real.log (2 * (I_SP.card : ℝ) * (F.nrows p : ℝ))) := by
      rw [hv]
      ring
    have hneg : Real.exp (-(Real.log (2 * (I_SP.card : ℝ) * (F.nrows p : ℝ))))
        = (2 * (I_SP.card : ℝ) * (F.nrows p : ℝ))⁻¹ := by
      rw [Real.exp_neg, Real.exp_log hy]
    rw [harg, Real.exp_add, hneg, div_eq_mul_inv]
  have hreal : (∑ p ∈ I_SP, ∑ r : Fin (F.nrows p),
      2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t))) = Real.exp (-t) := by
    have hc : (I_SP.card : ℝ) ≠ 0 := by
      have h := Finset.card_pos.mpr ⟨p₁, hp₁⟩
      have h' : (0 : ℝ) < (I_SP.card : ℝ) := by exact_mod_cast h
      exact ne_of_gt h'
    have hterm : ∀ p ∈ I_SP,
        (∑ r : Fin (F.nrows p), 2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t)))
          = Real.exp (-t) / (I_SP.card : ℝ) := by
      intro p hp
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp p]
      have hn : (F.nrows p : ℝ) ≠ 0 := by
        have h := hnrow p
        have h' : (0 : ℝ) < (F.nrows p : ℝ) := by exact_mod_cast h
        exact ne_of_gt h'
      have hy : (2 : ℝ) * (I_SP.card : ℝ) * (F.nrows p : ℝ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero hc) hn
      field_simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    field_simp
  have hsum_ofReal :
      (∑ p ∈ I_SP, ∑ r : Fin (F.nrows p),
          ENNReal.ofReal (2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t))))
        = ENNReal.ofReal (Real.exp (-t)) := by
    have hinner : ∀ p : Fin k,
        (∑ r : Fin (F.nrows p),
          ENNReal.ofReal (2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t))))
          = ENNReal.ofReal (∑ r : Fin (F.nrows p),
              2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t))) := by
      intro p
      rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => (mul_pos two_pos (Real.exp_pos _)).le)]
    rw [Finset.sum_congr rfl (fun p hp => hinner p)]
    rw [← ENNReal.ofReal_sum_of_nonneg
      (f := fun p => ∑ r : Fin (F.nrows p),
        2 * Real.exp (-(vSP F.toTensorFrame (I_SP.card : ℝ) p t)))
      (hf := fun p hp => Finset.sum_nonneg (fun r _ => (mul_pos two_pos (Real.exp_pos _)).le))]
    exact congrArg ENNReal.ofReal hreal

  have hmain : P {ω | WSP F.toTensorFrame I_SP (Zscore D X y P ω) > ω₀}
      ≤ ENNReal.ofReal (Real.exp (-t)) := by
    have hU : P (⋃ p ∈ I_SP, ⋃ r : Fin (F.nrows p), {ω | ω₀ < 2 * S p r ω})
        ≤ ∑ p ∈ I_SP, P (⋃ r : Fin (F.nrows p), {ω | ω₀ < 2 * S p r ω}) :=
      measure_biUnion_finset_le _ _
    refine le_trans (le_trans (measure_mono hsubmain) hU) ?_
    refine le_trans (Finset.sum_le_sum (fun p hp => ?_)) (le_of_eq hsum_ofReal)
    have hset : (⋃ r : Fin (F.nrows p), {ω | ω₀ < 2 * S p r ω})
        = ⋃ r ∈ (Finset.univ : Finset (Fin (F.nrows p))), {ω | ω₀ < 2 * S p r ω} := by simp
    rw [hset]
    have hU2 : P (⋃ r ∈ (Finset.univ : Finset (Fin (F.nrows p))), {ω | ω₀ < 2 * S p r ω})
        ≤ ∑ r ∈ (Finset.univ : Finset (Fin (F.nrows p))), P {ω | ω₀ < 2 * S p r ω} :=
      measure_biUnion_finset_le _ _
    exact le_trans hU2 (Finset.sum_le_sum (fun r _ => hBR p hp r))
  exact hmain



  /- @proof-region region.target-node.session.a67772816ec28c4d end -/

end Statlib.Imported

