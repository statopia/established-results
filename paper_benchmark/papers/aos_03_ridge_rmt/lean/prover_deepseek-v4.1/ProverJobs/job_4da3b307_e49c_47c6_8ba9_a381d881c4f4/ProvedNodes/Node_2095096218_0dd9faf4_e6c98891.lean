import Lean
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Vocabulary
import ProverJobs.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Base

namespace PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4

open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4da3b307_e49c_47c6_8ba9_a381d881c4f4.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem cond_exp_quadratic_form_bounded_coeff_0dd9faf4 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p)
    (alphaSq : ℝ) (h_alphaSq : 0 < alphaSq)
    (SigmaMat : Matrix (Fin p) (Fin p) ℝ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (W : Ω → Fin p → ℝ)
    (E : Ω → Fin n → ℝ)
    (hX_meas : ∀ i j, Measurable (fun ω => X ω i j))
    (hW_meas : ∀ r, Measurable (fun ω => W ω r))
    (hE_meas : ∀ k, Measurable (fun ω => E ω k))
    (hX_L2 : ∀ i j, MemLp (fun ω => X ω i j) 2 μ)
    (hW_L2 : ∀ r, MemLp (fun ω => W ω r) 2 μ)
    (hE_L2 : ∀ k, MemLp (fun ω => E ω k) 2 μ)
    (hW_mean : ∀ r, ∫ ω, W ω r ∂μ = 0)
    (hW_cov : ∀ r s,
      ∫ ω, W ω r * W ω s ∂μ =
        if r = s then alphaSq / (p : ℝ) else 0)
    (hE_mean : ∀ k, ∫ ω, E ω k ∂μ = 0)
    (hE_cov : ∀ k l,
      ∫ ω, E ω k * E ω l ∂μ = if k = l then 1 else 0)
    (hW_indep_X : IndepFun W X μ)
    (hE_indep_XW : IndepFun E (fun ω => (X ω, W ω)) μ)
    (A : Ω → Matrix (Fin p) (Fin p) ℝ)
    (B : Ω → Matrix (Fin p) (Fin n) ℝ)
    (hA_meas_SigmaX : ∀ i j,
      @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ) (fun ω => A ω i j))
    (hB_meas_SigmaX : ∀ i k,
      @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance)
        (inferInstance : MeasurableSpace ℝ) (fun ω => B ω i k))
    (C : ℝ)
    (hA_bound : ∀ ω i j, |A ω i j| ≤ C)
    (hB_bound : ∀ ω i k, |B ω i k| ≤ C),
    MeasureTheory.condExp (MeasurableSpace.comap X inferInstance) μ
      (fun ω =>
        ∑ i : Fin p, ∑ j : Fin p,
          (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) i *
            SigmaMat i j *
            (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) j)
      =ᵐ[μ]
    fun ω =>
      (alphaSq / (p : ℝ)) *
          Matrix.trace ((A ω).transpose * SigmaMat * A ω) +
        Matrix.trace ((B ω).transpose * SigmaMat * B ω) := by
  /- @proof-region region.target-node.session.912b1e4048812857 begin -/
  classical
  intro Ω mΩ μ _ n p hn hp alphaSq h_alphaSq SigmaMat X W E
    hX_meas hW_meas hE_meas hX_L2 hW_L2 hE_L2 hW_mean hW_cov hE_mean hE_cov
    hW_indep_X hE_indep_XW A B hA_meas_SigmaX hB_meas_SigmaX C hA_bound hB_bound
  have hX_meas_mat : @Measurable Ω (Matrix (Fin n) (Fin p) ℝ) mΩ inferInstance X := by
    exact measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (hX_meas i))
  have hW_meas_pi : @Measurable Ω (Fin p → ℝ) mΩ inferInstance W :=
    measurable_pi_iff.mpr hW_meas
  have hE_meas_pi : @Measurable Ω (Fin n → ℝ) mΩ inferInstance E :=
    measurable_pi_iff.mpr hE_meas
  have hm_le :
      MeasurableSpace.comap X (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin p) ℝ)) ≤ mΩ :=
    hX_meas_mat.comap_le
  haveI : SigmaFinite (μ.trim hm_le) := inferInstance
  have hW_indep_X_coord (r : Fin p) :
      (fun ω => W ω r) ⟂ᵢ[μ] X := by
    simpa [Function.comp] using
      hW_indep_X.comp (φ := fun v : Fin p → ℝ => v r) (ψ := id)
        (measurable_pi_apply r) measurable_id
  have hWW_indep_X (r s : Fin p) :
      (fun ω => W ω r * W ω s) ⟂ᵢ[μ] X := by
    simpa [Function.comp] using
      hW_indep_X.comp (φ := fun v : Fin p → ℝ => v r * v s) (ψ := id)
        ((measurable_pi_apply r).mul (measurable_pi_apply s)) measurable_id
  have hEE_indep_X (k l : Fin n) :
      (fun ω => E ω k * E ω l) ⟂ᵢ[μ] X := by
    simpa [Function.comp] using
      hE_indep_XW.comp (φ := fun v : Fin n → ℝ => v k * v l) (ψ := Prod.fst)
        ((measurable_pi_apply k).mul (measurable_pi_apply l)) measurable_fst
  have hEk_indep_XW (k : Fin n) :
      (fun ω => E ω k) ⟂ᵢ[μ] (fun ω => (X ω, W ω)) := by
    simpa [Function.comp] using
      hE_indep_XW.comp (φ := fun v : Fin n → ℝ => v k) (ψ := id)
        (measurable_pi_apply k) measurable_id
  have hWW_cond (r s : Fin p) :
      μ[fun ω => W ω r * W ω s | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => ∫ ω, W ω r * W ω s ∂μ := by
    have hc_meas : Measurable (fun ω => W ω r * W ω s) :=
      (hW_meas r).mul (hW_meas s)
    have h1 :
        MeasurableSpace.comap (fun ω => W ω r * W ω s)
            (inferInstance : MeasurableSpace ℝ) ≤ mΩ :=
      hc_meas.comap_le
    simpa using
      (MeasureTheory.condExp_indep_eq h1 hm_le
        ((comap_measurable (fun ω => W ω r * W ω s)).stronglyMeasurable)
        (hWW_indep_X r s))
  have hWW_cond' (r s : Fin p) :
      μ[fun ω => W ω r * W ω s | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => if r = s then alphaSq / (p : ℝ) else 0 := by
    simpa [hW_cov r s] using hWW_cond r s
  have hEE_cond (k l : Fin n) :
      μ[fun ω => E ω k * E ω l | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => ∫ ω, E ω k * E ω l ∂μ := by
    have hc_meas : Measurable (fun ω => E ω k * E ω l) :=
      (hE_meas k).mul (hE_meas l)
    have h1 :
        MeasurableSpace.comap (fun ω => E ω k * E ω l)
            (inferInstance : MeasurableSpace ℝ) ≤ mΩ :=
      hc_meas.comap_le
    simpa using
      (MeasureTheory.condExp_indep_eq h1 hm_le
        ((comap_measurable (fun ω => E ω k * E ω l)).stronglyMeasurable)
        (hEE_indep_X k l))
  have hEE_cond' (k l : Fin n) :
      μ[fun ω => E ω k * E ω l | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => if k = l then (1 : ℝ) else 0 := by
    simpa [hE_cov k l] using hEE_cond k l
  have hpair_meas : Measurable (fun ω => (X ω, W ω)) :=
    hX_meas_mat.prodMk hW_meas_pi
  have hmXW_le :
      MeasurableSpace.comap (fun ω => (X ω, W ω))
          (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ))) ≤ mΩ :=
    hpair_meas.comap_le
  haveI : SigmaFinite (μ.trim hmXW_le) := inferInstance
  have hmX_le_mXW :
      MeasurableSpace.comap X (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin p) ℝ)) ≤
        MeasurableSpace.comap (fun ω => (X ω, W ω))
          (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ))) := by
    have hX_mXW :
        @Measurable Ω (Matrix (Fin n) (Fin p) ℝ)
          (MeasurableSpace.comap (fun ω => (X ω, W ω))
            (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ))))
          inferInstance X :=
      measurable_fst.comp (comap_measurable (fun ω => (X ω, W ω)))
    exact hX_mXW.comap_le
  have hEk_cond_XW (k : Fin n) :
      μ[fun ω => E ω k | MeasurableSpace.comap (fun ω => (X ω, W ω))
          (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ)))]
        =ᵐ[μ] fun _ => ∫ ω, E ω k ∂μ := by
    have h1 :
        MeasurableSpace.comap (fun ω => E ω k)
            (inferInstance : MeasurableSpace ℝ) ≤ mΩ :=
      (hE_meas k).comap_le
    simpa using
      (MeasureTheory.condExp_indep_eq h1 hmXW_le
        ((comap_measurable (fun ω => E ω k)).stronglyMeasurable)
        (hEk_indep_XW k))
  have hWE_cond (r : Fin p) (k : Fin n) :
      μ[fun ω => W ω r * E ω k | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => (0 : ℝ) := by
    let mXW : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω => (X ω, W ω))
        (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ)))
    have hWr_strong : StronglyMeasurable[mXW] (fun ω => W ω r) := by
      have hproj :
          Measurable (fun z : Matrix (Fin n) (Fin p) ℝ × (Fin p → ℝ) => z.2 r) :=
        (measurable_pi_apply r).comp measurable_snd
      have hmeas : @Measurable Ω ℝ mXW inferInstance (fun ω => W ω r) :=
        hproj.comp (comap_measurable (fun ω => (X ω, W ω)))
      exact hmeas.stronglyMeasurable
    have hE_int : Integrable (fun ω => E ω k) μ :=
      (hE_L2 k).integrable (by norm_num)
    have hWE_int : Integrable (fun ω => W ω r * E ω k) μ :=
      (hW_L2 r).integrable_mul (hE_L2 k)
    have hpull :
        μ[fun ω => W ω r * E ω k | mXW]
          =ᵐ[μ] fun ω => W ω r * μ[fun ω => E ω k | mXW] ω :=
      MeasureTheory.condExp_mul_of_stronglyMeasurable_left
        (μ := μ) (m := mXW) (f := fun ω => W ω r) (g := fun ω => E ω k)
        hWr_strong hWE_int hE_int
    have hEk_zero :
        μ[fun ω => E ω k | mXW] =ᵐ[μ] fun _ => (0 : ℝ) := by
      simpa [hE_mean k] using hEk_cond_XW k
    have hinner : μ[fun ω => W ω r * E ω k | mXW] =ᵐ[μ] fun _ => (0 : ℝ) := by
      calc μ[fun ω => W ω r * E ω k | mXW]
          =ᵐ[μ] fun ω => W ω r * μ[fun ω => E ω k | mXW] ω := hpull
        _ =ᵐ[μ] fun _ => (0 : ℝ) := by
          filter_upwards [hEk_zero] with ω hω
          simp [hω]
    have htower :=
      MeasureTheory.condExp_condExp_of_le
        (μ := μ) (f := fun ω => W ω r * E ω k) hmX_le_mXW hmXW_le
    calc μ[fun ω => W ω r * E ω k | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] μ[μ[fun ω => W ω r * E ω k | mXW] |
            MeasurableSpace.comap X inferInstance] := htower.symm
      _ =ᵐ[μ] μ[(fun _ : Ω => (0 : ℝ)) |
            MeasurableSpace.comap X inferInstance] :=
          MeasureTheory.condExp_congr_ae hinner
      _ =ᵐ[μ] fun _ => (0 : ℝ) := by
          rw [MeasureTheory.condExp_const (μ := μ)
            (m := MeasurableSpace.comap X inferInstance) hm_le (0 : ℝ)]
  have hW_int (r : Fin p) : Integrable (fun ω => W ω r) μ :=
    (hW_L2 r).integrable (by norm_num)
  have hE_int (k : Fin n) : Integrable (fun ω => E ω k) μ :=
    (hE_L2 k).integrable (by norm_num)
  have hWW_int (r s : Fin p) :
      Integrable (fun ω => W ω r * W ω s) μ :=
    (hW_L2 r).integrable_mul (hW_L2 s)
  have hEE_int (k l : Fin n) :
      Integrable (fun ω => E ω k * E ω l) μ :=
    (hE_L2 k).integrable_mul (hE_L2 l)
  have hWE_int (r : Fin p) (k : Fin n) :
      Integrable (fun ω => W ω r * E ω k) μ :=
    (hW_L2 r).integrable_mul (hE_L2 k)
  have hEW_int (k : Fin n) (r : Fin p) :
      Integrable (fun ω => E ω k * W ω r) μ := by
    simpa [mul_comm] using hWE_int r k
  have hA_abs_le (ω : Ω) (i j : Fin p) : |A ω i j| ≤ |C| :=
    le_trans (hA_bound ω i j) (le_abs_self C)
  have hB_abs_le (ω : Ω) (i : Fin p) (k : Fin n) : |B ω i k| ≤ |C| :=
    le_trans (hB_bound ω i k) (le_abs_self C)
  have integrable_coeff_mul {f g : Ω → ℝ}
      (hg : Integrable g μ)
      (hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance f)
      {c : ℝ} (hb : ∀ ω, |f ω| ≤ c) :
      Integrable (fun ω => f ω * g ω) μ := by
    have hf_ae : AEStronglyMeasurable f μ :=
      ((hf.mono hm_le le_rfl).stronglyMeasurable).aestronglyMeasurable
    refine hg.bdd_mul (c := c) hf_ae ?_
    filter_upwards with ω
    simpa [Real.norm_eq_abs] using hb ω
  have cond_coeff_mul_const {f g : Ω → ℝ}
      (hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance f)
      (hfg : Integrable (fun ω => f ω * g ω) μ)
      (hg : Integrable g μ) (k : ℝ)
      (hcond : μ[g | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun _ => k) :
      μ[fun ω => f ω * g ω | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => f ω * k := by
    have hp :=
      MeasureTheory.condExp_mul_of_stronglyMeasurable_left
        (μ := μ) (m := MeasurableSpace.comap X inferInstance) (f := f) (g := g)
        hf.stronglyMeasurable hfg hg
    refine hp.trans ?_
    filter_upwards [hcond] with ω hω
    simp [hω]
  have hEW_cond (k : Fin n) (r : Fin p) :
      μ[fun ω => E ω k * W ω r | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => (0 : ℝ) := by
    simpa [mul_comm] using hWE_cond r k
  have cond_A (i j r s : Fin p) :
      μ[fun ω => (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => (A ω i r * SigmaMat i j * A ω j s) *
            (if r = s then alphaSq / (p : ℝ) else 0) := by
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => A ω i r * SigmaMat i j * A ω j s) :=
      ((hA_meas_SigmaX i r).mul measurable_const).mul (hA_meas_SigmaX j s)
    have hfg : Integrable
        (fun ω => (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s)) μ := by
      refine integrable_coeff_mul (hWW_int r s) hf
        (c := |C| * |SigmaMat i j| * |C|) ?_
      intro ω
      rw [abs_mul, abs_mul]
      calc
        |A ω i r| * |SigmaMat i j| * |A ω j s|
            ≤ |C| * |SigmaMat i j| * |A ω j s| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hA_abs_le ω i r) (abs_nonneg _))
                (abs_nonneg _)
        _ ≤ |C| * |SigmaMat i j| * |C| := by
              exact mul_le_mul_of_nonneg_left (hA_abs_le ω j s)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact cond_coeff_mul_const hf hfg (hWW_int r s) _ (hWW_cond' r s)
  have cond_B (i j : Fin p) (k l : Fin n) :
      μ[fun ω => (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => (B ω i k * SigmaMat i j * B ω j l) *
            (if k = l then (1 : ℝ) else 0) := by
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => B ω i k * SigmaMat i j * B ω j l) :=
      ((hB_meas_SigmaX i k).mul measurable_const).mul (hB_meas_SigmaX j l)
    have hfg : Integrable
        (fun ω => (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l)) μ := by
      refine integrable_coeff_mul (hEE_int k l) hf
        (c := |C| * |SigmaMat i j| * |C|) ?_
      intro ω
      rw [abs_mul, abs_mul]
      calc
        |B ω i k| * |SigmaMat i j| * |B ω j l|
            ≤ |C| * |SigmaMat i j| * |B ω j l| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hB_abs_le ω i k) (abs_nonneg _))
                (abs_nonneg _)
        _ ≤ |C| * |SigmaMat i j| * |C| := by
              exact mul_le_mul_of_nonneg_left (hB_abs_le ω j l)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact cond_coeff_mul_const hf hfg (hEE_int k l) _ (hEE_cond' k l)
  have cond_AB (i j r : Fin p) (k : Fin n) :
      μ[fun ω => (A ω i r * SigmaMat i j * B ω j k) * (W ω r * E ω k) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => (A ω i r * SigmaMat i j * B ω j k) * (0 : ℝ) := by
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => A ω i r * SigmaMat i j * B ω j k) :=
      ((hA_meas_SigmaX i r).mul measurable_const).mul (hB_meas_SigmaX j k)
    have hfg : Integrable
        (fun ω => (A ω i r * SigmaMat i j * B ω j k) * (W ω r * E ω k)) μ := by
      refine integrable_coeff_mul (hWE_int r k) hf
        (c := |C| * |SigmaMat i j| * |C|) ?_
      intro ω
      rw [abs_mul, abs_mul]
      calc
        |A ω i r| * |SigmaMat i j| * |B ω j k|
            ≤ |C| * |SigmaMat i j| * |B ω j k| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hA_abs_le ω i r) (abs_nonneg _))
                (abs_nonneg _)
        _ ≤ |C| * |SigmaMat i j| * |C| := by
              exact mul_le_mul_of_nonneg_left (hB_abs_le ω j k)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact cond_coeff_mul_const hf hfg (hWE_int r k) 0 (hWE_cond r k)
  have cond_BA (i j : Fin p) (k : Fin n) (r : Fin p) :
      μ[fun ω => (B ω i k * SigmaMat i j * A ω j r) * (E ω k * W ω r) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => (B ω i k * SigmaMat i j * A ω j r) * (0 : ℝ) := by
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => B ω i k * SigmaMat i j * A ω j r) :=
      ((hB_meas_SigmaX i k).mul measurable_const).mul (hA_meas_SigmaX j r)
    have hfg : Integrable
        (fun ω => (B ω i k * SigmaMat i j * A ω j r) * (E ω k * W ω r)) μ := by
      refine integrable_coeff_mul (hEW_int k r) hf
        (c := |C| * |SigmaMat i j| * |C|) ?_
      intro ω
      rw [abs_mul, abs_mul]
      calc
        |B ω i k| * |SigmaMat i j| * |A ω j r|
            ≤ |C| * |SigmaMat i j| * |A ω j r| := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hB_abs_le ω i k) (abs_nonneg _))
                (abs_nonneg _)
        _ ≤ |C| * |SigmaMat i j| * |C| := by
              exact mul_le_mul_of_nonneg_left (hA_abs_le ω j r)
                (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    exact cond_coeff_mul_const hf hfg (hEW_int k r) 0 (hEW_cond k r)
  have hInner (ω : Ω) (i j : Fin p) :
      (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) i *
        SigmaMat i j *
        (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) j
      = (∑ s : Fin p, ∑ r : Fin p,
            (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s))
        + (∑ s : Fin p, ∑ k : Fin n,
            (B ω i k * SigmaMat i j * A ω j s) * (E ω k * W ω s))
        + (∑ l : Fin n, ∑ r : Fin p,
            (A ω i r * SigmaMat i j * B ω j l) * (W ω r * E ω l))
        + (∑ l : Fin n, ∑ k : Fin n,
            (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l)) := by
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_mul, add_mul, mul_add, mul_assoc]
    ring_nf
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hF_decomp :
      (fun ω =>
        ∑ i : Fin p, ∑ j : Fin p,
          (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) i *
            SigmaMat i j *
            (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) j)
      = fun ω =>
          (∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ r : Fin p,
              (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s))
            + (∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ k : Fin n,
              (B ω i k * SigmaMat i j * A ω j s) * (E ω k * W ω s))
            + (∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ r : Fin p,
              (A ω i r * SigmaMat i j * B ω j l) * (W ω r * E ω l))
            + (∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ k : Fin n,
              (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l)) := by
    funext ω
    calc
      ∑ i : Fin p, ∑ j : Fin p,
          (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) i *
            SigmaMat i j *
            (Matrix.mulVec (A ω) (W ω) + Matrix.mulVec (B ω) (E ω)) j
        = ∑ i : Fin p, ∑ j : Fin p,
            ((∑ s : Fin p, ∑ r : Fin p,
                (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s))
              + (∑ s : Fin p, ∑ k : Fin n,
                (B ω i k * SigmaMat i j * A ω j s) * (E ω k * W ω s))
              + (∑ l : Fin n, ∑ r : Fin p,
                (A ω i r * SigmaMat i j * B ω j l) * (W ω r * E ω l))
              + (∑ l : Fin n, ∑ k : Fin n,
                (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l))) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          exact hInner ω i j
      _ = (∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ r : Fin p,
              (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s))
            + (∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ k : Fin n,
              (B ω i k * SigmaMat i j * A ω j s) * (E ω k * W ω s))
            + (∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ r : Fin p,
              (A ω i r * SigmaMat i j * B ω j l) * (W ω r * E ω l))
            + (∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ k : Fin n,
              (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l)) := by
          simp only [Finset.sum_add_distrib]
  let ιA := (Fin p × Fin p) × (Fin p × Fin p)
  let ιBA := (Fin p × Fin p) × (Fin p × Fin n)
  let ιAB := (Fin p × Fin p) × (Fin n × Fin p)
  let ιB := (Fin p × Fin p) × (Fin n × Fin n)
  let cA : ιA → Ω → ℝ := fun t ω =>
    A ω t.1.1 t.2.2 * SigmaMat t.1.1 t.1.2 * A ω t.1.2 t.2.1
  let gA : ιA → Ω → ℝ := fun t ω => W ω t.2.2 * W ω t.2.1
  let cBA : ιBA → Ω → ℝ := fun t ω =>
    B ω t.1.1 t.2.2 * SigmaMat t.1.1 t.1.2 * A ω t.1.2 t.2.1
  let gBA : ιBA → Ω → ℝ := fun t ω => E ω t.2.2 * W ω t.2.1
  let cAB : ιAB → Ω → ℝ := fun t ω =>
    A ω t.1.1 t.2.2 * SigmaMat t.1.1 t.1.2 * B ω t.1.2 t.2.1
  let gAB : ιAB → Ω → ℝ := fun t ω => W ω t.2.2 * E ω t.2.1
  let cB : ιB → Ω → ℝ := fun t ω =>
    B ω t.1.1 t.2.2 * SigmaMat t.1.1 t.1.2 * B ω t.1.2 t.2.1
  let gB : ιB → Ω → ℝ := fun t ω => E ω t.2.2 * E ω t.2.1
  have hA_flat :
      (fun ω => ∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ r : Fin p,
          (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s))
        = fun ω => ∑ t : ιA, cA t ω * gA t ω := by
    funext ω
    dsimp [ιA, cA, gA]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  have hBA_flat :
      (fun ω => ∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ k : Fin n,
          (B ω i k * SigmaMat i j * A ω j s) * (E ω k * W ω s))
        = fun ω => ∑ t : ιBA, cBA t ω * gBA t ω := by
    funext ω
    dsimp [ιBA, cBA, gBA]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  have hAB_flat :
      (fun ω => ∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ r : Fin p,
          (A ω i r * SigmaMat i j * B ω j l) * (W ω r * E ω l))
        = fun ω => ∑ t : ιAB, cAB t ω * gAB t ω := by
    funext ω
    dsimp [ιAB, cAB, gAB]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  have hB_flat :
      (fun ω => ∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ k : Fin n,
          (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l))
        = fun ω => ∑ t : ιB, cB t ω * gB t ω := by
    funext ω
    dsimp [ιB, cB, gB]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
  have abs_mul_mid_le (x z y : ℝ) (hx : |x| ≤ |C|) (hy : |y| ≤ |C|) :
      |x * z * y| ≤ |C| * |z| * |C| := by
    rw [abs_mul, abs_mul]
    calc
      |x| * |z| * |y|
          ≤ |C| * |z| * |y| := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hx (abs_nonneg _)) (abs_nonneg _)
      _ ≤ |C| * |z| * |C| := by
            exact mul_le_mul_of_nonneg_left hy
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have int_A (t : ιA) : Integrable (fun ω => cA t ω * gA t ω) μ := by
    rcases t with ⟨⟨i, j⟩, ⟨s, r⟩⟩
    dsimp [cA, gA]
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => A ω i r * SigmaMat i j * A ω j s) :=
      ((hA_meas_SigmaX i r).mul measurable_const).mul (hA_meas_SigmaX j s)
    refine integrable_coeff_mul (hWW_int r s) hf
      (c := |C| * |SigmaMat i j| * |C|) ?_
    intro ω
    exact abs_mul_mid_le _ _ _ (hA_abs_le ω i r) (hA_abs_le ω j s)
  have int_BA (t : ιBA) : Integrable (fun ω => cBA t ω * gBA t ω) μ := by
    rcases t with ⟨⟨i, j⟩, ⟨s, k⟩⟩
    dsimp [cBA, gBA]
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => B ω i k * SigmaMat i j * A ω j s) :=
      ((hB_meas_SigmaX i k).mul measurable_const).mul (hA_meas_SigmaX j s)
    refine integrable_coeff_mul (hEW_int k s) hf
      (c := |C| * |SigmaMat i j| * |C|) ?_
    intro ω
    exact abs_mul_mid_le _ _ _ (hB_abs_le ω i k) (hA_abs_le ω j s)
  have int_AB (t : ιAB) : Integrable (fun ω => cAB t ω * gAB t ω) μ := by
    rcases t with ⟨⟨i, j⟩, ⟨l, r⟩⟩
    dsimp [cAB, gAB]
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => A ω i r * SigmaMat i j * B ω j l) :=
      ((hA_meas_SigmaX i r).mul measurable_const).mul (hB_meas_SigmaX j l)
    refine integrable_coeff_mul (hWE_int r l) hf
      (c := |C| * |SigmaMat i j| * |C|) ?_
    intro ω
    exact abs_mul_mid_le _ _ _ (hA_abs_le ω i r) (hB_abs_le ω j l)
  have int_B (t : ιB) : Integrable (fun ω => cB t ω * gB t ω) μ := by
    rcases t with ⟨⟨i, j⟩, ⟨l, k⟩⟩
    dsimp [cB, gB]
    have hf : @Measurable Ω ℝ (MeasurableSpace.comap X inferInstance) inferInstance
        (fun ω => B ω i k * SigmaMat i j * B ω j l) :=
      ((hB_meas_SigmaX i k).mul measurable_const).mul (hB_meas_SigmaX j l)
    refine integrable_coeff_mul (hEE_int k l) hf
      (c := |C| * |SigmaMat i j| * |C|) ?_
    intro ω
    exact abs_mul_mid_le _ _ _ (hB_abs_le ω i k) (hB_abs_le ω j l)
  have condExp_sum_eq {ι : Type} [Fintype ι]
      (h r : ι → Ω → ℝ)
      (hi : ∀ t : ι, Integrable (h t) μ)
      (he : ∀ t : ι,
        μ[h t | MeasurableSpace.comap X inferInstance] =ᵐ[μ] r t) :
      μ[(fun ω => ∑ t : ι, h t ω) | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => ∑ t : ι, r t ω := by
    have hsum :=
      MeasureTheory.condExp_finset_sum
        (μ := μ) (m := MeasurableSpace.comap X inferInstance)
        (s := Finset.univ) (f := h) (fun t _ => hi t)
    have hbase :
        μ[(fun ω => ∑ t : ι, h t ω) | MeasurableSpace.comap X inferInstance]
          =ᵐ[μ] fun ω => ∑ t : ι, μ[h t | MeasurableSpace.comap X inferInstance] ω := by
      have hleft : (fun ω => ∑ t : ι, h t ω) = (∑ t : ι, h t) := by
        funext ω
        simp [Finset.sum_apply]
      have hright :
          (fun ω => ∑ t : ι, μ[h t | MeasurableSpace.comap X inferInstance] ω)
            = (∑ t : ι, μ[h t | MeasurableSpace.comap X inferInstance]) := by
        funext ω
        simp [Finset.sum_apply]
      rw [hleft, hright]
      exact hsum
    refine hbase.trans ?_
    have hall_fin :
        ∀ᵐ ω ∂μ, ∀ t ∈ (Finset.univ : Finset ι),
          μ[h t | MeasurableSpace.comap X inferInstance] ω = r t ω :=
      (Finset.eventually_all (Finset.univ : Finset ι)
        (l := ae μ)
        (p := fun t ω =>
          μ[h t | MeasurableSpace.comap X inferInstance] ω = r t ω)).mpr
        (fun t _ => he t)
    have hall :
        ∀ᵐ ω ∂μ, ∀ t : ι,
          μ[h t | MeasurableSpace.comap X inferInstance] ω = r t ω := by
      simpa using hall_fin
    filter_upwards [hall] with ω hω
    exact Finset.sum_congr rfl (fun t _ => hω t)
  have cond_SA :
      μ[(fun ω => ∑ t : ιA, cA t ω * gA t ω) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => ∑ t : ιA,
          cA t ω * (if t.2.2 = t.2.1 then alphaSq / (p : ℝ) else 0) := by
    refine condExp_sum_eq (ι := ιA)
      (h := fun t ω => cA t ω * gA t ω)
      (r := fun t ω => cA t ω * (if t.2.2 = t.2.1 then alphaSq / (p : ℝ) else 0))
      int_A ?_
    intro t
    rcases t with ⟨⟨i, j⟩, ⟨s, r⟩⟩
    dsimp [cA, gA]
    exact cond_A i j r s
  have cond_SBA :
      μ[(fun ω => ∑ t : ιBA, cBA t ω * gBA t ω) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => ∑ t : ιBA, cBA t ω * (0 : ℝ) := by
    refine condExp_sum_eq (ι := ιBA)
      (h := fun t ω => cBA t ω * gBA t ω)
      (r := fun t ω => cBA t ω * (0 : ℝ))
      int_BA ?_
    intro t
    rcases t with ⟨⟨i, j⟩, ⟨s, k⟩⟩
    dsimp [cBA, gBA]
    exact cond_BA i j k s
  have cond_SAB :
      μ[(fun ω => ∑ t : ιAB, cAB t ω * gAB t ω) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => ∑ t : ιAB, cAB t ω * (0 : ℝ) := by
    refine condExp_sum_eq (ι := ιAB)
      (h := fun t ω => cAB t ω * gAB t ω)
      (r := fun t ω => cAB t ω * (0 : ℝ))
      int_AB ?_
    intro t
    rcases t with ⟨⟨i, j⟩, ⟨l, r⟩⟩
    dsimp [cAB, gAB]
    exact cond_AB i j r l
  have cond_SB :
      μ[(fun ω => ∑ t : ιB, cB t ω * gB t ω) |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => ∑ t : ιB,
          cB t ω * (if t.2.2 = t.2.1 then (1 : ℝ) else 0) := by
    refine condExp_sum_eq (ι := ιB)
      (h := fun t ω => cB t ω * gB t ω)
      (r := fun t ω => cB t ω * (if t.2.2 = t.2.1 then (1 : ℝ) else 0))
      int_B ?_
    intro t
    rcases t with ⟨⟨i, j⟩, ⟨l, k⟩⟩
    dsimp [cB, gB]
    exact cond_B i j k l
  have traceA_eq (ω : Ω) :
      Matrix.trace ((A ω).transpose * SigmaMat * A ω)
        = ∑ i : Fin p, ∑ j : Fin p, ∑ r : Fin p,
            A ω i r * SigmaMat i j * A ω j r := by
    have h0 :
        Matrix.trace ((A ω).transpose * SigmaMat * A ω)
          = ∑ r : Fin p, ∑ j : Fin p, ∑ i : Fin p,
              A ω i r * SigmaMat i j * A ω j r := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
    calc
      Matrix.trace ((A ω).transpose * SigmaMat * A ω)
          = ∑ r : Fin p, ∑ j : Fin p, ∑ i : Fin p,
              A ω i r * SigmaMat i j * A ω j r := h0
      _ = ∑ r : Fin p, ∑ i : Fin p, ∑ j : Fin p,
              A ω i r * SigmaMat i j * A ω j r := by
          refine Finset.sum_congr rfl ?_
          intro r _
          exact Finset.sum_comm
      _ = ∑ i : Fin p, ∑ r : Fin p, ∑ j : Fin p,
              A ω i r * SigmaMat i j * A ω j r := Finset.sum_comm
      _ = ∑ i : Fin p, ∑ j : Fin p, ∑ r : Fin p,
              A ω i r * SigmaMat i j * A ω j r := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact Finset.sum_comm
  have traceB_eq (ω : Ω) :
      Matrix.trace ((B ω).transpose * SigmaMat * B ω)
        = ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin n,
            B ω i k * SigmaMat i j * B ω j k := by
    have h0 :
        Matrix.trace ((B ω).transpose * SigmaMat * B ω)
          = ∑ k : Fin n, ∑ j : Fin p, ∑ i : Fin p,
              B ω i k * SigmaMat i j * B ω j k := by
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul]
    calc
      Matrix.trace ((B ω).transpose * SigmaMat * B ω)
          = ∑ k : Fin n, ∑ j : Fin p, ∑ i : Fin p,
              B ω i k * SigmaMat i j * B ω j k := h0
      _ = ∑ k : Fin n, ∑ i : Fin p, ∑ j : Fin p,
              B ω i k * SigmaMat i j * B ω j k := by
          refine Finset.sum_congr rfl ?_
          intro k _
          exact Finset.sum_comm
      _ = ∑ i : Fin p, ∑ k : Fin n, ∑ j : Fin p,
              B ω i k * SigmaMat i j * B ω j k :=
          Finset.sum_comm (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (Fin p)))
            (f := fun k i => ∑ j : Fin p, B ω i k * SigmaMat i j * B ω j k)
      _ = ∑ i : Fin p, ∑ j : Fin p, ∑ k : Fin n,
          B ω i k * SigmaMat i j * B ω j k := by
          refine Finset.sum_congr rfl ?_
          intro i _
          exact Finset.sum_comm
  have rhsSA_eq :
      (fun ω => ∑ t : ιA, cA t ω *
          (if t.2.2 = t.2.1 then alphaSq / (p : ℝ) else 0))
        = fun ω => (alphaSq / (p : ℝ)) *
            Matrix.trace ((A ω).transpose * SigmaMat * A ω) := by
    funext ω
    dsimp [cA]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hrow : ∀ (i j : Fin p),
        (∑ s : Fin p, ∑ r : Fin p,
          (A ω i r * SigmaMat i j * A ω j s) *
            (if r = s then alphaSq / (p : ℝ) else 0))
        = ∑ s : Fin p,
            (A ω i s * SigmaMat i j * A ω j s) * (alphaSq / (p : ℝ)) := by
      intro i j
      refine Finset.sum_congr rfl ?_
      intro s _
      have hinner :
          (∑ r : Fin p,
            (A ω i r * SigmaMat i j * A ω j s) *
              (if r = s then alphaSq / (p : ℝ) else 0))
          = ∑ r : Fin p,
              (if r = s then
                (A ω i r * SigmaMat i j * A ω j s) *
                  (alphaSq / (p : ℝ)) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro r _
        split_ifs <;> simp
      rw [hinner, Finset.sum_ite_eq']
      simp
    simp_rw [hrow]
    rw [traceA_eq ω]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    refine Finset.sum_congr rfl ?_
    intro j _
    refine Finset.sum_congr rfl ?_
    intro r _
    ring
  have rhsSB_eq :
      (fun ω => ∑ t : ιB, cB t ω *
          (if t.2.2 = t.2.1 then (1 : ℝ) else 0))
        = fun ω => Matrix.trace ((B ω).transpose * SigmaMat * B ω) := by
    funext ω
    dsimp [cB]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hrow : ∀ (i j : Fin p),
        (∑ l : Fin n, ∑ k : Fin n,
          (B ω i k * SigmaMat i j * B ω j l) *
            (if k = l then (1 : ℝ) else 0))
        = ∑ l : Fin n, (B ω i l * SigmaMat i j * B ω j l) := by
      intro i j
      refine Finset.sum_congr rfl ?_
      intro l _
      have hinner :
          (∑ k : Fin n,
            (B ω i k * SigmaMat i j * B ω j l) *
              (if k = l then (1 : ℝ) else 0))
          = ∑ k : Fin n,
              (if k = l then (B ω i k * SigmaMat i j * B ω j l) * (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        split_ifs <;> simp
      rw [hinner, Finset.sum_ite_eq']
      simp
    simp_rw [hrow]
    rw [traceB_eq ω]
  have rhsSBA_eq :
      (fun ω => ∑ t : ιBA, cBA t ω * (0 : ℝ)) = fun _ => (0 : ℝ) := by
    funext ω
    simp
  have rhsSAB_eq :
      (fun ω => ∑ t : ιAB, cAB t ω * (0 : ℝ)) = fun _ => (0 : ℝ) := by
    funext ω
    simp
  let SAfun : Ω → ℝ := fun ω => ∑ t : ιA, cA t ω * gA t ω
  let SBAfun : Ω → ℝ := fun ω => ∑ t : ιBA, cBA t ω * gBA t ω
  let SABfun : Ω → ℝ := fun ω => ∑ t : ιAB, cAB t ω * gAB t ω
  let SBfun : Ω → ℝ := fun ω => ∑ t : ιB, cB t ω * gB t ω
  have cond_SA' :
      μ[SAfun | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => (alphaSq / (p : ℝ)) *
            Matrix.trace ((A ω).transpose * SigmaMat * A ω) := by
    rw [← rhsSA_eq]
    exact cond_SA
  have cond_SBA' :
      μ[SBAfun | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => (0 : ℝ) := by
    rw [← rhsSBA_eq]
    exact cond_SBA
  have cond_SAB' :
      μ[SABfun | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun _ => (0 : ℝ) := by
    rw [← rhsSAB_eq]
    exact cond_SAB
  have cond_SB' :
      μ[SBfun | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] fun ω => Matrix.trace ((B ω).transpose * SigmaMat * B ω) := by
    rw [← rhsSB_eq]
    exact cond_SB
  have int_SA : Integrable SAfun μ := by
    simpa [SAfun] using
      (MeasureTheory.integrable_finset_sum (μ := μ)
        (s := (Finset.univ : Finset ιA))
        (f := fun t ω => cA t ω * gA t ω)
        (fun t _ => int_A t))
  have int_SBA : Integrable SBAfun μ := by
    simpa [SBAfun] using
      (MeasureTheory.integrable_finset_sum (μ := μ)
        (s := (Finset.univ : Finset ιBA))
        (f := fun t ω => cBA t ω * gBA t ω)
        (fun t _ => int_BA t))
  have int_SAB : Integrable SABfun μ := by
    simpa [SABfun] using
      (MeasureTheory.integrable_finset_sum (μ := μ)
        (s := (Finset.univ : Finset ιAB))
        (f := fun t ω => cAB t ω * gAB t ω)
        (fun t _ => int_AB t))
  have int_SB : Integrable SBfun μ := by
    simpa [SBfun] using
      (MeasureTheory.integrable_finset_sum (μ := μ)
        (s := (Finset.univ : Finset ιB))
        (f := fun t ω => cB t ω * gB t ω)
        (fun t _ => int_B t))
  have hF_flat :
      (fun ω =>
        (∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ r : Fin p,
            (A ω i r * SigmaMat i j * A ω j s) * (W ω r * W ω s))
          + (∑ i : Fin p, ∑ j : Fin p, ∑ s : Fin p, ∑ k : Fin n,
            (B ω i k * SigmaMat i j * A ω j s) * (E ω k * W ω s))
          + (∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ r : Fin p,
            (A ω i r * SigmaMat i j * B ω j l) * (W ω r * E ω l))
          + (∑ i : Fin p, ∑ j : Fin p, ∑ l : Fin n, ∑ k : Fin n,
            (B ω i k * SigmaMat i j * B ω j l) * (E ω k * E ω l)))
        = SAfun + SBAfun + SABfun + SBfun := by
    funext ω
    simp only [Pi.add_apply]
    dsimp [SAfun, SBAfun, SABfun, SBfun]
    rw [← congrFun hA_flat ω, ← congrFun hBA_flat ω,
      ← congrFun hAB_flat ω, ← congrFun hB_flat ω]
  have hc1 :
      μ[SAfun + SBAfun | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] μ[SAfun | MeasurableSpace.comap X inferInstance] +
          μ[SBAfun | MeasurableSpace.comap X inferInstance] :=
    MeasureTheory.condExp_add (μ := μ) (f := SAfun) (g := SBAfun)
      int_SA int_SBA (MeasurableSpace.comap X inferInstance)
  have hc2 :
      μ[(SAfun + SBAfun) + SABfun | MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] μ[SAfun + SBAfun | MeasurableSpace.comap X inferInstance] +
          μ[SABfun | MeasurableSpace.comap X inferInstance] :=
    MeasureTheory.condExp_add (μ := μ) (f := SAfun + SBAfun) (g := SABfun)
      (int_SA.add int_SBA) int_SAB (MeasurableSpace.comap X inferInstance)
  have hc3 :
      μ[((SAfun + SBAfun) + SABfun) + SBfun |
          MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] μ[((SAfun + SBAfun) + SABfun) |
            MeasurableSpace.comap X inferInstance] +
          μ[SBfun | MeasurableSpace.comap X inferInstance] :=
    MeasureTheory.condExp_add (μ := μ) (f := (SAfun + SBAfun) + SABfun)
      (g := SBfun) ((int_SA.add int_SBA).add int_SAB) int_SB
      (MeasurableSpace.comap X inferInstance)
  rw [hF_decomp, hF_flat]
  calc
    μ[((SAfun + SBAfun) + SABfun) + SBfun |
        MeasurableSpace.comap X inferInstance]
        =ᵐ[μ] μ[((SAfun + SBAfun) + SABfun) |
            MeasurableSpace.comap X inferInstance] +
          μ[SBfun | MeasurableSpace.comap X inferInstance] := hc3
    _ =ᵐ[μ] (μ[SAfun + SBAfun | MeasurableSpace.comap X inferInstance] +
          μ[SABfun | MeasurableSpace.comap X inferInstance]) +
          μ[SBfun | MeasurableSpace.comap X inferInstance] :=
        Filter.EventuallyEq.add hc2 Filter.EventuallyEq.rfl
    _ =ᵐ[μ] ((μ[SAfun | MeasurableSpace.comap X inferInstance] +
          μ[SBAfun | MeasurableSpace.comap X inferInstance]) +
          μ[SABfun | MeasurableSpace.comap X inferInstance]) +
          μ[SBfun | MeasurableSpace.comap X inferInstance] :=
        Filter.EventuallyEq.add
          (Filter.EventuallyEq.add hc1 Filter.EventuallyEq.rfl)
          Filter.EventuallyEq.rfl
    _ =ᵐ[μ] (((fun ω => (alphaSq / (p : ℝ)) *
            Matrix.trace ((A ω).transpose * SigmaMat * A ω)) +
          (fun _ : Ω => (0 : ℝ))) + (fun _ : Ω => (0 : ℝ))) +
          (fun ω => Matrix.trace ((B ω).transpose * SigmaMat * B ω)) :=
        Filter.EventuallyEq.add
          (Filter.EventuallyEq.add
            (Filter.EventuallyEq.add cond_SA' cond_SBA')
            cond_SAB')
          cond_SB'
    _ =ᵐ[μ] fun ω =>
        (alphaSq / (p : ℝ)) *
            Matrix.trace ((A ω).transpose * SigmaMat * A ω) +
          Matrix.trace ((B ω).transpose * SigmaMat * B ω) := by
        filter_upwards with ω
        simp
  /- @proof-region region.target-node.session.912b1e4048812857 end -/

end Statlib.Imported

