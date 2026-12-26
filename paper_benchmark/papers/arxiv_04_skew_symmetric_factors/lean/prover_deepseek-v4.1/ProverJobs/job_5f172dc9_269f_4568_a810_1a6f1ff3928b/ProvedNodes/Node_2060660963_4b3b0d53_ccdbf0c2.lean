import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Vocabulary
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open Classical

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory

set_option autoImplicit false in
theorem semicircular_det_zero_structure_4b3b0d53 : ∀ (r : ℕ) (τ : Fin r → ℝ)
    (hτ_pos : ∀ q : Fin r, 0 < τ q)
    (hτ_anti : Antitone τ),
    let msc : ℂ → ℂ := fun z =>
      ∫ x : ℝ, (((x : ℂ) - z)⁻¹) ∂
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure
    let F : ℂ → ℂ := fun z =>
      ∏ q : Fin r,
        (1 + (τ q : ℂ) * msc z) * (1 - (τ q : ℂ) * msc z)
    (∀ z : ℝ, 2 < z →
      (F (z : ℂ) = 0 ↔
        ∃ q : Fin r, 1 < τ q ∧ z = τ q + (τ q)⁻¹)) ∧
    (∀ q : Fin r, 1 < τ q →
      analyticOrderAt F (((τ q + (τ q)⁻¹ : ℝ) : ℂ)) =
        ((Finset.univ.filter (fun q' : Fin r => τ q' = τ q)).card : ℕ∞)) := by
  /- @proof-region region.target-node.session.27377b5878c589d4 begin -/
  intro r τ hτ_pos hτ_anti
  let msc : ℂ → ℂ := fun z =>
    ∫ x : ℝ, (((x : ℂ) - z)⁻¹) ∂
      Statlib.RandomMatrix.Vocabulary.semicircleMeasure
  let F : ℂ → ℂ := fun z =>
    ∏ q : Fin r,
      (1 + (τ q : ℂ) * msc z) * (1 - (τ q : ℂ) * msc z)
  change (∀ z : ℝ, 2 < z →
      (F (z : ℂ) = 0 ↔
        ∃ q : Fin r, 1 < τ q ∧ z = τ q + (τ q)⁻¹)) ∧
    (∀ q : Fin r, 1 < τ q →
      analyticOrderAt F (((τ q + (τ q)⁻¹ : ℝ) : ℂ)) =
        ((Finset.univ.filter (fun q' : Fin r => τ q' = τ q)).card : ℕ∞))
  have hmsc_real : ∀ z : ℝ, 2 < z →
      msc (z : ℂ) = (((Real.sqrt (z ^ 2 - 4) - z) / 2 : ℝ) : ℂ) := by
    intro z hz
    dsimp [msc]
    have hpoint : ∀ x : ℝ, (((x : ℂ) - (z : ℂ))⁻¹) =
        (-((z - x : ℝ)⁻¹ : ℝ) : ℂ) := by
      intro x
      have hzx : (x : ℂ) - (z : ℂ) = -((z - x : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hzx, inv_neg]
      norm_cast
    calc
      (∫ x : ℝ, (((x : ℂ) - (z : ℂ))⁻¹) ∂
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure)
          = ∫ x : ℝ, (-((z - x : ℝ)⁻¹ : ℝ) : ℂ) ∂
              Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
            apply integral_congr_ae
            filter_upwards with x
            exact hpoint x
      _ = -(∫ x : ℝ, (((z - x : ℝ)⁻¹ : ℝ) : ℂ) ∂
              Statlib.RandomMatrix.Vocabulary.semicircleMeasure) := by
            rw [integral_neg]
      _ = -(↑(∫ x : ℝ, (z - x)⁻¹ ∂
              Statlib.RandomMatrix.Vocabulary.semicircleMeasure) : ℂ) := by
            rw [integral_complex_ofReal]
      _ = -(↑((z - Real.sqrt (z ^ 2 - 4)) / 2) : ℂ) := by
            rw [Statlib.RandomMatrix.Wigner.Spiked.integral_inv_sub_semicircleMeasure z hz]
      _ = ↑((Real.sqrt (z ^ 2 - 4) - z) / 2) := by
            rw [← Complex.ofReal_neg]
            congr 1
            ring
  constructor
  · intro z hz
    set mreal : ℝ := (Real.sqrt (z ^ 2 - 4) - z) / 2 with hmreal
    have hm_neg : mreal < 0 := by
      rw [hmreal]
      have hsqrt_lt : Real.sqrt (z ^ 2 - 4) < z := by
        have hlt := Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ z ^ 2 - 4 by nlinarith)
          (show z ^ 2 - 4 < z ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (show (0 : ℝ) ≤ z by linarith)] at hlt
      linarith
    have hmsc_mreal : msc (z : ℂ) = (mreal : ℂ) := by
      rw [hmreal]
      exact hmsc_real z hz
    have hsec_nonzero : ∀ q : Fin r,
        (1 - (τ q : ℂ) * msc (z : ℂ)) ≠ 0 := by
      intro q
      have hreal : (1 - (τ q : ℂ) * msc (z : ℂ)) =
          ((1 - τ q * mreal : ℝ) : ℂ) := by
        rw [hmsc_mreal]
        push_cast
        ring
      have hpos : 0 < 1 - τ q * mreal := by
        have hmul : τ q * mreal < 0 :=
          mul_neg_of_pos_of_neg (hτ_pos q) hm_neg
        linarith
      rw [hreal]
      exact_mod_cast (ne_of_gt hpos)
    have hfactor : ∀ q : Fin r,
        (1 + (τ q : ℂ) * msc (z : ℂ) = 0 ↔
          1 < τ q ∧ z = τ q + (τ q)⁻¹) := by
      intro q
      have hreal : (1 + (τ q : ℂ) * msc (z : ℂ)) =
          ((1 + τ q * mreal : ℝ) : ℂ) := by
        rw [hmsc_mreal]
        push_cast
        ring
      rw [hreal, show ((1 + τ q * mreal : ℝ) : ℂ) = 0 ↔
          1 + τ q * mreal = 0 from Complex.ofReal_eq_zero]
      constructor
      · intro h1
        have hτne : τ q ≠ 0 := (hτ_pos q).ne'
        have hm_eq : mreal = -(τ q)⁻¹ := by
          have hτm : τ q * mreal = -1 := by linarith
          field_simp [hτne]
          linarith
        have hs_eq : Real.sqrt (z ^ 2 - 4) = z - 2 / τ q := by
          have htwo : Real.sqrt (z ^ 2 - 4) - z = 2 * mreal := by
            rw [hmreal]
            ring
          have htau : 2 * mreal = -(2 / τ q) := by
            rw [hm_eq]
            ring
          linarith
        have hnonneg_rhs : 0 ≤ z - 2 / τ q := by
          rw [← hs_eq]
          exact Real.sqrt_nonneg _
        have hsq : (z - 2 / τ q) ^ 2 = z ^ 2 - 4 := by
          rw [← hs_eq]
          exact Real.sq_sqrt (by nlinarith)
        have hzeq : z * τ q = (τ q) ^ 2 + 1 := by
          field_simp [hτne] at hsq
          ring_nf at hsq
          nlinarith
        have hzval : z = τ q + (τ q)⁻¹ := by
          field_simp [hτne]
          linarith
        have hle_div : 2 / τ q ≤ τ q + (τ q)⁻¹ := by
          simpa [hzval] using hnonneg_rhs
        have h2 : 2 ≤ (τ q + (τ q)⁻¹) * τ q :=
          (div_le_iff₀ (hτ_pos q)).mp hle_div
        have hinv : τ q * (τ q)⁻¹ = 1 := mul_inv_cancel₀ hτne
        have hsq_ge : 1 ≤ (τ q) ^ 2 := by
          nlinarith
        have hτge1 : 1 ≤ τ q := by
          by_contra hlt
          push_neg at hlt
          nlinarith [hτ_pos q]
        have hτne1 : τ q ≠ 1 := by
          intro hτ1
          have hz2 : z = 2 := by
            calc
              z = τ q + (τ q)⁻¹ := hzval
              _ = 2 := by rw [hτ1]; norm_num
          linarith
        exact ⟨lt_of_le_of_ne hτge1 (Ne.symm hτne1), hzval⟩
      · rintro ⟨hτ1, hzval⟩
        have hτne : τ q ≠ 0 := (hτ_pos q).ne'
        have hsqrt_eq : Real.sqrt (z ^ 2 - 4) = τ q - (τ q)⁻¹ := by
          rw [hzval]
          have hnonneg : 0 ≤ τ q - (τ q)⁻¹ := by
            have hinv_lt : (τ q)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ1
            linarith
          have hsq : (τ q + (τ q)⁻¹) ^ 2 - 4 =
              (τ q - (τ q)⁻¹) ^ 2 := by
            field_simp [hτne]
            ring
          rw [hsq, Real.sqrt_sq hnonneg]
        have hmreal_eq : mreal = -(τ q)⁻¹ := by
          rw [hmreal, hsqrt_eq, hzval]
          field_simp [hτne]
          ring
        rw [hmreal_eq, mul_neg, mul_inv_cancel₀ hτne]
        norm_num
    have hprod : F (z : ℂ) = 0 ↔
        ∃ q : Fin r, 1 + (τ q : ℂ) * msc (z : ℂ) = 0 := by
      dsimp [F]
      rw [Finset.prod_eq_zero_iff]
      simp_rw [mul_eq_zero]
      constructor
      · rintro ⟨q, -, hq | hq⟩
        · exact ⟨q, hq⟩
        · exact absurd hq (hsec_nonzero q)
      · rintro ⟨q, hq⟩
        exact ⟨q, Finset.mem_univ q, Or.inl hq⟩
    rw [hprod]
    constructor
    · rintro ⟨q, hq⟩
      exact ⟨q, (hfactor q).mp hq⟩
    · rintro ⟨q, hq⟩
      exact ⟨q, (hfactor q).mpr hq⟩
  · intro q hτq
    set τ0 : ℝ := τ q with hτ0
    set ρ : ℝ := τ q + (τ q)⁻¹ with hρdef
    set z0 : ℂ := (ρ : ℂ) with hz0
    have hτ0pos : 0 < τ0 := by simpa [hτ0] using hτ_pos q
    have hτ0gt1 : 1 < τ0 := by simpa [hτ0] using hτq
    have hτ0ne : τ0 ≠ 0 := hτ0pos.ne'
    have hρ : 2 < ρ := by
      rw [hρdef]
      have hτne : τ q ≠ 0 := (hτ_pos q).ne'
      have hdiff : τ q + (τ q)⁻¹ - 2 = (τ q - 1) ^ 2 / τ q := by
        field_simp [hτne]
        ring
      have hnum : 0 < (τ q - 1) ^ 2 := by
        apply sq_pos_of_ne_zero
        linarith
      have hdpos : 0 < τ q + (τ q)⁻¹ - 2 := by
        rw [hdiff]
        exact div_pos hnum (hτ_pos q)
      linarith
    have hsqrt_rho : Real.sqrt (ρ ^ 2 - 4) = τ0 - τ0⁻¹ := by
      have hnonneg : 0 ≤ τ0 - τ0⁻¹ := by
        have hinv_lt : τ0⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ0gt1
        linarith
      have hsq : ρ ^ 2 - 4 = (τ0 - τ0⁻¹) ^ 2 := by
        rw [hρdef, hτ0]
        have hτne : τ q ≠ 0 := (hτ_pos q).ne'
        have hinv : τ q * (τ q)⁻¹ = 1 := mul_inv_cancel₀ hτne
        calc
          (τ q + (τ q)⁻¹) ^ 2 - 4
              = (τ q) ^ 2 + 2 * (τ q * (τ q)⁻¹) + ((τ q)⁻¹) ^ 2 - 4 := by
                ring
          _ = (τ q) ^ 2 + 2 * 1 + ((τ q)⁻¹) ^ 2 - 4 := by rw [hinv]
          _ = (τ q) ^ 2 - 2 * (τ q * (τ q)⁻¹) + ((τ q)⁻¹) ^ 2 := by
                rw [hinv]
                ring
          _ = (τ q - (τ q)⁻¹) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq hnonneg]
    have hmsc_rho : msc z0 = -(τ0 : ℂ)⁻¹ := by
      rw [hz0, hmsc_real ρ hρ, hsqrt_rho]
      have hreal : (τ0 - τ0⁻¹ - ρ) / 2 = -τ0⁻¹ := by
        rw [hρdef, hτ0]
        field_simp [hτ0ne]
        ring
      rw [hreal]
      norm_cast
    change analyticOrderAt F z0 =
      ((Finset.univ.filter (fun q' : Fin r => τ q' = τ q)).card : ℕ∞)
    haveI : IsProbabilityMeasure
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
      Statlib.RandomMatrix.semicircleMeasure_isProbabilityMeasure
    have hsupp : ∀ᵐ x : ℝ ∂
        Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
        x ∈ Set.Icc (-2 : ℝ) 2 := by
      dsimp [Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
        Statlib.RandomMatrix.Vocabulary.semicircleDensity]
      have hmeas : Measurable fun x : ℝ =>
          ENNReal.ofReal (if -2 ≤ x ∧ x ≤ 2 then
            Real.sqrt (4 - x ^ 2) / (2 * Real.pi) else 0) := by
        apply ENNReal.measurable_ofReal.comp
        apply Measurable.ite measurableSet_Icc
        · exact (by fun_prop : Measurable fun x : ℝ =>
            Real.sqrt (4 - x ^ 2) / (2 * Real.pi))
        · exact measurable_const
      rw [MeasureTheory.ae_withDensity_iff hmeas]
      filter_upwards with x hx
      by_contra hmem
      apply hx
      have hnot : ¬(-2 ≤ x ∧ x ≤ 2) := by simpa [Set.mem_Icc] using hmem
      simp [hnot]
    have hmsc_diff : ∀ w : ℂ, 2 < w.re → DifferentiableAt ℂ msc w := by
      intro w hw
      let r : ℝ := (w.re - 2) / 2
      have hrpos : 0 < r := by dsimp [r]; linarith
      have hwr : w.re - r = 2 + r := by dsimp [r]; ring
      have hnorm_ge : ∀ z : ℂ, dist z w < r → ∀ x : ℝ,
          x ∈ Set.Icc (-2 : ℝ) 2 → r ≤ ‖(x : ℂ) - z‖ := by
        intro z hz x hx
        have hdist : ‖z - w‖ < r := by simpa [dist_eq_norm] using hz
        have hreal_abs : |z.re - w.re| < r := by
          have hle := Complex.abs_re_le_norm (z - w)
          have hsu : (z - w).re = z.re - w.re := by simp
          rw [hsu] at hle
          exact lt_of_le_of_lt hle hdist
        have hzre : w.re - r < z.re := by
          have := (abs_lt.mp hreal_abs).1
          linarith
        have hdiffpos : r < z.re - x := by
          have hxle : x ≤ 2 := hx.2
          linarith
        have hre_eq : ((x : ℂ) - z).re = x - z.re := by simp
        have hnorm_lower : |((x : ℂ) - z).re| ≤ ‖(x : ℂ) - z‖ :=
          Complex.abs_re_le_norm ((x : ℂ) - z)
        have hneg : x - z.re < 0 := by linarith
        rw [hre_eq, abs_of_neg hneg] at hnorm_lower
        linarith
      have hmeas_of : ∀ z : ℂ, AEStronglyMeasurable
          (fun x : ℝ => ((x : ℂ) - z)⁻¹)
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
        intro z
        apply Measurable.aestronglyMeasurable
        measurability
      have hev_meas : ∀ᶠ z : ℂ in nhds w, AEStronglyMeasurable
          (fun x : ℝ => ((x : ℂ) - z)⁻¹)
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
        Filter.Eventually.of_forall hmeas_of
      have hint_w : Integrable
          (fun x : ℝ => ((x : ℂ) - w)⁻¹)
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
        refine MeasureTheory.Integrable.of_bound (hmeas_of w) r⁻¹ ?_
        filter_upwards [hsupp] with x hx
        have hnorm : r ≤ ‖(x : ℂ) - w‖ := by
          apply hnorm_ge w
          · simpa using hrpos
          · exact hx
        rw [norm_inv]
        exact inv_anti₀ hrpos hnorm
      have hF'_meas : AEStronglyMeasurable
          (fun x : ℝ => (((x : ℂ) - w) ^ 2)⁻¹)
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure := by
        apply Measurable.aestronglyMeasurable
        measurability
      have hbound : Integrable (fun _ : ℝ => (r * r)⁻¹)
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure :=
        MeasureTheory.integrable_const _
      have hKco : ((Real.nnabs ((r * r)⁻¹) : NNReal) : ℝ) = (r * r)⁻¹ := by
        rw [Real.coe_nnabs, abs_of_nonneg (inv_nonneg.mpr (mul_nonneg hrpos.le hrpos.le))]
      have hlip : ∀ᵐ x : ℝ ∂
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
          LipschitzOnWith (Real.nnabs ((r * r)⁻¹))
            (fun z : ℂ => ((x : ℂ) - z)⁻¹) (Metric.ball w r) := by
        filter_upwards [hsupp] with x hx
        apply LipschitzOnWith.of_dist_le_mul
        intro z hz v hv
        rw [Metric.mem_ball] at hz hv
        have hnormz : r ≤ ‖(x : ℂ) - z‖ := hnorm_ge z hz x hx
        have hnormv : r ≤ ‖(x : ℂ) - v‖ := hnorm_ge v hv x hx
        have hnz : (x : ℂ) - z ≠ 0 := by
          intro hzero
          rw [hzero, norm_zero] at hnormz
          linarith
        have hnv : (x : ℂ) - v ≠ 0 := by
          intro hzero
          rw [hzero, norm_zero] at hnormv
          linarith
        have hdiff : ((x : ℂ) - z)⁻¹ - ((x : ℂ) - v)⁻¹ =
            (z - v) * ((((x : ℂ) - z) * ((x : ℂ) - v))⁻¹) := by
          field_simp [hnz, hnv]
          ring
        have hprod_ge : r * r ≤ ‖(x : ℂ) - z‖ * ‖(x : ℂ) - v‖ := by
          exact mul_le_mul hnormz hnormv hrpos.le
            (le_trans hrpos.le hnormz)
        have hprod_pos : 0 < ‖(x : ℂ) - z‖ * ‖(x : ℂ) - v‖ :=
          lt_of_lt_of_le (mul_pos hrpos hrpos) hprod_ge
        have hinv_le : (‖(x : ℂ) - z‖ * ‖(x : ℂ) - v‖)⁻¹ ≤
            (r * r)⁻¹ := inv_anti₀ (mul_pos hrpos hrpos) hprod_ge
        calc
          dist (((x : ℂ) - z)⁻¹) (((x : ℂ) - v)⁻¹)
              = ‖((x : ℂ) - z)⁻¹ - ((x : ℂ) - v)⁻¹‖ := by
                rw [dist_eq_norm]
          _ = ‖(z - v) * ((((x : ℂ) - z) * ((x : ℂ) - v))⁻¹)‖ := by
                rw [hdiff]
          _ = ‖z - v‖ * ‖((((x : ℂ) - z) * ((x : ℂ) - v))⁻¹)‖ := by
                rw [norm_mul]
          _ = ‖z - v‖ * (‖(x : ℂ) - z‖ * ‖(x : ℂ) - v‖)⁻¹ := by
                rw [norm_inv, norm_mul]
          _ ≤ ‖z - v‖ * (r * r)⁻¹ := by
                exact mul_le_mul_of_nonneg_left hinv_le (norm_nonneg _)
          _ = (r * r)⁻¹ * dist z v := by
                rw [dist_eq_norm]
                ring
          _ = ((Real.nnabs ((r * r)⁻¹) : NNReal) : ℝ) * dist z v := by
                rw [hKco]
      have hderiv_ae : ∀ᵐ x : ℝ ∂
          Statlib.RandomMatrix.Vocabulary.semicircleMeasure,
          HasDerivAt (fun z : ℂ => ((x : ℂ) - z)⁻¹)
            ((((x : ℂ) - w) ^ 2)⁻¹) w := by
        filter_upwards [hsupp] with x hx
        have hne : (x : ℂ) - w ≠ 0 := by
          have hnorm : r ≤ ‖(x : ℂ) - w‖ := by
            apply hnorm_ge w
            · simpa using hrpos
            · exact hx
          intro hzero
          rw [hzero, norm_zero] at hnorm
          linarith
        have hlin : HasDerivAt (fun z : ℂ => (x : ℂ) - z) (-1) w := by
          simpa using (hasDerivAt_const w (x : ℂ)).sub (hasDerivAt_id w)
        simpa using hlin.inv hne
      have hmain := hasDerivAt_integral_of_dominated_loc_of_lip
        (μ := Statlib.RandomMatrix.Vocabulary.semicircleMeasure)
        (𝕜 := ℂ) (E := ℂ)
        (bound := fun _ : ℝ => (r * r)⁻¹)
        (F := fun z x => ((x : ℂ) - z)⁻¹)
        (x₀ := w)
        (s := Metric.ball w r)
        (F' := fun x : ℝ => (((x : ℂ) - w) ^ 2)⁻¹)
        (Metric.ball_mem_nhds w hrpos) hev_meas hint_w hF'_meas hlip hbound hderiv_ae
      exact hmain.2.differentiableAt
    have hmsc_an : AnalyticAt ℂ msc z0 := by
      apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
      have hnear : ∀ᶠ w : ℂ in nhds z0, 2 < w.re := by
        let rr : ℝ := (ρ - 2) / 2
        have hrr : 0 < rr := by dsimp [rr]; linarith
        filter_upwards [Metric.ball_mem_nhds z0 hrr] with w hw
        rw [Metric.mem_ball] at hw
        have hnorm : ‖w - z0‖ < rr := by simpa [dist_eq_norm] using hw
        have hreal_abs : |w.re - z0.re| < rr := by
          have hle := Complex.abs_re_le_norm (w - z0)
          have hsu : (w - z0).re = w.re - z0.re := by simp
          rw [hsu] at hle
          exact lt_of_le_of_lt hle hnorm
        have hwre_gt : ρ - rr < w.re := by
          have hz0re : z0.re = ρ := by simp [z0]
          have := (abs_lt.mp hreal_abs).1
          linarith
        dsimp [rr] at hwre_gt
        linarith
      exact hnear.mono fun w hw => hmsc_diff w hw
    have hderiv_ne : deriv msc z0 ≠ 0 := by
      let f : ℝ → ℝ := fun t => (Real.sqrt (t ^ 2 - 4) - t) / 2
      have hg : HasDerivAt (fun t : ℝ => t ^ 2 - 4) (2 * ρ) ρ := by
        have h := (hasDerivAt_id ρ).pow 2
        simpa using h.sub_const 4
      have hg_ne : ρ ^ 2 - 4 ≠ 0 := by
        exact ne_of_gt (by nlinarith)
      have hsqrt_deriv : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - 4))
          ((2 * ρ) / (2 * Real.sqrt (ρ ^ 2 - 4))) ρ := by
        simpa using hg.sqrt hg_ne
      have hnum : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - 4) - t)
          ((2 * ρ) / (2 * Real.sqrt (ρ ^ 2 - 4)) - 1) ρ := by
        exact hsqrt_deriv.sub (hasDerivAt_id ρ)
      have hfder : HasDerivAt f
          (((2 * ρ) / (2 * Real.sqrt (ρ ^ 2 - 4)) - 1) / 2) ρ := by
        have h := hnum.div_const 2
        simpa [f] using h
      have hsqrt_pos : 0 < Real.sqrt (ρ ^ 2 - 4) := by
        rw [hsqrt_rho]
        have hinv_lt : τ0⁻¹ < 1 := inv_lt_one_of_one_lt₀ hτ0gt1
        linarith
      have hρ_gt_sqrt : Real.sqrt (ρ ^ 2 - 4) < ρ := by
        rw [hsqrt_rho, hρdef, hτ0]
        have hinv_pos : 0 < (τ q)⁻¹ := inv_pos.mpr (hτ_pos q)
        linarith
      have hratio : 1 < (2 * ρ) / (2 * Real.sqrt (ρ ^ 2 - 4)) := by
        rw [lt_div_iff₀ (mul_pos (by norm_num) hsqrt_pos)]
        linarith
      have hDpos : 0 <
          (((2 * ρ) / (2 * Real.sqrt (ρ ^ 2 - 4)) - 1) / 2) := by
        exact div_pos (by linarith) (by norm_num)
      have hev_eq : (fun t : ℝ => msc (t : ℂ)) =ᶠ[nhds ρ]
          (fun t : ℝ => (f t : ℂ)) := by
        filter_upwards [(isOpen_Ioi).mem_nhds hρ] with t ht
        have ht2 : 2 < t := ht
        dsimp [f]
        exact hmsc_real t ht2
      have hrestrict_real : HasDerivAt (fun t : ℝ => msc (t : ℂ))
          ((((2 * ρ) / (2 * Real.sqrt (ρ ^ 2 - 4)) - 1) / 2 : ℝ) : ℂ) ρ := by
        exact (hfder.ofReal_comp).congr_of_eventuallyEq hev_eq
      have hcplx : HasDerivAt msc (deriv msc z0) z0 :=
        (hmsc_diff z0 (by simpa [z0] using hρ)).hasDerivAt
      have hrestrict_cplx : HasDerivAt (fun t : ℝ => msc (t : ℂ))
          (deriv msc z0) ρ := by
        simpa [z0] using hcplx.comp_ofReal
      have hdeq : deriv msc z0 = ↑((((2 * ρ) / (2 * Real.sqrt (ρ ^ 2 - 4)) - 1) / 2) : ℝ) :=
        hrestrict_cplx.unique hrestrict_real
      rw [hdeq]
      exact_mod_cast (ne_of_gt hDpos)
    have hderiv_order0 : analyticOrderAt (deriv msc) z0 = 0 :=
      (hmsc_an.deriv.analyticOrderAt_eq_zero).mpr hderiv_ne
    have hord_deriv := hmsc_an.analyticOrderAt_deriv_add_one
    have hmsc_sub_order : analyticOrderAt (fun z : ℂ => msc z - msc z0) z0 = 1 := by
      simpa [hderiv_order0] using hord_deriv.symm
    have hmsc_sub_an : AnalyticAt ℂ (fun z : ℂ => msc z - msc z0) z0 :=
      hmsc_an.sub analyticAt_const
    let A : Fin r → ℂ → ℂ := fun p z => 1 + (τ p : ℂ) * msc z
    let B : Fin r → ℂ → ℂ := fun p z => 1 - (τ p : ℂ) * msc z
    have hA_an : ∀ p : Fin r, AnalyticAt ℂ (A p) z0 := by
      intro p
      dsimp [A]
      exact analyticAt_const.add (analyticAt_const.mul hmsc_an)
    have hB_an : ∀ p : Fin r, AnalyticAt ℂ (B p) z0 := by
      intro p
      dsimp [B]
      exact analyticAt_const.sub (analyticAt_const.mul hmsc_an)
    have hτ0c : (τ0 : ℂ) ≠ 0 := by exact_mod_cast hτ0ne
    have hprod0_tau0 : (τ0 : ℂ) * msc z0 = -1 := by
      rw [hmsc_rho, mul_neg, mul_inv_cancel₀ hτ0c]
    have hprod0 : (τ q : ℂ) * msc z0 = -1 := by
      rw [← hτ0]
      exact hprod0_tau0
    have hA_order : ∀ p : Fin r,
        analyticOrderAt (A p) z0 = if τ p = τ q then (1 : ℕ∞) else 0 := by
      intro p
      by_cases hpq : τ p = τ q
      · rw [if_pos hpq]
        have hEqfun : A p = (fun _ : ℂ => (τ p : ℂ)) *
            (fun z : ℂ => msc z - msc z0) := by
          funext z
          dsimp [A]
          change 1 + (τ p : ℂ) * msc z = (τ p : ℂ) * (msc z - msc z0)
          rw [hpq, mul_sub, hprod0]
          ring
        have hconst_an : AnalyticAt ℂ (fun _ : ℂ => (τ p : ℂ)) z0 :=
          analyticAt_const
        have hconst_ord : analyticOrderAt (fun _ : ℂ => (τ p : ℂ)) z0 = 0 :=
          (hconst_an.analyticOrderAt_eq_zero).mpr (by
            dsimp
            exact_mod_cast (hτ_pos p).ne')
        calc
          analyticOrderAt (A p) z0
              = analyticOrderAt ((fun _ : ℂ => (τ p : ℂ)) *
                    (fun z : ℂ => msc z - msc z0)) z0 := by rw [hEqfun]
          _ = analyticOrderAt (fun _ : ℂ => (τ p : ℂ)) z0 +
                analyticOrderAt (fun z : ℂ => msc z - msc z0) z0 :=
                analyticOrderAt_mul hconst_an hmsc_sub_an
          _ = 1 := by rw [hconst_ord, hmsc_sub_order]; simp
      · rw [if_neg hpq]
        apply (hA_an p).analyticOrderAt_eq_zero.mpr
        dsimp [A]
        rw [hmsc_rho]
        have hτ0_ne_p : τ0 ≠ τ p := by
          intro h
          exact hpq (h.symm.trans hτ0)
        have hsubc : ((τ0 - τ p : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (sub_ne_zero.mpr hτ0_ne_p)
        have heq : 1 + (τ p : ℂ) * (-(τ0 : ℂ)⁻¹) =
            (((τ0 - τ p : ℝ) : ℂ) / (τ0 : ℂ)) := by
          push_cast
          field_simp [hτ0c]
          ring
        rw [heq]
        exact div_ne_zero hsubc hτ0c
    have hB_order : ∀ p : Fin r, analyticOrderAt (B p) z0 = 0 := by
      intro p
      apply (hB_an p).analyticOrderAt_eq_zero.mpr
      dsimp [B]
      rw [hmsc_rho]
      have hp_pos : 0 < τ p := hτ_pos p
      have hinv_pos : 0 < τ0⁻¹ := inv_pos.mpr hτ0pos
      have hpos : 0 < 1 + τ p * τ0⁻¹ := by positivity
      have heq : 1 - (τ p : ℂ) * (-(τ0 : ℂ)⁻¹) =
          ((1 + τ p * τ0⁻¹ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq]
      exact_mod_cast (ne_of_gt hpos)
    have hAprod : AnalyticAt ℂ (fun z : ℂ => ∏ p : Fin r, A p z) z0 ∧
        analyticOrderAt (fun z : ℂ => ∏ p : Fin r, A p z) z0 =
          ((Finset.univ.filter (fun p : Fin r => τ p = τ q)).card : ℕ∞) := by
      classical
      have iter : ∀ s : Finset (Fin r),
          AnalyticAt ℂ (fun z : ℂ => ∏ p ∈ s, A p z) z0 ∧
          analyticOrderAt (fun z : ℂ => ∏ p ∈ s, A p z) z0 =
            ((s.filter (fun p : Fin r => τ p = τ q)).card : ℕ∞) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            constructor
            · simpa using (analyticAt_const :
                AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z0)
            · have hconst : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z0 :=
                analyticAt_const
              simpa using (hconst.analyticOrderAt_eq_zero).mpr one_ne_zero
        | insert a s ha ih =>
            rcases ih with ⟨ihan, ihord⟩
            have hmul_an : AnalyticAt ℂ
                (A a * fun z : ℂ => ∏ p ∈ s, A p z) z0 :=
              (hA_an a).mul ihan
            have han_insert : AnalyticAt ℂ
                (fun z : ℂ => ∏ p ∈ insert a s, A p z) z0 := by
              simpa [Finset.prod_insert ha] using hmul_an
            have hord_mul := analyticOrderAt_mul (hA_an a) ihan
            have hord_insert : analyticOrderAt
                (fun z : ℂ => ∏ p ∈ insert a s, A p z) z0 =
                analyticOrderAt (A a) z0 +
                analyticOrderAt (fun z : ℂ => ∏ p ∈ s, A p z) z0 := by
              simpa [Finset.prod_insert ha] using hord_mul
            refine ⟨han_insert, ?_⟩
            rw [hord_insert, ihord, hA_order a]
            by_cases hpa : τ a = τ q
            · simp [Finset.filter_insert, hpa, ha, Nat.cast_add, add_comm]
            · simp [Finset.filter_insert, hpa]
      simpa using iter Finset.univ
    have hBprod_an : AnalyticAt ℂ (fun z : ℂ => ∏ p : Fin r, B p z) z0 := by
      classical
      have iterB : ∀ s : Finset (Fin r),
          AnalyticAt ℂ (fun z : ℂ => ∏ p ∈ s, B p z) z0 := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simpa using (analyticAt_const :
              AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z0)
        | insert a s ha ih =>
            have hmul_an : AnalyticAt ℂ
                (B a * fun z : ℂ => ∏ p ∈ s, B p z) z0 :=
              (hB_an a).mul ih
            simpa [Finset.prod_insert ha] using hmul_an
      simpa using iterB Finset.univ
    have hBprod_val : (fun z : ℂ => ∏ p : Fin r, B p z) z0 ≠ 0 := by
      have hBnz : ∀ p : Fin r, B p z0 ≠ 0 := fun p =>
        (hB_an p).analyticOrderAt_eq_zero.mp (hB_order p)
      simpa using (Finset.prod_ne_zero_iff.mpr (fun p _ => hBnz p))
    have hBprod_order :
        analyticOrderAt (fun z : ℂ => ∏ p : Fin r, B p z) z0 = 0 :=
      (hBprod_an.analyticOrderAt_eq_zero).mpr hBprod_val
    have hF_point : F =
        (fun z : ℂ => ∏ p : Fin r, A p z) *
        (fun z : ℂ => ∏ p : Fin r, B p z) := by
      funext z
      dsimp [F, A, B]
      rw [Finset.prod_mul_distrib]
    rw [hF_point, analyticOrderAt_mul hAprod.1 hBprod_an,
      hAprod.2, hBprod_order]
    simp
  /- @proof-region region.target-node.session.27377b5878c589d4 end -/

end Statlib.Imported

