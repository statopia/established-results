import Lean
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Vocabulary
import ProverJobs.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Base

namespace PaperProofTasks.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_df7d0595_850e_461d_b7d9_5d4a1ca583e8.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u

set_option autoImplicit false in
theorem gaussian_tradeoff_formula_continuity_e0a4cd60 : (∀ (μ : ℝ), 0 ≤ μ → ∀ (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ q : ℝ,
        (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) q = 1 - α →
        gaussianTradeOff μ α =
          (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (q - μ))
    ∧
    ContinuousOn
      (fun p : ℝ × ℝ => gaussianTradeOff p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1)
    ∧
    (∀ (μ : ℝ), 0 ≤ μ →
      AntitoneOn (gaussianTradeOff μ) (Set.Icc (0 : ℝ) 1)
      ∧ (∀ (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
          0 ≤ gaussianTradeOff μ α ∧ gaussianTradeOff μ α ≤ 1)
      ∧ gaussianTradeOff μ 0 = 1
      ∧ gaussianTradeOff μ 1 = 0
      ∧ ContinuousOn (gaussianTradeOff μ) (Set.Icc (0 : ℝ) 1)) := by
  /- @proof-region region.target-node.session.1670b65b84752ec7 begin -/
  have hformula : (∀ (μ : ℝ), 0 ≤ μ → ∀ (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ q : ℝ,
        (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) q = 1 - α →
        gaussianTradeOff μ α =
          (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (q - μ)) := by
    intro μ hμ α hα q hq
    have hα0 : 0 ≤ α := le_of_lt hα.1
    have hα1 : α < 1 := hα.2
    have hβ0 : 0 < 1 - α := by linarith
    have hβ1 : 1 - α < 1 := by linarith [hα.1]
    by_cases hμ0 : μ = 0
    · subst μ
      unfold gaussianTradeOff tradeOff
      let P := ProbabilityTheory.gaussianReal (0 : ℝ) 1
      let S : Set ℝ := {y | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ α ∧ y = 1 - ∫ ω, φ ω ∂P}
      have hmem : (1 - α) ∈ S := by
        refine ⟨fun _ => α, measurable_const, ?_, ?_, ?_⟩
        · intro ω; exact ⟨hα0, le_of_lt hα1⟩
        · simp
        · simp
      have hnonneg : ∀ y ∈ S, 1 - α ≤ y := by
        rintro y ⟨φ, hφm, hφb, hφa, rfl⟩
        linarith
      have hbdd : BddBelow S := ⟨1 - α, hnonneg⟩
      have hnonempty : S.Nonempty := ⟨1 - α, hmem⟩
      have hsInf : sInf S = 1 - α :=
        le_antisymm (csInf_le hbdd hmem) (le_csInf hnonempty hnonneg)
      rw [hsInf, sub_zero]
      exact hq.symm
    · have hμpos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
      let P : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) 1
      let Q : Measure ℝ := ProbabilityTheory.gaussianReal μ 1
      let f : ℝ → ℝ := fun x => Real.exp (μ * x - (2 : ℝ)⁻¹ * μ * μ)
      have hshift := Statlib.StatFoundation.RandomVariable.Gaussian.gaussianReal_shift_density_moments
        (1 : ℝ) zero_lt_one 0 μ
      have hd_meas : Measurable (fun x : ℝ => ENNReal.ofReal (f x)) := by
        simpa [f] using hshift.1
      have hQeq : Q = P.withDensity (fun x : ℝ => ENNReal.ofReal (f x)) := by
        simpa [P, Q, f] using hshift.2.1
      have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂P = 1 := by
        simpa [P, f] using hshift.2.2.1
      have hfmeas : Measurable f := by
        dsimp [f]
        fun_prop
      have hfnonneg : ∀ x : ℝ, 0 ≤ f x := fun x => (Real.exp_pos _).le
      have hexpabs : Integrable (fun x : ℝ => Real.exp (μ * |x|)) P :=
        Statlib.StatFoundation.RandomVariable.Gaussian.integrable_exp_abs_gaussianReal (0 : ℝ) (1 : NNReal) μ
      have hf_bound : ∀ x : ℝ, ‖f x‖ ≤ Real.exp (μ * |x|) := by
        intro x
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hx : x ≤ |x| := le_abs_self x
        have hmul : μ * x ≤ μ * |x| := mul_le_mul_of_nonneg_left hx hμpos.le
        have hc : 0 ≤ (2 : ℝ)⁻¹ * μ * μ := by positivity
        linarith
      have hfint : Integrable f P :=
        hexpabs.mono' hfmeas.aestronglyMeasurable (ae_of_all _ hf_bound)
      have hof : ENNReal.ofReal (∫ x, f x ∂P) = 1 := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all _ hfnonneg)]
        exact hlint
      have hfint_one : ∫ x, f x ∂P = 1 := by
        have hnn : 0 ≤ ∫ x, f x ∂P := integral_nonneg hfnonneg
        have := congrArg ENNReal.toReal hof
        simpa [ENNReal.toReal_ofReal hnn] using this
      have hQint : ∀ g : ℝ → ℝ, ∫ x, g x ∂Q = ∫ x, f x * g x ∂P := by
        intro g
        rw [hQeq]
        rw [integral_withDensity_eq_integral_toReal_smul hd_meas
          (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          simp only [smul_eq_mul, ENNReal.toReal_ofReal (hfnonneg x)]
      let φ : ℝ → ℝ := (Set.Ioi q).indicator (fun _ : ℝ => (1 : ℝ))
      have hφmeas : Measurable φ := measurable_const.indicator measurableSet_Ioi
      have hφbounds : ∀ x : ℝ, 0 ≤ φ x ∧ φ x ≤ 1 := by
        intro x
        by_cases hx : q < x
        · simp [φ, hx]
        · simp [φ, hx]
      have hcdfP : P.real (Set.Iic q) = 1 - α := by
        rw [← ProbabilityTheory.cdf_eq_real (ProbabilityTheory.gaussianReal 0 1) q]
        exact hq
      have hPci : P (Set.Ici q) = ENNReal.ofReal α := by
        have h := Statlib.HypothesisTesting.gaussianReal_Ici_tail q
        simpa [P, hq] using h
      haveI : NoAtoms P :=
        ProbabilityTheory.noAtoms_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
      have hsingP : P {q} = 0 := MeasureTheory.NoAtoms.measure_singleton q
      have hPoi_ci : P (Set.Ioi q) = P (Set.Ici q) := by
        have hunion : Set.Ici q = Set.Ioi q ∪ {q} := by
          ext x
          simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ioi, Set.mem_singleton_iff]
          constructor
          · intro hx
            rcases lt_or_eq_of_le hx with hlt | heq
            · exact Or.inl hlt
            · exact Or.inr heq.symm
          · rintro (hlt | rfl)
            · exact le_of_lt hlt
            · exact le_rfl
        rw [hunion, MeasureTheory.measure_union (s₁ := Set.Ioi q) (s₂ := {q}) (by simp)
          (measurableSet_singleton q), hsingP]
        simp
      have hPoi_real : P.real (Set.Ioi q) = α := by
        rw [MeasureTheory.Measure.real, hPoi_ci, hPci]
        exact ENNReal.toReal_ofReal hα0
      have hφP_int : ∫ x, φ x ∂P = α := by
        dsimp [φ]
        change ∫ x, (Set.Ioi q).indicator (1 : ℝ → ℝ) x ∂P = α
        rw [MeasureTheory.integral_indicator_one measurableSet_Ioi]
        exact hPoi_real
      let φT : Statlib.HypothesisTesting.Vocabulary.TestFunction ℝ :=
        ⟨φ, hφmeas, fun x => (hφbounds x).1, fun x => (hφbounds x).2⟩
      have hφIntP : Integrable φ P :=
        Integrable.of_bound hφmeas.aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφbounds x).1]
          exact (hφbounds x).2)
      have htestInt (g : Statlib.HypothesisTesting.Vocabulary.TestFunction ℝ) :
          Integrable g.φ P := by
        rcases g with ⟨h, hhman, hh0, hh1⟩
        exact Integrable.of_bound hhman.aestronglyMeasurable 1 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x)]
          exact hh1 x)
      have htestMul (g : Statlib.HypothesisTesting.Vocabulary.TestFunction ℝ) :
          Integrable (fun x => g.φ x * f x) P := by
        rcases g with ⟨h, hhman, hh0, hh1⟩
        exact hfint.bdd_mul hhman.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hh0 x)]
          exact hh1 x)
      have hφMulInt : Integrable (fun x => φ x * f x) P := by
        exact hfint.bdd_mul hφmeas.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hφbounds x).1]
          exact (hφbounds x).2)
      have hopt : ∀ g : Statlib.HypothesisTesting.Vocabulary.TestFunction ℝ,
          (∫ x, g.φ x ∂P) ≤ α →
            ∫ x, g.φ x * f x ∂P ≤ ∫ x, φ x * f x ∂P := by
        intro g hg
        have hpow := Statlib.HypothesisTesting.neyman_pearson_optimality
          P (fun _ : ℝ => (1 : ℝ)) f (f q) (hfnonneg q) φT g
          (by
            intro x hx
            have hx' : f q < f x := by simpa using hx
            dsimp [f] at hx'
            have hqlt : q < x := by
              have hexp := Real.exp_lt_exp.mp hx'
              have hmul : μ * q < μ * x := by linarith
              by_contra hle
              have hxq : x ≤ q := le_of_not_gt hle
              have := mul_le_mul_of_nonneg_left hxq hμpos.le
              linarith
            change (Set.Ioi q).indicator (fun _ : ℝ => (1 : ℝ)) x = 1
            simp [hqlt])
          (by
            intro x hx
            have hx' : f x < f q := by simpa using hx
            dsimp [f] at hx'
            have hxlt : x < q := by
              have hexp := Real.exp_lt_exp.mp hx'
              have hmul : μ * x < μ * q := by linarith
              by_contra hle
              have hqx : q ≤ x := le_of_not_gt hle
              have := mul_le_mul_of_nonneg_left hqx hμpos.le
              linarith
            have hnot : ¬ q < x := not_lt.mpr hxlt.le
            change (Set.Ioi q).indicator (fun _ : ℝ => (1 : ℝ)) x = 0
            simp [hnot])
          (by simpa [φT] using hφIntP)
          (by simpa using htestInt g)
          (by simpa [φT] using hφMulInt)
          (by simpa using htestMul g)
          (by
            have hsize : ∫ x, g.φ x * (fun _ : ℝ => (1 : ℝ)) x ∂P ≤
                ∫ x, φT.φ x * (fun _ : ℝ => (1 : ℝ)) x ∂P := by
              simp only [mul_one]
              simpa [φT, hφP_int] using hg
            exact hsize)
        simpa using hpow
      have hintφQ : ∫ x, φ x ∂Q = Q.real (Set.Ioi q) := by
        dsimp [φ]
        change ∫ x, (Set.Ioi q).indicator (1 : ℝ → ℝ) x ∂Q = Q.real (Set.Ioi q)
        rw [MeasureTheory.integral_indicator_one measurableSet_Ioi]
      have hQ_Iic : 1 - ∫ x, φ x ∂Q = Q.real (Set.Iic q) := by
        have hcompl := MeasureTheory.measureReal_compl (μ := Q) (s := Set.Ioi q) measurableSet_Ioi
        have hcomplSet : (Set.Ioi q)ᶜ = Set.Iic q := by
          ext x
          simp
        have hQuniv : Q.real Set.univ = 1 := by
          simp [MeasureTheory.Measure.real]
        rw [hintφQ, ← hcomplSet, hcompl, hQuniv]
      have hQmap : Q = Measure.map (fun x : ℝ => x + μ) P := by
        simpa [Q, P] using
          (ProbabilityTheory.gaussianReal_map_add_const (μ := (0 : ℝ)) (v := (1 : NNReal)) μ).symm
      have hQIic : Q (Set.Iic q) = P (Set.Iic (q - μ)) := by
        rw [hQmap, MeasureTheory.Measure.map_apply (by fun_prop) measurableSet_Iic]
        congr 1
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic]
        constructor <;> intro hx <;> linarith
      have hQreal_cdf : Q.real (Set.Iic q) =
          (ProbabilityTheory.cdf P) (q - μ) := by
        unfold MeasureTheory.Measure.real
        rw [hQIic]
        exact (ProbabilityTheory.cdf_eq_real P (q - μ)).symm
      have hQ_phi : ∫ x, φ x ∂Q = Q.real (Set.Ioi q) := hintφQ
      have hS_eq : tradeOff P Q α = 1 - ∫ x, φ x ∂Q := by
        unfold tradeOff
        let S : Set ℝ := {y | ∃ φ₀ : ℝ → ℝ, Measurable φ₀ ∧ (∀ ω, 0 ≤ φ₀ ω ∧ φ₀ ω ≤ 1) ∧
          (∫ ω, φ₀ ω ∂P) ≤ α ∧ y = 1 - ∫ ω, φ₀ ω ∂Q}
        have hmem : (1 - ∫ x, φ x ∂Q) ∈ S := by
          exact ⟨φ, hφmeas, hφbounds, le_of_eq hφP_int, rfl⟩
        have hnonneg : ∀ y ∈ S, 1 - ∫ x, φ x ∂Q ≤ y := by
          rintro y ⟨φ₀, hφ₀m, hφ₀b, hφ₀P, rfl⟩
          let g₀ : Statlib.HypothesisTesting.Vocabulary.TestFunction ℝ :=
            ⟨φ₀, hφ₀m, fun x => (hφ₀b x).1, fun x => (hφ₀b x).2⟩
          have hle := hopt g₀ hφ₀P
          have hle' : ∫ x, f x * φ₀ x ∂P ≤ ∫ x, f x * φ x ∂P := by
            simpa [g₀, mul_comm] using hle
          have hleQ : ∫ x, φ₀ x ∂Q ≤ ∫ x, φ x ∂Q := by
            calc ∫ x, φ₀ x ∂Q = ∫ x, f x * φ₀ x ∂P := hQint φ₀
              _ ≤ ∫ x, f x * φ x ∂P := hle'
              _ = ∫ x, φ x ∂Q := (hQint φ).symm
          linarith
        have hbdd : BddBelow S := ⟨1 - ∫ x, φ x ∂Q, hnonneg⟩
        have hnonempty : S.Nonempty := ⟨1 - ∫ x, φ x ∂Q, hmem⟩
        exact le_antisymm (csInf_le hbdd hmem) (le_csInf hnonempty hnonneg)
      rw [show gaussianTradeOff μ α = tradeOff P Q α by rfl]
      rw [hS_eq, hQ_Iic]
      exact hQreal_cdf
  have hjoint : ContinuousOn (fun p : ℝ × ℝ => gaussianTradeOff p.1 p.2)
      (Set.Ici (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
    let P : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) 1
    haveI : NoAtoms P :=
      ProbabilityTheory.noAtoms_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
    have hPcont : Continuous (fun x : ℝ => (ProbabilityTheory.cdf P) x) :=
      Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms P inferInstance inferInstance
    haveI : P.IsOpenPosMeasure :=
      MeasureTheory.Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := (volume : Measure ℝ)) (ν := P)
        (ProbabilityTheory.gaussianReal_absolutelyContinuous' (0 : ℝ)
          (by norm_num : (1 : NNReal) ≠ 0))
    have hcdf_strict : StrictMono (fun x : ℝ => (ProbabilityTheory.cdf P) x) := by
      intro a b hab
      dsimp only
      rw [ProbabilityTheory.cdf_eq_real P a, ProbabilityTheory.cdf_eq_real P b]
      have hunion : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
        ext x
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hx
          by_cases hxa : x ≤ a
          · exact Or.inl hxa
          · exact Or.inr ⟨lt_of_not_ge hxa, hx⟩
        · rintro (hx | ⟨hxa, hxb⟩)
          · exact le_trans hx hab.le
          · exact hxb
      have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
        refine Set.disjoint_left.mpr ?_
        intro x hx1 hx2
        exact not_le_of_gt hx2.1 hx1
      have hreal_union : P.real (Set.Iic b) = P.real (Set.Iic a) + P.real (Set.Ioc a b) := by
        rw [hunion, MeasureTheory.measureReal_union hdisj measurableSet_Ioc]
      have hposIoo : 0 < P (Set.Ioo a b) :=
        isOpen_Ioo.measure_pos P ⟨(a + b) / 2, by constructor <;> linarith⟩
      have hposIoc : 0 < P (Set.Ioc a b) :=
        lt_of_lt_of_le hposIoo (MeasureTheory.measure_mono fun x hx =>
          ⟨hx.1, le_of_lt hx.2⟩)
      have hrealpos : 0 < P.real (Set.Ioc a b) := by
        rw [MeasureTheory.Measure.real]
        exact ENNReal.toReal_pos hposIoc.ne' (MeasureTheory.measure_ne_top P _)
      linarith
    let qfun : ℝ → ℝ := fun β =>
      if hβ : β ∈ Set.Ioo (0 : ℝ) 1 then
        Classical.choose
          (Statlib.StatFoundation.Convergence.exists_exactQuantile_cdf_continuous
            P hPcont β hβ.1 hβ.2)
      else 0
    have hq_spec : ∀ β : ℝ, β ∈ Set.Ioo (0 : ℝ) 1 →
        (ProbabilityTheory.cdf P) (qfun β) = β := by
      intro β hβ
      have hchoose : ENNReal.ofReal β = P (Set.Iic (qfun β)) := by
        dsimp [qfun]
        rw [dif_pos hβ]
        exact Classical.choose_spec
          (Statlib.StatFoundation.Convergence.exists_exactQuantile_cdf_continuous
            P hPcont β hβ.1 hβ.2)
      have hreal : β = P.real (Set.Iic (qfun β)) := by
        have hr := congrArg ENNReal.toReal hchoose
        simpa [MeasureTheory.Measure.real, ENNReal.toReal_ofReal hβ.1.le] using hr
      rw [ProbabilityTheory.cdf_eq_real P (qfun β)]
      exact hreal.symm
    have hq_mono : ∀ {β₁ β₂ : ℝ}, β₁ ∈ Set.Ioo (0 : ℝ) 1 → β₂ ∈ Set.Ioo (0 : ℝ) 1 →
        β₁ < β₂ → qfun β₁ < qfun β₂ := by
      intro β₁ β₂ h₁ h₂ hlt
      by_contra hnot
      have hle : qfun β₂ ≤ qfun β₁ := le_of_not_gt hnot
      have hc := ProbabilityTheory.monotone_cdf P hle
      rw [hq_spec β₁ h₁, hq_spec β₂ h₂] at hc
      linarith
    have hq_cont : ContinuousOn qfun (Set.Ioo (0 : ℝ) 1) := by
      intro β0 hβ0
      have hcont_at : ContinuousAt qfun β0 := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        let q0 := qfun β0
        let βlow : ℝ := (ProbabilityTheory.cdf P) (q0 - ε)
        let βhigh : ℝ := (ProbabilityTheory.cdf P) (q0 + ε)
        have hlow_lt : βlow < β0 := by
          have h := hcdf_strict (sub_lt_self q0 hε)
          dsimp only at h
          rw [hq_spec β0 hβ0] at h
          simpa [βlow] using h
        have hhigh_gt : β0 < βhigh := by
          have h := hcdf_strict (lt_add_of_pos_right q0 hε)
          dsimp only at h
          rw [hq_spec β0 hβ0] at h
          simpa [βhigh] using h
        let δ₁ := min (β0 - βlow) (βhigh - β0)
        let δ₂ := min β0 (1 - β0)
        let δ := min δ₁ δ₂
        have hδ₁ : 0 < δ₁ := lt_min (sub_pos.mpr hlow_lt) (sub_pos.mpr hhigh_gt)
        have hδ₂ : 0 < δ₂ := lt_min hβ0.1 (sub_pos.mpr hβ0.2)
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        refine ⟨δ, hδ, ?_⟩
        intro y hy
        have hdist : |y - β0| < δ := by
          simpa [Real.dist_eq] using hy
        have hy_abs := abs_lt.mp hdist
        have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
        have hδ_le₂ : δ ≤ δ₂ := min_le_right _ _
        have hδ_low : δ ≤ β0 - βlow := le_trans hδ_le₁ (min_le_left _ _)
        have hδ_high : δ ≤ βhigh - β0 := le_trans hδ_le₁ (min_le_right _ _)
        have hδ_b0 : δ ≤ β0 := le_trans hδ_le₂ (min_le_left _ _)
        have hδ_one : δ ≤ 1 - β0 := le_trans hδ_le₂ (min_le_right _ _)
        have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := by
          constructor <;> linarith [hy_abs.1, hy_abs.2]
        have hy_gt_low : βlow < y := by linarith [hy_abs.1]
        have hy_lt_high : y < βhigh := by linarith [hy_abs.2]
        have hq_lower : q0 - ε < qfun y := by
          by_contra hle
          have hle' : qfun y ≤ q0 - ε := le_of_not_gt hle
          have hc := ProbabilityTheory.monotone_cdf P hle'
          rw [hq_spec y hy_mem] at hc
          change y ≤ βlow at hc
          linarith
        have hq_upper : qfun y < q0 + ε := by
          by_contra hge
          have hge' : q0 + ε ≤ qfun y := le_of_not_gt hge
          have hc := ProbabilityTheory.monotone_cdf P hge'
          rw [hq_spec y hy_mem] at hc
          change βhigh ≤ y at hc
          linarith
        rw [Real.dist_eq]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      exact hcont_at.continuousWithinAt
    let D : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
    have hmaps : Set.MapsTo (fun p : ℝ × ℝ => 1 - p.2) D (Set.Ioo (0 : ℝ) 1) := by
      intro p hp
      exact ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩
    have hsubcont : Continuous (fun p : ℝ × ℝ => 1 - p.2) := by fun_prop
    have hqcomp : ContinuousOn (fun p : ℝ × ℝ => qfun (1 - p.2)) D :=
      hq_cont.comp hsubcont.continuousOn hmaps
    have harg : ContinuousOn (fun p : ℝ × ℝ => qfun (1 - p.2) - p.1) D :=
      hqcomp.sub continuous_fst.continuousOn
    have hgcont : ContinuousOn
        (fun p : ℝ × ℝ => (ProbabilityTheory.cdf P) (qfun (1 - p.2) - p.1)) D := by
      exact hPcont.comp_continuousOn harg
    have heq : Set.EqOn (fun p : ℝ × ℝ => gaussianTradeOff p.1 p.2)
        (fun p : ℝ × ℝ => (ProbabilityTheory.cdf P) (qfun (1 - p.2) - p.1)) D := by
      intro p hp
      have hpα : p.2 ∈ Set.Ioo (0 : ℝ) 1 := hp.2
      have hβ : 1 - p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [hpα.2], by linarith [hpα.1]⟩
      have hqβ := hq_spec (1 - p.2) hβ
      have hf := hformula p.1 hp.1 p.2 hpα (qfun (1 - p.2)) hqβ
      simpa [P] using hf
    exact hgcont.congr (fun p hp => heq hp)
  constructor
  · exact hformula
  constructor
  · exact hjoint
  · intro μ hμ
    have hanti : AntitoneOn (gaussianTradeOff μ) (Set.Icc (0 : ℝ) 1) := by
      intro a ha b hb hab
      unfold gaussianTradeOff tradeOff
      let P := ProbabilityTheory.gaussianReal (0 : ℝ) 1
      let Q := ProbabilityTheory.gaussianReal μ 1
      let Sa : Set ℝ := {y | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ a ∧ y = 1 - ∫ ω, φ ω ∂Q}
      let Sb : Set ℝ := {y | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ b ∧ y = 1 - ∫ ω, φ ω ∂Q}
      have hsub : Sa ⊆ Sb := by
        rintro y ⟨φ, hφm, hφb, hφa, rfl⟩
        exact ⟨φ, hφm, hφb, le_trans hφa hab, rfl⟩
      have hmem_a : (1 : ℝ) ∈ Sa := by
        refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
        · intro ω; simp
        · simp [ha.1]
        · simp
      have hnonneg_b : ∀ y ∈ Sb, 0 ≤ y := by
        rintro y ⟨φ, hφm, hφb, hφa, rfl⟩
        have hφint : Integrable φ Q := by
          exact Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφb ω).1]
            exact (hφb ω).2)
        have h1int : Integrable (fun _ : ℝ => (1 : ℝ)) Q := integrable_const _
        have hint : ∫ ω, φ ω ∂Q ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
          integral_mono hφint h1int (fun ω => (hφb ω).2)
        have hint1 : ∫ _ : ℝ, (1 : ℝ) ∂Q = 1 := by simp
        linarith
      have hbdd_b : BddBelow Sb := ⟨0, hnonneg_b⟩
      have hnonempty_a : Sa.Nonempty := ⟨1, hmem_a⟩
      exact le_csInf hnonempty_a (fun y hy => csInf_le hbdd_b (hsub hy))
    have hbounds : ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
        0 ≤ gaussianTradeOff μ α ∧ gaussianTradeOff μ α ≤ 1 := by
      intro α hα
      rw [gaussianTradeOff, tradeOff]
      let Q := ProbabilityTheory.gaussianReal μ 1
      let S : Set ℝ := {y | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂(ProbabilityTheory.gaussianReal 0 1)) ≤ α ∧
        y = 1 - ∫ ω, φ ω ∂Q}
      have hmem : (1 : ℝ) ∈ S := by
        refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
        · intro ω; simp
        · simp [hα.1]
        · simp
      have hnonneg : ∀ y ∈ S, 0 ≤ y := by
        rintro y ⟨φ, hφm, hφb, hφα, rfl⟩
        have hφint : Integrable φ Q := by
          exact Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφb ω).1]
            exact (hφb ω).2)
        have h1int : Integrable (fun _ : ℝ => (1 : ℝ)) Q := integrable_const _
        have hint : ∫ ω, φ ω ∂Q ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
          integral_mono hφint h1int (fun ω => (hφb ω).2)
        have hint1 : ∫ _ : ℝ, (1 : ℝ) ∂Q = 1 := by simp
        linarith
      have hbdd : BddBelow S := ⟨0, hnonneg⟩
      have hnonempty : S.Nonempty := ⟨1, hmem⟩
      constructor
      · exact le_csInf hnonempty hnonneg
      · exact csInf_le hbdd hmem
    have h0 : gaussianTradeOff μ 0 = 1 := by
      unfold gaussianTradeOff tradeOff
      let P := ProbabilityTheory.gaussianReal (0 : ℝ) 1
      let Q := ProbabilityTheory.gaussianReal μ 1
      let S : Set ℝ := {y | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ 0 ∧ y = 1 - ∫ ω, φ ω ∂Q}
      have hmem : (1 : ℝ) ∈ S := by
        refine ⟨fun _ => 0, measurable_const, ?_, ?_, ?_⟩
        · intro ω; simp
        · simp
        · simp
      have hQP : Q ≪ P :=
        (ProbabilityTheory.gaussianReal_absolutelyContinuous μ (by norm_num : (1 : NNReal) ≠ 0)).trans
          (ProbabilityTheory.gaussianReal_absolutelyContinuous' (0 : ℝ) (by norm_num : (1 : NNReal) ≠ 0))
      have h_all : ∀ y ∈ S, y = 1 := by
        rintro y ⟨φ, hφm, hφb, hφlev, rfl⟩
        have hφintP : Integrable φ P := by
          exact Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφb ω).1]
            exact (hφb ω).2)
        have hintP_nonneg : 0 ≤ ∫ ω, φ ω ∂P :=
          integral_nonneg (fun ω => (hφb ω).1)
        have hintP_zero : ∫ ω, φ ω ∂P = 0 := le_antisymm hφlev hintP_nonneg
        have hφP : φ =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω => (hφb ω).1) hφintP).1 hintP_zero
        have hPzero : P {ω | φ ω ≠ 0} = 0 := by
          simpa [ae_iff] using hφP
        have hQzero : Q {ω | φ ω ≠ 0} = 0 := hQP hPzero
        have hφQ : φ =ᵐ[Q] 0 := by
          simpa [ae_iff] using hQzero
        have hφintQ : Integrable φ Q := by
          exact Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφb ω).1]
            exact (hφb ω).2)
        have hintQ_zero : ∫ ω, φ ω ∂Q = 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω => (hφb ω).1) hφintQ).2 hφQ
        simp [hintQ_zero]
      have hbdd : BddBelow S := ⟨1, fun y hy => by rw [h_all y hy]⟩
      have hnonempty : S.Nonempty := ⟨1, hmem⟩
      exact le_antisymm (csInf_le hbdd hmem) (le_csInf hnonempty (fun y hy => by rw [h_all y hy]))
    have h1 : gaussianTradeOff μ 1 = 0 := by
      rw [gaussianTradeOff, tradeOff]
      let P := ProbabilityTheory.gaussianReal (0 : ℝ) 1
      let Q := ProbabilityTheory.gaussianReal μ 1
      let S : Set ℝ := {y | ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) ∧
        (∫ ω, φ ω ∂P) ≤ 1 ∧ y = 1 - ∫ ω, φ ω ∂Q}
      have hmem : (0 : ℝ) ∈ S := by
        refine ⟨fun _ => 1, measurable_const, ?_, ?_, ?_⟩
        · intro ω; simp
        · simp
        · simp
      have hnonneg : ∀ y ∈ S, 0 ≤ y := by
        rintro y ⟨φ, hφm, hφb, hφα, rfl⟩
        have hφint : Integrable φ Q := by
          exact Integrable.of_bound hφm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hφb ω).1]
            exact (hφb ω).2)
        have h1int : Integrable (fun _ : ℝ => (1 : ℝ)) Q := integrable_const _
        have hint : ∫ ω, φ ω ∂Q ≤ ∫ _ : ℝ, (1 : ℝ) ∂Q :=
          integral_mono hφint h1int (fun ω => (hφb ω).2)
        have hint1 : ∫ _ : ℝ, (1 : ℝ) ∂Q = 1 := by simp
        linarith
      have hbdd : BddBelow S := ⟨0, hnonneg⟩
      have hnonempty : S.Nonempty := ⟨0, hmem⟩
      exact le_antisymm (csInf_le hbdd hmem) (le_csInf hnonempty hnonneg)
    have hcont : ContinuousOn (gaussianTradeOff μ) (Set.Icc (0 : ℝ) 1) := by
      let P : Measure ℝ := ProbabilityTheory.gaussianReal (0 : ℝ) 1
      haveI : NoAtoms P :=
        ProbabilityTheory.noAtoms_gaussianReal (by norm_num : (1 : NNReal) ≠ 0)
      have hPcont : Continuous (fun x : ℝ => (ProbabilityTheory.cdf P) x) :=
        Statlib.StatFoundation.Convergence.cdf_continuous_of_noAtoms P inferInstance inferInstance
      haveI : P.IsOpenPosMeasure :=
        MeasureTheory.Measure.AbsolutelyContinuous.isOpenPosMeasure (μ := (volume : Measure ℝ)) (ν := P)
          (ProbabilityTheory.gaussianReal_absolutelyContinuous' (0 : ℝ)
            (by norm_num : (1 : NNReal) ≠ 0))
      have hcdf_pos : ∀ t : ℝ, 0 < (ProbabilityTheory.cdf P) t := by
        intro t
        have hpos : 0 < P (Set.Iio t) :=
          isOpen_Iio.measure_pos P ⟨t - 1, Set.mem_Iio.mpr (by linarith)⟩
        have hpos' : 0 < P (Set.Iic t) :=
          lt_of_lt_of_le hpos (MeasureTheory.measure_mono fun x hx => Set.mem_Iic.mpr (le_of_lt hx))
        rw [ProbabilityTheory.cdf_eq_real P t, MeasureTheory.Measure.real]
        exact ENNReal.toReal_pos hpos'.ne' (MeasureTheory.measure_ne_top P _)
      have hcdf_lt_one : ∀ t : ℝ, (ProbabilityTheory.cdf P) t < 1 := by
        intro t
        have hpos : 0 < P (Set.Ioi t) :=
          isOpen_Ioi.measure_pos P ⟨t + 1, Set.mem_Ioi.mpr (by linarith)⟩
        have hrealpos : 0 < P.real (Set.Ioi t) := by
          rw [MeasureTheory.Measure.real]
          exact ENNReal.toReal_pos hpos.ne' (MeasureTheory.measure_ne_top P _)
        have hcompl := MeasureTheory.measureReal_compl (μ := P) (s := Set.Ioi t) measurableSet_Ioi
        have hcomplSet : (Set.Ioi t)ᶜ = Set.Iic t := by ext x; simp
        have huniv : P.real Set.univ = 1 := by simp [MeasureTheory.Measure.real]
        rw [ProbabilityTheory.cdf_eq_real P t, ← hcomplSet, hcompl, huniv]
        linarith
      have hinter : ContinuousOn (gaussianTradeOff μ) (Set.Ioo (0 : ℝ) 1) := by
        have hmap : Continuous (fun α : ℝ => (μ, α)) := by fun_prop
        have hmaps : Set.MapsTo (fun α : ℝ => (μ, α)) (Set.Ioo (0 : ℝ) 1)
            (Set.Ici (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
          intro α hα
          exact ⟨hμ, hα⟩
        simpa using hjoint.comp hmap.continuousOn hmaps
      have hcdf_of_exists : ∀ {β q : ℝ}, 0 < β →
          ENNReal.ofReal β = P (Set.Iic q) → (ProbabilityTheory.cdf P) q = β := by
        intro β q hβ h
        have hr := congrArg ENNReal.toReal h
        have hreal : β = P.real (Set.Iic q) := by
          simpa [MeasureTheory.Measure.real, ENNReal.toReal_ofReal hβ.le] using hr
        rw [ProbabilityTheory.cdf_eq_real P q]
        exact hreal.symm
      have hcont0 : ContinuousWithinAt (gaussianTradeOff μ) (Set.Icc (0 : ℝ) 1) 0 := by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hmemTop : Set.Ioi (1 - ε) ∈ 𝓝 (1 : ℝ) :=
          isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr (by linarith))
        have hev := (ProbabilityTheory.tendsto_cdf_atTop P).eventually hmemTop
        rw [Filter.eventually_atTop] at hev
        obtain ⟨x0, hx0⟩ := hev
        have hx0c : 1 - ε < (ProbabilityTheory.cdf P) x0 := hx0 x0 le_rfl
        let β := ((ProbabilityTheory.cdf P) (x0 + μ) + 1) / 2
        have hcxl := hcdf_lt_one (x0 + μ)
        have hβ0 : 0 < β := by
          dsimp [β]
          have hnn := ProbabilityTheory.cdf_nonneg P (x0 + μ)
          linarith
        have hβ1 : β < 1 := by dsimp [β]; linarith
        obtain ⟨q, hq⟩ :=
          Statlib.StatFoundation.Convergence.exists_exactQuantile_cdf_continuous P hPcont β hβ0 hβ1
        have hcq : (ProbabilityTheory.cdf P) q = β := hcdf_of_exists hβ0 hq
        have hqgt : x0 + μ < q := by
          by_contra hle
          have hle' : q ≤ x0 + μ := le_of_not_gt hle
          have hmono := ProbabilityTheory.monotone_cdf P hle'
          rw [hcq] at hmono
          dsimp [β] at hmono
          linarith
        let α0 := 1 - β
        have hα0_mem : α0 ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by dsimp [α0]; linarith, by dsimp [α0]; linarith⟩
        have hqβ : 1 - α0 = β := by dsimp [α0]; ring
        have hfα0 : 1 - ε < gaussianTradeOff μ α0 := by
          have hf := hformula μ hμ α0 hα0_mem q (by rw [hqβ]; exact hcq)
          rw [hf]
          have hsub : x0 < q - μ := by linarith
          have hm := ProbabilityTheory.monotone_cdf P hsub.le
          exact lt_of_lt_of_le hx0c (by simpa [P] using hm)
        refine ⟨α0, hα0_mem.1, ?_⟩
        intro y hy hyδ
        have hylt : y < α0 := by
          have hδabs : |y - 0| < α0 := by simpa [Real.dist_eq] using hyδ
          linarith [(abs_lt.mp hδabs).2]
        have hfy_ge : gaussianTradeOff μ α0 ≤ gaussianTradeOff μ y :=
          hanti hy (Set.mem_Icc.mpr ⟨hα0_mem.1.le, hα0_mem.2.le⟩) hylt.le
        have hfy_le : gaussianTradeOff μ y ≤ 1 := (hbounds y hy).2
        rw [Real.dist_eq, h0]
        exact abs_lt.mpr ⟨by linarith, by linarith⟩
      have hcont1 : ContinuousWithinAt (gaussianTradeOff μ) (Set.Icc (0 : ℝ) 1) 1 := by
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        have hmemBot : Set.Iio ε ∈ 𝓝 (0 : ℝ) := isOpen_Iio.mem_nhds hε
        have hev := (ProbabilityTheory.tendsto_cdf_atBot P).eventually hmemBot
        rw [Filter.eventually_atBot] at hev
        obtain ⟨x0, hx0⟩ := hev
        have hx0c : (ProbabilityTheory.cdf P) x0 < ε := hx0 x0 le_rfl
        let β := (ProbabilityTheory.cdf P) (x0 + μ) / 2
        have hcpos := hcdf_pos (x0 + μ)
        have hβ0 : 0 < β := by dsimp [β]; linarith
        have hβ1 : β < 1 := by dsimp [β]; linarith [hcdf_lt_one (x0 + μ)]
        obtain ⟨q, hq⟩ :=
          Statlib.StatFoundation.Convergence.exists_exactQuantile_cdf_continuous P hPcont β hβ0 hβ1
        have hcq : (ProbabilityTheory.cdf P) q = β := hcdf_of_exists hβ0 hq
        have hqlt : q < x0 + μ := by
          by_contra hge
          have hge' : x0 + μ ≤ q := le_of_not_gt hge
          have hmono := ProbabilityTheory.monotone_cdf P hge'
          rw [hcq] at hmono
          dsimp [β] at hmono
          linarith
        let α0 := 1 - β
        have hα0_mem : α0 ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨by dsimp [α0]; linarith, by dsimp [α0]; linarith⟩
        have hqβ : 1 - α0 = β := by dsimp [α0]; ring
        have hfα0 : gaussianTradeOff μ α0 < ε := by
          have hf := hformula μ hμ α0 hα0_mem q (by rw [hqβ]; exact hcq)
          rw [hf]
          have hsub : q - μ < x0 := by linarith
          have hm := ProbabilityTheory.monotone_cdf P hsub.le
          exact lt_of_le_of_lt (by simpa [P] using hm) hx0c
        refine ⟨β, hβ0, ?_⟩
        intro y hy hyδ
        have hygt : α0 < y := by
          have hδabs : |y - 1| < β := by simpa [Real.dist_eq] using hyδ
          dsimp [α0]
          linarith [(abs_lt.mp hδabs).1]
        have hfy_le : gaussianTradeOff μ y ≤ gaussianTradeOff μ α0 :=
          hanti (Set.mem_Icc.mpr ⟨hα0_mem.1.le, hα0_mem.2.le⟩) hy hygt.le
        have hfy_ge : 0 ≤ gaussianTradeOff μ y := (hbounds y hy).1
        rw [Real.dist_eq, h1, sub_zero, abs_of_nonneg hfy_ge]
        linarith
      intro x hx
      by_cases hx0 : x = 0
      · subst x
        exact hcont0
      by_cases hx1 : x = 1
      · subst x
        exact hcont1
      have hxIoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩
      exact ((hinter x hxIoo).continuousAt (Ioo_mem_nhds hxIoo.1 hxIoo.2)).continuousWithinAt
    exact ⟨hanti, hbounds, h0, h1, hcont⟩
  /- @proof-region region.target-node.session.1670b65b84752ec7 end -/

end Statlib.Imported

