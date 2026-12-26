import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_3765126008_56cd6b27_d9381268
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ProvedNodes.Node_791034694_146f2b35_f0d14e85
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_103826e30030eda123b2
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1



open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem stat_lower_full_second_moment_988f2f43 : ∀ (k : ℕ → ℕ) (hk_poly : PositivePolynomialOrder k)
    (hk_le : ∀ᶠ m in atTop, k m ≤ m)
    (μ : ℕ → ℝ) (hμ : ∀ m, 0 < μ m)
    (hμ_ll : PolyLL μ (muStat k))
    (Δ : ∀ m, (Edge m → ℝ) → ℝ) (hΔ : IsTestSeq Δ),
    (1 : ℝ) ≤ Filter.liminf (fun m => risk m (k m) (μ m) (Δ m)) atTop ∧
      ¬ StrongDetection k μ Δ := by
  /- @proof-region region.target-node.session.69e37f3d7957ada9 begin -/
  intro k hk_poly hk_le μ hμ hμ_ll Δ hΔ
  have hL2 :
      Tendsto
        (fun m : ℕ =>
          ∫ y : Edge m → ℝ, (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂nullMeasure m)
        atTop (𝓝 1) := by
    exact l2_convergence_mixture_likelihood_56cd6b27 k hk_poly hk_le μ hμ hμ_ll
  have hrisk :
      Filter.liminf (fun m => risk m (k m) (μ m) (Δ m)) atTop ≥ 1 := by
    have hnull_univ : ∀ m : ℕ, (nullMeasure m) Set.univ = 1 := by
      intro m
      simp [nullMeasure]
    have hcond_univ : ∀ (m k : ℕ) (μ : ℝ) (π : Equiv.Perm (Fin m)),
        (conditionalMeasure m k μ π) Set.univ = 1 := by
      intro m k μ π
      classical
      simp [conditionalMeasure]
    have hmix_univ : ∀ (m k : ℕ) (μ : ℝ),
        (mixtureMeasure m k μ) Set.univ = 1 := by
      intro m k μ
      classical
      haveI : Nonempty (Equiv.Perm (Fin m)) := ⟨Equiv.refl (Fin m)⟩
      have hcard_ne : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ 0 := by
        exact_mod_cast (Fintype.card_ne_zero (α := Equiv.Perm (Fin m)))
      have hcard_top : (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≠ ⊤ :=
        ENNReal.natCast_ne_top _
      simp [mixtureMeasure, hcond_univ, ENNReal.inv_mul_cancel hcard_ne hcard_top]
    have hdensity : ∀ (m : ℕ), k m ≤ m →
        ∀ s : Set (Edge m → ℝ), MeasurableSet s →
          (mixtureMeasure m (k m) (μ m)).real s =
            ∫ y in s, likelihoodRatio m (k m) (μ m) y ∂nullMeasure m := by
      intro m hkm s hs
      let P := mixtureMeasure m (k m) (μ m)
      let Q := nullMeasure m
      let L := likelihoodRatio m (k m) (μ m)
      haveI hQfin : IsFiniteMeasure Q :=
        ⟨by simp [Q, hnull_univ m]⟩
      haveI hPfin : IsFiniteMeasure P :=
        ⟨by simp [P, hmix_univ m (k m) (μ m)]⟩
      rcases clique_likelihood_kernel_146f2b35 m (k m) hkm (μ m) with
        ⟨_, _, _, _, hmean, hLp, _⟩
      have hLint : Integrable L Q := hLp.integrable (by norm_num)
      have hfinite_s : P s ≠ ⊤ := by
        have hslt : P s < ⊤ := lt_of_le_of_lt (measure_mono (Set.subset_univ s)) (by
          simp [P, hmix_univ m (k m) (μ m)])
        exact hslt.ne
      have hfinite_sc : P sᶜ ≠ ⊤ := by
        have hslt : P sᶜ < ⊤ := lt_of_le_of_lt (measure_mono (Set.subset_univ sᶜ)) (by
          simp [P, hmix_univ m (k m) (μ m)])
        exact hslt.ne
      have hle_s : ∫ y in s, L y ∂Q ≤ P.real s := by
        exact Measure.setIntegral_toReal_rnDeriv_le (μ := P) (ν := Q) hfinite_s
      have hle_sc : ∫ y in sᶜ, L y ∂Q ≤ P.real sᶜ := by
        exact Measure.setIntegral_toReal_rnDeriv_le (μ := P) (ν := Q) hfinite_sc
      have hsum_int : ∫ y in s, L y ∂Q + ∫ y in sᶜ, L y ∂Q = 1 := by
        rw [integral_add_compl hs hLint]
        exact hmean
      have hsum_P : P.real s + P.real sᶜ = 1 := by
        rw [measureReal_add_measureReal_compl hs]
        simp [P, hmix_univ m (k m) (μ m), Measure.real]
      linarith
    have hrisk_bound : ∀ m : ℕ, k m ≤ m →
        1 - Real.sqrt
            ((∫ y : Edge m → ℝ,
                (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂nullMeasure m) - 1) ≤
          risk m (k m) (μ m) (Δ m) := by
      intro m hkm
      let P := mixtureMeasure m (k m) (μ m)
      let Q := nullMeasure m
      let L := likelihoodRatio m (k m) (μ m)
      haveI hQfin : IsFiniteMeasure Q :=
        ⟨by simp [Q, hnull_univ m]⟩
      haveI hPfin : IsFiniteMeasure P :=
        ⟨by simp [P, hmix_univ m (k m) (μ m)]⟩
      rcases clique_likelihood_kernel_146f2b35 m (k m) hkm (μ m) with
        ⟨_, _, _, _, hmean, hLp, _⟩
      have hLint : Integrable L Q := hLp.integrable (by norm_num)
      have hΔm : Measurable (Δ m) := (hΔ m).1
      have hΔvals : ∀ y, Δ m y = 0 ∨ Δ m y = 1 := (hΔ m).2
      let A : Set (Edge m → ℝ) := {y | Δ m y = 1}
      have hsA : MeasurableSet A := by
        exact hΔm (measurableSet_singleton (1 : ℝ))
      have hzero_eq : {y : Edge m → ℝ | Δ m y = 0} = Aᶜ := by
        ext y
        constructor
        · intro hy
          exact fun h1 => by
            change Δ m y = 1 at h1
            rw [hy] at h1
            norm_num at h1
        · intro hy
          rcases hΔvals y with h0 | h1
          · exact h0
          · exact False.elim (hy (by simp [A, h1]))
      have hAc_int : ∫ y in Aᶜ, L y ∂Q = 1 - ∫ y in A, L y ∂Q := by
        have hadd : ∫ y in A, L y ∂Q + ∫ y in Aᶜ, L y ∂Q = 1 := by
          rw [integral_add_compl hsA hLint]
          exact hmean
        linarith
      have hOneA : ∫ y in A, (1 : ℝ) ∂Q = Q.real A := by
        rw [setIntegral_const]
        simp
      have hsubA : ∫ y in A, (L y - 1) ∂Q = ∫ y in A, L y ∂Q - Q.real A := by
        rw [integral_sub hLint.integrableOn (integrable_const (1 : ℝ)).integrableOn, hOneA]
      have hrisk_formula : risk m (k m) (μ m) (Δ m) =
          1 - ∫ y in A, (L y - 1) ∂Q := by
        calc
          risk m (k m) (μ m) (Δ m) = Q.real A + P.real {y | Δ m y = 0} := by
            simp [risk, Q, P, A]
          _ = Q.real A + P.real Aᶜ := by rw [hzero_eq]
          _ = Q.real A + ∫ y in Aᶜ, L y ∂Q := by
            rw [hdensity m hkm Aᶜ hsA.compl]
          _ = Q.real A + (1 - ∫ y in A, L y ∂Q) := by rw [hAc_int]
          _ = 1 - (∫ y in A, L y ∂Q - Q.real A) := by ring
          _ = 1 - ∫ y in A, (L y - 1) ∂Q := by rw [hsubA]
      have hFsq : ∫ y : Edge m → ℝ, (L y - 1) ^ 2 ∂Q =
          (∫ y : Edge m → ℝ, L y ^ 2 ∂Q) - 1 := by
        have hLsq : Integrable (fun y : Edge m → ℝ => L y ^ 2) Q :=
          hLp.integrable_sq
        have h2L : Integrable (fun y : Edge m → ℝ => (2 : ℝ) * L y) Q :=
          hLint.const_mul 2
        have hOne : Integrable (fun _ : Edge m → ℝ => (1 : ℝ)) Q :=
          integrable_const (1 : ℝ)
        have hpoint : (fun y : Edge m → ℝ => (L y - 1) ^ 2) =
            fun y => (L y ^ 2 - (2 : ℝ) * L y) + 1 := by
          funext y
          ring
        rw [hpoint]
        rw [integral_add (f := fun y : Edge m → ℝ => L y ^ 2 - (2 : ℝ) * L y)
          (g := fun _ : Edge m → ℝ => (1 : ℝ)) (hLsq.sub h2L) hOne]
        rw [integral_sub (f := fun y : Edge m → ℝ => L y ^ 2)
          (g := fun y : Edge m → ℝ => (2 : ℝ) * L y) hLsq h2L]
        have h2int : ∫ y : Edge m → ℝ, (2 : ℝ) * L y ∂Q = 2 := by
          rw [integral_const_mul]
          have hmean' : ∫ y : Edge m → ℝ, L y ∂Q = 1 := hmean
          rw [hmean']
          norm_num
        rw [h2int]
        simp [Q, hnull_univ, Measure.real]
        ring
      have hcauchy : ∫ y in A, (L y - 1) ∂Q ≤
          Real.sqrt (∫ y : Edge m → ℝ, (L y - 1) ^ 2 ∂Q) := by
        let F : (Edge m → ℝ) → ℝ := fun y => L y - 1
        let g : (Edge m → ℝ) → ℝ := A.indicator (fun _ => (1 : ℝ))
        have hconst1 : MemLp (fun _ : Edge m → ℝ => (1 : ℝ)) 2 Q :=
          memLp_const (1 : ℝ)
        have hFmem : MemLp F 2 Q := by
          simpa [F] using hLp.sub hconst1
        have hFint : Integrable F Q := hFmem.integrable (by norm_num)
        have hQ_A_ne_top : Q A ≠ ⊤ := measure_ne_top Q A
        have hgmem : MemLp g 2 Q := by
          have h := memLp_indicator_const (μ := Q) (s := A) (2 : ENNReal) hsA
            (1 : ℝ) (Or.inr hQ_A_ne_top)
          simpa [g] using h
        have hleft_int : Integrable (fun y : Edge m → ℝ => g y * F y) Q := by
          have h := hFint.indicator hsA
          simpa [g, Set.indicator] using h
        have hright_int : Integrable (fun y : Edge m → ℝ => ‖g y‖ * ‖F y‖) Q := by
          have h := hFint.norm.indicator hsA
          convert h using 1
          funext y
          by_cases hy : y ∈ A <;> simp [g, hy, Set.indicator]
        have hmono : ∫ y : Edge m → ℝ, g y * F y ∂Q ≤
            ∫ y : Edge m → ℝ, ‖g y‖ * ‖F y‖ ∂Q := by
          apply integral_mono hleft_int hright_int
          intro y
          by_cases hy : y ∈ A
          · simpa [g, hy, Real.norm_eq_abs] using le_abs_self (F y)
          · simp [g, hy]
        have hgFeq : (fun y : Edge m → ℝ => g y * F y) = A.indicator F := by
          funext y
          by_cases hy : y ∈ A <;> simp [g, hy]
        have hset_eq : ∫ y in A, F y ∂Q =
            ∫ y : Edge m → ℝ, g y * F y ∂Q := by
          rw [hgFeq, integral_indicator hsA]
        have hholder :
            ∫ y : Edge m → ℝ, ‖g y‖ * ‖F y‖ ∂Q ≤
              (∫ y : Edge m → ℝ, ‖g y‖ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) *
                (∫ y : Edge m → ℝ, ‖F y‖ ^ (2 : ℝ) ∂Q) ^ (1 / 2 : ℝ) := by
          exact MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
            (μ := Q) (f := g) (g := F) (p := (2 : ℝ)) (q := (2 : ℝ))
            Real.HolderConjugate.two_two (by simpa using hgmem)
            (by simpa using hFmem)
        have hIntG : ∫ y : Edge m → ℝ, ‖g y‖ ^ (2 : ℝ) ∂Q = Q.real A := by
          have hpoint : (fun y : Edge m → ℝ => ‖g y‖ ^ (2 : ℝ)) =
              fun y => g y := by
            funext y
            by_cases hy : y ∈ A <;> simp [g, hy]
          rw [hpoint]
          change ∫ y : Edge m → ℝ, A.indicator (fun _ => (1 : ℝ)) y ∂Q = Q.real A
          rw [integral_indicator hsA, setIntegral_const]
          simp
        have hIntF : ∫ y : Edge m → ℝ, ‖F y‖ ^ (2 : ℝ) ∂Q =
            ∫ y : Edge m → ℝ, F y ^ 2 ∂Q := by
          congr 1
          funext y
          rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, sq_abs]
        rw [hIntG, hIntF] at hholder
        have hQA_nonneg : 0 ≤ Q.real A := measureReal_nonneg
        have hQA_le : Q.real A ≤ 1 := by
          have h1 : Q A ≤ Q Set.univ := measure_mono (Set.subset_univ A)
          have h2 : Q Set.univ = 1 := by simpa [Q] using hnull_univ m
          have h3 : Q A ≤ (1 : ENNReal) := by rwa [h2] at h1
          have h4 := ENNReal.toReal_mono (by simp) h3
          simpa [Measure.real] using h4
        have hG_le : (Q.real A) ^ (1 / 2 : ℝ) ≤ 1 := by
          have : Real.sqrt (Q.real A) ≤ 1 := Real.sqrt_le_one.mpr hQA_le
          simpa [Real.sqrt_eq_rpow] using this
        have hsecond_nonneg :
            0 ≤ (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) ^ (1 / 2 : ℝ) :=
          Real.rpow_nonneg (integral_nonneg (fun y => sq_nonneg (F y))) _
        have hprod_le :
            (Q.real A) ^ (1 / 2 : ℝ) *
                (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) ^ (1 / 2 : ℝ) ≤
              Real.sqrt (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) := by
          calc
            (Q.real A) ^ (1 / 2 : ℝ) *
                (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) ^ (1 / 2 : ℝ) ≤
                1 * (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hG_le hsecond_nonneg
            _ = (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) ^ (1 / 2 : ℝ) := by ring
            _ = Real.sqrt (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) := by
              rw [Real.sqrt_eq_rpow]
        calc
          ∫ y in A, F y ∂Q = ∫ y : Edge m → ℝ, g y * F y ∂Q := hset_eq
          _ ≤ ∫ y : Edge m → ℝ, ‖g y‖ * ‖F y‖ ∂Q := hmono
          _ ≤ (Q.real A) ^ (1 / 2 : ℝ) *
                (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) ^ (1 / 2 : ℝ) := hholder
          _ ≤ Real.sqrt (∫ y : Edge m → ℝ, F y ^ 2 ∂Q) := hprod_le
      rw [hrisk_formula, ← hFsq]
      linarith
    let v : ℕ → ℝ := fun m =>
      1 - Real.sqrt
        ((∫ y : Edge m → ℝ,
            (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂nullMeasure m) - 1)
    have harg :
        Tendsto
          (fun m : ℕ =>
            (∫ y : Edge m → ℝ,
                (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂nullMeasure m) - 1)
          atTop (𝓝 0) := by
      simpa using hL2.sub_const 1
    have hsqrt0 :
        Tendsto
          (fun m : ℕ =>
            Real.sqrt
              ((∫ y : Edge m → ℝ,
                  (likelihoodRatio m (k m) (μ m) y) ^ 2 ∂nullMeasure m) - 1))
          atTop (𝓝 0) := by
      simpa using harg.sqrt
    have hv : Tendsto v atTop (𝓝 1) := by
      have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) :=
        tendsto_const_nhds
      simpa [v] using hconst.sub hsqrt0
    have hevent :
        ∀ᶠ m in atTop, v m ≤ risk m (k m) (μ m) (Δ m) := by
      filter_upwards [hk_le] with m hkm
      simpa [v] using hrisk_bound m hkm
    have hlimv : Filter.liminf v atTop = 1 := hv.liminf_eq
    have hrisk_le_two :
        ∀ m : ℕ, risk m (k m) (μ m) (Δ m) ≤ 2 := by
      intro m
      let Q := nullMeasure m
      let P := mixtureMeasure m (k m) (μ m)
      haveI hQfin : IsFiniteMeasure Q :=
        ⟨by simp [Q, hnull_univ m]⟩
      haveI hPfin : IsFiniteMeasure P :=
        ⟨by simp [P, hmix_univ m (k m) (μ m)]⟩
      have hQle : Q.real {y : Edge m → ℝ | Δ m y = 1} ≤ 1 := by
        have h1 : Q {y : Edge m → ℝ | Δ m y = 1} ≤ Q Set.univ :=
          measure_mono (Set.subset_univ _)
        have hQuni : Q Set.univ = 1 := by simpa [Q] using hnull_univ m
        have h2 : Q {y : Edge m → ℝ | Δ m y = 1} ≤ (1 : ENNReal) := by
          rwa [hQuni] at h1
        have h3 := ENNReal.toReal_mono (by simp) h2
        simpa [Measure.real] using h3
      have hPle : P.real {y : Edge m → ℝ | Δ m y = 0} ≤ 1 := by
        have h1 : P {y : Edge m → ℝ | Δ m y = 0} ≤ P Set.univ :=
          measure_mono (Set.subset_univ _)
        have hPuni : P Set.univ = 1 := by
          simpa [P] using hmix_univ m (k m) (μ m)
        have h2 : P {y : Edge m → ℝ | Δ m y = 0} ≤ (1 : ENNReal) := by
          rwa [hPuni] at h1
        have h3 := ENNReal.toReal_mono (by simp) h2
        simpa [Measure.real] using h3
      simp [risk, Q, P]
      linarith
    have hBoundV : Filter.IsBoundedUnder (fun x1 x2 : ℝ => x1 ≥ x2) atTop v :=
      hv.isBoundedUnder_ge
    have hBoundRisk : Filter.IsBoundedUnder (fun x1 x2 : ℝ => x1 ≤ x2) atTop
        (fun m => risk m (k m) (μ m) (Δ m)) :=
      Filter.isBoundedUnder_of_eventually_le (Eventually.of_forall hrisk_le_two)
    have hCoboundRisk :
        Filter.IsCoboundedUnder (fun x1 x2 : ℝ => x1 ≥ x2) atTop
          (fun m => risk m (k m) (μ m) (Δ m)) :=
      hBoundRisk.isCoboundedUnder_ge
    have hlimle : Filter.liminf v atTop ≤
        Filter.liminf (fun m => risk m (k m) (μ m) (Δ m)) atTop :=
      Filter.liminf_le_liminf hevent hBoundV hCoboundRisk
    rw [hlimv] at hlimle
    exact hlimle
  refine ⟨hrisk, ?_⟩
  intro hstrong
  have hlim0 :
      Filter.liminf (fun m => risk m (k m) (μ m) (Δ m)) atTop = 0 :=
    hstrong.liminf_eq
  rw [hlim0] at hrisk
  norm_num at hrisk
  /- @proof-region region.target-node.session.69e37f3d7957ada9 end -/

end Statlib.Imported

