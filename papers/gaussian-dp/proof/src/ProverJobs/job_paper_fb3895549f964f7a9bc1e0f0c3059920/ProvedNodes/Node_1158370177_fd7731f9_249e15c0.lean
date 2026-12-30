import Lean
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Vocabulary
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Base
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_2412950199_ca2331a3_200aa2e6
import ProverJobs.job_paper_fb3895549f964f7a9bc1e0f0c3059920.ProvedNodes.Node_3110702112_18716fab_4109c8f0

namespace PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920


open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_fb3895549f964f7a9bc1e0f0c3059920.Statlib

set_option autoImplicit false in
theorem canonical_loglr_moments_fd7731f9 : ∀ {n : ℕ} (hn : 0 < n)
    (f : Fin n → ℝ → ℝ)
    (hsym : ∀ i : Fin n, IsSymmetricTradeOff (f i))
    (hk3 : ∀ i : Fin n, kappa3 (f i) < (⊤ : ℝ≥0∞))
    (hvar : 0 < varianceTerm f),
    let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Q : Fin n → Measure ℝ := fun i =>
      U.withDensity (fun x : ℝ => ENNReal.ofReal (-deriv (f i) (1 - x)))
    let P0 : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => U)
    let P1 : Measure (Fin n → ℝ) := Measure.pi Q
    let L : Fin n → (Fin n → ℝ) → ℝ := fun i x =>
      Real.log (-deriv (f i) (1 - x i))
    let T : (Fin n → ℝ) → ℝ := fun x => ∑ i : Fin n, L i x
    IsProbabilityMeasure U ∧
    (∀ i : Fin n, IsProbabilityMeasure (Q i)) ∧
    (∀ (i : Fin n) (α : ℝ), α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff U (Q i) α = f i α) ∧
    iIndepFun L P0 ∧
    iIndepFun L P1 ∧
    (∀ i : Fin n, Measurable (L i)) ∧
    (∀ i : Fin n, Integrable (L i) P0) ∧
    (∀ i : Fin n, Integrable (L i) P1) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => (L i x) ^ 2) P0) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => (L i x) ^ 2) P1) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |L i x| ^ 3) P0) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |L i x| ^ 3) P1) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |L i x + klVec f i| ^ 3) P0) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |L i x - klVec f i| ^ 3) P0) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |L i x + klVec f i| ^ 3) P1) ∧
    (∀ i : Fin n, Integrable (fun x : Fin n → ℝ => |L i x - klVec f i| ^ 3) P1) ∧
    (∀ i : Fin n, ∫ x, L i x ∂P0 = -klVec f i) ∧
    (∀ i : Fin n, ∫ x, L i x ∂P1 = klVec f i) ∧
    (∀ i : Fin n, variance (L i) P0 = kappa2Vec f i - (klVec f i) ^ 2) ∧
    (∀ i : Fin n, variance (L i) P1 = kappa2Vec f i - (klVec f i) ^ 2) ∧
    (∀ i : Fin n, ∫ x, |L i x + klVec f i| ^ 3 ∂P0 = barKappa3Vec f i) ∧
    (∀ i : Fin n, ∫ x, |L i x - klVec f i| ^ 3 ∂P1 = barKappa3Vec f i) ∧
    (∫ x, T x ∂P0 = -l1Norm (klVec f)) ∧
    (∫ x, T x ∂P1 = l1Norm (klVec f)) ∧
    (variance T P0 = varianceTerm f) ∧
    (variance T P1 = varianceTerm f) ∧
    (∑ i : Fin n, ∫ x, |L i x + klVec f i| ^ 3 ∂P0) = l1Norm (barKappa3Vec f) ∧
    (∑ i : Fin n, ∫ x, |L i x - klVec f i| ^ 3 ∂P1) = l1Norm (barKappa3Vec f) := by
  /- @proof-region region.target-node.session.17b60726007c14da begin -/
  classical
  intro n hn f hsym hk3 hvar
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let Q : Fin n → Measure ℝ := fun i =>
    U.withDensity (fun x : ℝ => ENNReal.ofReal (-deriv (f i) (1 - x)))
  let P0 : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => U)
  let P1 : Measure (Fin n → ℝ) := Measure.pi Q
  let L : Fin n → (Fin n → ℝ) → ℝ :=
    fun i ω => Real.log (-deriv (f i) (1 - ω i))
  let T : (Fin n → ℝ) → ℝ := fun ω => ∑ i : Fin n, L i ω
  change IsProbabilityMeasure U ∧
    (∀ i : Fin n, IsProbabilityMeasure (Q i)) ∧
    (∀ i : Fin n, ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 →
      tradeOff U (Q i) α = f i α) ∧
    iIndepFun L P0 ∧
    iIndepFun L P1 ∧
    (∀ i : Fin n, Measurable (L i)) ∧
    (∀ i : Fin n, Integrable (L i) P0) ∧
    (∀ i : Fin n, Integrable (L i) P1) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => (L i ω) ^ 2) P0) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => (L i ω) ^ 2) P1) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => |L i ω| ^ (3 : ℕ)) P0) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => |L i ω| ^ (3 : ℕ)) P1) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => |L i ω + klVec f i| ^ (3 : ℕ)) P0) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => |L i ω - klVec f i| ^ (3 : ℕ)) P0) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => |L i ω + klVec f i| ^ (3 : ℕ)) P1) ∧
    (∀ i : Fin n, Integrable (fun ω : Fin n → ℝ => |L i ω - klVec f i| ^ (3 : ℕ)) P1) ∧
    (∀ i : Fin n, (∫ ω, L i ω ∂P0) = -klVec f i) ∧
    (∀ i : Fin n, (∫ ω, L i ω ∂P1) = klVec f i) ∧
    (∀ i : Fin n, variance (L i) P0 = kappa2Vec f i - (klVec f i) ^ 2) ∧
    (∀ i : Fin n, variance (L i) P1 = kappa2Vec f i - (klVec f i) ^ 2) ∧
    (∀ i : Fin n, (∫ ω, |L i ω + klVec f i| ^ (3 : ℕ) ∂P0) = barKappa3Vec f i) ∧
    (∀ i : Fin n, (∫ ω, |L i ω - klVec f i| ^ (3 : ℕ) ∂P1) = barKappa3Vec f i) ∧
    (∫ ω, T ω ∂P0 = -l1Norm (klVec f)) ∧
    (∫ ω, T ω ∂P1 = l1Norm (klVec f)) ∧
    (variance T P0 = varianceTerm f) ∧
    (variance T P1 = varianceTerm f) ∧
    (∑ i : Fin n, ∫ ω, |L i ω + klVec f i| ^ (3 : ℕ) ∂P0) =
      l1Norm (barKappa3Vec f) ∧
    (∑ i : Fin n, ∫ ω, |L i ω - klVec f i| ^ (3 : ℕ) ∂P1) =
      l1Norm (barKappa3Vec f)
  have hUIoo : U = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
    apply Measure.restrict_congr_set
    rw [MeasureTheory.ae_eq_set]
    constructor
    · have hsub : Set.Icc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 ⊆ ({0, 1} : Set ℝ) := by
        intro x hx
        rcases hx with ⟨hxIcc, hxnot⟩
        simp only [Set.mem_Icc] at hxIcc
        rcases hxIcc with ⟨hx0, hx1⟩
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hxnot
        change x = 0 ∨ x = 1
        rcases hxnot with h0 | h1
        · left
          linarith
        · right
          linarith
      have hzero : volume ({0, 1} : Set ℝ) = 0 := by
        rw [Set.insert_eq]
        exact measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton (1 : ℝ))
      exact measure_mono_null hsub hzero
    · have hempty : Set.Ioo (0 : ℝ) 1 \ Set.Icc (0 : ℝ) 1 = ∅ :=
        Set.diff_eq_empty.2 Set.Ioo_subset_Icc_self
      rw [hempty]
      exact measure_empty
  haveI : IsProbabilityMeasure U := by
    rw [hUIoo]
    constructor
    simp [Measure.restrict_apply]
  have hcanon (i : Fin n) :=
    finite_tradeoff_canonical_density_ca2331a3 (f i) (hsym i) (hk3 i)
  have hshadow (i : Fin n) :=
    shadow_functional_identities_18716fab (f i) (hsym i) (hk3 i)
  have hreflect_preimage :
      (fun y : ℝ => 1 - y) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]
  have hvol_reflect : MeasurePreserving (fun y : ℝ => 1 - y)
      (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have hbase : MeasurePreserving (fun y : ℝ => (1 : ℝ) - y) volume volume :=
      Measure.measurePreserving_sub_left volume 1
    have hres := hbase.restrict_preimage (s := Set.Ioo (0 : ℝ) 1) measurableSet_Ioo
    simpa [hreflect_preimage] using hres
  have lintegral_reflect {F : ℝ → ℝ≥0∞}
      (hF : AEMeasurable F (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, F (1 - x)) =
        ∫⁻ x in Set.Ioo (0 : ℝ) 1, F x := by
    rcases hF with ⟨F', hF'meas, hF'eq⟩
    have hcomp : (fun x => F (1 - x)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun x => F' (1 - x)) :=
      hvol_reflect.quasiMeasurePreserving.ae_eq_comp hF'eq
    calc
      (∫⁻ x in Set.Ioo (0 : ℝ) 1, F (1 - x))
          = ∫⁻ x in Set.Ioo (0 : ℝ) 1, F' (1 - x) := lintegral_congr_ae hcomp
      _ = ∫⁻ x in Set.Ioo (0 : ℝ) 1, F' x :=
        hvol_reflect.lintegral_comp hF'meas
      _ = ∫⁻ x in Set.Ioo (0 : ℝ) 1, F x :=
        lintegral_congr_ae hF'eq.symm
  let D : Fin n → ℝ → ℝ := fun i x => -deriv (f i) (1 - x)
  let G : Fin n → ℝ → ℝ := fun i x => Real.log (D i x)
  have hU_cent_int (i : Fin n) :
      Integrable (fun x => |G i x + (kl (f i)).toReal| ^ (3 : ℕ)) U := by
    rcases hcanon i with
      ⟨_, _, hderneg, hDpos0, hDint0, _, _, _, _, _, hklfin, _, hbk3fin, _,
        _, _, _, _, _, _⟩
    let Di : ℝ → ℝ := D i
    let Gi : ℝ → ℝ := G i
    have hDint_U : Integrable Di U := by
      rw [hUIoo]
      exact hDint0
    have hDaem : AEMeasurable Di U := hDint_U.aestronglyMeasurable.aemeasurable
    have hGaem : AEMeasurable Gi U :=
      Real.measurable_log.comp_aemeasurable hDaem
    have hreal_aem_U : AEMeasurable (fun x => |Gi x + (kl (f i)).toReal| ^ (3 : ℕ)) U := by
      measurability
    have hraw_lt :
        (∫⁻ y in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            ((|Real.log (|deriv (f i) y|) + (kl (f i)).toReal|) ^ (3 : ℕ))) < ⊤ := by
      unfold barKappa3 at hbk3fin
      split_ifs at hbk3fin with hkl_top
      · simpa [hkl_top] using hbk3fin
      · have hder_ne : ∀ᵐ y ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
            deriv (f i) y ≠ 0 := by
          filter_upwards [hderneg] with y hy
          exact hy.2
        have hcongr :
            (∫⁻ y in Set.Ioo (0 : ℝ) 1,
              if deriv (f i) y = 0 then (⊤ : ℝ≥0∞)
              else ENNReal.ofReal
                ((|Real.log (|deriv (f i) y|) + (kl (f i)).toReal|) ^ (3 : ℕ))) =
            ∫⁻ y in Set.Ioo (0 : ℝ) 1,
              ENNReal.ofReal
                ((|Real.log (|deriv (f i) y|) + (kl (f i)).toReal|) ^ (3 : ℕ)) := by
          apply lintegral_congr_ae
          filter_upwards [hder_ne] with y hy
          rw [if_neg hy]
        rwa [hcongr] at hbk3fin
    let Fc : ℝ → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (|Gi x + (kl (f i)).toReal| ^ (3 : ℕ))
    have hFc_aem_U : AEMeasurable Fc U := by
      exact hreal_aem_U.ennreal_ofReal
    have hFc_aem_Ioo : AEMeasurable Fc (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      rw [← hUIoo]
      exact hFc_aem_U
    have hraw_eq_comp :
        (fun y => ENNReal.ofReal
          ((|Real.log (|deriv (f i) y|) + (kl (f i)).toReal|) ^ (3 : ℕ))) =ᵐ[
            volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (fun y => Fc (1 - y)) := by
      filter_upwards [hderneg] with y hy
      have hDval : D i (1 - y) = |deriv (f i) y| := by
        have hid : (1 : ℝ) - (1 - y) = y := by ring
        simp only [D, hid, abs_of_nonpos hy.1]
      dsimp [Fc, Gi, G]
      rw [hDval]
    have hGcent_lt_Ioo :
        (∫⁻ x in Set.Ioo (0 : ℝ) 1, Fc x) < ⊤ := by
      have h1 : (∫⁻ y in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            ((|Real.log (|deriv (f i) y|) + (kl (f i)).toReal|) ^ (3 : ℕ))) =
          ∫⁻ y in Set.Ioo (0 : ℝ) 1, Fc (1 - y) :=
        lintegral_congr_ae hraw_eq_comp
      rw [h1] at hraw_lt
      have h2 := lintegral_reflect hFc_aem_Ioo
      rwa [h2] at hraw_lt
    have hGcent_lt_U :
        (∫⁻ x, ENNReal.ofReal (|Gi x + (kl (f i)).toReal| ^ (3 : ℕ)) ∂U) < ⊤ := by
      rw [hUIoo]
      exact hGcent_lt_Ioo
    refine ⟨hreal_aem_U.aestronglyMeasurable, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have hcongr_norm :
        (∫⁻ x, ENNReal.ofReal
          ‖|Gi x + (kl (f i)).toReal| ^ (3 : ℕ)‖ ∂U) =
        ∫⁻ x, ENNReal.ofReal
          (|Gi x + (kl (f i)).toReal| ^ (3 : ℕ)) ∂U := by
      apply lintegral_congr
      intro x
      rw [Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg
          (abs_nonneg (Gi x + (kl (f i)).toReal)) (3 : ℕ))]
    rw [hcongr_norm]
    exact hGcent_lt_U
  have hD_aem_U (i : Fin n) : AEMeasurable (D i) U := by
    rcases hcanon i with
      ⟨_, _, _, _, hDint0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    have hDint_U : Integrable (D i) U := by
      rw [hUIoo]
      exact hDint0
    exact hDint_U.aestronglyMeasurable.aemeasurable
  have hG_aem_U (i : Fin n) : AEMeasurable (G i) U := by
    exact Real.measurable_log.comp_aemeasurable (hD_aem_U i)
  have hD_nonneg_U (i : Fin n) : ∀ᵐ x ∂U, 0 ≤ D i x := by
    rcases hcanon i with
      ⟨_, _, _, hDpos0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    rw [hUIoo]
    filter_upwards [hDpos0] with x hx
    exact hx.1
  have hU_abs3_int (i : Fin n) :
      Integrable (fun x => |G i x| ^ (3 : ℕ)) U := by
    let c := (kl (f i)).toReal
    have hconst : Integrable (fun _ : ℝ => |c| ^ (3 : ℕ)) U :=
      integrable_const _
    have hsum_int : Integrable
        (fun x => |G i x + c| ^ (3 : ℕ) + |c| ^ (3 : ℕ)) U :=
      (hU_cent_int i).add hconst
    have hupper : Integrable
        (fun x => 8 * (|G i x + c| ^ (3 : ℕ) + |c| ^ (3 : ℕ))) U :=
      hsum_int.const_mul 8
    have hstrong : AEStronglyMeasurable (fun x => |G i x| ^ (3 : ℕ)) U := by
      have h : AEMeasurable (fun x => |G i x| ^ (3 : ℕ)) U := by
        measurability
      exact h.aestronglyMeasurable
    refine MeasureTheory.integrable_of_le_of_le hstrong ?_ ?_
      (integrable_const (0 : ℝ)) hupper
    · filter_upwards with x
      exact pow_nonneg (abs_nonneg _) _
    · filter_upwards with x
      let u := |G i x + c|
      let v := |c|
      have hu : 0 ≤ u := abs_nonneg _
      have hv : 0 ≤ v := abs_nonneg _
      have ht_le : |G i x| ≤ u + v := by
        have hsub := abs_sub (G i x + c) c
        simpa [u, v, sub_eq_add_neg, abs_neg] using hsub
      have hpow_le : |G i x| ^ (3 : ℕ) ≤ (u + v) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (abs_nonneg _) ht_le 3
      have hsum3 : (u + v) ^ (3 : ℕ) ≤ 8 * (u ^ (3 : ℕ) + v ^ (3 : ℕ)) := by
        let M := max u v
        have hM : 0 ≤ M := le_trans hu (le_max_left u v)
        have hsum_le : u + v ≤ 2 * M := by
          have h1 : u ≤ M := le_max_left u v
          have h2 : v ≤ M := le_max_right u v
          linarith
        have hpow_sum : (u + v) ^ (3 : ℕ) ≤ (2 * M) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (add_nonneg hu hv) hsum_le 3
        have htwo : (2 * M) ^ (3 : ℕ) = 8 * M ^ (3 : ℕ) := by ring
        rw [htwo] at hpow_sum
        have hMpow : M ^ (3 : ℕ) ≤ u ^ (3 : ℕ) + v ^ (3 : ℕ) := by
          rcases le_total u v with huv | hvu
          · have hMv : M = v := max_eq_right huv
            rw [hMv]
            exact le_add_of_nonneg_left (pow_nonneg hu 3)
          · have hMu : M = u := max_eq_left hvu
            rw [hMu]
            exact le_add_of_nonneg_right (pow_nonneg hv 3)
        linarith
      linarith
  have hU_sq_int (i : Fin n) :
      Integrable (fun x => (G i x) ^ 2) U := by
    have hmaj : Integrable (fun x => 1 + |G i x| ^ (3 : ℕ)) U :=
      (integrable_const (1 : ℝ)).add (hU_abs3_int i)
    have hstrong : AEStronglyMeasurable (fun x => (G i x) ^ 2) U := by
      have h : AEMeasurable (fun x => (G i x) ^ 2) U := by
        measurability
      exact h.aestronglyMeasurable
    refine MeasureTheory.integrable_of_le_of_le hstrong ?_ ?_
      (integrable_const (0 : ℝ)) hmaj
    · filter_upwards with x
      exact sq_nonneg _
    · filter_upwards with x
      have ht0 : 0 ≤ |G i x| := abs_nonneg _
      have ht_le : |G i x| ^ 2 ≤ 1 + |G i x| ^ (3 : ℕ) := by
        by_cases h1 : |G i x| ≤ 1
        · have hsq : |G i x| ^ 2 ≤ 1 := pow_le_one₀ ht0 h1
          linarith [pow_nonneg ht0 3]
        · have h1' : 1 ≤ |G i x| := le_of_lt (lt_of_not_ge h1)
          have hpow : |G i x| ^ 2 ≤ |G i x| ^ (3 : ℕ) :=
            pow_le_pow_right₀ h1' (by norm_num)
          linarith
      simpa [sq_abs] using ht_le
  have hU_int (i : Fin n) : Integrable (G i) U := by
    have hmaj : Integrable (fun x => 1 + |G i x| ^ (3 : ℕ)) U :=
      (integrable_const (1 : ℝ)).add (hU_abs3_int i)
    have hneg : Integrable (fun x => -(1 + |G i x| ^ (3 : ℕ))) U := hmaj.neg
    have hstrong : AEStronglyMeasurable (G i) U := (hG_aem_U i).aestronglyMeasurable
    refine MeasureTheory.integrable_of_le_of_le hstrong ?_ ?_ hneg hmaj
    · filter_upwards with x
      have ht0 : 0 ≤ |G i x| := abs_nonneg _
      have ht_le : |G i x| ≤ 1 + |G i x| ^ (3 : ℕ) := by
        by_cases h1 : |G i x| ≤ 1
        · linarith [pow_nonneg ht0 3]
        · have h1' : 1 ≤ |G i x| := le_of_lt (lt_of_not_ge h1)
          have hpow : |G i x| ≤ |G i x| ^ (3 : ℕ) := by
            have h := pow_le_pow_right₀ h1' (show 1 ≤ 3 by norm_num)
            simpa using h
          linarith
      have hlow : -|G i x| ≤ G i x := neg_abs_le _
      linarith
    · filter_upwards with x
      have ht0 : 0 ≤ |G i x| := abs_nonneg _
      have ht_le : |G i x| ≤ 1 + |G i x| ^ (3 : ℕ) := by
        by_cases h1 : |G i x| ≤ 1
        · linarith [pow_nonneg ht0 3]
        · have h1' : 1 ≤ |G i x| := le_of_lt (lt_of_not_ge h1)
          have hpow : |G i x| ≤ |G i x| ^ (3 : ℕ) := by
            have h := pow_le_pow_right₀ h1' (show 1 ≤ 3 by norm_num)
            simpa using h
          linarith
      have hhi : G i x ≤ |G i x| := le_abs_self _
      linarith
  have abs_add_cube_le (a b : ℝ) :
      |a + b| ^ (3 : ℕ) ≤ 8 * (|a| ^ (3 : ℕ) + |b| ^ (3 : ℕ)) := by
    let u := |a|
    let v := |b|
    have hu : 0 ≤ u := abs_nonneg _
    have hv : 0 ≤ v := abs_nonneg _
    have ht_le : |a + b| ≤ u + v := abs_add_le a b
    have hpow_le : |a + b| ^ (3 : ℕ) ≤ (u + v) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (abs_nonneg _) ht_le 3
    let M := max u v
    have hM : 0 ≤ M := le_trans hu (le_max_left u v)
    have hsum_le : u + v ≤ 2 * M := by
      have h1 : u ≤ M := le_max_left u v
      have h2 : v ≤ M := le_max_right u v
      linarith
    have hpow_sum : (u + v) ^ (3 : ℕ) ≤ (2 * M) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (add_nonneg hu hv) hsum_le 3
    have htwo : (2 * M) ^ (3 : ℕ) = 8 * M ^ (3 : ℕ) := by ring
    rw [htwo] at hpow_sum
    have hMpow : M ^ (3 : ℕ) ≤ u ^ (3 : ℕ) + v ^ (3 : ℕ) := by
      rcases le_total u v with huv | hvu
      · have hMv : M = v := max_eq_right huv
        rw [hMv]
        exact le_add_of_nonneg_left (pow_nonneg hu 3)
      · have hMu : M = u := max_eq_left hvu
        rw [hMu]
        exact le_add_of_nonneg_right (pow_nonneg hv 3)
    linarith
  have integrable_abs_add_const_cube {α : Type} [MeasurableSpace α]
      {μ : Measure α} [IsFiniteMeasure μ]
      {u : α → ℝ} (hmeas : AEStronglyMeasurable u μ)
      (hu3 : Integrable (fun x => |u x| ^ (3 : ℕ)) μ) (c : ℝ) :
      Integrable (fun x => |u x + c| ^ (3 : ℕ)) μ := by
    let maj : α → ℝ := fun x => 8 * (|u x| ^ (3 : ℕ) + |c| ^ (3 : ℕ))
    have hmaj : Integrable maj μ :=
      (hu3.add (integrable_const (|c| ^ (3 : ℕ)))).const_mul 8
    have hstrong : AEStronglyMeasurable (fun x => |u x + c| ^ (3 : ℕ)) μ := by
      have h : AEMeasurable (fun x => |u x + c| ^ (3 : ℕ)) μ := by
        have hu_aem : AEMeasurable u μ := hmeas.aemeasurable
        measurability
      exact h.aestronglyMeasurable
    refine MeasureTheory.integrable_of_le_of_le hstrong ?_ ?_
      (integrable_const (0 : ℝ)) hmaj
    · filter_upwards with x
      exact pow_nonneg (abs_nonneg _) _
    · filter_upwards with x
      exact abs_add_cube_le (u x) c
  have hU_mean (i : Fin n) :
      (∫ x, G i x ∂U) = -klVec f i := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hkl_eq, hkl_nonneg, _, _, _, _, _⟩
    have hint_U : (∫ x, G i x ∂U) = ∫ x in Set.Ioo (0 : ℝ) 1, G i x := by
      rw [hUIoo]
    have hto : (kl (f i)).toReal =
        -∫ x in Set.Ioo (0 : ℝ) 1, Real.log (-deriv (f i) (1 - x)) := by
      rw [hkl_eq, ENNReal.toReal_ofReal hkl_nonneg]
    have hto' : klVec f i = -∫ x in Set.Ioo (0 : ℝ) 1, G i x := by
      simpa [klVec, G, D] using hto
    rw [hint_U]
    linarith
  have hU_sq_integral (i : Fin n) :
      (∫ x, (G i x) ^ 2 ∂U) = kappa2Vec f i := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk2_eq, _, _, _, _⟩
    have hint_U : (∫ x, (G i x) ^ 2 ∂U) =
        ∫ x in Set.Ioo (0 : ℝ) 1, (G i x) ^ 2 := by
      rw [hUIoo]
    have hnneg : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
        (Real.log (-deriv (f i) (1 - x))) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    have hto : (kappa2 (f i)).toReal =
        ∫ x in Set.Ioo (0 : ℝ) 1, (Real.log (-deriv (f i) (1 - x))) ^ 2 := by
      rw [hk2_eq, ENNReal.toReal_ofReal hnneg]
    have hto' : kappa2Vec f i =
        ∫ x in Set.Ioo (0 : ℝ) 1, (G i x) ^ 2 := by
      simpa [kappa2Vec, G, D] using hto
    rw [hint_U]
    exact hto'.symm
  have hU_plus3_integral (i : Fin n) :
      (∫ x, |G i x + klVec f i| ^ (3 : ℕ) ∂U) = barKappa3Vec f i := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbk3_eq, _, _, _⟩
    have hint_U : (∫ x, |G i x + klVec f i| ^ (3 : ℕ) ∂U) =
        ∫ x in Set.Ioo (0 : ℝ) 1, |G i x + klVec f i| ^ (3 : ℕ) := by
      rw [hUIoo]
    have hnneg : 0 ≤ ∫ x in Set.Ioo (0 : ℝ) 1,
        |Real.log (-deriv (f i) (1 - x)) + (kl (f i)).toReal| ^ (3 : ℕ) :=
      integral_nonneg (fun x => pow_nonneg (abs_nonneg _) _)
    have hto : (barKappa3 (f i)).toReal =
        ∫ x in Set.Ioo (0 : ℝ) 1,
          |Real.log (-deriv (f i) (1 - x)) + (kl (f i)).toReal| ^ (3 : ℕ) := by
      rw [hbk3_eq, ENNReal.toReal_ofReal hnneg]
    have hto' : barKappa3Vec f i =
        ∫ x in Set.Ioo (0 : ℝ) 1, |G i x + klVec f i| ^ (3 : ℕ) := by
      simpa [barKappa3Vec, klVec, G, D] using hto
    rw [hint_U]
    exact hto'.symm
  have hU_minus3_int (i : Fin n) :
      Integrable (fun x => |G i x - klVec f i| ^ (3 : ℕ)) U := by
    have h := integrable_abs_add_const_cube (μ := U)
      (hG_aem_U i).aestronglyMeasurable (hU_abs3_int i) (-klVec f i)
    simpa [sub_eq_add_neg] using h
  have hQ_prob (i : Fin n) : IsProbabilityMeasure (Q i) := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, hprob, _, _, _, _, _, _, _, _, _, _, _, _⟩
    simpa [Q, U] using hprob
  haveI hQ_inst : ∀ i : Fin n, IsProbabilityMeasure (Q i) := hQ_prob
  have hD_meas (i : Fin n) : Measurable (D i) := by
    dsimp [D]
    have hder : Measurable (deriv (f i)) := measurable_deriv (f i)
    have href : Measurable (fun x : ℝ => 1 - x) := measurable_const.sub measurable_id
    exact (hder.comp href).neg
  have hG_meas (i : Fin n) : Measurable (G i) :=
    Real.measurable_log.comp (hD_meas i)
  have hL_meas (i : Fin n) : Measurable (L i) := by
    change Measurable (fun ω : Fin n → ℝ => G i (ω i))
    measurability
  have hQ_integral_eq (i : Fin n) (F : ℝ → ℝ) :
      (∫ x, F x ∂Q i) = ∫ x, D i x * F x ∂U := by
    have hρ_aem : AEMeasurable (fun x => ENNReal.ofReal (D i x)) U :=
      (hD_aem_U i).ennreal_ofReal
    have hρ_lt : ∀ᵐ x ∂U, ENNReal.ofReal (D i x) < ⊤ := by
      filter_upwards with x
      exact ENNReal.ofReal_lt_top
    calc
      (∫ x, F x ∂Q i)
          = ∫ x, (ENNReal.ofReal (D i x)).toReal • F x ∂U :=
            integral_withDensity_eq_integral_toReal_smul₀ hρ_aem hρ_lt F
      _ = ∫ x, D i x * F x ∂U := by
        apply integral_congr_ae
        filter_upwards [hD_nonneg_U i] with x hx
        rw [smul_eq_mul, ENNReal.toReal_ofReal hx]
  have hQ_int_iff (i : Fin n) (F : ℝ → ℝ) :
      Integrable F (Q i) ↔ Integrable (fun x => D i x * F x) U := by
    have hρ_aem : AEMeasurable (fun x => ENNReal.ofReal (D i x)) U :=
      (hD_aem_U i).ennreal_ofReal
    have hρ_lt : ∀ᵐ x ∂U, ENNReal.ofReal (D i x) < ⊤ := by
      filter_upwards with x
      exact ENNReal.ofReal_lt_top
    have hiff := MeasureTheory.integrable_withDensity_iff_integrable_smul₀'
      hρ_aem hρ_lt (g := F)
    have hae :
        (fun x => (ENNReal.ofReal (D i x)).toReal • F x) =ᵐ[U]
          (fun x => D i x * F x) := by
      filter_upwards [hD_nonneg_U i] with x hx
      rw [smul_eq_mul, ENNReal.toReal_ofReal hx]
    exact hiff.trans (MeasureTheory.integrable_congr hae)
  have hQ_int_G (i : Fin n) : Integrable (G i) (Q i) := by
    rcases hshadow i with ⟨hDlog, _, _, _, _, _, _, _, _⟩
    apply (hQ_int_iff i (G i)).2
    rw [hUIoo]
    simpa [D, G] using hDlog
  have hQ_int_sq (i : Fin n) :
      Integrable (fun x => (G i x) ^ 2) (Q i) := by
    rcases hshadow i with ⟨_, hDlog2, _, _, _, _, _, _, _⟩
    apply (hQ_int_iff i (fun x => (G i x) ^ 2)).2
    rw [hUIoo]
    simpa [D, G] using hDlog2
  have hQ_minus3_int (i : Fin n) :
      Integrable (fun x => |G i x - klVec f i| ^ (3 : ℕ)) (Q i) := by
    rcases hshadow i with ⟨_, _, hDlog3, _, _, _, hklreal, _, _⟩
    apply (hQ_int_iff i (fun x => |G i x - klVec f i| ^ (3 : ℕ))).2
    rw [hUIoo]
    have htmp := hDlog3
    rw [← hklreal] at htmp
    simpa [D, G, klVec] using htmp
  have hQ_abs3_int (i : Fin n) :
      Integrable (fun x => |G i x| ^ (3 : ℕ)) (Q i) := by
    let c := klVec f i
    have hGQ_aem : AEMeasurable (G i) (Q i) :=
      (hQ_int_G i).aestronglyMeasurable.aemeasurable
    have hu_aem : AEMeasurable (fun x => G i x - c) (Q i) := by
      measurability
    have h := integrable_abs_add_const_cube (μ := Q i)
      hu_aem.aestronglyMeasurable (hQ_minus3_int i) c
    simpa [c] using h
  have hQ_plus3_int (i : Fin n) :
      Integrable (fun x => |G i x + klVec f i| ^ (3 : ℕ)) (Q i) := by
    have hGQ_aem : AEMeasurable (G i) (Q i) :=
      (hQ_int_G i).aestronglyMeasurable.aemeasurable
    exact integrable_abs_add_const_cube (μ := Q i)
      hGQ_aem.aestronglyMeasurable (hQ_abs3_int i) (klVec f i)
  have hQ_mean (i : Fin n) :
      (∫ x, G i x ∂Q i) = klVec f i := by
    rw [hQ_integral_eq i (G i), hUIoo]
    rcases hshadow i with ⟨_, _, _, _, _, _, hklreal, _, _⟩
    simpa [D, G, klVec] using hklreal.symm
  have hQ_sq_integral (i : Fin n) :
      (∫ x, (G i x) ^ 2 ∂Q i) = kappa2Vec f i := by
    rw [hQ_integral_eq i (fun x => (G i x) ^ 2), hUIoo]
    rcases hshadow i with ⟨_, _, _, _, _, _, _, hk2real, _⟩
    simpa [D, G, kappa2Vec] using hk2real.symm
  have hQ_minus3_integral (i : Fin n) :
      (∫ x, |G i x - klVec f i| ^ (3 : ℕ) ∂Q i) = barKappa3Vec f i := by
    rw [hQ_integral_eq i (fun x => |G i x - klVec f i| ^ (3 : ℕ)), hUIoo]
    rcases hshadow i with ⟨_, _, _, _, _, _, hklreal, _, hbk3real⟩
    rw [← hklreal] at hbk3real
    simpa [D, G, klVec, barKappa3Vec] using hbk3real.symm
  haveI hP0_prob : IsProbabilityMeasure P0 := by
    dsimp [P0]
    infer_instance
  haveI hP1_prob : IsProbabilityMeasure P1 := by
    dsimp [P1]
    infer_instance
  have hcomp_int_U (i : Fin n) {F : ℝ → ℝ} (hF : Integrable F U) :
      Integrable (fun ω : Fin n → ℝ => F (ω i)) P0 := by
    simpa [P0] using
      (MeasureTheory.integrable_comp_eval (μ := fun _ : Fin n => U) (i := i) hF)
  have hcomp_int_Q (i : Fin n) {F : ℝ → ℝ} (hF : Integrable F (Q i)) :
      Integrable (fun ω : Fin n → ℝ => F (ω i)) P1 := by
    simpa [P1] using
      (MeasureTheory.integrable_comp_eval (μ := Q) (i := i) hF)
  have hcomp_integral_U (i : Fin n) {F : ℝ → ℝ}
      (hF : AEStronglyMeasurable F U) :
      (∫ ω : Fin n → ℝ, F (ω i) ∂P0) = ∫ x, F x ∂U := by
    simpa [P0] using
      (MeasureTheory.integral_comp_eval (μ := fun _ : Fin n => U) (i := i) hF)
  have hcomp_integral_Q (i : Fin n) {F : ℝ → ℝ}
      (hF : AEStronglyMeasurable F (Q i)) :
      (∫ ω : Fin n → ℝ, F (ω i) ∂P1) = ∫ x, F x ∂Q i := by
    simpa [P1] using
      (MeasureTheory.integral_comp_eval (μ := Q) (i := i) hF)
  have hindep_P0 : iIndepFun L P0 := by
    have h := ProbabilityTheory.iIndepFun_pi
      (μ := fun _ : Fin n => U) (X := G) (fun i => hG_aem_U i)
    simpa [L, P0, G, D] using h
  have hindep_P1 : iIndepFun L P1 := by
    have h := ProbabilityTheory.iIndepFun_pi
      (μ := Q) (X := G)
      (fun i => (hQ_int_G i).aestronglyMeasurable.aemeasurable)
    simpa [L, P1, G, D] using h
  have hL_int_P0 (i : Fin n) : Integrable (L i) P0 := by
    simpa [L, G, D] using hcomp_int_U i (hU_int i)
  have hL_int_P1 (i : Fin n) : Integrable (L i) P1 := by
    simpa [L, G, D] using hcomp_int_Q i (hQ_int_G i)
  have hL2_int_P0 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => (L i ω) ^ 2) P0 := by
    simpa [L, G, D] using hcomp_int_U i (hU_sq_int i)
  have hL2_int_P1 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => (L i ω) ^ 2) P1 := by
    simpa [L, G, D] using hcomp_int_Q i (hQ_int_sq i)
  have hL3abs_int_P0 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => |L i ω| ^ (3 : ℕ)) P0 := by
    simpa [L, G, D] using hcomp_int_U i (hU_abs3_int i)
  have hL3abs_int_P1 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => |L i ω| ^ (3 : ℕ)) P1 := by
    simpa [L, G, D] using hcomp_int_Q i (hQ_abs3_int i)
  have hLplus_int_P0 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => |L i ω + klVec f i| ^ (3 : ℕ)) P0 := by
    simpa [L, G, D] using hcomp_int_U i (hU_cent_int i)
  have hLminus_int_P0 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => |L i ω - klVec f i| ^ (3 : ℕ)) P0 := by
    simpa [L, G, D] using hcomp_int_U i (hU_minus3_int i)
  have hLplus_int_P1 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => |L i ω + klVec f i| ^ (3 : ℕ)) P1 := by
    simpa [L, G, D] using hcomp_int_Q i (hQ_plus3_int i)
  have hLminus_int_P1 (i : Fin n) :
      Integrable (fun ω : Fin n → ℝ => |L i ω - klVec f i| ^ (3 : ℕ)) P1 := by
    simpa [L, G, D] using hcomp_int_Q i (hQ_minus3_int i)
  have hmean_P0 (i : Fin n) : (∫ ω, L i ω ∂P0) = -klVec f i := by
    calc
      (∫ ω, L i ω ∂P0) = ∫ ω, G i (ω i) ∂P0 := by simp [L, G, D]
      _ = ∫ x, G i x ∂U :=
        hcomp_integral_U i (hU_int i).aestronglyMeasurable
      _ = -klVec f i := hU_mean i
  have hmean_P1 (i : Fin n) : (∫ ω, L i ω ∂P1) = klVec f i := by
    calc
      (∫ ω, L i ω ∂P1) = ∫ ω, G i (ω i) ∂P1 := by simp [L, G, D]
      _ = ∫ x, G i x ∂Q i :=
        hcomp_integral_Q i (hQ_int_G i).aestronglyMeasurable
      _ = klVec f i := hQ_mean i
  have hL2_integral_P0 (i : Fin n) :
      (∫ ω, (L i ω) ^ 2 ∂P0) = kappa2Vec f i := by
    calc
      (∫ ω, (L i ω) ^ 2 ∂P0) = ∫ ω, (G i (ω i)) ^ 2 ∂P0 := by simp [L, G, D]
      _ = ∫ x, (G i x) ^ 2 ∂U :=
        hcomp_integral_U i (hU_sq_int i).1
      _ = kappa2Vec f i := hU_sq_integral i
  have hL2_integral_P1 (i : Fin n) :
      (∫ ω, (L i ω) ^ 2 ∂P1) = kappa2Vec f i := by
    calc
      (∫ ω, (L i ω) ^ 2 ∂P1) = ∫ ω, (G i (ω i)) ^ 2 ∂P1 := by simp [L, G, D]
      _ = ∫ x, (G i x) ^ 2 ∂Q i :=
        hcomp_integral_Q i (hQ_int_sq i).1
      _ = kappa2Vec f i := hQ_sq_integral i
  have hthird_P0 (i : Fin n) :
      (∫ ω, |L i ω + klVec f i| ^ (3 : ℕ) ∂P0) = barKappa3Vec f i := by
    calc
      (∫ ω, |L i ω + klVec f i| ^ (3 : ℕ) ∂P0)
          = ∫ ω, |G i (ω i) + klVec f i| ^ (3 : ℕ) ∂P0 := by
            simp [L, G, D]
      _ = ∫ x, |G i x + klVec f i| ^ (3 : ℕ) ∂U :=
        hcomp_integral_U i (hU_cent_int i).1
      _ = barKappa3Vec f i := hU_plus3_integral i
  have hthird_P1 (i : Fin n) :
      (∫ ω, |L i ω - klVec f i| ^ (3 : ℕ) ∂P1) = barKappa3Vec f i := by
    calc
      (∫ ω, |L i ω - klVec f i| ^ (3 : ℕ) ∂P1)
          = ∫ ω, |G i (ω i) - klVec f i| ^ (3 : ℕ) ∂P1 := by
            simp [L, G, D]
      _ = ∫ x, |G i x - klVec f i| ^ (3 : ℕ) ∂Q i :=
        hcomp_integral_Q i (hQ_minus3_int i).1
      _ = barKappa3Vec f i := hQ_minus3_integral i
  have variance_eq_sq_sub_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {X : Ω → ℝ}
      (hX : Integrable X μ)
      (hX2 : Integrable (fun ω : Ω => (X ω) ^ 2) μ) :
      variance X μ = (∫ ω, (X ω) ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 := by
    have hXaem : AEMeasurable X μ := hX.aestronglyMeasurable.aemeasurable
    rw [ProbabilityTheory.variance_eq_integral hXaem]
    let m : ℝ := ∫ ω : Ω, X ω ∂μ
    have hexp : (fun ω : Ω => (X ω - m) ^ 2) =
        (fun ω : Ω => ((X ω) ^ 2 - (2 * m) * X ω) + m ^ 2) := by
      funext ω
      ring
    rw [hexp]
    have h2int : Integrable (fun ω : Ω => (2 * m) * X ω) μ :=
      hX.const_mul (2 * m)
    have hsubint : Integrable (fun ω : Ω => (X ω) ^ 2 - (2 * m) * X ω) μ :=
      hX2.sub h2int
    have hconstint : Integrable (fun _ : Ω => m ^ 2) μ := integrable_const _
    calc
      (∫ ω : Ω, ((X ω) ^ 2 - (2 * m) * X ω) + m ^ 2 ∂μ)
          = (∫ ω : Ω, (X ω) ^ 2 - (2 * m) * X ω ∂μ) +
              ∫ ω : Ω, m ^ 2 ∂μ :=
        MeasureTheory.integral_add hsubint hconstint
      _ = ((∫ ω : Ω, (X ω) ^ 2 ∂μ) -
              ∫ ω : Ω, (2 * m) * X ω ∂μ) +
            ∫ ω : Ω, m ^ 2 ∂μ := by
        rw [MeasureTheory.integral_sub hX2 h2int]
      _ = ((∫ ω : Ω, (X ω) ^ 2 ∂μ) -
              (2 * m) * ∫ ω : Ω, X ω ∂μ) + m ^ 2 := by
        rw [MeasureTheory.integral_const_mul]
        simp
      _ = (∫ ω : Ω, (X ω) ^ 2 ∂μ) - (∫ ω : Ω, X ω ∂μ) ^ 2 := by
        dsimp [m]
        ring
  have hvar_L_P0 (i : Fin n) :
      variance (L i) P0 = kappa2Vec f i - (klVec f i) ^ 2 := by
    rw [variance_eq_sq_sub_sq (hL_int_P0 i) (hL2_int_P0 i),
      hL2_integral_P0 i, hmean_P0 i]
    ring
  have hvar_L_P1 (i : Fin n) :
      variance (L i) P1 = kappa2Vec f i - (klVec f i) ^ 2 := by
    rw [variance_eq_sq_sub_sq (hL_int_P1 i) (hL2_int_P1 i),
      hL2_integral_P1 i, hmean_P1 i]
  have htrade (i : Fin n) :
      ∀ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 → tradeOff U (Q i) α = f i α := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, _, htrade0, _, _, _, _, _, _, _, _, _, _, _⟩
    simpa [U, Q] using htrade0
  have hkl_nonneg (i : Fin n) : 0 ≤ klVec f i := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hkl_nn, _, _⟩
    simpa [klVec] using hkl_nn
  have hkappa2_nonneg (i : Fin n) : 0 ≤ kappa2Vec f i := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hk2_nn, _⟩
    simpa [kappa2Vec] using hk2_nn
  have hbar_nonneg (i : Fin n) : 0 ≤ barKappa3Vec f i := by
    rcases hcanon i with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbar_nn⟩
    simpa [barKappa3Vec] using hbar_nn
  have hl1_kl : l1Norm (klVec f) = ∑ i : Fin n, klVec f i := by
    unfold l1Norm
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hkl_nonneg i))
  have hl1_bar :
      l1Norm (barKappa3Vec f) = ∑ i : Fin n, barKappa3Vec f i := by
    unfold l1Norm
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hbar_nonneg i))
  have hvarianceTerm :
      varianceTerm f = ∑ i : Fin n, (kappa2Vec f i - (klVec f i) ^ 2) := by
    unfold varianceTerm l1Norm l2Norm
    have hsumsq : 0 ≤ ∑ i : Fin n, (klVec f i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    rw [Real.sq_sqrt hsumsq]
    have hk2abs : (∑ i : Fin n, |kappa2Vec f i|) =
        ∑ i : Fin n, kappa2Vec f i :=
      Finset.sum_congr rfl (fun i _ => abs_of_nonneg (hkappa2_nonneg i))
    rw [hk2abs, ← Finset.sum_sub_distrib]
  have hmean_T_P0 : (∫ ω, T ω ∂P0) = -l1Norm (klVec f) := by
    have hsumint :
        (∫ ω : Fin n → ℝ, (∑ i : Fin n, L i ω) ∂P0) =
          ∑ i : Fin n, ∫ ω : Fin n → ℝ, L i ω ∂P0 := by
      exact MeasureTheory.integral_finset_sum (μ := P0) (s := Finset.univ)
        (f := L) (fun i _ => hL_int_P0 i)
    calc
      (∫ ω, T ω ∂P0) = ∫ ω, (∑ i : Fin n, L i ω) ∂P0 := by simp [T]
      _ = ∑ i : Fin n, ∫ ω, L i ω ∂P0 := hsumint
      _ = ∑ i : Fin n, -klVec f i :=
        Finset.sum_congr rfl (fun i _ => hmean_P0 i)
      _ = -(∑ i : Fin n, klVec f i) := by rw [Finset.sum_neg_distrib]
      _ = -l1Norm (klVec f) := by rw [hl1_kl]
  have hmean_T_P1 : (∫ ω, T ω ∂P1) = l1Norm (klVec f) := by
    have hsumint :
        (∫ ω : Fin n → ℝ, (∑ i : Fin n, L i ω) ∂P1) =
          ∑ i : Fin n, ∫ ω : Fin n → ℝ, L i ω ∂P1 := by
      exact MeasureTheory.integral_finset_sum (μ := P1) (s := Finset.univ)
        (f := L) (fun i _ => hL_int_P1 i)
    calc
      (∫ ω, T ω ∂P1) = ∫ ω, (∑ i : Fin n, L i ω) ∂P1 := by simp [T]
      _ = ∑ i : Fin n, ∫ ω, L i ω ∂P1 := hsumint
      _ = ∑ i : Fin n, klVec f i :=
        Finset.sum_congr rfl (fun i _ => hmean_P1 i)
      _ = l1Norm (klVec f) := hl1_kl.symm
  have hmemLp_P0 (i : Fin n) : MemLp (L i) 2 P0 :=
    (MeasureTheory.memLp_two_iff_integrable_sq (hL_int_P0 i).1).2 (hL2_int_P0 i)
  have hmemLp_P1 (i : Fin n) : MemLp (L i) 2 P1 :=
    (MeasureTheory.memLp_two_iff_integrable_sq (hL_int_P1 i).1).2 (hL2_int_P1 i)
  have hpair_P0 :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
        (fun i j => IndepFun (L i) (L j) P0) := by
    intro i _ j _ hij
    exact hindep_P0.indepFun hij
  have hpair_P1 :
      ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
        (fun i j => IndepFun (L i) (L j) P1) := by
    intro i _ j _ hij
    exact hindep_P1.indepFun hij
  have hvar_T_P0 : variance T P0 = varianceTerm f := by
    have hsumvar : variance T P0 = ∑ i : Fin n, variance (L i) P0 := by
      have h := ProbabilityTheory.IndepFun.variance_sum
        (μ := P0) (X := L) (s := Finset.univ)
        (fun i _ => hmemLp_P0 i) hpair_P0
      have hfun : (∑ i : Fin n, L i) =
          (fun ω : Fin n → ℝ => ∑ i : Fin n, L i ω) := by
        funext ω
        simp [Finset.sum_apply]
      rw [hfun] at h
      simpa [T] using h
    calc
      variance T P0 = ∑ i : Fin n, variance (L i) P0 := hsumvar
      _ = ∑ i : Fin n, (kappa2Vec f i - (klVec f i) ^ 2) :=
        Finset.sum_congr rfl (fun i _ => hvar_L_P0 i)
      _ = varianceTerm f := hvarianceTerm.symm
  have hvar_T_P1 : variance T P1 = varianceTerm f := by
    have hsumvar : variance T P1 = ∑ i : Fin n, variance (L i) P1 := by
      have h := ProbabilityTheory.IndepFun.variance_sum
        (μ := P1) (X := L) (s := Finset.univ)
        (fun i _ => hmemLp_P1 i) hpair_P1
      have hfun : (∑ i : Fin n, L i) =
          (fun ω : Fin n → ℝ => ∑ i : Fin n, L i ω) := by
        funext ω
        simp [Finset.sum_apply]
      rw [hfun] at h
      simpa [T] using h
    calc
      variance T P1 = ∑ i : Fin n, variance (L i) P1 := hsumvar
      _ = ∑ i : Fin n, (kappa2Vec f i - (klVec f i) ^ 2) :=
        Finset.sum_congr rfl (fun i _ => hvar_L_P1 i)
      _ = varianceTerm f := hvarianceTerm.symm
  have hsum_third_P0 :
      (∑ i : Fin n, ∫ ω, |L i ω + klVec f i| ^ (3 : ℕ) ∂P0) =
        l1Norm (barKappa3Vec f) := by
    calc
      (∑ i : Fin n, ∫ ω, |L i ω + klVec f i| ^ (3 : ℕ) ∂P0)
          = ∑ i : Fin n, barKappa3Vec f i :=
        Finset.sum_congr rfl (fun i _ => hthird_P0 i)
      _ = l1Norm (barKappa3Vec f) := hl1_bar.symm
  have hsum_third_P1 :
      (∑ i : Fin n, ∫ ω, |L i ω - klVec f i| ^ (3 : ℕ) ∂P1) =
        l1Norm (barKappa3Vec f) := by
    calc
      (∑ i : Fin n, ∫ ω, |L i ω - klVec f i| ^ (3 : ℕ) ∂P1)
          = ∑ i : Fin n, barKappa3Vec f i :=
        Finset.sum_congr rfl (fun i _ => hthird_P1 i)
      _ = l1Norm (barKappa3Vec f) := hl1_bar.symm
  exact ⟨(inferInstance : IsProbabilityMeasure U), hQ_prob, htrade,
    hindep_P0, hindep_P1, hL_meas,
    hL_int_P0, hL_int_P1,
    hL2_int_P0, hL2_int_P1,
    hL3abs_int_P0, hL3abs_int_P1,
    hLplus_int_P0, hLminus_int_P0, hLplus_int_P1, hLminus_int_P1,
    hmean_P0, hmean_P1, hvar_L_P0, hvar_L_P1, hthird_P0, hthird_P1,
    hmean_T_P0, hmean_T_P1, hvar_T_P0, hvar_T_P1,
    hsum_third_P0, hsum_third_P1⟩
  /- @proof-region region.target-node.session.17b60726007c14da end -/

end Statlib.Imported

