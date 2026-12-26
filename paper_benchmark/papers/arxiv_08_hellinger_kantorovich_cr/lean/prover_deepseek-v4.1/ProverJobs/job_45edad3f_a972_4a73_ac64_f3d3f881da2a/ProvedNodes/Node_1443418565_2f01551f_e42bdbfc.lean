import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_1236806953_e38bc78c_9da6c960
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3262889582_ab2ae5a8_962afa34

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a
open MeasureTheory Filter Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem mollify_compact_lipschitz_weighted_energy_2f01551f : ∀ (d : ℕ) (lam : ℝ) (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (μ : Measure (DataSpace d)) (hμ : IsProbabilityMeasure μ)
    (hac : μ ≪ (volume : Measure (DataSpace d)))
    (h : DataSpace d → ℝ) (hLipschitz : LocallyLipschitz h)
    (hcompact : HasCompactSupport h)
    (hint : Integrable (fun x : DataSpace d => (h x) ^ 2 + gradSq h x) μ),
    ∃ f : ℕ → DataSpace d → ℝ,
      (∀ n : ℕ, SmoothCompactSupport (f n)) ∧
      Filter.Tendsto
        (fun n : ℕ => ∫ x, lam * (f n x - h x) ^ 2
          + (1 - lam) * gradSq (fun y : DataSpace d => f n y - h y) x ∂μ)
        Filter.atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.e5c9d6332eec85c6 begin -/
  classical
  intro d lam hlam0 hlam1 μ hμ hac h hLipschitz hcompact hint
  by_cases hd : d = 0
  · subst hd
    let x0 : DataSpace 0 := fun a => Fin.elim0 a
    let f : ℕ → DataSpace 0 → ℝ := fun _ => h
    have hconst : h = fun _ => h x0 := by
      funext x
      exact congrArg h (Subsingleton.elim x x0)
    have hdiff : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := by
      rw [hconst]
      exact contDiff_const
    refine ⟨f, ?_, ?_⟩
    · intro n
      exact ⟨hdiff, hcompact⟩
    · have hterm : ∀ n : ℕ, (fun x : DataSpace 0 =>
          lam * (f n x - h x) ^ 2
            + (1 - lam) * gradSq (fun y : DataSpace 0 => f n y - h y) x)
          = fun _ => (0 : ℝ) := by
        intro n
        funext x
        have hdiff0 : (fun y : DataSpace 0 => f n y - h y) = fun _ => (0 : ℝ) := by
          funext y
          simp [f]
        rw [hdiff0]
        simp [f, gradSq]
      simp_rw [hterm]
      simpa using tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)
  · have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    have hcont : Continuous h := hLipschitz.continuous
    obtain ⟨ρ, hρ_nonneg, hρ_smooth, hρ_int, hρ_supp⟩ :
        ∃ ρ : DataSpace d → ℝ,
          (∀ z : DataSpace d, 0 ≤ ρ z) ∧
          SmoothCompactSupport ρ ∧
          (∫ z, ρ z ∂(volume : Measure (DataSpace d)) = 1) ∧
          (∀ z : DataSpace d, ρ z ≠ 0 → euclidNormSq z ≤ 1) := by
      classical
      let b : ContDiffBump (0 : DataSpace d) := Classical.choice inferInstance
      let A : ℝ := b.rOut * Real.sqrt d
      have hApos : 0 < A := by
        exact mul_pos (ContDiffBump.rOut_pos b)
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdpos))
      let g : DataSpace d → ℝ := fun z => b (A • z)
      have hmap_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun z : DataSpace d => A • z) :=
        (contDiff_id (𝕜 := ℝ) (E := DataSpace d)).const_smul A
      have hg_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g :=
        (ContDiffBump.contDiff b (n := (⊤ : ℕ∞))).comp hmap_cd
      have hg_cont : Continuous g := hg_cd.continuous
      have hg_norm : ∀ z : DataSpace d, g z ≠ 0 → ‖z‖ < (Real.sqrt (d : ℝ))⁻¹ := by
        intro z hz
        have hmem : A • z ∈ Function.support (b : DataSpace d → ℝ) := by
          simpa [Function.mem_support, g] using hz
        rw [ContDiffBump.support_eq b] at hmem
        rw [Metric.mem_ball, dist_zero_right] at hmem
        have hmul : A * ‖z‖ < b.rOut := by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hApos] using hmem
        have hbpos : 0 < b.rOut := ContDiffBump.rOut_pos b
        have hsqrt_pos : 0 < Real.sqrt (d : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdpos)
        have hroot : Real.sqrt (d : ℝ) * ‖z‖ < 1 := by
          nlinarith
        have hsne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
        calc
          ‖z‖ = (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ) * ‖z‖) := by
            field_simp [hsne]
          _ < (Real.sqrt (d : ℝ))⁻¹ * 1 := by
            exact mul_lt_mul_of_pos_left hroot (inv_pos.mpr hsqrt_pos)
          _ = (Real.sqrt (d : ℝ))⁻¹ := by ring
      have hg_support_subset :
          Function.support g ⊆ Metric.closedBall (0 : DataSpace d) (Real.sqrt (d : ℝ))⁻¹ := by
        intro z hz
        rw [Metric.mem_closedBall, dist_zero_right]
        exact le_of_lt (hg_norm z hz)
      have hg_compact : HasCompactSupport g := by
        change IsCompact (tsupport g)
        exact (ProperSpace.isCompact_closedBall (0 : DataSpace d) (Real.sqrt (d : ℝ))⁻¹).of_isClosed_subset
          isClosed_closure (closure_minimal hg_support_subset Metric.isClosed_closedBall)
      have hg_nonneg : ∀ z : DataSpace d, 0 ≤ g z := by
        intro z
        exact ContDiffBump.nonneg b
      have hg_zero_ne : g (0 : DataSpace d) ≠ 0 := by
        have hzero : (0 : DataSpace d) ∈ Metric.closedBall (0 : DataSpace d) b.rIn := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_zero]
          exact le_of_lt (ContDiffBump.rIn_pos b)
        have hbone : b (0 : DataSpace d) = 1 := ContDiffBump.one_of_mem_closedBall b hzero
        simpa [g, hbone]
      have hg_integrable :
          Integrable g (volume : Measure (DataSpace d)) :=
        hg_cont.integrable_of_hasCompactSupport hg_compact
      have hg_int_pos : 0 < ∫ z, g z ∂(volume : Measure (DataSpace d)) :=
        MeasureTheory.integral_pos_of_integrable_nonneg_nonzero hg_cont hg_integrable
          hg_nonneg hg_zero_ne
      let J : ℝ := ∫ z, g z ∂(volume : Measure (DataSpace d))
      have hJpos : 0 < J := hg_int_pos
      have hJne : J ≠ 0 := ne_of_gt hJpos
      let ρ : DataSpace d → ℝ := fun z => J⁻¹ * g z
      have heuclid_le : ∀ z : DataSpace d, euclidNormSq z ≤ (d : ℝ) * ‖z‖ ^ 2 := by
        intro z
        rw [euclidNormSq]
        calc
          ∑ a : Fin d, (z a) ^ 2 ≤ ∑ _a : Fin d, ‖z‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro a _
            have hcoord : |z a| ≤ ‖z‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm z a
            have hnorm_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
            nlinarith [sq_abs (z a), abs_nonneg (z a)]
          _ = (d : ℝ) * ‖z‖ ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
      have hρ_nonneg' : ∀ z : DataSpace d, 0 ≤ ρ z := by
        intro z
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hJpos)) (hg_nonneg z)
      have hρ_support_eq : Function.support ρ = Function.support g := by
        ext z
        simp [Function.mem_support, ρ, hJne]
      have hρ_compact : HasCompactSupport ρ := by
        change IsCompact (tsupport ρ)
        rw [show tsupport ρ = tsupport g by
          simp [tsupport, hρ_support_eq]]
        exact hg_compact
      have hρ_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := by
        simpa [ρ, smul_eq_mul] using hg_cd.const_smul J⁻¹
      have hρ_smooth' : SmoothCompactSupport ρ := ⟨hρ_cd, hρ_compact⟩
      have hρ_int' : ∫ z, ρ z ∂(volume : Measure (DataSpace d)) = 1 := by
        calc
          ∫ z, ρ z ∂(volume : Measure (DataSpace d))
              = J⁻¹ * ∫ z, g z ∂(volume : Measure (DataSpace d)) := by
                simpa [ρ] using integral_const_mul J⁻¹ g
          _ = J⁻¹ * J := rfl
          _ = 1 := by
                field_simp [hJne]
      have hρ_supp' : ∀ z : DataSpace d, ρ z ≠ 0 → euclidNormSq z ≤ 1 := by
        intro z hz
        have hgz : g z ≠ 0 := by
          intro hg0
          apply hz
          simp [ρ, hg0]
        have hzlt := hg_norm z hgz
        have hdreal : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hdpos
        have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdreal
        have hsquare : ‖z‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by
          have hnonneg := norm_nonneg z
          have hinv_nonneg : 0 ≤ (Real.sqrt (d : ℝ))⁻¹ := le_of_lt (inv_pos.mpr hsqrt_pos)
          have hsne : Real.sqrt (d : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
          have hinv_sq : ((Real.sqrt (d : ℝ))⁻¹) ^ 2 =
              (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ))⁻¹ := by
            field_simp [hsne]
          rw [← hinv_sq]
          nlinarith [hzlt, hnonneg, hinv_nonneg]
        have hsquare' : ‖z‖ ^ 2 ≤ (d : ℝ)⁻¹ := by
          simpa [Real.mul_self_sqrt (le_of_lt hdreal)] using hsquare
        calc
          euclidNormSq z ≤ (d : ℝ) * ‖z‖ ^ 2 := heuclid_le z
          _ ≤ (d : ℝ) * (d : ℝ)⁻¹ := by
            exact mul_le_mul_of_nonneg_left hsquare' (le_of_lt hdreal)
          _ = 1 := by field_simp [ne_of_gt hdreal]
      exact ⟨ρ, hρ_nonneg', hρ_smooth', hρ_int', hρ_supp'⟩
    let ε : ℕ → ℝ := fun n => (1 : ℝ) / ((n : ℝ) + 1)
    let ρn : ℕ → DataSpace d → ℝ :=
      fun n z => ((ε n) ^ d)⁻¹ * ρ ((ε n)⁻¹ • z)
    let f : ℕ → DataSpace d → ℝ := fun n x =>
      ∫ y, h y * ρn n (x - y) ∂(volume : Measure (DataSpace d))
    obtain ⟨hf_smooth, hf_deriv, hf_grad⟩ :=
      mollified_gradient_energy_tendsto_ab2ae5a8 d hdpos μ hμ hac h hLipschitz hcompact
        ρ hρ_nonneg hρ_smooth hρ_int hρ_supp
    refine ⟨f, ?_, ?_⟩
    · intro n
      exact hf_smooth n
    · have hval : Filter.Tendsto
          (fun n : ℕ => ∫ x, (f n x - h x) ^ 2 ∂μ) Filter.atTop (𝓝 (0 : ℝ)) := by
        haveI : IsProbabilityMeasure μ := hμ
        have huniform : ∀ δ : ℝ, 0 < δ →
            ∀ᶠ n : ℕ in Filter.atTop, ∀ x : DataSpace d, |f n x - h x| ≤ δ := by
          have hεpos : ∀ n : ℕ, 0 < ε n := by
            intro n
            dsimp [ε]
            positivity
          have hρn_nonneg : ∀ n : ℕ, ∀ z : DataSpace d, 0 ≤ ρn n z := by
            intro n z
            have hfac : 0 ≤ ((ε n) ^ d)⁻¹ :=
              inv_nonneg.mpr (pow_nonneg (le_of_lt (hεpos n)) d)
            exact mul_nonneg hfac (hρ_nonneg _)
          have hfinrank : Module.finrank ℝ (DataSpace d) = d := by
            simp [DataSpace]
          have hρn_int : ∀ n : ℕ,
              ∫ z, ρn n z ∂(volume : Measure (DataSpace d)) = 1 := by
            intro n
            have hεn := hεpos n
            have hcomp := MeasureTheory.Measure.integral_comp_smul
              (μ := (volume : Measure (DataSpace d))) (f := ρ) (R := (ε n)⁻¹)
            simp only [hfinrank] at hcomp
            rw [hρ_int] at hcomp
            have hpowpos : 0 < (ε n) ^ d := pow_pos hεn d
            have hcomp' :
                ∫ z, ρ ((ε n)⁻¹ • z) ∂(volume : Measure (DataSpace d)) = (ε n) ^ d := by
              simpa [abs_of_pos hεn] using hcomp
            calc
              ∫ z, ρn n z ∂(volume : Measure (DataSpace d))
                  = ∫ z, ((ε n) ^ d)⁻¹ * ρ ((ε n)⁻¹ • z)
                      ∂(volume : Measure (DataSpace d)) := rfl
              _ = ((ε n) ^ d)⁻¹ *
                    ∫ z, ρ ((ε n)⁻¹ • z) ∂(volume : Measure (DataSpace d)) := by
                    rw [MeasureTheory.integral_const_mul]
              _ = ((ε n) ^ d)⁻¹ * (ε n) ^ d := by rw [hcomp']
              _ = 1 := by field_simp [ne_of_gt hpowpos]
          have heuclid_smul : ∀ (c : ℝ) (v : DataSpace d),
              euclidNormSq (c • v) = c ^ 2 * euclidNormSq v := by
            intro c v
            simp only [euclidNormSq, Pi.smul_apply, smul_eq_mul, mul_pow]
            rw [Finset.mul_sum]
          have hρn_supp_norm : ∀ n : ℕ, ∀ z : DataSpace d, ρn n z ≠ 0 → ‖z‖ ≤ ε n := by
            intro n z hz
            have hεn := hεpos n
            have hρarg : ρ ((ε n)⁻¹ • z) ≠ 0 := by
              intro h0
              apply hz
              simp [ρn, h0]
            have heuc := hρ_supp ((ε n)⁻¹ • z) hρarg
            rw [heuclid_smul] at heuc
            have hεsq_pos : 0 < (ε n) ^ 2 := sq_pos_of_ne_zero (ne_of_gt hεn)
            have hεsq_ne : (ε n) ^ 2 ≠ 0 := ne_of_gt hεsq_pos
            have hinv_sq : ((ε n)⁻¹) ^ 2 = ((ε n) ^ 2)⁻¹ := by
              rw [inv_pow]
            rw [hinv_sq] at heuc
            have hm := mul_le_mul_of_nonneg_left heuc (le_of_lt hεsq_pos)
            have heuc_le : euclidNormSq z ≤ (ε n) ^ 2 := by
              calc
                euclidNormSq z = (ε n) ^ 2 * (((ε n) ^ 2)⁻¹ * euclidNormSq z) := by
                  field_simp [hεsq_ne]
                _ ≤ (ε n) ^ 2 * 1 := hm
                _ = (ε n) ^ 2 := by ring
            have hcoord : ∀ a : Fin d, ‖z a‖ ≤ ε n := by
              intro a
              have hle_sum : (z a) ^ 2 ≤ euclidNormSq z := by
                rw [euclidNormSq]
                exact Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ a)
              have hsq : (z a) ^ 2 ≤ (ε n) ^ 2 := le_trans hle_sum heuc_le
              have habs : |z a| ≤ ε n := by
                have hsq_abs : (|z a|) ^ 2 ≤ (ε n) ^ 2 := by
                  simpa [sq_abs] using hsq
                nlinarith [abs_nonneg (z a), hεn]
              simpa [Real.norm_eq_abs] using habs
            exact (pi_norm_le_iff_of_nonneg (le_of_lt hεn)).mpr hcoord
          have hρn_compact : ∀ n : ℕ, HasCompactSupport (ρn n) := by
            intro n
            change IsCompact (tsupport (ρn n))
            exact (ProperSpace.isCompact_closedBall (0 : DataSpace d) (ε n)).of_isClosed_subset
              isClosed_closure
              (closure_minimal
                (fun z hz => by
                  rw [Metric.mem_closedBall, dist_zero_right]
                  exact hρn_supp_norm n z hz)
                Metric.isClosed_closedBall)
          have hρn_cont : ∀ n : ℕ, Continuous (ρn n) := by
            intro n
            have hsmul : Continuous (fun z : DataSpace d => (ε n)⁻¹ • z) :=
              continuous_const_smul (ε n)⁻¹
            have hcompc : Continuous (fun z : DataSpace d => ρ ((ε n)⁻¹ • z)) :=
              hρ_smooth.1.continuous.comp hsmul
            exact continuous_const.mul hcompc
          have hρn_integrable : ∀ n : ℕ,
              Integrable (ρn n) (volume : Measure (DataSpace d)) := by
            intro n
            exact (hρn_cont n).integrable_of_hasCompactSupport (hρn_compact n)
          have hρn_bdd : ∀ n : ℕ, ∃ C : ℝ, ∀ z : DataSpace d, |ρn n z| ≤ C := by
            intro n
            obtain ⟨xmax, hmax⟩ :=
              (hρn_cont n).exists_forall_ge_of_hasCompactSupport (hρn_compact n)
            refine ⟨|ρn n xmax|, ?_⟩
            intro z
            rw [abs_of_nonneg (hρn_nonneg n z), abs_of_nonneg (hρn_nonneg n xmax)]
            exact hmax z
          have hh_integrable : Integrable h (volume : Measure (DataSpace d)) :=
            hcont.integrable_of_hasCompactSupport hcompact
          intro δ hδpos
          have huc : UniformContinuous h := hcompact.uniformContinuous_of_continuous hcont
          rw [Metric.uniformContinuous_iff] at huc
          obtain ⟨η, hηpos, hη⟩ := huc δ hδpos
          obtain ⟨N, hN⟩ := exists_nat_one_div_lt hηpos
          rw [Filter.eventually_atTop]
          refine ⟨N, ?_⟩
          intro n hn x
          have hεn_lt : ε n < η := by
            dsimp [ε]
            have hdenpos : 0 < (N : ℝ) + 1 := by positivity
            have hdenle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
              have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
              linarith
            exact lt_of_le_of_lt (one_div_le_one_div_of_le hdenpos hdenle) hN
          have htrans_int : ∫ y, ρn n (x - y) ∂(volume : Measure (DataSpace d)) = 1 := by
            rw [MeasureTheory.integral_sub_left_eq_self (f := ρn n)
              (μ := (volume : Measure (DataSpace d))) x]
            exact hρn_int n
          have hconst_int_eq :
              ∫ y, h x * ρn n (x - y) ∂(volume : Measure (DataSpace d)) = h x := by
            rw [MeasureTheory.integral_const_mul, htrans_int, mul_one]
          obtain ⟨C, hC⟩ := hρn_bdd n
          have hρn_shift_cont : Continuous (fun y : DataSpace d => ρn n (x - y)) :=
            (hρn_cont n).comp (continuous_const.sub continuous_id)
          have hρn_shift_int : Integrable (fun y : DataSpace d => ρn n (x - y))
              (volume : Measure (DataSpace d)) :=
            (hρn_integrable n).comp_sub_left x
          have hρn_shift_meas : AEStronglyMeasurable (fun y : DataSpace d => ρn n (x - y))
              (volume : Measure (DataSpace d)) :=
            hρn_shift_cont.aestronglyMeasurable
          have hCae : ∀ᵐ y : DataSpace d ∂(volume : Measure (DataSpace d)),
              ‖ρn n (x - y)‖ ≤ C := by
            filter_upwards with y
            rw [Real.norm_eq_abs]
            exact hC (x - y)
          have hprod_int : Integrable (fun y : DataSpace d => h y * ρn n (x - y))
              (volume : Measure (DataSpace d)) :=
            hh_integrable.mul_bdd hρn_shift_meas hCae
          have hconstprod_int : Integrable (fun y : DataSpace d => h x * ρn n (x - y))
              (volume : Measure (DataSpace d)) :=
            hρn_shift_int.const_mul (h x)
          have hdiff_eq : f n x - h x =
              ∫ y, (h y - h x) * ρn n (x - y) ∂(volume : Measure (DataSpace d)) := by
            calc
              f n x - h x
                  = (∫ y, h y * ρn n (x - y) ∂(volume : Measure (DataSpace d))) -
                      (∫ y, h x * ρn n (x - y) ∂(volume : Measure (DataSpace d))) := by
                      rw [hconst_int_eq]
              _ = ∫ y, (h y * ρn n (x - y) - h x * ρn n (x - y))
                    ∂(volume : Measure (DataSpace d)) := by
                      rw [MeasureTheory.integral_sub hprod_int hconstprod_int]
              _ = ∫ y, (h y - h x) * ρn n (x - y)
                    ∂(volume : Measure (DataSpace d)) := by
                      congr 1
                      funext y
                      ring
          have hbound_integrand : ∀ y : DataSpace d,
              ‖(h y - h x) * ρn n (x - y)‖ ≤ δ * ρn n (x - y) := by
            intro y
            by_cases hy : ρn n (x - y) = 0
            · simp [hy]
            · have hsupp := hρn_supp_norm n (x - y) hy
              have hdist : dist y x < η := by
                rw [dist_eq_norm]
                have hrev : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
                rw [hrev]
                exact lt_of_le_of_lt hsupp hεn_lt
              have hdiff_lt : |h y - h x| < δ := by
                have := hη hdist
                simpa [Real.dist_eq] using this
              rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρn_nonneg n (x - y))]
              exact mul_le_mul_of_nonneg_right (le_of_lt hdiff_lt) (hρn_nonneg n (x - y))
          have hprod_sub_int : Integrable
              (fun y : DataSpace d => (h y - h x) * ρn n (x - y))
              (volume : Measure (DataSpace d)) := by
            have := hprod_int.sub hconstprod_int
            simpa [sub_mul] using this
          have hnorm_int : Integrable
              (fun y : DataSpace d => ‖(h y - h x) * ρn n (x - y)‖)
              (volume : Measure (DataSpace d)) := hprod_sub_int.norm
          have hrhs_int : Integrable
              (fun y : DataSpace d => δ * ρn n (x - y))
              (volume : Measure (DataSpace d)) :=
            hρn_shift_int.const_mul δ
          have hint_le : ‖∫ y, (h y - h x) * ρn n (x - y)
                ∂(volume : Measure (DataSpace d))‖
              ≤ ∫ y, ‖(h y - h x) * ρn n (x - y)‖
                ∂(volume : Measure (DataSpace d)) :=
            MeasureTheory.norm_integral_le_integral_norm _
          have hmono : ∫ y, ‖(h y - h x) * ρn n (x - y)‖
                ∂(volume : Measure (DataSpace d))
              ≤ ∫ y, δ * ρn n (x - y) ∂(volume : Measure (DataSpace d)) :=
            MeasureTheory.integral_mono hnorm_int hrhs_int
              (show (fun y : DataSpace d => ‖(h y - h x) * ρn n (x - y)‖)
                ≤ (fun y : DataSpace d => δ * ρn n (x - y)) from hbound_integrand)
          have hrhs_val : ∫ y, δ * ρn n (x - y)
                ∂(volume : Measure (DataSpace d)) = δ := by
            rw [MeasureTheory.integral_const_mul, htrans_int, mul_one]
          rw [hdiff_eq, ← Real.norm_eq_abs]
          exact le_trans (le_trans hint_le hmono) (le_of_eq hrhs_val)
        rw [Metric.tendsto_atTop]
        intro ε hε
        let δ : ℝ := Real.sqrt (ε / 2)
        have hδpos : 0 < δ := Real.sqrt_pos.mpr (by linarith)
        have hδsq : δ ^ 2 < ε := by
          dsimp [δ]
          rw [Real.sq_sqrt (by linarith)]
          linarith
        have hδevent := huniform δ hδpos
        rw [Filter.eventually_atTop] at hδevent
        obtain ⟨N, hN⟩ := hδevent
        refine ⟨N, ?_⟩
        intro n hn
        have hpoint : ∀ x : DataSpace d, (f n x - h x) ^ 2 ≤ δ ^ 2 := by
          intro x
          have habs := hN n hn x
          have hsq := pow_le_pow_left₀ (abs_nonneg (f n x - h x)) habs 2
          simpa [sq_abs] using hsq
        let g : DataSpace d → ℝ := fun x => (f n x - h x) ^ 2
        have hg_cont : Continuous g := by
          exact ((hf_smooth n).1.continuous.sub hcont).pow 2
        have hg_meas : AEStronglyMeasurable g μ := hg_cont.aestronglyMeasurable
        have hg_bdd : ∀ᵐ x ∂μ, ‖g x‖ ≤ δ ^ 2 := by
          filter_upwards with x
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f n x - h x))]
          exact hpoint x
        have hg_int : Integrable g μ := MeasureTheory.Integrable.of_bound hg_meas (δ ^ 2) hg_bdd
        have hconst_int : Integrable (fun _ : DataSpace d => δ ^ 2) μ := integrable_const _
        have hle : ∫ x, g x ∂μ ≤ ∫ _x : DataSpace d, δ ^ 2 ∂μ :=
          MeasureTheory.integral_mono hg_int hconst_int (show g ≤ (fun _ : DataSpace d => δ ^ 2) from hpoint)
        have hconst_val : ∫ _x : DataSpace d, δ ^ 2 ∂μ = δ ^ 2 := by simp
        have hnonneg : 0 ≤ ∫ x, g x ∂μ := MeasureTheory.integral_nonneg (fun x => sq_nonneg _)
        have hbound_int : ∫ x, g x ∂μ ≤ δ ^ 2 := by
          simpa [hconst_val] using hle
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
        linarith
      have hlin : ∀ n : ℕ,
          (∫ x, lam * (f n x - h x) ^ 2
            + (1 - lam) * gradSq (fun y : DataSpace d => f n y - h y) x ∂μ)
          = lam * (∫ x, (f n x - h x) ^ 2 ∂μ)
            + (1 - lam) * (∫ x, gradSq (fun y : DataSpace d => f n y - h y) x ∂μ) := by
        intro n
        haveI : IsProbabilityMeasure μ := hμ
        have hbound_cont : ∀ (u : DataSpace d → ℝ), Continuous u → HasCompactSupport u →
            ∃ C : ℝ, ∀ x : DataSpace d, |u x| ≤ C := by
          intro u huc hucs
          obtain ⟨xmax, hmax⟩ := huc.exists_forall_ge_of_hasCompactSupport hucs
          obtain ⟨xmin, hmin⟩ := huc.exists_forall_le_of_hasCompactSupport hucs
          refine ⟨max |u xmax| |u xmin|, ?_⟩
          intro x
          rw [abs_le]
          constructor
          · have hx := hmin x
            have hneg : -u xmin ≤ |u xmin| := neg_le_abs _
            have hleC : |u xmin| ≤ max |u xmax| |u xmin| := le_max_right _ _
            linarith
          · have hx := hmax x
            have hupper : u xmax ≤ |u xmax| := le_abs_self _
            have hleC : |u xmax| ≤ max |u xmax| |u xmin| := le_max_left _ _
            linarith
        obtain ⟨Cf, hCf⟩ := hbound_cont (f n) (hf_smooth n).1.continuous (hf_smooth n).2
        obtain ⟨Ch, hCh⟩ := hbound_cont h hcont hcompact
        have hA_bound : ∀ x : DataSpace d,
            |(f n x - h x) ^ 2| ≤ (Cf + Ch) ^ 2 := by
          intro x
          rw [abs_of_nonneg (sq_nonneg _)]
          have hdiff_le : |f n x - h x| ≤ Cf + Ch := by
            calc
              |f n x - h x| = |f n x + (-h x)| := by ring_nf
              _ ≤ |f n x| + |-h x| := abs_add_le _ _
              _ = |f n x| + |h x| := by rw [abs_neg]
              _ ≤ Cf + Ch := add_le_add (hCf x) (hCh x)
          have hsq := pow_le_pow_left₀ (abs_nonneg (f n x - h x)) hdiff_le 2
          simpa [sq_abs] using hsq
        have hA_cont : Continuous (fun x : DataSpace d => (f n x - h x) ^ 2) :=
          ((hf_smooth n).1.continuous.sub hcont).pow 2
        have hA_int : Integrable (fun x : DataSpace d => (f n x - h x) ^ 2) μ := by
          refine MeasureTheory.Integrable.of_bound hA_cont.aestronglyMeasurable
            ((Cf + Ch) ^ 2) ?_
          filter_upwards with x
          rw [Real.norm_eq_abs]
          exact hA_bound x
        have hB_int : Integrable
            (fun x : DataSpace d => gradSq (fun y : DataSpace d => f n y - h y) x) μ :=
          grad_sq_difference_integrable_e38bc78c hdpos μ hμ hac h hLipschitz hcompact
            (f n) (hf_smooth n)
        have hterm1 : Integrable
            (fun x : DataSpace d => lam * (f n x - h x) ^ 2) μ :=
          hA_int.const_mul lam
        have hterm2 : Integrable
            (fun x : DataSpace d =>
              (1 - lam) * gradSq (fun y : DataSpace d => f n y - h y) x) μ :=
          hB_int.const_mul (1 - lam)
        calc
          (∫ x, lam * (f n x - h x) ^ 2
              + (1 - lam) * gradSq (fun y : DataSpace d => f n y - h y) x ∂μ)
              = (∫ x, lam * (f n x - h x) ^ 2 ∂μ) +
                  (∫ x, (1 - lam) * gradSq (fun y : DataSpace d => f n y - h y) x ∂μ) := by
                  rw [MeasureTheory.integral_add hterm1 hterm2]
          _ = lam * (∫ x, (f n x - h x) ^ 2 ∂μ) +
                (1 - lam) * (∫ x, gradSq (fun y : DataSpace d => f n y - h y) x ∂μ) := by
                rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
      have hlam : Filter.Tendsto
          (fun n : ℕ => lam * (∫ x, (f n x - h x) ^ 2 ∂μ))
          Filter.atTop (𝓝 (lam * (0 : ℝ))) :=
        hval.const_mul lam
      have hgrad : Filter.Tendsto
          (fun n : ℕ => (1 - lam) * (∫ x, gradSq (fun y : DataSpace d => f n y - h y) x ∂μ))
          Filter.atTop (𝓝 ((1 - lam) * (0 : ℝ))) :=
        hf_grad.const_mul (1 - lam)
      have hsum := hlam.add hgrad
      simp_rw [hlin]
      simpa using hsum
  /- @proof-region region.target-node.session.e5c9d6332eec85c6 end -/

end Statlib.Imported

