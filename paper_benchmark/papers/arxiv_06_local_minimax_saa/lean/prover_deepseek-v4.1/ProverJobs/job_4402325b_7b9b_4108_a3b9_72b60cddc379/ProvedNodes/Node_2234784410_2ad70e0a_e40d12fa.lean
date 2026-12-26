import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_2849259878_1e03c9f8_55a06a40
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_3184835802_d680e0e9_3f58cdb0
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102222370_0f7a3bc5_0457ff20
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_4102786802_edbdfa3c_440507a8

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379


open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem singular_psd_global_policy_pasting_2ad70e0a : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef),
    R n M Sigma mu Omega ≤
      sSup { v : ℝ | ∃ t : Vec d, t ∈ localBall M ∧
        v = sInf { r : ℝ | ∃ pi : Policy d n Omega,
          r = sSup { y : ℝ | ∃ s : Vec d, s ∈ localBall M ∧
            (∀ w : Vec d, Sigma.mulVec w = 0 →
              eucDot w (localMean n mu t) = eucDot w (localMean n mu s)) ∧
            y = ∫ x : Fin n → Vec d,
              (supportFunction Omega (localMean n mu s) -
                eucDot (pi.1 x).1 (localMean n mu s))
              ∂(sampleMeasure n (localMean n mu s) Sigma) } } } := by
  /- @proof-region region.target-node.session.05a982204e1a98b6 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma
    hSigma_symm hSigma_psd
  classical
  haveI : Nonempty Omega := ⟨⟨(0 : Vec d), hOmega_zero⟩⟩
  let K : Set (Vec d) := localBall M
  let theta : Vec d → Vec d := fun s => localMean n mu s
  let same : Vec d → Vec d → Prop := fun t s =>
    ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w (theta t) = eucDot w (theta s)
  let q : Policy d n Omega → Vec d → ℝ := fun pi s =>
    ∫ x : Fin n → Vec d,
      (supportFunction Omega (theta s) - eucDot (pi.1 x).1 (theta s))
        ∂(sampleMeasure n (theta s) Sigma)
  let V : Vec d → ℝ := fun t =>
    sInf { r : ℝ | ∃ pi : Policy d n Omega,
      r = sSup { y : ℝ | ∃ s : Vec d, s ∈ K ∧ same t s ∧ y = q pi s } }
  have hK_nonempty : K.Nonempty := by
    refine ⟨0, ?_⟩
    simp [K, localBall, eucNorm, eucDot]
    exact le_of_lt hM
  have heucNorm_continuous : Continuous (fun x : Vec d => eucNorm x) := by
    unfold eucNorm
    refine Real.continuous_sqrt.comp ?_
    unfold eucDot
    refine continuous_finset_sum _ ?_
    intro i _
    fun_prop
  have hK_closed : IsClosed K := by
    simpa [K, localBall] using
      (isClosed_le heucNorm_continuous (continuous_const : Continuous fun _ : Vec d => M))
  have hK_subset : K ⊆ Set.univ.pi (fun _ : Fin d => Set.Icc (-M) M) := by
    intro x hx
    rw [Set.mem_pi]
    intro i _
    have hxle : eucNorm x ≤ M := by simpa [K, localBall] using hx
    have hterm : x i * x i ≤ eucDot x x := by
      unfold eucDot
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin d => x j * x j)
        (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have h_abs_le : |x i| ≤ eucNorm x := by
      calc
        |x i| = Real.sqrt (x i ^ 2) := (Real.sqrt_sq_eq_abs (x i)).symm
        _ = Real.sqrt (x i * x i) := by ring_nf
        _ ≤ Real.sqrt (eucDot x x) := Real.sqrt_le_sqrt hterm
        _ = eucNorm x := rfl
    exact abs_le.mp (le_trans h_abs_le hxle)
  have hK_compact : IsCompact K := by
    have hpi_compact : IsCompact (Set.univ.pi (fun _ : Fin d => Set.Icc (-M) M)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    exact hpi_compact.of_isClosed_subset hK_closed hK_subset
  have htheta_continuous : Continuous theta := by
    unfold theta localMean
    fun_prop
  have hThetaK_compact : IsCompact (theta '' K) := hK_compact.image htheta_continuous
  have hPSDhalf : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)).PosSemidef := by
    have hsum : (Sigma + Sigma.transpose).PosSemidef := by
      simpa [hSigma_symm] using hSigma_psd.add hSigma_psd
    simpa using hsum.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hsample_gauss_prob : ∀ m : Vec d,
      IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) := by
    intro m
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [dif_pos hPSDhalf]
    refine Measure.isProbabilityMeasure_map ?_
    fun_prop
  have hsample_prob : ∀ m : Vec d, IsProbabilityMeasure (sampleMeasure n m Sigma) := by
    intro m
    unfold sampleMeasure
    haveI : ∀ _ : Fin n, IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure m Sigma) :=
      fun _ => hsample_gauss_prob m
    infer_instance
  have heucDot_continuous : Continuous (fun p : Vec d × Vec d => eucDot p.1 p.2) := by
    unfold eucDot
    fun_prop
  have hprod_compact : IsCompact (Omega ×ˢ (theta '' K)) :=
    hOmega_compact.prod hThetaK_compact
  have hAbsCompact : IsCompact
      ((fun p : Vec d × Vec d => |eucDot p.1 p.2|) '' (Omega ×ˢ (theta '' K))) := by
    refine hprod_compact.image ?_
    exact continuous_abs.comp heucDot_continuous
  let bound : ℝ := sSup
    ((fun p : Vec d × Vec d => |eucDot p.1 p.2|) '' (Omega ×ˢ (theta '' K)))
  have hbound_bdd : BddAbove
      ((fun p : Vec d × Vec d => |eucDot p.1 p.2|) '' (Omega ×ˢ (theta '' K))) :=
    hAbsCompact.bddAbove
  have hdot_abs_le : ∀ (w : Vec d), w ∈ Omega → ∀ z ∈ theta '' K,
      |eucDot w z| ≤ bound := by
    intro w hw z hz
    exact le_csSup hbound_bdd ⟨(w, z), ⟨hw, hz⟩, rfl⟩
  have hbound_nonneg : 0 ≤ bound := by
    rcases hK_nonempty with ⟨x0, hx0⟩
    let z : Vec d := theta x0
    have hz : z ∈ theta '' K := ⟨x0, hx0, rfl⟩
    have himg : |eucDot (0 : Vec d) z| ∈
        ((fun p : Vec d × Vec d => |eucDot p.1 p.2|) '' (Omega ×ˢ (theta '' K))) :=
      ⟨(0, z), ⟨hOmega_zero, hz⟩, rfl⟩
    have h0 : |eucDot (0 : Vec d) z| = 0 := by simp [eucDot]
    rw [← h0]
    exact le_csSup hbound_bdd himg
  have hdot_bdd : ∀ z ∈ theta '' K,
      BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) z)) := by
    intro z hz
    refine ⟨bound, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (le_abs_self _).trans (hdot_abs_le (w : Vec d) w.property z hz)
  have hsupport_le : ∀ z ∈ theta '' K, supportFunction Omega z ≤ bound := by
    intro z hz
    unfold supportFunction
    refine ciSup_le ?_
    intro w
    exact (le_abs_self _).trans (hdot_abs_le w w.property z hz)
  have hsupport_ge_dot : ∀ z ∈ theta '' K, ∀ w : Omega,
      eucDot (w : Vec d) z ≤ supportFunction Omega z := by
    intro z hz w
    unfold supportFunction
    exact le_ciSup (hdot_bdd z hz) w
  have hsupport_ge : ∀ z ∈ theta '' K, 0 ≤ supportFunction Omega z := by
    intro z hz
    have h0 := hsupport_ge_dot z hz ⟨(0 : Vec d), hOmega_zero⟩
    simpa [eucDot] using h0
  have hq_nonneg : ∀ (pi : Policy d n Omega) {s : Vec d}, s ∈ K → 0 ≤ q pi s := by
    intro pi s hs
    have hz : theta s ∈ theta '' K := ⟨s, hs, rfl⟩
    unfold q
    refine integral_nonneg ?_
    intro x
    exact sub_nonneg.mpr (hsupport_ge_dot (theta s) hz (pi.1 x))
  have hq_bounds : ∀ (pi : Policy d n Omega) {s : Vec d}, s ∈ K →
      0 ≤ q pi s ∧ q pi s ≤ 2 * bound := by
    intro pi s hs
    refine ⟨hq_nonneg pi hs, ?_⟩
    have hz : theta s ∈ theta '' K := ⟨s, hs, rfl⟩
    haveI : IsProbabilityMeasure (sampleMeasure n (theta s) Sigma) :=
      hsample_prob (theta s)
    let f : (Fin n → Vec d) → ℝ := fun x =>
      supportFunction Omega (theta s) - eucDot (pi.1 x).1 (theta s)
    have hval_meas : Measurable (fun x : Fin n → Vec d => (pi.1 x).1) :=
      (continuous_subtype_val.measurable).comp pi.2
    have hlin : Continuous (fun v : Vec d => eucDot v (theta s)) := by
      unfold eucDot
      fun_prop
    have hdot_meas : Measurable (fun x : Fin n → Vec d =>
        eucDot (pi.1 x).1 (theta s)) :=
      hlin.measurable.comp hval_meas
    have hf_meas : Measurable f := by
      exact measurable_const.sub hdot_meas
    have hf_nonneg : ∀ x : Fin n → Vec d, 0 ≤ f x := by
      intro x
      exact sub_nonneg.mpr (hsupport_ge_dot (theta s) hz (pi.1 x))
    have hf_upper : ∀ x : Fin n → Vec d, f x ≤ 2 * bound := by
      intro x
      have hlow : -bound ≤ eucDot (pi.1 x).1 (theta s) :=
        (abs_le.mp (hdot_abs_le ((pi.1 x).1) (pi.1 x).2 (theta s) hz)).1
      have hsupp : supportFunction Omega (theta s) ≤ bound :=
        hsupport_le (theta s) hz
      change supportFunction Omega (theta s) - eucDot (pi.1 x).1 (theta s) ≤ 2 * bound
      linarith
    have hf_norm : ∀ x : Fin n → Vec d, ‖f x‖ ≤ 2 * bound := by
      intro x
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)]
      exact hf_upper x
    have hf_integrable : Integrable f (sampleMeasure n (theta s) Sigma) :=
      Integrable.of_bound hf_meas.aestronglyMeasurable (2 * bound)
        (Filter.Eventually.of_forall hf_norm)
    have hConstIntegrable :
        Integrable (fun _ : Fin n → Vec d => (2 * bound : ℝ))
          (sampleMeasure n (theta s) Sigma) :=
      integrable_const _
    have hIntLe : ∫ x, f x ∂(sampleMeasure n (theta s) Sigma) ≤
        ∫ _x, (2 * bound : ℝ) ∂(sampleMeasure n (theta s) Sigma) :=
      integral_mono hf_integrable hConstIntegrable (fun x => hf_upper x)
    have hConstInt :
        ∫ _x, (2 * bound : ℝ) ∂(sampleMeasure n (theta s) Sigma) = 2 * bound := by
      rw [integral_const]
      have hreal : (sampleMeasure n (theta s) Sigma).real Set.univ = 1 := by
        simp [Measure.real, measure_univ]
      rw [hreal]
      simp
    have hIntLe' : ∫ x, f x ∂(sampleMeasure n (theta s) Sigma) ≤ 2 * bound :=
      hIntLe.trans_eq hConstInt
    simpa [q, f] using hIntLe'
  let const0 : Policy d n Omega :=
    ⟨fun _ => ⟨(0 : Vec d), hOmega_zero⟩, measurable_const⟩
  have hq_const0 : ∀ s : Vec d,
      q const0 s = supportFunction Omega (theta s) := by
    intro s
    haveI : IsProbabilityMeasure (sampleMeasure n (theta s) Sigma) :=
      hsample_prob (theta s)
    have hfun : (fun x : Fin n → Vec d =>
        supportFunction Omega (theta s) - eucDot (const0.1 x).1 (theta s)) =
        (fun _ : Fin n → Vec d => supportFunction Omega (theta s)) := by
      funext x
      simp [const0, eucDot]
    dsimp [q]
    rw [hfun, integral_const]
    have hreal : (sampleMeasure n (theta s) Sigma).real Set.univ = 1 := by
      simp [Measure.real, measure_univ]
    rw [hreal]
    simp
  have hV_le_bound : ∀ t : Vec d, t ∈ K → V t ≤ bound := by
    intro t ht
    dsimp [V]
    let Y0 : Set ℝ := { y : ℝ | ∃ s : Vec d, s ∈ K ∧ same t s ∧ y = q const0 s }
    let r0 : ℝ := sSup Y0
    have hY0_nonempty : Y0.Nonempty := by
      refine ⟨q const0 t, t, ht, ?_, rfl⟩
      intro w hw
      rfl
    have hr0_le : r0 ≤ bound := by
      refine csSup_le hY0_nonempty ?_
      intro y hy
      rcases hy with ⟨s, hs, hst, rfl⟩
      rw [hq_const0 s]
      exact hsupport_le (theta s) ⟨s, hs, rfl⟩
    have hr0_mem : r0 ∈ { r : ℝ | ∃ pi : Policy d n Omega,
        r = sSup { y : ℝ | ∃ s : Vec d, s ∈ K ∧ same t s ∧ y = q pi s } } :=
      ⟨const0, rfl⟩
    have hBddBelow : BddBelow { r : ℝ | ∃ pi : Policy d n Omega,
        r = sSup { y : ℝ | ∃ s : Vec d, s ∈ K ∧ same t s ∧ y = q pi s } } := by
      refine ⟨0, ?_⟩
      rintro r ⟨pi, rfl⟩
      let Ypi : Set ℝ := { y : ℝ | ∃ s : Vec d, s ∈ K ∧ same t s ∧ y = q pi s }
      have hYpi_nonempty : Ypi.Nonempty := by
        refine ⟨q pi t, t, ht, ?_, rfl⟩
        intro w hw
        rfl
      have hYpi_bdd : BddAbove Ypi := by
        refine ⟨2 * bound, ?_⟩
        rintro y ⟨s, hs, hst, rfl⟩
        exact (hq_bounds pi hs).2
      have hmem : q pi t ∈ Ypi := by
        refine ⟨t, ht, ?_, rfl⟩
        intro w hw
        rfl
      exact (hq_nonneg pi ht).trans (le_csSup hYpi_bdd hmem)
    exact (csInf_le hBddBelow hr0_mem).trans hr0_le
  let C : ℝ := sSup { v : ℝ | ∃ t : Vec d, t ∈ K ∧ v = V t }
  have hC_bdd : BddAbove { v : ℝ | ∃ t : Vec d, t ∈ K ∧ v = V t } := by
    refine ⟨bound, ?_⟩
    rintro v ⟨t, ht, rfl⟩
    exact hV_le_bound t ht
  have hC_upper : ∀ t : Vec d, t ∈ K → V t ≤ C := by
    intro t ht
    exact le_csSup hC_bdd ⟨t, ht, rfl⟩
  let kerSub : Submodule ℝ (Vec d) := LinearMap.ker (Matrix.mulVecLin Sigma)
  let kdim : ℕ := Module.finrank ℝ kerSub
  let kerBasis : Module.Basis (Fin kdim) ℝ kerSub := Module.finBasis ℝ kerSub
  let phi : Vec d → (Fin kdim → ℝ) := fun z j => eucDot (kerBasis j : Vec d) z
  have hphi_continuous : Continuous phi := by
    dsimp [phi]
    refine continuous_pi ?_
    intro j
    unfold eucDot
    fun_prop
  let A : Set (Fin kdim → ℝ) := phi '' (theta '' K)
  have hA_compact : IsCompact A := hThetaK_compact.image hphi_continuous
  have hphi_iff_same : ∀ t s : Vec d, same t s ↔ phi (theta t) = phi (theta s) := by
    intro t s
    constructor
    · intro h
      funext j
      have hj : (kerBasis j : Vec d) ∈ kerSub := (kerBasis j).property
      have hzero : Sigma.mulVec (kerBasis j : Vec d) = 0 := by
        dsimp [kerSub] at hj
        exact hj
      exact h (kerBasis j : Vec d) hzero
    · intro h w hwSigma
      have hwmem : w ∈ kerSub := by
        dsimp [kerSub]
        exact hwSigma
      let evalLin : Vec d → (kerSub →ₗ[ℝ] ℝ) := fun z =>
        { toFun := fun u => eucDot (u : Vec d) z
          map_add' := by
            intro x y
            simp [eucDot, add_mul, Finset.sum_add_distrib]
          map_smul' := by
            intro a x
            simp [eucDot, Finset.mul_sum, mul_assoc] }
      have hlin_sum : ∀ (z : Vec d) (u : kerSub),
          eucDot (u : Vec d) z =
            ∑ j : Fin kdim, (kerBasis.repr u) j •
              eucDot (kerBasis j : Vec d) z := by
        intro z u
        let L : kerSub →ₗ[ℝ] ℝ := evalLin z
        have hmap : L (∑ j : Fin kdim, (kerBasis.repr u) j • kerBasis j) =
            ∑ j : Fin kdim, (kerBasis.repr u) j • L (kerBasis j) := by
          rw [map_sum]
          simp [map_smul]
        calc
          eucDot (u : Vec d) z = L u := rfl
          _ = L (∑ j : Fin kdim, (kerBasis.repr u) j • kerBasis j) := by
            conv_lhs => rw [← kerBasis.sum_repr u]
          _ = ∑ j : Fin kdim,
                (kerBasis.repr u) j • L (kerBasis j) := hmap
          _ = ∑ j : Fin kdim, (kerBasis.repr u) j •
                eucDot (kerBasis j : Vec d) z := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rfl
      rw [hlin_sum (theta t) ⟨w, hwmem⟩, hlin_sum (theta s) ⟨w, hwmem⟩]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj := congrFun h j
      dsimp [phi] at hj
      rw [hj]
  let i0 : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hn⟩
  have hobs_phi_ae : ∀ s : Vec d,
      ∀ᵐ x ∂(sampleMeasure n (theta s) Sigma), phi (x i0) = phi (theta s) := by
    intro s
    have hdep := (singular_gaussian_kernel_fiber_measurability_edbdfa3c d n hn Sigma
      hSigma_symm hSigma_psd (theta s)).1
    have hall : ∀ᵐ x ∂(sampleMeasure n (theta s) Sigma), ∀ j : Fin kdim,
        eucDot (kerBasis j : Vec d) (x i0) =
          eucDot (kerBasis j : Vec d) (theta s) := by
      rw [Filter.eventually_all]
      intro j
      have hmem : (kerBasis j : Vec d) ∈ kerSub := (kerBasis j).property
      have hzero : Sigma.mulVec (kerBasis j : Vec d) = 0 := by
        dsimp [kerSub] at hmem
        exact hmem
      exact hdep (kerBasis j : Vec d) hzero i0
    refine hall.mono ?_
    intro x hx
    funext j
    simpa [phi] using hx j
  have hSeq : ∃ Pseq : ℕ → Policy d n Omega,
      (∀ i : ℕ, Measurable fun s : Vec d => q (Pseq i) s) ∧
      (∀ t : Vec d, t ∈ K → ∀ eps : ℝ, 0 < eps →
        ∃ i : ℕ, ∀ s : Vec d, s ∈ K → same t s → q (Pseq i) s ≤ V t + eps) := by
    exact countable_kernel_fiber_near_min_policies_0f7a3bc5 d Omega hOmega_compact
      hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_psd
  let toDualLin : Vec d →ₗ[ℝ] Module.Dual ℝ (Vec d) :=
    { toFun := fun z =>
        { toFun := fun y => eucDot y z
          map_add' := by
            intro y₁ y₂
            simp [eucDot, add_mul, Finset.sum_add_distrib]
          map_smul' := by
            intro r y
            simp [eucDot, Finset.mul_sum, mul_assoc] }
      map_add' := by
        intro z₁ z₂
        apply LinearMap.ext
        intro y
        simp [eucDot, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r z
        apply LinearMap.ext
        intro y
        simp [eucDot, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] }
  let ofDualLin : Module.Dual ℝ (Vec d) →ₗ[ℝ] Vec d :=
    { toFun := fun f i => f (standardBasis i)
      map_add' := by
        intro f g
        funext i
        simp
      map_smul' := by
        intro r f
        funext i
        simp }
  have hstandard_decomp : ∀ y : Vec d,
      y = ∑ i : Fin d, y i • standardBasis i := by
    intro y
    funext j
    simp [standardBasis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hDual_right : toDualLin.comp ofDualLin = LinearMap.id := by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro y
    change eucDot y (ofDualLin f) = f y
    calc
      eucDot y (ofDualLin f) = ∑ i : Fin d, y i * f (standardBasis i) := rfl
      _ = ∑ i : Fin d, f (y i • standardBasis i) := by simp
      _ = f (∑ i : Fin d, y i • standardBasis i) := by
        rw [map_sum]
      _ = f y := by
        conv_rhs => rw [hstandard_decomp y]
  have hDual_left : ofDualLin.comp toDualLin = LinearMap.id := by
    apply LinearMap.ext
    intro z
    funext i
    change (toDualLin z) (standardBasis i) = z i
    simp [toDualLin, eucDot, standardBasis]
  let incl : kerSub →ₗ[ℝ] Vec d := Submodule.subtype kerSub
  have hincl_ker : incl.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    intro x y hxy
    exact Subtype.ext hxy
  have hincl_dual_range : incl.dualMap.range = ⊤ := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, hincl_ker,
      Submodule.dualAnnihilator_bot]
  let dotDual : Vec d →ₗ[ℝ] Module.Dual ℝ kerSub :=
    incl.dualMap.comp toDualLin
  have hdot_range : dotDual.range = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have hf : f ∈ incl.dualMap.range := by rw [hincl_dual_range]; trivial
    rcases hf with ⟨g, hg⟩
    have hright_eval : toDualLin (ofDualLin g) = g := by
      have h := congrArg
        (fun L : Module.Dual ℝ (Vec d) →ₗ[ℝ] Module.Dual ℝ (Vec d) => L g) hDual_right
      simpa using h
    refine ⟨ofDualLin g, ?_⟩
    change incl.dualMap (toDualLin (ofDualLin g)) = f
    rw [hright_eval, hg]
  obtain ⟨secDot, hsecDot⟩ :=
    LinearMap.exists_rightInverse_of_surjective dotDual hdot_range
  have hsecDot_apply : ∀ f : Module.Dual ℝ kerSub, dotDual (secDot f) = f := by
    intro f
    have h := congrArg
      (fun L : Module.Dual ℝ kerSub →ₗ[ℝ] Module.Dual ℝ kerSub => L f) hsecDot
    simpa using h
  let coordToDual : (Fin kdim → ℝ) →ₗ[ℝ] Module.Dual ℝ kerSub :=
    { toFun := fun a => ∑ j : Fin kdim, a j • kerBasis.coord j
      map_add' := by
        intro a b
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := by
        intro r a
        simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hcoord_apply : ∀ (a : Fin kdim → ℝ) (j : Fin kdim),
      coordToDual a (kerBasis j) = a j := by
    intro a j
    change (∑ l : Fin kdim, a l • kerBasis.coord l) (kerBasis j) = a j
    simp [Module.Basis.coord_apply, Finsupp.single_apply, Finset.sum_ite_eq']
  let secCoord : (Fin kdim → ℝ) →ₗ[ℝ] Vec d := secDot.comp coordToDual
  have hphi_secCoord : ∀ a : Fin kdim → ℝ, phi (secCoord a) = a := by
    intro a
    funext j
    change eucDot (kerBasis j : Vec d) (secCoord a) = a j
    change dotDual (secCoord a) (kerBasis j) = a j
    rw [show secCoord a = secDot (coordToDual a) from rfl, hsecDot_apply,
      hcoord_apply]
  have heucDot_self_eq_zero : ∀ x : Vec d, eucDot x x = 0 → x = 0 := by
    intro x hx
    funext i
    have hterm_nonneg : 0 ≤ x i * x i := mul_self_nonneg (x i)
    have hterm_le : x i * x i ≤ eucDot x x := by
      unfold eucDot
      exact Finset.single_le_sum (s := Finset.univ)
        (f := fun j : Fin d => x j * x j)
        (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hterm_zero : x i * x i = 0 :=
      le_antisymm (by simpa [hx] using hterm_le) hterm_nonneg
    exact mul_self_eq_zero.mp hterm_zero
  let pairKer : kerSub →ₗ[ℝ] Module.Dual ℝ kerSub := dotDual.comp incl
  have hpair_injective : Function.Injective pairKer := by
    intro x y hxy
    have hzero : pairKer (x - y) = 0 := by simp [map_sub, hxy]
    have hval := congrArg
      (fun f : Module.Dual ℝ kerSub => f (x - y)) hzero
    have hx_dot : eucDot ((x - y : kerSub) : Vec d)
        ((x - y : kerSub) : Vec d) = 0 := by
      simpa [pairKer, dotDual, incl, toDualLin] using hval
    have hx0 : ((x - y : kerSub) : Vec d) = 0 :=
      heucDot_self_eq_zero _ hx_dot
    have hsub : x - y = 0 := Subtype.ext hx0
    exact sub_eq_zero.mp hsub
  have hfin_dual :
      Module.finrank ℝ kerSub = Module.finrank ℝ (Module.Dual ℝ kerSub) := by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := ℝ)
      (V := kerSub) (⊥ : Submodule ℝ kerSub)
    rw [Submodule.dualAnnihilator_bot] at h
    simpa using h.symm
  have hpair_surjective : Function.Surjective pairKer := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dual).mp
      hpair_injective
  obtain ⟨secOrthDot, hsecOrthDot⟩ :=
    LinearMap.exists_rightInverse_of_surjective pairKer
      (LinearMap.range_eq_top.mpr hpair_surjective)
  have hsecOrthDot_apply : ∀ f : Module.Dual ℝ kerSub,
      pairKer (secOrthDot f) = f := by
    intro f
    have h := congrArg
      (fun L : Module.Dual ℝ kerSub →ₗ[ℝ] Module.Dual ℝ kerSub => L f) hsecOrthDot
    simpa using h
  let secOrthCoord : (Fin kdim → ℝ) →ₗ[ℝ] kerSub := secOrthDot.comp coordToDual
  let secOrthVec : (Fin kdim → ℝ) →ₗ[ℝ] Vec d := incl.comp secOrthCoord
  have hphi_secOrthVec : ∀ a : Fin kdim → ℝ, phi (secOrthVec a) = a := by
    intro a
    funext j
    change pairKer (secOrthDot (coordToDual a)) (kerBasis j) = a j
    have h := congrArg
      (fun f : Module.Dual ℝ kerSub => f (kerBasis j))
      (hsecOrthDot_apply (coordToDual a))
    exact h.trans (hcoord_apply a j)
  let coordMap : Module.Dual ℝ kerSub →ₗ[ℝ] (Fin kdim → ℝ) :=
    { toFun := fun f j => f (kerBasis j)
      map_add' := by
        intro f g
        funext j
        simp
      map_smul' := by
        intro r f
        funext j
        simp }
  let phiLin : Vec d →ₗ[ℝ] (Fin kdim → ℝ) := coordMap.comp dotDual
  have hphiLin_eq : ∀ z : Vec d, phiLin z = phi z := by
    intro z
    rfl
  let c : ℝ := (Real.sqrt (n : ℝ))⁻¹
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos_real
  have hc_ne : c ≠ 0 := inv_ne_zero (ne_of_gt hsqrt_pos)
  have hphi_theta_lin : ∀ s : Vec d, phi (theta s) = phi mu + c • phi s := by
    intro s
    change phiLin (theta s) = phiLin mu + c • phiLin s
    have h1 : phiLin (theta s) = phiLin (mu + c • s) := rfl
    rw [h1, map_add, map_smul]
  have hsame_phi : ∀ t s : Vec d, same t s ↔ phi t = phi s := by
    intro t s
    rw [hphi_iff_same t s, hphi_theta_lin t, hphi_theta_lin s]
    constructor
    · intro h
      have h' : c • phi t = c • phi s := add_left_cancel h
      have h'' : phi t = phi s := by
        have := congrArg (fun z : Fin kdim → ℝ => c⁻¹ • z) h'
        simpa [smul_smul, inv_mul_cancel₀ hc_ne] using this
      exact h''
    · intro h
      rw [h]
  let secS : (Fin kdim → ℝ) → Vec d := fun a =>
    secOrthVec (Real.sqrt (n : ℝ) • (a - phi mu))
  have hsecOrthVec_continuous : Continuous secOrthVec :=
    LinearMap.continuous_of_finiteDimensional secOrthVec
  have hsecS_continuous : Continuous secS := by
    dsimp [secS]
    exact hsecOrthVec_continuous.comp (by fun_prop)
  have hphi_secS : ∀ a : Fin kdim → ℝ,
      phi (secS a) = Real.sqrt (n : ℝ) • (a - phi mu) := by
    intro a
    exact hphi_secOrthVec _
  have hc_mul_sqrt : c * Real.sqrt (n : ℝ) = 1 := by
    dsimp [c]
    exact inv_mul_cancel₀ (ne_of_gt hsqrt_pos)
  have hphi_theta_secS : ∀ a : Fin kdim → ℝ, phi (theta (secS a)) = a := by
    intro a
    rw [hphi_theta_lin (secS a), hphi_secS a, smul_smul, hc_mul_sqrt, one_smul]
    abel
  let Vorth := { v : Vec d // ∀ w : Vec d, Sigma.mulVec w = 0 → eucDot w v = 0 }
  have hphi_of_vorth : ∀ v : Vorth, phi v.1 = 0 := by
    intro v
    funext j
    have hmem : (kerBasis j : Vec d) ∈ kerSub := (kerBasis j).property
    have hzero : Sigma.mulVec (kerBasis j : Vec d) = 0 := by
      dsimp [kerSub] at hmem
      exact hmem
    simpa [phi] using v.2 (kerBasis j : Vec d) hzero
  have heucDot_phi_zero : ∀ v : Vec d, phi v = 0 → ∀ w : Vec d,
      Sigma.mulVec w = 0 → eucDot w v = 0 := by
    intro v hv w hw
    have hwmem : w ∈ kerSub := by
      dsimp [kerSub]
      exact hw
    let L : kerSub →ₗ[ℝ] ℝ :=
      { toFun := fun u => eucDot (u : Vec d) v
        map_add' := by
          intro x y
          simp [eucDot, add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro a x
          simp [eucDot, Finset.mul_sum, mul_assoc] }
    have hmap : L (∑ j : Fin kdim, (kerBasis.repr ⟨w, hwmem⟩) j • kerBasis j) =
        ∑ j : Fin kdim, (kerBasis.repr ⟨w, hwmem⟩) j • L (kerBasis j) := by
      rw [map_sum]
      simp [map_smul]
    have hLw : L ⟨w, hwmem⟩ =
        ∑ j : Fin kdim, (kerBasis.repr ⟨w, hwmem⟩) j • L (kerBasis j) := by
      calc
        L ⟨w, hwmem⟩ =
            L (∑ j : Fin kdim, (kerBasis.repr ⟨w, hwmem⟩) j • kerBasis j) := by
          conv_lhs => rw [← kerBasis.sum_repr ⟨w, hwmem⟩]
        _ = ∑ j : Fin kdim, (kerBasis.repr ⟨w, hwmem⟩) j • L (kerBasis j) := hmap
    have hsum_zero :
        (∑ j : Fin kdim, (kerBasis.repr ⟨w, hwmem⟩) j • L (kerBasis j)) = 0 := by
      refine Finset.sum_eq_zero ?_
      intro j _
      have hvj : eucDot (kerBasis j : Vec d) v = 0 := by
        have := congrFun hv j
        simpa [phi] using this
      simp [L, hvj]
    have hzero : L ⟨w, hwmem⟩ = 0 := by
      rw [hLw, hsum_zero]
    simpa [L] using hzero
  haveI : Nonempty Vorth :=
    ⟨⟨(0 : Vec d), by intro w hw; simp [eucDot]⟩⟩
  obtain ⟨vseq, hvseq_dense⟩ := TopologicalSpace.exists_dense_seq Vorth
  have hfiber_continuous : ∀ (pi : Policy d n Omega) (s0 : Vec d),
      Continuous (fun v : Vorth => q pi (s0 + v.1)) := by
    intro pi s0
    exact kernel_orthogonal_fiber_risk_continuity_1e03c9f8 d Omega hOmega_compact
      hOmega_zero mu n hn Sigma hSigma_symm hSigma_psd pi s0
  have heucDot_comm : ∀ x y : Vec d, eucDot x y = eucDot y x := by
    intro x y
    simp [eucDot, mul_comm]
  have heucDot_self_nonneg : ∀ x : Vec d, 0 ≤ eucDot x x := by
    intro x
    unfold eucDot
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have heucDot_sq_expand : ∀ (x v : Vec d) (r : ℝ),
      eucDot (x + r • v) (x + r • v) =
        eucDot x x + r * eucDot v x + r * eucDot x v +
          r ^ 2 * eucDot v v := by
    intro x v r
    have hlin : toDualLin (x + r • v) = toDualLin x + r • toDualLin v := by
      rw [map_add, map_smul]
    calc
      eucDot (x + r • v) (x + r • v)
          = (toDualLin (x + r • v)) (x + r • v) := rfl
      _ = (toDualLin x + r • toDualLin v) (x + r • v) := by rw [hlin]
      _ = (toDualLin x) (x + r • v) + r * (toDualLin v) (x + r • v) := by simp
      _ = ((toDualLin x) x + r * (toDualLin x) v) +
            r * ((toDualLin v) x + r * (toDualLin v) v) := by
          simp [map_add, map_smul]
      _ = eucDot x x + r * eucDot v x + r * eucDot x v +
            r ^ 2 * eucDot v v := by
          simp [toDualLin]
          ring
  have hmain_eps : ∀ eps : ℝ, 0 < eps →
      R n M Sigma mu Omega ≤ C + eps := by
    intro eps heps
    obtain ⟨Pseq, hPmeas, hPapprox⟩ := hSeq
    let Dthr : ℝ := C + eps / 2
    let Good : ℕ → Set (Fin kdim → ℝ) := fun i =>
      A ∩ { a : Fin kdim → ℝ | ¬
        ((secS a ∈ K ∧ Dthr < q (Pseq i) (secS a)) ∨
          (∃ n : ℕ, secS a + (vseq n).1 ∈ K ∧
            Dthr < q (Pseq i) (secS a + (vseq n).1))) }
    have hA_meas : MeasurableSet A := hA_compact.isClosed.measurableSet
    have hGood_meas : ∀ i : ℕ, MeasurableSet (Good i) := by
      intro i
      have hbad0 : MeasurableSet
          { a : Fin kdim → ℝ |
            secS a ∈ K ∧ Dthr < q (Pseq i) (secS a) } := by
        have h1 : MeasurableSet { a : Fin kdim → ℝ | secS a ∈ K } :=
          hsecS_continuous.measurable hK_closed.measurableSet
        have h2 : MeasurableSet
            { a : Fin kdim → ℝ | Dthr < q (Pseq i) (secS a) } := by
          have hqcomp : Measurable fun a : Fin kdim → ℝ =>
              q (Pseq i) (secS a) :=
            (hPmeas i).comp hsecS_continuous.measurable
          exact hqcomp (isOpen_Ioi.measurableSet)
        exact h1.inter h2
      have hbadN : MeasurableSet
          { a : Fin kdim → ℝ |
            ∃ n : ℕ, secS a + (vseq n).1 ∈ K ∧
              Dthr < q (Pseq i) (secS a + (vseq n).1) } := by
        have hEq : { a : Fin kdim → ℝ |
            ∃ n : ℕ, secS a + (vseq n).1 ∈ K ∧
              Dthr < q (Pseq i) (secS a + (vseq n).1) } =
            ⋃ n : ℕ, { a : Fin kdim → ℝ | secS a + (vseq n).1 ∈ K ∧
              Dthr < q (Pseq i) (secS a + (vseq n).1) } := by
          ext a
          simp
        rw [hEq]
        refine MeasurableSet.iUnion (fun n : ℕ => ?_)
        let fn : (Fin kdim → ℝ) → Vec d := fun a => secS a + (vseq n).1
        have hfn_cont : Continuous fn := hsecS_continuous.add continuous_const
        have h1 : MeasurableSet { a : Fin kdim → ℝ | fn a ∈ K } :=
          hfn_cont.measurable hK_closed.measurableSet
        have h2 : MeasurableSet
            { a : Fin kdim → ℝ | Dthr < q (Pseq i) (fn a) } := by
          have hqcomp : Measurable fun a : Fin kdim → ℝ => q (Pseq i) (fn a) :=
            (hPmeas i).comp hfn_cont.measurable
          exact hqcomp (isOpen_Ioi.measurableSet)
        exact h1.inter h2
      have hbad : MeasurableSet
          { a : Fin kdim → ℝ |
            (secS a ∈ K ∧ Dthr < q (Pseq i) (secS a)) ∨
              (∃ n : ℕ, secS a + (vseq n).1 ∈ K ∧
                Dthr < q (Pseq i) (secS a + (vseq n).1)) } :=
        hbad0.union hbadN
      exact hA_meas.inter hbad.compl
    have hGood_cover : ∀ a : Fin kdim → ℝ, a ∈ A → ∃ i : ℕ, a ∈ Good i := by
      intro a ha
      rcases ha with ⟨z, hz, rfl⟩
      rcases hz with ⟨t, ht, rfl⟩
      have hstep := hPapprox t ht (eps / 4) (by linarith)
      rcases hstep with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      constructor
      · exact ⟨theta t, ⟨t, ht, rfl⟩, rfl⟩
      · intro hbad
        rcases hbad with h0 | h2
        · rcases h0 with ⟨hsecK, hqgt⟩
          have hsame : same t (secS (phi (theta t))) := by
            refine (hphi_iff_same t (secS (phi (theta t)))).mpr ?_
            exact (hphi_theta_secS (phi (theta t))).symm
          have hbound := hi (secS (phi (theta t))) hsecK hsame
          have hCupper := hC_upper t ht
          dsimp [Dthr] at hqgt
          linarith
        · rcases h2 with ⟨n, hnK, hqgt⟩
          let a0 : Fin kdim → ℝ := phi (theta t)
          let vn : Vec d := (vseq n).1
          have hphi_vn : phi vn = 0 := hphi_of_vorth (vseq n)
          have hphi_add : phi (secS a0 + vn) = phi (secS a0) := by
            have hlin := map_add phiLin (secS a0) vn
            have hlin' : phi (secS a0 + vn) = phi (secS a0) + phi vn := by
              simpa [phiLin, coordMap, dotDual, incl, toDualLin, phi] using hlin
            rw [hlin', hphi_vn, add_zero]
          have hphi_theta_new : phi (theta (secS a0 + vn)) = a0 := by
            calc
              phi (theta (secS a0 + vn)) = phi mu + c • phi (secS a0 + vn) :=
                hphi_theta_lin _
              _ = phi mu + c • phi (secS a0) := by rw [hphi_add]
              _ = phi (theta (secS a0)) := (hphi_theta_lin (secS a0)).symm
              _ = a0 := hphi_theta_secS a0
          have hsame : same t (secS a0 + vn) := by
            refine (hphi_iff_same t (secS a0 + vn)).mpr ?_
            exact hphi_theta_new.symm
          have hbound := hi (secS a0 + vn) hnK hsame
          have hCupper := hC_upper t ht
          dsimp [Dthr] at hqgt
          linarith
    let ind : (Fin kdim → ℝ) → ℕ := fun a =>
      if h : a ∈ A then Nat.find (hGood_cover a h) else 0
    have hind_meas : Measurable ind := by
      have hle_meas : ∀ n : ℕ, MeasurableSet { a : Fin kdim → ℝ | ind a ≤ n } := by
        intro n
        have hset : { a : Fin kdim → ℝ | ind a ≤ n } =
            Aᶜ ∪ (A ∩ ⋃ k : ℕ, if k ≤ n then Good k else ∅) := by
          ext a
          constructor
          · intro ha
            by_cases hmem : a ∈ A
            · right
              refine ⟨hmem, ?_⟩
              dsimp [ind] at ha
              rw [dif_pos hmem] at ha
              have hspec : a ∈ Good (Nat.find (hGood_cover a hmem)) :=
                Nat.find_spec (hGood_cover a hmem)
              refine Set.mem_iUnion.mpr ⟨Nat.find (hGood_cover a hmem), ?_⟩
              simp [ha, hspec]
            · exact Or.inl hmem
          · intro ha
            rcases ha with hnot | ⟨hmem, hk⟩
            · dsimp [ind]
              rw [dif_neg hnot]
              exact Nat.zero_le n
            · dsimp [ind]
              rw [dif_pos hmem]
              rw [Set.mem_iUnion] at hk
              rcases hk with ⟨k, hk⟩
              by_cases hk_le : k ≤ n
              · simp [hk_le] at hk
                have hle : Nat.find (hGood_cover a hmem) ≤ k :=
                  Nat.find_min' (hGood_cover a hmem) hk
                omega
              · simp [hk_le] at hk
        rw [hset]
        refine hA_meas.compl.union (hA_meas.inter ?_)
        exact MeasurableSet.iUnion fun k => by
          by_cases hk : k ≤ n
          · simpa [hk] using hGood_meas k
          · simpa [hk]
      refine measurable_to_nat ?_
      intro a
      by_cases hzero : ind a = 0
      · have hset : ind ⁻¹' {ind a} = { b : Fin kdim → ℝ | ind b ≤ 0 } := by
          ext b
          simp [hzero]
        rw [hset]
        exact hle_meas 0
      · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hzero
        have hset : ind ⁻¹' {ind a} =
            { b : Fin kdim → ℝ | ind b ≤ n + 1 } \
              { b : Fin kdim → ℝ | ind b ≤ n } := by
          ext b
          constructor
          · intro hb
            simp at hb ⊢
            rw [hb, hn]
            exact ⟨le_rfl, by omega⟩
          · intro hb
            simp at hb ⊢
            rcases hb with ⟨hle1, hnot⟩
            have : ind b = n + 1 := by omega
            simpa [hn, this]
        rw [hset]
        exact (hle_meas (n + 1)).diff (hle_meas n)
    have hGood_bound : ∀ (i : ℕ) (a : Fin kdim → ℝ) (s : Vec d),
        a ∈ Good i → s ∈ K → phi (theta s) = a →
        q (Pseq i) s ≤ Dthr := by
      intro i a s hGood hs hphi_s
      let pi := Pseq i
      have hnotbad := hGood.2
      let x := secS a
      let v0vec := s - x
      have hsameθ : phi (theta s) = phi (theta x) := by
        rw [hphi_s, hphi_theta_secS]
      have hsame_phi_sx : phi s = phi x :=
        (hsame_phi s x).mp ((hphi_iff_same s x).mpr hsameθ)
      have hphi_v0_zero : phi v0vec = 0 := by
        have hlin := map_sub phiLin s x
        have hlin' : phi v0vec = phi s - phi x := by
          simpa [v0vec, hphiLin_eq] using hlin
        rw [hlin', hsame_phi_sx, sub_self]
      let v0 : Vorth := ⟨v0vec, heucDot_phi_zero v0vec hphi_v0_zero⟩
      have hs_eq : x + v0vec = s := by
        dsimp [v0vec]
        abel
      by_cases hvzero : v0vec = 0
      · have hx_eq_s : x = s := by
          rw [← hs_eq, hvzero, add_zero]
        have hxK : x ∈ K := by simpa [hx_eq_s] using hs
        have hqle : q pi x ≤ Dthr := by
          refine le_of_not_gt ?_
          intro hgt
          exact hnotbad (Or.inl ⟨hxK, hgt⟩)
        simpa [hx_eq_s] using hqle
      · have hx_ker : x ∈ kerSub := by
          dsimp [x, secS, secOrthVec, secOrthCoord, incl]
          exact Subtype.property _
        have hx_sigma : Sigma.mulVec x = 0 := by
          dsimp [kerSub] at hx_ker
          exact hx_ker
        have horth_xv : eucDot x v0vec = 0 := v0.2 x hx_sigma
        have horth_vx : eucDot v0vec x = 0 := by
          rw [heucDot_comm v0vec x]
          exact horth_xv
        have hdot_formula : ∀ r : ℝ,
            eucDot (x + r • v0vec) (x + r • v0vec) =
              eucDot x x + r ^ 2 * eucDot v0vec v0vec := by
          intro r
          rw [heucDot_sq_expand x v0vec r, horth_xv, horth_vx]
          ring
        have hs_sq_eq : eucDot s s =
            eucDot x x + eucDot v0vec v0vec := by
          have h1 := hdot_formula 1
          have hxv : x + (1 : ℝ) • v0vec = s := by simpa using hs_eq
          rw [hxv] at h1
          simpa using h1
        have hvpos : 0 < eucDot v0vec v0vec := by
          have hnonneg : 0 ≤ eucDot v0vec v0vec := heucDot_self_nonneg v0vec
          have hne : eucDot v0vec v0vec ≠ 0 := by
            intro h0
            exact hvzero (heucDot_self_eq_zero v0vec h0)
          exact lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hs_le_M : eucNorm s ≤ M := by simpa [K, localBall] using hs
        have hs_sq_le : eucDot s s ≤ M ^ 2 := by
          have hsqrt_le : Real.sqrt (eucDot s s) ≤ M := hs_le_M
          have hsqrt_nonneg : 0 ≤ Real.sqrt (eucDot s s) := Real.sqrt_nonneg _
          have hsq : Real.sqrt (eucDot s s) * Real.sqrt (eucDot s s) ≤ M * M :=
            mul_self_le_mul_self hsqrt_nonneg hsqrt_le
          have hsq_sqrt : Real.sqrt (eucDot s s) * Real.sqrt (eucDot s s) =
              eucDot s s := by
            rw [← sq, Real.sq_sqrt (heucDot_self_nonneg s)]
          simpa [sq, hsq_sqrt] using hsq
        have hinterior : ∀ r : ℝ, 0 ≤ r → r < 1 →
            eucNorm (x + r • v0vec) < M := by
          intro r hr0 hr1
          have hr2_lt : r ^ 2 < 1 := by nlinarith
          have hterm_lt : r ^ 2 * eucDot v0vec v0vec <
              eucDot v0vec v0vec := by
            have := mul_lt_mul_of_pos_right hr2_lt hvpos
            simpa using this
          have hdot_lt : eucDot (x + r • v0vec) (x + r • v0vec) <
              eucDot s s := by
            rw [hdot_formula r, hs_sq_eq]
            linarith
          have hdot_lt_M2 : eucDot (x + r • v0vec) (x + r • v0vec) <
              M ^ 2 := lt_of_lt_of_le hdot_lt hs_sq_le
          calc
            eucNorm (x + r • v0vec) =
                Real.sqrt (eucDot (x + r • v0vec) (x + r • v0vec)) := rfl
            _ < Real.sqrt (M ^ 2) :=
              Real.sqrt_lt_sqrt (heucDot_self_nonneg _) hdot_lt_M2
            _ = M := by
              rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt hM)]
        have hnotbadN : ∀ n : ℕ, x + (vseq n).1 ∈ K →
            ¬ Dthr < q pi (x + (vseq n).1) := by
          intro n hnK hgt
          exact hnotbad (Or.inr ⟨n, by simpa [x] using hnK, by simpa [x] using hgt⟩)
        have hr_bound : ∀ r : ℝ, 0 ≤ r → r < 1 →
            q pi (x + r • v0vec) ≤ Dthr := by
          intro r hr0 hr1
          refine le_of_not_gt ?_
          intro hgt
          let y : Vorth := ⟨r • v0vec, by
            apply heucDot_phi_zero
            have hlin := map_smul phiLin r v0vec
            have hlin' : phi (r • v0vec) = r • phi v0vec := by
              simpa [hphiLin_eq] using hlin
            rw [hlin', hphi_v0_zero, smul_zero]⟩
          have hy_norm : eucNorm (x + y.1) < M := by
            simpa [y] using hinterior r hr0 hr1
          have hf_cont : Continuous fun v : Vorth => q pi (x + v.1) :=
            hfiber_continuous pi x
          have hg_cont : Continuous fun v : Vorth => eucNorm (x + v.1) := by
            exact heucNorm_continuous.comp
              (continuous_const.add continuous_subtype_val)
          have hU_open : IsOpen { v : Vorth | Dthr < q pi (x + v.1) } :=
            isOpen_Ioi.preimage hf_cont
          have hV_open : IsOpen { v : Vorth | eucNorm (x + v.1) < M } :=
            isOpen_Iio.preimage hg_cont
          have hUV_open : IsOpen
              ({ v : Vorth | Dthr < q pi (x + v.1) } ∩
                { v : Vorth | eucNorm (x + v.1) < M }) :=
            hU_open.inter hV_open
          have hy_mem : y ∈ ({ v : Vorth | Dthr < q pi (x + v.1) } ∩
              { v : Vorth | eucNorm (x + v.1) < M }) := by
            refine ⟨?_, hy_norm⟩
            simpa [y] using hgt
          rcases Metric.isOpen_iff.mp hUV_open y hy_mem with
            ⟨δ, hδpos, hballsub⟩
          have hdense : Dense (Set.range vseq) := hvseq_dense
          rcases Metric.dense_iff.mp hdense y δ hδpos with
            ⟨z, hzball, hzrange⟩
          rcases hzrange with ⟨n, rfl⟩
          have hzn := hballsub hzball
          have hqgt : Dthr < q pi (x + (vseq n).1) := hzn.1
          have hnk : x + (vseq n).1 ∈ K := by
            simp [K, localBall]
            exact le_of_lt hzn.2
          exact hnotbadN n hnk hqgt
        have hphi_v0_sub : phi v0vec = 0 := hphi_v0_zero
        let scaleMap : ℝ → Vorth := fun r =>
          ⟨r • v0vec, by
            apply heucDot_phi_zero
            have hlin := map_smul phiLin r v0vec
            have hlin' : phi (r • v0vec) = r • phi v0vec := by
              simpa [hphiLin_eq] using hlin
            rw [hlin', hphi_v0_zero, smul_zero]⟩
        have hscale_continuous : Continuous scaleMap := by
          dsimp [scaleMap]
          exact Continuous.subtype_mk (continuous_id.smul continuous_const) _
        refine le_of_not_gt ?_
        intro hgt_s
        have hq_s : Dthr < q pi (x + v0vec) := by
          simpa [v0vec] using hgt_s
        have hf_cont : Continuous fun v : Vorth => q pi (x + v.1) :=
          hfiber_continuous pi x
        have hU_open : IsOpen { v : Vorth | Dthr < q pi (x + v.1) } :=
          isOpen_Ioi.preimage hf_cont
        have hv0_mem : v0 ∈ { v : Vorth | Dthr < q pi (x + v.1) } := by
          simpa [v0, v0vec] using hq_s
        have hpre_open : IsOpen (scaleMap ⁻¹' { v : Vorth | Dthr < q pi (x + v.1) }) :=
          hU_open.preimage hscale_continuous
        have hscale1 : scaleMap 1 = v0 := by
          apply Subtype.ext
          dsimp [scaleMap, v0]
          simp
        have h1mem : (1 : ℝ) ∈ scaleMap ⁻¹'
            { v : Vorth | Dthr < q pi (x + v.1) } := by
          change Dthr < q pi (x + (scaleMap 1).1)
          rw [hscale1]
          exact hv0_mem
        rcases Metric.isOpen_iff.mp hpre_open 1 h1mem with
          ⟨δ, hδpos, hballsub⟩
        let r := 1 - min (δ / 2) (1 / 2)
        have hmin_pos : 0 < min (δ / 2) (1 / 2) := lt_min (half_pos hδpos) (by norm_num)
        have hmin_le_half : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
        have hmin_le_delta : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
        have hr0 : 0 ≤ r := by
          dsimp [r]
          linarith
        have hr1 : r < 1 := by
          dsimp [r]
          linarith
        have hdist : dist r 1 < δ := by
          rw [Real.dist_eq]
          have habs : |r - 1| = min (δ / 2) (1 / 2) := by
            dsimp [r]
            rw [show (1 - min (δ / 2) (1 / 2) : ℝ) - 1 = -(min (δ / 2) (1 / 2)) by ring]
            rw [abs_neg, abs_of_nonneg (le_of_lt hmin_pos)]
          rw [habs]
          linarith
        have hrU := hballsub hdist
        have hq_r : Dthr < q pi (x + r • v0vec) := by
          simpa [scaleMap] using hrU
        have hle_r := hr_bound r hr0 hr1
        linarith
    let obs : (Fin n → Vec d) → (Fin kdim → ℝ) := fun x => phi (x i0)
    have hobs_meas : Measurable obs := by
      have heval_i0 : Continuous (fun x : Fin n → Vec d => x i0) :=
        continuous_apply i0
      exact hphi_continuous.measurable.comp heval_i0.measurable
    have hidx_meas : Measurable (fun x : Fin n → Vec d => ind (obs x)) :=
      hind_meas.comp hobs_meas
    have hpi_action_meas : Measurable
        (fun x : Fin n → Vec d => (Pseq (ind (obs x))).1 x) := by
      intro B hB
      have hset :
          (fun x : Fin n → Vec d => (Pseq (ind (obs x))).1 x) ⁻¹' B =
            ⋃ i : ℕ, ((fun x : Fin n → Vec d => ind (obs x)) ⁻¹' {i}) ∩
              ((Pseq i).1 ⁻¹' B) := by
        ext x
        constructor
        · intro hx
          rw [Set.mem_iUnion]
          refine ⟨ind (obs x), ?_, hx⟩
          simp
        · intro hx
          rw [Set.mem_iUnion] at hx
          rcases hx with ⟨i, hi1, hi2⟩
          have hi : ind (obs x) = i := by simpa using hi1
          simpa [hi] using hi2
      rw [hset]
      exact MeasurableSet.iUnion fun i =>
        (hidx_meas (measurableSet_singleton i)).inter ((Pseq i).2 hB)
    let piPolicy : Policy d n Omega :=
      ⟨fun x => (Pseq (ind (obs x))).1 x, hpi_action_meas⟩
    have hpi_bound : ∀ s : Vec d, s ∈ K → q piPolicy s ≤ Dthr := by
      intro s hs
      let a : Fin kdim → ℝ := phi (theta s)
      have ha : a ∈ A := ⟨theta s, ⟨s, hs, rfl⟩, rfl⟩
      have hGood_i : a ∈ Good (ind a) := by
        dsimp [ind]
        rw [dif_pos ha]
        exact Nat.find_spec (hGood_cover a ha)
      have hbound_i : q (Pseq (ind a)) s ≤ Dthr :=
        hGood_bound (ind a) a s hGood_i hs rfl
      have hq_eq : q piPolicy s = q (Pseq (ind a)) s := by
        dsimp [q]
        refine integral_congr_ae ?_
        filter_upwards [hobs_phi_ae s] with x hx
        have hix : ind (obs x) = ind a := by
          dsimp [obs, a]
          rw [hx]
        simp [piPolicy, hix]
      rw [hq_eq]
      exact hbound_i
    have hrisk_le : policyRisk n M Sigma mu Omega piPolicy ≤ Dthr := by
      change sSup { r : ℝ | ∃ t : Vec d, t ∈ K ∧
        r = q piPolicy t } ≤ Dthr
      have hne : { r : ℝ | ∃ t : Vec d, t ∈ K ∧ r = q piPolicy t }.Nonempty := by
        rcases hK_nonempty with ⟨t, ht⟩
        exact ⟨q piPolicy t, t, ht, rfl⟩
      refine csSup_le hne ?_
      rintro r ⟨t, ht, rfl⟩
      exact hpi_bound t ht
    have hR_le_risk : R n M Sigma mu Omega ≤
        policyRisk n M Sigma mu Omega piPolicy := by
      dsimp [R]
      refine csInf_le ?_ ⟨piPolicy, rfl⟩
      refine ⟨0, ?_⟩
      rintro r ⟨pi, rfl⟩
      change 0 ≤ sSup { r : ℝ | ∃ t : Vec d, t ∈ K ∧
        r = q pi t }
      rcases hK_nonempty with ⟨t, ht⟩
      have hbdd : BddAbove { r : ℝ | ∃ t : Vec d, t ∈ K ∧ r = q pi t } := by
        refine ⟨2 * bound, ?_⟩
        rintro r ⟨s, hs, rfl⟩
        exact (hq_bounds pi hs).2
      have hmem : q pi t ∈ { r : ℝ | ∃ t : Vec d, t ∈ K ∧ r = q pi t } :=
        ⟨t, ht, rfl⟩
      exact (hq_nonneg pi ht).trans (le_csSup hbdd hmem)
    refine hR_le_risk.trans (hrisk_le.trans ?_)
    dsimp [Dthr]
    linarith
  have hRC : R n M Sigma mu Omega ≤ C := by
    exact le_of_forall_pos_le_add (fun eps heps => hmain_eps eps heps)
  change R n M Sigma mu Omega ≤ C
  exact hRC
  /- @proof-region region.target-node.session.05a982204e1a98b6 end -/

end Statlib.Imported

