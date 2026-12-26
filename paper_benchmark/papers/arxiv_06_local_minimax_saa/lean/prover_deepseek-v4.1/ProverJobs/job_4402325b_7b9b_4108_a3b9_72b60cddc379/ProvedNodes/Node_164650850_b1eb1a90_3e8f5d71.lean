import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_1927862142_1b29a645_02dcc74d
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
theorem fiber_uniform_approximation_from_l1_sequence_b1eb1a90 : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d) (n : ℕ) (hn : 1 ≤ n)
    (M : ℝ) (hM : 0 < M)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigma.transpose = Sigma)
    (hSigma_psd : Sigma.PosSemidef)
    (P : ℕ → Policy d n Omega)
    (hP_l1 : ∀ (eta : Measure (Fin n → Vec d)), IsFiniteMeasure eta →
      ∀ (pi : Policy d n Omega) (delta : ℝ), 0 < delta →
        ∃ k : ℕ,
          ∫ x : Fin n → Vec d,
              eucNorm (((P k).1 x).1 - (pi.1 x).1) ∂eta < delta),
    ∀ t : Vec d, t ∈ localBall M → ∀ eps : ℝ, 0 < eps →
      ∃ k : ℕ, ∀ s : Vec d, s ∈ localBall M →
        (∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s)) →
        (∫ x : Fin n → Vec d,
            (supportFunction Omega (localMean n mu s) -
              eucDot (((P k).1 x).1) (localMean n mu s))
            ∂(sampleMeasure n (localMean n mu s) Sigma)) ≤
          (sInf { r : ℝ | ∃ pi : Policy d n Omega,
            r = sSup { y : ℝ | ∃ s' : Vec d, s' ∈ localBall M ∧
              (∀ w : Vec d, Sigma.mulVec w = 0 →
                eucDot w (localMean n mu t) = eucDot w (localMean n mu s')) ∧
              y = ∫ x : Fin n → Vec d,
                (supportFunction Omega (localMean n mu s') -
                  eucDot ((pi.1 x).1) (localMean n mu s'))
                ∂(sampleMeasure n (localMean n mu s') Sigma) } }) + eps := by
  /- @proof-region region.target-node.session.d83c0befca4cb722 begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm
    hSigma_psd P hP_l1
  intro t ht eps heps
  let q : Policy d n Omega → Vec d → ℝ := fun pi s =>
    ∫ x : Fin n → Vec d,
      (supportFunction Omega (localMean n mu s) -
        eucDot ((pi.1 x).1) (localMean n mu s))
      ∂(sampleMeasure n (localMean n mu s) Sigma)
  let Fib : Set (Vec d) := { s : Vec d | s ∈ localBall M ∧
      ∀ w : Vec d, Sigma.mulVec w = 0 →
        eucDot w (localMean n mu t) = eucDot w (localMean n mu s) }
  let Vset : Set ℝ := { r : ℝ | ∃ pi : Policy d n Omega,
      r = sSup { y : ℝ | ∃ s' : Vec d, s' ∈ localBall M ∧
        (∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s')) ∧
        y = q pi s' } }
  change ∃ k : ℕ, ∀ s : Vec d, s ∈ localBall M →
    (∀ w : Vec d, Sigma.mulVec w = 0 →
      eucDot w (localMean n mu t) = eucDot w (localMean n mu s)) →
    q (P k) s ≤ sInf Vset + eps
  have hmat : ((1 / 2 : ℝ) • (Sigma + Sigma.transpose)) = Sigma := by
    rw [hSigma_symm]
    ext j k
    simp
    ring
  let A : Matrix (Fin d) (Fin d) ℝ := hSigma_psd.sqrt
  have hA_meas : Measurable (fun y : Vec d => A.mulVec y) := by
    apply measurable_pi_iff.mpr
    intro r
    simp only [Matrix.mulVec]
    measurability
  have hF_meas : ∀ theta : Vec d, Measurable (fun y : Vec d => theta + A.mulVec y) := by
    intro theta
    exact measurable_const.add hA_meas
  have hgauss_def : ∀ theta : Vec d,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma =
        Measure.map (fun y : Vec d => theta + A.mulVec y)
          (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal)) := by
    intro theta
    unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
    rw [hmat]
    exact dif_pos hSigma_psd
  let gamma : Measure (Vec d) :=
    Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) (1 : NNReal)
  have hgamma_univ : gamma Set.univ = 1 := by
    dsimp [gamma]
    rw [Measure.pi_univ]
    simp
  have hgauss_univ : ∀ theta : Vec d,
      Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma Set.univ = 1 := by
    intro theta
    rw [hgauss_def theta, Measure.map_apply (hF_meas theta) MeasurableSet.univ]
    simp [gamma, hgamma_univ]
  have hgauss_fin : ∀ theta : Vec d,
      IsFiniteMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma) := by
    intro theta
    refine ⟨?_⟩
    rw [hgauss_univ theta]
    exact ENNReal.one_lt_top
  have hsample_univ : ∀ theta : Vec d, (sampleMeasure n theta Sigma) Set.univ = 1 := by
    intro theta
    haveI : IsFiniteMeasure (Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure theta Sigma) := hgauss_fin theta
    unfold sampleMeasure
    rw [Measure.pi_univ]
    simp [hgauss_univ theta]
  have hsample_prob : ∀ theta : Vec d, IsProbabilityMeasure (sampleMeasure n theta Sigma) := by
    intro theta
    exact ⟨hsample_univ theta⟩
  have eucDot_comm : ∀ x y : Vec d, eucDot x y = eucDot y x := by
    intro x y
    unfold eucDot
    exact Finset.sum_congr rfl (fun i _ => mul_comm (x i) (y i))
  have eucDot_nonneg_self : ∀ x : Vec d, 0 ≤ eucDot x x := by
    intro x
    unfold eucDot
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  have eucNorm_nonneg : ∀ x : Vec d, 0 ≤ eucNorm x := fun x => Real.sqrt_nonneg _
  have eucNorm_sq : ∀ x : Vec d, eucNorm x ^ 2 = eucDot x x := by
    intro x
    exact Real.sq_sqrt (eucDot_nonneg_self x)
  have hcs : ∀ x y : Vec d, |eucDot x y| ≤ eucNorm x * eucNorm y := by
    intro x y
    have hsquare : (eucDot x y) ^ 2 ≤ eucDot x x * eucDot y y := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) x y
      have hx : (∑ i : Fin d, x i ^ 2) = eucDot x x := by
        unfold eucDot
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hy : (∑ i : Fin d, y i ^ 2) = eucDot y y := by
        unfold eucDot
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have hxy : (∑ i : Fin d, x i * y i) = eucDot x y := rfl
      rw [hxy, hx, hy] at h
      exact h
    calc
      |eucDot x y| = Real.sqrt ((eucDot x y) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (eucDot x x * eucDot y y) := Real.sqrt_le_sqrt hsquare
      _ = Real.sqrt (eucDot x x) * Real.sqrt (eucDot y y) :=
        Real.sqrt_mul (eucDot_nonneg_self x) (eucDot y y)
      _ = eucNorm x * eucNorm y := rfl
  have eucDot_add_left : ∀ u v z : Vec d,
      eucDot (u + v) z = eucDot u z + eucDot v z := by
    intro u v z
    unfold eucDot
    simp [add_mul, Finset.sum_add_distrib]
  have eucDot_add_right : ∀ z u v : Vec d,
      eucDot z (u + v) = eucDot z u + eucDot z v := by
    intro z u v
    unfold eucDot
    simp [mul_add, Finset.sum_add_distrib]
  have eucDot_sub_left : ∀ u v z : Vec d,
      eucDot (u - v) z = eucDot u z - eucDot v z := by
    intro u v z
    unfold eucDot
    simp [sub_mul, Finset.sum_sub_distrib]
  have eucDot_sub_right : ∀ z u v : Vec d,
      eucDot z (u - v) = eucDot z u - eucDot z v := by
    intro z u v
    unfold eucDot
    simp [mul_sub, Finset.sum_sub_distrib]
  have eucDot_smul_left : ∀ (c : ℝ) (u z : Vec d),
      eucDot (c • u) z = c * eucDot u z := by
    intro c u z
    unfold eucDot
    calc
      (∑ i : Fin d, (c • u) i * z i) = ∑ i : Fin d, c * (u i * z i) := by
        exact Finset.sum_congr rfl (fun i _ => by simp [mul_assoc])
      _ = c * (∑ i : Fin d, u i * z i) := by
        rw [Finset.mul_sum]
  have eucDot_smul_right : ∀ (c : ℝ) (u z : Vec d),
      eucDot z (c • u) = c * eucDot z u := by
    intro c u z
    rw [eucDot_comm z (c • u), eucDot_smul_left, eucDot_comm u z]
  have htri : ∀ x y : Vec d, eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
    intro x y
    have hexpand : eucDot (x + y) (x + y) =
        eucDot x x + 2 * eucDot x y + eucDot y y := by
      calc
        eucDot (x + y) (x + y)
            = eucDot x (x + y) + eucDot y (x + y) := eucDot_add_left x y (x + y)
        _ = (eucDot x x + eucDot x y) + (eucDot y x + eucDot y y) := by
              rw [eucDot_add_right x x y, eucDot_add_right y x y]
        _ = eucDot x x + 2 * eucDot x y + eucDot y y := by
              rw [eucDot_comm y x]; ring
    have hmul : 2 * eucDot x y ≤ 2 * (eucNorm x * eucNorm y) := by
      have h1 : eucDot x y ≤ |eucDot x y| := le_abs_self _
      have h2 := hcs x y
      linarith
    have hsquare : eucDot (x + y) (x + y) ≤ (eucNorm x + eucNorm y) ^ 2 := by
      rw [hexpand]
      have hx2 := eucNorm_sq x
      have hy2 := eucNorm_sq y
      nlinarith [hmul, hx2, hy2, eucNorm_nonneg x, eucNorm_nonneg y]
    calc
      eucNorm (x + y) = Real.sqrt (eucDot (x + y) (x + y)) := rfl
      _ ≤ Real.sqrt ((eucNorm x + eucNorm y) ^ 2) := Real.sqrt_le_sqrt hsquare
      _ = |eucNorm x + eucNorm y| := Real.sqrt_sq_eq_abs _
      _ = eucNorm x + eucNorm y :=
        abs_of_nonneg (add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y))
  have hsmul_norm : ∀ (c : ℝ) (x : Vec d), 0 ≤ c →
      eucNorm (c • x) = c * eucNorm x := by
    intro c x hc
    have hdot : eucDot (c • x) (c • x) = c ^ 2 * eucDot x x := by
      rw [eucDot_smul_left, eucDot_smul_right]
      ring
    calc
      eucNorm (c • x) = Real.sqrt (eucDot (c • x) (c • x)) := rfl
      _ = Real.sqrt (c ^ 2 * eucDot x x) := by rw [hdot]
      _ = Real.sqrt (c ^ 2) * Real.sqrt (eucDot x x) :=
        Real.sqrt_mul (sq_nonneg c) _
      _ = c * eucNorm x := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hc]
        rfl
  have eucNorm_neg : ∀ x : Vec d, eucNorm (-x) = eucNorm x := by
    intro x
    unfold eucNorm eucDot
    apply congrArg Real.sqrt
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.neg_apply]
    ring
  have eucNorm_sub_comm : ∀ x y : Vec d, eucNorm (x - y) = eucNorm (y - x) := by
    intro x y
    rw [← neg_sub x y, eucNorm_neg]
  have hcont_eucNorm : Continuous (fun w : Vec d => eucNorm w) := by
    unfold eucNorm
    apply Real.continuous_sqrt.comp
    unfold eucDot
    continuity
  have hΩ_img_compact : IsCompact (eucNorm '' Omega) :=
    hOmega_compact.image hcont_eucNorm
  obtain ⟨RΩ, hRΩ⟩ := hΩ_img_compact.bddAbove
  have hΩ_norm_bound : ∀ w : Vec d, w ∈ Omega → eucNorm w ≤ RΩ := by
    intro w hw
    exact hRΩ (show eucNorm w ∈ eucNorm '' Omega from ⟨w, hw, rfl⟩)
  have hRΩ_nonneg : 0 ≤ RΩ := by
    have h := hΩ_norm_bound 0 hOmega_zero
    simpa [eucNorm, eucDot] using h
  have hc_nonneg : 0 ≤ (Real.sqrt (n : ℝ))⁻¹ := by
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hBθ_bound : ∀ s : Vec d, s ∈ localBall M →
      eucNorm (localMean n mu s) ≤ eucNorm mu + (Real.sqrt (n : ℝ))⁻¹ * M := by
    intro s hs
    unfold localMean
    calc
      eucNorm (mu + (Real.sqrt (n : ℝ))⁻¹ • s)
          ≤ eucNorm mu + eucNorm ((Real.sqrt (n : ℝ))⁻¹ • s) := htri _ _
      _ = eucNorm mu + (Real.sqrt (n : ℝ))⁻¹ * eucNorm s := by
        rw [hsmul_norm _ _ hc_nonneg]
      _ ≤ eucNorm mu + (Real.sqrt (n : ℝ))⁻¹ * M := by
        have hleM : eucNorm s ≤ M := by simpa [localBall] using hs
        have hmul : (Real.sqrt (n : ℝ))⁻¹ * eucNorm s ≤ (Real.sqrt (n : ℝ))⁻¹ * M :=
          mul_le_mul_of_nonneg_left hleM hc_nonneg
        linarith
  let Bθ : ℝ := eucNorm mu + (Real.sqrt (n : ℝ))⁻¹ * M
  have hBθ_nonneg : 0 ≤ Bθ := by
    dsimp [Bθ]
    exact add_nonneg (eucNorm_nonneg mu) (mul_nonneg hc_nonneg (le_of_lt hM))
  have hpoint_bound : ∀ (z : Vec d) (u : Omega),
      eucDot (u : Vec d) z ≤ RΩ * eucNorm z := by
    intro z u
    have h1 := hcs (u : Vec d) z
    have h2 : eucDot (u : Vec d) z ≤ |eucDot (u : Vec d) z| := le_abs_self _
    have h3 : eucNorm (u : Vec d) ≤ RΩ := hΩ_norm_bound (u : Vec d) u.2
    have h4 : eucNorm (u : Vec d) * eucNorm z ≤ RΩ * eucNorm z :=
      mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg z)
    linarith
  have hSF_range_bdd : ∀ z : Vec d,
      BddAbove (Set.range (fun u : Omega => eucDot (u : Vec d) z)) := by
    intro z
    refine ⟨RΩ * eucNorm z, ?_⟩
    intro y hy
    rcases hy with ⟨u, rfl⟩
    exact hpoint_bound z u
  have hle_SF : ∀ (z w : Vec d), w ∈ Omega → eucDot w z ≤ supportFunction Omega z := by
    intro z w hw
    have hmem : eucDot w z ∈ Set.range (fun u : Omega => eucDot (u : Vec d) z) :=
      ⟨⟨w, hw⟩, rfl⟩
    have h := le_csSup (hSF_range_bdd z) hmem
    simpa [supportFunction] using h
  have hSF_upper : ∀ z : Vec d, supportFunction Omega z ≤ RΩ * eucNorm z := by
    intro z
    have hne : (Set.range (fun u : Omega => eucDot (u : Vec d) z)).Nonempty :=
      ⟨eucDot 0 z, ⟨⟨0, hOmega_zero⟩, rfl⟩⟩
    have h := csSup_le hne (fun y hy => by
      rcases hy with ⟨u, rfl⟩
      exact hpoint_bound z u)
    simpa [supportFunction] using h
  have hSF_diff_le : ∀ z z' : Vec d,
      supportFunction Omega z - supportFunction Omega z' ≤ RΩ * eucNorm (z - z') := by
    intro z z'
    have hne : (Set.range (fun u : Omega => eucDot (u : Vec d) z)).Nonempty :=
      ⟨eucDot 0 z, ⟨⟨0, hOmega_zero⟩, rfl⟩⟩
    have hsup : supportFunction Omega z ≤ supportFunction Omega z' + RΩ * eucNorm (z - z') := by
      have h := csSup_le hne (fun y hy => by
        rcases hy with ⟨u, rfl⟩
        have hdot : eucDot (u : Vec d) z =
            eucDot (u : Vec d) z' + eucDot (u : Vec d) (z - z') := by
          calc
            eucDot (u : Vec d) z = eucDot (u : Vec d) (z' + (z - z')) := by
              congr 1
              ext i
              simp
            _ = eucDot (u : Vec d) z' + eucDot (u : Vec d) (z - z') :=
              eucDot_add_right _ _ _
        have hle1 : eucDot (u : Vec d) z' ≤ supportFunction Omega z' := hle_SF z' (u : Vec d) u.2
        have hpos : eucDot (u : Vec d) (z - z') ≤ RΩ * eucNorm (z - z') := by
          have h2 : eucDot (u : Vec d) (z - z') ≤ |eucDot (u : Vec d) (z - z')| :=
            le_abs_self _
          have h3 : eucNorm (u : Vec d) ≤ RΩ := hΩ_norm_bound (u : Vec d) u.2
          have h4 : eucNorm (u : Vec d) * eucNorm (z - z') ≤ RΩ * eucNorm (z - z') :=
            mul_le_mul_of_nonneg_right h3 (eucNorm_nonneg (z - z'))
          have h5 := hcs (u : Vec d) (z - z')
          linarith
        change eucDot (u : Vec d) z ≤ supportFunction Omega z' + RΩ * eucNorm (z - z')
        linarith [hdot, hle1, hpos])
      simpa [supportFunction] using h
    linarith
  have hSF_lip : ∀ z z' : Vec d,
      |supportFunction Omega z - supportFunction Omega z'| ≤ RΩ * eucNorm (z - z') := by
    intro z z'
    have h1 := hSF_diff_le z z'
    have h2 := hSF_diff_le z' z
    rw [eucNorm_sub_comm z' z] at h2
    rw [abs_le]
    constructor <;> linarith
  classical
  have hmeas_action : ∀ (pi : Policy d n Omega),
      Measurable (fun x : Fin n → Vec d => ((pi.1 x).1 : Vec d)) := by
    intro pi
    exact continuous_subtype_val.measurable.comp pi.2
  have hcont_dot : ∀ theta : Vec d, Continuous (fun z : Vec d => eucDot z theta) := by
    intro theta
    unfold eucDot
    continuity
  have hintegrable_eucDot : ∀ (pi : Policy d n Omega) (theta : Vec d),
      Integrable (fun x : Fin n → Vec d => eucDot ((pi.1 x).1) theta)
        (sampleMeasure n theta Sigma) := by
    intro pi theta
    haveI : IsProbabilityMeasure (sampleMeasure n theta Sigma) := hsample_prob theta
    have hmeas : AEStronglyMeasurable
        (fun x : Fin n → Vec d => eucDot ((pi.1 x).1) theta)
        (sampleMeasure n theta Sigma) := by
      exact (hcont_dot theta).measurable.comp (hmeas_action pi) |>.aestronglyMeasurable
    refine Integrable.of_bound hmeas (RΩ * eucNorm theta) ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hcs ((pi.1 x).1) theta
    have h2 : eucNorm ((pi.1 x).1) ≤ RΩ := hΩ_norm_bound _ (pi.1 x).2
    have h3 : eucNorm ((pi.1 x).1) * eucNorm theta ≤ RΩ * eucNorm theta :=
      mul_le_mul_of_nonneg_right h2 (eucNorm_nonneg theta)
    linarith
  have hint_q : ∀ (pi : Policy d n Omega) (s : Vec d),
      Integrable (fun x : Fin n → Vec d =>
        supportFunction Omega (localMean n mu s) -
          eucDot ((pi.1 x).1) (localMean n mu s))
        (sampleMeasure n (localMean n mu s) Sigma) := by
    intro pi s
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu s) Sigma) :=
      hsample_prob (localMean n mu s)
    exact (integrable_const (supportFunction Omega (localMean n mu s))).sub
      (hintegrable_eucDot pi (localMean n mu s))
  have hq_eq : ∀ (pi : Policy d n Omega) (s : Vec d),
      q pi s = supportFunction Omega (localMean n mu s) -
        ∫ x : Fin n → Vec d, eucDot ((pi.1 x).1) (localMean n mu s)
          ∂(sampleMeasure n (localMean n mu s) Sigma) := by
    intro pi s
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu s) Sigma) :=
      hsample_prob (localMean n mu s)
    have hcd : Integrable (fun _ : Fin n → Vec d => supportFunction Omega (localMean n mu s))
        (sampleMeasure n (localMean n mu s) Sigma) := integrable_const _
    have hed := hintegrable_eucDot pi (localMean n mu s)
    dsimp [q]
    rw [integral_sub hcd hed]
    rw [integral_const]
    simp
  have hq_nonneg : ∀ (pi : Policy d n Omega) (s : Vec d), 0 ≤ q pi s := by
    intro pi s
    exact integral_nonneg (fun x : Fin n → Vec d =>
      sub_nonneg.mpr (hle_SF (localMean n mu s) ((pi.1 x).1) (pi.1 x).2))
  let C : ℝ := 2 * RΩ * Bθ
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) hRΩ_nonneg) hBθ_nonneg
  have hq_le_C : ∀ (pi : Policy d n Omega) (s : Vec d), s ∈ localBall M →
      q pi s ≤ C := by
    intro pi s hs
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu s) Sigma) :=
      hsample_prob (localMean n mu s)
    have hB := hBθ_bound s hs
    have hCbound : ∀ x : Fin n → Vec d,
        supportFunction Omega (localMean n mu s) -
          eucDot ((pi.1 x).1) (localMean n mu s) ≤ C := by
      intro x
      have hSFu := hSF_upper (localMean n mu s)
      have hdot := hcs ((pi.1 x).1) (localMean n mu s)
      have hnorm_action : eucNorm ((pi.1 x).1) ≤ RΩ := hΩ_norm_bound _ (pi.1 x).2
      have habs_dot : |eucDot ((pi.1 x).1) (localMean n mu s)| ≤
          RΩ * eucNorm (localMean n mu s) := by
        have h4 : eucNorm ((pi.1 x).1) * eucNorm (localMean n mu s) ≤
            RΩ * eucNorm (localMean n mu s) :=
          mul_le_mul_of_nonneg_right hnorm_action (eucNorm_nonneg _)
        linarith
      have hdot_lower : -(RΩ * eucNorm (localMean n mu s)) ≤
          eucDot ((pi.1 x).1) (localMean n mu s) := (abs_le.mp habs_dot).1
      have hsum : supportFunction Omega (localMean n mu s) -
          eucDot ((pi.1 x).1) (localMean n mu s) ≤
          2 * RΩ * eucNorm (localMean n mu s) := by
        linarith [hSFu, hdot_lower]
      have hBmul : RΩ * eucNorm (localMean n mu s) ≤ RΩ * Bθ :=
        mul_le_mul_of_nonneg_left hB hRΩ_nonneg
      dsimp [C]
      nlinarith [hsum, hBmul]
    have hmono := integral_mono (hint_q pi s) (integrable_const C)
      (fun x => hCbound x)
    have hconst : ∫ _ : Fin n → Vec d, C
        ∂(sampleMeasure n (localMean n mu s) Sigma) = C := by
      rw [integral_const]
      simp
    simpa [q, hconst] using hmono
  have hnet := fiber_equicontinuity_finite_net_1b29a645 d Omega hOmega_compact
    hOmega_convex hOmega_zero mu n hn M hM Sigma hSigma_symm hSigma_psd t ht
    (eps / 3) (by positivity)
  rcases hnet with ⟨S, hSfin, hSsub0, hSnet0⟩
  have hSsub : S ⊆ Fib := by
    intro s hs
    have h := hSsub0 hs
    simpa [Fib] using h
  have hSnet : ∀ s ∈ Fib, ∃ s' ∈ S, ∀ pi : Policy d n Omega,
      |q pi s - q pi s'| ≤ eps / 3 := by
    intro s hs
    have h := hSnet0 s (by simpa [Fib] using hs)
    simpa [q] using h
  have htFib : t ∈ Fib := ⟨ht, fun w hw => rfl⟩
  let Y : Policy d n Omega → Set ℝ := fun pi =>
    { y : ℝ | ∃ s' : Vec d, s' ∈ localBall M ∧
        (∀ w : Vec d, Sigma.mulVec w = 0 →
          eucDot w (localMean n mu t) = eucDot w (localMean n mu s')) ∧
        y = q pi s' }
  have hY_bdd : ∀ pi, BddAbove (Y pi) := by
    intro pi
    refine ⟨C, ?_⟩
    intro y hy
    rcases hy with ⟨s', hs', hsame, rfl⟩
    exact hq_le_C pi s' hs'
  have hY_le_sSup : ∀ (pi : Policy d n Omega) (s' : Vec d), s' ∈ Fib →
      q pi s' ≤ sSup (Y pi) := by
    intro pi s' hs'
    exact le_csSup (hY_bdd pi) (show q pi s' ∈ Y pi from ⟨s', hs'.1, hs'.2, rfl⟩)
  let pi0 : Policy d n Omega :=
    ⟨fun _ : Fin n → Vec d => ⟨(0 : Vec d), hOmega_zero⟩, measurable_const⟩
  have hVset_nonempty : Vset.Nonempty := by
    refine ⟨sSup (Y pi0), ?_⟩
    refine ⟨pi0, ?_⟩
    rfl
  have hVset_bddBelow : BddBelow Vset := by
    refine ⟨0, ?_⟩
    intro r hr
    rcases hr with ⟨pi, rfl⟩
    change 0 ≤ sSup (Y pi)
    have hle := hY_le_sSup pi t htFib
    have hnn := hq_nonneg pi t
    linarith
  have hVlt : sInf Vset < sInf Vset + eps / 3 := by
    have hpos3 : 0 < eps / 3 := by positivity
    linarith
  obtain ⟨r, hrV, hrlt⟩ := (csInf_lt_iff hVset_bddBelow hVset_nonempty).mp hVlt
  have hrV' : ∃ pi : Policy d n Omega, r = sSup (Y pi) := by
    simpa [Vset, Y] using hrV
  obtain ⟨pi_t, hpi_t_r⟩ := hrV'
  have hpi_t_approx : ∀ s' ∈ Fib, q pi_t s' ≤ sInf Vset + eps / 3 := by
    intro s' hs'
    have hle := hY_le_sSup pi_t s' hs'
    have hqr : q pi_t s' ≤ r := by
      rw [hpi_t_r]
      exact hle
    linarith
  have hmeas_norm_diff : ∀ (pi1 pi2 : Policy d n Omega),
      Measurable (fun x : Fin n → Vec d =>
        eucNorm (((pi1.1 x).1) - ((pi2.1 x).1))) := by
    intro pi1 pi2
    exact hcont_eucNorm.measurable.comp ((hmeas_action pi1).sub (hmeas_action pi2))
  have hnorm_action_diff_le : ∀ (pi1 pi2 : Policy d n Omega) (x : Fin n → Vec d),
      eucNorm (((pi1.1 x).1) - ((pi2.1 x).1)) ≤ 2 * RΩ := by
    intro pi1 pi2 x
    have hsub : ((pi1.1 x).1) - ((pi2.1 x).1) =
        ((pi1.1 x).1) + (-((pi2.1 x).1)) := by abel
    rw [hsub]
    have h1 : eucNorm ((pi1.1 x).1) ≤ RΩ := hΩ_norm_bound _ (pi1.1 x).2
    have h2 : eucNorm ((pi2.1 x).1) ≤ RΩ := hΩ_norm_bound _ (pi2.1 x).2
    calc
      eucNorm (((pi1.1 x).1) + (-((pi2.1 x).1)))
          ≤ eucNorm ((pi1.1 x).1) + eucNorm (-((pi2.1 x).1)) := htri _ _
      _ = eucNorm ((pi1.1 x).1) + eucNorm ((pi2.1 x).1) := by rw [eucNorm_neg]
      _ ≤ RΩ + RΩ := add_le_add h1 h2
      _ = 2 * RΩ := by ring
  have hint_action_diff : ∀ (pi1 pi2 : Policy d n Omega) (s : Vec d),
      Integrable (fun x : Fin n → Vec d =>
        eucNorm (((pi1.1 x).1) - ((pi2.1 x).1)))
        (sampleMeasure n (localMean n mu s) Sigma) := by
    intro pi1 pi2 s
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu s) Sigma) :=
      hsample_prob (localMean n mu s)
    have hmeas : AEStronglyMeasurable
        (fun x : Fin n → Vec d => eucNorm (((pi1.1 x).1) - ((pi2.1 x).1)))
        (sampleMeasure n (localMean n mu s) Sigma) :=
      (hmeas_norm_diff pi1 pi2).aestronglyMeasurable
    refine Integrable.of_bound hmeas (2 * RΩ) ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (eucNorm_nonneg _)]
    exact hnorm_action_diff_le pi1 pi2 x
  have hintegrable_dot_diff : ∀ (pi1 pi2 : Policy d n Omega) (s : Vec d),
      Integrable (fun x : Fin n → Vec d =>
        eucDot (((pi1.1 x).1) - ((pi2.1 x).1)) (localMean n mu s))
        (sampleMeasure n (localMean n mu s) Sigma) := by
    intro pi1 pi2 s
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu s) Sigma) :=
      hsample_prob (localMean n mu s)
    have hmeas : AEStronglyMeasurable
        (fun x : Fin n → Vec d =>
          eucDot (((pi1.1 x).1) - ((pi2.1 x).1)) (localMean n mu s))
        (sampleMeasure n (localMean n mu s) Sigma) := by
      have hdiffmeas : Measurable (fun x : Fin n → Vec d =>
          ((pi1.1 x).1) - ((pi2.1 x).1)) :=
        (hmeas_action pi1).sub (hmeas_action pi2)
      exact (hcont_dot (localMean n mu s)).measurable.comp hdiffmeas |>.aestronglyMeasurable
    refine Integrable.of_bound hmeas (2 * RΩ * eucNorm (localMean n mu s)) ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    rw [Real.norm_eq_abs]
    have h1 := hcs (((pi1.1 x).1) - ((pi2.1 x).1)) (localMean n mu s)
    have h2 : eucNorm (((pi1.1 x).1) - ((pi2.1 x).1)) ≤ 2 * RΩ :=
      hnorm_action_diff_le pi1 pi2 x
    have h3 : eucNorm (((pi1.1 x).1) - ((pi2.1 x).1)) * eucNorm (localMean n mu s) ≤
        (2 * RΩ) * eucNorm (localMean n mu s) :=
      mul_le_mul_of_nonneg_right h2 (eucNorm_nonneg _)
    linarith
  have hq_diff_abs : ∀ (pi1 pi2 : Policy d n Omega) (s : Vec d),
      |q pi1 s - q pi2 s| ≤
        eucNorm (localMean n mu s) *
          ∫ x : Fin n → Vec d,
            eucNorm (((pi1.1 x).1) - ((pi2.1 x).1))
            ∂(sampleMeasure n (localMean n mu s) Sigma) := by
    intro pi1 pi2 s
    haveI : IsProbabilityMeasure (sampleMeasure n (localMean n mu s) Sigma) :=
      hsample_prob (localMean n mu s)
    have hint1 := hintegrable_eucDot pi1 (localMean n mu s)
    have hint2 := hintegrable_eucDot pi2 (localMean n mu s)
    have hdiff : q pi1 s - q pi2 s =
        ∫ x : Fin n → Vec d,
          eucDot (((pi2.1 x).1) - ((pi1.1 x).1)) (localMean n mu s)
          ∂(sampleMeasure n (localMean n mu s) Sigma) := by
      rw [hq_eq pi1 s, hq_eq pi2 s]
      calc
        (supportFunction Omega (localMean n mu s) -
            (∫ x : Fin n → Vec d, eucDot ((pi1.1 x).1) (localMean n mu s)
              ∂(sampleMeasure n (localMean n mu s) Sigma))) -
          (supportFunction Omega (localMean n mu s) -
            (∫ x : Fin n → Vec d, eucDot ((pi2.1 x).1) (localMean n mu s)
              ∂(sampleMeasure n (localMean n mu s) Sigma)))
            = (∫ x : Fin n → Vec d, eucDot ((pi2.1 x).1) (localMean n mu s)
                ∂(sampleMeasure n (localMean n mu s) Sigma)) -
              (∫ x : Fin n → Vec d, eucDot ((pi1.1 x).1) (localMean n mu s)
                ∂(sampleMeasure n (localMean n mu s) Sigma)) := by ring
        _ = (∫ x : Fin n → Vec d,
              (eucDot ((pi2.1 x).1) (localMean n mu s) -
                eucDot ((pi1.1 x).1) (localMean n mu s))
              ∂(sampleMeasure n (localMean n mu s) Sigma)) := by
              rw [integral_sub hint2 hint1]
        _ = ∫ x : Fin n → Vec d,
              eucDot (((pi2.1 x).1) - ((pi1.1 x).1)) (localMean n mu s)
              ∂(sampleMeasure n (localMean n mu s) Sigma) := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall (fun x => by
                dsimp only
                rw [eucDot_sub_left])
    rw [hdiff]
    calc
      |∫ x : Fin n → Vec d,
          eucDot (((pi2.1 x).1) - ((pi1.1 x).1)) (localMean n mu s)
          ∂(sampleMeasure n (localMean n mu s) Sigma)|
          ≤ ∫ x : Fin n → Vec d,
              |eucDot (((pi2.1 x).1) - ((pi1.1 x).1)) (localMean n mu s)|
              ∂(sampleMeasure n (localMean n mu s) Sigma) :=
            abs_integral_le_integral_abs
      _ ≤ ∫ x : Fin n → Vec d,
            eucNorm (localMean n mu s) *
              eucNorm (((pi1.1 x).1) - ((pi2.1 x).1))
            ∂(sampleMeasure n (localMean n mu s) Sigma) := by
            apply integral_mono
            · exact (hintegrable_dot_diff pi2 pi1 s).abs
            · exact (hint_action_diff pi1 pi2 s).const_mul (eucNorm (localMean n mu s))
            · intro x
              calc
                |eucDot (((pi2.1 x).1) - ((pi1.1 x).1)) (localMean n mu s)|
                    ≤ eucNorm (((pi2.1 x).1) - ((pi1.1 x).1)) * eucNorm (localMean n mu s) :=
                      hcs _ _
                _ = eucNorm (localMean n mu s) *
                      eucNorm (((pi2.1 x).1) - ((pi1.1 x).1)) := mul_comm _ _
                _ = eucNorm (localMean n mu s) *
                      eucNorm (((pi1.1 x).1) - ((pi2.1 x).1)) := by
                      rw [eucNorm_sub_comm ((pi2.1 x).1) ((pi1.1 x).1)]
      _ = eucNorm (localMean n mu s) *
            ∫ x : Fin n → Vec d,
              eucNorm (((pi1.1 x).1) - ((pi2.1 x).1))
              ∂(sampleMeasure n (localMean n mu s) Sigma) := by
            rw [integral_const_mul]
  let T : Finset (Vec d) := hSfin.toFinset
  have hT_mem : ∀ s : Vec d, s ∈ T ↔ s ∈ S := by
    intro s
    dsimp [T]
    exact hSfin.mem_toFinset
  let etaStar : Measure (Fin n → Vec d) :=
    ∑ s' ∈ T, sampleMeasure n (localMean n mu s') Sigma
  have hEta_fin : IsFiniteMeasure etaStar := by
    refine ⟨?_⟩
    simpa [etaStar, hsample_univ] using
      (show (∑ s' ∈ T, sampleMeasure n (localMean n mu s') Sigma) Set.univ < ⊤ from by
        simp [hsample_univ])
  let delta : ℝ := eps / (3 * (Bθ + 1))
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    have hB1 : 0 < Bθ + 1 := by linarith [hBθ_nonneg]
    positivity
  obtain ⟨k, hk⟩ := hP_l1 etaStar hEta_fin pi_t delta hdelta_pos
  have hpoint_int_bound : ∀ s' : Vec d, s' ∈ T →
      ∫ x : Fin n → Vec d,
        eucNorm (((P k).1 x).1 - (pi_t.1 x).1)
        ∂(sampleMeasure n (localMean n mu s') Sigma) < delta := by
    intro s' hs'T
    let f : (Fin n → Vec d) → ℝ := fun x =>
      eucNorm (((P k).1 x).1 - (pi_t.1 x).1)
    have hf_int : ∀ s'' : Vec d, Integrable f
        (sampleMeasure n (localMean n mu s'') Sigma) := by
      intro s''
      exact hint_action_diff (P k) pi_t s''
    have hsum := integral_finset_sum_measure
      (f := f)
      (μ := fun s'' : Vec d => sampleMeasure n (localMean n mu s'') Sigma)
      (s := T) (fun s'' hs'' => hf_int s'')
    have hnonneg : ∀ s'' ∈ T,
        0 ≤ ∫ x : Fin n → Vec d, f x
          ∂(sampleMeasure n (localMean n mu s'') Sigma) := by
      intro s'' hs''
      exact integral_nonneg (fun x => eucNorm_nonneg _)
    have hle_sum : ∫ x : Fin n → Vec d, f x
          ∂(sampleMeasure n (localMean n mu s') Sigma)
        ≤ ∑ s'' ∈ T, ∫ x : Fin n → Vec d, f x
            ∂(sampleMeasure n (localMean n mu s'') Sigma) :=
      Finset.single_le_sum hnonneg hs'T
    have hsum_eta : ∫ x : Fin n → Vec d, f x ∂etaStar =
        ∑ s'' ∈ T, ∫ x : Fin n → Vec d, f x
          ∂(sampleMeasure n (localMean n mu s'') Sigma) := by
      simpa [etaStar] using hsum
    have hlt : ∫ x : Fin n → Vec d, f x ∂etaStar < delta := hk
    change ∫ x : Fin n → Vec d, f x
        ∂(sampleMeasure n (localMean n mu s') Sigma) < delta
    linarith
  have hnet_point_bound : ∀ s' : Vec d, s' ∈ S →
      q (P k) s' ≤ q pi_t s' + eps / 3 := by
    intro s' hs'S
    have hs'Fib : s' ∈ Fib := hSsub hs'S
    have hs'ball : s' ∈ localBall M := hs'Fib.1
    have hs'T : s' ∈ T := (hT_mem s').mpr hs'S
    let J : ℝ := ∫ x : Fin n → Vec d,
      eucNorm (((P k).1 x).1 - (pi_t.1 x).1)
      ∂(sampleMeasure n (localMean n mu s') Sigma)
    have hJ_nonneg : 0 ≤ J := integral_nonneg (fun x => eucNorm_nonneg _)
    have hJ_lt : J < delta := hpoint_int_bound s' hs'T
    have hdiff_le : |q (P k) s' - q pi_t s'| ≤
        eucNorm (localMean n mu s') * J := by
      simpa [J] using hq_diff_abs (P k) pi_t s'
    have hB_le : eucNorm (localMean n mu s') ≤ Bθ := by
      have h := hBθ_bound s' hs'ball
      simpa [Bθ] using h
    have hprod_le : eucNorm (localMean n mu s') * J ≤ Bθ * J :=
      mul_le_mul_of_nonneg_right hB_le hJ_nonneg
    have hB_delta_lt : Bθ * delta < eps / 3 := by
      have hdenpos : 0 < Bθ + 1 := by linarith [hBθ_nonneg]
      have heps3 : 0 < eps / 3 := by positivity
      have hfrac_lt : Bθ / (Bθ + 1) < 1 := by
        rw [div_lt_one hdenpos]
        linarith
      have hfrac_eq : Bθ * delta = (Bθ / (Bθ + 1)) * (eps / 3) := by
        dsimp [delta]
        field_simp [hdenpos.ne']
      calc
        Bθ * delta = (Bθ / (Bθ + 1)) * (eps / 3) := hfrac_eq
        _ < 1 * (eps / 3) := mul_lt_mul_of_pos_right hfrac_lt heps3
        _ = eps / 3 := one_mul _
    have hBJ_lt : Bθ * J < eps / 3 := by
      have hle : Bθ * J ≤ Bθ * delta :=
        mul_le_mul_of_nonneg_left (le_of_lt hJ_lt) hBθ_nonneg
      linarith
    have hprod_lt : eucNorm (localMean n mu s') * J < eps / 3 :=
      lt_of_le_of_lt hprod_le hBJ_lt
    have habs_lt : |q (P k) s' - q pi_t s'| < eps / 3 :=
      lt_of_le_of_lt hdiff_le hprod_lt
    have hsub_le : q (P k) s' - q pi_t s' ≤ eps / 3 := by
      have h1 : q (P k) s' - q pi_t s' ≤ |q (P k) s' - q pi_t s'| := le_abs_self _
      linarith
    linarith
  refine ⟨k, ?_⟩
  intro s hs hsame
  have hsFib : s ∈ Fib := ⟨hs, hsame⟩
  rcases hSnet s hsFib with ⟨s', hs'S, hnet_s⟩
  have hdiff_s := hnet_s (P k)
  have hqk_s' : q (P k) s' ≤ q pi_t s' + eps / 3 := hnet_point_bound s' hs'S
  have hpi_t_s' : q pi_t s' ≤ sInf Vset + eps / 3 :=
    hpi_t_approx s' (hSsub hs'S)
  have h1 : q (P k) s - q (P k) s' ≤ eps / 3 := by
    have h2 : q (P k) s - q (P k) s' ≤ |q (P k) s - q (P k) s'| := le_abs_self _
    linarith
  linarith
  /- @proof-region region.target-node.session.d83c0befca4cb722 end -/

end Statlib.Imported

