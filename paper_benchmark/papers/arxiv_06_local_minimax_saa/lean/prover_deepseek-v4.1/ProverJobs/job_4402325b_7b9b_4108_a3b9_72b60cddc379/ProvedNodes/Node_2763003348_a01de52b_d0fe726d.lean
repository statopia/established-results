import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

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
theorem support_hessian_local_regularity_a01de52b : ∀ (d : ℕ) (Omega : Set (Vec d))
    (hOmega_compact : IsCompact Omega)
    (hOmega_convex : Convex ℝ Omega)
    (hOmega_zero : (0 : Vec d) ∈ Omega)
    (mu : Vec d)
    (hf : ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) mu),
    ∃ r : ℝ, 0 < r ∧ ∃ C_r : ℝ, 0 ≤ C_r ∧ ∃ U : Set (Vec d),
      IsOpen U ∧
      (∀ z : Vec d, eucNorm (z - mu) ≤ r → z ∈ U) ∧
      ContDiffOn ℝ (2 : WithTop ℕ∞) (supportFunction Omega) U ∧
      (∀ z : Vec d, eucNorm (z - mu) ≤ r →
        ∀ v : Vec d, eucNorm ((hessian Omega z).mulVec v) ≤ C_r * eucNorm v) ∧
      (hessian Omega mu).transpose = hessian Omega mu ∧
      (hessian Omega mu).PosSemidef := by
  /- @proof-region region.target-node.session.81c089745249e22b begin -/
  intro d Omega hOmega_compact hOmega_convex hOmega_zero mu hf
  obtain ⟨U, hU_nhds, hU_cont⟩ := hf.contDiffOn (m := (2 : WithTop ℕ∞)) le_rfl (by simp)
  rcases mem_nhds_iff.mp hU_nhds with ⟨W, hW_sub, hW_open, hμW⟩
  have hW_cont : ContDiffOn ℝ (2 : WithTop ℕ∞) (supportFunction Omega) W :=
    hU_cont.mono hW_sub
  have hcoord_le : ∀ (x : Vec d) (i : Fin d), |x i| ≤ eucNorm x := by
    intro x i
    have hle : (x i) ^ 2 ≤ eucDot x x := by
      dsimp [eucDot]
      simpa [pow_two] using
        Finset.single_le_sum (f := fun j : Fin d => x j * x j)
          (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    calc
      |x i| = Real.sqrt ((x i) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (eucDot x x) := Real.sqrt_le_sqrt hle
      _ = eucNorm x := rfl
  have hballW : ∃ r : ℝ, 0 < r ∧ ∀ z : Vec d, eucNorm (z - mu) ≤ r → z ∈ W := by
    obtain ⟨δ, hδpos, hδball⟩ := Metric.mem_nhds_iff.mp (hW_open.mem_nhds hμW)
    refine ⟨δ / 2, half_pos hδpos, ?_⟩
    intro z hz
    apply hδball
    rw [Metric.mem_ball]
    have hdist : dist z mu ≤ eucNorm (z - mu) := by
      rw [dist_pi_le_iff]
      · intro i
        have hcoord := hcoord_le (z - mu) i
        rw [Real.dist_eq]
        simpa [Pi.sub_apply] using hcoord
      · exact Real.sqrt_nonneg _
    exact lt_of_le_of_lt (le_trans hdist hz) (half_lt_self hδpos)
  obtain ⟨r, hrpos, hrball⟩ := hballW
  let B : Set (Vec d) := {z : Vec d | eucNorm (z - mu) ≤ r}
  have hBW : B ⊆ W := by
    intro z hz
    exact hrball z hz
  have heuc_cont : Continuous (fun x : Vec d => eucNorm x) := by
    unfold eucNorm eucDot
    continuity
  have hdist_mu : ∀ z : Vec d, dist z mu ≤ eucNorm (z - mu) := by
    intro z
    rw [dist_pi_le_iff]
    · intro i
      have hcoord := hcoord_le (z - mu) i
      rw [Real.dist_eq]
      simpa [Pi.sub_apply] using hcoord
    · exact Real.sqrt_nonneg _
  have hB_closed : IsClosed B := by
    have hcont : Continuous (fun z : Vec d => eucNorm (z - mu)) :=
      heuc_cont.comp (continuous_id.sub continuous_const)
    simpa [B] using (isClosed_Iic.preimage hcont)
  have hB_sub_ball : B ⊆ Metric.closedBall mu r := by
    intro z hz
    rw [Metric.mem_closedBall]
    exact le_trans (hdist_mu z) hz
  have hB_compact : IsCompact B :=
    (ProperSpace.isCompact_closedBall mu r).of_isClosed_subset hB_closed hB_sub_ball
  let F : Vec d → (Vec d →L[ℝ] (Vec d →L[ℝ] ℝ)) :=
    fun z => fderiv ℝ (fderiv ℝ (supportFunction Omega)) z
  have hD1_cont : ContDiffOn ℝ (1 : WithTop ℕ∞) (fderiv ℝ (supportFunction Omega)) W :=
    hW_cont.fderiv_of_isOpen hW_open (by norm_num)
  have hD2_cont : ContDiffOn ℝ (0 : WithTop ℕ∞) F W :=
    hD1_cont.fderiv_of_isOpen hW_open (by norm_num)
  have hF_contB : ContinuousOn F B := hD2_cont.continuousOn.mono hBW
  have hC0exists : ∃ C0 : ℝ, ∀ z ∈ B, ‖F z‖ ≤ C0 :=
    hB_compact.exists_bound_of_continuousOn (f := F) hF_contB
  have hbasis_exp : ∀ x : Vec d, x = ∑ i : Fin d, x i • standardBasis i := by
    intro x
    ext j
    simp [standardBasis]
  have hnorm_le_euc : ∀ x : Vec d, ‖x‖ ≤ eucNorm x := by
    intro x
    rw [← dist_zero_right]
    rw [dist_pi_le_iff]
    · intro i
      have hcoord := hcoord_le x i
      rw [Real.dist_eq]
      simpa using hcoord
    · exact Real.sqrt_nonneg _
  have hbasis_norm_le : ∀ i : Fin d, ‖standardBasis i‖ ≤ 1 := by
    intro i
    rw [← dist_zero_right]
    rw [dist_pi_le_iff]
    · intro j
      rw [Real.dist_eq]
      simp only [Pi.zero_apply, sub_zero]
      dsimp [standardBasis]
      split_ifs <;> norm_num
    · norm_num
  have heuc_le_sqrt_mul : ∀ (y : Vec d) (A : ℝ), 0 ≤ A →
      (∀ i : Fin d, |y i| ≤ A) → eucNorm y ≤ Real.sqrt (d : ℝ) * A := by
    intro y A hA hy
    have hsum_le : eucDot y y ≤ (d : ℝ) * A ^ 2 := by
      dsimp [eucDot]
      calc
        ∑ i : Fin d, y i * y i = ∑ i : Fin d, (y i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
        _ ≤ ∑ _i : Fin d, A ^ 2 := by
          refine Finset.sum_le_sum ?_
          intro i _
          have h := abs_le.mp (hy i)
          nlinarith
        _ = (d : ℝ) * A ^ 2 := by simp
    calc
      eucNorm y = Real.sqrt (eucDot y y) := rfl
      _ ≤ Real.sqrt ((d : ℝ) * A ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (d : ℝ) * A := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq_eq_abs, abs_of_nonneg hA]
  obtain ⟨C0raw, hC0raw⟩ := hC0exists
  let C0 : ℝ := max C0raw 0
  have hC0pos : 0 ≤ C0 := le_max_right _ _
  have hF_bound : ∀ z ∈ B, ‖F z‖ ≤ C0 := by
    intro z hz
    exact le_trans (hC0raw z hz) (le_max_left _ _)
  let C_r : ℝ := Real.sqrt (d : ℝ) * C0
  have hCr_nonneg : 0 ≤ C_r := mul_nonneg (Real.sqrt_nonneg _) hC0pos
  have hmulVec_row : ∀ (z v : Vec d) (k : Fin d),
      (hessian Omega z).mulVec v k = (F z (standardBasis k)) v := by
    intro z v k
    calc
      (hessian Omega z).mulVec v k =
          ∑ j : Fin d, hessian Omega z k j * v j := by
        rw [Matrix.mulVec, dotProduct]
      _ = ∑ j : Fin d, (F z (standardBasis k)) (standardBasis j) * v j := rfl
      _ = (F z (standardBasis k)) (∑ j : Fin d, v j • standardBasis j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [map_smul]
        exact mul_comm _ _
      _ = (F z (standardBasis k)) v := by rw [← hbasis_exp v]
  have hcoord_mulVec : ∀ (z : Vec d), z ∈ B → ∀ (v : Vec d) (k : Fin d),
      |(hessian Omega z).mulVec v k| ≤ C0 * eucNorm v := by
    intro z hz v k
    rw [hmulVec_row z v k]
    have h1 : ‖(F z (standardBasis k)) v‖ ≤
        ‖F z (standardBasis k)‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm (F z (standardBasis k)) v
    have h2 : ‖F z (standardBasis k)‖ ≤ ‖F z‖ * ‖standardBasis k‖ :=
      ContinuousLinearMap.le_opNorm (F z) (standardBasis k)
    have h3 : ‖F z (standardBasis k)‖ ≤ C0 := by
      calc
        ‖F z (standardBasis k)‖ ≤ ‖F z‖ * ‖standardBasis k‖ := h2
        _ ≤ C0 * 1 := mul_le_mul (hF_bound z hz) (hbasis_norm_le k)
          (norm_nonneg _) hC0pos
        _ = C0 := mul_one C0
    have h4 : ‖(F z (standardBasis k)) v‖ ≤ C0 * eucNorm v := by
      calc
        ‖(F z (standardBasis k)) v‖ ≤ ‖F z (standardBasis k)‖ * ‖v‖ := h1
        _ ≤ C0 * eucNorm v := mul_le_mul h3 (hnorm_le_euc v)
          (norm_nonneg v) hC0pos
    simpa [Real.norm_eq_abs] using h4
  have hbound : ∀ z : Vec d, z ∈ B → ∀ v : Vec d,
      eucNorm ((hessian Omega z).mulVec v) ≤ C_r * eucNorm v := by
    intro z hz v
    have hA : 0 ≤ C0 * eucNorm v := mul_nonneg hC0pos (Real.sqrt_nonneg _)
    have h := heuc_le_sqrt_mul ((hessian Omega z).mulVec v) (C0 * eucNorm v) hA
      (hcoord_mulVec z hz v)
    calc
      eucNorm ((hessian Omega z).mulVec v) ≤ Real.sqrt (d : ℝ) * (C0 * eucNorm v) := h
      _ = C_r * eucNorm v := by
        dsimp [C_r]
        ring
  have hW_nhds : W ∈ nhds mu := hW_open.mem_nhds hμW
  have hf_event : ∀ᶠ y in nhds mu,
      HasFDerivAt (supportFunction Omega)
        (fderiv ℝ (supportFunction Omega) y) y := by
    refine eventually_of_mem hW_nhds ?_
    intro y hy
    have hy_cont : ContDiffAt ℝ (2 : WithTop ℕ∞) (supportFunction Omega) y :=
      hW_cont.contDiffAt (hW_open.mem_nhds hy)
    exact (hy_cont.differentiableAt (by norm_num)).hasFDerivAt
  have hD1_at_mu : ContDiffAt ℝ (1 : WithTop ℕ∞)
      (fderiv ℝ (supportFunction Omega)) mu :=
    hD1_cont.contDiffAt hW_nhds
  have hF_deriv : HasFDerivAt (fderiv ℝ (supportFunction Omega)) (F mu) mu :=
    (hD1_at_mu.differentiableAt (by norm_num)).hasFDerivAt
  have hsymm_vw : ∀ v w : Vec d, (F mu) v w = (F mu) w v := by
    intro v w
    exact second_derivative_symmetric_of_eventually hf_event hF_deriv v w
  have hhess_symm : (hessian Omega mu).transpose = hessian Omega mu := by
    ext i j
    rw [Matrix.transpose_apply]
    dsimp [hessian]
    exact hsymm_vw (standardBasis j) (standardBasis i)
  haveI : Nonempty Omega := ⟨⟨0, hOmega_zero⟩⟩
  obtain ⟨M0, hM0⟩ :=
    hOmega_compact.exists_bound_of_continuousOn (f := fun w : Vec d => eucNorm w)
      heuc_cont.continuousOn
  let M : ℝ := max M0 0
  have hMeuc : ∀ w ∈ Omega, eucNorm w ≤ M := by
    intro w hw
    have hn := hM0 w hw
    have hnn : 0 ≤ eucNorm w := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hn
    exact le_trans hn (le_max_left _ _)
  have hbdd : ∀ x : Vec d,
      BddAbove (Set.range (fun w : Omega => eucDot (w : Vec d) x)) := by
    intro x
    refine ⟨M * ∑ i : Fin d, |x i|, ?_⟩
    rintro y ⟨w, rfl⟩
    calc
      eucDot (w : Vec d) x = ∑ i : Fin d, (w : Vec d) i * x i := rfl
      _ ≤ ∑ i : Fin d, |(w : Vec d) i * x i| := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact le_abs_self _
      _ = ∑ i : Fin d, |(w : Vec d) i| * |x i| := by simp [abs_mul]
      _ ≤ ∑ i : Fin d, M * |x i| := by
        refine Finset.sum_le_sum ?_
        intro i _
        have hwi : |(w : Vec d) i| ≤ M :=
          le_trans (hcoord_le (w : Vec d) i) (hMeuc (w : Vec d) w.2)
        exact mul_le_mul_of_nonneg_right hwi (abs_nonneg (x i))
      _ = M * ∑ i : Fin d, |x i| := by rw [Finset.mul_sum]
  have hsupp_convex : ConvexOn ℝ Set.univ (supportFunction Omega) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    dsimp [supportFunction]
    apply ciSup_le
    intro w
    have hlin : eucDot (w : Vec d) (a • x + b • y) =
        a * eucDot (w : Vec d) x + b * eucDot (w : Vec d) y := by
      dsimp [eucDot]
      have hpiece : ∀ i : Fin d, (w : Vec d) i * (a * x i + b * y i) =
          a * ((w : Vec d) i * x i) + b * ((w : Vec d) i * y i) := by
        intro i
        ring
      simp_rw [hpiece]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      eucDot (w : Vec d) (a • x + b • y)
          = a * eucDot (w : Vec d) x + b * eucDot (w : Vec d) y := hlin
      _ ≤ a * supportFunction Omega x + b * supportFunction Omega y := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left
            (le_ciSup (hbdd x) w) ha
        · exact mul_le_mul_of_nonneg_left
            (le_ciSup (hbdd y) w) hb
  have hquad_F : ∀ v : Vec d, 0 ≤ (F mu) v v := by
    intro v
    let line : ℝ → Vec d := fun t => mu + t • v
    let g : ℝ → ℝ := fun t => supportFunction Omega (line t)
    have hline_hasDeriv : ∀ t : ℝ, HasDerivAt line v t := by
      intro t
      have h0 : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa using (hasDerivAt_id t).smul_const v
      simpa [line] using h0.const_add mu
    have hg_convex_univ : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, ?_⟩
      intro s _ t _ a b ha hb hab
      have hpt : line (a * s + b * t) = a • line s + b • line t := by
        dsimp [line]
        calc
          mu + (a * s + b * t) • v =
              (a + b) • mu + ((a * s) • v + (b * t) • v) := by
            rw [hab, one_smul, add_smul]
          _ = (a • mu + a • (s • v)) + (b • mu + b • (t • v)) := by
            rw [add_smul, smul_smul, smul_smul]
            abel
          _ = a • (mu + s • v) + b • (mu + t • v) := by
            rw [smul_add, smul_add]
      dsimp [g]
      rw [hpt]
      simpa [smul_eq_mul] using
        hsupp_convex.2 (Set.mem_univ (line s)) (Set.mem_univ (line t)) ha hb hab
    have hg_hasDerivAt : ∀ t : ℝ, line t ∈ W →
        HasDerivAt g ((fderiv ℝ (supportFunction Omega) (line t)) v) t := by
      intro t ht
      have hf_line : HasFDerivAt (supportFunction Omega)
          (fderiv ℝ (supportFunction Omega) (line t)) (line t) := by
        have hct := hW_cont.contDiffAt (hW_open.mem_nhds ht)
        exact (hct.differentiableAt (by norm_num)).hasFDerivAt
      have hcomp := hf_line.comp_hasDerivAt t (hline_hasDeriv t)
      simpa [g] using hcomp
    have hline_cont : Continuous line := by
      dsimp [line]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hline_zero : line 0 = mu := by
      dsimp [line]
      simp
    have hpre_nhds : line ⁻¹' W ∈ nhds (0 : ℝ) :=
      hline_cont.continuousAt.preimage_mem_nhds (by rw [hline_zero]; exact hW_nhds)
    obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre_nhds
    let S : Set ℝ := Metric.ball 0 ε
    have hS_nhds : S ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hεpos
    have hline_W : ∀ t ∈ S, line t ∈ W := by
      intro t ht
      exact hεsub ht
    have hg_convex_S : ConvexOn ℝ S g := by
      refine ⟨convex_ball 0 ε, ?_⟩
      intro s hs t ht a b ha hb hab
      exact hg_convex_univ.2 (Set.mem_univ s) (Set.mem_univ t) ha hb hab
    have hg_diffOn_S : ∀ t ∈ S, DifferentiableAt ℝ g t := by
      intro t ht
      exact (hg_hasDerivAt t (hline_W t ht)).differentiableAt
    have hmono : MonotoneOn (deriv g) S :=
      hg_convex_S.monotoneOn_deriv hg_diffOn_S
    have hderiv_eq_eventually :
        (fun t => deriv g t) =ᶠ[nhds (0 : ℝ)]
          (fun t => (fderiv ℝ (supportFunction Omega) (line t)) v) := by
      refine eventually_of_mem hS_nhds ?_
      intro t ht
      exact (hg_hasDerivAt t (hline_W t ht)).deriv
    have hF_deriv_line0 : HasFDerivAt (fderiv ℝ (supportFunction Omega))
        (F mu) (line 0) := by
      simpa [line] using hF_deriv
    have hcomp_line : HasDerivAt
        (fun t => fderiv ℝ (supportFunction Omega) (line t)) ((F mu) v) 0 :=
      hF_deriv_line0.comp_hasDerivAt (0 : ℝ) (hline_hasDeriv 0)
    let evalv : (Vec d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hL1 : HasDerivAt
        (fun t => (fderiv ℝ (supportFunction Omega) (line t)) v)
        ((F mu) v v) 0 := by
      have happly :=
        (ContinuousLinearMap.hasFDerivAt evalv).comp_hasDerivAt
          (0 : ℝ) hcomp_line
      simpa [evalv, Function.comp_def] using happly
    have hderiv_g' : HasDerivAt (fun t => deriv g t) ((F mu) v v) 0 :=
      hL1.congr_of_eventuallyEq hderiv_eq_eventually
    have hnonneg_derivWithin : 0 ≤ derivWithin (deriv g) S 0 :=
      hmono.derivWithin_nonneg (x := 0)
    have hderivWithin_eq : derivWithin (deriv g) S 0 = (F mu) v v := by
      rw [derivWithin_of_mem_nhds hS_nhds, hderiv_g'.deriv]
    rwa [hderivWithin_eq] at hnonneg_derivWithin
  have hlin_first : ∀ (u w : Vec d),
      (F mu) u w = ∑ i : Fin d, u i * ((F mu) (standardBasis i)) w := by
    intro u w
    calc
      (F mu) u w = (F mu (∑ i : Fin d, u i • standardBasis i)) w := by
        exact congrArg (fun x : Vec d => (F mu x) w) (hbasis_exp u)
      _ = (∑ i : Fin d, u i • F mu (standardBasis i)) w := by
        rw [map_sum]
        simp only [map_smul]
      _ = ∑ i : Fin d, u i * ((F mu) (standardBasis i)) w := by
        simp [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul]
  have hquad_eq : ∀ v : Vec d,
      v ⬝ᵥ (hessian Omega mu).mulVec v = (F mu) v v := by
    intro v
    calc
      v ⬝ᵥ (hessian Omega mu).mulVec v =
          ∑ k : Fin d, v k * (hessian Omega mu).mulVec v k := by
        rw [dotProduct]
      _ = ∑ k : Fin d, v k * ((F mu) (standardBasis k)) v := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [hmulVec_row mu v k]
      _ = (F mu) v v := by
        rw [hlin_first v v]
  have hquad_matrix : ∀ v : Vec d,
      0 ≤ star v ⬝ᵥ (hessian Omega mu).mulVec v := by
    intro v
    have hstar : star v = v := by
      ext i
      simp
    rw [hstar, hquad_eq v]
    exact hquad_F v
  have hHermitian : (hessian Omega mu).IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff]
    intro i j
    have hij := congrFun (congrFun hhess_symm i) j
    simpa [Matrix.transpose_apply] using hij
  have hpsd : (hessian Omega mu).PosSemidef :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHermitian, hquad_matrix⟩
  refine ⟨r, hrpos, C_r, hCr_nonneg, W, hW_open, ?_, hW_cont, ?_,
    hhess_symm, hpsd⟩
  · exact hrball
  · intro z hz v
    exact hbound z hz v
  /- @proof-region region.target-node.session.81c089745249e22b end -/

end Statlib.Imported

