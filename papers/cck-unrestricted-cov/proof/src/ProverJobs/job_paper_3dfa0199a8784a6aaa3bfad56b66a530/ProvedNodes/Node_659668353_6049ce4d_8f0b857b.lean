import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_2410355242_8e5afb08_894d2745
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3957218789_959b6638_715068b4

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
set_option maxHeartbeats 1000000

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem gaussian_ridge_shell_6049ce4d : ∃ C : ℝ, 0 < C ∧
      ∀ {ΩG : Type*} {ΩE : Type*} [MeasurableSpace ΩG] [MeasurableSpace ΩE]
        (Q : Measure ΩG) (P : Measure ΩE) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
        (p r : ℕ) (R : Matrix (Fin (p + p)) (Fin r) ℝ)
        (G : ΩG → Fin r → ℝ) (shocks : Option (Fin (p + p)) → ΩE → ℝ)
        (ell t : ℝ),
        0 < p → 0 < r → 0 < ell → 0 < t →
        (∀ j : Fin (p + p), dotProduct (R j) (R j) = 1) →
        Measurable G → IsGaussian (Measure.map G Q) →
        (∫ g : ΩG, G g ∂Q) = 0 →
        (∀ j k : Fin r,
          covariance (fun g : ΩG => G g j) (fun g : ΩG => G g k) Q =
            (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        (∀ i : Option (Fin (p + p)), Measurable (shocks i)) →
        iIndepFun shocks P →
        (∀ i : Option (Fin (p + p)), Measure.map (shocks i) P = expMeasure 1) →
        let F : (Fin (p + p) → ℝ) → ℝ :=
          fun x => (1 + ∑ j : Fin (p + p), Real.exp (x j / ell))⁻¹
        let A : ΩE → Fin (p + p) → ℝ :=
          fun w j => ell * Real.log (shocks (some j) w / shocks none w)
        (∀ x : Fin (p + p) → ℝ,
          F x = P.real {w : ΩE | sSup (Set.range (fun j : Fin (p + p) => x j - A w j)) ≤ 0}) →
        let lift : (Fin r → ℝ) → EuclideanSpace ℝ (Fin r) :=
          (EuclideanSpace.equiv (Fin r) ℝ).symm
        let proj : Fin (p + p) → Fin (p + p) → EuclideanSpace ℝ (Fin r) →
            EuclideanSpace ℝ (Fin r) :=
          fun j k => (Submodule.span ℝ ({lift (R j), lift (R k)} :
            Set (EuclideanSpace ℝ (Fin r)))).starProjection
        let radius : (Fin r → ℝ) → ℝ := fun z =>
          1 + max (sSup (Set.range (fun j : Fin (p + p) => |R.mulVec z j|)))
            (sSup {a : ℝ | ∃ j k : Fin (p + p), j < k ∧ a = ‖proj j k (lift z)‖})
        let rho : Fin (p + p) → Fin (p + p) → ℝ := fun j k => dotProduct (R j) (R k)
        let smooth : (Fin (p + p) → ℝ) → ℝ := fun x =>
          -(∫ g : ΩG, F (fun j => x j + Real.sqrt t * R.mulVec (G g) j) ∂Q)
        let face : Fin (p + p) → (Fin (p + p) → ℝ) → ℝ := fun j x =>
          deriv (fun s : ℝ => smooth (Function.update x j (x j + s))) 0
        let ridge : Fin (p + p) → Fin (p + p) → (Fin (p + p) → ℝ) → ℝ := fun j k x =>
          -deriv (fun s : ℝ => face j (Function.update x k (x k + s))) 0
        (∫ g : ΩG, radius (G g) ^ (2 : ℕ) ∂Q) ≤ C * Real.log (Real.exp 1 * (p : ℝ)) ∧
        ∀ y : Fin (p + p) → ℝ,
          (∑ j : Fin (p + p), ∑ k ∈ Finset.Ioi j,
            (1 - rho j k) * Real.sqrt (1 + rho j k) * ridge j k y) ≤
          (C / t) * (∫ pair : ΩG × ΩE,
            let z := G pair.1
            let top := sSup (Set.range (fun j : Fin (p + p) =>
              y j + Real.sqrt t * R.mulVec z j - A pair.2 j))
            if 0 < top ∧ top ≤ Real.sqrt t / radius z then radius z ^ (2 : ℕ) else 0
            ∂(Q.prod P)) := by
  /- @proof-region region.target-node.session.714c355463f35c38 begin -/
  classical
  have hlog : ∀ p : ℕ, 0 < p → 0 ≤ Real.log (Real.exp 1 * (p : ℝ)) := by
    intro p hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have he : (1 : ℝ) ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num))
    exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le he hp')
  obtain ⟨Cm, hCm, hmoment⟩ := gaussian_pair_radius_second_moment_8e5afb08
  obtain ⟨Cs, hCs, htube⟩ := gaussian_deterministic_ridge_tube_comparison_959b6638
  refine ⟨max Cm Cs, hCm.trans_le (le_max_left _ _), ?_⟩
  intro ΩG ΩE _ _ Q P _ _ p r R G shocks ell t hp hr hell ht hrows hG hgauss hmean hcov hshocks hind hdist F A hF lift proj radius rho smooth face ridge
  have hunit (j : Fin (p + p)) : ‖(WithLp.toLp 2 (R j) : EuclideanSpace ℝ (Fin r))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 (R j) : EuclideanSpace ℝ (Fin r))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simpa only [dotProduct, pow_two] using hrows j
    nlinarith [norm_nonneg (WithLp.toLp 2 (R j) : EuclideanSpace ℝ (Fin r))]
  let pairs : Finset (Fin (p + p) × Fin (p + p)) := Finset.univ.filter (fun jk => jk.1 < jk.2)
  have hpairs (jk : Fin (p + p) × Fin (p + p)) : jk ∈ pairs ↔ jk.1 < jk.2 := by
    simp [pairs]
  have hrange (z : Fin r → ℝ) :
      {a : ℝ | ∃ j k : Fin (p + p), j < k ∧ a = ‖proj j k (lift z)‖} =
        Set.range (fun jk : {jk : Fin (p + p) × Fin (p + p) // jk.1 < jk.2} =>
          ‖proj jk.val.1 jk.val.2 (lift z)‖) := by
    ext a
    constructor
    · rintro ⟨j, k, hjk, rfl⟩
      exact ⟨⟨(j, k), hjk⟩, rfl⟩
    · rintro ⟨⟨⟨j, k⟩, hjk⟩, rfl⟩
      exact ⟨j, k, hjk, rfl⟩
  have hrangep (z : Fin r → ℝ) :
      {a : ℝ | ∃ j k : Fin (p + p), j < k ∧ a = ‖proj j k (lift z)‖} =
        Set.range (fun jk : ↥pairs => ‖proj jk.val.1 jk.val.2 (lift z)‖) := by
    ext a
    constructor
    · rintro ⟨j, k, hjk, rfl⟩
      exact ⟨⟨(j, k), (hpairs _).2 hjk⟩, rfl⟩
    · rintro ⟨⟨⟨j, k⟩, hjk⟩, rfl⟩
      exact ⟨j, k, (hpairs _).1 hjk, rfl⟩
  have hmom : (∫ g : ΩG, radius (G g) ^ (2 : ℕ) ∂Q) ≤ Cm * Real.log (Real.exp 1 * (p : ℝ)) := by
    have hm := hmoment Q p r R G hp hr hunit hG hgauss hmean hcov
    convert hm using 1
    apply congrArg (fun f : ΩG → ℝ => ∫ g, f g ∂Q)
    funext g
    unfold radius
    rw [hrange]
    rfl
  constructor
  · exact hmom.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hlog p hp))
  · intro y
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
    have hA (j : Fin (p + p)) : Measurable (fun w => A w j) := by
      exact measurable_const.mul (((hshocks (some j)).div (hshocks none)).log)
    let x : ΩG → Fin (p + p) → ℝ := fun g j => y j + Real.sqrt t * R.mulVec (G g) j
    let B : ΩE → Fin (p + p) → ℝ := fun w j => (A w j - y j) / Real.sqrt t
    have hB (j : Fin (p + p)) : Measurable (fun w => B w j) :=
      ((hA j).sub measurable_const).div_const _
    have hstrip (g : ΩG) (w : ΩE) (j : Fin (p + p)) (eps : ℝ) :
        (0 < R.mulVec (G g) j - B w j ∧ R.mulVec (G g) j - B w j ≤ eps) ↔
          x g j - Real.sqrt t * eps ≤ A w j ∧ A w j < x g j := by
      have h : Real.sqrt t * (R.mulVec (G g) j - B w j) = x g j - A w j := by
        dsimp [B, x]
        field_simp [hst.ne']
        <;> ring
      constructor
      · rintro ⟨hl, hu⟩
        have hl' := mul_lt_mul_of_pos_left hl hst
        have hu' := mul_le_mul_of_nonneg_left hu hst.le
        rw [h, mul_zero] at hl'
        rw [h] at hu'
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hl, hu⟩
        constructor
        · apply lt_of_mul_lt_mul_left _ hst.le
          rw [mul_zero, h]
          linarith
        · apply le_of_mul_le_mul_left _ hst
          rw [h]
          linarith
    have hinner (j : Fin (p + p)) (z : Fin r → ℝ) :
        inner ℝ (WithLp.toLp 2 (R j) : EuclideanSpace ℝ (Fin r)) (WithLp.toLp 2 z) = R.mulVec z j := by
      rw [PiLp.inner_apply]
      change (∑ i, z i * R j i) = ∑ i, R j i * z i
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    let D (M delta eps : ℝ) (b : Fin (p + p) → ℝ) (j k : Fin (p + p)) : Set ΩG :=
      {g | radius (G g) ≤ M ∧
        0 < R.mulVec (G g) j - b j ∧ R.mulVec (G g) j - b j ≤ eps ∧
        0 < R.mulVec (G g) k - b k ∧ R.mulVec (G g) k - b k ≤ eps ∧
        (∀ i, i ≠ j → i ≠ k → R.mulVec (G g) i - b i ≤ -delta)}
    let T (b : Fin (p + p) → ℝ) (g : ΩG) := sSup (Set.range (fun i => R.mulVec (G g) i - b i))
    let W (j k : Fin (p + p)) := (1 - rho j k) * Real.sqrt (1 + rho j k)
    have htube' (M delta : ℝ) (hM : 1 ≤ M) (hδ : 0 < delta) :
        ∃ eps0 : ℝ, 0 < eps0 ∧ ∀ (eps : ℝ), 0 < eps → eps < eps0 → ∀ b,
          (∑ jk ∈ pairs, W jk.1 jk.2 * Q.real (D M delta eps b jk.1 jk.2)) ≤
            Cs * eps ^ 2 * (∫ g in {g | 0 < T b g ∧ T b g ≤ 1 / radius (G g)}, radius (G g) ^ 2 ∂Q) := by
      obtain ⟨eps0, hε₀, hε⟩ := htube p r hp hr R hunit M delta hM hδ
      refine ⟨eps0, hε₀, fun eps he he' b => ?_⟩
      have h := hε Q G hG hgauss hmean hcov eps he he' b
      dsimp only at h
      simpa only [hinner, W, rho, D, T, radius, hrangep, iSup] using h
    have hX (j : Fin (p + p)) : Measurable (fun g => R.mulVec (G g) j) := by
      change Measurable (fun g => ∑ i, R j i * G g i)
      fun_prop
    have hrad : Measurable (fun g : ΩG => radius (G g)) := by
      change Measurable (fun g => 1 + max (sSup (Set.range (fun j => |R.mulVec (G g) j|)))
        (sSup {a : ℝ | ∃ j k, j < k ∧ a = ‖proj j k (lift (G g))‖}))
      simp only [hrangep]
      change Measurable (fun g => 1 + max (⨆ j, |R.mulVec (G g) j|)
        (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 (lift (G g))‖))
      apply measurable_const.add
      apply Measurable.max
      · exact Measurable.iSup fun j => (hX j).abs
      · apply Measurable.iSup
        intro jk
        change Measurable (fun g => ‖(Submodule.span ℝ ({lift (R jk.val.1), lift (R jk.val.2)} :
          Set (EuclideanSpace ℝ (Fin r)))).starProjection (lift (G g))‖)
        exact (((Submodule.span ℝ ({lift (R jk.val.1), lift (R jk.val.2)} :
          Set (EuclideanSpace ℝ (Fin r)))).starProjection.continuous.measurable.comp
            ((EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp hG))).norm
    have hW (j k : Fin (p + p)) : 0 ≤ W j k := by
      have h := abs_real_inner_le_norm (WithLp.toLp 2 (R j) : EuclideanSpace ℝ (Fin r)) (WithLp.toLp 2 (R k))
      rw [hunit j, hunit k, mul_one, hinner] at h
      exact mul_nonneg (sub_nonneg.mpr ((le_abs_self _).trans h)) (Real.sqrt_nonneg _)
    have hfin (f : Fin (p + p) → Fin (p + p) → ℝ) :
        (∑ jk ∈ pairs, f jk.1 jk.2) = ∑ j : Fin (p + p), ∑ k ∈ Finset.Ioi j, f j k := by
      rw [show pairs = Finset.univ.filter (fun jk : Fin (p + p) × Fin (p + p) => jk.1 < jk.2) from rfl,
        Finset.sum_filter]
      rw [show (Finset.univ : Finset (Fin (p + p) × Fin (p + p))) = Finset.univ ×ˢ Finset.univ by ext; simp,
        Finset.sum_product]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp
    have hradInt : Integrable (fun g : ΩG => radius (G g) ^ (2 : ℕ)) Q := by
      let e := (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap
      let K := ‖e‖
      have hn : ∀ z : Fin r → ℝ, ‖lift z‖ ≤ K * ‖z‖ := fun z => e.le_opNorm z
      have hradBound (z : Fin r → ℝ) : 0 ≤ radius z ∧ radius z ≤ 1 + K * ‖z‖ := by
        have hp2 : 1 < p + p := by omega
        let j : Fin (p + p) := ⟨0, by omega⟩
        let k : Fin (p + p) := ⟨1, hp2⟩
        letI : Nonempty ↥pairs := ⟨⟨(j,k), (hpairs _).2 (show j < k by change (0 : ℕ) < 1; omega)⟩⟩
        letI : Nonempty (Fin (p + p)) := ⟨j⟩
        have h₁ : (⨆ i : Fin (p + p), |R.mulVec z i|) ≤ K * ‖z‖ := by
          apply ciSup_le
          intro i
          rw [← hinner]
          exact (abs_real_inner_le_norm _ _).trans (by rw [hunit, one_mul]; exact hn z)
        have h₂ : (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 (lift z)‖) ≤ K * ‖z‖ := by
          apply ciSup_le
          intro jk
          let U := Submodule.span ℝ ({lift (R jk.val.1), lift (R jk.val.2)} : Set (EuclideanSpace ℝ (Fin r)))
          exact ((U.starProjection.le_opNorm (lift z)).trans (by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right U.starProjection_norm_le (norm_nonneg (lift z)))).trans (hn z)
        unfold radius
        rw [hrangep]
        change 0 ≤ 1 + max (⨆ i, |R.mulVec z i|) (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 (lift z)‖) ∧ _ ≤ _
        have hm : 0 ≤ max (⨆ i, |R.mulVec z i|) (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 (lift z)‖) :=
          (abs_nonneg (R.mulVec z j)).trans ((Finite.le_ciSup (fun i => |R.mulVec z i|) j).trans (le_max_left _ _))
        exact ⟨add_nonneg (by norm_num) hm, add_le_add (le_refl 1) (max_le h₁ h₂)⟩
      letI := hgauss
      have hLp : MemLp G 2 Q := by
        exact (memLp_map_measure_iff (g := id) measurable_id.aestronglyMeasurable hG.aemeasurable).1 IsGaussian.memLp_two_id
      have hInt : Integrable (fun g : ΩG => 2 + (2 * K ^ 2) * ‖G g‖ ^ 2) Q :=
        (integrable_const (2 : ℝ)).add (hLp.norm.integrable_sq.const_mul (2 * K ^ 2))
      apply hInt.mono' ((hrad.pow_const _).aestronglyMeasurable)
      filter_upwards with g
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h := hradBound (G g)
      have hk : 0 ≤ K * ‖G g‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hs := mul_self_le_mul_self h.1 h.2
      nlinarith only [hs, sq_nonneg (K * ‖G g‖ - 1)]
    let S : Set (ΩG × ΩE) := {v | 0 < T (B v.2) v.1 ∧ T (B v.2) v.1 ≤ 1 / radius (G v.1)}
    have hT : Measurable (fun v : ΩG × ΩE => T (B v.2) v.1) :=
      Measurable.iSup fun i => ((hX i).comp measurable_fst).sub ((hB i).comp measurable_snd)
    have hS : MeasurableSet S := (measurableSet_lt measurable_const hT).inter
      (measurableSet_le hT (measurable_const.div (hrad.comp measurable_fst)))
    let shell : ΩG × ΩE → ℝ := S.indicator (fun v => radius (G v.1) ^ (2 : ℕ))
    have hshellInt : Integrable shell (Q.prod P) := (hradInt.comp_fst P).indicator hS
    have hshellNonneg : 0 ≤ ∫ v, shell v ∂(Q.prod P) := by
      apply integral_nonneg
      intro v
      by_cases hv : v ∈ S <;> simp [shell, hv, sq_nonneg]
    let U (M delta eps : ℝ) (j k : Fin (p + p)) : Set (ΩG × ΩE) :=
      {v | v.1 ∈ D M delta eps (B v.2) j k}
    have hU (M delta eps : ℝ) (j k : Fin (p + p)) : MeasurableSet (U M delta eps j k) := by
      let f (i : Fin (p + p)) : ΩG × ΩE → ℝ := fun v => R.mulVec (G v.1) i - B v.2 i
      have hf (i : Fin (p + p)) : Measurable (f i) :=
        ((hX i).comp measurable_fst).sub ((hB i).comp measurable_snd)
      have hrest : MeasurableSet {v : ΩG × ΩE | ∀ i, i ≠ j → i ≠ k → f i v ≤ -delta} := by
        have hs (i : Fin (p + p)) : MeasurableSet {v : ΩG × ΩE | i ≠ j → i ≠ k → f i v ≤ -delta} := by
          by_cases hj : i = j
          · simp [hj]
          by_cases hk : i = k
          · simp [hk]
          simpa only [hj, hk, ne_eq, not_false_eq_true, true_implies] using
            (measurableSet_le (hf i) (measurable_const (a := -delta)))
        convert MeasurableSet.iInter hs using 1
        ext v
        simp
      exact (measurableSet_le (hrad.comp measurable_fst) measurable_const).inter
        ((measurableSet_lt measurable_const (hf j)).inter ((measurableSet_le (hf j) measurable_const).inter
        ((measurableSet_lt measurable_const (hf k)).inter ((measurableSet_le (hf k) measurable_const).inter hrest))))
    let box (M delta eps : ℝ) (j k : Fin (p + p)) : ΩG × ΩE → ℝ :=
      (U M delta eps j k).indicator (fun _ => 1)
    have hboxInt (M delta eps : ℝ) (j k : Fin (p + p)) : Integrable (box M delta eps j k) (Q.prod P) :=
      (integrable_const (1 : ℝ)).indicator (hU M delta eps j k)
    have hboxSect (M delta eps : ℝ) (j k : Fin (p + p)) (w : ΩE) :
        (∫ g, box M delta eps j k (g,w) ∂Q) = Q.real (D M delta eps (B w) j k) := by
      have hm : Measurable (fun g : ΩG => (g,w)) := by fun_prop
      have hs : MeasurableSet (D M delta eps (B w) j k) := by
        change MeasurableSet ((fun g : ΩG => (g,w)) ⁻¹' U M delta eps j k)
        exact (hU M delta eps j k).preimage hm
      change (∫ g, (D M delta eps (B w) j k).indicator (fun _ => (1 : ℝ)) g ∂Q) = _
      rw [integral_indicator_const 1 hs, smul_eq_mul, mul_one]
    have hshellSect (w : ΩE) : (∫ g, shell (g,w) ∂Q) =
        ∫ g in {g | 0 < T (B w) g ∧ T (B w) g ≤ 1 / radius (G g)}, radius (G g) ^ 2 ∂Q := by
      have hm : Measurable (fun g : ΩG => (g,w)) := by fun_prop
      exact integral_indicator (hS.preimage hm)
    have havg (M delta : ℝ) (hM : 1 ≤ M) (hδ : 0 < delta) :
        ∃ eps0 : ℝ, 0 < eps0 ∧ ∀ (eps : ℝ), 0 < eps → eps < eps0 →
          (∑ jk ∈ pairs, W jk.1 jk.2 * (∫ v, box M delta eps jk.1 jk.2 v ∂(Q.prod P))) ≤
            Cs * eps ^ 2 * (∫ v, shell v ∂(Q.prod P)) := by
      obtain ⟨eps0, hε₀, hε⟩ := htube' M delta hM hδ
      refine ⟨eps0, hε₀, fun eps he he' => ?_⟩
      simp_rw [integral_prod_symm _ (hboxInt M delta eps _ _)]
      rw [integral_prod_symm _ hshellInt]
      let f (jk : Fin (p + p) × Fin (p + p)) (w : ΩE) :=
        W jk.1 jk.2 * (∫ g, box M delta eps jk.1 jk.2 (g,w) ∂Q)
      let h (w : ΩE) := (Cs * eps ^ 2) * (∫ g, shell (g,w) ∂Q)
      have hf (jk : Fin (p + p) × Fin (p + p)) : Integrable (f jk) P :=
        (hboxInt M delta eps jk.1 jk.2).integral_prod_right.const_mul _
      have hh : Integrable h P := hshellInt.integral_prod_right.const_mul _
      have hf_eq (jk : Fin (p + p) × Fin (p + p)) :
          W jk.1 jk.2 * (∫ w, ∫ g, box M delta eps jk.1 jk.2 (g,w) ∂Q ∂P) = ∫ w, f jk w ∂P :=
        (integral_const_mul _ _).symm
      simp_rw [hf_eq]
      rw [show (Cs * eps ^ 2) * (∫ w, ∫ g, shell (g,w) ∂Q ∂P) = ∫ w, h w ∂P from
        (integral_const_mul _ _).symm]
      rw [← integral_finset_sum pairs (fun jk _ => hf jk)]
      apply integral_mono (integrable_finset_sum _ (fun jk _ => hf jk)) hh
      intro w
      simpa only [f, h, hboxSect, hshellSect] using hε eps he he' (B w)
    let CDF (v : Fin (p + p) → ℝ) : Set ΩE := {w | ∀ i, v i ≤ A w i}
    have hCDFmeas (v : Fin (p + p) → ℝ) : MeasurableSet (CDF v) := by
      have he : CDF v = ⋂ i, {w | v i ≤ A w i} := by ext w; simp [CDF]
      rw [he]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (hA i)
    have hCDF (v : Fin (p + p) → ℝ) : P.real (CDF v) = F v := by
      rw [hF]
      congr 1
      ext w
      change (∀ i, v i ≤ A w i) ↔ (⨆ i, v i - A w i) ≤ 0
      letI : Nonempty (Fin (p + p)) := ⟨⟨0, by omega⟩⟩
      constructor
      · intro h
        exact ciSup_le fun i => sub_nonpos.mpr (h i)
      · intro h i
        exact sub_nonpos.mp ((Finite.le_ciSup (fun i => v i - A w i) i).trans h)
    let arg (g : ΩG) (j k : Fin (p + p)) (delta a b : ℝ) : Fin (p + p) → ℝ :=
      fun i => if i = j then x g i - a else if i = k then x g i - b else x g i + Real.sqrt t * delta
    let diff (g : ΩG) (j k : Fin (p + p)) (delta a : ℝ) :=
      F (arg g j k delta a a) - F (arg g j k delta a 0) - F (arg g j k delta 0 a) + F (arg g j k delta 0 0)
    have harg (g : ΩG) (j k : Fin (p + p)) (hjk : j ≠ k) (delta a b : ℝ) (w : ΩE) :
        w ∈ CDF (arg g j k delta a b) ↔
          x g j - a ≤ A w j ∧ x g k - b ≤ A w k ∧
          (∀ i, i ≠ j → i ≠ k → x g i + Real.sqrt t * delta ≤ A w i) := by
      change (∀ i, arg g j k delta a b i ≤ A w i) ↔ _
      constructor
      · intro h
        exact ⟨by simpa [arg] using h j, by simpa [arg, hjk.symm] using h k,
          fun i hij hik => by simpa [arg, hij, hik] using h i⟩
      · rintro ⟨hj, hk, hr⟩ i
        by_cases hij : i = j
        · subst i; simpa [arg] using hj
        by_cases hik : i = k
        · subst i; simpa [arg, hjk.symm] using hk
        · simpa [arg, hij, hik] using hr i hij hik
    have hmargin (g : ΩG) (w : ΩE) (i : Fin (p + p)) (delta : ℝ) :
        R.mulVec (G g) i - B w i ≤ -delta ↔ x g i + Real.sqrt t * delta ≤ A w i := by
      have h : Real.sqrt t * (R.mulVec (G g) i - B w i) = x g i - A w i := by
        dsimp [B, x]
        field_simp [hst.ne']
        <;> ring
      constructor
      · intro hv
        have hv' := mul_le_mul_of_nonneg_left hv hst.le
        rw [h, mul_neg] at hv'
        linarith only [hv']
      · intro hv
        apply le_of_mul_le_mul_left _ hst
        rw [h, mul_neg]
        linarith only [hv]
    have hdiff (M delta eps : ℝ) (heps : 0 < eps) (g : ΩG) (j k : Fin (p + p)) (hjk : j ≠ k) :
        (∫ w, box M delta eps j k (g,w) ∂P) =
          if radius (G g) ≤ M then diff g j k delta (Real.sqrt t * eps) else 0 := by
      let a := Real.sqrt t * eps
      have ha : 0 ≤ a := mul_nonneg hst.le heps.le
      let V (a b : ℝ) := CDF (arg g j k delta a b)
      have hV (a b : ℝ) : MeasurableSet (V a b) := hCDFmeas _
      by_cases hM : radius (G g) ≤ M
      · rw [if_pos hM]
        have hindic (w : ΩE) : box M delta eps j k (g,w) =
            (V a a).indicator (fun _ => (1 : ℝ)) w - (V a 0).indicator (fun _ => (1 : ℝ)) w -
            (V 0 a).indicator (fun _ => (1 : ℝ)) w + (V 0 0).indicator (fun _ => (1 : ℝ)) w := by
          have hu : ((g,w) ∈ U M delta eps j k) ↔
              (x g j - a ≤ A w j ∧ A w j < x g j) ∧ (x g k - a ≤ A w k ∧ A w k < x g k) ∧
              (∀ i, i ≠ j → i ≠ k → x g i + Real.sqrt t * delta ≤ A w i) := by
            change (radius (G g) ≤ M ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
            simp only [hM, true_and, hmargin]
            constructor
            · rintro ⟨hj₁, hj₂, hk₁, hk₂, hr⟩
              exact ⟨(hstrip g w j eps).1 ⟨hj₁, hj₂⟩, (hstrip g w k eps).1 ⟨hk₁, hk₂⟩, hr⟩
            · rintro ⟨hj, hk, hr⟩
              exact ⟨((hstrip g w j eps).2 hj).1, ((hstrip g w j eps).2 hj).2,
                ((hstrip g w k eps).2 hk).1, ((hstrip g w k eps).2 hk).2, hr⟩
          unfold V
          simp only [box, Set.indicator, harg g j k hjk, hu, sub_zero]
          by_cases hj : x g j ≤ A w j
          · have hj' : x g j - a ≤ A w j := by linarith only [hj, ha]
            simp [hj, hj', not_lt.mpr hj]
          · by_cases hk : x g k ≤ A w k
            · have hk' : x g k - a ≤ A w k := by linarith only [hk, ha]
              simp [hj, hk, hk', lt_of_not_ge hj, not_lt.mpr hk]
            · simp [hj, hk, lt_of_not_ge hj, lt_of_not_ge hk]
        simp_rw [hindic]
        have hI (a b : ℝ) : Integrable ((V a b).indicator (fun _ : ΩE => (1 : ℝ))) P :=
          (integrable_const _).indicator (hV a b)
        let f (c d : ℝ) := (V c d).indicator (fun _ : ΩE => (1 : ℝ))
        change (∫ w, ((f a a - f a 0 - f 0 a) + f 0 0) w ∂P) = _
        rw [integral_add' (f := f a a - f a 0 - f 0 a) (g := f 0 0)
          (((hI a a).sub (hI a 0)).sub (hI 0 a)) (hI 0 0),
          integral_sub' (f := f a a - f a 0) (g := f 0 a) ((hI a a).sub (hI a 0)) (hI 0 a),
          integral_sub' (f := f a a) (g := f a 0) (hI a a) (hI a 0)]
        simp only [f, integral_indicator_const _ (hV _ _), smul_eq_mul, mul_one, V, hCDF]
        rfl
      · rw [if_neg hM]
        have hz (w : ΩE) : (g,w) ∉ U M delta eps j k := fun hw => hM hw.1
        simp [box, hz]
    let E (v : Fin (p + p) → ℝ) (i : Fin (p + p)) := Real.exp (v i / ell)
    let Den (v : Fin (p + p) → ℝ) := 1 + ∑ i, E v i
    let H (j : Fin (p + p)) (v : Fin (p + p) → ℝ) := -(E v j / ell) / Den v ^ 2
    let K (j k : Fin (p + p)) (v : Fin (p + p) → ℝ) := 2 * (E v j / ell) * (E v k / ell) / Den v ^ 3
    have hDen (v : Fin (p + p) → ℝ) : 1 ≤ Den v := by
      exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => (Real.exp_pos _).le))
    have hDenpos (v : Fin (p + p) → ℝ) : 0 < Den v := lt_of_lt_of_le zero_lt_one (hDen v)
    have hE (v : Fin (p + p) → ℝ) (j : Fin (p + p)) : E v j ≤ Den v := by
      have hl : E v j ≤ ∑ i, E v i := Finset.single_le_sum (f := E v) (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j)
      change E v j ≤ 1 + ∑ i, E v i
      linarith only [hl]
    have hshift (v : Fin (p + p) → ℝ) (k : Fin (p + p)) (s : ℝ) :
        HasDerivAt (fun u : ℝ => Den (Function.update v k (v k + u)))
          (E (Function.update v k (v k + s)) k / ell) s := by
      have hterm (i : Fin (p + p)) : HasDerivAt
          (fun u : ℝ => E (Function.update v k (v k + u)) i)
          (if i = k then E (Function.update v k (v k + s)) k / ell else 0) s := by
        by_cases hik : i = k
        · subst i
          have h := (((hasDerivAt_const s (v k)).fun_add (hasDerivAt_id s)).div_const ell).exp
          simpa [E, id, Function.update_self, div_eq_mul_inv] using h
        · simpa [E, Function.update_of_ne hik, hik] using (hasDerivAt_const s (E v i))
      have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).const_add (1 : ℝ)
      simpa [Den] using h
    have hFder (v : Fin (p + p) → ℝ) (j : Fin (p + p)) (s : ℝ) :
        HasDerivAt (fun u : ℝ => F (Function.update v j (v j + u)))
          (H j (Function.update v j (v j + s))) s :=
      (hshift v j s).inv (hDenpos _).ne'
    have hHder (v : Fin (p + p) → ℝ) (j k : Fin (p + p)) (hjk : j ≠ k) (s : ℝ) :
        HasDerivAt (fun u : ℝ => H j (Function.update v k (v k + u)))
          (K j k (Function.update v k (v k + s))) s := by
      have hd := ((hshift v k s).fun_pow 2).inv ((pow_pos (hDenpos _) _).ne')
      have hd' := hd.const_mul (-(E v j / ell))
      simp only [H, K, E, Function.update_of_ne hjk, div_eq_mul_inv]
      convert hd' using 1
      simp only [E, Function.update_of_ne hjk, Nat.reduceSub, pow_one, Nat.cast_ofNat]
      have hn := (hDenpos (Function.update v k (v k + s))).ne'
      field_simp [hn, hell.ne']
      <;> ring
    have hFbound (v : Fin (p + p) → ℝ) : ‖F v‖ ≤ 1 := by
      change ‖(Den v)⁻¹‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hDenpos v))]
      exact inv_le_one_of_one_le₀ (hDen v)
    have hHbound (v : Fin (p + p) → ℝ) (j : Fin (p + p)) : ‖H j v‖ ≤ 1 / ell := by
      have h := hDenpos v
      change ‖(-(E v j / ell)) / Den v ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hell.le),
        abs_of_pos (pow_pos h 2)]
      apply (div_le_iff₀ (pow_pos h 2)).2
      rw [div_mul_eq_mul_div, one_mul]
      apply div_le_div_of_nonneg_right _ hell.le
      exact (hE v j).trans (by nlinarith only [hDen v, sq_nonneg (Den v - 1)])
    have hKbound (v : Fin (p + p) → ℝ) (j k : Fin (p + p)) : ‖K j k v‖ ≤ 2 / ell ^ 2 := by
      have h₁ : 0 ≤ E v j / ell := div_nonneg (Real.exp_pos _).le hell.le
      have h₂ : 0 ≤ E v k / ell := div_nonneg (Real.exp_pos _).le hell.le
      have hd := hDenpos v
      have hd' := hDen v
      have hh := mul_le_mul (div_le_div_of_nonneg_right (hE v j) hell.le)
        (div_le_div_of_nonneg_right (hE v k) hell.le) h₂ (div_nonneg hd.le hell.le)
      change ‖(2 * (E v j / ell) * (E v k / ell)) / Den v ^ 3‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₁) h₂) (pow_nonneg hd.le _))]
      apply (div_le_iff₀ (pow_pos hd 3)).2
      calc
        2 * (E v j / ell) * (E v k / ell) = 2 * ((E v j / ell) * (E v k / ell)) := by ring
        _ ≤ 2 * ((Den v / ell) * (Den v / ell)) := mul_le_mul_of_nonneg_left hh (by norm_num)
        _ = (2 / ell ^ 2) * Den v ^ 2 := by ring
        _ ≤ (2 / ell ^ 2) * Den v ^ 3 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [show Den v ^ 3 = Den v ^ 2 * Den v by ring]
          exact le_mul_of_one_le_right (sq_nonneg _) hd'
    have hDenC : Continuous Den := by
      change Continuous (fun v : Fin (p + p) → ℝ => 1 + ∑ i, Real.exp (v i / ell))
      fun_prop
    have hFC : Continuous F := hDenC.inv₀ (fun v => (hDenpos v).ne')
    have hHC (j : Fin (p + p)) : Continuous (H j) := by
      apply Continuous.div (g := fun v => Den v ^ 2)
      · change Continuous (fun v : Fin (p + p) → ℝ => -(Real.exp (v j / ell) / ell))
        fun_prop
      · exact hDenC.pow 2
      · intro v; exact (pow_pos (hDenpos v) _).ne'
    have hKC (j k : Fin (p + p)) : Continuous (K j k) := by
      apply Continuous.div (g := fun v => Den v ^ 3)
      · change Continuous (fun v : Fin (p + p) → ℝ => 2 * (Real.exp (v j / ell) / ell) * (Real.exp (v k / ell) / ell))
        fun_prop
      · exact hDenC.pow 3
      · intro v; exact (pow_pos (hDenpos v) _).ne'
    let addG (v : Fin (p + p) → ℝ) (g : ΩG) := fun j => v j + Real.sqrt t * R.mulVec (G g) j
    have haddG (v : Fin (p + p) → ℝ) : Measurable (addG v) := by
      fun_prop
    have hupd (v : Fin (p + p) → ℝ) (g : ΩG) (j : Fin (p + p)) (s : ℝ) :
        addG (Function.update v j (v j + s)) g = Function.update (addG v g) j (addG v g j + s) := by
      ext i
      by_cases h : i = j
      · subst i
        simp [addG, add_right_comm]
      · simp [addG, Function.update_of_ne h]
    have hface (v : Fin (p + p) → ℝ) (j : Fin (p + p)) :
        face j v = -(∫ g, H j (addG v g) ∂Q) := by
      let f (s : ℝ) (g : ΩG) := F (addG (Function.update v j (v j + s)) g)
      let df (s : ℝ) (g : ΩG) := H j (addG (Function.update v j (v j + s)) g)
      have hfm (s : ℝ) : AEStronglyMeasurable (f s) Q := (hFC.measurable.comp (haddG _)).aestronglyMeasurable
      have hdfm : AEStronglyMeasurable (df 0) Q := ((hHC j).measurable.comp (haddG _)).aestronglyMeasurable
      have hfi : Integrable (f 0) Q := Integrable.of_bound (hfm 0) 1 (.of_forall fun g => hFbound _)
      have hder (s : ℝ) (g : ΩG) : HasDerivAt (fun u => f u g) (df s g) s := by
        simpa only [f, df, hupd] using hFder (addG v g) j s
      have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Set.univ) (bound := fun _ => 1 / ell) (F := f) (F' := df) (x₀ := 0)
        (by simp) (.of_forall hfm) hfi hdfm
        (.of_forall fun g s _ => hHbound _ j) (integrable_const _)
        (.of_forall fun g s _ => hder s g)).2.neg.deriv
      simpa [face, smooth, f, df, addG] using hh
    have hridge (v : Fin (p + p) → ℝ) (j k : Fin (p + p)) (hjk : j ≠ k) :
        ridge j k v = ∫ g, K j k (addG v g) ∂Q := by
      let f (s : ℝ) (g : ΩG) := H j (addG (Function.update v k (v k + s)) g)
      let df (s : ℝ) (g : ΩG) := K j k (addG (Function.update v k (v k + s)) g)
      have hfm (s : ℝ) : AEStronglyMeasurable (f s) Q := ((hHC j).measurable.comp (haddG _)).aestronglyMeasurable
      have hdfm : AEStronglyMeasurable (df 0) Q := ((hKC j k).measurable.comp (haddG _)).aestronglyMeasurable
      have hfi : Integrable (f 0) Q := Integrable.of_bound (hfm 0) (1 / ell) (.of_forall fun g => hHbound _ j)
      have hder (s : ℝ) (g : ΩG) : HasDerivAt (fun u => f u g) (df s g) s := by
        change HasDerivAt (fun u => H j (addG (Function.update v k (v k + u)) g))
          (K j k (addG (Function.update v k (v k + s)) g)) s
        have hf : (fun u => H j (addG (Function.update v k (v k + u)) g)) =
            fun u => H j (Function.update (addG v g) k (addG v g k + u)) :=
          funext fun u => congrArg (H j) (hupd v g k u)
        have hd := congrArg (K j k) (hupd v g k s)
        rw [hf, hd]
        exact hHder (addG v g) j k hjk s
      have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (s := Set.univ) (bound := fun _ => 2 / ell ^ 2) (F := f) (F' := df) (x₀ := 0)
        (by simp) (.of_forall hfm) hfi hdfm
        (.of_forall fun g s _ => hKbound _ j k) (integrable_const _)
        (.of_forall fun g s _ => hder s g)).2.neg.deriv
      simp only [ridge, hface]
      rw [show (deriv (fun s => -(∫ g, H j (addG (Function.update v k (v k + s)) g) ∂Q)) 0) =
        -(∫ g, K j k (addG v g) ∂Q) by simpa [f, df] using hh]
      exact neg_neg _
    have hMVT (f f' : ℝ → ℝ) (hf : ∀ s, HasDerivAt f (f' s) s) (a : ℝ) (ha : 0 < a) :
        ∃ c : ℝ, 0 < c ∧ c < a ∧ f a - f 0 = a * f' c := by
      obtain ⟨c, hc, h⟩ := exists_deriv_eq_slope f ha
        (fun s _ => (hf s).continuousAt.continuousWithinAt)
        (fun s _ => (hf s).differentiableAt.differentiableWithinAt)
      rw [(hf c).deriv, sub_zero] at h
      exact ⟨c, hc.1, hc.2, by linarith only [(eq_div_iff ha.ne').1 h]⟩
    have hargUpL (g : ΩG) (j k : Fin (p + p)) (delta a b : ℝ) :
        arg g j k delta a b = Function.update (arg g j k delta 0 b) j
          (arg g j k delta 0 b j + (-a)) := by
      ext i
      by_cases hj : i = j
      · subst i; simp [arg, sub_eq_add_neg]
      · simp [arg, Function.update_of_ne hj, hj]
    have hargUpR (g : ΩG) (j k : Fin (p + p)) (hjk : j ≠ k) (delta a b : ℝ) :
        arg g j k delta a b = Function.update (arg g j k delta a 0) k
          (arg g j k delta a 0 k + (-b)) := by
      ext i
      by_cases hk : i = k
      · subst i; simp [arg, hjk.symm, sub_eq_add_neg]
      · simp [arg, Function.update_of_ne hk, hk]
    have hrect (g : ΩG) (j k : Fin (p + p)) (hjk : j ≠ k) (delta a : ℝ) (ha : 0 < a) :
        ∃ c d : ℝ, 0 < c ∧ c < a ∧ 0 < d ∧ d < a ∧
          diff g j k delta a = a ^ 2 * K j k (arg g j k delta c d) := by
      let L (s : ℝ) := F (arg g j k delta s a) - F (arg g j k delta s 0)
      let L' (s : ℝ) := -H j (arg g j k delta s a) + H j (arg g j k delta s 0)
      have hL (b s : ℝ) : HasDerivAt (fun u => F (arg g j k delta u b)) (-H j (arg g j k delta s b)) s := by
        have h := (hFder (arg g j k delta 0 b) j (-s)).comp s ((hasDerivAt_id s).neg)
        have he : (fun u => F (arg g j k delta u b)) =
            fun u => F (Function.update (arg g j k delta 0 b) j (arg g j k delta 0 b j + -u)) :=
          funext fun u => congrArg F (hargUpL g j k delta u b)
        have hd := congrArg (H j) (hargUpL g j k delta s b)
        rw [he, hd]
        simpa only [Function.comp_def, id, mul_neg, mul_one] using h
      obtain ⟨c, hc, hc', h⟩ := hMVT L L' (fun s => by
        have hs := (hL a s).fun_sub (hL 0 s)
        convert hs using 1 <;> simp [L', sub_eq_add_neg]) a ha
      let J (s : ℝ) := H j (arg g j k delta c s)
      have hJ (s : ℝ) : HasDerivAt J (-K j k (arg g j k delta c s)) s := by
        have h := (hHder (arg g j k delta c 0) j k hjk (-s)).comp s ((hasDerivAt_id s).neg)
        have he : J = fun u => H j (Function.update (arg g j k delta c 0) k (arg g j k delta c 0 k + -u)) :=
          funext fun u => congrArg (H j) (hargUpR g j k hjk delta c u)
        have hd := congrArg (K j k) (hargUpR g j k hjk delta c s)
        rw [he, hd]
        simpa only [Function.comp_def, id, mul_neg, mul_one] using h
      obtain ⟨d, hd, hd', h'⟩ := hMVT J (fun s => -K j k (arg g j k delta c s)) hJ a ha
      refine ⟨c, d, hc, hc', hd, hd', ?_⟩
      change H j (arg g j k delta c a) - H j (arg g j k delta c 0) =
        a * (-K j k (arg g j k delta c d)) at h'
      calc
        diff g j k delta a = L a - L 0 := by dsimp [diff, L]; ring
        _ = a * L' c := h
        _ = a * (-(H j (arg g j k delta c a) - H j (arg g j k delta c 0))) := by dsimp [L']; ring
        _ = a ^ 2 * K j k (arg g j k delta c d) := by rw [h']; ring
    let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let M : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hM (n : ℕ) : 1 ≤ M n := by
      dsimp [M]
      have hn : (0 : ℝ) ≤ n := by positivity
      linarith only [hn]
    choose e₀ he₀ htubeSeq using fun n => havg (M n) (δ n) (hM n) (hδ n)
    let e (n : ℕ) := min (e₀ n / 2) (δ n)
    have he (n : ℕ) : 0 < e n := lt_min (by linarith only [he₀ n]) (hδ n)
    have he' (n : ℕ) : e n < e₀ n := (min_le_left _ _).trans_lt (by linarith only [he₀ n])
    have hδlim : Filter.Tendsto δ Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have helim : Filter.Tendsto e Filter.atTop (nhds 0) := squeeze_zero (fun n => (he n).le)
      (fun _ => min_le_right _ _) hδlim
    have hMlim : Filter.Tendsto M Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.2 (fun b => ?_)
      obtain ⟨n, hn⟩ := exists_nat_ge b
      filter_upwards [Filter.eventually_ge_atTop n] with m hm
      have hm' : (n : ℝ) ≤ m := by exact_mod_cast hm
      dsimp [M]
      linarith only [hn, hm']
    let L (n : ℕ) (j k : Fin (p + p)) (g : ΩG) : ℝ :=
      if radius (G g) ≤ M n then diff g j k (δ n) (Real.sqrt t * e n) / (e n) ^ 2 else 0
    have hLmeas (n : ℕ) (j k : Fin (p + p)) : Measurable (L n j k) := by
      have ha (a b : ℝ) : Measurable (fun g => arg g j k (δ n) a b) := by
        apply measurable_pi_lambda
        intro i
        have hx : Measurable (fun g => x g i) := measurable_const.add (measurable_const.mul (hX i))
        by_cases hj : i = j
        · simpa only [arg, if_pos hj] using hx.sub_const a
        by_cases hk : i = k
        · simpa only [arg, if_neg hj, if_pos hk] using hx.sub_const b
        · simpa only [arg, if_neg hj, if_neg hk] using hx.add_const (Real.sqrt t * δ n)
      have hd (a b : ℝ) : Measurable (fun g => F (arg g j k (δ n) a b)) := hFC.measurable.comp (ha a b)
      let a := Real.sqrt t * e n
      exact Measurable.piecewise (measurableSet_le hrad measurable_const)
        ((((hd a a).sub (hd a 0)).sub (hd 0 a) |>.add (hd 0 0)).div_const _) measurable_const
    have hLfun (j k : Fin (p + p)) (hjk : j ≠ k) (g : ΩG) :
        (∀ n, ‖L n j k g‖ ≤ t * (2 / ell ^ 2)) ∧
        Filter.Tendsto (fun n => L n j k g) Filter.atTop (nhds (t * K j k (x g))) := by
      let a (n : ℕ) := Real.sqrt t * e n
      choose c d hc hc' hd hd' hdiff' using fun n => hrect g j k hjk (δ n) (a n) (mul_pos hst (he n))
      have haq (n : ℕ) : a n ^ 2 / (e n) ^ 2 = t := by
        dsimp [a]
        rw [mul_pow, Real.sq_sqrt ht.le, mul_div_assoc, div_self (pow_ne_zero _ (he n).ne'), mul_one]
      have hnorm (n : ℕ) : diff g j k (δ n) (a n) / (e n) ^ 2 = t * K j k (arg g j k (δ n) (c n) (d n)) := by
        rw [hdiff', mul_comm (a n ^ 2), mul_div_assoc, haq, mul_comm]
      constructor
      · intro n
        change ‖if radius (G g) ≤ M n then diff g j k (δ n) (a n) / (e n) ^ 2 else 0‖ ≤ _
        split
        · rw [hnorm, norm_mul, Real.norm_eq_abs t, abs_of_pos ht]
          exact mul_le_mul_of_nonneg_left (hKbound _ j k) ht.le
        · simp only [norm_zero]; positivity
      · have halim : Filter.Tendsto a Filter.atTop (nhds 0) := by simpa [a] using helim.const_mul (Real.sqrt t)
        have hclim := squeeze_zero (fun n => (hc n).le) (fun n => (hc' n).le) halim
        have hdlim := squeeze_zero (fun n => (hd n).le) (fun n => (hd' n).le) halim
        have harglim : Filter.Tendsto (fun n => arg g j k (δ n) (c n) (d n)) Filter.atTop (nhds (x g)) := by
          apply tendsto_pi_nhds.mpr
          intro i
          by_cases hj : i = j
          · simpa [arg, hj] using (tendsto_const_nhds (x := x g i) |>.sub hclim)
          by_cases hk : i = k
          · simpa only [arg, if_neg hj, if_pos hk, sub_zero] using (tendsto_const_nhds (x := x g i) |>.sub hdlim)
          · simpa only [arg, if_neg hj, if_neg hk, mul_zero, add_zero] using
              (tendsto_const_nhds (x := x g i) |>.add (hδlim.const_mul (Real.sqrt t)))
        have hlim := (((hKC j k).continuousAt (x := x g)).tendsto.comp harglim).const_mul t
        refine Filter.Tendsto.congr' (f₁ := fun n => t * K j k (arg g j k (δ n) (c n) (d n))) ?_ hlim
        filter_upwards [hMlim.eventually (Filter.eventually_ge_atTop (radius (G g)))] with n hn
        change _ = if radius (G g) ≤ M n then diff g j k (δ n) (a n) / (e n) ^ 2 else 0
        rw [if_pos hn, hnorm]
    have hLlim (j k : Fin (p + p)) (hjk : j ≠ k) :
        Filter.Tendsto (fun n => ∫ g, L n j k g ∂Q) Filter.atTop (nhds (t * ridge j k y)) := by
      rw [hridge y j k hjk, ← integral_const_mul]
      exact tendsto_integral_of_dominated_convergence (fun _ => t * (2 / ell ^ 2))
        (fun n => (hLmeas n j k).aestronglyMeasurable) (integrable_const _)
        (fun n => .of_forall fun g => (hLfun j k hjk g).1 n) (.of_forall fun g => (hLfun j k hjk g).2)
    have hfac (n : ℕ) (j k : Fin (p + p)) (hjk : j ≠ k) :
        (∫ v, box (M n) (δ n) (e n) j k v ∂(Q.prod P)) / (e n) ^ 2 = ∫ g, L n j k g ∂Q := by
      rw [integral_prod _ (hboxInt _ _ _ _ _), div_eq_mul_inv, mul_comm, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with g
      rw [hdiff _ _ _ (he n) g j k hjk]
      by_cases h : radius (G g) ≤ M n
      · rw [if_pos h]
        change _ = (if radius (G g) ≤ M n then diff g j k (δ n) (Real.sqrt t * e n) / (e n) ^ 2 else 0)
        rw [if_pos h, div_eq_mul_inv]
        exact mul_comm _ _
      · rw [if_neg h, mul_zero]
        exact (if_neg h).symm
    have hbound (n : ℕ) :
        (∑ jk ∈ pairs, W jk.1 jk.2 * (∫ g, L n jk.1 jk.2 g ∂Q)) ≤ Cs * (∫ v, shell v ∂(Q.prod P)) := by
      have hn := htubeSeq n (e n) (he n) (he' n)
      have hpos : 0 < (e n) ^ 2 := pow_pos (he n) _
      have hi := div_le_div_of_nonneg_right hn hpos.le
      have hcancel : (Cs * (e n) ^ 2 * (∫ v, shell v ∂(Q.prod P))) / (e n) ^ 2 =
          Cs * (∫ v, shell v ∂(Q.prod P)) := by
        rw [mul_comm Cs, mul_assoc, mul_div_cancel_left₀ _ hpos.ne']
      rw [Finset.sum_div, hcancel] at hi
      refine le_trans (le_of_eq ?_) hi
      apply Finset.sum_congr rfl
      intro jk hjk
      rw [mul_div_assoc, hfac n jk.1 jk.2 ((hpairs jk).1 hjk).ne]
    have hsumLim : ∀ s : Finset (Fin (p + p) × Fin (p + p)), s ⊆ pairs →
        Filter.Tendsto (fun n => ∑ jk ∈ s, W jk.1 jk.2 * (∫ g, L n jk.1 jk.2 g ∂Q)) Filter.atTop
          (nhds (∑ jk ∈ s, W jk.1 jk.2 * (t * ridge jk.1 jk.2 y))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert jk s hnot ih =>
        intro hsub
        have hjk := (hpairs jk).1 (hsub (Finset.mem_insert_self ..))
        have hss : s ⊆ pairs := fun i hi => hsub (Finset.mem_insert_of_mem hi)
        simp only [Finset.sum_insert hnot]
        exact ((hLlim jk.1 jk.2 hjk.ne).const_mul _).add (ih hss)
    have hlim := le_of_tendsto (hsumLim pairs (fun _ h => h)) (Filter.Eventually.of_forall hbound)
    have hsum : t * (∑ jk ∈ pairs, W jk.1 jk.2 * ridge jk.1 jk.2 y) ≤ Cs * (∫ v, shell v ∂(Q.prod P)) := by
      rw [Finset.mul_sum]
      simpa only [mul_left_comm t] using hlim
    have hfinal : (∑ jk ∈ pairs, W jk.1 jk.2 * ridge jk.1 jk.2 y) ≤
        (max Cm Cs / t) * (∫ v, shell v ∂(Q.prod P)) := by
      calc
        _ ≤ (Cs * (∫ v, shell v ∂(Q.prod P))) / t := (le_div_iff₀ ht).2 (by rwa [mul_comm _ t])
        _ = (Cs / t) * (∫ v, shell v ∂(Q.prod P)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right Cm Cs) ht.le) hshellNonneg
    have htop (v : ΩG × ΩE) :
        sSup (Set.range (fun i => x v.1 i - A v.2 i)) = Real.sqrt t * T (B v.2) v.1 := by
      letI : Nonempty (Fin (p + p)) := ⟨⟨0, by omega⟩⟩
      have hv (i : Fin (p + p)) : x v.1 i - A v.2 i = Real.sqrt t * (R.mulVec (G v.1) i - B v.2 i) := by
        dsimp [B, x]
        field_simp [hst.ne']
        <;> ring
      change (⨆ i, x v.1 i - A v.2 i) = Real.sqrt t * (⨆ i, R.mulVec (G v.1) i - B v.2 i)
      apply le_antisymm
      · apply ciSup_le
        intro i
        rw [hv]
        exact mul_le_mul_of_nonneg_left (Finite.le_ciSup (fun k : Fin (p + p) => R.mulVec (G v.1) k - B v.2 k) i) hst.le
      · have h : (⨆ i, R.mulVec (G v.1) i - B v.2 i) ≤ (⨆ i, x v.1 i - A v.2 i) / Real.sqrt t := by
          apply ciSup_le
          intro i
          apply (le_div_iff₀ hst).2
          rw [mul_comm, ← hv]
          exact Finite.le_ciSup (fun k : Fin (p + p) => x v.1 k - A v.2 k) i
        simpa only [mul_comm (Real.sqrt t), div_mul_cancel₀ _ hst.ne'] using mul_le_mul_of_nonneg_left h hst.le
    have hshellEq : (∫ v, shell v ∂(Q.prod P)) =
        ∫ v : ΩG × ΩE, (if 0 < sSup (Set.range (fun i => x v.1 i - A v.2 i)) ∧
          sSup (Set.range (fun i => x v.1 i - A v.2 i)) ≤ Real.sqrt t / radius (G v.1)
            then radius (G v.1) ^ (2 : ℕ) else 0) ∂(Q.prod P) := by
      apply integral_congr_ae
      filter_upwards with v
      rw [htop v]
      have heq : v ∈ S ↔ 0 < Real.sqrt t * T (B v.2) v.1 ∧
          Real.sqrt t * T (B v.2) v.1 ≤ Real.sqrt t / radius (G v.1) := by
        change (0 < T (B v.2) v.1 ∧ T (B v.2) v.1 ≤ 1 / radius (G v.1)) ↔ _
        rw [show Real.sqrt t / radius (G v.1) = Real.sqrt t * (1 / radius (G v.1)) by ring]
        constructor
        · rintro ⟨h₁, h₂⟩
          exact ⟨mul_pos hst h₁, mul_le_mul_of_nonneg_left h₂ hst.le⟩
        · rintro ⟨h₁, h₂⟩
          exact ⟨lt_of_mul_lt_mul_left (by rwa [mul_zero]) hst.le, le_of_mul_le_mul_left h₂ hst⟩
      simp only [shell, Set.indicator, heq]
    rw [hshellEq, hfin (fun j k => W j k * ridge j k y)] at hfinal
    exact hfinal
  /- @proof-region region.target-node.session.714c355463f35c38 end -/

end Statlib.Imported

