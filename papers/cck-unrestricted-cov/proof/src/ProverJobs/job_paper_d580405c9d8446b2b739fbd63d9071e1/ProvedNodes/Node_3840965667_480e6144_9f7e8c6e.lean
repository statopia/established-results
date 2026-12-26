import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem masked_independent_face_moments_480e6144 : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n p r : ℕ) (delta t : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
    (X : Fin n → Ω → Support r)
    (hn : 0 < n) (hp : 0 < p) (hr : 0 < r)
    (hdelta : 0 ≤ delta) (ht_pos : 0 < t) (ht_lt : t < 1)
    (hGamma : Function.Injective (Matrix.mulVec Gamma))
    (hrows : ∀ j : Fin p, (∑ k : Fin r, (Gamma j k)^2) = 1)
    (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hX_indep : iIndepFun X P)
    (hX_mean : ∀ i : Fin n, (∫ omega, X i omega ∂P) = 0)
    (hX_second :
      let x := fun (i : Fin n) (omega : Ω) => EuclideanSpace.equiv (Fin r) ℝ (X i omega)
      ∀ k l : Fin r, (∑ i : Fin n, ∫ omega, x i omega k * x i omega l ∂P) =
        (1 : Matrix (Fin r) (Fin r) ℝ) k l)
    (hX_bound : ∀ i : Fin n, ∀ᵐ omega ∂P,
      ‖Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ (X i omega))‖ ≤ delta),
    letI : MeasurableSpace (Finset (Fin n)) := ⊤
    let M : Measure (Finset (Fin n)) :=
      ∑ b : Finset (Fin n), ENNReal.ofReal (maskWeight t b) • Measure.dirac b
    IsProbabilityMeasure M →
      let nu := M.prod P
      let Y : Fin n → Finset (Fin n) × Ω → Fin r → ℝ := fun i z =>
        EuclideanSpace.equiv (Fin r) ℝ ((1 + t) • maskedSummand X z.1 i z.2)
      iIndepFun Y nu ∧
        (∀ i : Fin n, (∫ z, Y i z ∂nu) = 0) ∧
        (∀ j : Fin (p + p),
          variance (fun z => ∑ k : Fin r, signedNormal Gamma j k * (∑ i : Fin n, Y i z k)) nu =
            1 - t) := by
  /- @proof-region region.target-node.session.0dd3ce61831fd24b begin -/
  classical
  intro Ω mΩ P hP n p r delta t Gamma X hn hp hr hdelta ht_pos ht_lt hGamma hrows
    hX_meas hX_indep hX_mean hX_second hX_bound M hM nu Y
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  letI : IsProbabilityMeasure M := hM
  letI : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ => trivial⟩
  let ρ : ℝ := (1 - t) / (1 + t)^2
  have hρ : 0 ≤ ρ := div_nonneg (by linarith) (sq_nonneg _)
  have hρ' : 0 ≤ 1 - ρ := by
    have hd : 0 < (1+t)^2 := by positivity
    have hh : ρ ≤ 1 := (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg t])
    linarith
  let w : Fin n → Bool → ENNReal := fun _ a => ENNReal.ofReal (if a then ρ else 1 - ρ)
  let x : Fin n → Ω → Fin r → ℝ := fun i ω => EuclideanSpace.equiv (Fin r) ℝ (X i ω)
  have hx_meas : ∀ i, Measurable (x i) := fun i =>
    (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable.comp (hX_meas i)
  have hY : ∀ i b ω, Y i (b, ω) = if i ∈ b then (1+t) • x i ω else 0 := by
    intro i b ω
    by_cases h : i ∈ b <;> simp [Y, maskedSummand, h, x]
  have hw : ∀ b : Finset (Fin n), ENNReal.ofReal (maskWeight t b) =
      ∏ i, w i (decide (i ∈ b)) := by
    intro b
    change ENNReal.ofReal (∏ i : Fin n, if i ∈ b then ρ else 1 - ρ) = _
    have aux (s : Finset (Fin n)) : ENNReal.ofReal (∏ i ∈ s, if i ∈ b then ρ else 1 - ρ) =
        ∏ i ∈ s, w i (decide (i ∈ b)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul, ih]
        · by_cases h : a ∈ b <;> simp [w, h]
        · by_cases h : a ∈ b <;> simp [h, hρ, hρ']
    exact aux Finset.univ
  have hY_meas (i : Fin n) : Measurable (Y i) := by
    have he : Y i = fun z => if i ∈ z.1 then (1+t) • x i z.2 else 0 := by
      funext z
      exact hY i z.1 z.2
    rw [he]
    exact Measurable.ite (measurable_fst (show MeasurableSet {b : Finset (Fin n) | i ∈ b} from trivial))
      (measurable_const.smul ((hx_meas i).comp measurable_snd)) measurable_const
  have hNu_apply (A : Set (Finset (Fin n) × Ω)) (hA : MeasurableSet A) :
      nu A = ∑ b : Finset (Fin n), (∏ i, w i (decide (i ∈ b))) * P (Prod.mk b ⁻¹' A) := by
    rw [show nu = M.prod P from rfl, Measure.prod_apply hA]
    change (∫⁻ b, P (Prod.mk b ⁻¹' A) ∂∑ b : Finset (Fin n),
        ENNReal.ofReal (maskWeight t b) • Measure.dirac b) = _
    rw [lintegral_finset_sum_measure]
    apply Finset.sum_congr rfl
    intro b _
    rw [lintegral_smul_measure, lintegral_dirac, hw]
    rfl
  have hDistrib (f g : Fin n → ENNReal) :
      (∑ b : Finset (Fin n), ∏ i : Fin n, if i ∈ b then f i else g i) =
        ∏ i, (f i + g i) := by
    rw [Finset.prod_add, Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sdiff_eq_filter]
  let q (E : Fin n → Set (Fin r → ℝ)) (i : Fin n) (a : Bool) : ENNReal :=
    P ((fun ω => if a then (1+t) • x i ω else 0) ⁻¹' E i)
  have hW (i : Fin n) : w i true + w i false = 1 := by
    change ENNReal.ofReal ρ + ENNReal.ofReal (1 - ρ) = 1
    rw [← ENNReal.ofReal_add hρ hρ']
    simp
  have hCyl (S : Finset (Fin n)) (E : Fin n → Set (Fin r → ℝ))
      (hE : ∀ i ∈ S, MeasurableSet (E i)) :
      nu (⋂ i ∈ S, Y i ⁻¹' E i) = ∏ i ∈ S, (w i true * q E i true + w i false * q E i false) := by
    let Q : Fin n → Bool → ENNReal := fun i a => if i ∈ S then q E i a else 1
    have hs (b : Finset (Fin n)) :
        P (Prod.mk b ⁻¹' (⋂ i ∈ S, Y i ⁻¹' E i)) = ∏ i, Q i (decide (i ∈ b)) := by
      let f : Fin n → Support r → Fin r → ℝ := fun i v =>
        if i ∈ b then (1+t) • EuclideanSpace.equiv (Fin r) ℝ v else 0
      have hf (i : Fin n) : Measurable (f i) := by
        by_cases h : i ∈ b
        · simpa [f, h] using (measurable_const.smul
            (EuclideanSpace.equiv (Fin r) ℝ).continuous.measurable :
            Measurable (fun v => (1+t) • EuclideanSpace.equiv (Fin r) ℝ v))
        · simpa [f, h] using (measurable_const : Measurable (fun _ : Support r => (0 : Fin r → ℝ)))
      have he (i : Fin n) : Y i ∘ Prod.mk b = f i ∘ X i := by
        funext ω
        simpa [f, x, Function.comp_def] using hY i b ω
      rw [show Prod.mk b ⁻¹' (⋂ i ∈ S, Y i ⁻¹' E i) = ⋂ i ∈ S, (f i ∘ X i) ⁻¹' E i by
        simp only [Set.preimage_iInter, ← Set.preimage_comp, he]]
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hX_indep.comp f hf) S hE]
      calc
        _ = ∏ i ∈ S, Q i (decide (i ∈ b)) := by
          apply Finset.prod_congr rfl
          intro i hi
          by_cases hb : i ∈ b <;> simp [Q, hi, q, hb, f, x, Function.comp_def]
        _ = _ := Finset.prod_subset (Finset.subset_univ _) (by
          intro i _ hi
          simp [Q, hi])
    rw [hNu_apply _ (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi => hY_meas i (hE i hi))]
    calc
      _ = ∑ b : Finset (Fin n), ∏ i, if i ∈ b then w i true * Q i true else w i false * Q i false := by
        apply Finset.sum_congr rfl
        intro b _
        rw [hs, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i ∈ b <;> simp [hi]
      _ = ∏ i, (w i true * Q i true + w i false * Q i false) := hDistrib _ _
      _ = _ := by
        rw [← Finset.prod_subset (Finset.subset_univ S) (f := fun i => w i true * Q i true + w i false * Q i false)
          (by intro i _ hi; simp [Q, hi, hW])]
        exact Finset.prod_congr rfl (by intro i hi; simp [Q, hi])
  have hY_indep : iIndepFun Y nu := by
    apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro S E hE
    rw [hCyl S E hE]
    apply Finset.prod_congr rfl
    intro i hi
    symm
    simpa using hCyl {i} E (by
      intro l hl
      have he : l = i := by simpa using hl
      subst l
      exact hE i hi)
  obtain ⟨A, hA⟩ := Gamma.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hGamma)
  let L := A.toContinuousLinearMap
  have hL (v : Fin r → ℝ) : L (Gamma.mulVec v) = v := by
    exact DFunLike.congr_fun hA v
  let C : ℝ := ‖L‖ * delta
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hdelta
  have hx_bd (i : Fin n) : ∀ᵐ ω ∂P, ‖x i ω‖ ≤ C := by
    filter_upwards [hX_bound i] with ω hω
    calc
      ‖x i ω‖ = ‖L (Gamma.mulVec (x i ω))‖ := congrArg norm (hL _).symm
      _ ≤ ‖L‖ * ‖Gamma.mulVec (x i ω)‖ := L.le_opNorm _
      _ ≤ C := mul_le_mul_of_nonneg_left hω (norm_nonneg _)
  have hx_lp (i : Fin n) : MemLp (x i) 2 P :=
    MemLp.of_bound (hx_meas i).aestronglyMeasurable C (hx_bd i)
  have hY_bd (i : Fin n) : ∀ᵐ z ∂nu, ‖Y i z‖ ≤ ‖1+t‖ * C := by
    have hsnd : MeasurePreserving Prod.snd nu P := measurePreserving_snd
    filter_upwards [hsnd.quasiMeasurePreserving.ae (hx_bd i)] with z hz
    rw [hY i z.1 z.2]
    split
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    · simpa using mul_nonneg (norm_nonneg (1+t)) hC
  have hY_lp (i : Fin n) : MemLp (Y i) 2 nu := by
    haveI : IsProbabilityMeasure nu := Measure.prod.instIsProbabilityMeasure M P
    exact MemLp.of_bound (hY_meas i).aestronglyMeasurable _ (hY_bd i)
  have hx_mean (i : Fin n) : ∫ ω, x i ω ∂P = 0 := by
    let e := EuclideanSpace.equiv (Fin r) ℝ
    have hInt : Integrable (X i) P := by
      let he := e.symm.toContinuousLinearMap
      have hi := (hx_lp i).integrable (by norm_num : (1 : ENNReal) ≤ 2)
      have hg : Integrable (fun ω => he (x i ω)) P := he.integrable_comp hi
      change Integrable (fun ω => e.symm (e (X i ω))) P at hg
      simpa using hg
    change (∫ ω, e.toContinuousLinearMap (X i ω) ∂P) = 0
    rw [e.toContinuousLinearMap.integral_comp_comm hInt, hX_mean i, map_zero]
  have hY_mean (i : Fin n) : ∫ z, Y i z ∂nu = 0 := by
    haveI : IsProbabilityMeasure nu := Measure.prod.instIsProbabilityMeasure M P
    rw [integral_prod _ ((hY_lp i).integrable (by norm_num))]
    have hzero (b : Finset (Fin n)) : (∫ ω, Y i (b, ω) ∂P) = 0 := by
      by_cases hb : i ∈ b
      · simp only [hY, hb, if_true, integral_smul, hx_mean, smul_zero]
      · simp [hY, hb]
    simp [hzero]
  have hMask (i : Fin n) : M.real {b | i ∈ b} = ρ := by
    let f : Fin n → ENNReal := fun k => w k true
    let g : Fin n → ENNReal := fun k => if k = i then 0 else w k false
    have hM_eq : M {b | i ∈ b} = ∑ b : Finset (Fin n), ∏ k, if k ∈ b then f k else g k := by
      change (∑ b : Finset (Fin n), ENNReal.ofReal (maskWeight t b) • Measure.dirac b) {b | i ∈ b} = _
      rw [Measure.finset_sum_apply]
      apply Finset.sum_congr rfl
      intro b _
      rw [hw]
      by_cases hb : i ∈ b
      · simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator, Set.mem_setOf_eq, hb, if_true, smul_eq_mul, Pi.one_apply, mul_one]
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k ∈ b
        · simp [hk, f]
        · have hki : k ≠ i := fun h => hk (h ▸ hb)
          simp [hk, g, hki]
      · simp only [Measure.smul_apply, Measure.dirac_apply, Set.indicator, Set.mem_setOf_eq, hb, if_false, smul_eq_mul, mul_zero]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hb, g]
    rw [measureReal_def, hM_eq, hDistrib]
    rw [Finset.prod_eq_single i (by intro k _ hk; simp [f, g, hk, hW]) (by simp)]
    simpa [f, g, w] using ENNReal.toReal_ofReal hρ
  refine ⟨hY_indep, hY_mean, ?_⟩
  intro j
  let u := signedNormal Gamma j
  let D (v : Fin r → ℝ) : ℝ := ∑ k, u k * v k
  let Z : Fin n → Finset (Fin n) × Ω → ℝ := fun i => D ∘ Y i
  let V : Fin n → Ω → ℝ := fun i => D ∘ x i
  haveI : IsProbabilityMeasure nu := Measure.prod.instIsProbabilityMeasure M P
  have hD_meas : Measurable D :=
    Finset.measurable_sum _ (fun k _ => measurable_const.mul (measurable_pi_apply k))
  have hZ_indep : iIndepFun Z nu := hY_indep.comp (fun _ => D) (fun _ => hD_meas)
  have hZ_lp (i : Fin n) : MemLp (Z i) 2 nu := by
    apply memLp_finset_sum Finset.univ
    intro k _
    exact ((memLp_pi_iff.mp (hY_lp i)) k).const_mul (u k)
  have hZ_mean (i : Fin n) : ∫ z, Z i z ∂nu = 0 := by
    have hint := (hY_lp i).integrable (by norm_num : (1 : ENNReal) ≤ 2)
    have hproj (k : Fin r) : ∫ z, Y i z k ∂nu = 0 := by
      let pr : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
      change (∫ z, pr (Y i z) ∂nu) = 0
      rw [pr.integral_comp_comm hint, hY_mean i, map_zero]
    change (∫ z, ∑ k, u k * Y i z k ∂nu) = 0
    rw [integral_finset_sum _ (fun k _ =>
      (((memLp_pi_iff.mp (hY_lp i)) k).integrable (by norm_num)).const_mul (u k))]
    simp [integral_const_mul, hproj]
  have hZ_point (i : Fin n) (b : Finset (Fin n)) (ω : Ω) :
      Z i (b, ω) = if i ∈ b then (1+t) * V i ω else 0 := by
    change D (Y i (b, ω)) = _
    rw [hY]
    by_cases hb : i ∈ b
    · simp only [hb, if_true, V, Function.comp_def, D, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change u k * ((1+t) * x i ω k) = (1+t) * (u k * x i ω k)
      ring
    · simp [hb, D]
  have hZ_sq (i : Fin n) : (∫ z, (Z i z)^2 ∂nu) =
      ρ * (1+t)^2 * ∫ ω, (V i ω)^2 ∂P := by
    rw [integral_prod _ (hZ_lp i).integrable_sq]
    let d : ℝ := (1+t)^2 * ∫ ω, (V i ω)^2 ∂P
    let S : Set (Finset (Fin n)) := {b | i ∈ b}
    have he (b : Finset (Fin n)) : (∫ ω, (Z i (b, ω))^2 ∂P) = S.indicator (fun _ => d) b := by
      by_cases hb : i ∈ b
      · simp [hZ_point, hb, S, Set.indicator, mul_pow, integral_const_mul, d]
      · simp [hZ_point, hb, S, Set.indicator]
    simp only [he]
    rw [integral_indicator (show MeasurableSet S from trivial), setIntegral_const]
    change M.real {b | i ∈ b} * d = _
    rw [hMask]
    dsimp [d]
    ring
  have hVar (i : Fin n) : variance (Z i) nu = ρ * (1+t)^2 * ∫ ω, (V i ω)^2 ∂P := by
    rw [variance_eq_sub (hZ_lp i), hZ_mean, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    exact hZ_sq i
  have hsum : (fun z => ∑ k, u k * (∑ i, Y i z k)) = ∑ i, Z i := by
    funext z
    simp only [Finset.sum_apply, Z, D, Function.comp_def, Finset.mul_sum]
    exact Finset.sum_comm
  change variance (fun z => ∑ k, u k * (∑ i, Y i z k)) nu = _
  rw [hsum, IndepFun.variance_sum (fun i _ => hZ_lp i) (fun _ _ _ _ hij => hZ_indep.indepFun hij)]
  simp only [hVar, ← Finset.mul_sum]
  have hV_sq : (∑ i, ∫ ω, (V i ω)^2 ∂P) = 1 := by
    let m (i : Fin n) (k l : Fin r) (ω : Ω) := u k * u l * (x i ω k * x i ω l)
    have hm (i : Fin n) (k l : Fin r) : Integrable (m i k l) P := by
      have hk := memLp_pi_iff.mp (hx_lp i) k
      have hl := memLp_pi_iff.mp (hx_lp i) l
      have hi : Integrable (fun ω => x i ω k * x i ω l) P := hk.integrable_mul hl
      exact hi.const_mul (u k * u l)
    have he (i : Fin n) (ω : Ω) : (V i ω)^2 = ∑ k, ∑ l, m i k l ω := by
      change (∑ k, u k * x i ω k)^2 = _
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      dsimp [m]
      ring
    have hi (i : Fin n) : (∫ ω, (V i ω)^2 ∂P) =
        ∑ k, ∑ l, (u k * u l) * ∫ ω, x i ω k * x i ω l ∂P := by
      simp only [he]
      rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hm i k l))]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_finset_sum _ (fun l _ => hm i k l)]
      simp only [m, integral_const_mul]
    calc
      _ = ∑ i, ∑ k, ∑ l, (u k * u l) * ∫ ω, x i ω k * x i ω l ∂P := Finset.sum_congr rfl (fun i _ => hi i)
      _ = ∑ k, ∑ l, (u k * u l) * (1 : Matrix (Fin r) (Fin r) ℝ) k l := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Finset.mul_sum]
        exact congrArg ((u k * u l) * ·) (hX_second k l)
      _ = ∑ k, (u k)^2 := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_eq_single k]
        · simp [pow_two]
        · intro l _ hl
          simp [Ne.symm hl]
        · simp
      _ = 1 := by
        change (∑ k, (signedNormal Gamma j k)^2) = 1
        refine Fin.addCases (fun l => ?_) (fun l => ?_) j
        · simpa only [signedNormal, Fin.addCases_left] using hrows l
        · simp only [signedNormal, Fin.addCases_right]
          change (∑ k, (-Gamma l k)^2) = 1
          simpa using hrows l
  rw [hV_sq, mul_one]
  change (1-t) / (1+t)^2 * (1+t)^2 = 1-t
  field_simp
  /- @proof-region region.target-node.session.0dd3ce61831fd24b end -/

end

end Statlib.Imported

