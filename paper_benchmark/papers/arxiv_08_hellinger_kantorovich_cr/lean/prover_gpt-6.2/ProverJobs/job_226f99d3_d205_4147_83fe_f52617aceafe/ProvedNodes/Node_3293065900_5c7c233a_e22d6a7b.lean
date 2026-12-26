import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_2007864621_6c09a4c3_ca102128
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_4253124687_717bb471_57166e25
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ExternalNodes.Node_9d5005413b8045f0a26f

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

open MeasureTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe.Statlib.Imported

open MeasureTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem hk_active_probability_score_5c7c233a : ∀ {d : ℕ}
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (K : ℝ → Measure (HKSpace d))
    (hK : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → HKModelLaw (K t))
    (q : ℝ → HKSpace d → ℝ) (hq : HKWeakPotential lam K q)
    (henergy : ∃ g : ℝ → ℝ,
      Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ g t) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        hkEnergySq lam (K t) (q t) ≤ ENNReal.ofReal (g t))),
    ∃ kappa : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (HKSpace d),
      ProbabilityTheory.IsMarkovKernel kappa ∧
      (∀ t : Set.Icc (0 : ℝ) 1, kappa t = K t.val) ∧
      ∃ (u : ℝ → HKSpace d → ℝ) (w : ℝ → HKSpace d → HKSpace d),
        Measurable (fun z : ℝ × HKSpace d => (u z.1 z.2, w z.1 z.2)) ∧
        (∫⁻ t, (∫⁻ x, ENNReal.ofReal (lam * (u t x) ^ 2 +
          (1 - lam) * ‖w t x‖ ^ 2) ∂(K t)) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ∞ ∧
        (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          (0 < lam → u t =ᵐ[K t] q t) ∧
          (lam < 1 → w t =ᵐ[K t] hkGradient (q t))) ∧
        (lam = 0 → ∀ (t : ℝ) (x : HKSpace d), u t x = 0) ∧
        (lam = 1 → ∀ (t : ℝ) (x : HKSpace d), w t x = 0) ∧
        (0 < lam → ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          Integrable (u t) (K t) ∧ (∫ x, u t x ∂(K t)) = 0) := by
  /- @proof-region region.target-node.session.04d237a5b54dd3f9 begin -/
  classical
  intro d lam hlam0 hlam1 K hK q hq henergy
  have htest : ∀ (f : HKSpace d → ℝ), ContDiff ℝ (⊤ : ℕ∞) f →
      HasCompactSupport f →
      Continuous (fun t : Set.Icc (0 : ℝ) 1 => ∫ x, f x ∂(K t.val)) := by
    intro f hf hs
    have hc := (hq.2.2 f hf hs).1.continuousOn
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hc
    exact hc.restrict
  have hOpen : ∀ U : Set (HKSpace d), IsOpen U →
      Measurable (fun t : Set.Icc (0 : ℝ) 1 => K t.val U) := by
    intro U hU
    by_cases hUn : U.Nonempty
    · have hb : ∀ x : U, ∃ b : ContDiffBump (x : HKSpace d),
          Metric.ball (x : HKSpace d) b.rOut ⊆ U := by
        intro x
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x x.property
        exact ⟨⟨ε / 2, ε, by linarith, by linarith⟩, hsub⟩
      choose b hb using hb
      let V : U → Set (HKSpace d) := fun x => Metric.ball (x : HKSpace d) (b x).rIn
      have hVit : (⋃ x, V x) = U := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hx
          exact hb y (Metric.ball_subset_ball (le_of_lt (b y).rIn_lt_rOut) hy)
        · intro hx
          exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (b ⟨x,hx⟩).rIn_pos⟩
      obtain ⟨S, hSc, hS⟩ := TopologicalSpace.isOpen_iUnion_countable V
        (fun _ => Metric.isOpen_ball)
      have hSn : S.Nonempty := by
        obtain ⟨x, hx⟩ := hUn
        have hx' : x ∈ ⋃ i ∈ S, V i := by rwa [hS, hVit]
        simp only [Set.mem_iUnion] at hx'
        obtain ⟨i, hi, _⟩ := hx'
        exact ⟨i, hi⟩
      obtain ⟨a, ha : S = Set.range a⟩ := hSc.exists_eq_range hSn
      let ψ : ℕ → HKSpace d → ℝ := fun n => b (a n)
      have hψ0 : ∀ n x, 0 ≤ ψ n x := fun n x => (b (a n)).nonneg
      have hψ1 : ∀ n x, ψ n x ≤ 1 := fun n x => (b (a n)).le_one
      have hψout : ∀ n x, x ∉ U → ψ n x = 0 := by
        intro n x hx
        by_contra hn
        have hm : x ∈ Function.support (b (a n) : HKSpace d → ℝ) := hn
        rw [(b (a n)).support_eq] at hm
        exact hx (hb (a n) hm)
      have hψin : ∀ x ∈ U, ∃ n, ψ n x = 1 := by
        intro x hx
        have hx' : x ∈ ⋃ i ∈ S, V i := by rwa [hS, hVit]
        simp only [Set.mem_iUnion, ha, Set.mem_range] at hx'
        obtain ⟨i, ⟨n, rfl⟩, hi⟩ := hx'
        exact ⟨n, (b (a n)).one_of_mem_closedBall
          (Metric.mem_closedBall.mpr (le_of_lt (Metric.mem_ball.mp hi)))⟩
      let A : ℕ → HKSpace d → ℝ := fun n => Nat.rec (fun _ => 0)
        (fun j u x => u x + ψ j x * (1 - u x)) n
      have hA0 : A 0 = fun _ => 0 := rfl
      have hAs (n : ℕ) (x : HKSpace d) : A (n+1) x = A n x + ψ n x * (1 - A n x) := rfl
      have hAb (n : ℕ) (x : HKSpace d) : 0 ≤ A n x ∧ A n x ≤ 1 := by
        induction n with
        | zero => simp [hA0]
        | succ n ih =>
            rw [hAs]
            constructor
            · exact add_nonneg ih.1 (mul_nonneg (hψ0 n x) (sub_nonneg.mpr ih.2))
            · nlinarith [mul_nonneg (sub_nonneg.mpr (hψ1 n x)) (sub_nonneg.mpr ih.2)]
      have hAm : Monotone A := by
        apply monotone_nat_of_le_succ
        intro n x
        rw [hAs]
        exact le_add_of_nonneg_right (mul_nonneg (hψ0 n x) (sub_nonneg.mpr (hAb n x).2))
      have hAo : ∀ n x, x ∉ U → A n x = 0 := by
        intro n x hx
        induction n with
        | zero => simp [hA0]
        | succ n ih => simp [hAs, ih, hψout n x hx]
      have hAd (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (A n) := by
        induction n with
        | zero => rw [hA0]; fun_prop
        | succ n ih =>
            have hψd : ContDiff ℝ (⊤ : ℕ∞) (ψ n) := (b (a n)).contDiff
            change ContDiff ℝ (⊤ : ℕ∞) (fun x => A n x + ψ n x * (1 - A n x))
            exact ih.add (hψd.mul (contDiff_const.sub ih))
      have hAc (n : ℕ) : HasCompactSupport (A n) := by
        induction n with
        | zero => rw [hA0]; simp [HasCompactSupport]
        | succ n ih =>
            have hcψ : HasCompactSupport (ψ n) := (b (a n)).hasCompactSupport
            let p : HKSpace d → ℝ := ψ n * (fun x => 1 - A n x)
            have hp : HasCompactSupport p := hcψ.mul_right
            change IsCompact (closure (Function.support (fun x => A n x + p x)))
            change IsCompact (closure (Function.support (A n))) at ih
            change IsCompact (closure (Function.support p)) at hp
            have hC := ih.union hp
            apply hC.of_isClosed_subset isClosed_closure
            apply closure_minimal _ hC.isClosed
            intro x hx
            rcases Function.support_add (A n) p hx with hx | hx
            · exact Or.inl (subset_closure hx)
            · exact Or.inr (subset_closure hx)
      have hAi : (fun x => ⨆ n, ENNReal.ofReal (A n x)) =
          U.indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext x
        by_cases hx : x ∈ U
        · simp only [Set.indicator_of_mem hx]
          obtain ⟨n, hn⟩ := hψin x hx
          have hh : A (n+1) x = 1 := by rw [hAs, hn]; ring
          apply le_antisymm
          · apply iSup_le
            intro j
            simpa using ENNReal.ofReal_le_ofReal (hAb j x).2
          · simpa [hh] using (le_iSup (fun j => ENNReal.ofReal (A j x)) (n+1))
        · simp [Set.indicator_of_notMem hx, hAo, hx]
      have hEval (t : Set.Icc (0 : ℝ) 1) : K t.val U =
          ⨆ n, ENNReal.ofReal (∫ x, A n x ∂(K t.val)) := by
        letI := (hK t.val t.property).1
        have hInt (n : ℕ) : Integrable (A n) (K t.val) :=
          (hAd n).continuous.integrable_of_hasCompactSupport (hAc n)
        have he (n : ℕ) : ENNReal.ofReal (∫ x, A n x ∂(K t.val)) =
            ∫⁻ x, ENNReal.ofReal (A n x) ∂(K t.val) :=
          ofReal_integral_eq_lintegral_ofReal (hInt n) (Filter.Eventually.of_forall (fun x => (hAb n x).1))
        simp_rw [he]
        rw [← lintegral_iSup (fun n => (hAd n).continuous.measurable.ennreal_ofReal)
          (fun i j hij x => ENNReal.ofReal_le_ofReal (hAm hij x))]
        rw [hAi, lintegral_indicator hU.measurableSet, setLIntegral_const, one_mul]
      simp_rw [hEval]
      exact Measurable.iSup (fun n => (htest (A n) (hAd n) (hAc n)).measurable.ennreal_ofReal)
    · have hEmpty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUn
      subst U
      simpa using (measurable_const : Measurable (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ≥0∞)))
  have hKm : Measurable (fun t : Set.Icc (0 : ℝ) 1 => K t.val) := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ => Measurable (fun t : Set.Icc (0 : ℝ) 1 => K t.val s))
      (BorelSpace.measurable_eq (α := HKSpace d)) isPiSystem_isOpen ?_ hOpen ?_ ?_ U hU
    · simpa using (measurable_const :
        Measurable (fun _ : Set.Icc (0 : ℝ) 1 => (0 : ℝ≥0∞)))
    · intro s hs hm
      have he : (fun t : Set.Icc (0 : ℝ) 1 => K t.val sᶜ) = fun t => 1 - K t.val s := by
        funext t
        letI := (hK t.val t.property).1
        rw [measure_compl hs (measure_ne_top _ _), IsProbabilityMeasure.measure_univ]
      rw [he]
      exact hm.const_sub 1
    · intro f hd hf hm
      have he : (fun t : Set.Icc (0 : ℝ) 1 => K t.val (⋃ i, f i)) =
          fun t => ∑' i, K t.val (f i) := by
        funext t
        exact measure_iUnion hd hf
      rw [he]
      exact Measurable.ennreal_tsum hm
  let κ : ProbabilityTheory.Kernel (Set.Icc (0 : ℝ) 1) (HKSpace d) :=
    ⟨fun t => K t.val, hKm⟩
  have hκ : ProbabilityTheory.IsMarkovKernel κ := ⟨fun t => (hK t.val t.property).1⟩
  letI : ProbabilityTheory.IsMarkovKernel κ := hκ
  refine ⟨κ, hκ, fun _ => rfl, ?_⟩
  have hversion : ∃ (u : ℝ → HKSpace d → ℝ) (w : ℝ → HKSpace d → HKSpace d),
      Measurable (fun z : ℝ × HKSpace d => (u z.1 z.2, w z.1 z.2)) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (0 < lam → u t =ᵐ[K t] q t) ∧
        (lam < 1 → w t =ᵐ[K t] hkGradient (q t))) ∧
      (lam = 0 → ∀ t x, u t x = 0) ∧
      (lam = 1 → ∀ t x, w t x = 0) := by
    let I := Set.Icc (0 : ℝ) 1
    let ν : Measure I := (volume : Measure ℝ).comap Subtype.val
    have hcoe : MeasurableEmbedding (Subtype.val : I → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hmap : Measure.map (Subtype.val : I → ℝ) ν = (volume : Measure ℝ).restrict I := by
      rw [hcoe.map_comap]
      congr 1
      ext t
      constructor
      · rintro ⟨s, rfl⟩
        exact s.property
      · intro ht
        exact ⟨⟨t, ht⟩, rfl⟩
    let E : HKSpace (d + 1) ≃L[ℝ] HKSpace d × HKSpace 1 := EuclideanSpace.finAddEquivProd
    let e : ℝ ≃L[ℝ] HKSpace 1 :=
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm
    let W : (HKSpace d → ℝ) → HKSpace d → HKSpace (d+1) := fun f x =>
      E.symm (Real.sqrt (1 - lam) • hkGradient f x, e (Real.sqrt lam * f x))
    have hGradM (p : HKSpace d → ℝ) : Measurable (hkGradient p) := by
      unfold hkGradient
      apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.measurable.comp
      apply measurable_pi_lambda
      intro i
      have hc : Continuous (fun A : HKSpace d →L[ℝ] ℝ => A (EuclideanSpace.single i 1)) := by
        fun_prop
      exact hc.measurable.comp (measurable_fderiv ℝ p)
    have hWM (p : HKSpace d → ℝ) (hp : Measurable p) : Measurable (W p) :=
      E.symm.continuous.measurable.comp
        ((measurable_const.smul (hGradM p)).prodMk
          (e.continuous.measurable.comp (measurable_const.mul hp)))
    have hsplit (a b : HKSpace d) (s t : ℝ) :
        Inner.inner ℝ (E.symm (a, e s)) (E.symm (b, e t)) =
          Inner.inner ℝ a b + s * t := by
      have hL (y : HKSpace (d + 1)) (i : Fin d) :
          (E y).1.ofLp i = y.ofLp (Fin.castAdd 1 i) := rfl
      have hR (y : HKSpace (d + 1)) (i : Fin 1) :
          (E y).2.ofLp i = y.ofLp (Fin.natAdd d i) := rfl
      rw [PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_one, PiLp.inner_apply]
      simp only [← hL, ← hR, E.apply_symm_apply]
      change _ + t * s = _ + s * t
      rw [mul_comm t s]
    have hInner (p r : HKSpace d → ℝ) (x : HKSpace d) :
           Inner.inner ℝ (W p x) (W r x) =
             (1 - lam) * fderiv ℝ r x (hkGradient p x) + lam * r x * p x := by
         have hg (v : HKSpace d) : fderiv ℝ r x v = Inner.inner ℝ v (hkGradient r x) := by
           have hv : (∑ i : Fin d, v.ofLp i • EuclideanSpace.single i (1 : ℝ)) = v := by
             simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
               (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
           calc
             fderiv ℝ r x v = fderiv ℝ r x (∑ i : Fin d, v.ofLp i • EuclideanSpace.single i 1) :=
               congrArg (fderiv ℝ r x) hv.symm
             _ = Inner.inner ℝ v (hkGradient r x) := by
               rw [map_sum, PiLp.inner_apply]
               apply Finset.sum_congr rfl
               intro i hi
               simp [hkGradient, smul_eq_mul, mul_comm]
         dsimp only [W]
         rw [hsplit, inner_smul_left, inner_smul_right, hg]
         have hlamSq := Real.sq_sqrt hlam0
         have hcomplSq := Real.sq_sqrt (sub_nonneg.mpr hlam1)
         change Real.sqrt (1 - lam) * (Real.sqrt (1 - lam) * _) +
           (Real.sqrt lam * p x) * (Real.sqrt lam * r x) = _
         linear_combination (r x * p x) * hlamSq + Inner.inner ℝ (hkGradient p x) (hkGradient r x) * hcomplSq
    have hWsq (p : HKSpace d → ℝ) (x : HKSpace d) : ‖W p x‖ ^ 2 =
        lam * (p x)^2 + (1-lam) * ‖hkGradient p x‖^2 := by
      rw [← real_inner_self_eq_norm_sq, hInner]
      have he : fderiv ℝ p x (hkGradient p x) = ‖hkGradient p x‖^2 := by
        have hv : (∑ i : Fin d, (hkGradient p x).ofLp i • EuclideanSpace.single i (1 : ℝ)) =
            hkGradient p x := by
          simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (hkGradient p x)
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
        rw [show fderiv ℝ p x (hkGradient p x) =
          fderiv ℝ p x (∑ i : Fin d, (hkGradient p x).ofLp i • EuclideanSpace.single i 1) from
          congrArg (fderiv ℝ p x) hv.symm]
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        simp [hkGradient, smul_eq_mul, pow_two]
      rw [he]
      ring
    have hWlp (μ : Measure (HKSpace d)) (p : HKSpace d → ℝ) (hp : Measurable p)
        (he : hkEnergySq lam μ p < ∞) : MemLp (W p) 2 μ := by
      have hm := (hWM p hp).stronglyMeasurable.aestronglyMeasurable (μ := μ)
      apply (memLp_norm_rpow_iff (p := 2) (q := 2) hm (by norm_num) (by norm_num)).mp
      have hi : Integrable (fun x => ‖W p x‖ ^ (2 : ℕ)) μ := by
        refine ⟨(by fun_prop), (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
        · exact Filter.Eventually.of_forall (fun x => sq_nonneg ‖W p x‖)
        · simpa only [hWsq, hkEnergySq] using he
      have h2 : (2 : ℝ≥0∞) / 2 = 1 := by
        rw [ENNReal.div_self (by norm_num) (by norm_num)]
      simpa [h2, Real.rpow_natCast] using (memLp_one_iff_integrable.mpr hi)
    have hZ (t : I) : MemLp (W (q t.val)) 2 (κ t) :=
      hWlp (κ t) (q t.val) (hq.1 t.val t.property).1.continuous.measurable (hq.1 t.val t.property).2
    have hWc (p : HKSpace d → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) p) : Continuous (W p) := by
      have hc : Continuous (fderiv ℝ p) := hp.continuous_fderiv (by simp)
      have hgrad : Continuous (hkGradient p) := by
        unfold hkGradient
        apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp
        fun_prop
      exact E.symm.continuous.comp
        ((continuous_const.smul hgrad).prodMk
          (e.continuous.comp (continuous_const.mul hp.continuous)))
    have hWcs (p : HKSpace d → ℝ) (hp : HasCompactSupport p) : HasCompactSupport (W p) := by
      change IsCompact (closure (Function.support (W p)))
      have hpc : IsCompact (closure (Function.support p)) := hp
      apply hpc.of_isClosed_subset isClosed_closure
      apply closure_minimal _ isClosed_closure
      intro x hx
      by_contra h
      have hx0 : p x = 0 := by
        by_contra h0
        exact h (subset_closure h0)
      have hd : fderiv ℝ p x = 0 := by
        by_contra h0
        exact h (tsupport_fderiv_subset ℝ (subset_closure h0))
      have hz : hkGradient p x = 0 := by
        simp [hkGradient, hd, show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl]
      exact hx (by simp [W, hx0, hz])
    have hSlp (μ : Measure (HKSpace d)) [IsFiniteMeasureOnCompacts μ]
        (p : HKSpace d → ℝ) (hp : ContDiff ℝ (⊤ : ℕ∞) p) (hs : HasCompactSupport p) :
        MemLp (W p) 2 μ := (hWc p hp).memLp_of_hasCompactSupport (hWcs p hs)
    have htests : ∃ f : ℕ → HKSpace d → ℝ,
        (∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j) ∧ HasCompactSupport (f j)) ∧
        (∀ (p : HKSpace d → ℝ), ContDiff ℝ (⊤ : ℕ∞) p → HasCompactSupport p →
          ∃ (a : ℕ → ℕ) (C : ℝ), (∀ n x, ‖W (f (a n)) x‖ ≤ C) ∧
            (∀ᵐ x ∂(volume : Measure (HKSpace d)),
              Filter.Tendsto (fun n => W (f (a n)) x) Filter.atTop (nhds (W p x)))) := by
      let μ : Measure (HKSpace d) := volume
      letI : MeasurableSpace.CountablyGenerated (HKSpace d) := BorelSpace.countablyGenerated
      letI : IsSeparable μ := instIsSeparableOfCountablyGeneratedOfSFinite μ
      letI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
      letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
      letI : SecondCountableTopology (Lp (HKSpace (d+1)) 2 μ) := Lp.SecondCountableTopology
      let P := {p : HKSpace d → ℝ // ContDiff ℝ (⊤ : ℕ∞) p ∧ HasCompactSupport p}
      let L : P → Lp (HKSpace (d+1)) 2 μ := fun p => (hSlp μ p.val p.property.1 p.property.2).toLp (W p.val)
      let S (n : ℕ) : Set (Lp (HKSpace (d+1)) 2 μ) :=
        {v | ∃ p : P, (∀ x, ‖W p.val x‖ ≤ (n : ℝ)) ∧ L p = v}
      have hDense (n : ℕ) : ∃ A : Set (S n), A.Countable ∧ Dense A :=
        TopologicalSpace.SeparableSpace.exists_countable_dense
      choose A hAc hAd using hDense
      have hrep (n : ℕ) (v : S n) : ∃ p : P, (∀ x, ‖W p.val x‖ ≤ (n : ℝ)) ∧ L p = v.val := v.property
      choose r hrb hre using hrep
      let D : Set P := ⋃ n, r n '' A n
      have hDc : D.Countable := Set.countable_iUnion (fun n => (hAc n).image (r n))
      let p0 : P := ⟨fun _ => 0, contDiff_const, by simp [HasCompactSupport]⟩
      have hW0 (x : HKSpace d) : ‖W p0.val x‖ = 0 := by
        have he : fderiv ℝ p0.val x = 0 := by simp [p0]
        have hg : hkGradient p0.val x = 0 := by
          simp [hkGradient, he, show (fun _ : Fin d => (0 : ℝ)) = 0 from rfl]
        simp [W, show p0.val x = 0 from rfl, hg]
      have hd0 : D.Nonempty := by
        let v : S 0 := ⟨L p0, p0, fun x => by simp [hW0], rfl⟩
        have hv : v ∈ closure (A 0) := by rw [dense_iff_closure_eq.mp (hAd 0)]; trivial
        obtain ⟨b, hb, _⟩ := Metric.mem_closure_iff.mp hv 1 zero_lt_one
        exact ⟨r 0 b, Set.mem_iUnion.mpr ⟨0, b, hb, rfl⟩⟩
      obtain ⟨F, hF⟩ := hDc.exists_eq_range hd0
      refine ⟨fun n => (F n).val, fun n => (F n).property, ?_⟩
      intro p hpd hps
      have hNs : HasCompactSupport (fun x => ‖W p x‖) := by
        have hEq : Function.support (fun x => ‖W p x‖) = Function.support (W p) := by
          ext x
          simp
        change IsCompact (closure (Function.support (fun x => ‖W p x‖)))
        rw [hEq]
        exact hWcs p hps
      obtain ⟨C, hC⟩ := (hWc p hpd).norm.bddAbove_range_of_hasCompactSupport hNs
      obtain ⟨N, hN⟩ := exists_nat_ge C
      let b : P := ⟨p, hpd, hps⟩
      let v : S N := ⟨L b, b, fun x => (hC ⟨x, rfl⟩).trans hN, rfl⟩
      have hv : v ∈ closure (A N) := by rw [dense_iff_closure_eq.mp (hAd N)]; trivial
      obtain ⟨B, hB, hBlim⟩ := mem_closure_iff_seq_limit.mp hv
      have hbD (n : ℕ) : r N (B n) ∈ D := Set.mem_iUnion.mpr ⟨N, B n, hB n, rfl⟩
      have ha (n : ℕ) : ∃ j : ℕ, F j = r N (B n) := by
        have hn := hbD n
        rwa [hF] at hn
      choose a ha using ha
      have hLlim : Filter.Tendsto (fun n => L (F (a n))) Filter.atTop (nhds (L b)) := by
        simp_rw [ha, hre]
        exact continuous_subtype_val.continuousAt.tendsto.comp hBlim
      have hVlim : TendstoInMeasure μ (fun n => W (F (a n)).val) Filter.atTop (W p) :=
        TendstoInMeasure.congr (fun n => (hSlp μ _ (F (a n)).property.1 (F (a n)).property.2).coeFn_toLp)
          (hSlp μ p hpd hps).coeFn_toLp (tendstoInMeasure_of_tendsto_Lp hLlim)
      obtain ⟨k, _, hk⟩ := hVlim.exists_seq_tendsto_ae
      refine ⟨fun n => a (k n), N, ?_, hk⟩
      intro n x
      change ‖W (F (a (k n))).val x‖ ≤ (N : ℝ)
      rw [ha]
      exact hrb N (B (k n)) x
    obtain ⟨f, hf, hfd⟩ := htests
    have hGm (j : ℕ) : Measurable (W (f j)) := (hWc (f j) (hf j).1).measurable
    have hG (t : I) (j : ℕ) : MemLp (W (f j)) 2 (κ t) := hSlp (κ t) (f j) (hf j).1 (hf j).2
    have hpair (j : ℕ) : AEMeasurable
        (fun t : I => ∫ x, Inner.inner ℝ (W (q t.val) x) (W (f j) x) ∂(κ t)) ν := by
      let F : ℝ → ℝ := fun t => ∫ x, f j x ∂(K t)
      have hEq := (hq.2.2 (f j) (hf j).1 (hf j).2).2
      have hIn : ∀ᵐ t ∂(volume.restrict I), t ∈ Set.Ioo (0 : ℝ) 1 := by
        have hne (a : ℝ) : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by
          rw [ae_iff]
          simpa using (show (volume : Measure ℝ) {a} = 0 by simp)
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hne 0, hne 1] with t h0 h1 ht
        exact ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
      have hD : ∀ᵐ t ∂ν, deriv F t.val =
          (∫ x, (1 - lam) * fderiv ℝ (f j) x (hkGradient (q t.val) x) ∂(κ t)) +
            (∫ x, lam * f j x * q t.val x ∂(κ t)) := by
        have hDr : ∀ᵐ t ∂(volume.restrict I), deriv F t =
            (∫ x, (1 - lam) * fderiv ℝ (f j) x (hkGradient (q t) x) ∂(K t)) +
              (∫ x, lam * f j x * q t x ∂(K t)) := by
          filter_upwards [hEq, hIn] with t ht hi
          exact (ht.2.2.hasDerivAt (Icc_mem_nhds hi.1 hi.2)).deriv
        rw [← hmap] at hDr
        exact hcoe.ae_map_iff.mp hDr
      have hm : Measurable (fun t : I => deriv F t.val) :=
        (measurable_deriv F).comp measurable_subtype_coe
      have hi : ∀ᵐ s ∂ν,
          Integrable (fun x => (1 - lam) * fderiv ℝ (f j) x (hkGradient (q s.val) x)) (κ s) ∧
          Integrable (fun x => lam * f j x * q s.val x) (κ s) := by
        have hir : ∀ᵐ s ∂volume.restrict I,
          Integrable (fun x => (1 - lam) * fderiv ℝ (f j) x (hkGradient (q s) x)) (K s) ∧
          Integrable (fun x => lam * f j x * q s x) (K s) :=
          hEq.mono (fun _ hr => ⟨hr.1, hr.2.1⟩)
        rw [← hmap] at hir
        exact hcoe.ae_map_iff.mp hir
      refine hm.aemeasurable.congr ?_
      filter_upwards [hD, hi] with t ht hit
      rw [ht]
      simp_rw [hInner]
      exact (integral_add hit.1 hit.2).symm
    have hspan : ∀ᵐ t ∂ν,
        (hZ t).toLp (W (q t.val)) ∈
          (Submodule.span ℝ (Set.range (fun j : ℕ => (hG t j).toLp (W (f j))))).topologicalClosure := by
      apply Filter.Eventually.of_forall
      intro t
      have htan :=
        PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.paper_c3ab47a9c8b24320b4e5e42219b96daa
          lam hlam0 hlam1 (K t.val) (hK t.val t.property)
      dsimp only [PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.HKH1Pairs,
        PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.HKTangent] at htan
      let p := q t.val
      have hp := hq.1 t.val t.property
      have hpExternal : PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.HKH1
          lam (K t.val) (fun x => p x.val) := by
        exact ⟨p, hp, Filter.Eventually.of_forall (fun _ _ => rfl)⟩
      have hmem : (p, hkGradient p) ∈
          PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.HKH1Pairs
            lam (K t.val) := by
        exact ⟨(fun x => p x.val), hpExternal, p, hp.1,
          Filter.Eventually.of_forall (fun _ _ => rfl), rfl⟩
      have hApprox := (htan hmem).2.2.2
      let μ := κ t
      let S := Submodule.span ℝ (Set.range (fun j : ℕ => (hG t j).toLp (W (f j))))
      have hEL (F : HKSpace d → HKSpace (d + 1)) : eLpNorm F 2 μ =
          (∫⁻ x, ENNReal.ofReal (‖F x‖ ^ 2) ∂μ) ^ (1 / (2 : ℝ)) := by
        rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
        congr 1
        apply lintegral_congr_ae
        exact Filter.Eventually.of_forall (fun x => by
          change ‖F x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖F x‖ ^ (2 : ℕ))
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
          exact ENNReal.rpow_natCast _ 2)
      have hAll (g : HKSpace d → ℝ) (hgd : ContDiff ℝ (⊤ : ℕ∞) g) (hgs : HasCompactSupport g) :
          (hSlp μ g hgd hgs).toLp (W g) ∈ S.topologicalClosure := by
        obtain ⟨a, C, hC, hcv⟩ := hfd g hgd hgs
        have hcv' := (hK t.val t.property).2.1.ae_le hcv
        let F : ℕ → HKSpace d → HKSpace (d+1) := fun n x => W (f (a n)) x - W g x
        have hL : Filter.Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (‖F n x‖ ^ 2) ∂μ)
            Filter.atTop (nhds 0) := by
          rw [← lintegral_zero (μ := μ)]
          apply tendsto_lintegral_of_dominated_convergence
            (fun x => ENNReal.ofReal ((|C| + ‖W g x‖) ^ 2))
          · intro n
            exact (((hGm (a n)).sub (hWc g hgd).measurable).norm.pow_const (2 : ℕ)).ennreal_ofReal
          · intro n
            exact Filter.Eventually.of_forall (fun x => by
              apply ENNReal.ofReal_le_ofReal
              have hle : ‖F n x‖ ≤ |C| + ‖W g x‖ :=
                (norm_sub_le (W (f (a n)) x) (W g x)).trans
                  (add_le_add_left ((hC n x).trans (le_abs_self C)) _)
              exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (abs_nonneg _) (norm_nonneg _))).mpr hle)
          · have hm : MemLp (fun x => |C| + ‖W g x‖) 2 μ := by
              exact (memLp_const |C|).add (hSlp μ g hgd hgs).norm
            have hi := (memLp_norm_rpow_iff (p := 2) (q := 2) hm.aestronglyMeasurable
              (by norm_num) (by norm_num)).mpr hm
            have h2 : (2 : ℝ≥0∞) / 2 = 1 := ENNReal.div_self (by norm_num) (by norm_num)
            have hnorm (x : HKSpace d) : ‖|C| + ‖W g x‖‖ = |C| + ‖W g x‖ :=
              Real.norm_eq_abs _ |>.trans (abs_of_nonneg (add_nonneg (abs_nonneg C) (norm_nonneg _)))
            have hi' : Integrable (fun x => (|C| + ‖W g x‖)^2) μ := by
              apply memLp_one_iff_integrable.mp
              simpa only [h2, hnorm, show (2 : ℝ≥0∞).toReal = (2 : ℕ) from rfl, Real.rpow_natCast] using hi
            exact ((hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
              (fun x => sq_nonneg (|C| + ‖W g x‖)))).mp hi'.hasFiniteIntegral).ne
          · filter_upwards [show ∀ᵐ x ∂μ,
                Filter.Tendsto (fun n => W (f (a n)) x) Filter.atTop (nhds (W g x)) from hcv'] with x hx
            have hh : Filter.Tendsto (fun n => F n x) Filter.atTop (nhds (0 : HKSpace (d+1))) := by
              simpa [F] using hx.sub (show Filter.Tendsto (fun _ : ℕ => W g x) Filter.atTop (nhds (W g x)) from tendsto_const_nhds)
            have hc : Continuous (fun z : HKSpace (d+1) => ENNReal.ofReal (‖z‖ ^ (2 : ℕ))) :=
              ENNReal.continuous_ofReal.comp (by fun_prop)
            simpa using hc.continuousAt.tendsto.comp hh
        have hN : Filter.Tendsto (fun n => eLpNorm (F n) 2 μ) Filter.atTop (nhds 0) := by
          simp_rw [hEL]
          simpa [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
            (ENNReal.continuous_rpow_const (y := 1 / 2)).continuousAt.tendsto.comp hL
        have hT : Filter.Tendsto (fun n => (hG t (a n)).toLp (W (f (a n)))) Filter.atTop
            (nhds ((hSlp μ g hgd hgs).toLp (W g))) := by
          apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ _).mpr
          have hE (n : ℕ) : eLpNorm (⇑((hG t (a n)).toLp (W (f (a n)))) - W g) 2 μ =
              eLpNorm (F n) 2 μ := by
            apply eLpNorm_congr_ae
            filter_upwards [(hG t (a n)).coeFn_toLp] with x hx
            change _ - W g x = W (f (a n)) x - W g x
            rw [hx]
          exact hN.congr' (Filter.Eventually.of_forall (fun n => (hE n).symm))
        exact S.isClosed_topologicalClosure.mem_of_tendsto hT (Filter.Eventually.of_forall
          (fun n => S.le_topologicalClosure (Submodule.subset_span ⟨a n, rfl⟩)))
      change (hZ t).toLp (W p) ∈ (S.topologicalClosure : Set (Lp (HKSpace (d+1)) 2 μ))
      have hcl : closure (S.topologicalClosure : Set (Lp (HKSpace (d+1)) 2 μ)) = S.topologicalClosure :=
        S.isClosed_topologicalClosure.closure_eq
      rw [← hcl]
      apply Metric.mem_closure_iff.mpr
      intro eps heps
      obtain ⟨g, hgd, hgs, he⟩ := hApprox eps heps
      refine ⟨(hSlp μ g hgd hgs).toLp (W g), hAll g hgd hgs, ?_⟩
      rw [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp, hEL]
      have hEq : ∀ x, ‖W p x - W g x‖ ^ 2 =
          lam * (p x - g x)^2 + (1-lam) * ‖hkGradient p x - hkGradient g x‖^2 := by
        intro x
        let v := hkGradient p x - hkGradient g x
        let s := p x - g x
        have hw : W p x - W g x = E.symm (Real.sqrt (1-lam) • v, e (Real.sqrt lam * s)) := by
          dsimp only [W, v, s]
          rw [smul_sub, mul_sub, map_sub, ← map_sub E.symm]
          rfl
        have hn : ‖Real.sqrt (1 - lam) • v‖ ^ 2 = (1 - lam) * ‖v‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hlam1)]
        have hs : (Real.sqrt lam * s) * (Real.sqrt lam * s) = lam * s ^ 2 := by
          calc
            _ = (Real.sqrt lam)^2 * s^2 := by ring
            _ = _ := by rw [Real.sq_sqrt hlam0]
        rw [hw, ← real_inner_self_eq_norm_sq, hsplit, real_inner_self_eq_norm_sq, hn, hs]
        exact add_comm _ _
      change (∫⁻ x, ENNReal.ofReal (lam * (p x - g x)^2 +
        (1-lam) * ‖hkGradient p x - hkGradient g x‖^2) ∂μ) < ENNReal.ofReal (eps^2) at he
      change ((∫⁻ x, ENNReal.ofReal (‖W p x - W g x‖ ^ 2) ∂μ) ^ (1 / (2 : ℝ))).toReal < eps
      simp_rw [hEq]
      have hh := ENNReal.rpow_lt_rpow he (show (0 : ℝ) < 1/2 by norm_num)
      have hr : (ENNReal.ofReal (eps ^ (2 : ℕ))) ^ (1 / (2 : ℝ)) = ENNReal.ofReal eps := by
        calc
          _ = ENNReal.ofReal ((eps ^ (2 : ℕ)) ^ (1 / (2 : ℝ))) :=
            ENNReal.ofReal_rpow_of_nonneg (x := eps ^ (2 : ℕ))
              (p := 1 / (2 : ℝ)) (sq_nonneg eps) (by norm_num)
          _ = _ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq heps.le]
      rw [hr] at hh
      exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hh) (by simp)).mpr hh |>.trans_eq
        (ENNReal.toReal_ofReal heps.le)
    obtain ⟨H, hHm, hH⟩ := hk_reconstruct_countable_slice_field_717bb471 d κ
      (fun t => W (q t.val)) (fun j => W (f j)) hZ hGm hG hpair hspan
    let T : ℝ → I := fun t => if ht : t ∈ I then ⟨t, ht⟩ else ⟨0, by norm_num [I]⟩
    have hT : Measurable T := by
      exact (measurable_id : Measurable (id : I → I)).dite measurable_const measurableSet_Icc
    let u : ℝ → HKSpace d → ℝ := fun t x => e.symm (E (H (T t, x))).2 / Real.sqrt lam
    let w : ℝ → HKSpace d → HKSpace d := fun t x =>
      (Real.sqrt (1-lam))⁻¹ • (E (H (T t, x))).1
    have hJ : Measurable (fun z : ℝ × HKSpace d => E (H (T z.1, z.2))) :=
      E.continuous.measurable.comp (hHm.comp ((hT.comp measurable_fst).prodMk measurable_snd))
    refine ⟨u, w, ?_, ?_, ?_, ?_⟩
    · exact ((e.symm.continuous.measurable.comp hJ.snd).div measurable_const).prodMk
        (measurable_const.smul hJ.fst)
    · rw [← hmap]
      apply hcoe.ae_map_iff.mpr
      filter_upwards [hH] with t ht
      have he : T t.val = t := by simp [T, t.property]
      constructor
      · intro hl
        filter_upwards [ht] with x hx
        change H (t, x) = W (q t.val) x at hx
        simp [u, he, hx, W, Real.sqrt_ne_zero'.mpr hl]
      · intro hl
        filter_upwards [ht] with x hx
        change H (t, x) = W (q t.val) x at hx
        simp [w, he, hx, W, smul_smul, Real.sqrt_ne_zero'.mpr (sub_pos.mpr hl)]
    · intro hl t x
      simp [u, hl]
    · intro hl t x
      simp [w, hl]
  obtain ⟨u, w, hmeas, hae, hu0, hw0⟩ := hversion
  obtain ⟨g, hg, hg0, heg⟩ := henergy
  have hslice : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ x, ENNReal.ofReal (lam * (u t x) ^ 2 + (1 - lam) * ‖w t x‖ ^ 2) ∂(K t)) =
        hkEnergySq lam (K t) (q t) := by
    filter_upwards [hae] with t ht
    apply lintegral_congr_ae
    have h₁ : ∀ᵐ x ∂K t, lam * (u t x) ^ 2 = lam * (q t x) ^ 2 := by
      by_cases hl : 0 < lam
      · filter_upwards [ht.1 hl] with x hx
        rw [hx]
      · simp [show lam = 0 by linarith]
    have h₂ : ∀ᵐ x ∂K t, (1 - lam) * ‖w t x‖ ^ 2 =
        (1 - lam) * ‖hkGradient (q t) x‖ ^ 2 := by
      by_cases hl : lam < 1
      · filter_upwards [ht.2 hl] with x hx
        rw [hx]
      · simp [show lam = 1 by linarith]
    filter_upwards [h₁, h₂] with x hx₁ hx₂
    rw [hx₁, hx₂]
  have haction : (∫⁻ t, (∫⁻ x, ENNReal.ofReal (lam * (u t x) ^ 2 +
      (1 - lam) * ‖w t x‖ ^ 2) ∂(K t)) ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ∞ := by
    have hbound := lintegral_mono_ae (μ := volume.restrict (Set.Icc (0 : ℝ) 1))
      (show ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        (∫⁻ x, ENNReal.ofReal (lam * (u t x) ^ 2 + (1 - lam) * ‖w t x‖ ^ 2) ∂(K t)) ≤
          ENNReal.ofReal (g t) from by
        filter_upwards [hslice, heg] with t he hb
        exact he.trans_le hb)
    have hg_pos : 0 ≤ᶠ[ae (volume.restrict (Set.Icc (0 : ℝ) 1))] g := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
      exact hg0 t ht
    apply lt_of_le_of_lt hbound
    rw [← ofReal_integral_eq_lintegral_ofReal hg hg_pos]
    simp
  refine ⟨u, w, hmeas, haction, hae, hu0, hw0, ?_⟩
  intro hpos
  have hweak : HKWeakEquation lam K u w := by
    refine ⟨hq.2.1, ?_⟩
    intro f hf hs
    obtain ⟨hF, hF'⟩ := hq.2.2 f hf hs
    refine ⟨hF, ?_⟩
    filter_upwards [hF', hae] with t ht he
    dsimp only at ht ⊢
    have hsrc : (fun x => lam * f x * q t x) =ᵐ[K t] (fun x => lam * f x * u t x) := by
      filter_upwards [he.1 hpos] with x hx
      rw [hx]
    have htr : (fun x => (1 - lam) * fderiv ℝ f x (hkGradient (q t) x)) =ᵐ[K t]
        (fun x => (1 - lam) * fderiv ℝ f x (w t x)) := by
      by_cases hl : lam < 1
      · filter_upwards [he.2 hl] with x hx
        rw [hx]
      · simp [show lam = 1 by linarith]
    refine ⟨ht.1.congr htr, ht.2.1.congr hsrc, ?_⟩
    rw [← integral_congr_ae htr, ← integral_congr_ae hsrc]
    exact ht.2.2
  exact hk_center_integrable_probability_source_6c09a4c3 lam hpos hlam1 K κ
    (fun _ => rfl) u w hmeas hweak (by simpa only [sq_abs] using haction)
  /- @proof-region region.target-node.session.04d237a5b54dd3f9 end -/

end

end Statlib.Imported

