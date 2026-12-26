import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Vocabulary
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_2326654982_c143fc4b_f85c432a
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ProvedNodes.Node_3293065900_5c7c233a_e22d6a7b
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ExternalNodes.Node_9d5005413b8045f0a26f
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.ExternalNodes.Node_4e38c0b212aeaf238af1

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
theorem hk_iid_product_curve_89a5f57a : ∀ {d n : ℕ} (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (K : ℝ → Measure (HKSpace d))
    (hK : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → HKModelLaw (K t))
    (q : ℝ → HKSpace d → ℝ) (hq : HKWeakPotential lam K q)
    (henergy : ∃ g : ℝ → ℝ,
      Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      (∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ g t) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        hkEnergySq lam (K t) (q t) ≤ ENNReal.ofReal (g t))),
    let J : HKSample d n → HKSpace (n * d) := fun xs =>
      (EuclideanSpace.equiv (Fin (n * d)) ℝ).symm (fun k : Fin (n * d) =>
        let ij := (finProdFinEquiv (m := n) (n := d)).symm k
        xs ij.1 ij.2)
    let mu : ℝ → Measure (HKSpace (n * d)) := fun t => Measure.map J (hkIIDLaw n (K t))
    let timeSet := Set.Icc (0 : ℝ) 1
    let dt := volume.restrict timeSet
    let energy := fun (rho : Measure (HKSpace (n * d))) (u : HKSpace (n * d) → ℝ)
        (w : HKSpace (n * d) → HKSpace (n * d)) =>
      ∫⁻ x, ENNReal.ofReal (lam * (u x)^2 + (1 - lam) * ‖w x‖^2) ∂rho
    let competitor := fun (path : ℝ → Measure (HKSpace (n * d)))
        (xi : ℝ → HKSpace (n * d) → ℝ) (v : ℝ → HKSpace (n * d) → HKSpace (n * d)) =>
      HKWeakEquation lam path xi v ∧
      (∀ᵐ t ∂dt, energy (path t) (xi t) (v t) < ∞ ∧
        ∀ eps : ℝ≥0∞, 0 < eps → ∃ f : HKSpace (n * d) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          energy (path t) (fun x : HKSpace (n * d) => xi t x - f x)
            (fun x : HKSpace (n * d) => v t x - hkGradient f x) < eps)
    let action := fun (path : ℝ → Measure (HKSpace (n * d)))
        (xi : ℝ → HKSpace (n * d) → ℝ) (v : ℝ → HKSpace (n * d) → HKSpace (n * d)) =>
      ∫⁻ t, energy (path t) (xi t) (v t) ∂dt
    let distSq := fun (rho sigma : Measure (HKSpace (n * d))) =>
      sInf { a : ℝ≥0∞ | ∃ (path : ℝ → Measure (HKSpace (n * d)))
        (u : ℝ → HKSpace (n * d) → ℝ) (w : ℝ → HKSpace (n * d) → HKSpace (n * d)),
        path 0 = rho ∧ path 1 = sigma ∧ competitor path u w ∧ a = action path u w }
    let solves := fun (xi : ℝ → HKSpace (n * d) → ℝ)
        (v : ℝ → HKSpace (n * d) → HKSpace (n * d)) =>
      Measurable (fun z : timeSet × HKSpace (n * d) => (xi z.1.val z.2, v z.1.val z.2)) ∧
      competitor mu xi v ∧ action mu xi v < ∞
    (∀ t : ℝ, t ∈ timeSet → HKModelLaw (mu t)) ∧
    (∃ g : ℝ → ℝ, MemLp g 2 dt ∧ (∀ᵐ t ∂dt, 0 ≤ g t) ∧
      ∀ s t : ℝ, s ∈ timeSet → t ∈ timeSet → s ≤ t →
        distSq (mu s) (mu t) ≤ ENNReal.ofReal ((∫ r in s..t, g r)^2)) ∧
    (∃ (xi : ℝ → HKSpace (n * d) → ℝ) (v : ℝ → HKSpace (n * d) → HKSpace (n * d)),
      solves xi v ∧
      (0 < lam → ∀ᵐ t ∂dt, ∀ᵐ xs ∂(hkIIDLaw n (K t)),
        xi t (J xs) = ∑ i : Fin n, q t (xs i)) ∧
      (lam < 1 → ∀ᵐ t ∂dt, ∀ᵐ xs ∂(hkIIDLaw n (K t)),
        v t (J xs) = J (fun i : Fin n => hkGradient (q t) (xs i)))) := by
  /- @proof-region region.target-node.session.e75eb9b697aa91ea begin -/
  classical
  intro d n hn lam hlam0 hlam1 K hK q hq henergy
  intro J mu timeSet dt energy competitor action distSq solves
  obtain ⟨kappa, hkappa, hkappaK, u, w, huw, hact, hagree, hu0, hw1, hcenter⟩ :=
    hk_active_probability_score_5c7c233a lam hlam0 hlam1 K hK q hq henergy
  let B : HKSpace (n * d) → HKSample d n := fun y i =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j => y (finProdFinEquiv (i, j)))
  let xi : ℝ → HKSpace (n * d) → ℝ := fun t y => ∑ i : Fin n, u t (B y i)
  let v : ℝ → HKSpace (n * d) → HKSpace (n * d) := fun t y => J (fun i => w t (B y i))
  have hweak : HKWeakEquation lam K u w := by
    refine ⟨hq.2.1, ?_⟩
    intro f hf hcf
    obtain ⟨hac, hd⟩ := hq.2.2 f hf hcf
    refine ⟨hac, ?_⟩
    filter_upwards [hd, hagree] with t ht ha
    rcases ht with ⟨htr, hsr, hder⟩
    have et : (fun x => (1 - lam) * fderiv ℝ f x (hkGradient (q t) x)) =ᵐ[K t]
        (fun x => (1 - lam) * fderiv ℝ f x (w t x)) := by
      by_cases h : lam < 1
      · filter_upwards [ha.2 h] with x hx using by rw [hx]
      · have he : lam = 1 := le_antisymm hlam1 (le_of_not_gt h)
        simp [he]
    have es : (fun x => lam * f x * q t x) =ᵐ[K t] (fun x => lam * f x * u t x) := by
      by_cases h : 0 < lam
      · filter_upwards [ha.1 h] with x hx using by rw [hx]
      · have he : lam = 0 := le_antisymm (le_of_not_gt h) hlam0
        simp [he]
    refine ⟨htr.congr et, hsr.congr es, ?_⟩
    rw [← integral_congr_ae et, ← integral_congr_ae es]
    exact hder
  have hweakProd : HKWeakEquation lam mu xi v := by
    letI := hkappa
    exact hk_iid_weak_equation_c143fc4b hn lam hlam0 hlam1 K hK kappa hkappaK
      u w huw.fst huw.snd hweak (by simpa only [sq_abs] using hact)
  have hJ : Measurable J := by
    change Measurable (fun xs : HKSample d n =>
      (EuclideanSpace.measurableEquiv (Fin (n * d))).symm (fun k =>
        xs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
    exact (EuclideanSpace.measurableEquiv _).symm.measurable.comp
      (measurable_pi_lambda _ fun k =>
        (measurable_pi_apply (finProdFinEquiv.symm k).2).comp
          ((EuclideanSpace.measurableEquiv (Fin d)).measurable.comp
            (measurable_pi_apply (finProdFinEquiv.symm k).1)))
  have hB : Measurable B := by
    apply measurable_pi_lambda
    intro i
    change Measurable (fun y : HKSpace (n * d) =>
      (EuclideanSpace.measurableEquiv (Fin d)).symm (fun j => y (finProdFinEquiv (i, j))))
    exact (EuclideanSpace.measurableEquiv _).symm.measurable.comp
      (measurable_pi_lambda _ fun j =>
        (measurable_pi_apply (finProdFinEquiv (i, j))).comp
          (EuclideanSpace.measurableEquiv _).measurable)
  have hBJ (xs : HKSample d n) : B (J xs) = xs := by
    funext i
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    funext j
    change xs ((finProdFinEquiv (m := n) (n := d)).symm (finProdFinEquiv (i, j))).1
      ((finProdFinEquiv (m := n) (n := d)).symm (finProdFinEquiv (i, j))).2 = xs i j
    rw [Equiv.symm_apply_apply]
  have hJB (y : HKSpace (n * d)) : J (B y) = y := by
    apply (EuclideanSpace.equiv (Fin (n * d)) ℝ).injective
    funext k
    change y (finProdFinEquiv (((finProdFinEquiv (m := n) (n := d)).symm k).1,
      ((finProdFinEquiv (m := n) (n := d)).symm k).2)) = y k
    rw [Prod.eta, Equiv.apply_symm_apply]
  let L : HKSample d n ≃L[ℝ] HKSpace (n * d) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := J
        invFun := B
        left_inv := hBJ
        right_inv := hJB
        map_add' := by intro x y; rfl
        map_smul' := by intro c x; rfl }
  have hJvol : Measure.map J (volume : Measure (HKSample d n)) ≪ volume := by
    change Measure.map (⇑L) (volume : Measure (HKSample d n)) ≪ volume
    letI := ContinuousLinearEquiv.isAddHaarMeasure_map (μ := (volume : Measure (HKSample d n))) L
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  have hmarg (t : ℝ) (ht : t ∈ timeSet) (i : Fin n) :
      MeasurePreserving (fun xs : HKSample d n => xs i) (hkIIDLaw n (K t)) (K t) := by
    letI : IsProbabilityMeasure (K t) := (hK t ht).1
    refine ⟨measurable_pi_apply i, ?_⟩
    simpa [hkIIDLaw, Function.eval] using
      (Measure.pi_map_eval (fun _ : Fin n => K t) i)
  have hnorm (xs : HKSample d n) : ‖J xs‖ ^ 2 = ∑ i : Fin n, ‖xs i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [EuclideanSpace.norm_sq_eq (xs _)]
    change (∑ k : Fin (n * d), ‖xs (finProdFinEquiv.symm k).1
      (finProdFinEquiv.symm k).2‖ ^ 2) = ∑ i : Fin n, ∑ j : Fin d, ‖xs i j‖ ^ 2
    exact (Equiv.sum_comp (finProdFinEquiv (m := n) (n := d)).symm
      (fun ij => ‖xs ij.1 ij.2‖ ^ 2)).trans (Fintype.sum_prod_type _)
  have hpiAC (t : ℝ) (ht : t ∈ timeSet) (m : ℕ) :
      hkIIDLaw m (K t) ≪ (volume : Measure (HKSample d m)) := by
    letI : IsProbabilityMeasure (K t) := (hK t ht).1
    simp only [hkIIDLaw, volume_pi]
    induction m with
    | zero =>
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    | succ m ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => HKSpace d) 0
      have h₁ : MeasurePreserving e (Measure.pi (fun _ : Fin (m + 1) => K t))
          ((K t).prod (Measure.pi (fun _ : Fin m => K t))) :=
        measurePreserving_piFinSuccAbove _ 0
      have h₂ : MeasurePreserving e (Measure.pi (fun _ : Fin (m + 1) => volume))
          ((volume : Measure (HKSpace d)).prod (Measure.pi (fun _ : Fin m => volume))) :=
        measurePreserving_piFinSuccAbove _ 0
      have hc := ((hK t ht).2.1.prod ih).map e.symm.measurable
      rw [(MeasurePreserving.symm e h₁).map_eq, (MeasurePreserving.symm e h₂).map_eq] at hc
      exact hc
  have hmodel : ∀ t : ℝ, t ∈ timeSet → HKModelLaw (mu t) := by
    intro t ht
    letI : IsProbabilityMeasure (K t) := (hK t ht).1
    letI : IsProbabilityMeasure (hkIIDLaw n (K t)) := by
      unfold hkIIDLaw
      infer_instance
    refine ⟨Measure.isProbabilityMeasure_map hJ.aemeasurable, ?_, ?_⟩
    · exact ((hpiAC t ht n).map hJ).trans hJvol
    · apply (integrable_map_measure (by fun_prop) hJ.aemeasurable).2
      change Integrable (fun xs => ‖J xs‖ ^ 2) (hkIIDLaw n (K t))
      simp_rw [hnorm]
      exact integrable_finset_sum _ (fun i _ =>
        ((hmarg t ht i).integrable_comp (hK t ht).2.2.aestronglyMeasurable).2
          (hK t ht).2.2)
  refine ⟨hmodel, ?_⟩
  have hprop := (ext_proposition_2_6_4e38c0b2 (n * d) lam hlam0 hlam1 mu hmodel).1
  have htMeas : MeasurableSet timeSet := isClosed_Icc.measurableSet
  have htAE : ∀ᵐ t ∂dt, t ∈ timeSet := ae_restrict_mem htMeas
  let e₁ : ℝ → HKSpace d → ℝ≥0∞ := fun t x =>
    ENNReal.ofReal (lam * (u t x)^2 + (1 - lam) * ‖w t x‖^2)
  have he₁ (t : ℝ) : Measurable (e₁ t) := by
    have hu : Measurable (u t) := huw.fst.comp (measurable_const.prodMk measurable_id)
    have hw : Measurable (w t) := huw.snd.comp (measurable_const.prodMk measurable_id)
    dsimp [e₁]
    fun_prop
  have hbound (t : ℝ) (ht : t ∈ timeSet) : energy (mu t) (xi t) (v t) ≤
      ENNReal.ofReal (n : ℝ) * (∑ _i : Fin n, ∫⁻ x, e₁ t x ∂(K t)) := by
    have hu : Measurable (u t) := huw.fst.comp (measurable_const.prodMk measurable_id)
    have hw : Measurable (w t) := huw.snd.comp (measurable_const.prodMk measurable_id)
    have hxi : Measurable (xi t) :=
      Finset.measurable_sum _ (fun i _ => hu.comp ((measurable_pi_apply i).comp hB))
    have hv : Measurable (v t) := hJ.comp (measurable_pi_lambda _
      (fun i => hw.comp ((measurable_pi_apply i).comp hB)))
    change (∫⁻ y, ENNReal.ofReal (lam * (xi t y)^2 + (1-lam) * ‖v t y‖^2)
      ∂(Measure.map J (hkIIDLaw n (K t)))) ≤ _
    rw [lintegral_map (by fun_prop) hJ]
    calc
      _ ≤ ∫⁻ xs, ENNReal.ofReal (n : ℝ) * (∑ i : Fin n, e₁ t (xs i))
          ∂(hkIIDLaw n (K t)) := by
        apply lintegral_mono
        intro xs
        simp only [xi, v, hBJ, hnorm]
        have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hs : (∑ i : Fin n, u t (xs i))^2 ≤ (n : ℝ) * ∑ i : Fin n, (u t (xs i))^2 := by
          simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
            (fun i => u t (xs i))
        have hv₁ : 0 ≤ ∑ i : Fin n, ‖w t (xs i)‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i : Fin n =>
          lam * (u t (xs i))^2 + (1-lam) * ‖w t (xs i)‖^2)
            (fun _ _ => add_nonneg (mul_nonneg hlam0 (sq_nonneg _))
              (mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg _))),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
        apply ENNReal.ofReal_le_ofReal
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have htr := mul_le_mul_of_nonneg_left
          (show (∑ i : Fin n, ‖w t (xs i)‖^2) ≤ n * ∑ i : Fin n, ‖w t (xs i)‖^2 by
            simpa using mul_le_mul_of_nonneg_right hnR hv₁) (sub_nonneg.mpr hlam1)
        nlinarith only [mul_le_mul_of_nonneg_left hs hlam0, htr]
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        congr 1
        exact (lintegral_finset_sum (μ := hkIIDLaw n (K t))
          (f := fun (i : Fin n) (xs : HKSample d n) => e₁ t (xs i)) Finset.univ
            (fun i _ => (he₁ t).comp (measurable_pi_apply i))).trans
          (Finset.sum_congr rfl (fun i _ => (hmarg t ht i).lintegral_comp (he₁ t)))
  have haction : action mu xi v < ∞ := by
    have hle : ∀ᵐ t ∂dt, energy (mu t) (xi t) (v t) ≤
        (ENNReal.ofReal (n : ℝ) * (n : ℝ≥0∞)) * (∫⁻ x, e₁ t x ∂(K t)) := by
      filter_upwards [htAE] with t ht
      simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hbound t ht
    calc
      action mu xi v ≤ ∫⁻ t, (ENNReal.ofReal (n : ℝ) * (n : ℝ≥0∞)) *
          (∫⁻ x, e₁ t x ∂(K t)) ∂dt := lintegral_mono_ae hle
      _ = (ENNReal.ofReal (n : ℝ) * (n : ℝ≥0∞)) *
          (∫⁻ t, (∫⁻ x, e₁ t x ∂(K t)) ∂dt) := by
        rw [lintegral_const_mul' _ _ (by simp [ENNReal.mul_ne_top])]
      _ < ∞ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)) hact
  let P : Fin n → HKSpace (n * d) →L[ℝ] HKSpace d := fun i =>
    (ContinuousLinearMap.proj i).comp L.symm.toContinuousLinearMap
  let Q : ℝ → HKSpace (n * d) → ℝ := fun t y => ∑ i : Fin n, q t (P i y)
  have hQLip (t : ℝ) (ht : t ∈ timeSet) : LocallyLipschitz (Q t) := by
    have hs (s : Finset (Fin n)) : LocallyLipschitz (fun y => ∑ i ∈ s, q t (P i y)) := by
      induction s using Finset.induction_on with
      | empty =>
        simpa only [Finset.sum_empty] using
          (show LocallyLipschitz (fun _ : HKSpace (n * d) => (0 : ℝ)) from by
            exact (show LipschitzWith 0 (fun _ : HKSpace (n * d) => (0 : ℝ)) from by
              intro x y; simp).locallyLipschitz)
      | insert i s his ih =>
        simp only [Finset.sum_insert his]
        exact ((hq.1 t ht).1.comp (P i).lipschitz.locallyLipschitz).add ih
    exact hs Finset.univ
  have hblock (i : Fin n) (k : Fin (n * d)) : P i (EuclideanSpace.single k (1 : ℝ)) =
      if i = ((finProdFinEquiv (m := n) (n := d)).symm k).1 then
        EuclideanSpace.single ((finProdFinEquiv (m := n) (n := d)).symm k).2 1 else 0 := by
    let ij := (finProdFinEquiv (m := n) (n := d)).symm k
    have hk : finProdFinEquiv ij = k := Equiv.apply_symm_apply _ _
    rw [← hk]
    simp only [Equiv.symm_apply_apply]
    apply (EuclideanSpace.equiv (Fin d) ℝ).injective
    funext j
    by_cases hi : i = ij.1
    · subst i
      simp only [if_pos rfl]
      change (EuclideanSpace.single (finProdFinEquiv ij) (1 : ℝ)) (finProdFinEquiv (ij.1, j)) =
        EuclideanSpace.single ij.2 (1 : ℝ) j
      simp only [EuclideanSpace.single_apply, Equiv.apply_eq_iff_eq]
      have heq : (ij.1, j) = ij ↔ j = ij.2 := by
        constructor
        · exact congrArg Prod.snd
        · intro h
          rw [h]
      simp only [heq]
    · simp only [if_neg hi]
      change (EuclideanSpace.single (finProdFinEquiv ij) (1 : ℝ)) (finProdFinEquiv (i, j)) = 0
      have hne : (i, j) ≠ ij := fun h => hi (congrArg Prod.fst h)
      simp [EuclideanSpace.single_apply, hne]
  have hQgrad (t : ℝ) (y : HKSpace (n * d))
      (hd : ∀ i : Fin n, DifferentiableAt ℝ (q t) (P i y)) :
      hkGradient (Q t) y = J (fun i => hkGradient (q t) (P i y)) := by
    have hD : HasFDerivAt (Q t)
        (∑ i : Fin n, (fderiv ℝ (q t) (P i y)).comp (P i)) y :=
      HasFDerivAt.fun_sum (fun i _ => (hd i).hasFDerivAt.comp y (P i).hasFDerivAt)
    apply (EuclideanSpace.equiv (Fin (n * d)) ℝ).injective
    funext k
    let ij := (finProdFinEquiv (m := n) (n := d)).symm k
    change fderiv ℝ (Q t) y (EuclideanSpace.single k 1) =
      fderiv ℝ (q t) (P ij.1 y) (EuclideanSpace.single ij.2 1)
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, hblock]
    rw [Finset.sum_eq_single ij.1]
    · simp [ij]
    · intro i _ hi
      have hie : i ≠ ((finProdFinEquiv (m := n) (n := d)).symm k).1 := hi
      rw [if_neg hie, map_zero]
    · simp
  have hdiff (t : ℝ) (ht : t ∈ timeSet) :
      ∀ᵐ x ∂(K t), DifferentiableAt ℝ (q t) x := by
    apply (hK t ht).2.1.ae_le
    have hloc (m : ℕ) : ∀ᵐ x ∂(volume : Measure (HKSpace d)),
        x ∈ Metric.ball (0 : HKSpace d) (m : ℝ) → DifferentiableAt ℝ (q t) x := by
      let s := Metric.closedBall (0 : HKSpace d) (m : ℝ)
      obtain ⟨C, hC⟩ := (hq.1 t ht).1.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (ProperSpace.isCompact_closedBall (0 : HKSpace d) (m : ℝ))
      have h := (ae_restrict_iff' (μ := (volume : Measure (HKSpace d)))
        (show MeasurableSet s from Metric.isClosed_closedBall.measurableSet)).1
        (LipschitzOnWith.ae_differentiableWithinAt (s := s) hC Metric.isClosed_closedBall.measurableSet)
      filter_upwards [h] with x hx hmem
      exact (hx (Metric.ball_subset_closedBall hmem)).differentiableAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hmem) Metric.ball_subset_closedBall)
    have hall : ∀ᵐ x ∂(volume : Measure (HKSpace d)), ∀ m : ℕ,
        x ∈ Metric.ball (0 : HKSpace d) (m : ℝ) → DifferentiableAt ℝ (q t) x :=
      ae_all_iff.2 hloc
    filter_upwards [hall] with x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (dist x (0 : HKSpace d))
    exact hx m hm
  let JE : HKSample d n ≃ᵐ HKSpace (n * d) := L.toHomeomorph.toMeasurableEquiv
  have hcoordAE (t : ℝ) (ht : t ∈ timeSet) (p : HKSpace d → Prop)
      (hp : ∀ᵐ x ∂(K t), p x) : ∀ᵐ y ∂(mu t), ∀ i : Fin n, p (P i y) := by
    apply (JE.measurableEmbedding.ae_map_iff).2
    have hh : ∀ᵐ xs ∂(hkIIDLaw n (K t)), ∀ i : Fin n, p (xs i) :=
      ae_all_iff.2 (fun i => (hmarg t ht i).quasiMeasurePreserving.ae hp)
    filter_upwards [hh] with xs hx i
    change p (B (J xs) i)
    rw [hBJ]
    exact hx i
  have hslice : ∀ᵐ t ∂dt, ∫⁻ x, e₁ t x ∂(K t) < ∞ := by
    filter_upwards [htAE, hagree] with t ht ha
    have hs : (fun x => lam * (u t x)^2) =ᵐ[K t] (fun x => lam * (q t x)^2) := by
      by_cases hl : 0 < lam
      · filter_upwards [ha.1 hl] with x hx using by rw [hx]
      · simp [show lam = 0 by linarith]
    have hv : (fun x => (1-lam) * ‖w t x‖^2) =ᵐ[K t]
        (fun x => (1-lam) * ‖hkGradient (q t) x‖^2) := by
      by_cases hl : lam < 1
      · filter_upwards [ha.2 hl] with x hx using by rw [hx]
      · simp [show lam = 1 by linarith]
    have he : e₁ t =ᵐ[K t] (fun x => ENNReal.ofReal
        (lam * (q t x)^2 + (1-lam) * ‖hkGradient (q t) x‖^2)) := by
      filter_upwards [hs, hv] with x hx hx'
      simpa only [e₁] using congrArg ENNReal.ofReal (congrArg₂ (· + ·) hx hx')
    rw [lintegral_congr_ae he]
    exact (hq.1 t ht).2
  have hsolution : ∃ (xi : ℝ → HKSpace (n * d) → ℝ)
      (v : ℝ → HKSpace (n * d) → HKSpace (n * d)),
      solves xi v ∧
      (0 < lam → ∀ᵐ t ∂dt, ∀ᵐ xs ∂(hkIIDLaw n (K t)),
        xi t (J xs) = ∑ i : Fin n, q t (xs i)) ∧
      (lam < 1 → ∀ᵐ t ∂dt, ∀ᵐ xs ∂(hkIIDLaw n (K t)),
        v t (J xs) = J (fun i : Fin n => hkGradient (q t) (xs i))) := by
    refine ⟨xi, v, ?_, ?_, ?_⟩
    · refine ⟨?_, ⟨hweakProd, ?_⟩, ?_⟩
      · have hcoord (i : Fin n) : Measurable (fun z : timeSet × HKSpace (n * d) =>
            (z.1.val, B z.2 i)) :=
          (measurable_subtype_coe.comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp (hB.comp measurable_snd))
        apply Measurable.prodMk
        · change Measurable (fun z : timeSet × HKSpace (n * d) =>
            ∑ i : Fin n, u z.1.val (B z.2 i))
          exact Finset.measurable_sum _ (fun i _ => huw.fst.comp (hcoord i))
        · exact hJ.comp (measurable_pi_lambda _ (fun i => huw.snd.comp (hcoord i)))
      · filter_upwards [htAE, hagree, hslice] with t ht ha he
        have hfin : energy (mu t) (xi t) (v t) < ∞ := by
          apply (hbound t ht).trans_lt
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) he)
        have hS : 0 < lam → xi t =ᵐ[mu t] Q t := by
          intro hl
          filter_upwards [hcoordAE t ht _ (ha.1 hl)] with y hy
          exact Finset.sum_congr rfl (fun i _ => hy i)
        have hV : lam < 1 → v t =ᵐ[mu t] hkGradient (Q t) := by
          intro hl
          filter_upwards [hcoordAE t ht _ (ha.2 hl), hcoordAE t ht _ (hdiff t ht)] with y hy hd
          rw [hQgrad t y hd]
          exact congrArg J (funext hy)
        have hE (a : HKSpace (n * d) → ℝ) (b : HKSpace (n * d) → HKSpace (n * d)) :
            energy (mu t) (fun x => xi t x - a x) (fun x => v t x - b x) =
              energy (mu t) (fun x => Q t x - a x) (fun x => hkGradient (Q t) x - b x) := by
          have hs : ∀ᵐ x ∂(mu t), lam * (xi t x - a x)^2 = lam * (Q t x - a x)^2 := by
            by_cases hl : 0 < lam
            · filter_upwards [hS hl] with x hx using by rw [hx]
            · simp [show lam = 0 by linarith]
          have hv : ∀ᵐ x ∂(mu t), (1-lam) * ‖v t x - b x‖^2 =
              (1-lam) * ‖hkGradient (Q t) x - b x‖^2 := by
            by_cases hl : lam < 1
            · filter_upwards [hV hl] with x hx using by rw [hx]
            · simp [show lam = 1 by linarith]
          apply lintegral_congr_ae
          filter_upwards [hs, hv] with x hx hx'
          exact congrArg ENNReal.ofReal (congrArg₂ (· + ·) hx hx')
        have hQfin : hkEnergySq lam (mu t) (Q t) < ∞ := by
          have h0 := hE (fun _ => 0) (fun _ => 0)
          simp only [sub_zero] at h0
          change energy (mu t) (Q t) (hkGradient (Q t)) < ∞
          exact h0 ▸ hfin
        refine ⟨hfin, ?_⟩
        intro eps heps
        have hmem : (Q t, hkGradient (Q t)) ∈
            PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.HKH1Pairs
              lam (mu t) := by
          refine ⟨fun x => Q t x.val, ?_, ?_⟩
          · exact ⟨Q t, ⟨hQLip t ht, hQfin⟩, Filter.Eventually.of_forall (fun _ _ => rfl)⟩
          · exact ⟨Q t, hQLip t ht, Filter.Eventually.of_forall (fun _ _ => rfl), rfl⟩
        have hh := PaperProofTasks.job_paper_c3ab47a9c8b24320b4e5e42219b96daa.Statlib.Imported.paper_c3ab47a9c8b24320b4e5e42219b96daa
          lam hlam0 hlam1 (mu t) (hmodel t ht) hmem
        have hr : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal (r ^ 2) ≤ eps := by
          by_cases ht : eps = ⊤
          · exact ⟨1, by norm_num, ht ▸ le_top⟩
          · have he : 0 < eps.toReal := ENNReal.toReal_pos (ne_of_gt heps) ht
            refine ⟨Real.sqrt eps.toReal, Real.sqrt_pos.2 he, ?_⟩
            rw [Real.sq_sqrt he.le, ENNReal.ofReal_toReal ht]
        obtain ⟨r, hr, hre⟩ := hr
        obtain ⟨f, hf, hcf, hlt⟩ := hh.2.2.2 r hr
        have hlt' : energy (mu t) (fun x => Q t x - f x)
            (fun x => hkGradient (Q t) x - hkGradient f x) < ENNReal.ofReal (r ^ 2) := hlt
        exact ⟨f, hf, hcf, (hE f (hkGradient f)).trans_lt (hlt'.trans_le hre)⟩
      · exact haction
    · intro hl
      filter_upwards [hagree, ae_restrict_mem htMeas] with t ht htI
      have hall : ∀ᵐ xs ∂(hkIIDLaw n (K t)), ∀ i : Fin n, u t (xs i) = q t (xs i) := by
        rw [ae_all_iff]
        intro i
        exact (hmarg t htI i).quasiMeasurePreserving.ae (ht.1 hl)
      filter_upwards [hall] with xs hx
      simp only [xi, hBJ]
      exact Finset.sum_congr rfl (fun i _ => hx i)
    · intro hl
      filter_upwards [hagree, ae_restrict_mem htMeas] with t ht htI
      have hall : ∀ᵐ xs ∂(hkIIDLaw n (K t)), ∀ i : Fin n,
          w t (xs i) = hkGradient (q t) (xs i) := by
        rw [ae_all_iff]
        intro i
        exact (hmarg t htI i).quasiMeasurePreserving.ae (ht.2 hl)
      filter_upwards [hall] with xs hx
      simp only [v, hBJ]
      exact congrArg J (funext hx)
  exact ⟨hprop.mpr (by obtain ⟨xi, v, hs, _, _⟩ := hsolution; exact ⟨xi, v, hs⟩), hsolution⟩
  /- @proof-region region.target-node.session.e75eb9b697aa91ea end -/

end

end Statlib.Imported

