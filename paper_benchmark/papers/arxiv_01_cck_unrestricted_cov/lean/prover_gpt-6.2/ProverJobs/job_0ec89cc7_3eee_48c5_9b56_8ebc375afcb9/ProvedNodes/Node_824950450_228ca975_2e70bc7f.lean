import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_3131276920_f4a8231c_90adde10

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem bernoulli_mask_expectation_has_deriv_at_228ca975 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (X : Fin n → Ω → Fin r → ℝ) (V : Ω → Fin r → ℝ)
    (hX_meas : ∀ i : Fin n, Measurable (X i))
    (hX_bdd : ∀ i : Fin n, ∃ K : ℝ, ∀ᵐ ω ∂P, ‖X i ω‖ ≤ K)
    (hV_meas : Measurable V) (hV_int : Integrable V P)
    (p g d : ℝ → ℝ) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (hp : DifferentiableAt ℝ p t)
    (hg : ContDiffOn ℝ 1 g (Set.Ioo (0 : ℝ) 1))
    (hd : ContDiffOn ℝ 1 d (Set.Ioo (0 : ℝ) 1))
    (B : ℝ → Fin n → Ω → ℝ)
    (hB_meas : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ i : Fin n, Measurable (B u i))
    (hB_values : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ (i : Fin n) (ω : Ω),
      B u i ω = 0 ∨ B u i ω = 1)
    (hB_law : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → ∀ i : Fin n,
      P.real {ω : Ω | B u i ω = 1} = p u)
    (hB_indep : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 → iIndepFun (B u) P)
    (hB_indep_vec : ∀ u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 →
      IndepFun (fun ω : Ω => fun i : Fin n => B u i ω)
        (fun ω : Ω => (V ω, fun i : Fin n => X i ω)) P)
    (f : (Fin r → ℝ) → ℝ) (hf : ContDiff ℝ 1 f)
    (hf_bdd : ∃ K : ℝ, ∀ x : Fin r → ℝ, ‖f x‖ ≤ K)
    (hDf_bdd : ∃ K : ℝ, ∀ x : Fin r → ℝ, ‖fderiv ℝ f x‖ ≤ K),
    let Y : ℝ → Ω → Fin r → ℝ := fun u ω =>
      g u • (∑ i : Fin n, B u i ω • X i ω) + d u • V ω
    let H : Fin n → Ω → Fin r → ℝ := fun i ω =>
      Y t ω - (g t * B t i ω) • X i ω
    HasDerivAt (fun u : ℝ => ∫ ω, f (Y u ω) ∂P)
      (deriv d t * (∫ ω, (fderiv ℝ f (Y t ω)) (V ω) ∂P) +
        ∑ i : Fin n,
          (deriv p t * (∫ ω, f (H i ω + g t • X i ω) - f (H i ω) ∂P) +
            p t * deriv g t *
              (∫ ω, (fderiv ℝ f (H i ω + g t • X i ω)) (X i ω) ∂P))) t := by
  /- @proof-region region.target-node.session.2f29360f25b6bc8c begin -/
  classical
  intro Ω _ P _ n r hn hr X V hX_meas hX_bdd hV_meas hV_int p g d t ht hp hg hd B
    hB_meas hB_values hB_law hB_indep hB_indep_vec f hf hf_bdd hDf_bdd Y H
  let E := Fin r → ℝ
  let M := Fin n → Bool
  let Z : Ω → E × (Fin n → E) := fun ω => (V ω, fun i => X i ω)
  let c : Bool → ℝ := fun b => if b then 1 else 0
  let mask : ℝ → Ω → M := fun u ω i => decide (B u i ω = 1)
  let q : ℝ → Bool → ℝ := fun u b => if b then p u else 1 - p u
  let w : ℝ → M → ℝ := fun u m => ∏ i, q u (m i)
  let S : M → (E × (Fin n → E)) → E := fun m z => ∑ i, c (m i) • z.2 i
  let A : ℝ → M → (E × (Fin n → E)) → E := fun u m z => g u • S m z + d u • z.1
  have hc_mask (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) (i : Fin n) :
      c (mask u ω i) = B u i ω := by
    rcases hB_values u hu i ω with h | h <;> simp [c, mask, h]
  have hZ : Measurable Z := hV_meas.prodMk (measurable_pi_lambda _ hX_meas)
  have hA_eq (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) :
      A u (mask u ω) (Z ω) = Y u ω := by
    simp only [A, S, Z, hc_mask u hu, Y]
  have hXi (i : Fin n) : Integrable (X i) P := by
    obtain ⟨K, hK⟩ := hX_bdd i
    exact Integrable.of_bound (hX_meas i).stronglyMeasurable.aestronglyMeasurable K hK
  have hS_meas (m : M) : Measurable (fun ω => S m (Z ω)) := by
    unfold S Z
    fun_prop
  have hS_int (m : M) : Integrable (fun ω => S m (Z ω)) P :=
    integrable_finset_sum _ (fun i _ => Integrable.smul (c (m i)) (hXi i))
  let F : ℝ → M → ℝ := fun u m => ∫ ω, f (A u m (Z ω)) ∂P
  have hF (m : M) : HasDerivAt (fun u => F u m)
      (∫ ω, fderiv ℝ f (A t m (Z ω)) (deriv g t • S m (Z ω) + deriv d t • V ω) ∂P) t :=
    integral_two_vector_coefficients_has_deriv_at_f4a8231c P r hr
      (fun ω => S m (Z ω)) V (hS_meas m) hV_meas (hS_int m) hV_int
      g d hg hd t ht f hf hf_bdd hDf_bdd
  let C : Bool → Set ℝ := fun b => if b then {1} else {0}
  have hC_meas (b : Bool) : MeasurableSet (C b) := by cases b <;> simp [C]
  have hC_match (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (ω : Ω) (i : Fin n) (b : Bool) :
      (B u i ω ∈ C b) ↔ mask u ω i = b := by
    rcases hB_values u hu i ω with h | h <;> cases b <;> simp [C, mask, h]
  have hC_law (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (i : Fin n) (b : Bool) :
      P.real (B u i ⁻¹' C b) = q u b := by
    cases b with
    | true => exact hB_law u hu i
    | false =>
      have he : B u i ⁻¹' C false = (B u i ⁻¹' C true)ᶜ := by
        ext ω
        rcases hB_values u hu i ω with h | h <;> simp [C, h]
      rw [he, measureReal_compl ((hB_meas u hu i) (hC_meas true))]
      change P.real Set.univ - P.real {ω | B u i ω = 1} = 1 - p u
      rw [hB_law u hu i]
      simp
  let atom : ℝ → M → Set Ω := fun u m => {ω | mask u ω = m}
  let cell : M → Set (Fin n → ℝ) := fun m => ⋂ i, (fun a : Fin n → ℝ => a i) ⁻¹' C (m i)
  have hcell (m : M) : MeasurableSet (cell m) := by
    exact MeasurableSet.iInter (fun i => measurable_pi_apply i (hC_meas (m i)))
  have hatom (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : M) :
      atom u m = (fun ω i => B u i ω) ⁻¹' cell m := by
    ext ω
    simp only [atom, cell, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_iInter, hC_match u hu]
    exact ⟨fun h i => congrFun h i, fun h => funext h⟩
  have hatom_meas (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : M) :
      MeasurableSet (atom u m) := by
    rw [hatom u hu]
    exact measurable_pi_lambda _ (hB_meas u hu) (hcell m)
  have hatom_law (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) (m : M) :
      P.real (atom u m) = w u m := by
    have he : atom u m = ⋂ i ∈ (Finset.univ : Finset (Fin n)), B u i ⁻¹' C (m i) := by
      rw [hatom u hu]
      ext ω
      simp [cell]
    have hi := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hB_indep u hu))
      Finset.univ (sets := fun i => C (m i)) (fun i _ => hC_meas (m i))
    change (P (atom u m)).toReal = w u m
    rw [he, hi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl (fun i _ => hC_law u hu i (m i))
  have hmix (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
      (L : M → E × (Fin n → E) → ℝ)
      (hL : ∀ m, Measurable (L m)) (hLi : ∀ m, Integrable (fun ω => L m (Z ω)) P) :
      (∫ ω, L (mask u ω) (Z ω) ∂P) = ∑ m, w u m * (∫ ω, L m (Z ω) ∂P) := by
    have hpart (ω : Ω) : L (mask u ω) (Z ω) =
        ∑ m, (atom u m).indicator (fun ω => L m (Z ω)) ω := by
      rw [Finset.sum_eq_single (mask u ω)]
      · simp [atom, Set.indicator_of_mem]
      · intro m _ hm
        exact Set.indicator_of_notMem (by exact Ne.symm hm) _
      · simp
    rw [show (fun ω => L (mask u ω) (Z ω)) = _ from funext hpart,
      integral_finset_sum _ (fun m _ => (hLi m).indicator (hatom_meas u hu m))]
    apply Finset.sum_congr rfl
    intro m _
    let I : (Fin n → ℝ) → ℝ := (cell m).indicator (fun _ => 1)
    have hI : Measurable I := measurable_const.indicator (hcell m)
    have hBm : Measurable (fun ω i => B u i ω) := measurable_pi_lambda _ (hB_meas u hu)
    have hind := (hB_indep_vec u hu).comp hI (hL m)
    have hprod := hind.integral_mul_eq_mul_integral
      (hI.comp hBm).stronglyMeasurable.aestronglyMeasurable
      ((hL m).comp hZ).stronglyMeasurable.aestronglyMeasurable
    have hI_eq (ω : Ω) : I (fun i => B u i ω) =
        (atom u m).indicator (fun _ => (1 : ℝ)) ω := by
      by_cases h : ω ∈ atom u m
      · have h' : (fun i => B u i ω) ∈ cell m := by rwa [hatom u hu m] at h
        simp [I, Set.indicator_of_mem, h, h']
      · have h' : (fun i => B u i ω) ∉ cell m := by rwa [hatom u hu m] at h
        simp [I, Set.indicator_of_notMem, h, h']
    have hmul (ω : Ω) : I (fun i => B u i ω) * L m (Z ω) =
        (atom u m).indicator (fun ω => L m (Z ω)) ω := by
      rw [hI_eq]
      by_cases h : ω ∈ atom u m <;> simp [Set.indicator, h]
    change (∫ ω, I (fun i => B u i ω) * L m (Z ω) ∂P) =
      (∫ ω, I (fun i => B u i ω) ∂P) * (∫ ω, L m (Z ω) ∂P) at hprod
    rw [show (∫ ω, I (fun i => B u i ω) ∂P) = w u m by
      simp_rw [hI_eq]
      rw [integral_indicator (hatom_meas u hu m), setIntegral_const, smul_eq_mul, mul_one,
        hatom_law u hu m]] at hprod
    simpa only [hmul] using hprod
  let R : Fin n → M → ℝ := fun i m => ∏ j ∈ Finset.univ.erase i, q t (m j)
  let dq : Bool → ℝ := fun b => if b then deriv p t else -(deriv p t)
  have hq (b : Bool) : HasDerivAt (fun u => q u b) (dq b) t := by
    cases b with
    | true => exact hp.hasDerivAt
    | false => exact hp.hasDerivAt.const_sub 1
  have hw (m : M) : HasDerivAt (fun u => w u m) (∑ i, R i m * dq (m i)) t := by
    simpa only [w, R, smul_eq_mul] using
      (HasDerivAt.fun_finset_prod (u := Finset.univ) (fun i _ => hq (m i)))
  have hw_split (i : Fin n) (m : M) : w t m = q t (m i) * R i m :=
    (Finset.mul_prod_erase Finset.univ (fun j => q t (m j)) (Finset.mem_univ i)).symm
  let K (i : Fin n) := {j : Fin n // j ≠ i} → Bool
  let es (i : Fin n) : M ≃ Bool × K i := Equiv.piSplitAt i (fun _ => Bool)
  let pack (i : Fin n) (b : Bool) (k : K i) : M := (es i).symm (b, k)
  have hp_bit (i : Fin n) (b : Bool) (k : K i) : pack i b k i = b := by
    exact congrArg Prod.fst ((es i).apply_symm_apply (b, k))
  have hp_other (i : Fin n) (b : Bool) (k : K i) (j : Fin n) (hj : j ≠ i) :
      pack i b k j = k ⟨j, hj⟩ := by
    exact congrFun (congrArg Prod.snd ((es i).apply_symm_apply (b, k))) ⟨j, hj⟩
  have hp_update (i : Fin n) (b a : Bool) (k : K i) :
      Function.update (pack i b k) i a = pack i a k := by
    funext j
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, hp_bit]
    · rw [Function.update_of_ne hj, hp_other i b k j hj, hp_other i a k j hj]
  have hp_R (i : Fin n) (k : K i) (b : Bool) : R i (pack i b k) = R i (pack i true k) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    rw [hp_other i b k j hji, hp_other i true k j hji]
  have hsplit (i : Fin n) (L : M → ℝ) :
      ∑ m, L m = ∑ k : K i, (L (pack i true k) + L (pack i false k)) := by
    calc
      ∑ m, L m = ∑ x : Bool × K i, L ((es i).symm x) :=
        Fintype.sum_equiv (es i) L _ (fun m => by simp)
      _ = ∑ b : Bool, ∑ k : K i, L (pack i b k) := Fintype.sum_prod_type _
      _ = _ := by rw [Fintype.sum_bool, Finset.sum_add_distrib]
  have hpair (i : Fin n) (L : M → ℝ) :
      ∑ m, (R i m * dq (m i)) * L m =
        deriv p t * ∑ m, w t m * (L (Function.update m i true) - L (Function.update m i false)) := by
    rw [hsplit i (fun m => (R i m * dq (m i)) * L m),
      hsplit i (fun m => w t m * (L (Function.update m i true) - L (Function.update m i false))),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hp_update, hw_split i, hp_bit, hp_R, q, dq, Bool.false_eq_true, if_false, if_true]
    ring
  have hforce (i : Fin n) (L : M → ℝ) :
      ∑ m, w t m * c (m i) * L m = p t * ∑ m, w t m * L (Function.update m i true) := by
    rw [hsplit i (fun m => w t m * c (m i) * L m),
      hsplit i (fun m => w t m * L (Function.update m i true)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [hp_update, hw_split i, hp_bit, hp_R, q, c, Bool.false_eq_true, if_false, if_true]
    ring
  have hA_cont (u : ℝ) (m : M) : Continuous (A u m) := by
    unfold A S
    fun_prop
  have hf_int (a : Ω → E) (ha : Measurable a) : Integrable (fun ω => f (a ω)) P := by
    obtain ⟨Kf, hKf⟩ := hf_bdd
    exact Integrable.of_bound (hf.continuous.measurable.comp ha).stronglyMeasurable.aestronglyMeasurable
      Kf (Filter.Eventually.of_forall (fun ω => hKf (a ω)))
  have hDf_cont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by decide)
  have hD_int (a v : Ω → E) (ha : Measurable a) (hv : Measurable v) (hvi : Integrable v P) :
      Integrable (fun ω => fderiv ℝ f (a ω) (v ω)) P := by
    obtain ⟨Kd, hKd⟩ := hDf_bdd
    have hm : Measurable (fun ω => fderiv ℝ f (a ω) (v ω)) := by
      fun_prop
    apply (Integrable.smul Kd hvi.norm).mono' hm.stronglyMeasurable.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hKd (a ω)) (norm_nonneg _)))
  have hA_meas (u : ℝ) (m : M) : Measurable (fun ω => A u m (Z ω)) :=
    (hA_cont u m).measurable.comp hZ
  have hA_update (i : Fin n) (m : M) (b : Bool) (z : E × (Fin n → E)) :
      A t (Function.update m i b) z =
        A t m z - (g t * c (m i)) • z.2 i + (g t * c b) • z.2 i := by
    have hsum (m' : M) : S m' z =
        (∑ j ∈ Finset.univ.erase i, c (m' j) • z.2 j) + c (m' i) • z.2 i :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    have hsame : (∑ j ∈ Finset.univ.erase i, c (Function.update m i b j) • z.2 j) =
        ∑ j ∈ Finset.univ.erase i, c (m j) • z.2 j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [A, hsum, hsame, Function.update_self, smul_add, mul_smul]
    abel
  have hH_update (i : Fin n) (ω : Ω) :
      A t (Function.update (mask t ω) i false) (Z ω) = H i ω := by
    simp [hA_update, hA_eq t ht, hc_mask t ht, c, Z, H]
  have hG_update (i : Fin n) (ω : Ω) :
      A t (Function.update (mask t ω) i true) (Z ω) = H i ω + g t • X i ω := by
    simp [hA_update, hA_eq t ht, hc_mask t ht, c, Z, H]
  let IV : M → ℝ := fun m => ∫ ω, fderiv ℝ f (A t m (Z ω)) (V ω) ∂P
  let IX : Fin n → M → ℝ := fun i m => ∫ ω, fderiv ℝ f (A t m (Z ω)) (X i ω) ∂P
  have hIV_m (m : M) : Integrable (fun ω => fderiv ℝ f (A t m (Z ω)) (V ω)) P :=
    hD_int _ _ (hA_meas t m) hV_meas hV_int
  have hIX_m (i : Fin n) (m : M) : Integrable (fun ω => fderiv ℝ f (A t m (Z ω)) (X i ω)) P :=
    hD_int _ _ (hA_meas t m) (hX_meas i) (hXi i)
  have hmF (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
      (∫ ω, f (Y u ω) ∂P) = ∑ m, w u m * F u m := by
    simpa only [hA_eq u hu] using
      hmix u hu (fun m z => f (A u m z))
        (fun m => hf.continuous.measurable.comp (hA_cont u m).measurable)
        (fun m => hf_int _ (hA_meas u m))
  have hmV : (∫ ω, fderiv ℝ f (Y t ω) (V ω) ∂P) = ∑ m, w t m * IV m := by
    simpa only [hA_eq t ht] using
      hmix t ht (fun m z => fderiv ℝ f (A t m z) z.1)
        (fun m => ((hDf_cont.comp (hA_cont t m)).clm_apply continuous_fst).measurable) hIV_m
  have hmX (i : Fin n) :
      (∫ ω, fderiv ℝ f (H i ω + g t • X i ω) (X i ω) ∂P) =
        ∑ m, w t m * IX i (Function.update m i true) := by
    simpa only [hG_update i] using
      hmix t ht (fun m z => fderiv ℝ f (A t (Function.update m i true) z) (z.2 i))
        (fun m => ((hDf_cont.comp (hA_cont t _)).clm_apply
          ((continuous_apply i).comp continuous_snd)).measurable)
        (fun m => hIX_m i (Function.update m i true))
  have hmP (i : Fin n) :
      (∫ ω, f (H i ω + g t • X i ω) - f (H i ω) ∂P) =
        ∑ m, w t m * (F t (Function.update m i true) - F t (Function.update m i false)) := by
    have he (m : M) : (∫ ω, f (A t (Function.update m i true) (Z ω)) -
        f (A t (Function.update m i false) (Z ω)) ∂P) =
          F t (Function.update m i true) - F t (Function.update m i false) :=
      integral_sub (hf_int _ (hA_meas t _)) (hf_int _ (hA_meas t _))
    simpa only [hG_update i, hH_update i, he] using
      hmix t ht (fun m z => f (A t (Function.update m i true) z) - f (A t (Function.update m i false) z))
        (fun m => ((hf.continuous.comp (hA_cont t _)).sub
          (hf.continuous.comp (hA_cont t _))).measurable)
        (fun m => (hf_int _ (hA_meas t _)).sub (hf_int _ (hA_meas t _)))
  have hF' (m : M) : HasDerivAt (fun u => F u m)
      (deriv g t * (∑ i, c (m i) * IX i m) + deriv d t * IV m) t := by
    have hSplit (ω : Ω) :
        fderiv ℝ f (A t m (Z ω)) (deriv g t • S m (Z ω) + deriv d t • V ω) =
          deriv g t * (∑ i, c (m i) * fderiv ℝ f (A t m (Z ω)) (X i ω)) +
          deriv d t * fderiv ℝ f (A t m (Z ω)) (V ω) := by
      simp only [S, Z, map_add, map_smul, map_sum, smul_eq_mul]
    have hIX' (i : Fin n) : Integrable
        (fun ω => c (m i) * fderiv ℝ f (A t m (Z ω)) (X i ω)) P :=
      Integrable.smul (c (m i)) (hIX_m i m)
    have hIXsum : Integrable
        (fun ω => ∑ i, c (m i) * fderiv ℝ f (A t m (Z ω)) (X i ω)) P :=
      integrable_finset_sum _ (fun i _ => hIX' i)
    have he := hF m
    simp_rw [hSplit] at he
    have hleft : Integrable (fun ω => deriv g t *
        ∑ i, c (m i) * fderiv ℝ f (A t m (Z ω)) (X i ω)) P :=
      Integrable.smul (deriv g t) hIXsum
    have hright : Integrable (fun ω => deriv d t * fderiv ℝ f (A t m (Z ω)) (V ω)) P :=
      Integrable.smul (deriv d t) (hIV_m m)
    rw [integral_add hleft hright, integral_const_mul, integral_const_mul,
      integral_finset_sum _ (fun i _ => hIX' i)] at he
    simpa only [integral_const_mul] using he
  have hdMix := HasDerivAt.fun_sum (u := (Finset.univ : Finset M))
    (fun m _ => (hw m).fun_mul (hF' m))
  have hdY := hdMix.congr_of_eventuallyEq (show
      (fun u => ∫ ω, f (Y u ω) ∂P) =ᶠ[nhds t] (fun u => ∑ m, w u m * F u m) from by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact hmF u hu)
  have hWeight : (∑ m, (∑ i, R i m * dq (m i)) * F t m) =
      ∑ i : Fin n, deriv p t * (∫ ω, f (H i ω + g t • X i ω) - f (H i ω) ∂P) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hpair, ← hmP]
  have hAmp : (∑ m, w t m * (deriv g t * (∑ i, c (m i) * IX i m) + deriv d t * IV m)) =
      (∑ i : Fin n, p t * deriv g t *
        (∫ ω, fderiv ℝ f (H i ω + g t • X i ω) (X i ω) ∂P)) +
      deriv d t * (∫ ω, fderiv ℝ f (Y t ω) (V ω) ∂P) := by
    calc
      _ = deriv g t * (∑ m, ∑ i, w t m * c (m i) * IX i m) +
          deriv d t * (∑ m, w t m * IV m) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro m _
        rw [mul_add]
        congr 1
        · simp only [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
        · ring
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [hforce, ← hmX, ← hmV, Finset.mul_sum]
        apply congrArg (fun a : ℝ => a + deriv d t * (∫ ω, fderiv ℝ f (Y t ω) (V ω) ∂P))
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [Finset.sum_add_distrib, hWeight, hAmp] at hdY
  rw [Finset.sum_add_distrib]
  convert hdY using 1 <;> ring
  /- @proof-region region.target-node.session.2f29360f25b6bc8c end -/

end Statlib.Imported

