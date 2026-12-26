import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_750965683_975f9e1c_8b976585

namespace PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix
open LogisticMatrix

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.LogisticMatrix then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.LogisticMatrix))
open _root_.PaperProofTasks.job_paper_bf7981984b764f51b5f93fb0305e3835.Statlib.Imported.LogisticMatrix

set_option autoImplicit false in
theorem translated_logistic_envelope_8ebd3f1c : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d m : ℕ) (hd : 1 ≤ d) (hm : 1 ≤ m)
    (u : Matrix (Fin m) (Fin d) ℝ) (V : Ω → Support d) (hV : Measurable V)
    (C0 kappa delta : ℝ) (hC0 : 0 < C0) (hkappa : 1 ≤ kappa) (hdelta : 0 ≤ delta)
    (a : Fin m → ℝ) (h : ℝ) (hh : 0 < h) (hdelta_h : delta ≤ h),
    let dot : Fin m → Support d → ℝ := fun j x =>
      ∑ i : Fin d, u j i * EuclideanSpace.equiv (Fin d) ℝ x i
    let A : (Fin m → ℝ) → ℝ → Set (Support d) := fun c t =>
      {x | ∀ j : Fin m, dot j x ≤ c j + t}
    (∀ (c : Fin m → ℝ) (t : ℝ), 0 < t →
      P.real (V ⁻¹' (A c t \ A c (-t))) ≤ C0 * kappa * (t + delta)) →
    let q : Fin m → Support d → ℝ := fun j x => (dot j x - a j) / h
    let F : Support d → ℝ := fun x => (1 + ∑ j : Fin m, Real.exp (q j x))⁻¹
    ∀ z : Support d,
      (∫ omega, F (V omega + z) * (1 - F (V omega + z)) ∂P) ≤
        Real.exp 1 * C0 * h * kappa ∧
      (∀ j : Fin m,
        (∫ omega, Real.exp (q j (V omega + z)) /
          (1 + Real.exp (q j (V omega + z))) ^ (2 : ℕ) ∂P) ≤
          Real.exp 1 * C0 * h * kappa) := by
  /- @proof-region region.target-node.session.669aa39c013d4be0 begin -/
  classical
  intro Ω _ P _ d m hd hm u V hV C0 kappa delta hC0 hkappa hdelta a h hh hdelta_h
  intro dot A hshell q F z
  have hdot_add (j : Fin m) (x y : Support d) : dot j (x + y) = dot j x + dot j y := by
    dsimp [dot]
    simp only [mul_add, Finset.sum_add_distrib]
  have hdot (j : Fin m) : Continuous (dot j) := by
    change Continuous (fun x : Support d => ∑ i : Fin d, u j i * EuclideanSpace.equiv (Fin d) ℝ x i)
    fun_prop
  let X := (Fin m → ℝ) × ℝ
  let M : Measure X :=
    (Measure.pi (fun _ : Fin m => expMeasure 1)).prod (gammaMeasure 1 1)
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  letI : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  letI : IsProbabilityMeasure M := by dsimp [M]; infer_instance
  have hmix_bound (b : Fin m → ℝ) :
      let S : Support d → ℝ → ℝ := fun x s =>
        (1 + ∑ j : Fin m, Real.exp ((dot j x - b j - s) / h))⁻¹
      (∫ ω, S (V ω + z) h - S (V ω + z) (-h) ∂P) ≤ C0 * kappa * (h + delta) := by
    let S : Support d → ℝ → ℝ := fun x s =>
      (1 + ∑ j : Fin m, Real.exp ((dot j x - b j - s) / h))⁻¹
    change (∫ ω, S (V ω + z) h - S (V ω + z) (-h) ∂P) ≤ _
    let good : Set X := {w | 0 < w.2 ∧ ∀ i : Fin m, 0 < w.1 i}
    let c : X → Fin m → ℝ := fun w j =>
      if w ∈ good then b j + h * Real.log (w.1 j / w.2) else 0
    have hcoord (i : Fin m) : Measurable (fun w : X => w.1 i) := by
      change Measurable (fun w : (Fin m → ℝ) × ℝ => w.1 i)
      fun_prop
    have hgood : MeasurableSet good := by
      change MeasurableSet ({w : X | 0 < w.2} ∩ {w : X | ∀ i : Fin m, 0 < w.1 i})
      rw [Set.setOf_forall]
      exact (measurableSet_lt measurable_const measurable_snd).inter
        (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hcoord i))
    have hc (j : Fin m) : Measurable (fun w : X => c w j) := by
      exact Measurable.ite hgood
        (measurable_const.add (measurable_const.mul ((hcoord j).div measurable_snd).log))
        measurable_const
    let E (s : ℝ) : Set (Ω × X) := {p | ∀ j : Fin m, dot j (V p.1 + z) ≤ c p.2 j + s}
    have hE (s : ℝ) : MeasurableSet (E s) := by
      dsimp [E]
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        ((hdot j).measurable.comp ((hV.comp measurable_fst).add measurable_const))
        (((hc j).comp measurable_snd).add measurable_const)
    let D := E h \ E (-h)
    let g : Ω × X → ℝ := D.indicator (fun _ => 1)
    have hD : MeasurableSet D := (hE h).diff (hE (-h))
    have hg : Integrable g (P.prod M) := by
      apply (integrable_const (1 : ℝ)).mono' (Measurable.indicator measurable_const hD).aestronglyMeasurable
      exact Filter.Eventually.of_forall fun p => by
        by_cases hp : p ∈ D <;> simp [hp]
    have hleft (ω : Ω) : (∫ w, g (ω, w) ∂M) = S (V ω + z) h - S (V ω + z) (-h) := by
      let B (s : ℝ) : Set X := {w | (ω, w) ∈ E s}
      have hB (s : ℝ) : MeasurableSet (B s) := (hE s).preimage (by fun_prop)
      have hBM (s : ℝ) : M.real (B s) = S (V ω + z) s := by
        have H := logistic_threshold_mixture_975f9e1c d m 1 hd hm (by norm_num) u b h hh
          (fun _ _ => 0) (V ω + z) s
        simpa only [pow_one, Nat.cast_one, S, M, B, E, c, good, Set.mem_setOf_eq] using H.symm
      have hsub : B (-h) ⊆ B h := by
        intro w hw j
        exact le_trans (hw j) (by linarith)
      change (∫ w, (B h \ B (-h)).indicator (fun _ => (1 : ℝ)) w ∂M) = _
      rw [integral_indicator ((hB h).diff (hB (-h))), integral_const, smul_eq_mul, mul_one]
      rw [show (M.restrict (B h \ B (-h))).real Set.univ = M.real (B h \ B (-h)) by
        simp [Measure.real]]
      rw [measureReal_diff hsub (hB (-h)), hBM, hBM]
    have hright (w : X) : (∫ ω, g (ω, w) ∂P) ≤ C0 * kappa * (h + delta) := by
      let T := V ⁻¹' (A (fun j => c w j - dot j z) h \ A (fun j => c w j - dot j z) (-h))
      have hpre (s : ℝ) : (fun ω : Ω => (ω, w)) ⁻¹' E s =
          V ⁻¹' A (fun j => c w j - dot j z) s := by
        ext ω
        change (∀ j, dot j (V ω + z) ≤ c w j + s) ↔
          (∀ j, dot j (V ω) ≤ c w j - dot j z + s)
        simp only [hdot_add]
        exact ⟨fun H j => by linarith [H j], fun H j => by linarith [H j]⟩
      have hT : (fun ω : Ω => (ω, w)) ⁻¹' D = T := by
        simp only [D, T, Set.preimage_diff, hpre]
      have hmT : MeasurableSet T := hT ▸ hD.preimage (by fun_prop)
      have hgT (ω : Ω) : g (ω, w) = T.indicator (fun _ => (1 : ℝ)) ω := by
        have hm : (ω, w) ∈ D ↔ ω ∈ T := by
          change ω ∈ (fun x : Ω => (x, w)) ⁻¹' D ↔ ω ∈ T
          rw [hT]
        by_cases hw : ω ∈ T <;> simp [g, hw, hm]
      simp_rw [hgT]
      rw [integral_indicator hmT, integral_const, smul_eq_mul, mul_one]
      rw [show (P.restrict T).real Set.univ = P.real T by simp [Measure.real]]
      exact hshell _ h hh
    calc
      (∫ ω, S (V ω + z) h - S (V ω + z) (-h) ∂P) = ∫ ω, ∫ w, g (ω, w) ∂M ∂P := by
        simp_rw [hleft]
      _ = ∫ w, ∫ ω, g (ω, w) ∂P ∂M :=
        integral_integral_swap (f := fun ω w => g (ω, w)) hg
      _ ≤ ∫ _ : X, C0 * kappa * (h + delta) ∂M :=
        integral_mono hg.integral_prod_right (integrable_const _) hright
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  let S (b : Fin m → ℝ) (x : Support d) (s : ℝ) : ℝ :=
    (1 + ∑ j : Fin m, Real.exp ((dot j x - b j - s) / h))⁻¹
  have hS_range (b : Fin m → ℝ) (x : Support d) (s : ℝ) :
      0 ≤ S b x s ∧ S b x s ≤ 1 := by
    have H : 0 ≤ ∑ j : Fin m, Real.exp ((dot j x - b j - s) / h) := by positivity
    refine ⟨by dsimp [S]; positivity, ?_⟩
    dsimp [S]
    simpa only [inv_one] using
      (inv_le_inv₀ (show 0 < 1 + ∑ j : Fin m, Real.exp ((dot j x - b j - s) / h) by positivity)
        (show (0 : ℝ) < 1 by norm_num)).2 (by linarith)
  have hS_meas (b : Fin m → ℝ) (s : ℝ) : Measurable (fun ω => S b (V ω + z) s) := by
    apply (measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)).inv
    exact (((((hdot j).measurable.comp (hV.add measurable_const)).sub measurable_const).sub
      measurable_const).div_const h).exp
  have hS_int (b : Fin m → ℝ) (s : ℝ) : Integrable (fun ω => S b (V ω + z) s) P := by
    apply (integrable_const (1 : ℝ)).mono' (hS_meas b s).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hS_range b _ _).1]
      exact (hS_range b _ _).2
  let W (r : ℝ) : ℝ := (1 + r)⁻¹ * (1 - (1 + r)⁻¹)
  have hW (r : ℝ) (hr : 0 ≤ r) : W r = r / (1 + r) ^ 2 := by
    dsimp [W]
    field_simp [show 1 + r ≠ 0 by positivity]
    ring
  have henv_meas (b : Fin m → ℝ) :
      Measurable (fun ω => S b (V ω + z) 0 * (1 - S b (V ω + z) 0)) :=
    (hS_meas b 0).mul (measurable_const.sub (hS_meas b 0))
  have henv_norm (b : Fin m → ℝ) (ω : Ω) :
      ‖S b (V ω + z) 0 * (1 - S b (V ω + z) 0)‖ ≤ 1 := by
    obtain ⟨H0, H1⟩ := hS_range b (V ω + z) 0
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg H0 (sub_nonneg.mpr H1))]
    calc
      _ ≤ S b (V ω + z) 0 * 1 := mul_le_mul_of_nonneg_left (by linarith) H0
      _ ≤ 1 := by simpa using H1
  let e := Real.exp 1
  have he : 0 < e := Real.exp_pos _
  have he2 : 2 ≤ e := by
    dsimp [e]
    linarith only [Real.add_one_le_exp 1]
  have heinv : e⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact (inv_le_inv₀ he (by norm_num)).2 he2
  have hpoint (b : Fin m → ℝ) (x : Support d) :
      S b x 0 * (1 - S b x 0) ≤ (e / 2) * (S b x h - S b x (-h)) := by
    let r := ∑ j : Fin m, Real.exp ((dot j x - b j) / h)
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hs (s : ℝ) : S b x s = (1 + Real.exp (-s / h) * r)⁻¹ := by
      dsimp [S, r]
      rw [Finset.mul_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      rw [← Real.exp_add]
      congr 1
      ring
    have hh1 : h / h = 1 := div_self (ne_of_gt hh)
    have H0 : S b x 0 = (1 + r)⁻¹ := by simp [hs]
    have Hp : S b x h = (1 + e⁻¹ * r)⁻¹ := by
      rw [hs, neg_div, hh1, Real.exp_neg]
    have Hm : S b x (-h) = (1 + e * r)⁻¹ := by
      rw [hs, neg_neg, hh1]
    have hi : 0 < e⁻¹ := inv_pos.mpr he
    let N := (1 - e⁻¹) * r
    have hN : 0 ≤ N := mul_nonneg (by linarith) hr
    have hab : (1 + r) * (1 + e⁻¹ * r) ≤ (1 + r) ^ 2 := by
      rw [pow_two]
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) (by positivity)
      exact mul_le_of_le_one_left hr (by linarith)
    have hac : (1 + r) * (e⁻¹ + r) ≤ (1 + r) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hplus : N / (1 + r) ^ 2 ≤ (1 + e⁻¹ * r)⁻¹ - (1 + r)⁻¹ := by
      calc
        _ ≤ N / ((1 + r) * (1 + e⁻¹ * r)) :=
          div_le_div_of_nonneg_left hN (by positivity) hab
        _ = _ := by
          dsimp [N]
          field_simp [show (1 + r) ≠ 0 by positivity, show (1 + e⁻¹ * r) ≠ 0 by positivity]
          <;> ring
    have hminus : N / (1 + r) ^ 2 ≤ (1 + r)⁻¹ - (1 + e * r)⁻¹ := by
      have H : (1 + e * r)⁻¹ = e⁻¹ / (e⁻¹ + r) := by
        field_simp [ne_of_gt he, show (e⁻¹ + r) ≠ 0 by positivity,
          show (1 + e * r) ≠ 0 by positivity]
        <;> ring
      rw [H]
      calc
        _ ≤ N / ((1 + r) * (e⁻¹ + r)) :=
          div_le_div_of_nonneg_left hN (by positivity) hac
        _ = _ := by
          dsimp [N]
          field_simp [show (1 + r) ≠ 0 by positivity, show (e⁻¹ + r) ≠ 0 by positivity]
          <;> ring
    rw [H0, Hp, Hm]
    change W r ≤ _
    rw [hW r hr]
    have H : e⁻¹ * (r / (1 + r) ^ 2) ≤ N / (1 + r) ^ 2 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr) (by positivity)
    have H' : 2 * (e⁻¹ * (r / (1 + r) ^ 2)) ≤
        (1 + e⁻¹ * r)⁻¹ - (1 + e * r)⁻¹ := by linarith
    calc
      _ = (e / 2) * (2 * (e⁻¹ * (r / (1 + r) ^ 2))) := by
        field_simp [ne_of_gt he, show 1 + r ≠ 0 by positivity] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left H' (by positivity)
  have hbound (b : Fin m → ℝ) :
      (∫ ω, S b (V ω + z) 0 * (1 - S b (V ω + z) 0) ∂P) ≤ e * C0 * h * kappa := by
    have H_int : Integrable (fun ω => S b (V ω + z) 0 * (1 - S b (V ω + z) 0)) P :=
      (integrable_const (1 : ℝ)).mono' (henv_meas b).aestronglyMeasurable
        (Filter.Eventually.of_forall (henv_norm b))
    calc
      _ ≤ ∫ ω, (e / 2) * (S b (V ω + z) h - S b (V ω + z) (-h)) ∂P :=
        integral_mono H_int (((hS_int b h).sub (hS_int b (-h))).const_mul _) (fun ω => hpoint b _)
      _ ≤ (e / 2) * (C0 * kappa * (h + delta)) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hmix_bound b) (by positivity)
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left (show h + delta ≤ 2 * h by linarith)
          (show 0 ≤ (e / 2) * (C0 * kappa) by positivity)
        linarith only [H]
  constructor
  · simpa only [S, F, q, sub_zero, e] using hbound a
  · intro j
    let b (n : ℕ) (i : Fin m) : ℝ := if i = j then a i else a i + h * (n : ℝ)
    let r (x : Support d) : ℝ := Real.exp (q j x)
    let R (x : Support d) : ℝ := ∑ i ∈ (Finset.univ : Finset (Fin m)).erase j, Real.exp (q i x)
    let U (n : ℕ) (x : Support d) : ℝ :=
      ∑ i : Fin m, Real.exp ((dot i x - b n i - 0) / h)
    have hU (n : ℕ) (x : Support d) : U n x = Real.exp (-(n : ℝ)) * R x + r x := by
      dsimp [U]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
      congr 1
      · dsimp [R]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hij := (Finset.mem_erase.mp hi).1
        rw [← Real.exp_add]
        congr 1
        simp only [b, if_neg hij, sub_zero, q]
        field_simp [ne_of_gt hh]
        <;> ring
      · simp [b, r, q]
    have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
    have hUlim (x : Support d) : Filter.Tendsto (fun n => U n x) Filter.atTop (nhds (r x)) := by
      have H : ContinuousAt (fun t : ℝ => t * R x + r x) 0 := by fun_prop
      have H' := H.tendsto.comp hexp
      simpa only [Function.comp_def, zero_mul, zero_add, ← hU] using H'
    let f (n : ℕ) (ω : Ω) : ℝ := S (b n) (V ω + z) 0 * (1 - S (b n) (V ω + z) 0)
    let g (ω : Ω) : ℝ := r (V ω + z) / (1 + r (V ω + z)) ^ 2
    have hlim (ω : Ω) : Filter.Tendsto (fun n => f n ω) Filter.atTop (nhds (g ω)) := by
      let x := V ω + z
      have hr : 0 ≤ r x := (Real.exp_pos _).le
      have H₁ : ContinuousAt (fun t : ℝ => 1 + t) (r x) := by fun_prop
      have H₂ : ContinuousAt (fun t : ℝ => (1 + t)⁻¹) (r x) := H₁.inv₀ (by positivity)
      have H₃ : ContinuousAt W (r x) := H₂.mul (continuous_const.continuousAt.sub H₂)
      change Filter.Tendsto (fun n => W (U n x)) Filter.atTop (nhds (r x / (1 + r x) ^ 2))
      rw [← hW (r x) hr]
      exact H₃.tendsto.comp (hUlim x)
    have H := tendsto_integral_of_dominated_convergence (μ := P) (F := f) (f := g)
      (fun _ => 1) (fun n => (henv_meas (b n)).aestronglyMeasurable) (integrable_const 1)
      (fun n => Filter.Eventually.of_forall (henv_norm (b n))) (Filter.Eventually.of_forall hlim)
    exact le_of_tendsto H (Filter.Eventually.of_forall fun n => hbound (b n))
  /- @proof-region region.target-node.session.669aa39c013d4be0 end -/

end

end Statlib.Imported

