import Lean
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Vocabulary
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.Base
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_210766458_c3e9b1c0_99dd6868
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_2124685489_dce4b7ba_f942679f
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_3281031546_8ebd3f1c_eb0f6104
import ProverJobs.job_paper_bf7981984b764f51b5f93fb0305e3835.ProvedNodes.Node_4194081485_36bcb506_99991bbf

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
set_option maxHeartbeats 2000000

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
theorem aggregate_logistic_tilt_mean_34aee208 : ∀ (C0 : ℝ) (hC0 : 0 < C0),
    ∃ CM : ℝ, 0 < CM ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (d p k : ℕ) (hd : 1 ≤ d) (hp : 1 ≤ p) (hk : 1 ≤ k)
        (u : Matrix (Fin (p + p)) (Fin d) ℝ)
        (hu : ∀ j : Fin (p + p), (∑ i : Fin d, u j i ^ (2 : ℕ)) = 1)
        (V G : Ω → Support d) (hV : Measurable V) (hG : Measurable G)
        (hLaw : Measure.map G P = standardLaw d) (hIndep : IndepFun V G P)
        (delta kappa : ℝ) (hdelta : 0 ≤ delta) (hkappa : 1 ≤ kappa)
        (a : Fin (p + p) → ℝ) (h sigma : ℝ)
        (hh : 0 < h) (hdelta_h : delta ≤ h) (hsigma : 0 < sigma),
      let dot : Fin (p + p) → Support d → ℝ := fun j x =>
        ∑ i : Fin d, u j i * EuclideanSpace.equiv (Fin d) ℝ x i
      let A : (Fin (p + p) → ℝ) → ℝ → Set (Support d) := fun c t =>
        {x | ∀ j : Fin (p + p), dot j x ≤ c j + t}
      (∀ (c : Fin (p + p) → ℝ) (t : ℝ), 0 < t →
        P.real (V ⁻¹' (A c t \ A c (-t))) ≤ C0 * kappa * (t + delta)) →
      let q : Fin (p + p) → Support d → ℝ := fun j x => (dot j x - a j) / h
      let F : Support d → ℝ := fun x => (1 + ∑ j : Fin (p + p), Real.exp (q j x))⁻¹
      let pi : Fin (p + p) → Support d → ℝ := fun j x => F x * Real.exp (q j x)
      let w : (Fin k → Fin (p + p)) → Support d → Support d → ℝ := fun alpha v g =>
        let x := v + sigma • g
        F x * (∏ i : Fin k, pi (alpha i) x)
      let mass : (Fin k → Fin (p + p)) → Support d → ℝ := fun alpha v =>
        ∫ omegaG : Ω, w alpha v (G omegaG) ∂P
      let tiltedMean : (Fin k → Fin (p + p)) → Support d → Support d := fun alpha v =>
        (mass alpha v)⁻¹ • (∫ omegaG : Ω, w alpha v (G omegaG) • G omegaG ∂P)
      (∫ omegaV : Ω, ∑ alpha : Fin k → Fin (p + p),
        mass alpha (V omegaV) * ‖tiltedMean alpha (V omegaV)‖ ^ (2 : ℕ) ∂P) ≤
        CM * ((k : ℝ) + 1) * h * kappa * L p := by
  /- @proof-region region.target-node.session.7b9e17d2a6a4622e begin -/
  classical
  intro C0 hC0
  refine ⟨12 * Real.exp 1 * C0, by positivity, ?_⟩
  intro Ω _ P _ d p k hd hp hk u hu V G hV hG hLaw hIndep delta kappa hdelta hkappa
  intro a h sigma hh hdelta_h hsigma dot A hShell q F pi w mass tiltedMean
  let j0 : Fin k := ⟨0, by omega⟩
  let D : ℝ := Real.exp 1 * C0 * h * kappa
  have hκ : 0 < kappa := lt_of_lt_of_le zero_lt_one hkappa
  have hD : 0 < D := by dsimp [D]; positivity
  let b (j : Fin (p+p)) (x : Support d) := Real.exp (q j x) / (1 + Real.exp (q j x)) ^ 2
  have henv (z : Support d) :
      (∫ o, F (V o + z) * (1 - F (V o + z)) ∂P) ≤ D ∧
      ∀ j, (∫ o, b j (V o + z) ∂P) ≤ D :=
    translated_logistic_envelope_8ebd3f1c P d (p+p) hd (by omega) u V hV C0 kappa delta
      hC0 hkappa hdelta a h hh hdelta_h hShell z
  let Z : Support d → ℝ := fun g => Finset.univ.sup'
    (show (Finset.univ : Finset (Fin (p+p))).Nonempty from ⟨⟨0, by omega⟩, Finset.mem_univ _⟩)
    (fun j => dot j g ^ 2)
  have hZ : Integrable (Z ∘ G) P ∧ (∫ o, Z (G o) ∂P) ≤ 12 * L p :=
    standard_gaussian_max_projection_sq_c3e9b1c0 P d p G u hd hp hu hG hLaw
  have hleZ (j : Fin (p+p)) (g : Support d) : dot j g ^ 2 ≤ Z g :=
    Finset.le_sup' (fun j => dot j g ^ 2) (Finset.mem_univ j)
  have hZ0 (g : Support d) : 0 ≤ Z g :=
    (sq_nonneg _).trans (hleZ ⟨0, by omega⟩ g)
  have hcDot (j : Fin (p+p)) : Continuous (dot j) := by
    dsimp [dot]
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i))
  have hcZ : Continuous Z := Continuous.finset_sup'_apply _ (fun j _ => (hcDot j).pow 2)
  let den (x : Support d) := 1 + ∑ j : Fin (p+p), Real.exp (q j x)
  have hden (x : Support d) : 1 ≤ den x := by
    dsimp [den]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
  have hden0 (x : Support d) : 0 < den x := zero_lt_one.trans_le (hden x)
  have hface (j : Fin (p+p)) (x : Support d) : 1 + Real.exp (q j x) ≤ den x := by
    exact add_le_add_right (Finset.single_le_sum (fun i _ => (Real.exp_pos (q i x)).le)
      (Finset.mem_univ j)) 1
  have hF (x : Support d) : 0 < F x := inv_pos.mpr (hden0 x)
  have hF1 (x : Support d) : F x ≤ 1 := by
    change (den x)⁻¹ ≤ 1
    simpa using (inv_le_inv₀ (hden0 x) zero_lt_one).2 (hden x)
  have hpi (j : Fin (p+p)) (x : Support d) : 0 < pi j x := mul_pos (hF x) (Real.exp_pos _)
  have hpi1 (j : Fin (p+p)) (x : Support d) : pi j x ≤ 1 := by
    change (den x)⁻¹ * Real.exp (q j x) ≤ 1
    rw [inv_mul_eq_div, div_le_one (hden0 x)]
    linarith [hface j x]
  have hsumPi (x : Support d) : ∑ j, pi j x = 1 - F x := by
    change ∑ j, (den x)⁻¹ * Real.exp (q j x) = 1 - (den x)⁻¹
    rw [← Finset.mul_sum]
    have he : ∑ j, Real.exp (q j x) = den x - 1 := by simp [den]
    rw [he, mul_sub, inv_mul_cancel₀ (hden0 x).ne', mul_one]
  have hw0 (α : Fin k → Fin (p+p)) (v g : Support d) : 0 < w α v g := by
    exact mul_pos (hF _) (Finset.prod_pos fun i _ => hpi _ _)
  have hwDom (α : Fin k → Fin (p+p)) (v g : Support d) :
      w α v g ≤ b (α j0) (v + sigma • g) := by
    let x := v + sigma • g
    have he : (∏ i : Fin k, pi (α i) x) ≤ pi (α j0) x := by
      rw [← Finset.prod_erase_mul Finset.univ (fun i => pi (α i) x) (Finset.mem_univ j0)]
      have hhprod : (∏ i ∈ Finset.univ.erase j0, pi (α i) x) ≤ (∏ _i ∈ Finset.univ.erase j0, (1 : ℝ)) :=
        Finset.prod_le_prod (fun i _ => (hpi _ _).le) (fun i _ => hpi1 _ _)
      rw [Finset.prod_const_one] at hhprod
      simpa using mul_le_mul_of_nonneg_right hhprod (hpi (α j0) x).le
    refine (mul_le_mul_of_nonneg_left he (hF x).le).trans ?_
    have hrec : F x ≤ (1 + Real.exp (q (α j0) x))⁻¹ :=
      (inv_le_inv₀ (hden0 x) (by positivity)).2 (hface _ _)
    change F x * (F x * Real.exp (q (α j0) x)) ≤ b (α j0) x
    rw [← mul_assoc, ← sq]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hF x).le hrec 2) (Real.exp_pos _).le).trans_eq ?_
    simp [b, div_eq_mul_inv, mul_comm, inv_pow]
  have hlogistic (t : ℝ) : Real.exp t / (1 + Real.exp t) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
    nlinarith [Real.exp_pos t, sq_nonneg (Real.exp t)]
  have hw1 (α : Fin k → Fin (p+p)) (v g : Support d) : w α v g ≤ 1 :=
    (hwDom α v g).trans (hlogistic _).2
  have hwSum (v g : Support d) : (∑ α, w α v g) = F (v + sigma • g) * (1 - F (v + sigma • g)) ^ k := by
    change (∑ α : Fin k → Fin (p+p), F _ * ∏ i : Fin k, pi (α i) _) = _
    rw [← Finset.mul_sum, ← Fintype.sum_pow (fun j => pi j (v + sigma • g)) k, hsumPi]
  have hcq (j : Fin (p+p)) : Continuous (q j) := ((hcDot j).sub continuous_const).div_const h
  have hcF : Continuous F := by
    change Continuous (fun x => (den x)⁻¹)
    exact (continuous_const.add (continuous_finset_sum _ fun j _ => Real.continuous_exp.comp (hcq j))).inv₀
      (fun x => (hden0 x).ne')
  have hcp (j : Fin (p+p)) : Continuous (pi j) := hcF.mul (Real.continuous_exp.comp (hcq j))
  have hcw (α : Fin k → Fin (p+p)) : Continuous (Function.uncurry (w α)) := by
    as_aux_lemma =>
      let T : Support d × Support d → Support d := fun z => z.1 + sigma • z.2
      have hT : Continuous T := continuous_fst.add (continuous_const.smul continuous_snd)
      change Continuous (fun z => F (T z) * ∏ i : Fin k, pi (α i) (T z))
      exact (hcF.comp hT).mul (continuous_finset_prod _ (fun i _ => (hcp (α i)).comp hT))
  have hIntBdd {f : Ω → ℝ} (hf : Measurable f) (c : ℝ)
      (hfc : ∀ x, 0 ≤ f x ∧ f x ≤ c) : Integrable f P := by
    have hf' : AEStronglyMeasurable f P := hf.aestronglyMeasurable
    refine Integrable.of_bound hf' c (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfc x).1]
    exact (hfc x).2
  have hmW (α : Fin k → Fin (p+p)) (v : Support d) : Measurable (fun o => w α v (G o)) := by
    have hm : Measurable (fun o : Ω => (v, G o)) := measurable_const.prodMk hG
    have hm' : Measurable (Function.uncurry (w α)) := (hcw α).measurable
    change Measurable (Function.uncurry (w α) ∘ (fun o : Ω => (v, G o)))
    exact hm'.comp hm
  have hiW (α : Fin k → Fin (p+p)) (v : Support d) : Integrable (fun o => w α v (G o)) P :=
    hIntBdd (hmW α v) 1 (fun o => ⟨(hw0 α v (G o)).le, hw1 α v (G o)⟩)
  have hIntPos {f : Ω → ℝ} (hi : Integrable f P) (hp' : ∀ o, 0 < f o) : 0 < ∫ o, f o ∂P := by
    have e : Function.support f = Set.univ := by
      ext o
      exact iff_of_true (hp' o).ne' (Set.mem_univ _)
    have hs : 0 < P (Function.support f) := by rw [e, measure_univ]; exact zero_lt_one
    exact (integral_pos_iff_support_of_nonneg (fun o => (hp' o).le) hi).2 hs
  have hm0 (α : Fin k → Fin (p+p)) (v : Support d) : 0 < mass α v :=
    hIntPos (hiW α v) (fun o => hw0 α v (G o))
  let r (j : Fin (p+p)) : Support d := WithLp.toLp 2 (u j)
  have hr (j : Fin (p+p)) : ‖r j‖ = 1 := by
    have H := EuclideanSpace.norm_sq_eq (r j)
    change ‖r j‖ ^ 2 = ∑ i, ‖u j i‖ ^ 2 at H
    simp only [Real.norm_eq_abs, sq_abs, hu] at H
    nlinarith [norm_nonneg (r j)]
  have hinner (j : Fin (p+p)) (g : Support d) : @inner ℝ (Support d) _ (r j) g = dot j g := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑ i, g.ofLp i * star (u j i)) = ∑ i, u j i * g.ofLp i
    exact Finset.sum_congr rfl (fun i _ => by rw [star_trivial, mul_comm])
  let ell (t : ℝ) := Real.exp t / (1 + Real.exp t) ^ 2
  have hcell : Continuous ell := by
    exact Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2) (fun _ => by positivity)
  have hcb (j : Fin (p+p)) : Continuous (b j) := hcell.comp (hcq j)
  let bm (α : Fin k → Fin (p+p)) (v : Support d) := ∫ o, b (α j0) (v + sigma • G o) ∂P
  let beta (j : Fin (p+p)) (v : Support d) (t : ℝ) := ell ((dot j v + sigma * t - a j) / h)
  have hbeta (j : Fin (p+p)) (v g : Support d) :
      beta j v (@inner ℝ (Support d) _ (r j) g) = b j (v + sigma • g) := by
    rw [hinner]
    change ell ((dot j v + sigma * dot j g - a j) / h) =
      ell ((dot j (v + sigma • g) - a j) / h)
    have he : dot j v + sigma * dot j g = dot j (v + sigma • g) := by
      change (∑ i : Fin d, u j i * v.ofLp i) + sigma * (∑ i : Fin d, u j i * g.ofLp i) =
        ∑ i : Fin d, u j i * (v.ofLp i + sigma * g.ofLp i)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [he]
  have hmWu (α : Fin k → Fin (p+p)) : Measurable (Function.uncurry (w α)) := (hcw α).measurable
  have hOneFace (α : Fin k → Fin (p+p)) (v : Support d) :
      mass α v * ‖tiltedMean α v‖ ^ 2 ≤
        (∫ o, w α v (G o) * dot (α j0) (G o) ^ 2 ∂P) + 2 * mass α v * Real.log (bm α v / mass α v) := by
    have hβc : Continuous (beta (α j0) v) := by
      exact hcell.comp (((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const).div_const h)
    have hm : Measurable (w α v) := by
      change Measurable (Function.uncurry (w α) ∘ (fun g : Support d => (v, g)))
      exact (hmWu α).comp (measurable_const.prodMk measurable_id)
    have hbDom (g : Support d) : w α v g ≤ beta (α j0) v (@inner ℝ (Support d) _ (r (α j0)) g) := by
      rw [hbeta]
      exact hwDom α v g
    have H := single_face_tilted_mean_36bcb506 P d hd G hG hLaw (r (α j0)) (hr _) (beta (α j0) v)
      (w α v) hβc.measurable hm (fun _ => hlogistic _) (fun g => ⟨(hw0 α v g).le, hw1 α v g⟩)
      hbDom (hm0 α v)
    change mass α v * ‖tiltedMean α v‖ ^ 2 ≤
      (∫ o, w α v (G o) * (@inner ℝ (Support d) _ (r (α j0)) (G o)) ^ 2 ∂P) +
        2 * mass α v * Real.log ((∫ o, beta (α j0) v (@inner ℝ (Support d) _ (r (α j0)) (G o)) ∂P) / mass α v) at H
    have hbEq : (∫ o, beta (α j0) v (@inner ℝ (Support d) _ (r (α j0)) (G o)) ∂P) = bm α v :=
      integral_congr_ae (Filter.Eventually.of_forall fun o => hbeta _ _ (G o))
    rw [hbEq] at H
    simpa only [hinner] using H
  let W (x : Support d) := F x * (1 - F x) ^ k
  have hW0 (x : Support d) : 0 ≤ W x := mul_nonneg (hF x).le (pow_nonneg (sub_nonneg.mpr (hF1 x)) _)
  have hWenv (x : Support d) : W x ≤ F x * (1 - F x) := by
    apply mul_le_mul_of_nonneg_left _ (hF x).le
    obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k-1, by omega⟩
    rw [pow_succ]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (hF1 x)) (pow_le_one₀ (sub_nonneg.mpr (hF1 x)) (by linarith [hF x]))
  have hW1 (x : Support d) : W x ≤ 1 := (hWenv x).trans
    (mul_le_one₀ (hF1 x) (sub_nonneg.mpr (hF1 x)) (by linarith [hF x]))
  have hcW : Continuous W := hcF.mul ((continuous_const.sub hcF).pow k)
  let Y (o : Ω × Ω) := V o.1 + sigma • G o.2
  have hmY : Measurable Y := (hV.comp measurable_fst).add (measurable_const.smul (hG.comp measurable_snd))
  have hSwap (K : Ω × Ω → ℝ) (J : Ω → ℝ) (hmK : Measurable K)
      (hiJ : Integrable J P) (hK : ∀ z, 0 ≤ K z ∧ K z ≤ J z.2)
      (hKV : ∀ y, (∫ x, K (x,y) ∂P) ≤ D * J y) :
      Integrable (fun x => ∫ y, K (x,y) ∂P) P ∧
      (∫ x, ∫ y, K (x,y) ∂P ∂P) ≤ D * ∫ y, J y ∂P := by
    have hi : Integrable K (P.prod P) := (hiJ.comp_snd P).mono' hmK.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hK z).1]; exact (hK z).2)
    refine ⟨hi.integral_prod_left, ?_⟩
    have hs : (∫ x, ∫ y, K (x,y) ∂P ∂P) = ∫ y, ∫ x, K (x,y) ∂P ∂P :=
      integral_integral_swap (f := fun x y => K (x,y)) hi
    rw [hs, ← integral_const_mul]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => integral_nonneg fun x => (hK (x,y)).1)
      (hiJ.const_mul D) (Filter.Eventually.of_forall hKV)
  have hEnvW (y : Ω) : (∫ x, W (Y (x,y)) ∂P) ≤ D := by
    have hmE : Measurable (fun x => F (Y (x,y)) * (1 - F (Y (x,y)))) := by
      have hm : Measurable fun x : Ω => Y (x,y) := hmY.comp (measurable_id.prodMk measurable_const)
      have hmf : Measurable fun x => F (Y (x,y)) := hcF.measurable.comp hm
      exact hmf.mul (measurable_const.sub hmf)
    have hiE := hIntBdd hmE 1 (fun x => ⟨mul_nonneg (hF _).le (sub_nonneg.mpr (hF1 _)),
      mul_le_one₀ (hF1 _) (sub_nonneg.mpr (hF1 _)) (by linarith [hF (Y (x,y))])⟩)
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => hW0 (Y (x,y))) hiE
      (Filter.Eventually.of_forall fun x => hWenv (Y (x,y)))).trans (henv (sigma • G y)).1
  let T (x : Ω) := ∫ y, W (Y (x,y)) * Z (G y) ∂P
  have hT : Integrable T P ∧ (∫ x, T x ∂P) ≤ D * (12 * L p) := by
    have hm : Measurable (fun z : Ω × Ω => W (Y z) * Z (G z.2)) := by
      have hm1 : Measurable (fun z => W (Y z)) := hcW.measurable.comp hmY
      have hm2 : Measurable (fun z : Ω × Ω => Z (G z.2)) := (hcZ.measurable.comp hG).comp measurable_snd
      exact hm1.mul hm2
    have H := hSwap (fun z => W (Y z) * Z (G z.2)) (fun y => Z (G y)) hm hZ.1
      (fun z => ⟨mul_nonneg (hW0 _) (hZ0 _), mul_le_of_le_one_left (hZ0 _) (hW1 _)⟩)
      (fun y => by
        change (∫ x, W (Y (x,y)) * Z (G y) ∂P) ≤ D * Z (G y)
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right (hEnvW y) (hZ0 _))
    exact ⟨H.1, H.2.trans (mul_le_mul_of_nonneg_left hZ.2 hD.le)⟩
  let S (x : Ω) := ∑ α, mass α (V x)
  have hSEq (x : Ω) : S x = ∫ y, W (Y (x,y)) ∂P := by
    change (∑ α, ∫ y, w α (V x) (G y) ∂P) = _
    rw [← integral_finset_sum _ (fun α _ => hiW α (V x))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hwSum (V x) (G y))
  have hS : Integrable S P ∧ (∫ x, S x ∂P) ≤ D := by
    have hm : Measurable (fun z => W (Y z)) := hcW.measurable.comp hmY
    have H := hSwap (fun z => W (Y z)) (fun _ => 1) hm (integrable_const 1)
      (fun z => ⟨hW0 _, hW1 _⟩) (fun y => by simpa only [mul_one] using hEnvW y)
    have he : S = fun x => ∫ y, W (Y (x,y)) ∂P := funext hSEq
    rw [he]
    simpa only [integral_const, probReal_univ, one_smul, mul_one] using H
  have hB (α : Fin k → Fin (p+p)) : Integrable (fun x => bm α (V x)) P ∧
      (∫ x, bm α (V x) ∂P) ≤ D := by
    have hm : Measurable (fun z => b (α j0) (Y z)) := (hcb _).measurable.comp hmY
    have H := hSwap (fun z => b (α j0) (Y z)) (fun _ => 1) hm (integrable_const 1)
      (fun z => ⟨(hlogistic _).1, (hlogistic _).2⟩)
      (fun y => by simpa only [mul_one] using (henv (sigma • G y)).2 (α j0))
    simpa only [integral_const, probReal_univ, one_smul, mul_one] using H
  let R (x : Ω) := ∑ α, bm α (V x)
  let N : ℝ := Fintype.card (Fin k → Fin (p+p))
  have hN : N = ((p+p : ℕ) : ℝ) ^ k := by simp [N, Fintype.card_fun, Nat.cast_pow]
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hmR : (1 : ℝ) ≤ ((p+p : ℕ) : ℝ) := by push_cast; linarith
  have hN0 : 0 < N := by rw [hN]; positivity
  have hL : L p = 1 + Real.log (p : ℝ) := by
    unfold L
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hL1 : 1 ≤ L p := by rw [hL]; linarith [Real.log_nonneg hpR]
  have hlogN : Real.log N ≤ (k : ℝ) * L p := by
    rw [hN, Real.log_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he : ((p+p : ℕ) : ℝ) = 2 * (p : ℝ) := by push_cast; ring
    rw [he, Real.log_mul (by norm_num) (by positivity), hL]
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hR : Integrable R P ∧ (∫ x, R x ∂P) ≤ N * D := by
    have hi (α : Fin k → Fin (p+p)) (_ : α ∈ Finset.univ) := (hB α).1
    refine ⟨integrable_finset_sum _ hi, ?_⟩
    change (∫ x, ∑ α, bm α (V x) ∂P) ≤ _
    rw [integral_finset_sum _ hi]
    calc
      _ ≤ ∑ _α : Fin k → Fin (p+p), D := Finset.sum_le_sum fun α _ => (hB α).2
      _ = N * D := by simp [N, nsmul_eq_mul]
  have hTang (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
      s * Real.log (t / s) ≤ s * ((k : ℝ) * L p) + t / N := by
    let rho := t / N / s
    have hρ : 0 < rho := div_pos (div_pos ht hN0) hs
    have he : N * rho = t / s := by dsimp [rho]; field_simp
    have he' : s * rho = t / N := by dsimp [rho]; field_simp
    rw [← he, Real.log_mul hN0.ne' hρ.ne', mul_add, ← he']
    exact add_le_add (mul_le_mul_of_nonneg_left hlogN hs.le)
      (mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hρ).trans (sub_le_self _ zero_le_one)) hs.le)
  have hbm0 (α : Fin k → Fin (p+p)) (v : Support d) : 0 < bm α v := by
    have hm : Measurable (fun o => b (α j0) (v + sigma • G o)) := by
      have hs : Measurable (fun o => v + sigma • G o) := measurable_const.add (measurable_const.smul hG)
      exact (hcb _).measurable.comp hs
    exact hIntPos (hIntBdd hm 1 (fun o => hlogistic _)) (fun o => by dsimp [b]; positivity)
  have hmZ (x : Ω) : Integrable (fun y => W (Y (x,y)) * Z (G y)) P := by
    have hmW' : Measurable (fun y => W (Y (x,y))) := by
      have hmy : Measurable (fun y : Ω => Y (x,y)) := hmY.comp (measurable_const.prodMk measurable_id)
      exact hcW.measurable.comp hmy
    have hm : Measurable (fun y => W (Y (x,y)) * Z (G y)) := hmW'.mul (hcZ.measurable.comp hG)
    exact hZ.1.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 _) (hZ0 _))]
      exact mul_le_of_le_one_left (hZ0 _) (hW1 _))
  have hProj (x : Ω) :
      (∑ α : Fin k → Fin (p+p), ∫ y, w α (V x) (G y) * dot (α j0) (G y) ^ 2 ∂P) ≤ T x := by
    have hi (α : Fin k → Fin (p+p)) (_ : α ∈ Finset.univ) :
        Integrable (fun y => w α (V x) (G y) * dot (α j0) (G y) ^ 2) P := by
      have hm0' : Measurable (fun y => dot (α j0) (G y) ^ 2) := ((hcDot _).measurable.comp hG).pow_const 2
      have hm := (hmW α (V x)).mul hm0'
      exact hZ.1.mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw0 α (V x) (G y)).le (sq_nonneg _))]
        exact (mul_le_of_le_one_left (sq_nonneg _) (hw1 α (V x) (G y))).trans (hleZ _ _))
    rw [← integral_finset_sum _ hi]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => Finset.sum_nonneg fun α _ =>
      mul_nonneg (hw0 α (V x) (G y)).le (sq_nonneg _)) (hmZ x) (Filter.Eventually.of_forall fun y => ?_)
    change (∑ α, w α (V x) (G y) * dot (α j0) (G y) ^ 2) ≤ W (Y (x,y)) * Z (G y)
    have he : (∑ α, w α (V x) (G y)) = W (Y (x,y)) := hwSum (V x) (G y)
    rw [← he, Finset.sum_mul]
    exact Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (hleZ _ _) (hw0 α (V x) (G y)).le
  let c : ℝ := (k : ℝ) * L p
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (by linarith)
  have hpoint (x : Ω) : (∑ α, mass α (V x) * ‖tiltedMean α (V x)‖ ^ 2) ≤
      T x + 2 * (S x * c + R x / N) := by
    calc
      _ ≤ ∑ α : Fin k → Fin (p+p),
          ((∫ y, w α (V x) (G y) * dot (α j0) (G y) ^ 2 ∂P) +
            2 * (mass α (V x) * c + bm α (V x) / N)) := by
        apply Finset.sum_le_sum
        intro α _
        have hs := hTang _ _ (hm0 α (V x)) (hbm0 α (V x))
        have hh' := hOneFace α (V x)
        linarith
      _ = (∑ α : Fin k → Fin (p+p), ∫ y, w α (V x) (G y) * dot (α j0) (G y) ^ 2 ∂P) +
          2 * (S x * c + R x / N) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.sum_mul, ← Finset.sum_div]
      _ ≤ _ := add_le_add_left (hProj x) _
  have hiS := hS.1.mul_const c
  have hiR := hR.1.div_const N
  have hiSR : Integrable (fun x => 2 * (S x * c + R x / N)) P := (hiS.add hiR).const_mul (2 : ℝ)
  have hmain : (∫ x, ∑ α, mass α (V x) * ‖tiltedMean α (V x)‖ ^ 2 ∂P) ≤
      (∫ x, T x ∂P) + 2 * ((∫ x, S x ∂P) * c + (∫ x, R x ∂P) / N) := by
    calc
      _ ≤ ∫ x, T x + 2 * (S x * c + R x / N) ∂P :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun α _ =>
          mul_nonneg (hm0 α (V x)).le (sq_nonneg _)) (hT.1.add hiSR) (Filter.Eventually.of_forall hpoint)
      _ = _ := by
        rw [integral_add hT.1 hiSR, integral_const_mul, integral_add hiS hiR,
          integral_mul_const, integral_div]
  have hRdiv : (∫ x, R x ∂P) / N ≤ D := (div_le_iff₀ hN0).2 (by simpa only [mul_comm] using hR.2)
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  calc
    _ ≤ D * (12 * L p) + 2 * (D * c + D) :=
      hmain.trans (add_le_add hT.2 (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hS.2 hc0) hRdiv) (by norm_num)))
    _ ≤ D * (12 * ((k : ℝ) + 1) * L p) := by
      have hh' : 1 ≤ (k : ℝ) * L p := by
        calc
          1 ≤ L p := hL1
          _ = 1 * L p := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hkR (by linarith)
      calc
        _ = D * (12 * L p + 2 * (c + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by dsimp [c]; linarith) hD.le
    _ = _ := by dsimp [D]; ring
  /- @proof-region region.target-node.session.7b9e17d2a6a4622e end -/

end

end Statlib.Imported

