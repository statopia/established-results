import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ProvedNodes.Node_1690267435_9f3e896a_5b71aa6d
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ProvedNodes.Node_3264083413_7dfc0e4d_e0728c3d
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ExternalNodes.Node_103826e30030eda123b2

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc



open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem backward_stationary_law_dc17fae5 : ∀ {d : ℕ} (hd : 0 < d)
    (Pi : Measure ℝ) [IsProbabilityMeasure Pi]
    (F : SGDState d × ℝ → SGDState d) (hF : Measurable F)
    (p : ℝ) (hp : 1 < p) (a : SGDState d)
    (rho : ℝ) (hRhoNonneg : 0 ≤ rho) (hRhoLt : rho < 1)
    (hAnchor : Integrable (fun v : ℝ => ‖F (a, v) - a‖ ^ p) Pi)
    (hStep : ∀ z z' : SGDState d,
      Integrable (fun v : ℝ => ‖F (z, v) - F (z', v)‖ ^ p) Pi ∧
        (∫ v, ‖F (z, v) - F (z', v)‖ ^ p ∂Pi) ≤ rho ^ p * ‖z - z'‖ ^ p),
    ∃ pi : ProbabilityMeasure (SGDState d),
      Measure.map F (pi.toMeasure.prod Pi) = pi.toMeasure ∧
      (∀ other : ProbabilityMeasure (SGDState d),
        Measure.map F (other.toMeasure.prod Pi) = other.toMeasure → other = pi) ∧
      Integrable (fun y : SGDState d => ‖y‖ ^ p) pi.toMeasure ∧
      (∀ {Omega : Type*} [MeasurableSpace Omega]
        (P : Measure Omega) [IsProbabilityMeasure P]
        (V : ℕ → Omega → ℝ) (hV : ∀ j : ℕ, Measurable (V j))
        (hIndep : iIndepFun V P)
        (hIdent : ∀ j : ℕ, IdentDistrib (V j) (V 0) P P)
        (hLaw : Measure.map (V 0) P = Pi)
        (z : SGDState d) (f : BoundedContinuousFunction (SGDState d) ℝ),
        let A : ℕ → Omega → SGDState d :=
          Nat.rec (motive := fun _ => Omega → SGDState d) (fun _ => z)
            (fun j prev w => F (prev w, V j w))
        Tendsto (fun n : ℕ => ∫ w, f (A n w) ∂P) atTop
          (𝓝 (∫ y, f y ∂pi.toMeasure))) := by
  /- @proof-region region.target-node.session.20ca9cc12cae882d begin -/
  intro d hd Pi hPi F hF p hp a rho hRhoNonneg hRhoLt hAnchor hStep
  let r : ℝ := (1 + rho) / 2
  have hrPos : 0 < r := by dsimp [r]; linarith
  have hrLt : r < 1 := by dsimp [r]; linarith
  have hRhoLe : rho ≤ r := by dsimp [r]; linarith
  have hp0 : 0 ≤ p := by linarith
  have hStepR (u v : SGDState d) :
      Integrable (fun x : ℝ => ‖F (u, x) - F (v, x)‖ ^ p) Pi ∧
        (∫ x, ‖F (u, x) - F (v, x)‖ ^ p ∂Pi) ≤ r ^ p * ‖u - v‖ ^ p :=
    ⟨(hStep u v).1, (hStep u v).2.trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hRhoNonneg hRhoLe hp0) (by positivity))⟩
  let Q : Measure (ℤ → ℝ) := Measure.infinitePi (fun _ : ℤ => Pi)
  letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let X : ℤ → (ℤ → ℝ) → ℝ := fun j w => w j
  have hX (j : ℤ) : Measurable (X j) := measurable_pi_apply j
  have hXi : iIndepFun X Q :=
    iIndepFun_infinitePi (P := fun _ : ℤ => Pi) (X := fun _ : ℤ => id) (fun _ => measurable_id)
  have hXlaw (j : ℤ) : Measure.map (X j) Q = Pi :=
    Measure.infinitePi_map_eval (fun _ : ℤ => Pi) j
  have hXid (j k : ℤ) : IdentDistrib (X j) (X k) Q Q :=
    ⟨(hX j).aemeasurable, (hX k).aemeasurable, (hXlaw j).trans (hXlaw k).symm⟩
  have hPull (g : ℝ → ℝ) (hg : Measurable g) (j : ℤ) :
      (∫⁻ w, ENNReal.ofReal (g (X j w)) ∂Q) = ∫⁻ x, ENNReal.ofReal (g x) ∂Pi := by
    rw [← lintegral_map hg.ennreal_ofReal (hX j), hXlaw]
  have hAnchorM : Measurable (fun x : ℝ => ‖F (a, x) - a‖ ^ p) :=
    ((hF.comp (measurable_const.prodMk measurable_id)).sub measurable_const).norm.pow_const p
  have hDiffM (u v : SGDState d) : Measurable (fun x : ℝ => ‖F (u, x) - F (v, x)‖ ^ p) :=
    ((hF.comp (measurable_const.prodMk measurable_id)).sub
      (hF.comp (measurable_const.prodMk measurable_id))).norm.pow_const p
  have hAnchorQ : (∫⁻ w, ENNReal.ofReal (‖F (a, X 1 w) - a‖ ^ p) ∂Q) < ∞ := by
    rw [hPull _ hAnchorM 1]
    exact hAnchor.lintegral_lt_top
  have hContractQ (u v : SGDState d) :
      (∫⁻ w, ENNReal.ofReal (‖F (u, X 1 w) - F (v, X 1 w)‖ ^ p) ∂Q) ≤
        ENNReal.ofReal (r ^ p * ‖u - v‖ ^ p) := by
    rw [hPull _ (hDiffM u v) 1,
      ← ofReal_integral_eq_lintegral_ofReal (hStepR u v).1
        (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg _) _))]
    exact ENNReal.ofReal_le_ofReal (hStepR u v).2
  obtain ⟨pi, hStat, hUnique, B, hB, hBlaw, hBconv⟩ :=
    ext_wu_and_shao_2004_remark_1_stationary_law_103826e3 Q X F hX hXi
      (fun j => hXid j 1) hF p a r hp hrPos hrLt hAnchorQ hContractQ
  rw [hXlaw 1] at hStat hUnique
  let W : ℕ → (ℤ → ℝ) → ℝ := fun j => X ((j : ℤ) + 1)
  have hW (j : ℕ) : Measurable (W j) := hX _
  have hWi : iIndepFun W Q := by
    apply iIndepFun.precomp (g := fun j : ℕ => (j : ℤ) + 1) _ hXi
    intro i j hij
    change (i : ℤ) + 1 = (j : ℤ) + 1 at hij
    omega
  let T (n : ℕ) (u : SGDState d) (s : ℕ → ℝ) : SGDState d :=
    Nat.rec (motive := fun _ => SGDState d) u (fun j y => F (y, s j)) n
  have hTzero (u : SGDState d) (s : ℕ → ℝ) : T 0 u s = u := rfl
  have hTsucc (n : ℕ) (u : SGDState d) (s : ℕ → ℝ) :
      T (n + 1) u s = F (T n u s, s n) := rfl
  have hTm (n : ℕ) (u : SGDState d) : Measurable (T n u) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact hF.comp (ih.prodMk (measurable_pi_apply n))
  have hTfold (n : ℕ) (u : SGDState d) (s : ℕ → ℝ) :
      (List.range n).foldl (fun y j => F (y, s j)) u = T n u s := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.foldl_append, hTsucc, ih]; rfl
  have hForward (u v : SGDState d) (n : ℕ) :
      Integrable (fun w => ‖T n u (fun j => W j w) - T n v (fun j => W j w)‖ ^ p) Q ∧
      (∫ w, ‖T n u (fun j => W j w) - T n v (fun j => W j w)‖ ^ p ∂Q) ≤
        r ^ (p * (n : ℝ)) * ‖u - v‖ ^ p := by
    let pairAt : ℕ → (ℤ → ℝ) → SGDState d × SGDState d :=
      Nat.rec (motive := fun _ => (ℤ → ℝ) → SGDState d × SGDState d) (fun _ => (u, v))
        (fun j prev w => (F ((prev w).1, W j w), F ((prev w).2, W j w)))
    have hpair (k : ℕ) (w : ℤ → ℝ) :
        pairAt k w = (T k u (fun j => W j w), T k v (fun j => W j w)) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        change (F ((pairAt k w).1, W k w), F ((pairAt k w).2, W k w)) = _
        rw [ih, hTsucc, hTsucc]
    have hiter := synchronous_moment_iteration_9f3e896a Q Pi F hF p r hp hrPos.le hrLt
      hStepR W hW hWi (fun j => hXid _ _) (hXlaw 1) (fun _ => (u, v)) measurable_const
      (indepFun_const_left (u, v) (fun w j => W j w)) (by simpa using
        (integrable_const (μ := Q) (‖u - v‖ ^ p))) n
    change Integrable (fun w => ‖(pairAt n w).1 - (pairAt n w).2‖ ^ p) Q ∧
      (∫ w, ‖(pairAt n w).1 - (pairAt n w).2‖ ^ p ∂Q) ≤
        (r ^ p) ^ n * (∫ w, ‖u - v‖ ^ p ∂Q) at hiter
    have hpow : r ^ (p * (n : ℝ)) = (r ^ p) ^ n := by
      rw [Real.rpow_mul hrPos.le]; norm_num
    simpa [hpair, hpow] using hiter
  have hpn : ENNReal.ofReal p ≠ 0 := ne_of_gt (by positivity)
  have hDisp : MemLp (fun w => F (a, X 0 w) - a) (ENNReal.ofReal p) Q := by
    have hm : Measurable (fun w => F (a, X 0 w) - a) :=
      (hF.comp (measurable_const.prodMk (hX 0))).sub measurable_const
    have hi : Integrable ((fun v : ℝ => ‖F (a, v) - a‖ ^ p) ∘ X 0) Q :=
      (integrable_map_measure hAnchorM.aestronglyMeasurable (hX 0).aemeasurable).mp
        (by rw [hXlaw]; exact hAnchor)
    apply (integrable_norm_rpow_iff hm.aestronglyMeasurable hpn ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp0] using hi
  have hfoldlCast (w : ℤ → ℝ) (l : List ℕ) (u : SGDState d) :
      ((do let j ← l; pure (j : ℤ)) : List ℤ).foldl (fun y j => F (y, X (j + 1) w)) u =
        l.foldl (fun y j => F (y, W j w)) u := by
    induction l generalizing u with
    | nil => rfl
    | cons j l ih => exact ih (F (u, W j w))
  have hfoldrCast (w : ℤ → ℝ) (l : List ℕ) (u : SGDState d) :
      ((do let j ← l; pure (j : ℤ)) : List ℤ).foldr (fun j y => F (y, X (-j) w)) u =
        l.foldr (fun (j : ℕ) y => F (y, X (-(j : ℤ)) w)) u := by
    induction l with
    | nil => rfl
    | cons j l ih => exact congrArg (fun y => F (y, X (-(j : ℤ)) w)) ih
  obtain ⟨C, hC, hCLp, _, hCconv⟩ :=
    statopia_math_node_3264083413_7dfc0e4d Q Pi X F hX hXi (fun j => hXid j 0)
      (hXlaw 0) hF a p r hp hrPos.le hrLt hDisp
      (by
        dsimp only
        intro u v n hn
        simpa only [hfoldlCast, hTfold] using hForward u v n)
  have hCB : C =ᵐ[Q] B := by
    filter_upwards [(hCconv a).1, (hBconv a).1] with w hw hw'
    exact tendsto_nhds_unique (by simpa only [hfoldrCast] using hw) hw'
  refine ⟨pi, hStat, hUnique, ?_, ?_⟩
  · have hBLp : MemLp B (ENNReal.ofReal p) Q := hCLp.ae_eq hCB
    have hm : Measurable (fun y : SGDState d => ‖y‖ ^ p) := measurable_id.norm.pow_const p
    rw [← hBlaw]
    apply (integrable_map_measure hm.aestronglyMeasurable
      hBLp.1.aemeasurable).mpr
    simpa only [ENNReal.toReal_ofReal hp0] using
      hBLp.integrable_norm_rpow hpn ENNReal.ofReal_ne_top
  · intro Omega mOmega P hP V hV hIndep hIdent hLaw z f
    let U : Omega → (ℕ → ℝ) := fun w j => V j w
    let UQ : (ℤ → ℝ) → (ℕ → ℝ) := fun w j => W j w
    have hVlaw (j : ℕ) : Measure.map (V j) P = Pi := (hIdent j).map_eq.trans hLaw
    have hUlaw : Measure.map U P = Measure.infinitePi (fun _ : ℕ => Pi) := by
      have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hV).mp hIndep
      simpa only [hVlaw] using h
    have hUQlaw : Measure.map UQ Q = Measure.infinitePi (fun _ : ℕ => Pi) := by
      have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hW).mp hWi
      simpa only [W, hXlaw] using h
    have hU : IdentDistrib U UQ P Q :=
      ⟨(measurable_pi_lambda U hV).aemeasurable,
        (measurable_pi_lambda UQ hW).aemeasurable, hUlaw.trans hUQlaw.symm⟩
    have hIntegral (n : ℕ) :
        (∫ w, f (T n z (U w)) ∂P) = ∫ w, f (T n z (UQ w)) ∂Q :=
      (hU.comp (f.continuous.measurable.comp (hTm n z))).integral_eq
    have hLimit : Tendsto (fun n : ℕ => ∫ w, f (T n z (UQ w)) ∂Q) atTop
        (𝓝 (∫ y, f y ∂pi.toMeasure)) := by
      simpa only [hTfold] using (hBconv z).2 f
    dsimp only
    have hRec (n : ℕ) (w : Omega) :
        Nat.rec (motive := fun _ => Omega → SGDState d) (fun _ => z)
          (fun j prev w => F (prev w, V j w)) n w = T n z (U w) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [hTsucc, ← ih]
    simpa only [hRec, hIntegral] using hLimit
  /- @proof-region region.target-node.session.20ca9cc12cae882d end -/

end Statlib.Imported

