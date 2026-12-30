import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem dqm_score_centering_c263f9b6 : ∀ {X : Type*} [MeasurableSpace X] {p : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta) (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score),
    ∀ h : Vec p, (∫ x, scoreEval score h x ∂(P theta0 : Measure X)) = 0 := by
  /- @proof-region region.target-node.session.14fee120e00ec96c begin -/
  intro X _ p Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm h
  classical
  let g : Vec p → X → ℝ := fun θ x => Real.sqrt (density θ x)
  let b : X → ℝ := fun x => scoreEval score h x * g theta0 x
  let L : Vec p →L[ℝ] ℝ := ∑ j : Fin p, h j • PiLp.proj 2 (fun _ : Fin p => ℝ) j
  have hL : (L ∘ score) = scoreEval score h := by
    funext x
    simp [L, scoreEval, PiLp.proj, smul_eq_mul]
  have hs₂ : MemLp (scoreEval score h) 2 (P theta0 : Measure X) := by
    rw [← hL]
    exact L.comp_memLp' hscoreL2
  have hs_m : Measurable (scoreEval score h) := by
    rw [← hL]
    exact L.continuous.measurable.comp hscore
  have hg_m (θ) (hθ : θ ∈ Theta) : Measurable (g θ) :=
    (hdensity θ hθ).1.sqrt
  have htransfer (θ) (hθ : θ ∈ Theta) {f : X → ℝ}
      (hf : Integrable f (P θ : Measure X)) : Integrable (fun x => g θ x ^ 2 * f x) mu := by
    obtain ⟨hm, hn, heq⟩ := hdensity θ hθ
    rw [heq] at hf
    have hi := (integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
    apply hi.congr
    filter_upwards [hn] with x hx
    simp [g, ENNReal.toReal_ofReal hx, Real.sq_sqrt hx, smul_eq_mul]
  have hg₂ (θ) (hθ : θ ∈ Theta) : MemLp (g θ) 2 mu := by
    apply (memLp_two_iff_integrable_sq (hg_m θ hθ).aestronglyMeasurable).mpr
    simpa using htransfer θ hθ (integrable_const (1 : ℝ) : Integrable (fun _ : X => (1 : ℝ)) (P θ : Measure X))
  have hb₂ : MemLp b 2 mu := by
    apply (memLp_two_iff_integrable_sq (hs_m.mul (hg_m theta0 hzero)).aestronglyMeasurable).mpr
    have hi := htransfer theta0 hzero ((memLp_two_iff_integrable_sq hs_m.aestronglyMeasurable).mp hs₂)
    simpa [b, mul_pow, mul_comm] using hi
  let G : Vec p → Lp ℝ 2 mu := fun θ => if hθ : θ ∈ Theta then (hg₂ θ hθ).toLp (g θ) else 0
  let B : Lp ℝ 2 mu := hb₂.toLp b
  have hG (θ) (hθ : θ ∈ Theta) : (G θ : X → ℝ) =ᵐ[mu] g θ := by
    simpa only [G, dif_pos hθ] using (hg₂ θ hθ).coeFn_toLp
  have hint (θ) (hθ : θ ∈ Theta) (f : X → ℝ) :
      (∫ x, f x ∂(P θ : Measure X)) = ∫ x, g θ x ^ 2 * f x ∂mu := by
    obtain ⟨hm, hn, heq⟩ := hdensity θ hθ
    rw [heq, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    simp [g, ENNReal.toReal_ofReal hx, Real.sq_sqrt hx, smul_eq_mul]
  have hnorm (θ) (hθ : θ ∈ Theta) : ‖G θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ x, g θ x ^ 2 * (1 : ℝ) ∂mu := by
        apply integral_congr_ae
        filter_upwards [hG θ hθ] with x hx
        rw [hx]
        change g θ x * g θ x = g θ x ^ 2 * 1
        ring
      _ = _ := by rw [← hint θ hθ, integral_const]; simp
  have hmean : inner ℝ (G theta0) B = ∫ x, scoreEval score h x ∂(P theta0 : Measure X) := by
    rw [L2.inner_def, hint theta0 hzero]
    apply integral_congr_ae
    filter_upwards [hG theta0 hzero, hb₂.coeFn_toLp] with x hx hy
    rw [hx, show (B : X → ℝ) x = b x from hy]
    change b x * g theta0 x = _
    dsimp only [b]
    ring
  let v : ℝ → Vec p := fun u => u • h
  let F : ℝ → Lp ℝ 2 mu := fun u => G (theta0 + v u)
  have hv : Continuous v := continuous_id.smul continuous_const
  have hv₀ : Tendsto v (𝓝 0) (𝓝 0) := by simpa [v] using hv.tendsto 0
  have hpath : ∀ᶠ u in 𝓝 (0 : ℝ), theta0 + v u ∈ Theta := by
    have hc : Continuous (fun u => theta0 + v u) := by fun_prop
    have ht : Tendsto (fun u => theta0 + v u) (𝓝 0) (𝓝 theta0) := by
      simpa [v] using hc.tendsto 0
    exact ht.eventually (hopen.mem_nhds hzero)
  have hvw : Tendsto v (𝓝 0) (𝓝[{t : Vec p | theta0 + t ∈ Theta}] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hv₀, hpath⟩
  have hvO : Asymptotics.IsBigO (𝓝 (0 : ℝ)) v (fun u => u) := by
    apply Asymptotics.IsBigO.of_bound ‖h‖
    exact Filter.Eventually.of_forall fun u => by simp [v, norm_smul, mul_comm]
  have hs_smul (u : ℝ) (x : X) : scoreEval score (v u) x = u * scoreEval score h x := by
    simp only [scoreEval, v, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  let R : Vec p → X → ℝ := fun t x => g (theta0 + t) x - g theta0 x -
    (1 / 2 : ℝ) * scoreEval score t x * g theta0 x
  change Asymptotics.IsLittleO (𝓝[{t : Vec p | theta0 + t ∈ Theta}] 0)
    (fun t => (eLpNorm (R t) 2 mu).toReal) (fun t => t) at hdqm
  have hsmall : Asymptotics.IsLittleO (𝓝 (0 : ℝ))
      (fun u => (eLpNorm (R (v u)) 2 mu).toReal) (fun u => u) :=
    (hdqm.comp_tendsto hvw).trans_isBigO hvO
  have hres : ∀ᶠ u in 𝓝 (0 : ℝ), (eLpNorm (R (v u)) 2 mu).toReal =
      ‖F u - G theta0 - u • ((1 / 2 : ℝ) • B)‖ := by
    filter_upwards [hpath] with u hu
    let D : Lp ℝ 2 mu := F u - G theta0
    let C : Lp ℝ 2 mu := (1 / 2 : ℝ) • B
    let E : Lp ℝ 2 mu := D - u • C
    have he : (E : X → ℝ) =ᵐ[mu] R (v u) := by
      filter_upwards [Lp.coeFn_sub D (u • C), Lp.coeFn_sub (F u) (G theta0),
        Lp.coeFn_smul u C, Lp.coeFn_smul (1 / 2 : ℝ) B,
        hG (theta0 + v u) hu, hG theta0 hzero, hb₂.coeFn_toLp] with x hE hD huC hC h1 h0 hB
      change (E : X → ℝ) x = _
      change (E : X → ℝ) x = (D : X → ℝ) x - (↑↑(u • C) : X → ℝ) x at hE
      change (D : X → ℝ) x = (F u : X → ℝ) x - (G theta0 : X → ℝ) x at hD
      change (↑↑(u • C) : X → ℝ) x = u * (C : X → ℝ) x at huC
      change (C : X → ℝ) x = (1 / 2 : ℝ) * (B : X → ℝ) x at hC
      rw [hE, hD, huC, hC, show (F u : X → ℝ) x = _ from h1, h0,
        show (B : X → ℝ) x = b x from hB]
      dsimp only [R, b]
      rw [hs_smul]
      ring
    change (eLpNorm (R (v u)) 2 mu).toReal = ‖E‖
    rw [Lp.norm_def, eLpNorm_congr_ae he]
  have hF0 : F 0 = G theta0 := by simp [F, v]
  have hF : HasDerivAt F ((1 / 2 : ℝ) • B) 0 := by
    apply hasDerivAt_iff_isLittleO.mpr
    rw [hF0]
    simp only [sub_zero]
    apply Asymptotics.IsLittleO.of_bound
    intro c hc
    filter_upwards [hres, hsmall.def hc] with u hu hle
    change ‖F u - G theta0 - u • ((1 / 2 : ℝ) • B)‖ ≤ c * ‖u‖
    rw [hu, Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle
  have hconst : HasDerivAt (fun u => ‖F u‖ ^ 2) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hpath] with u hu
    exact hnorm (theta0 + v u) hu
  have hz := hF.norm_sq.unique hconst
  rw [hF0, inner_smul_right] at hz
  rw [← hmean]
  linarith
  /- @proof-region region.target-node.session.14fee120e00ec96c end -/

end Statlib.Imported

