import Lean
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Vocabulary
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Base

namespace PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison
open FrozenComparison

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison

set_option autoImplicit false in
theorem categorical_derivative_from_dqm_7309c05b : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p : ℕ}
    (theta0 : Vec p) (Theta : Set (Vec p)) (hopen : IsOpen Theta)
    (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (reference : ProbabilityMeasure X)
    (hreference : P theta0 = reference)
    (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      FrozenComparison.HasDensity (P theta : Measure X) mu (density theta))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (reference : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (part : PositivePartition (reference : Measure X)),
    HasFDerivWithinAt
      (fun theta : Vec p => categoricalProb part (P theta : Measure X))
      (categoricalDerivative part score) Theta theta0 := by
  /- @proof-region region.target-node.session.01d3c065bfbac8e1 begin -/
  intro X _ _ p theta0 Theta hopen hzero P reference hreference mu density hdensity
    score hscore hscoreL2 hdqm part
  classical
  let g : Vec p → X → ℝ := fun theta x => Real.sqrt (density theta x)
  have hgmeas (theta : Vec p) (htheta : theta ∈ Theta) : Measurable (g theta) :=
    Real.continuous_sqrt.measurable.comp (hdensity theta htheta).1
  have hchange (theta : Vec p) (htheta : theta ∈ Theta) (f : X → ℝ) :
      (∫ x, f x ∂(P theta : Measure X)) = ∫ x, density theta x * f x ∂mu := by
    obtain ⟨hm, hn, he⟩ := hdensity theta htheta
    rw [he]
    change (∫ x, f x ∂mu.withDensity (fun x => ↑(density theta x).toNNReal)) = _
    rw [integral_withDensity_eq_integral_smul hm.real_toNNReal]
    apply integral_congr_ae
    filter_upwards [hn] with x hx
    change (↑(density theta x).toNNReal : ℝ) * f x = _
    rw [Real.coe_toNNReal _ hx]
  have hintchange (theta : Vec p) (htheta : theta ∈ Theta) (f : X → ℝ)
      (hf : Integrable f (P theta : Measure X)) :
      Integrable (fun x => density theta x * f x) mu := by
    obtain ⟨hm, hn, he⟩ := hdensity theta htheta
    rw [he] at hf
    change Integrable f (mu.withDensity (fun x => ↑(density theta x).toNNReal)) at hf
    have hi := (integrable_withDensity_iff_integrable_smul hm.real_toNNReal).mp hf
    apply hi.congr
    filter_upwards [hn] with x hx
    change (↑(density theta x).toNNReal : ℝ) * f x = _
    rw [Real.coe_toNNReal _ hx]
  have hgsq (theta : Vec p) (htheta : theta ∈ Theta) :
      (fun x => g theta x ^ 2) =ᵐ[mu] density theta := by
    filter_upwards [(hdensity theta htheta).2.1] with x hx
    exact Real.sq_sqrt hx
  have hg (theta : Vec p) (htheta : theta ∈ Theta) : MemLp (g theta) 2 mu := by
    have hi : Integrable (density theta) mu := by
      simpa only [mul_one] using hintchange theta htheta (fun _ => 1) (integrable_const 1)
    exact (memLp_two_iff_integrable_sq (hgmeas theta htheta).aestronglyMeasurable).2
      (hi.congr (hgsq theta htheta).symm)
  have hgun (theta : Vec p) (htheta : theta ∈ Theta) : ∫ x, g theta x ^ 2 ∂mu = 1 := by
    rw [integral_congr_ae (hgsq theta htheta)]
    simpa using (hchange theta htheta (fun _ => 1)).symm
  let ell : Vec p → X → ℝ := scoreEval score
  have hellm (t : Vec p) : Measurable (ell t) := by
    change Measurable (fun x => ∑ i : Fin p, t i * score x i)
    fun_prop
  have hellbound (t : Vec p) (x : X) : ‖ell t x‖ ≤ ‖t‖ * ‖score x‖ := by
    have he : ell t x = inner ℝ (score x) t := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [ell, scoreEval, dotProduct]
    rw [he, mul_comm]
    exact norm_inner_le_norm _ _
  let M : Measure X := reference
  have hM : (P theta0 : Measure X) = M := by rw [hreference]
  have hell (t : Vec p) : MemLp (ell t) 2 M :=
    (hscoreL2.norm.const_mul ‖t‖).mono' (hellm t).aestronglyMeasurable
      (Filter.Eventually.of_forall (hellbound t))
  have hcoord (i : Fin p) : Integrable (fun x => score x i) M := by
    apply MemLp.integrable (q := 2) (by norm_num)
    exact hscoreL2.norm.mono'
      ((PiLp.continuous_apply 2 (fun _ : Fin p => ℝ) i).measurable.comp hscore).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x => PiLp.norm_apply_le (score x) i))
  let N : (X → ℝ) → ℝ := fun f => Real.sqrt (∫ x, f x ^ 2 ∂mu)
  have hN (f : X → ℝ) (hf : MemLp f 2 mu) : (eLpNorm f 2 mu).toReal = N f := by
    have hpow (x : X) : ‖f x‖ ^ ((2 : ℝ≥0∞).toReal) = f x ^ 2 := by
      have he : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
      rw [he, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [hpow]
    have he : (((2 : ℝ≥0∞).toReal)⁻¹) = (1 / 2 : ℝ) := by norm_num
    rw [he, ← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  have hNnonneg (f : X → ℝ) : 0 ≤ N f := Real.sqrt_nonneg _
  have hNsq (f : X → ℝ) : N f ^ 2 = ∫ x, f x ^ 2 ∂mu :=
    Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
  have hNadd (f k : X → ℝ) (hf : MemLp f 2 mu) (hk : MemLp k 2 mu) :
      N (f + k) ≤ N f + N k := by
    rw [← hN _ (hf.add hk), ← hN _ hf, ← hN _ hk, ← ENNReal.toReal_add hf.eLpNorm_ne_top hk.eLpNorm_ne_top]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hk.eLpNorm_ne_top⟩)
      (eLpNorm_add_le hf.aestronglyMeasurable hk.aestronglyMeasurable (by norm_num))
  let a : Vec p → X → ℝ := fun t x => (1 / 2 : ℝ) * ell t x * g theta0 x
  let b : Vec p → X → ℝ := fun t x => g (theta0 + t) x - g theta0 x
  let r : Vec p → X → ℝ := fun t => b t - a t
  let K : ℝ := Real.sqrt (∫ x, ‖score x‖ ^ 2 ∂M)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hlin (t : Vec p) : MemLp (a t) 2 mu ∧ N (a t) ≤ (K / 2) * ‖t‖ := by
    have ha : Measurable (a t) := ((measurable_const.mul (hellm t)).mul (hgmeas theta0 hzero))
    have hl := (memLp_two_iff_integrable_sq (hellm t).aestronglyMeasurable).mp (hell t)
    have hs := (memLp_two_iff_integrable_sq_norm hscoreL2.aestronglyMeasurable).mp hscoreL2
    have hl' : Integrable (fun x => ell t x ^ 2) (P theta0 : Measure X) := by
      rw [hM]; exact hl
    have he : (fun x => a t x ^ 2) =ᵐ[mu]
        (fun x => (1 / 4 : ℝ) * (density theta0 x * ell t x ^ 2)) := by
      filter_upwards [hgsq theta0 hzero] with x hx
      change g theta0 x ^ 2 = density theta0 x at hx
      change ((1 / 2 : ℝ) * ell t x * g theta0 x) ^ 2 = _
      rw [← hx]; ring
    have hi := ((hintchange theta0 hzero (fun x => ell t x ^ 2) hl').const_mul (1 / 4)).congr he.symm
    refine ⟨(memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr hi, ?_⟩
    have hbound : (∫ x, ell t x ^ 2 ∂M) ≤ ‖t‖ ^ 2 * ∫ x, ‖score x‖ ^ 2 ∂M := by
      rw [← integral_const_mul]
      apply integral_mono_ae hl (hs.const_mul _)
      filter_upwards with x
      have h := hellbound t x
      rw [Real.norm_eq_abs] at h
      have hs := mul_nonneg (norm_nonneg t) (norm_nonneg (score x))
      change ell t x ^ 2 ≤ ‖t‖ ^ 2 * ‖score x‖ ^ 2
      rw [← sq_abs (ell t x), ← mul_pow]
      gcongr
    have hsq : N (a t) ^ 2 ≤ ((K / 2) * ‖t‖) ^ 2 := by
      rw [hNsq, integral_congr_ae he, integral_const_mul, ← hchange theta0 hzero, hM]
      have hKs : K ^ 2 = ∫ x, ‖score x‖ ^ 2 ∂M :=
        Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))
      rw [mul_pow, div_pow, hKs]
      linarith [hbound]
    have hrhs : 0 ≤ (K / 2) * ‖t‖ := mul_nonneg (by positivity) (norm_nonneg _)
    nlinarith [hNnonneg (a t)]
  have hb (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (b t) 2 mu :=
    (hg (theta0 + t) ht).sub (hg theta0 hzero)
  have hr (t : Vec p) (ht : theta0 + t ∈ Theta) : MemLp (r t) 2 mu :=
    (hb t ht).sub (hlin t).1
  have hbnd (t : Vec p) (ht : theta0 + t ∈ Theta) :
      N (b t) ≤ N (r t) + (K / 2) * ‖t‖ := by
    have he : b t = r t + a t := by
      funext x
      change b t x = b t x - a t x + a t x
      ring
    calc
      N (b t) = N (r t + a t) := congrArg N he
      _ ≤ N (r t) + N (a t) := hNadd _ _ (hr t ht) (hlin t).1
      _ ≤ _ := by linarith [(hlin t).2]
  have hcell (j : Fin part.size) : MeasurableSet (cell part j) :=
    part.measurable_label (measurableSet_singleton j)
  have hcchange (theta : Vec p) (htheta : theta ∈ Theta) (j : Fin part.size) (f : X → ℝ) :
      (∫ x in cell part j, f x ∂(P theta : Measure X)) =
      ∫ x in cell part j, density theta x * f x ∂mu := by
    rw [← integral_indicator (hcell j), hchange theta htheta,
      ← integral_indicator (hcell j)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ cell part j <;> simp [hx]
  have hmass (theta : Vec p) (ht : theta ∈ Theta) (j : Fin part.size) :
      categoricalProb part (P theta : Measure X) j = ∫ x in cell part j, density theta x ∂mu := by
    change (P theta : Measure X).real (cell part j) = _
    simpa [setIntegral_const] using hcchange theta ht j (fun _ => 1)
  have hder (t : Vec p) (j : Fin part.size) :
      categoricalDerivative part score t j = ∫ x in cell part j, ell t x ∂M := by
    change (Matrix.toEuclideanLin (fun j i => ∫ x in cell part j, score x i ∂M)) t j = _
    rw [Matrix.toEuclideanLin_apply]
    change (∑ i : Fin p, (∫ x in cell part j, score x i ∂M) * t i) =
      ∫ x in cell part j, ∑ i : Fin p, t i * score x i ∂M
    rw [integral_finset_sum Finset.univ (fun i _ => ((hcoord i).integrableOn (s := cell part j)).const_mul (t i))]
    simp only [integral_const_mul, mul_comm]
  let err : Vec p → X → ℝ := fun t x =>
    density (theta0 + t) x - density theta0 x - density theta0 x * ell t x
  let E : Vec p → Vec part.size := fun t =>
    categoricalProb part (P (theta0 + t) : Measure X) - categoricalProb part (P theta0 : Measure X) -
      categoricalDerivative part score t
  have herr (t : Vec p) (ht : theta0 + t ∈ Theta) (j : Fin part.size) :
      E t j = ∫ x in cell part j, err t x ∂mu := by
    have hi (theta : Vec p) (h : theta ∈ Theta) : Integrable (density theta) mu := by
      simpa only [mul_one] using hintchange theta h (fun _ => 1) (integrable_const 1)
    have htlin : Integrable (ell t) (P theta0 : Measure X) := by
      rw [hM]
      exact (hell t).integrable (by norm_num)
    have hi' := hintchange theta0 hzero _ htlin
    change categoricalProb part (P (theta0 + t) : Measure X) j -
      categoricalProb part (P theta0 : Measure X) j - categoricalDerivative part score t j = _
    rw [hmass _ ht, hmass _ hzero, hder, ← hM, hcchange theta0 hzero]
    have hsub := integral_sub ((hi _ ht).integrableOn (s := cell part j))
      ((hi _ hzero).integrableOn (s := cell part j))
    have hsub' := integral_sub (((hi _ ht).sub (hi _ hzero)).integrableOn (s := cell part j))
      (hi'.integrableOn (s := cell part j))
    exact (hsub'.trans (congrArg (fun u : ℝ => u - ∫ x in cell part j,
      density theta0 x * ell t x ∂mu) hsub)).symm
  have hres (t : Vec p) (ht : theta0 + t ∈ Theta) : err t =ᵐ[mu]
      (fun x => 2 * (g theta0 x * r t x) + b t x ^ 2) := by
    filter_upwards [hgsq (theta0 + t) ht, hgsq theta0 hzero] with x hx hy
    change g (theta0 + t) x ^ 2 = density (theta0 + t) x at hx
    change g theta0 x ^ 2 = density theta0 x at hy
    dsimp [err, r, a, b]
    rw [← hx, ← hy]
    ring
  have hholder (f k : X → ℝ) (hf : MemLp f 2 mu) (hk : MemLp k 2 mu) :
      (∫ x, ‖f x‖ * ‖k x‖ ∂mu) ≤ N f * N k := by
    have hf' : MemLp f (ENNReal.ofReal 2) mu := by simpa only [ENNReal.ofReal_ofNat] using hf
    have hk' : MemLp k (ENNReal.ofReal 2) mu := by simpa only [ENNReal.ofReal_ofNat] using hk
    have hi := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hk'
    have hpow (u : ℝ) : ‖u‖ ^ (2 : ℝ) = u ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
    simpa only [hpow, ← Real.sqrt_eq_rpow] using hi
  have hvec (t : Vec p) (ht : theta0 + t ∈ Theta) :
      ‖E t‖ ≤ (part.size : ℝ) * (2 * N (r t) + N (b t) ^ 2) := by
    let Q := 2 * N (r t) + N (b t) ^ 2
    have hQ : 0 ≤ Q := by dsimp [Q]; positivity
    have hprod : Integrable (fun x => ‖g theta0 x‖ * ‖r t x‖) mu :=
      (hg theta0 hzero).norm.integrable_mul (hr t ht).norm
    have hbsq := (memLp_two_iff_integrable_sq (hb t ht).aestronglyMeasurable).mp (hb t ht)
    let F : X → ℝ := fun x => 2 * (‖g theta0 x‖ * ‖r t x‖) + b t x ^ 2
    have hF : Integrable F mu := (hprod.const_mul 2).add hbsq
    have hFnonneg (x : X) : 0 ≤ F x := by dsimp [F]; positivity
    have hle : (fun x => ‖err t x‖) ≤ᶠ[ae mu] F := by
      filter_upwards [hres t ht] with x hx
      change ‖err t x‖ ≤ F x
      rw [hx]
      calc
        _ ≤ ‖2 * (g theta0 x * r t x)‖ + ‖b t x ^ 2‖ := norm_add_le _ _
        _ = F x := by simp [F, norm_mul, Real.norm_eq_abs]
    have hin : Integrable (fun x => ‖err t x‖) mu := by
      apply hF.mono
      · have hm : Measurable (err t) := by
          dsimp [err]
          exact ((hdensity _ ht).1.sub (hdensity _ hzero).1).sub ((hdensity _ hzero).1.mul (hellm t))
        exact hm.norm.aestronglyMeasurable
      · filter_upwards [hle] with x hx
        simpa only [Real.norm_of_nonneg (norm_nonneg (err t x)), Real.norm_of_nonneg (hFnonneg x)] using hx
    have hiF : (∫ x, F x ∂mu) ≤ Q := by
      have he : (∫ x, F x ∂mu) =
          2 * (∫ x, ‖g theta0 x‖ * ‖r t x‖ ∂mu) + N (b t) ^ 2 := by
        calc
          _ = (∫ x, 2 * (‖g theta0 x‖ * ‖r t x‖) ∂mu) + (∫ x, b t x ^ 2 ∂mu) :=
            integral_add (hprod.const_mul 2) hbsq
          _ = _ := by rw [integral_const_mul, hNsq]
      have hgN : N (g theta0) = 1 := by simp [N, hgun theta0 hzero]
      have hh := hholder _ _ (hg theta0 hzero) (hr t ht)
      rw [hgN, one_mul] at hh
      rw [he]
      exact add_le_add (mul_le_mul_of_nonneg_left hh (by norm_num)) le_rfl
    have hpoint (j : Fin part.size) : ‖E t j‖ ≤ Q := by
      rw [herr t ht j]
      calc
        _ ≤ ∫ x in cell part j, ‖err t x‖ ∂mu := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖err t x‖ ∂mu := setIntegral_le_integral hin (Eventually.of_forall fun _ => norm_nonneg _)
        _ ≤ ∫ x, F x ∂mu := integral_mono_ae hin hF hle
        _ ≤ Q := hiF
    have hs : (∑ j : Fin part.size, ‖E t j‖ ^ 2) ≤ ((part.size : ℝ) * Q) ^ 2 := by
      calc
        _ ≤ ∑ _j : Fin part.size, Q ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          have hj := hpoint j
          have hnon := norm_nonneg (E t j)
          gcongr
        _ = (part.size : ℝ) * Q ^ 2 := by simp [nsmul_eq_mul]
        _ ≤ _ := by
          by_cases hz : part.size = 0
          · simp [hz]
          have h1 : (1 : ℝ) ≤ part.size := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
          have hh : (part.size : ℝ) ≤ (part.size : ℝ) ^ 2 := by nlinarith
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
    rw [EuclideanSpace.norm_eq]
    exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq (mul_nonneg (by positivity) hQ))
  let S : Set (Vec p) := {t | theta0 + t ∈ Theta}
  let L := nhdsWithin (0 : Vec p) S
  have hmem : ∀ᶠ t in L, theta0 + t ∈ Theta := self_mem_nhdsWithin
  have hsmall (c : ℝ) (hc : 0 < c) : ∀ᶠ t in L, N (r t) ≤ c * ‖t‖ := by
    have hh := (Asymptotics.isLittleO_iff.mp hdqm) hc
    filter_upwards [hmem, hh] with t ht h
    change ‖(eLpNorm (r t) 2 mu).toReal‖ ≤ c * ‖t‖ at h
    simpa only [hN _ (hr t ht), Real.norm_of_nonneg (hNnonneg (r t))] using h
  have hE : Asymptotics.IsLittleO L E (fun t : Vec p => t) := by
    apply Asymptotics.isLittleO_iff.mpr
    intro ε hε
    let m : ℝ := (part.size : ℝ) + 1
    let C : ℝ := 1 + K / 2
    have hm : 0 < m := by dsimp [m]; positivity
    have hC : 0 < C := by dsimp [C]; positivity
    let η : ℝ := ε / (4 * m)
    let δ : ℝ := ε / (2 * m * C ^ 2)
    have hη : 0 < η := by dsimp [η]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hnear : ∀ᶠ t in L, ‖t‖ < δ := by
      have hh : ∀ᶠ t in nhds (0 : Vec p), t ∈ Metric.ball (0 : Vec p) δ := Metric.ball_mem_nhds _ hδ
      simpa only [Metric.mem_ball, dist_zero_right] using hh.filter_mono (show L ≤ nhds 0 from nhdsWithin_le_nhds)
    filter_upwards [hmem, hsmall 1 (by norm_num), hsmall η hη, hnear] with t ht h1 h2 h3
    change ‖E t‖ ≤ ε * ‖t‖
    have hbb : N (b t) ≤ C * ‖t‖ := by
      calc
        _ ≤ N (r t) + K / 2 * ‖t‖ := hbnd t ht
        _ ≤ 1 * ‖t‖ + K / 2 * ‖t‖ := add_le_add h1 le_rfl
        _ = _ := by dsimp [C]; ring
    have hbs : N (b t) ^ 2 ≤ (C ^ 2 * δ) * ‖t‖ := by
      calc
        _ ≤ (C * ‖t‖) ^ 2 := by
          have hnon := hNnonneg (b t)
          gcongr
        _ = (C ^ 2 * ‖t‖) * ‖t‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3.le (sq_nonneg C)) (norm_nonneg t)
    calc
      _ ≤ (part.size : ℝ) * (2 * N (r t) + N (b t) ^ 2) := hvec t ht
      _ ≤ m * (2 * N (r t) + N (b t) ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [m]; linarith
      _ ≤ m * (2 * (η * ‖t‖) + (C ^ 2 * δ) * ‖t‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num)) hbs) hm.le
      _ = _ := by
        dsimp only [η, δ]
        field_simp [hm.ne', hC.ne']
        <;> ring
  have htrans : Tendsto (fun theta : Vec p => theta - theta0) (nhdsWithin theta0 Theta) L := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun theta : Vec p => theta - theta0) := continuous_id.sub continuous_const
      simpa only [sub_self] using (hc.tendsto theta0).mono_left nhdsWithin_le_nhds
    · filter_upwards [show ∀ᶠ theta in nhdsWithin theta0 Theta, theta ∈ Theta from self_mem_nhdsWithin] with theta htheta
      change theta0 + (theta - theta0) ∈ Theta
      convert htheta using 1 <;> abel
  apply hasFDerivAtFilter_iff_isLittleO.mpr
  have hfinal := hE.comp_tendsto htrans
  have he (theta : Vec p) : theta0 + (theta - theta0) = theta := by abel
  apply hfinal.congr'
  · exact Eventually.of_forall (fun theta => by simp only [Function.comp_apply, E, he])
  · exact Eventually.of_forall (fun _ => rfl)
  /- @proof-region region.target-node.session.01d3c065bfbac8e1 end -/

end
end Statlib.Imported

