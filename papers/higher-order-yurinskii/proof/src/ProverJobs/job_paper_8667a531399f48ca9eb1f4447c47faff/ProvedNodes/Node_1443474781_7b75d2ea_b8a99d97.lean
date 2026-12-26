import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.ProvedNodes.Node_2364229413_19eefdfd_25a2681c

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem yurinskii_gaussian_fold_hermite_identity_7b75d2ea : ∀ (d : ℕ) (hd : 0 < d) (g : (Fin d → ℝ) → ℝ) (hgmeas : Measurable g)
    (hg : ∀ u : Fin d → ℝ, 0 ≤ g u ∧ g u ≤ 1)
    (sigma : ℝ) (hsigma : 0 < sigma) (a : Fin d → ℕ),
    let f : (Fin d → ℝ) → ℝ :=
      fun x => ∫ z : Fin d → ℝ, g (x + sigma • z) ∂(yurinskiiStdGaussian d)
    let e : Fin d → Fin d → ℝ := fun j i => if i = j then 1 else 0
    let D : (Fin d → ℝ) → ℝ :=
      (List.finRange d).foldr
        (fun (j : Fin d) (F : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun t : ℝ => F (x + t • e j)) 0) f
    let H : ℕ → ℝ → ℝ := fun r t =>
      (-1 : ℝ) ^ r * Real.exp (t ^ (2 : ℕ) / 2) *
        iteratedDeriv r (fun s : ℝ => Real.exp (-(s ^ (2 : ℕ)) / 2)) t
    let P : (Fin d → ℝ) → ℝ := fun z => ∏ j : Fin d, H (a j) (z j)
    Continuous D ∧ ∀ x : Fin d → ℝ,
      D x = (1 / sigma) ^ yurinskiiDegree a *
        (∫ z : Fin d → ℝ, g (x + sigma • z) * P z ∂(yurinskiiStdGaussian d)) := by
  /- @proof-region region.target-node.session.5da7c3dfc6b3b6b0 begin -/
  intro d hd g hgmeas hg sigma hsigma a f e D H P
  let E : ℝ → ℝ := fun s => Real.exp (-(s ^ (2 : ℕ)) / 2)
  let K : (Fin d → ℕ) → (Fin d → ℝ) → (Fin d → ℝ) → ℝ :=
    fun b x u => ∏ j : Fin d,
      (-1 / sigma) ^ (b j) * iteratedDeriv (b j) E ((u j - x j) / sigma)
  let F : (Fin d → ℕ) → (Fin d → ℝ) → ℝ :=
    fun b x => ∫ u : Fin d → ℝ, g u * K b x u
  have hE : ContDiff ℝ ⊤ E := by
    dsimp [E]
    fun_prop
  have hcontK : ∀ b x, Continuous (fun u => K b x u) := by
    intro b x
    apply continuous_finset_prod
    intro j hj
    apply Continuous.mul continuous_const
    have hder := hE.continuous_iteratedDeriv (b j) le_top
    have hc : Continuous (fun u : Fin d → ℝ => (u j - x j) / sigma) := by fun_prop
    exact hder.comp hc
  have hnormg (u : Fin d → ℝ) : ‖g u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg u).1]
    exact (hg u).2
  have hB (b : Fin d → ℕ) (x₀ : Fin d → ℝ) :
      ∃ B : (Fin d → ℝ) → ℝ, Integrable B ∧
        ∀ x u, ‖x - x₀‖ < 1 → ‖g u * K b x u‖ ≤ B u := by
    obtain ⟨B, hB, hb⟩ := gaussian_derivative_kernel_integrable_envelope_19eefdfd d hd sigma hsigma b x₀
    refine ⟨B, hB, ?_⟩
    intro x u hx
    calc
      ‖g u * K b x u‖ = ‖g u‖ * ‖K b x u‖ := norm_mul _ _
      _ ≤ 1 * ‖K b x u‖ := mul_le_mul_of_nonneg_right (hnormg u) (norm_nonneg _)
      _ ≤ B u := by simpa only [one_mul, Real.norm_eq_abs] using hb x u hx
  have hm (b : Fin d → ℕ) (x : Fin d → ℝ) :
      AEStronglyMeasurable (fun u => g u * K b x u) volume :=
    (hgmeas.mul (hcontK b x).measurable).aestronglyMeasurable
  have hi (b : Fin d → ℕ) (x : Fin d → ℝ) :
      Integrable (fun u => g u * K b x u) volume := by
    obtain ⟨B, hBint, hBbd⟩ := hB b x
    exact hBint.mono' (hm b x) (Filter.Eventually.of_forall fun u => hBbd x u (by simp))
  have hFc (b : Fin d → ℕ) : Continuous (F b) := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨B, hBint, hBbd⟩ := hB b x₀
    refine MeasureTheory.continuousAt_of_dominated (F := fun x u => g u * K b x u)
      (Filter.Eventually.of_forall (hm b)) ?_ hBint ?_
    · filter_upwards [Metric.ball_mem_nhds x₀ (show (0 : ℝ) < 1 by norm_num)] with x hx
      exact Filter.Eventually.of_forall fun u => hBbd x u (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    · apply Filter.Eventually.of_forall
      intro u
      apply Continuous.continuousAt
      apply Continuous.mul continuous_const
      apply continuous_finset_prod
      intro j hj
      apply Continuous.mul continuous_const
      have hc : Continuous (fun x : Fin d → ℝ => (u j - x j) / sigma) := by fun_prop
      exact (hE.continuous_iteratedDeriv (b j) le_top).comp hc
  let inc : (Fin d → ℕ) → Fin d → ℕ → Fin d → ℕ :=
    fun b j r i => b i + if i = j then r else 0
  have hKd (b : Fin d → ℕ) (x u : Fin d → ℝ) (j : Fin d) (t : ℝ) :
      HasDerivAt (fun s : ℝ => K b (x + s • e j) u)
        (K (inc b j 1) (x + t • e j) u) t := by
    let C : ℝ := ∏ i ∈ Finset.univ.erase j,
      (-1 / sigma) ^ (b i) * iteratedDeriv (b i) E ((u i - x i) / sigma)
    have heval (s : ℝ) (i : Fin d) :
        (x + s • e j) i = x i + s * (if i = j then 1 else 0) := rfl
    have splitK (r : ℕ) (s : ℝ) : K (inc b j r) (x + s • e j) u =
        ((-1 / sigma) ^ (b j + r) * iteratedDeriv (b j + r) E ((u j - (x j + s)) / sigma)) * C := by
      unfold K
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1
      · simp [inc, heval]
      · apply Finset.prod_congr rfl
        intro i hi
        have hne := Finset.ne_of_mem_erase hi
        simp [inc, heval, hne]
    have hzero : inc b j 0 = b := by
      funext i
      by_cases h : i = j <;> simp [inc, h]
    have hass : HasDerivAt (fun s : ℝ => (u j - (x j + s)) / sigma) (-1 / sigma) t := by
      have hplus : HasDerivAt (fun s : ℝ => x j + s) 1 t :=
        (hasDerivAt_id' t).const_add (x j)
      simpa using ((hasDerivAt_const t (u j)).sub hplus).div_const sigma
    have hdE : HasDerivAt (iteratedDeriv (b j) E)
        (iteratedDeriv (b j + 1) E ((u j - (x j + t)) / sigma)) ((u j - (x j + t)) / sigma) := by
      rw [iteratedDeriv_succ]
      apply DifferentiableAt.hasDerivAt
      exact (hE.differentiable_iteratedDeriv (b j) (by simp)).differentiableAt
    rw [splitK 1]
    have hdcomp := ((hdE.comp t hass).const_mul ((-1 / sigma) ^ (b j))).mul_const C
    have heq : (fun s : ℝ => K b (x + s • e j) u) =
        (fun s : ℝ => ((-1 / sigma) ^ (b j) * iteratedDeriv (b j) E ((u j - (x j + s)) / sigma)) * C) := by
      funext s
      simpa only [hzero, Nat.add_zero] using splitK 0 s
    rw [heq]
    convert hdcomp using 1
    rw [pow_succ]
    ring
  have hFd (b : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) (t : ℝ) :
      HasDerivAt (fun s : ℝ => F b (x + s • e j))
        (F (inc b j 1) (x + t • e j)) t := by
    obtain ⟨B, hBi, hBb⟩ := hB (inc b j 1) (x + t • e j)
    let S : Set ℝ := (fun s : ℝ => x + s • e j) ⁻¹' Metric.ball (x + t • e j) 1
    have hS : S ∈ nhds t := by
      have hc : Continuous (fun s : ℝ => x + s • e j) := by fun_prop
      apply IsOpen.mem_nhds (Metric.isOpen_ball.preimage hc)
      change x + t • e j ∈ Metric.ball (x + t • e j) 1
      simp
    have hbound : ∀ᵐ u : Fin d → ℝ ∂volume, ∀ s ∈ S,
        ‖g u * K (inc b j 1) (x + s • e j) u‖ ≤ B u := by
      apply Filter.Eventually.of_forall
      intro u s hs
      exact hBb _ u (by simpa [S, Metric.mem_ball, dist_eq_norm] using hs)
    have hd : ∀ᵐ u : Fin d → ℝ ∂volume, ∀ s ∈ S,
        HasDerivAt (fun q : ℝ => g u * K b (x + q • e j) u)
          (g u * K (inc b j 1) (x + s • e j) u) s :=
      Filter.Eventually.of_forall fun u s _ => (hKd b x u j s).const_mul (g u)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
      (Filter.Eventually.of_forall fun s => hm b (x + s • e j))
      (hi b (x + t • e j)) (hm (inc b j 1) (x + t • e j)) hbound hBi hd).2
  have hit (b : Fin d → ℕ) (x : Fin d → ℝ) (j : Fin d) (r : ℕ) :
      iteratedDeriv r (fun s : ℝ => F b (x + s • e j)) =
        fun s : ℝ => F (inc b j r) (x + s • e j) := by
    induction r with
    | zero =>
      rw [iteratedDeriv_zero]
      have heq : inc b j 0 = b := by
        funext i
        by_cases h : i = j <;> simp [inc, h]
      rw [heq]
    | succ r ihr =>
      rw [iteratedDeriv_succ, ihr]
      funext s
      have heq : inc (inc b j r) j 1 = inc b j (r + 1) := by
        funext i
        by_cases h : i = j <;> simp [inc, h, Nat.add_assoc]
      rw [← heq]
      exact (hFd (inc b j r) x j s).deriv
  let order : List (Fin d) → Fin d → ℕ := fun l i => if i ∈ l then a i else 0
  have hfold (l : List (Fin d)) (hl : l.Nodup) :
      l.foldr (fun (j : Fin d) (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun t : ℝ => G (x + t • e j)) 0) (F 0) = F (order l) := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      obtain ⟨hj, hl'⟩ := List.nodup_cons.mp hl
      rw [List.foldr_cons, ih hl']
      funext x
      rw [hit]
      have heq : inc (order l) j (a j) = order (j :: l) := by
        funext i
        by_cases h : i = j
        · subst i
          simp [inc, order, hj]
        · simp [inc, order, h]
      simp only [zero_smul, add_zero, heq]
  have hfull : order (List.finRange d) = a := by
    funext i
    simp [order, List.mem_finRange]
  let c : ℝ := ((Real.sqrt (2 * Real.pi))⁻¹) ^ d * (sigma ^ d)⁻¹
  have hchange (b : Fin d → ℕ) (x : Fin d → ℝ) :
      c * F b x = (1 / sigma) ^ yurinskiiDegree b *
        (∫ z : Fin d → ℝ, g (x + sigma • z) * (∏ j : Fin d, H (b j) (z j))
          ∂(yurinskiiStdGaussian d)) := by
    let V : Measure (Fin d → ℝ) := volume
    let w : (Fin d → ℝ) → ℝ := fun u => g u * K b x u
    let k : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
    have hsubst : (∫ z : Fin d → ℝ, w (x + sigma • z) ∂V) =
        (sigma ^ d)⁻¹ * F b x := by
      have hadd : (∫ y : Fin d → ℝ, w (x + y) ∂V) = F b x :=
        (measurePreserving_add_left V x).integral_comp (MeasurableEquiv.addLeft x).measurableEmbedding w
      calc
        (∫ z : Fin d → ℝ, w (x + sigma • z) ∂V) =
            |(sigma ^ Module.finrank ℝ (Fin d → ℝ))⁻¹| •
              (∫ y : Fin d → ℝ, w (x + y) ∂V) :=
          Measure.integral_comp_smul V (fun y => w (x + y)) sigma
        _ = (sigma ^ d)⁻¹ * F b x := by
          rw [Module.finrank_fin_fun, hadd, abs_of_nonneg (by positivity)]
          rfl
    have harg (z : Fin d → ℝ) (j : Fin d) : ((x + sigma • z) j - x j) / sigma = z j := by
      change (x j + sigma * z j - x j) / sigma = z j
      field_simp [hsigma.ne']
      <;> ring
    have hfactor (r : ℕ) (s : ℝ) :
        (-1 / sigma) ^ r * iteratedDeriv r E s = (1 / sigma) ^ r * (H r s * E s) := by
      have hex : Real.exp (s ^ 2 / 2) * E s = 1 := by
        dsimp [E]
        rw [← Real.exp_add]
        have hz : s ^ 2 / 2 + -(s ^ 2) / 2 = 0 := by ring
        rw [hz, Real.exp_zero]
      have hs : (-1 : ℝ) / sigma = (1 / sigma) * (-1) := by ring
      rw [hs, mul_pow]
      calc
        _ = (1 / sigma) ^ r * ((-1 : ℝ) ^ r * iteratedDeriv r E s) := by ring
        _ = _ := by
          change _ = (1 / sigma) ^ r * (((-1 : ℝ) ^ r * Real.exp (s ^ 2 / 2) *
            iteratedDeriv r E s) * E s)
          rw [show (-1 : ℝ) ^ r * Real.exp (s ^ 2 / 2) * iteratedDeriv r E s * E s =
            ((-1 : ℝ) ^ r * iteratedDeriv r E s) * (Real.exp (s ^ 2 / 2) * E s) by ring, hex, mul_one]
    have hkernel (z : Fin d → ℝ) : K b x (x + sigma • z) =
        (1 / sigma) ^ yurinskiiDegree b * ((∏ j : Fin d, H (b j) (z j)) * ∏ j : Fin d, E (z j)) := by
      unfold K
      simp only [harg, hfactor, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, yurinskiiDegree]
    let q : ℝ → ℝ := gaussianPDFReal 0 1
    let Q : (Fin d → ℝ) → ℝ := fun z => ∏ j : Fin d, q (z j)
    have hq (s : ℝ) : q s = k * E s := by
      simp [q, k, E, gaussianPDFReal_def]
    have hQ (z : Fin d → ℝ) : Q z = k ^ d * ∏ j : Fin d, E (z j) := by
      simp only [Q, hq, Finset.prod_mul_distrib, Finset.prod_const]
      simp
    have hqnn (s : ℝ) : 0 ≤ q s := gaussianPDFReal_nonneg 0 1 s
    have hQnn (z : Fin d → ℝ) : 0 ≤ Q z := Finset.prod_nonneg fun j _ => hqnn (z j)
    have hof (s : Finset (Fin d)) (p : Fin d → ℝ) (hp : ∀ j, 0 ≤ p j) :
        ENNReal.ofReal (∏ j ∈ s, p j) = ∏ j ∈ s, ENNReal.ofReal (p j) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, ENNReal.ofReal_mul (hp j), ih]
    have hgauss : yurinskiiStdGaussian d = V.withDensity (fun z => ENNReal.ofReal (Q z)) := by
      unfold yurinskiiStdGaussian
      apply Measure.pi_eq
      intro s hs
      have hrect : MeasurableSet (Set.univ.pi s) := MeasurableSet.pi Set.countable_univ fun j _ => hs j
      let J : Fin d → ℝ → ℝ := fun j => (s j).indicator q
      have hJ (j : Fin d) : Integrable (J j) volume := (integrable_gaussianPDFReal 0 1).indicator (hs j)
      have hJi : Integrable (fun z : Fin d → ℝ => ∏ j : Fin d, J j (z j)) V := by
        simpa only [V, volume_pi] using Integrable.fintype_prod_dep hJ
      have hJn (j : Fin d) (t : ℝ) : 0 ≤ J j t := by
        by_cases ht : t ∈ s j <;> simp [J, ht, hqnn]
      have hpiece (z : Fin d → ℝ) :
          (∏ j : Fin d, J j (z j)) = (Set.univ.pi s).indicator Q z := by
        by_cases hz : z ∈ Set.univ.pi s
        · have hz' (j : Fin d) : z j ∈ s j := (Set.mem_pi.mp hz) j (by simp)
          simp [Q, J, Set.indicator, hz, hz']
        · have hz' : ∃ j : Fin d, z j ∉ s j := by
            by_contra! h
            exact hz (Set.mem_pi.mpr fun j _ => h j)
          obtain ⟨j, hj⟩ := hz'
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (show J j (z j) = 0 by simp [J, hj])]
          simp [Set.indicator, hz]
      have hJint (j : Fin d) :
          ENNReal.ofReal (∫ t : ℝ, J j t) = gaussianReal 0 1 (s j) := by
        rw [integral_indicator (hs j), gaussianReal_of_var_ne_zero 0 (by norm_num : (1 : NNReal) ≠ 0),
          withDensity_apply _ (hs j), gaussianPDF_def]
        exact ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).integrableOn
          (Filter.Eventually.of_forall (hqnn))
      calc
        (V.withDensity (fun z => ENNReal.ofReal (Q z))) (Set.univ.pi s) =
            ∫⁻ z, ENNReal.ofReal (∏ j : Fin d, J j (z j)) ∂V := by
          rw [withDensity_apply _ hrect, ← lintegral_indicator hrect]
          congr 1
          funext z
          rw [hpiece]
          by_cases hz : z ∈ Set.univ.pi s <;> simp [Set.indicator, hz]
        _ = ENNReal.ofReal (∫ z : Fin d → ℝ, ∏ j : Fin d, J j (z j) ∂V) :=
          (ofReal_integral_eq_lintegral_ofReal hJi
            (Filter.Eventually.of_forall fun z => Finset.prod_nonneg fun j _ => hJn j (z j))).symm
        _ = ∏ j : Fin d, gaussianReal 0 1 (s j) := by
          change ENNReal.ofReal (∫ z : Fin d → ℝ, ∏ j : Fin d, J j (z j)) = _
          rw [integral_fintype_prod_volume_eq_prod J, hof _ _ (fun j => integral_nonneg (hJn j))]
          simp only [hJint]
    calc
      c * F b x = k ^ d * (∫ z : Fin d → ℝ, w (x + sigma • z) ∂V) := by
        rw [hsubst]
        dsimp [k, c]
        ring
      _ = _ := by
        let Qn : (Fin d → ℝ) → NNReal := fun z => (Q z).toNNReal
        have hQn : Measurable Qn := by
          apply Measurable.real_toNNReal
          apply Continuous.measurable
          apply continuous_finset_prod
          intro j hj
          simp only [hq]
          have hc : Continuous E := hE.continuous
          exact continuous_const.mul (hc.comp (continuous_apply j))
        have hco (z : Fin d → ℝ) : (Qn z : ℝ) = Q z := Real.coe_toNNReal _ (hQnn z)
        have hmeasure : yurinskiiStdGaussian d = V.withDensity (fun z => (Qn z : ENNReal)) := by
          exact hgauss
        rw [hmeasure, integral_withDensity_eq_integral_smul hQn,
          ← integral_const_mul, ← integral_const_mul]
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro z
        dsimp only [w]
        rw [hkernel, NNReal.smul_def, smul_eq_mul, hco, hQ]
        ring
  have hf : f = fun x => c * F 0 x := by
    funext x
    have h0 (z : Fin d → ℝ) : (∏ j : Fin d, H ((0 : Fin d → ℕ) j) (z j)) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      change H 0 (z j) = 1
      simp [H, iteratedDeriv_zero, ← Real.exp_add, neg_div]
    have hdeg : yurinskiiDegree (0 : Fin d → ℕ) = 0 := by simp [yurinskiiDegree]
    simpa only [hdeg, pow_zero, one_mul, h0, mul_one] using (hchange 0 x).symm
  have hfoldc (l : List (Fin d)) :
      l.foldr (fun (j : Fin d) (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun t : ℝ => G (x + t • e j)) 0) (fun x => c * F 0 x) =
        fun x => c * (l.foldr (fun (j : Fin d) (G : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) =>
          iteratedDeriv (a j) (fun t : ℝ => G (x + t • e j)) 0) (F 0)) x := by
    have hmul (r : ℕ) (v : ℝ → ℝ) :
        iteratedDeriv r (fun s => c * v s) = fun s => c * iteratedDeriv r v s := by
      induction r with
      | zero => simp only [iteratedDeriv_zero]
      | succ r ih =>
        simp only [iteratedDeriv_succ, ih]
        funext s
        exact deriv_const_mul_field c
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.foldr_cons, ih, hmul]
  have hD : D = fun x => c * F a x := by
    dsimp only [D]
    rw [hf, hfoldc, hfold _ (List.nodup_finRange d), hfull]
  rw [hD]
  exact ⟨continuous_const.mul (hFc a), hchange a⟩
  /- @proof-region region.target-node.session.5da7c3dfc6b3b6b0 end -/

end Statlib.Imported

