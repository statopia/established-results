import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_1009234554_6700a28a_b940de3c
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_158328316_636b629f_0321d4da

namespace PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f
open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem row_contrast_variance_59c6bc29 : ∀ {S R Ω : Type*} [DecidableEq S] [DecidableEq R] [MeasurableSpace Ω]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    {N : ℕ} (hN : 2 ≤ N) (trial : ATETrial arms Y N Ω)
    (m : ATEArm arms → ℕ) (hmPos : ∀ g : ATEArm arms, 0 < m g)
    (hmSum : (∑ g : ATEArm arms, m g) = N)
    (hcomplete : trial.completeRandomization m)
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent)
    (b : (g : ATEArm arms) → Y g.val.2 → ℝ) (c : ATEArm arms → ℝ),
    letI : MeasurableSpace (Fin N → ATEArm arms) := ⊤
    let P : Measure Ω := trial.law.toMeasure
    let a := trial.alloc
    let A := Measure.map a P
    let Pgamma := fun gamma : Fin N → ATEArm arms =>
      ProbabilityTheory.cond P (trial.allocEvent gamma)
    let W := trial.score b
    let p := fun (i : Fin N) (g : ATEArm arms) (y : Y g.val.2) =>
      P.real (trial.potentialEvent i g y)
    let mu := fun (g : ATEArm arms) (i : Fin N) => ateWeightedMean (p i g) (b g)
    let v := fun (g : ATEArm arms) (i : Fin N) => ateWeightedVar (p i g) (b g)
    let vbar := fun g : ATEArm arms => atePopMean (v g)
    let tauUnit := fun i : Fin N => ∑ g : ATEArm arms, c g * mu g i
    let tau := ∑ g : ATEArm arms, c g * atePopMean (mu g)
    let T := fun gamma : Fin N → ATEArm arms =>
      ∑ g : ATEArm arms, (c g / (m g : ℝ)) * (∑ i ∈ ATETrial.assigned gamma g, mu g i)
    let That := fun ω : Ω => ∑ g : ATEArm arms, c g * trial.armMean m b g ω
    let Q := fun ω : Ω => ∑ i : Fin N,
      (c (a ω i) / (m (a ω i) : ℝ)) * (W ω i - mu (a ω i) i)
    let averageResidualVar := ∫ gamma, ProbabilityTheory.variance Q (Pgamma gamma) ∂A
    (∀ ω : Ω, That ω - tau = T (a ω) - tau + Q ω) ∧
    ((N : ℝ) * ProbabilityTheory.variance T A =
      (∑ g : ATEArm arms,
        c g ^ (2 : ℕ) * ((N : ℝ) / (m g : ℝ)) * atePopCov (mu g) (mu g)) -
        atePopCov tauUnit tauUnit) ∧
    ((N : ℝ) * averageResidualVar =
      ∑ g : ATEArm arms, c g ^ (2 : ℕ) * ((N : ℝ) / (m g : ℝ)) * vbar g) ∧
    (ProbabilityTheory.variance That P = ProbabilityTheory.variance T A + averageResidualVar) := by
  /- @proof-region region.target-node.session.5dacd82670eea19f begin -/
  classical
  intro S R Ω dS dR mΩ arms Y fY N hN trial m hmPos hmSum hcomplete hconsistent hrandomized hindep b c
  intro P a A Pgamma W p mu v vbar tauUnit tau T That Q averageResidualVar
  have regroup (gamma : Fin N → ATEArm arms) (f : ATEArm arms → Fin N → ℝ) :
      (∑ g : ATEArm arms, ∑ i ∈ ATETrial.assigned gamma g, f g i) =
        ∑ i : Fin N, f (gamma i) i := by
    simp only [ATETrial.assigned, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp [eq_comm]
  have hsplit (ω : Ω) : That ω - tau = T (a ω) - tau + Q ω := by
    have ht : T (a ω) = ∑ i : Fin N, (c (a ω i) / (m (a ω i) : ℝ)) * mu (a ω i) i := by
      dsimp only [T]
      simp only [Finset.mul_sum]
      exact regroup _ _
    have hh : That ω = ∑ i : Fin N, (c (a ω i) / (m (a ω i) : ℝ)) * W ω i := by
      dsimp only [That, ATETrial.armMean]
      change (∑ g : ATEArm arms, c g * ((∑ i ∈ ATETrial.assigned (a ω) g, W ω i) / (m g : ℝ))) = _
      calc
        _ = ∑ g : ATEArm arms, (c g / (m g : ℝ)) * (∑ i ∈ ATETrial.assigned (a ω) g, W ω i) := by
          apply Finset.sum_congr rfl
          intro g hg
          ring
        _ = _ := by
          simp only [Finset.mul_sum]
          exact regroup _ _
    rw [ht, hh]
    dsimp only [Q]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  let Z (i : Fin N) (g : ATEArm arms) (γ : Fin N → ATEArm arms) : ℝ :=
    if γ i = g then 1 else 0
  have hincl := ate_allocation_inclusion_moments_636b629f trial m hN hmPos hmSum hcomplete
  obtain ⟨hcounts, hfirst, hsecond⟩ := hincl
  change (∀ᵐ γ ∂A, ∀ g : ATEArm arms, (ATETrial.assigned γ g).card = m g) at hcounts
  change (∀ (i : Fin N) (g : ATEArm arms), (∫ γ, Z i g γ ∂A) = (m g : ℝ) / (N : ℝ)) at hfirst
  change (∀ (i j : Fin N), i ≠ j → ∀ (g h : ATEArm arms),
    (∫ γ, Z i g γ * Z j h γ ∂A) =
      (m g : ℝ) * ((m h : ℝ) - (if g = h then 1 else 0)) /
        ((N : ℝ) * ((N : ℝ) - 1))) at hsecond
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hn1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hm (g : ATEArm arms) : (m g : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (hmPos g))
  letI : MeasurableSpace (Fin N → ATEArm arms) := ⊤
  letI : DiscreteMeasurableSpace (Fin N → ATEArm arms) := ⟨fun _ => trivial⟩
  have ha : Measurable a := by
    change Measurable trial.alloc
    letI : MeasurableSpace (Fin N → (g : ATEArm arms) × Y g.val.2) := ⊤
    letI : DiscreteMeasurableSpace (Fin N → (g : ATEArm arms) × Y g.val.2) := ⟨fun _ => trivial⟩
    exact (Measurable.of_discrete : Measurable (fun z : Fin N → (g : ATEArm arms) × Y g.val.2 => fun i => (z i).1)).comp trial.measurableRecord
  letI : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  letI : IsProbabilityMeasure A := Measure.isProbabilityMeasure_map ha.aemeasurable
  have hInt (f : (Fin N → ATEArm arms) → ℝ) : Integrable f A := by
    apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ γ : Fin N → ATEArm arms, ‖f γ‖)
    exact Filter.Eventually.of_forall fun γ => Finset.single_le_sum (fun δ _ => norm_nonneg (f δ)) (Finset.mem_univ γ)
  let x (g : ATEArm arms) (i : Fin N) := mu g i - atePopMean (mu g)
  let d (g : ATEArm arms) := c g / (m g : ℝ)
  let X (g : ATEArm arms) (i : Fin N) := d g * x g i
  have hx (g : ATEArm arms) : ∑ i, x g i = 0 := by
    dsimp only [x]
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold atePopMean
    field_simp
    <;> ring
  have hX (g : ATEArm arms) : ∑ i, X g i = 0 := by
    dsimp only [X]
    rw [← Finset.mul_sum, hx, mul_zero]
  have hcenter : (fun γ => T γ - tau) =ᶠ[ae A]
      (fun γ => ∑ g : ATEArm arms, ∑ i : Fin N, X g i * Z i g γ) := by
    filter_upwards [hcounts] with γ hγ
    dsimp only [T, tau]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g hg
    have hfilter : (∑ i : Fin N, X g i * Z i g γ) = ∑ i ∈ ATETrial.assigned γ g, X g i := by
      simp only [ATETrial.assigned, Finset.sum_filter, Z]
      apply Finset.sum_congr rfl
      intro i hi
      split <;> simp_all
    rw [hfilter]
    dsimp only [X, x]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, hγ, nsmul_eq_mul]
    dsimp only [d]
    field_simp [hm g]
    <;> ring
  have hcenterMean : (∫ γ, T γ - tau ∂A) = 0 := by
    rw [integral_congr_ae hcenter, integral_finset_sum _ (fun g _ => hInt _)]
    apply Finset.sum_eq_zero
    intro g hg
    rw [integral_finset_sum _ (fun i _ => hInt _)]
    simp only [integral_const_mul, hfirst]
    rw [← Finset.sum_mul, hX, zero_mul]
  have hTMean : (∫ γ, T γ ∂A) = tau := by
    rw [integral_sub (hInt T) (hInt (fun _ => tau)), integral_const] at hcenterMean
    simp at hcenterMean
    exact sub_eq_zero.mp hcenterMean
  have hsingle (γ : Fin N → ATEArm arms) : A {γ} = P (trial.allocEvent γ) := by
    dsimp only [A]
    rw [Measure.map_apply ha (MeasurableSet.singleton γ)]
    rfl
  have hpos : ∀ᵐ γ ∂A, P (trial.allocEvent γ) ≠ 0 := by
    rw [ae_iff]
    push_neg
    let s (γ : Fin N → ATEArm arms) : Set (Fin N → ATEArm arms) :=
      if P (trial.allocEvent γ) = 0 then {γ} else ∅
    have hs : {γ | P (trial.allocEvent γ) = 0} = ⋃ γ, s γ := by
      ext γ
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨γ, by simp [s, h]⟩
      · rintro ⟨δ, hδ⟩
        by_cases h : P (trial.allocEvent δ) = 0
        · have : γ = δ := by simpa [s, h] using hδ
          simpa [this] using h
        · simp [s, h] at hδ
    rw [hs]
    apply measure_iUnion_null
    intro γ
    by_cases h : P (trial.allocEvent γ) = 0 <;> simp [s, h, hsingle]
  have hres (γ : Fin N → ATEArm arms) (hγ : P (trial.allocEvent γ) ≠ 0) :
      (∫ ω, Q ω ∂Pgamma γ) = 0 ∧
        ProbabilityTheory.variance Q (Pgamma γ) = ∑ i : Fin N, d (γ i) ^ 2 * v (γ i) i :=
    ate_positive_fiber_residual_moments_6700a28a trial hconsistent hrandomized hindep b d γ hγ
  have havg : (N : ℝ) * averageResidualVar =
      ∑ g : ATEArm arms, c g ^ 2 * ((N : ℝ) / (m g : ℝ)) * vbar g := by
    have hV : (fun γ => ProbabilityTheory.variance Q (Pgamma γ)) =ᶠ[ae A]
        fun γ => ∑ g : ATEArm arms, ∑ i : Fin N, (d g ^ 2 * v g i) * Z i g γ := by
      filter_upwards [hpos] with γ hγ
      rw [(hres γ hγ).2, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Z, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    dsimp only [averageResidualVar]
    rw [integral_congr_ae hV, integral_finset_sum _ (fun g _ => hInt _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g hg
    rw [integral_finset_sum _ (fun i _ => hInt _)]
    simp only [integral_const_mul, hfirst]
    calc
      _ = (N : ℝ) * ((d g ^ 2 * ((m g : ℝ) / (N : ℝ))) * ∑ i : Fin N, v g i) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        dsimp only [d, vbar]
        unfold atePopMean
        field_simp [hm g, hn]
        <;> ring
  refine ⟨hsplit, ?_, havg, ?_⟩
  · let U (g : ATEArm arms) (γ : Fin N → ATEArm arms) := ∑ i : Fin N, X g i * Z i g γ
    let D (g h : ATEArm arms) : ℝ := if g = h then (m g : ℝ) / N else 0
    let J (g h : ATEArm arms) : ℝ :=
      (m g : ℝ) * ((m h : ℝ) - (if g = h then 1 else 0)) / ((N : ℝ) * ((N : ℝ) - 1))
    have hdiag (i : Fin N) (g h : ATEArm arms) : (∫ γ, Z i g γ * Z i h γ ∂A) = D g h := by
      by_cases hh : g = h
      · subst h
        have he : (fun γ => Z i g γ * Z i g γ) = Z i g := by
          funext γ
          by_cases hγ : γ i = g <;> simp [Z, hγ]
        rw [he, hfirst]
        simp [D]
      · have he : (fun γ => Z i g γ * Z i h γ) = fun _ => 0 := by
          funext γ
          by_cases hγ : γ i = g
          · simp [Z, hγ, hh]
          · simp [Z, hγ]
        rw [he]
        simp [D, hh]
    have hpair (g h : ATEArm arms) : (∫ γ, U g γ * U h γ ∂A) =
        (D g h - J g h) * ∑ i : Fin N, X g i * X h i := by
      have hprod (i j : Fin N) (γ : Fin N → ATEArm arms) :
          (X g i * Z i g γ) * (X h j * Z j h γ) =
            (X g i * X h j) * (Z i g γ * Z j h γ) := by ring
      have he (γ : Fin N → ATEArm arms) : U g γ * U h γ =
          ∑ i : Fin N, ∑ j : Fin N, (X g i * X h j) * (Z i g γ * Z j h γ) := by
        dsimp only [U]
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, hprod]
      simp only [he]
      rw [integral_finset_sum _ (fun i _ => hInt _)]
      have hrow (i : Fin N) :
          (∫ γ, ∑ j : Fin N, (X g i * X h j) * (Z i g γ * Z j h γ) ∂A) =
            (D g h - J g h) * (X g i * X h i) := by
        rw [integral_finset_sum _ (fun j _ => hInt _)]
        simp only [integral_const_mul]
        let f (j : Fin N) := X g i * X h j
        have hf : ∑ j, f j = 0 := by
          dsimp only [f]
          rw [← Finset.mul_sum, hX, mul_zero]
        have hrest : (∑ j ∈ Finset.univ.erase i, f j) = -f i := by
          have hh := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
          rw [hf] at hh
          linarith
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i), hdiag]
        have hh : (∑ j ∈ Finset.univ.erase i, f j * (∫ γ, Z i g γ * Z j h γ ∂A)) =
            (∑ j ∈ Finset.univ.erase i, f j) * J g h := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j hj
          rw [hsecond i j (Ne.symm (Finset.mem_erase.mp hj).1)]
        change (∑ j ∈ Finset.univ.erase i, f j * (∫ γ, Z i g γ * Z j h γ ∂A)) + f i * D g h = _
        rw [hh, hrest]
        dsimp only [f]
        ring
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hrow i)
    have hVar : ProbabilityTheory.variance T A =
        ∑ g : ATEArm arms, ∑ h : ATEArm arms, (D g h - J g h) * ∑ i : Fin N, X g i * X h i := by
      rw [variance_eq_integral (Measurable.of_discrete : Measurable T).aemeasurable, hTMean]
      have hEq : (fun γ => (T γ - tau) ^ 2) =ᶠ[ae A]
          fun γ => ∑ g : ATEArm arms, ∑ h : ATEArm arms, U g γ * U h γ := by
        filter_upwards [hcenter] with γ hγ
        change T γ - tau = ∑ g, U g γ at hγ
        rw [hγ, pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
      rw [integral_congr_ae hEq, integral_finset_sum _ (fun g _ => hInt _)]
      apply Finset.sum_congr rfl
      intro g hg
      rw [integral_finset_sum _ (fun h _ => hInt _)]
      simp only [hpair]
    have hTau (i : Fin N) : tauUnit i - atePopMean tauUnit = ∑ g : ATEArm arms, c g * x g i := by
      have hmTau : atePopMean tauUnit = tau := by
        dsimp only [tauUnit, tau]
        unfold atePopMean
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro g hg
        rw [← Finset.sum_mul]
        ring
      rw [hmTau]
      dsimp only [tauUnit, tau, x]
      simp only [mul_sub, Finset.sum_sub_distrib]
    let C (g h : ATEArm arms) := (c g * c h) * atePopCov (mu g) (mu h)
    have hCov : atePopCov tauUnit tauUnit = ∑ g : ATEArm arms, ∑ h : ATEArm arms, C g h := by
      unfold atePopCov
      simp only [hTau]
      have he (i : Fin N) : (∑ g : ATEArm arms, c g * x g i) * (∑ h : ATEArm arms, c h * x h i) =
          ∑ g : ATEArm arms, ∑ h : ATEArm arms, (c g * c h) * (x g i * x h i) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g hg
        apply Finset.sum_congr rfl
        intro h hh
        ring
      simp only [he, div_eq_mul_inv]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro g hg
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h hh
      dsimp only [C]
      unfold atePopCov
      rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
      dsimp only [x]
      ring
    let L (g : ATEArm arms) := c g ^ 2 * ((N : ℝ) / (m g : ℝ)) * atePopCov (mu g) (mu g)
    have hcoef (g h : ATEArm arms) :
        (N : ℝ) * ((D g h - J g h) * ∑ i : Fin N, X g i * X h i) =
          (if g = h then L g else 0) - C g h := by
      have hxprod : (∑ i : Fin N, X g i * X h i) =
          (d g * d h) * ∑ i : Fin N, x g i * x h i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        dsimp only [X]
        ring
      rw [hxprod]
      by_cases he : g = h
      · subst h
        simp only [D, J, L, C, if_true, d, atePopCov]
        change (N : ℝ) * ((((m g : ℝ) / N) - (m g : ℝ) * ((m g : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))) *
          ((c g / (m g : ℝ)) * (c g / (m g : ℝ)) * ∑ i : Fin N, x g i * x g i)) = _
        field_simp [hm g, hn, hn1]
        <;> ring
      · simp only [D, J, L, C, he, if_false, d, atePopCov, sub_zero]
        field_simp [hm g, hm h, hn, hn1]
        <;> ring
    rw [hVar, hCov, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro g hg
    rw [Finset.mul_sum]
    simp only [hcoef, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  · let F := trial.allocEvent
    have hF (γ : Fin N → ATEArm arms) : MeasurableSet (F γ) :=
      ha (MeasurableSet.singleton γ)
    have hFunion : (⋃ γ, F γ) = (Set.univ : Set Ω) := by
      ext ω
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨a ω, rfl⟩
    have hFdisj : Pairwise (Function.onFun Disjoint F) := by
      intro γ δ hne
      apply Set.disjoint_left.mpr
      intro ω hω hω'
      exact hne ((show a ω = γ from hω).symm.trans (show a ω = δ from hω'))
    have hPsum : P = Measure.sum (fun γ => P.restrict (F γ)) := by
      simpa only [hFunion, Measure.restrict_univ] using (Measure.restrict_iUnion (μ := P) hFdisj hF)
    have hsmul (γ : Fin N → ATEArm arms) : P (F γ) • Pgamma γ = P.restrict (F γ) := by
      by_cases hγ : P (F γ) = 0
      · rw [hγ, zero_smul, Measure.restrict_eq_zero.mpr hγ]
      · change P (F γ) • ((P (F γ))⁻¹ • P.restrict (F γ)) = _
        rw [smul_smul, ENNReal.mul_inv_cancel hγ (by finiteness), one_smul]
    have hmix (f : Ω → ℝ) (hf : Integrable f P) :
        (∫ ω, f ω ∂P) = ∫ γ, (∫ ω, f ω ∂Pgamma γ) ∂A := by
      have hf' : Integrable f (Measure.sum (fun γ => P.restrict (F γ))) := hPsum ▸ hf
      calc
        _ = ∑ γ : Fin N → ATEArm arms, ∫ ω, f ω ∂P.restrict (F γ) := by
          simpa only [tsum_fintype, ← hPsum] using (integral_sum_measure hf')
        _ = _ := by
          rw [integral_fintype _ (hInt _)]
          apply Finset.sum_congr rfl
          intro γ hγ
          rw [← hsmul, integral_smul_measure]
          change (P (F γ)).toReal • _ = (A {γ}).toReal • _
          rw [hsingle]
    have hFiber (γ : Fin N → ATEArm arms) : ∀ᵐ ω ∂Pgamma γ, a ω = γ := by
      rw [ae_iff]
      change ProbabilityTheory.cond P (F γ) {ω | ¬ a ω = γ} = 0
      rw [cond_apply (hF γ)]
      have he : F γ ∩ {ω | ¬ a ω = γ} = ∅ := by
        ext ω
        change (a ω = γ ∧ ¬ a ω = γ) ↔ ω ∈ (∅ : Set Ω)
        simp
      rw [he]
      simp
    letI : MeasurableSpace (Fin N → (g : ATEArm arms) × Y g.val.2) := ⊤
    letI : DiscreteMeasurableSpace (Fin N → (g : ATEArm arms) × Y g.val.2) := ⟨fun _ => trivial⟩
    let recd (ω : Ω) (i : Fin N) : (g : ATEArm arms) × Y g.val.2 := ⟨a ω i, trial.obs ω i⟩
    have hrecd : Measurable recd := trial.measurableRecord
    have hRecordInt (f : (Fin N → (g : ATEArm arms) × Y g.val.2) → ℝ) : Integrable (fun ω => f (recd ω)) P := by
      classical
      letI : Fintype ((g : ATEArm arms) × Y g.val.2) := inferInstance
      apply Integrable.of_bound (Measurable.of_discrete.comp hrecd).aestronglyMeasurable
        (∑ z : Fin N → (g : ATEArm arms) × Y g.val.2, ‖f z‖)
      exact Filter.Eventually.of_forall fun ω => Finset.single_le_sum (fun z _ => norm_nonneg (f z)) (Finset.mem_univ (recd ω))
    let q (z : Fin N → (g : ATEArm arms) × Y g.val.2) :=
      ∑ i : Fin N, d (z i).1 * (b (z i).1 (z i).2 - mu (z i).1 i)
    have hQmeas : Measurable Q := (Measurable.of_discrete : Measurable q).comp hrecd
    have hQi : Integrable Q P := hRecordInt q
    have hQsq : Integrable (fun ω => Q ω ^ 2) P := hRecordInt (fun z => q z ^ 2)
    let t (z : Fin N → (g : ATEArm arms) × Y g.val.2) := T (fun i => (z i).1) + q z
    have ht (ω : Ω) : That ω = t (recd ω) := by
      have hh := hsplit ω
      change That ω = T (a ω) + Q ω
      linarith
    have hThatmeas : Measurable That := by
      simp only [funext ht]
      exact (Measurable.of_discrete : Measurable t).comp hrecd
    have hThati : Integrable That P := by
      rw [funext ht]
      exact hRecordInt t
    have hThatSq : Integrable (fun ω => (That ω - tau) ^ 2) P := by
      simp only [ht]
      exact hRecordInt (fun z => (t z - tau) ^ 2)
    have hcondInt (γ : Fin N → ATEArm arms) (hγ : P (F γ) ≠ 0)
        (f : Ω → ℝ) (hf : Integrable f P) : Integrable f (Pgamma γ) := by
      change Integrable f ((P (F γ))⁻¹ • P.restrict (F γ))
      exact (hf.mono_measure Measure.restrict_le_self).smul_measure (ENNReal.inv_ne_top.mpr hγ)
    have hThatMean : (∫ ω, That ω ∂P) = tau := by
      rw [hmix That hThati, ← hTMean]
      apply integral_congr_ae
      filter_upwards [hpos] with γ hγ
      letI : IsProbabilityMeasure (Pgamma γ) := cond_isProbabilityMeasure hγ
      have he : That =ᶠ[ae (Pgamma γ)] (fun ω => T γ + Q ω) := by
        filter_upwards [hFiber γ] with ω hw
        have hh := hsplit ω
        rw [hw] at hh
        linarith
      rw [integral_congr_ae he, integral_add (integrable_const _) (hcondInt γ hγ Q hQi),
        (hres γ hγ).1, integral_const]
      simp
    have hsecondFiber : (fun γ => ∫ ω, (That ω - tau) ^ 2 ∂Pgamma γ) =ᶠ[ae A]
        fun γ => (T γ - tau) ^ 2 + ProbabilityTheory.variance Q (Pgamma γ) := by
      filter_upwards [hpos] with γ hγ
      letI : IsProbabilityMeasure (Pgamma γ) := cond_isProbabilityMeasure hγ
      have he : (fun ω => (That ω - tau) ^ 2) =ᶠ[ae (Pgamma γ)]
          (fun ω => (T γ - tau) ^ 2 + (2 * (T γ - tau) * Q ω + Q ω ^ 2)) := by
        filter_upwards [hFiber γ] with ω hw
        rw [hsplit, hw]
        ring
      have hi := hcondInt γ hγ Q hQi
      have hi2 := hcondInt γ hγ _ hQsq
      have hic : Integrable (fun ω => 2 * (T γ - tau) * Q ω) (Pgamma γ) :=
        hi.const_mul (2 * (T γ - tau))
      have his : Integrable (fun ω => 2 * (T γ - tau) * Q ω + Q ω ^ 2) (Pgamma γ) :=
        hic.add hi2
      rw [integral_congr_ae he, integral_add (integrable_const ((T γ - tau) ^ 2)) his,
        integral_add hic hi2, integral_const_mul, (hres γ hγ).1,
        variance_of_integral_eq_zero hQmeas.aemeasurable (hres γ hγ).1, integral_const]
      simp
    rw [variance_eq_integral hThatmeas.aemeasurable, hThatMean, hmix _ hThatSq,
      integral_congr_ae hsecondFiber, integral_add (hInt _) (hInt _),
      variance_eq_integral (Measurable.of_discrete : Measurable T).aemeasurable, hTMean]
  /- @proof-region region.target-node.session.5dacd82670eea19f end -/

end

end Statlib.Imported

