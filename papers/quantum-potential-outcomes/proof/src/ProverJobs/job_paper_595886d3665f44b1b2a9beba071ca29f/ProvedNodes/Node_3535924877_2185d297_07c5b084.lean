import Lean
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Vocabulary
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.Base
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_3895808333_83c4dc10_de22ac52
import ProverJobs.job_paper_595886d3665f44b1b2a9beba071ca29f.ProvedNodes.Node_57289756_a1d67dca_2675d294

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
theorem row_contrast_variance_2185d297 : ∀ {S R Ω : Type*} [DecidableEq S] [DecidableEq R] [MeasurableSpace Ω]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    {n : ℕ} (hn : 2 ≤ n)
    (trial : ATETrial arms Y n Ω) (m : ATEArm arms → ℕ)
    (hmPos : ∀ g : ATEArm arms, 0 < m g)
    (hmSum : (∑ g : ATEArm arms, m g) = n)
    (hcomplete : trial.completeRandomization m)
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent)
    (b : (g : ATEArm arms) → Y g.val.2 → ℝ) (c : ATEArm arms → ℝ),
    let Allocation := Fin n → ATEArm arms
    letI : MeasurableSpace Allocation := ⊤
    let P := trial.law.toMeasure
    let A : Measure Allocation := Measure.map trial.alloc P
    let valid := fun gamma : Allocation =>
      ∀ g : ATEArm arms, (ATETrial.assigned gamma g).card = m g
    let fiber := fun gamma : Allocation => ProbabilityTheory.cond P (trial.allocEvent gamma)
    let Z := fun (i : Fin n) (g : ATEArm arms) (gamma : Allocation) =>
      if gamma i = g then (1 : ℝ) else 0
    let W := fun (i : Fin n) (ω : Ω) => trial.score b ω i
    let p := fun (i : Fin n) (g : ATEArm arms) (y : Y g.val.2) =>
      P.real (trial.potentialEvent i g y)
    let mu := fun (g : ATEArm arms) (i : Fin n) => ateWeightedMean (p i g) (b g)
    let v := fun (g : ATEArm arms) (i : Fin n) => ateWeightedVar (p i g) (b g)
    let theta := fun g : ATEArm arms => atePopMean (mu g)
    let vbar := fun g : ATEArm arms => atePopMean (v g)
    let S_mu := fun (g h : ATEArm arms) => atePopCov (mu g) (mu h)
    let estimate := fun ω : Ω => ∑ g : ATEArm arms, c g * trial.armMean m b g ω
    let tau := ∑ g : ATEArm arms, c g * theta g
    let tauUnit := fun i : Fin n => ∑ g : ATEArm arms, c g * mu g i
    let T := atePopCov tauUnit tauUnit
    let D := fun gamma : Allocation => ∑ g : ATEArm arms,
      c g * ((∑ i : Fin n, Z i g gamma * mu g i) / (m g : ℝ) - theta g)
    let Q := fun ω : Ω => ∑ i : Fin n,
      (c (trial.alloc ω i) / (m (trial.alloc ω i) : ℝ)) *
        (W i ω - mu (trial.alloc ω i) i)
    let VA := ProbabilityTheory.variance D A
    let VQ := fun gamma : Allocation => ProbabilityTheory.variance Q (fiber gamma)
    let VbarQ := ∫ gamma, VQ gamma ∂A
    (∀ ω : Ω, estimate ω - tau = D (trial.alloc ω) + Q ω) ∧
    (∫ gamma, D gamma ∂A) = 0 ∧
    (∀ gamma : Allocation, valid gamma → (∫ ω, Q ω ∂(fiber gamma)) = 0) ∧
    T = (∑ g : ATEArm arms, ∑ h : ATEArm arms, c g * c h * S_mu g h) ∧
    0 ≤ T ∧
    VA = (∑ g : ATEArm arms, c g ^ (2 : ℕ) / (m g : ℝ) * S_mu g g) - T / (n : ℝ) ∧
    (∀ gamma : Allocation, valid gamma →
      VQ gamma = ∑ g : ATEArm arms,
        (c g ^ (2 : ℕ) / (m g : ℝ) ^ (2 : ℕ)) * (∑ i : Fin n, Z i g gamma * v g i)) ∧
    VbarQ = (∑ g : ATEArm arms, c g ^ (2 : ℕ) / (m g : ℝ) * vbar g) ∧
    (∫ ω, (Q ω) ^ (2 : ℕ) ∂P) = VbarQ ∧
    (∫ ω, estimate ω ∂P) = tau ∧
    ProbabilityTheory.variance estimate P = VA + VbarQ := by
  /- @proof-region region.target-node.session.c07ca94ef2dc6aa2 begin -/
  classical
  intro S R Ω _ _ _ arms Y _ n hn trial m hmPos hmSum hcomplete hconsistent hrandomized hindep b c
  intro Allocation P A valid fiber Z W p mu v theta vbar S_mu estimate tau tauUnit T D Q VA VQ VbarQ
  letI : MeasurableSpace Allocation := ⊤
  letI : DiscreteMeasurableSpace Allocation := ⟨fun _ => trivial⟩
  let admissible : Finset Allocation := Finset.univ.filter valid
  have hmem (a : Allocation) : a ∈ admissible ↔ valid a := by simp [admissible]
  have hf := trial_fiber_laws_83c4dc10 trial m hmPos hmSum hcomplete hconsistent hrandomized hindep b
  dsimp only at hf
  obtain ⟨hsupport, hmass, hmix, hlocal, _, hmixR, _⟩ := hf
  have hlocal' (a : Allocation) (ha : valid a) := hlocal a (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, valid] using ha)
  have hc := hcomplete
  unfold ATETrial.completeRandomization at hc
  let Record := Σ g : ATEArm arms, Y g.val.2
  letI : MeasurableSpace Record := ⊤
  letI : DiscreteMeasurableSpace Record := ⟨fun _ => trivial⟩
  letI : MeasurableSpace (Fin n → Record) := ⊤
  letI : DiscreteMeasurableSpace (Fin n → Record) := ⟨fun _ => trivial⟩
  have hrec : Measurable (fun ω i => (trial.record ω i : Record)) := trial.measurableRecord
  have haMeas : Measurable trial.alloc := by
    exact (Measurable.of_discrete (f := fun (a : Fin n → Record) i => (a i).1)).comp hrec
  have hWMeas (i : Fin n) : Measurable (W i) := by
    exact (Measurable.of_discrete (f := fun a : Fin n → Record => b (a i).1 (a i).2)).comp hrec
  letI : IsProbabilityMeasure A := Measure.isProbabilityMeasure_map haMeas.aemeasurable
  have hmap (a : Allocation) : A {a} = P (trial.allocEvent a) :=
    Measure.map_apply haMeas (measurableSet_singleton a)
  have hcard : Measure.count {a : Allocation | valid a} = (admissible.card : ENNReal) := by
    rw [Measure.count_apply_finite _ (Set.toFinite _)]
    rw [Set.Finite.toFinset_setOf]
  have hu : A = uniformOn {a : Allocation | valid a} := by
    apply Measure.ext_of_singleton
    intro a
    rw [hmap]
    have hreal : P.real (trial.allocEvent a) = if valid a then (admissible.card : ℝ)⁻¹ else 0 := by
      simpa only [P, valid, admissible] using hc a
    rw [uniformOn, cond_apply MeasurableSet.of_discrete, hcard]
    rw [Set.inter_comm]
    by_cases ha : valid a
    · have hi : ({a} : Set Allocation) ∩ {a | valid a} = {a} := by
        ext x
        simp +contextual [ha]
      have hc1 : Measure.count ({a} : Set Allocation) = 1 := by simp
      rw [hi, hc1, mul_one]
      have hc0 : admissible.card ≠ 0 := Finset.card_ne_zero.mpr ⟨a, (hmem a).2 ha⟩
      apply (ENNReal.toReal_eq_toReal (measure_ne_top P _) (ENNReal.inv_ne_top.mpr (by exact_mod_cast hc0))).mp
      simpa [Measure.real, ha, ENNReal.toReal_inv] using hreal
    · have hi : ({a} : Set Allocation) ∩ {a | valid a} = ∅ := by
        ext x
        simp +contextual [ha]
      rw [hi]
      simp only [measure_empty, mul_zero]
      apply (ENNReal.toReal_eq_toReal (measure_ne_top P _) (by simp)).mp
      simpa [Measure.real, ha] using hreal
  let Ap : ProbabilityMeasure Allocation := ⟨A, inferInstance⟩
  have hfixed := fixed_allocation_moments_a1d67dca arms n hn m hmPos hmSum Ap hu mu
  dsimp only at hfixed
  let H (g : ATEArm arms) (a : Allocation) := (∑ i : Fin n, Z i g a * mu g i) / (m g : ℝ)
  have hH (g : ATEArm arms) : (∫ a, H g a ∂A) = theta g := hfixed.2.1 g
  have hcov (g h : ATEArm arms) : covariance (H g) (H h) A =
      ((if g = h then (1 : ℝ) else 0) / (m g : ℝ) - 1 / (n : ℝ)) * S_mu g h := hfixed.2.2 g h
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hmR (g : ATEArm arms) : (m g : ℝ) ≠ 0 := by exact_mod_cast (hmPos g).ne'
  have hTpos : 0 ≤ T := by
    change 0 ≤ atePopCov tauUnit tauUnit
    unfold atePopCov
    apply div_nonneg
    · exact Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact sub_nonneg.mpr hn1
  have hcenter (i : Fin n) : tauUnit i - atePopMean tauUnit =
      ∑ g : ATEArm arms, c g * (mu g i - theta g) := by
    have he : atePopMean tauUnit = tau := by
      simp only [atePopMean, tauUnit, tau, theta]
      rw [Finset.sum_comm]
      simp only [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro g _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]
    simp only [tauUnit, tau, mul_sub, Finset.sum_sub_distrib]
  have hT : T = ∑ g : ATEArm arms, ∑ h : ATEArm arms, c g * c h * S_mu g h := by
    simp only [T, S_mu, atePopCov, hcenter, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro i _
    change (c h * (mu h i - theta h) * (c g * (mu g i - theta g))) / _ =
      c g * c h * ((mu g i - theta g) * (mu h i - theta h) / _)
    ring
  have hLpFact {α : Type _} {β : Type _} [MeasurableSpace α] [MeasurableSpace β]
      [Finite β] [DiscreteMeasurableSpace β] {M : Measure α} [IsFiniteMeasure M]
      {f : α → β} (hf : Measurable f) (k : β → ℝ) (q : ENNReal) :
      MemLp (fun a => k (f a)) q M := by
    obtain ⟨C, hC⟩ := (Set.finite_range (fun a => ‖k a‖)).bddAbove
    exact MemLp.of_bound (Measurable.of_discrete.comp hf).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun a => hC (Set.mem_range_self (f a))))
  have hIntA (f : Allocation → ℝ) : Integrable f A :=
    (hLpFact measurable_id f 2).integrable (by norm_num)
  have hD : (∫ a, D a ∂A) = 0 := by
    change (∫ a, ∑ g : ATEArm arms, c g * (H g a - theta g) ∂A) = 0
    rw [integral_finset_sum _ (fun g _ => hIntA _)]
    simp only [integral_const_mul]
    apply Finset.sum_eq_zero
    intro g _
    rw [integral_sub (hIntA _) (hIntA _), hH]
    simp [integral_const]
  have hcollapse (a : Allocation) (F : (g : ATEArm arms) → Fin n → ℝ) :
      (∑ g : ATEArm arms, ∑ i : Fin n, Z i g a * F g i) = ∑ i : Fin n, F (a i) i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp [Z, ite_mul, eq_comm]
  have hsplit (ω : Ω) : estimate ω - tau = D (trial.alloc ω) + Q ω := by
    have harm (g : ATEArm arms) : trial.armMean m b g ω =
        (∑ i : Fin n, Z i g (trial.alloc ω) * W i ω) / (m g : ℝ) := by
      simp [ATETrial.armMean, ATETrial.assigned, Finset.sum_filter, Z, W, ite_mul]
    have hw (F : (g : ATEArm arms) → Fin n → ℝ) :
        (∑ g : ATEArm arms, c g * ((∑ i : Fin n, Z i g (trial.alloc ω) * F g i) / (m g : ℝ))) =
          ∑ i : Fin n, (c (trial.alloc ω i) / (m (trial.alloc ω i) : ℝ)) * F (trial.alloc ω i) i := by
      rw [← hcollapse (trial.alloc ω) (fun g i => (c g / (m g : ℝ)) * F g i)]
      apply Finset.sum_congr rfl
      intro g _
      simp only [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    simp only [estimate, harm, D, mul_sub, Finset.sum_sub_distrib]
    rw [hw (fun _ i => W i ω), hw mu]
    simp only [Q, mul_sub, Finset.sum_sub_distrib]
    ring
  have hAint (f : Allocation → ℝ) : (∫ a, f a ∂A) =
      ∑ a ∈ admissible, A.real {a} * f a := by
    rw [integral_fintype f (hIntA f)]
    change _ = ∑ a ∈ Finset.univ.filter valid, A.real {a} * f a
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : valid a
    · rw [if_pos ha]
      rfl
    · have hzero : A.real {a} = 0 := by
        unfold Measure.real
        rw [hmap]
        have he : P.real (trial.allocEvent a) = if valid a then (admissible.card : ℝ)⁻¹ else 0 := hc a
        simpa only [ha, if_false, Measure.real] using he
      rw [if_neg ha, hzero, zero_smul]
  have hLpRecord {M : Measure Ω} [IsFiniteMeasure M] (k : (Fin n → Record) → ℝ)
      (q : ENNReal) : MemLp (fun ω => k (fun i => trial.record ω i)) q M := by
    obtain ⟨C, hC⟩ := (Set.finite_range (fun a => ‖k a‖)).bddAbove
    exact MemLp.of_bound (Measurable.of_discrete.comp hrec).aestronglyMeasurable C
      (Filter.Eventually.of_forall (fun ω => hC (Set.mem_range_self (fun i => trial.record ω i))))
  have hIntP (k : (Fin n → Record) → ℝ) :
      Integrable (fun ω => k (fun i => trial.record ω i)) P :=
    (hLpRecord k 2).integrable (by norm_num)
  have hIntQ : Integrable Q P := by
    exact hIntP (fun a => ∑ i : Fin n, (c (a i).1 / (m (a i).1 : ℝ)) *
      (b (a i).1 (a i).2 - mu (a i).1 i))
  have hIntQ2 : Integrable (fun ω => Q ω ^ 2) P := by
    exact hIntP (fun a => (∑ i : Fin n, (c (a i).1 / (m (a i).1 : ℝ)) *
      (b (a i).1 (a i).2 - mu (a i).1 i)) ^ 2)
  have hae (a : Allocation) (ha : valid a) : ∀ᵐ ω ∂(fiber a), trial.alloc ω = a := by
    letI : IsProbabilityMeasure (fiber a) := (hlocal' a ha).1
    have hset : MeasurableSet (trial.allocEvent a) := haMeas (measurableSet_singleton a)
    rw [ae_iff]
    change fiber a (trial.allocEvent a)ᶜ = 0
    rw [measure_compl hset (measure_ne_top _ _)]
    have hone : fiber a (trial.allocEvent a) = 1 := (hlocal' a ha).2.1
    simp [hone]
  let K (a : Allocation) (i : Fin n) := c (a i) / (m (a i) : ℝ)
  let U (a : Allocation) (i : Fin n) (ω : Ω) := K a i * (W i ω - mu (a i) i)
  have hQae (a : Allocation) (ha : valid a) :
      Q =ᶠ[ae (fiber a)] (∑ i : Fin n, U a i) := by
    filter_upwards [hae a ha] with ω hω
    simp [Q, U, K, hω]
  have hWlp (a : Allocation) (ha : valid a) (i : Fin n) : MemLp (W i) 2 (fiber a) := by
    letI : IsProbabilityMeasure (fiber a) := (hlocal' a ha).1
    exact hLpRecord (fun r => b (r i).1 (r i).2) 2
  have hUlp (a : Allocation) (ha : valid a) (i : Fin n) : MemLp (U a i) 2 (fiber a) := by
    letI : IsProbabilityMeasure (fiber a) := (hlocal' a ha).1
    exact hLpRecord (fun r => K a i * (b (r i).1 (r i).2 - mu (a i) i)) 2
  have hQ (a : Allocation) (ha : valid a) : (∫ ω, Q ω ∂(fiber a)) = 0 := by
    letI : IsProbabilityMeasure (fiber a) := (hlocal' a ha).1
    rw [integral_congr_ae (hQae a ha)]
    simp only [Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (hUlp a ha i).integrable (by norm_num))]
    apply Finset.sum_eq_zero
    intro i _
    have hmean : (∫ ω, W i ω ∂(fiber a)) = mu (a i) i := (hlocal' a ha).2.2.2.2.2 i |>.1
    simp only [U, integral_const_mul]
    rw [integral_sub ((hWlp a ha i).integrable (by norm_num)) (integrable_const _), hmean]
    simp [integral_const]
  have hVQ (a : Allocation) (ha : valid a) : VQ a = ∑ g : ATEArm arms,
      (c g ^ 2 / (m g : ℝ) ^ 2) * (∑ i : Fin n, Z i g a * v g i) := by
    letI : IsProbabilityMeasure (fiber a) := (hlocal' a ha).1
    change variance Q (fiber a) = _
    rw [variance_congr (hQae a ha), IndepFun.variance_sum (fun i _ => hUlp a ha i)]
    · simp only [Finset.mul_sum]
      have he (g : ATEArm arms) (i : Fin n) :
          c g ^ 2 / (m g : ℝ) ^ 2 * (Z i g a * v g i) =
            Z i g a * (c g ^ 2 / (m g : ℝ) ^ 2 * v g i) := by ring
      simp only [he]
      rw [hcollapse]
      apply Finset.sum_congr rfl
      intro i _
      have hv : variance (W i) (fiber a) = v (a i) i := (hlocal' a ha).2.2.2.2.2 i |>.2
      simp only [U, variance_const_mul]
      rw [variance_sub_const (hWMeas i).aestronglyMeasurable, hv]
      simp [K, div_pow]
    · intro i _ j _ hij
      have hind : iIndepFun W (fiber a) := (hlocal' a ha).2.2.2.2.1
      exact (hind.indepFun hij).comp (show Measurable (fun x => K a i * (x - mu (a i) i)) by fun_prop)
        (show Measurable (fun x => K a j * (x - mu (a j) j)) by fun_prop)
  let L (g : ATEArm arms) (a : Allocation) := c g * (H g a - theta g)
  have hVA : VA = (∑ g : ATEArm arms, c g ^ 2 / (m g : ℝ) * S_mu g g) - T / (n : ℝ) := by
    have hL : D = ∑ g : ATEArm arms, L g := by
      funext a
      simp only [D, L, H, Finset.sum_apply]
    change variance D A = _
    rw [hL, variance_sum (X := L) (fun g => hLpFact measurable_id (L g) 2)]
    have he (g h : ATEArm arms) : covariance (L g) (L h) A =
        (if g = h then c g ^ 2 / (m g : ℝ) * S_mu g g else 0) -
          (c g * c h * S_mu g h) / (n : ℝ) := by
      simp only [L, covariance_const_mul_left, covariance_const_mul_right]
      rw [covariance_sub_const_left (hIntA (H g)), covariance_sub_const_right (hIntA (H h)), hcov g h]
      by_cases hh : g = h
      · simp only [if_pos hh]
        rw [hh]
        ring
      · simp only [if_neg hh, zero_div, zero_sub]
        ring
    simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [hT]
    simp only [Finset.sum_div]
  let V (a : Allocation) := ∑ g : ATEArm arms,
    (c g ^ 2 / (m g : ℝ) ^ 2) * (∑ i : Fin n, Z i g a * v g i)
  have hVbar : VbarQ = ∑ g : ATEArm arms, c g ^ 2 / (m g : ℝ) * vbar g := by
    have he : VbarQ = ∫ a, V a ∂A := by
      change (∫ a, VQ a ∂A) = _
      rw [hAint VQ, hAint V]
      exact Finset.sum_congr rfl (fun a ha => congrArg (A.real {a} * ·) (hVQ a ((hmem a).1 ha)))
    rw [he]
    change (∫ a, ∑ g : ATEArm arms, (c g ^ 2 / (m g : ℝ) ^ 2) *
      (∑ i : Fin n, Z i g a * v g i) ∂A) = _
    rw [integral_finset_sum _ (fun g _ => hIntA _)]
    apply Finset.sum_congr rfl
    intro g _
    simp only [integral_const_mul]
    rw [integral_finset_sum _ (fun i _ => hIntA _)]
    have hZ (i : Fin n) : (∫ a, Z i g a ∂A) = (m g : ℝ) / (n : ℝ) := hfixed.1 i g
    simp only [mul_comm (Z _ _ _) (v _ _), integral_const_mul, hZ]
    change (c g ^ 2 / (m g : ℝ) ^ 2) * (∑ i : Fin n, v g i * ((m g : ℝ) / (n : ℝ))) =
      (c g ^ 2 / (m g : ℝ)) * ((∑ i : Fin n, v g i) / (n : ℝ))
    rw [← Finset.sum_mul]
    field_simp [hmR g, hnR]
  have hMix (F : Ω → ℝ) (hF : Integrable F P) : (∫ ω, F ω ∂P) =
      ∑ a ∈ admissible, A.real {a} * (∫ ω, F ω ∂(fiber a)) := by
    let B : Finset Allocation := @Finset.filter Allocation valid (Classical.decPred valid) Finset.univ
    have he : B = admissible := by
      ext a
      simp [B, hmem]
    have hh : (∫ ω, F ω ∂P) = ∑ a ∈ B, A.real {a} * (∫ ω, F ω ∂(fiber a)) := hmixR F hF
    simpa only [he] using hh
  have hQint : (∫ ω, Q ω ∂P) = 0 := by
    rw [hMix Q hIntQ]
    exact Finset.sum_eq_zero (fun a ha => by rw [hQ a ((hmem a).1 ha), mul_zero])
  have hQMeas : Measurable Q := by
    exact (Measurable.of_discrete (f := fun a : Fin n → Record =>
      ∑ i : Fin n, (c (a i).1 / (m (a i).1 : ℝ)) *
      (b (a i).1 (a i).2 - mu (a i).1 i))).comp hrec
  have hVQa (a : Allocation) (ha : valid a) : (∫ ω, Q ω ^ 2 ∂(fiber a)) = VQ a := by
    change _ = variance Q (fiber a)
    rw [variance_eq_integral hQMeas.aemeasurable, hQ a ha]
    simp
  have hQ2 : (∫ ω, Q ω ^ 2 ∂P) = VbarQ := by
    rw [hMix _ hIntQ2]
    change _ = ∫ a, VQ a ∂A
    rw [hAint VQ]
    exact Finset.sum_congr rfl (fun a ha => congrArg (A.real {a} * ·) (hVQa a ((hmem a).1 ha)))
  have hDP : (∫ ω, D (trial.alloc ω) ∂P) = 0 := by
    rw [← integral_map haMeas.aemeasurable (Measurable.of_discrete (f := D)).aestronglyMeasurable]
    exact hD
  have hIntDP : Integrable (fun ω => D (trial.alloc ω)) P :=
    hIntP (fun a => D (fun i => (a i).1))
  have hEstEq : estimate = fun ω => (D (trial.alloc ω) + Q ω) + tau := by
    funext ω
    linarith [hsplit ω]
  have hEst : (∫ ω, estimate ω ∂P) = tau := by
    have hadd : Integrable (fun ω => D (trial.alloc ω) + Q ω) P := hIntDP.add hIntQ
    rw [hEstEq, integral_add hadd (integrable_const tau), integral_add hIntDP hIntQ, hDP, hQint]
    simp [integral_const]
  have hVA2 : (∫ a, D a ^ 2 ∂A) = VA := by
    change _ = variance D A
    rw [variance_eq_integral (Measurable.of_discrete (f := D)).aemeasurable, hD]
    simp
  have hEstMeas : Measurable estimate := by
    rw [hEstEq]
    exact (((Measurable.of_discrete (f := D)).comp haMeas).add hQMeas).add measurable_const
  have hFinal : variance estimate P = VA + VbarQ := by
    rw [variance_eq_integral hEstMeas.aemeasurable, hEst]
    simp only [hsplit]
    have hIntSum : Integrable (fun ω => (D (trial.alloc ω) + Q ω) ^ 2) P := by
      exact hIntP (fun a => (D (fun i => (a i).1) + ∑ i : Fin n,
        (c (a i).1 / (m (a i).1 : ℝ)) * (b (a i).1 (a i).2 - mu (a i).1 i)) ^ 2)
    rw [hMix _ hIntSum, ← hVA2]
    change _ = (∫ a, D a ^ 2 ∂A) + ∫ a, VQ a ∂A
    rw [hAint (fun a => D a ^ 2), hAint VQ, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ham
    have ha := (hmem a).1 ham
    letI : IsProbabilityMeasure (fiber a) := (hlocal' a ha).1
    have he : (fun ω => (D (trial.alloc ω) + Q ω) ^ 2) =ᶠ[ae (fiber a)]
        fun ω => (D a ^ 2 + (2 * D a) * Q ω) + Q ω ^ 2 := by
      filter_upwards [hae a ha] with ω hω
      change (D (trial.alloc ω) + Q ω) ^ 2 = _
      rw [hω]
      ring
    rw [integral_congr_ae he]
    have hIQ : Integrable Q (fiber a) := by
      exact (hLpRecord (fun r => ∑ i : Fin n, (c (r i).1 / (m (r i).1 : ℝ)) *
        (b (r i).1 (r i).2 - mu (r i).1 i)) 2).integrable (by norm_num)
    have hIQ2 : Integrable (fun ω => Q ω ^ 2) (fiber a) := by
      exact (hLpRecord (fun r => (∑ i : Fin n, (c (r i).1 / (m (r i).1 : ℝ)) *
        (b (r i).1 (r i).2 - mu (r i).1 i)) ^ 2) 2).integrable (by norm_num)
    have hICQ : Integrable (fun ω => (2 * D a) * Q ω) (fiber a) := hIQ.const_mul _
    have hIC : Integrable (fun _ : Ω => D a ^ 2) (fiber a) := integrable_const _
    have hICadd : Integrable (fun ω => D a ^ 2 + (2 * D a) * Q ω) (fiber a) := hIC.add hICQ
    rw [integral_add hICadd hIQ2, integral_add hIC hICQ, integral_const_mul, hQ a ha, hVQa a ha]
    simp [integral_const, mul_add]
  exact ⟨hsplit, hD, hQ, hT, hTpos, hVA, hVQ, hVbar, hQ2, hEst, hFinal⟩
  /- @proof-region region.target-node.session.c07ca94ef2dc6aa2 end -/

end

end Statlib.Imported

