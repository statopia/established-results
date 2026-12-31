import Lean
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Vocabulary
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.ProvedNodes
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Base

namespace PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported

theorem paper_b4cb5f86864541ea9f6f90c14f79621e
    {S R : Type*} [Finite S] [Finite R] [DecidableEq S] [DecidableEq R]
    (Y : R → Type*) [∀ r : R, Fintype (Y r)]
    (arms : Finset (S × R)) (n : ℕ) (hnTwo : 2 ≤ n)
    (size : ATEArm arms → ℕ)
    (hsizePos : ∀ g : ATEArm arms, 0 < size g)
    (hsizeSum : (∑ g : ATEArm arms, size g) = n)
    (d : ℕ) (rho : Fin n → S → ATEMatrix d)
    (hrho : ∀ (i : Fin n) (s : S),
      (rho i s).PosSemidef ∧ Matrix.trace (rho i s) = 1)
    (M : (r : R) → Y r → ATEMatrix d)
    (hMPos : ∀ (r : R) (y : Y r), (M r y).PosSemidef)
    (hMSum : ∀ r : R, (∑ y : Y r, M r y) = (1 : ATEMatrix d))
    {Ω : Type*} [MeasurableSpace Ω]
    (trial : ATETrial arms Y n Ω)
    (hcomplete : trial.completeRandomization size)
    (hborn : ∀ (i : Fin n) (g : ATEArm arms) (y : Y g.val.2),
      trial.law.toMeasure.real (trial.potentialEvent i g y) =
        ateBorn (M g.val.2 y) (rho i g.val.1))
    (hconsistent : trial.quantumConsistency)
    (hrandomized : trial.randomizedAssignment)
    (hindep : trial.conditionallyIndependent)
    (score : (g : ATEArm arms) → Y g.val.2 → ℝ) :
    let p := fun (g : ATEArm arms) (i : Fin n) (y : Y g.val.2) =>
      ateBorn (M g.val.2 y) (rho i g.val.1)
    let mu := fun (g : ATEArm arms) (i : Fin n) =>
      ateWeightedMean (p g i) (score g)
    let vbar := fun g : ATEArm arms =>
      atePopMean (fun i : Fin n => ateWeightedVar (p g i) (score g))
    let sMuSq := fun g : ATEArm arms => atePopCov (mu g) (mu g)
    let thetaHat := trial.armMean size score
    let P := trial.law.toMeasure
    (∀ c : ATEArm arms → ℝ,
      let tau := fun i : Fin n => ∑ g : ATEArm arms, c g * mu g i
      let tauHat := fun ω : Ω => ∑ g : ATEArm arms, c g * thetaHat g ω
      ProbabilityTheory.variance tauHat P =
        (∑ g : ATEArm arms, (c g ^ (2 : ℕ) / (size g : ℝ)) * (sMuSq g + vbar g)) -
          atePopCov tau tau / (n : ℝ)) ∧
    (∀ g : ATEArm arms,
      ProbabilityTheory.variance (thetaHat g) P =
        (1 / (size g : ℝ) - 1 / (n : ℝ)) * sMuSq g + vbar g / (size g : ℝ))
:= by
  /- @proof-region region.root.2a6c212a65d0 begin -/
  classical
  intro p mu vbar sMuSq thetaHat P
  letI : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure trial.law.toMeasure)
  have contrast (c : ATEArm arms → ℝ) :
      Var[(fun ω => ∑ g, c g * thetaHat g ω); P] =
        (∑ g, c g ^ 2 / (size g : ℝ) * (sMuSq g + vbar g)) -
          atePopCov (fun i => ∑ g, c g * mu g i) (fun i => ∑ g, c g * mu g i) / (n : ℝ) := by
    unfold ATETrial.completeRandomization at hcomplete
    unfold ATETrial.quantumConsistency at hconsistent
    unfold ATETrial.randomizedAssignment at hrandomized
    unfold ATETrial.conditionallyIndependent at hindep
    let C := trial.allocEvent
    let w : (Fin n → ATEArm arms) → ℝ := fun a => P.real (C a)
    have hwNonneg (a : Fin n → ATEArm arms) : 0 ≤ w a := measureReal_nonneg
    have hwConst (a b : Fin n → ATEArm arms)
        (ha : ∀ g, (ATETrial.assigned a g).card = size g)
        (hb : ∀ g, (ATETrial.assigned b g).card = size g) : w a = w b := by
      change trial.law.toMeasure.real (trial.allocEvent a) =
        trial.law.toMeasure.real (trial.allocEvent b)
      rw [hcomplete a, hcomplete b, if_pos ha, if_pos hb]
    have hwZero (a : Fin n → ATEArm arms)
        (ha : ¬ ∀ g, (ATETrial.assigned a g).card = size g) : w a = 0 := by
      change trial.law.toMeasure.real (trial.allocEvent a) = 0
      rw [hcomplete a, if_neg ha]
    let Rec := (g : ATEArm arms) × Y g.val.2
    have hRecordMeas (s : Set (Fin n → Rec)) : MeasurableSet (trial.record ⁻¹' s) :=
      trial.measurableRecord (by trivial)
    have hRecord (i : Fin n) (r : Rec) : MeasurableSet {ω | trial.record ω i = r} :=
      hRecordMeas {x | x i = r}
    have hCMeas (a : Fin n → ATEArm arms) : MeasurableSet (C a) := by
      have he : C a = ⋂ i : Fin n, ⋃ y : Y (a i).val.2,
          {ω | trial.record ω i = ⟨a i, y⟩} := by
        ext ω
        constructor
        · intro hω
          change trial.alloc ω = a at hω
          subst a
          exact Set.mem_iInter.mpr fun i => Set.mem_iUnion.mpr ⟨trial.obs ω i, rfl⟩
        · intro hω
          funext i
          obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hω i)
          exact congrArg Sigma.fst (show trial.record ω i = ⟨a i, y⟩ from hy)
      rw [he]
      exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun y =>
        hRecord i ⟨a i, y⟩
    have hCDisj : Pairwise (fun a b => Disjoint (C a) (C b)) := by
      intro a b hab
      rw [Set.disjoint_left]
      intro ω ha hb
      exact hab (ha.symm.trans hb)
    have hCCover : (⋃ a, C a) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro ω
      exact Set.mem_iUnion.mpr ⟨trial.alloc ω, rfl⟩
    have hwTotal : (∑ a, w a) = 1 := by
      have he : P Set.univ = ∑ a, P (C a) := by
        rw [← hCCover, measure_iUnion hCDisj hCMeas, tsum_fintype]
      change (∑ a, (P (C a)).toReal) = 1
      rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top P (C a)), ← he]
      exact probReal_univ
    let D : (Fin n → ATEArm arms) → ℝ := fun a =>
      ∑ g, (c g / (size g : ℝ)) * ∑ i ∈ ATETrial.assigned a g, mu g i
    let v (g : ATEArm arms) (i : Fin n) := ateWeightedVar (p g i) (score g)
    let V : (Fin n → ATEArm arms) → ℝ := fun a =>
      ∑ g, (c g ^ 2 / (size g : ℝ) ^ 2) * ∑ i ∈ ATETrial.assigned a g, v g i
    have hAssignment := fixed_array_assignment_contrast_variance_b4b2ea65 n hnTwo size
      hsizePos hsizeSum w hwNonneg hwTotal hwConst hwZero mu c
    have hBMeas (i : Fin n) (g : ATEArm arms) (y : Y g.val.2) :
        MeasurableSet (trial.potentialEvent i g y) :=
      trial.measurablePotential i g (t := {y}) (by trivial)
    letI : Fintype Rec := inferInstanceAs (Fintype ((g : ATEArm arms) × Y g.val.2))
    have hfilter (a : Fin n → ATEArm arms) (g : ATEArm arms) :
        ATETrial.assigned a g = Finset.univ.filter (fun i => a i = g) := by
      ext i
      simp [ATETrial.assigned, eq_comm]
    have hgroup (a : Fin n → ATEArm arms) (k : ATEArm arms → ℝ)
        (x : ATEArm arms → Fin n → ℝ) :
        (∑ g, k g * ∑ i ∈ ATETrial.assigned a g, x g i) =
          ∑ i, k (a i) * x (a i) i := by
      simp only [hfilter, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      simp
    let H : Ω → ℝ := fun ω => ∑ g, c g * thetaHat g ω
    have hHunit (ω : Ω) : H ω =
        ∑ i, (c (trial.alloc ω i) / (size (trial.alloc ω i) : ℝ)) * trial.score score ω i := by
      change (∑ g, c g * ((∑ i ∈ ATETrial.assigned (trial.alloc ω) g,
        trial.score score ω i) / (size g : ℝ))) = _
      calc
        _ = ∑ g, (c g / (size g : ℝ)) * (∑ i ∈ ATETrial.assigned (trial.alloc ω) g,
            trial.score score ω i) := by
          apply Finset.sum_congr rfl
          intro g _
          ring
        _ = _ := hgroup (trial.alloc ω) (fun g => c g / (size g : ℝ))
          (fun _ i => trial.score score ω i)
    let Hrec : (Fin n → Rec) → ℝ := fun r =>
      ∑ i, (c (r i).1 / (size (r i).1 : ℝ)) * score (r i).1 (r i).2
    have hHrec : H = Hrec ∘ trial.record := by
      funext ω
      exact hHunit ω
    have hHMeas : Measurable H := by
      rw [hHrec]
      intro s _
      exact hRecordMeas (Hrec ⁻¹' s)
    have hHBound (ω : Ω) : ‖H ω‖ ≤ ∑ r : Fin n → Rec, ‖Hrec r‖ := by
      rw [hHrec]
      exact Finset.single_le_sum (fun r _ => norm_nonneg (Hrec r)) (Finset.mem_univ (trial.record ω))
    have hHInt : Integrable H P :=
      Integrable.of_bound hHMeas.aestronglyMeasurable _ (Filter.Eventually.of_forall hHBound)
    have hHSqInt : Integrable (fun ω => H ω ^ (2 : ℕ)) P := by
      refine Integrable.of_bound (hHMeas.pow_const (2 : ℕ)).aestronglyMeasurable
        ((∑ r : Fin n → Rec, ‖Hrec r‖) ^ 2) (Filter.Eventually.of_forall ?_)
      intro ω
      rw [norm_pow]
      nlinarith [hHBound ω, norm_nonneg (H ω)]
    have hCell (a : Fin n → ATEArm arms) (ha : 0 < P.real (C a)) :
        ((∫ ω in C a, H ω ∂P), (∫ ω in C a, (H ω - D a) ^ (2 : ℕ) ∂P)) =
          (P.real (C a) * D a, P.real (C a) * V a) := by
      let O (i : Fin n) (y : Y (a i).val.2) : Set Ω :=
        C a ∩ {ω | trial.record ω i = ⟨a i, y⟩}
      let B (i : Fin n) (y : Y (a i).val.2) := trial.potentialEvent i (a i) y
      let b (i : Fin n) := c (a i) / (size (a i) : ℝ)
      have hOCover (i : Fin n) : (⋃ y, O i y) = C a := by
        ext ω
        constructor
        · intro hω
          obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hω
          exact hy.1
        · intro hω
          change trial.alloc ω = a at hω
          subst a
          exact Set.mem_iUnion.mpr ⟨trial.obs ω i, rfl, rfl⟩
      have hODisj (i : Fin n) (y z : Y (a i).val.2) (hyz : y ≠ z) : Disjoint (O i y) (O i z) := by
        rw [Set.disjoint_left]
        intro ω hy hz
        have h : (⟨a i, y⟩ : Rec) = ⟨a i, z⟩ := hy.2.symm.trans hz.2
        cases h
        exact hyz rfl
      have hCons (i : Fin n) (y : Y (a i).val.2) :
          P.real (O i y) / P.real (C a) = P.real (C a ∩ B i y) / P.real (C a) := by
        simpa only [ATETrial.condProb, Set.inter_comm, O, B, C, P] using hconsistent a ha i y
      have hFactor (t : Fin n → Rec) :
          P.real (C a ∩ {ω | ∀ i, trial.record ω i = t i}) / P.real (C a) =
            ∏ i, P.real (C a ∩ {ω | trial.record ω i = t i}) / P.real (C a) := by
        simpa only [ATETrial.condProb, Set.inter_comm, C, P] using hindep a ha t
      have hInd (i j : Fin n) (hij : i ≠ j) (y : Y (a i).val.2) (z : Y (a j).val.2) :
          P.real (O i y ∩ O j z) / P.real (C a) =
            (P.real (O i y) / P.real (C a)) * (P.real (O j z) / P.real (C a)) :=
        finite_record_pairwise_conditional_marginals_571ae36e P (C a) (hCMeas a) ha
          trial.record hRecord hFactor i j hij ⟨a i, y⟩ ⟨a j, z⟩
      have hScored (ω : Ω) (hω : ω ∈ C a) : H ω =
          ∑ i, b i * ∑ y, (O i y).indicator (fun _ => score (a i) y) ω := by
        rw [hHunit]
        change trial.alloc ω = a at hω
        subst a
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        change score (trial.alloc ω i) (trial.obs ω i) = _
        have he (y : Y (trial.alloc ω i).val.2) : ω ∈ O i y ↔ y = trial.obs ω i := by
          constructor
          · intro hy
            have hh : (⟨trial.alloc ω i, trial.obs ω i⟩ : Rec) = ⟨trial.alloc ω i, y⟩ := hy.2
            cases hh
            rfl
          · rintro rfl
            exact ⟨rfl, rfl⟩
        simp [Set.indicator, he]
      have hm := conditional_scored_contrast_moments_1042a3c0 P (C a) (hCMeas a) ha
        (fun i => Y (a i).val.2) O B (fun i y => (hCMeas a).inter (hRecord i ⟨a i, y⟩))
        (fun i y => hBMeas i (a i) y) hOCover hODisj hCons
        (fun i y => hrandomized i (a i) y a) hInd (fun i => score (a i)) b H hHMeas hScored
      dsimp only at hm
      have hp (i : Fin n) : (fun y => P.real (B i y)) = p (a i) i := by
        funext y
        exact hborn i (a i) y
      simp only [hp] at hm
      have hD : D a = ∑ i, b i * mu (a i) i := hgroup a _ mu
      have hV : V a = ∑ i, b i ^ 2 * v (a i) i := by
        simpa only [div_pow, b] using hgroup a (fun g => c g ^ 2 / (size g : ℝ) ^ 2) v
      rw [hD, hV]
      exact hm
    have hTotal := finite_partition_total_variance_dd568cc4 P C hCMeas hCDisj hCCover
      H hHMeas hHInt hHSqInt D V
      (fun a ha => congrArg Prod.fst (hCell a ha)) (fun a ha => congrArg Prod.snd (hCell a ha))
    let Z (a : Fin n → ATEArm arms) (i : Fin n) (g : ATEArm arms) : ℝ :=
      if a i = g then 1 else 0
    let Ew (f : (Fin n → ATEArm arms) → ℝ) := ∑ a, w a * f a
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hm0 (g : ATEArm arms) : (size g : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (hsizePos g))
    have hsumZ (a : Fin n → ATEArm arms) (g : ATEArm arms) :
        (∑ i, Z a i g) = ((ATETrial.assigned a g).card : ℝ) := by
      rw [hfilter, Finset.card_filter]
      push_cast
      rfl
    have hweight (e : Equiv.Perm (Fin n)) (a : Fin n → ATEArm arms) : w a = w (a ∘ e) := by
      have hc (g : ATEArm arms) : (ATETrial.assigned a g).card = (ATETrial.assigned (a ∘ e) g).card := by
        have h : (∑ i, Z (a ∘ e) i g) = ∑ i, Z a i g := Equiv.sum_comp e (fun i => Z a i g)
        rw [hsumZ, hsumZ] at h
        exact_mod_cast h.symm
      by_cases ha : ∀ g, (ATETrial.assigned a g).card = size g
      · exact hwConst a (a ∘ e) ha (fun g => (hc g).symm.trans (ha g))
      · rw [hwZero a ha, hwZero (a ∘ e) (fun hb => ha (fun g => (hc g).trans (hb g)))]
    have hperm (e : Equiv.Perm (Fin n)) (f : (Fin n → ATEArm arms) → ℝ) :
        Ew f = Ew (fun a => f (a ∘ e)) := by
      let E : (Fin n → ATEArm arms) ≃ (Fin n → ATEArm arms) :=
        { toFun := fun a => a ∘ e.symm
          invFun := fun a => a ∘ e
          left_inv := by intro a; funext i; simp
          right_inv := by intro a; funext i; simp }
      change (∑ a, w a * f a) = ∑ a, w a * f (a ∘ e)
      apply Fintype.sum_equiv E
      intro a
      change w a * f a = w (a ∘ e.symm) * f ((a ∘ e.symm) ∘ e)
      have he : (a ∘ e.symm) ∘ e = a := by
        funext i
        simp
      rw [← hweight e.symm a, he]
    have hEscale (f : (Fin n → ATEArm arms) → ℝ) (k : ℝ) :
        Ew (fun a => k * f a) = k * Ew f := by
      change (∑ a, w a * (k * f a)) = k * ∑ a, w a * f a
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    have hEsum (s : Finset (Fin n)) (f : Fin n → (Fin n → ATEArm arms) → ℝ) :
        Ew (fun a => ∑ j ∈ s, f j a) = ∑ j ∈ s, Ew (f j) := by
      simp only [Ew, Finset.mul_sum]
      exact Finset.sum_comm
    have hfirst (i : Fin n) (g : ATEArm arms) : Ew (fun a => Z a i g) = (size g : ℝ) / n := by
      have heq (j : Fin n) : Ew (fun a => Z a j g) = Ew (fun a => Z a i g) := by
        simpa [Z] using hperm (Equiv.swap j i) (fun a => Z a j g)
      have hs : Ew (fun a => ∑ j, Z a j g) = (size g : ℝ) := by
        change (∑ a, w a * ∑ j, Z a j g) = (size g : ℝ)
        calc
          _ = ∑ a, w a * (size g : ℝ) := by
            apply Finset.sum_congr rfl
            intro a _
            by_cases ha : ∀ h, (ATETrial.assigned a h).card = size h
            · rw [hsumZ, ha g]
            · simp [hwZero a ha]
          _ = _ := by rw [← Finset.sum_mul, hwTotal, one_mul]
      have hs' : (∑ j : Fin n, Ew (fun a => Z a j g)) = (size g : ℝ) :=
        (hEsum Finset.univ (fun j a => Z a j g)).symm.trans hs
      rw [Finset.sum_congr rfl (fun j _ => heq j)] at hs'
      simp at hs'
      exact (eq_div_iff hn0).2 (by simpa [mul_comm] using hs')
    have hELocal (g : ATEArm arms) :
        Ew (fun a => ∑ i ∈ ATETrial.assigned a g, v g i) = (size g : ℝ) * vbar g := by
      have he (a : Fin n → ATEArm arms) :
          (∑ i ∈ ATETrial.assigned a g, v g i) = ∑ i, v g i * Z a i g := by
        rw [hfilter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : a i = g <;> simp [Z, hi]
      have hEq : (fun a => ∑ i ∈ ATETrial.assigned a g, v g i) =
          (fun a => ∑ i, v g i * Z a i g) := funext he
      rw [hEq]
      refine (hEsum Finset.univ (fun i a => v g i * Z a i g)).trans ?_
      have ht (i : Fin n) : Ew (fun a => v g i * Z a i g) = v g i * ((size g : ℝ) / n) := by
        exact (hEscale (fun a => Z a i g) (v g i)).trans (congrArg (fun x => v g i * x) (hfirst i g))
      simp only [ht, ← Finset.sum_mul]
      change (∑ i, v g i) * ((size g : ℝ) / n) = (size g : ℝ) * ((∑ i, v g i) / n)
      ring
    have hNoise : Ew V = ∑ g, c g ^ 2 / (size g : ℝ) * vbar g := by
      have hSwap : Ew V = ∑ g : ATEArm arms, Ew (fun a => (c g ^ 2 / (size g : ℝ) ^ 2) *
          ∑ i ∈ ATETrial.assigned a g, v g i) := by
        simp only [Ew, V, Finset.mul_sum]
        exact Finset.sum_comm
      rw [hSwap]
      apply Finset.sum_congr rfl
      intro g _
      refine (hEscale (fun a => ∑ i ∈ ATETrial.assigned a g, v g i) _).trans ?_
      rw [hELocal]
      field_simp [hm0 g]
    change Var[H; P] = _
    change Var[H; P] = Ew (fun a => (D a - Ew D) ^ (2 : ℕ)) + Ew V at hTotal
    change Ew (fun a => (D a - Ew D) ^ (2 : ℕ)) =
      (∑ g, c g ^ 2 / (size g : ℝ) * sMuSq g) -
        atePopCov (fun i => ∑ g, c g * mu g i) (fun i => ∑ g, c g * mu g i) / (n : ℝ) at hAssignment
    rw [hTotal, hAssignment, hNoise, sub_add_eq_add_sub, ← Finset.sum_add_distrib]
    simp only [mul_add]
  refine ⟨contrast, ?_⟩
  intro g
  let c : ATEArm arms → ℝ := fun h => if h = g then 1 else 0
  have hθ : (fun ω => ∑ h, c h * thetaHat h ω) = thetaHat g := by
    funext ω
    simp [c, ite_mul]
  have hμ : (fun i => ∑ h, c h * mu h i) = mu g := by
    funext i
    simp [c, ite_mul]
  have hdiag : (∑ h, c h ^ 2 / (size h : ℝ) * (sMuSq h + vbar h)) =
      (sMuSq g + vbar g) / (size g : ℝ) := by
    simp [c, apply_ite (fun x : ℝ => x ^ 2), ite_mul, div_eq_mul_inv, mul_comm]
  have hv := contrast c
  rw [hθ, hμ, hdiag] at hv
  change Var[thetaHat g; P] = _ at hv
  rw [hv]
  change (sMuSq g + vbar g) / (size g : ℝ) - sMuSq g / (n : ℝ) = _
  ring
  /- @proof-region region.root.2a6c212a65d0 end -/

end Statlib.Imported

