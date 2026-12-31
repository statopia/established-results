import Lean
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.ExternalNodes.Node_46661f79f5294123aeaa
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.ExternalNodes.Node_88dca4dc971e44b08241
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.ExternalNodes.Node_9bb8ab9adc6041928396
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.Vocabulary
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.ProvedNodes
import ProverJobs.job_89d1a393_c089_421e_8620_5dd57d2c3fe0.Base

namespace PaperProofTasks.job_89d1a393_c089_421e_8620_5dd57d2c3fe0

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

theorem Bonferroni_simultaneous_confidence_region_2
    {S R : Type*} [Finite S] [Finite R] [DecidableEq S] [DecidableEq R]
    (Y : R → Type*) [∀ r : R, Fintype (Y r)] (arms : Finset (S × R)) (s : S)
    (d m : ℕ) (gSel : Fin m → ATEArm arms)
    (hgSel : ∀ j : Fin m, (gSel j).val.1 = s)
    (ySel : (j : Fin m) → Y (gSel j).val.2)
    (M : (r : R) → Y r → ATEMatrix d)
    (hMPos : ∀ (r : R) (y : Y r), (M r y).PosSemidef)
    (hMSum : ∀ r : R, (∑ y : Y r, M r y) = (1 : ATEMatrix d))
    (hEffectsIndependent : LinearIndependent ℝ
      (Sum.elim (fun _ : Unit => (1 : ATEMatrix d))
        (fun j : Fin m => M (gSel j).val.2 (ySel j))))
    (hEffectsSpan : Submodule.span ℝ (Set.range
      (Sum.elim (fun _ : Unit => (1 : ATEMatrix d))
        (fun j : Fin m => M (gSel j).val.2 (ySel j)))) =
      Submodule.span ℝ {A : ATEMatrix d | ∃ (g : ATEArm arms) (y : Y g.val.2),
        g.val.1 = s ∧ A = M g.val.2 y})
    (n : ℕ → ℕ) (hnTwo : ∀ k : ℕ, 2 ≤ n k)
    (size : ℕ → ATEArm arms → ℕ)
    (hsizePos : ∀ (k : ℕ) (g : ATEArm arms), 0 < size k g)
    (hsizeSum : ∀ k : ℕ, (∑ g : ATEArm arms, size k g) = n k)
    (rho : (k : ℕ) → Fin (n k) → S → ATEMatrix d)
    (hrho : ∀ (k : ℕ) (i : Fin (n k)) (a : S),
      (rho k i a).PosSemidef ∧ Matrix.trace (rho k i a) = 1)
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    (trial : (k : ℕ) → ATETrial arms Y (n k) (Ω k))
    (hcomplete : ∀ k : ℕ, (trial k).completeRandomization (size k))
    (hborn : ∀ (k : ℕ) (i : Fin (n k)) (g : ATEArm arms) (y : Y g.val.2),
      (trial k).law.toMeasure.real ((trial k).potentialEvent i g y) =
        ateBorn (M g.val.2 y) (rho k i g.val.1))
    (hconsistent : ∀ k : ℕ, (trial k).quantumConsistency)
    (hrandomized : ∀ k : ℕ, (trial k).randomizedAssignment)
    (hindep : ∀ k : ℕ, (trial k).conditionallyIndependent)
    (alpha : ℝ) (hAlphaPos : 0 < alpha) (hAlphaLt : alpha < 1) :
    let score := fun (j : Fin m) => bonferroniBinaryScore (gSel j) (ySel j)
    let q := fun (k : ℕ) (i : Fin (n k)) (j : Fin m) =>
      ateBorn (M (gSel j).val.2 (ySel j)) (rho k i s)
    let p := fun (k : ℕ) (j : Fin m) => atePopMean (fun i : Fin (n k) => q k i j)
    let mu := fun (k : ℕ) (j : Fin m) (g : ATEArm arms) (i : Fin (n k)) =>
      if g = gSel j then q k i j else 0
    let vbar := fun (k : ℕ) (j : Fin m) (g : ATEArm arms) =>
      atePopMean (fun i : Fin (n k) => mu k j g i * (1 - mu k j g i))
    let P := fun k : ℕ => (trial k).law.toMeasure
    let pHat := fun (k : ℕ) (j : Fin m) => (trial k).armMean (size k) (score j) (gSel j)
    let sSq := fun (k : ℕ) (j : Fin m) => (trial k).sampleVar (size k) (score j) (gSel j)
    let region := fun (k : ℕ) (ω : Ω k) =>
      bonferroniProbabilityRegion alpha (fun j : Fin m => pHat k j ω)
        (fun j : Fin m => sSq k j ω) (fun j : Fin m => size k (gSel j))
    (∀ (k : ℕ) (j : Fin m), 2 ≤ size k (gSel j) → (p k j = 0 ∨ p k j = 1) →
      ∀ᵐ ω ∂P k, pHat k j ω = p k j ∧ sSq k j ω = 0 ∧
        p k j ∈ bonferroniCoordinateInterval m alpha (pHat k j ω) (sSq k j ω)
          (size k (gSel j))) ∧
    (Tendsto n atTop atTop → ∀ pi : ATEArm arms → ℝ,
     (∀ g : ATEArm arms, 0 < pi g ∧ pi g ≤ 1 ∧
       Tendsto (fun k : ℕ => (size k g : ℝ) / (n k : ℝ)) atTop (𝓝 (pi g))) →
     (∀ (j : Fin m) (g h : ATEArm arms), ∃ L : ℝ,
        Tendsto (fun k : ℕ => atePopCov (mu k j g) (mu k j h)) atTop (𝓝 L)) →
     (∀ (j : Fin m) (g : ATEArm arms), ∃ L : ℝ,
        Tendsto (fun k : ℕ => vbar k j g) atTop (𝓝 L)) →
     (∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (j : Fin m) (i : Fin (n k)) (g : ATEArm arms),
        ∀ᵐ ω ∂P k, |score j g ((trial k).potential i g ω)| ≤ B) →
     (∀ j : Fin m,
        (∃ sigmaSq : ℝ, 0 < sigmaSq ∧ Tendsto (fun k : ℕ =>
          (n k : ℝ) * ProbabilityTheory.variance (pHat k j) (P k)) atTop (𝓝 sigmaSq)) ∨
        (∀ᶠ k in atTop, p k j = 0 ∨ p k j = 1)) →
     ∃ remainder : ℕ → ℝ, Tendsto remainder atTop (𝓝 0) ∧
       ∀ᶠ k in atTop, (∀ j : Fin m, 2 ≤ size k (gSel j)) ∧
         1 - alpha + remainder k ≤ (P k).real {ω : Ω k | p k ∈ region k ω})
:= by
  /- @proof-region region.root.9e545062c498 begin -/
  classical
  intro score q p mu vbar P pHat sSq region
  have hq : ∀ k i j, (P k).real ((trial k).potentialEvent i (gSel j) (ySel j)) = q k i j := by
    intro k i j
    change _ = ateBorn (M (gSel j).val.2 (ySel j)) (rho k i s)
    rw [hborn, hgSel]
  have hendpoint : ∀ k j, 2 ≤ size k (gSel j) → (p k j = 0 ∨ p k j = 1) →
      ∀ᵐ ω ∂P k, pHat k j ω = p k j ∧ sSq k j ω = 0 ∧
        p k j ∈ bonferroniCoordinateInterval m alpha (pHat k j ω) (sSq k j ω)
          (size k (gSel j)) := by
    intro k j hj hp
    have hmean : atePopMean (fun i => (P k).real ((trial k).potentialEvent i (gSel j) (ySel j))) =
        p k j := by
      simp only [hq, p]
    have he := bonferroni_endpoint_arm_statistics_45b44914 (hnTwo k) (trial k)
      (size k) (hsizePos k) (hsizeSum k) (hcomplete k) (hconsistent k)
      (hrandomized k) (gSel j) hj (ySel j)
    dsimp only at he
    change (_ = 0 ∨ _ = 1) → ∀ᵐ ω ∂P k, pHat k j ω = _ ∧ sSq k j ω = 0 at he
    rw [hmean] at he
    filter_upwards [he hp] with ω hω
    refine ⟨hω.1, hω.2, ?_⟩
    rw [hω.1, hω.2]
    rcases hp with h | h <;> rw [h] <;> norm_num [bonferroniCoordinateInterval]
  refine ⟨hendpoint, ?_⟩
  intro hn pi hpi hcov hv hb hvar
  have hrep : ∀ᶠ k in atTop, ∀ j, 2 ≤ size k (gSel j) := by
    apply Filter.eventually_all.mpr
    intro j
    let a := gSel j
    have hp := (hpi a).1
    have hf : ∀ᶠ k in atTop, pi a / 2 < (size k a : ℝ) / (n k : ℝ) :=
      (hpi a).2.2.eventually (Ioi_mem_nhds (by linarith))
    have hN : ∀ᶠ k in atTop, Nat.ceil (4 / pi a) ≤ n k :=
      (tendsto_atTop.1 hn) _
    filter_upwards [hf, hN] with k hk hNk
    have hnpos : (0 : ℝ) < n k := by exact_mod_cast (show 0 < n k from by have := hnTwo k; omega)
    have hbound : 4 / pi a ≤ (n k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hNk)
    have h₁ := (lt_div_iff₀ hnpos).mp hk
    have h₂ := (div_le_iff₀ hp).mp hbound
    have h₃ : (2 : ℝ) ≤ size k a := by linarith
    exact_mod_cast h₃
  have hp01 : ∀ k j, p k j ∈ Icc (0 : ℝ) 1 := by
    intro k j
    letI : IsProbabilityMeasure (P k) := (trial k).law.prop
    have hq0 (i : Fin (n k)) : 0 ≤ q k i j := by rw [← hq]; exact measureReal_nonneg
    have hq1 (i : Fin (n k)) : q k i j ≤ 1 := by rw [← hq]; exact measureReal_le_one
    have hnpos : (0 : ℝ) < n k := by exact_mod_cast (show 0 < n k from by have := hnTwo k; omega)
    have hsum : (∑ i : Fin (n k), q k i j) ≤ (n k : ℝ) := by
      calc
        _ ≤ ∑ _i : Fin (n k), (1 : ℝ) := Finset.sum_le_sum (fun i _ => hq1 i)
        _ = _ := by simp
    change 0 ≤ atePopMean (fun i => q k i j) ∧ atePopMean (fun i => q k i j) ≤ 1
    unfold atePopMean
    constructor
    · have hs0 : 0 ≤ ∑ i : Fin (n k), q k i j := Finset.sum_nonneg (fun i _ => hq0 i)
      positivity
    · first
      | exact (div_le_iff₀ hnpos).2 (by simpa using hsum)
      | rw [← div_eq_inv_mul]; exact (div_le_iff₀ hnpos).2 (by simpa using hsum)
  let w := fun k (g : ATEArm arms) (i : Fin (n k)) (y : Y g.val.2) =>
    ateBorn (M g.val.2 y) (rho k i g.val.1)
  have hscoreOn (j : Fin m) (y : Y (gSel j).val.2) : score j (gSel j) y =
      if y = ySel j then 1 else 0 := by
    simp [score, bonferroniBinaryScore]
  have hscoreOff (j : Fin m) (g : ATEArm arms) (hg : g ≠ gSel j) (y : Y g.val.2) :
      score j g y = 0 := by
    unfold score bonferroniBinaryScore
    exact if_neg (fun h => hg (congrArg Sigma.fst h))
  have hmu (k : ℕ) (j : Fin m) (g : ATEArm arms) (i : Fin (n k)) :
      ateWeightedMean (w k g i) (score j g) = mu k j g i := by
    by_cases hg : g = gSel j
    · subst g
      simp [ateWeightedMean, hscoreOn, mul_ite, mu, w, q, hgSel]
    · simp [ateWeightedMean, hscoreOff j g hg, mu, hg]
  have hvarOne (k : ℕ) (j : Fin m) (g : ATEArm arms) (i : Fin (n k)) :
      ateWeightedVar (w k g i) (score j g) = mu k j g i * (1 - mu k j g i) := by
    unfold ateWeightedVar
    rw [hmu]
    by_cases hg : g = gSel j
    · subst g
      have hw : w k (gSel j) i (ySel j) = q k i j := by simp [w, q, hgSel]
      simp only [hscoreOn, mu, if_pos rfl]
      have hsum : (∑ y, w k (gSel j) i y) = 1 := by
        simp only [w, ateBorn, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
          hMSum, one_mul, (hrho k i (gSel j).val.1).2, Complex.one_re]
      have hterm (y : Y (gSel j).val.2) :
          ((if y = ySel j then (1 : ℝ) else 0) - q k i j)^2 * w k (gSel j) i y =
          (if y = ySel j then (1 - 2 * q k i j) * w k (gSel j) i y else 0) +
            (q k i j)^2 * w k (gSel j) i y := by
        split <;> ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp [hw]
      ring
    · simp [hscoreOff j g hg, mu, hg]
  let E := fun k j => {ω : Ω k | p k j ∈
    bonferroniCoordinateInterval m alpha (pHat k j ω) (sSq k j ω) (size k (gSel j))}
  have hmarg (j : Fin m) (δ : ℝ) (hδ : 0 < δ) :
      ∀ᶠ k in atTop, 1 - alpha / (m : ℝ) - δ ≤ (P k).real (E k j) := by
    have hm : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from Nat.zero_lt_of_lt j.isLt)
    have halpha : 0 < alpha / (m : ℝ) := div_pos hAlphaPos hm
    rcases hvar j with ⟨σ, hσ, hlim⟩ | hep
    · let a := gSel j
      let c : ATEArm arms → ℝ := fun g => if g = a then 1 else 0
      choose cs hcs using hcov j
      choose vs hvs using hv j
      have hhat (k : ℕ) : (fun ω => ∑ g, c g * (trial k).armMean (size k) (score j) g ω) = pHat k j := by
        funext ω
        simp [c, ite_mul, pHat, a]
      have htau (k : ℕ) : (∑ g, c g * atePopMean (mu k j g)) = p k j := by
        simp [c, ite_mul, a, p, mu]
      have hh := PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported.paper_595886d3665f44b1b2a9beba071ca29f
        (fun _ => Y) arms c (fun _ => d) n hnTwo hn size hsizePos hsizeSum rho hrho
        (fun _ => M) (fun _ => hMPos) (fun _ => hMSum) (fun _ => score j) trial hcomplete
        hborn hconsistent hrandomized hindep pi hpi cs vs σ hσ
      have hcov' (g h : ATEArm arms) : Tendsto (fun k =>
          atePopCov (fun i => ateWeightedMean (w k g i) (score j g))
            (fun i => ateWeightedMean (w k h i) (score j h))) atTop (𝓝 (cs g h)) := by
        simpa only [hmu] using hcs g h
      have hv' (g : ATEArm arms) : Tendsto (fun k => atePopMean (fun i =>
          ateWeightedVar (w k g i) (score j g))) atTop (𝓝 (vs g)) := by
        simpa only [hvarOne, vbar] using hvs g
      obtain ⟨B, hB, hBbd⟩ := hb
      have h := hh hcov' hv' ⟨B, hB, fun k i g => hBbd k j i g⟩ (by
        dsimp only
        simpa only [hhat] using hlim)
      have hlevel : alpha / (m : ℝ) < 1 := by
        apply (div_lt_iff₀ hm).2
        have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from Nat.zero_lt_of_lt j.isLt)
        linarith
      have hwald := h.2.2.2.2.2.2.2.2.2 _ halpha hlevel
      have hney (k : ℕ) (ω : Ω k) :
          PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported.ateContrastNeymanVar
            (trial k) (size k) (score j) c ω = sSq k j ω / (size k a : ℝ) := by
        unfold PaperProofTasks.job_paper_595886d3665f44b1b2a9beba071ca29f.Statlib.Imported.ateContrastNeymanVar
        rw [Finset.sum_filter]
        rw [Finset.sum_eq_single a]
        · simp [c, sSq, a]
        · intro g _ hg
          simp [c, hg]
        · simp
      have hcut : alpha / (m : ℝ) / 2 = alpha / (2 * (m : ℝ)) := by ring
      have hmem (k : ℕ) (ω : Ω k) :
          (p k j ∈ Icc
            (pHat k j ω - sInf {x : ℝ | 1 - alpha / (2 * (m : ℝ)) ≤ ateGaussianCDF 1 x} *
              Real.sqrt (sSq k j ω / (size k a : ℝ)))
            (pHat k j ω + sInf {x : ℝ | 1 - alpha / (2 * (m : ℝ)) ≤ ateGaussianCDF 1 x} *
              Real.sqrt (sSq k j ω / (size k a : ℝ)))) ↔ ω ∈ E k j := by
        exact ⟨fun he => ⟨he, hp01 k j⟩, fun he => he.1⟩
      have hae : ∀ᶠ k in atTop, 1 - alpha / (m : ℝ) - δ < (P k).real (E k j) := by
        apply eventually_lt_of_lt_liminf
        · have hhδ : 1 - alpha / (m : ℝ) - δ < 1 - alpha / (m : ℝ) := by linarith
          refine lt_of_lt_of_le hhδ ?_
          dsimp only at hwald
          change 1 - alpha / (m : ℝ) ≤ _ at hwald
          have hhat' (k : ℕ) (ω : Ω k) :
              (∑ g, c g * (trial k).armMean (size k) (score j) g ω) = pHat k j ω :=
            congrFun (hhat k) ω
          have hmu' (k : ℕ) (g : ATEArm arms) (i : Fin (n k)) :
              ateWeightedMean (fun y => ateBorn (M g.val.2 y) (rho k i g.val.1)) (score j g) =
                mu k j g i := hmu k j g i
          simp only [hmu', htau, hhat', hney, hcut, hmem] at hwald
          exact hwald
        · apply Filter.isBoundedUnder_of
          exact ⟨0, fun k => measureReal_nonneg⟩
      exact hae.mono (fun _ hk => hk.le)
    · filter_upwards [hrep, hep] with k hk hpk
      have he : ∀ᵐ ω ∂P k, ω ∈ E k j := (hendpoint k j (hk j) hpk).mono (fun _ h => h.2.2)
      letI : IsProbabilityMeasure (P k) := (trial k).law.prop
      have hfull : (P k).real (E k j) = 1 := by
        calc
          _ = (P k).real Set.univ := measureReal_congr (he.mono (fun ω hw => show (ω ∈ E k j) = (ω ∈ (Set.univ : Set (Ω k))) from propext ⟨fun _ => Set.mem_univ _, fun _ => hw⟩))
          _ = 1 := measureReal_univ_eq_one
      rw [hfull]
      linarith
  have hEm (k : ℕ) (j : Fin m) : MeasurableSet (E k j) := by
    let Rec := Fin (n k) → Σ g : ATEArm arms, Y g.val.2
    letI : MeasurableSpace Rec := ⊤
    let f : Ω k → Rec := (trial k).record
    let T : Set Rec := f '' E k j
    have hf : Measurable f := (trial k).measurableRecord
    have hT : MeasurableSet T := trivial
    have heq : E k j = f ⁻¹' T := by
      ext ω
      constructor
      · exact fun hω => ⟨ω, hω, rfl⟩
      · rintro ⟨ω', hω', hh⟩
        change (trial k).record ω' = (trial k).record ω at hh
        have ha : (trial k).alloc ω' = (trial k).alloc ω :=
          congrArg (fun z : Rec => fun i => (z i).1) hh
        have hs (i : Fin (n k)) : (trial k).score (score j) ω' i = (trial k).score (score j) ω i :=
          congrArg (fun z : Rec => score j (z i).1 (z i).2) hh
        have hmean : pHat k j ω' = pHat k j ω := by
          simp only [pHat, ATETrial.armMean, ha, hs]
        have hvariance : sSq k j ω' = sSq k j ω := by
          simp only [sSq, ATETrial.sampleVar, ATETrial.armMean, ha, hs]
        change p k j ∈ bonferroniCoordinateInterval m alpha (pHat k j ω') (sSq k j ω')
          (size k (gSel j)) at hω'
        rwa [hmean, hvariance] at hω'
    rw [heq]
    exact hf hT
  let G := fun k => {ω : Ω k | p k ∈ region k ω}
  have hG (k : ℕ) : G k = ⋂ j, E k j := by
    ext ω
    simp only [G, region, bonferroniProbabilityRegion, Set.mem_setOf_eq, Set.mem_pi,
      Set.mem_univ, true_implies, Set.mem_iInter]
    rfl
  have hbound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ k in atTop, 1 - alpha - ε ≤ (P k).real (G k) := by
    by_cases hm : m = 0
    · apply Filter.Eventually.of_forall
      intro k
      letI : IsProbabilityMeasure (P k) := (trial k).law.prop
      have heq : G k = Set.univ := by
        rw [hG]
        ext ω
        simp only [Set.mem_iInter, Set.mem_univ, iff_true]
        intro j
        have hj := j.isLt
        omega
      rw [heq, measureReal_univ_eq_one]
      linarith
    · have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
      let δ := ε / (m : ℝ)
      have hall := Filter.eventually_all.mpr (fun j => hmarg j δ (div_pos hε hmpos))
      filter_upwards [hall] with k hk
      letI : IsProbabilityMeasure (P k) := (trial k).law.prop
      have hGm : MeasurableSet (G k) := by
        rw [hG]
        exact MeasurableSet.iInter (hEm k)
      have hcompl : (G k)ᶜ = ⋃ j ∈ (Finset.univ : Finset (Fin m)), (E k j)ᶜ := by
        rw [hG, Set.compl_iInter]
        simp
      have hfail : (P k).real ((G k)ᶜ) ≤ alpha + ε := calc
        _ ≤ ∑ j : Fin m, (P k).real ((E k j)ᶜ) := by
          rw [hcompl]
          exact measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j : Fin m, (alpha / (m : ℝ) + δ) := by
          apply Finset.sum_le_sum
          intro j _
          rw [measureReal_compl (hEm k j), measureReal_univ_eq_one]
          linarith [hk j]
        _ = alpha + ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, δ]
          field_simp
      rw [measureReal_compl hGm, measureReal_univ_eq_one] at hfail
      linarith
  let remainder := fun k => min 0 ((P k).real (G k) - (1 - alpha))
  refine ⟨remainder, ?_, ?_⟩
  · apply tendsto_order.2
    constructor
    · intro x hx
      have hh := hbound (-x / 2) (by linarith)
      filter_upwards [hh] with k hk
      change x < min 0 ((P k).real (G k) - (1 - alpha))
      exact lt_min hx (by linarith)
    · intro x hx
      exact Filter.Eventually.of_forall (fun k => lt_of_le_of_lt (min_le_left _ _) hx)
  · filter_upwards [hrep] with k hk
    refine ⟨hk, ?_⟩
    have hh : remainder k ≤ (P k).real (G k) - (1 - alpha) := min_le_right _ _
    change 1 - alpha + remainder k ≤ (P k).real (G k)
    linarith
  /- @proof-region region.root.9e545062c498 end -/

end

end Statlib.Imported

-- Paper root revision 353c9f56-060f-454d-8901-8727ad0de24b

