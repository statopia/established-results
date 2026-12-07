import Statlib.HypothesisTesting.Nonparametric.MannWhitney
import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.e2e_r6_drep1_20261207.Vocabulary
import ProverJobs.e2e_r6_drep1_20261207.Base

namespace PaperProofTasks.e2e_r6_drep1_20261207

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.e2e_r6_drep1_20261207.Statlib.Imported
open Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1434212044_5e35fae7 : ∀ {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Px : Measure 𝒳) (hPx : IsProbabilityMeasure Px)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {Ωp : Type*} [MeasurableSpace Ωp] (μ : Measure Ωp) (hμ : IsProbabilityMeasure μ)
    (X : Ωp → Fin n → Fin m → 𝒳) (U : Ωp → Fin n → 𝒳 → ℝ)
    (f0 : 𝒳 → ℝ) (b1 : ℝ) (S : Set (𝒳 → ℝ)) (β Rr t c : ℝ)
    (hf0 : Measurable f0) (hf0_bound : ∀ x : 𝒳, |f0 x| ≤ b1)
    (hS_count : S.Countable) (hS_meas : ∀ g ∈ S, Measurable g)
    (hS_bound : ∀ g ∈ S, ∀ x : 𝒳, |g x| ≤ b1)
    (hβ : 0 ≤ β) (hRr : 0 < Rr) (ht : 0 ≤ t)
    (hA0 : ∀ i : Fin n,
      @Measurable (Ωp × 𝒳) ℝ
        (MeasurableSpace.prod
          (MeasurableSpace.comap (fun ω => fun i => fun x => U ω i x)
            (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
          (inferInstance : MeasurableSpace 𝒳))
        (inferInstance : MeasurableSpace ℝ)
        (fun p : Ωp × 𝒳 => U p.1 i p.2))
    (hA1 : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω : Ωp => X ω i j))
    (hA2 : ∀ i : Fin n, Measurable (fun p : Ωp × 𝒳 => U p.1 i p.2))
    (hA3 : Indep
      (MeasurableSpace.comap (fun ω => fun i => fun x => U ω i x)
        (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
      (MeasurableSpace.comap (fun ω => fun p : Fin n × Fin m => X ω p.1 p.2)
        (inferInstance : MeasurableSpace (Fin n × Fin m → 𝒳))) μ)
    (hA4 : ∀ᵐ ω ∂μ, 1 - Real.exp (-t) ≤ (μ.map X).real
      {xarr : Fin n → Fin m → 𝒳 |
        (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 xarr
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U ω i (xarr i j)) * min (|U ω i (xarr i j)|) β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U ω i x) * min (|U ω i x|) β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) ≤ c}),
    MeasurableSet {ω : Ωp |
        (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 (X ω)
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U ω i x) * min (|U ω i x|) β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) ≤ c} ∧
      1 - Real.exp (-t) ≤ μ.real {ω : Ωp |
        (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 (X ω)
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U ω i (X ω i j)) * min (|U ω i (X ω i j)|) β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U ω i x) * min (|U ω i x|) β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) ≤ c} := by
  /- @proof-region region.target-node.session.5ca937ee2f9108ba begin -/
  intro 𝒳 _ Px hPx n m hn hm Ωp _ μ hμ X U f0 b1 S β Rr t c
    hf0 hf0_bound hS_count hS_meas hS_bound hβ hRr ht hA0 hA1 hA2 hA3 hA4
  haveI hSct : Countable {g : 𝒳 → ℝ // g ∈ S} := hS_count.to_subtype
  let b : Ωp → (Fin n → 𝒳 → ℝ) := fun ω i x => U ω i x
  set w : Ωp → Fin n → 𝒳 → ℝ :=
    fun ω i x => Real.sign (U ω i x) * min |U ω i x| β with hw
  set Psi : Ωp → (Fin n → Fin m → 𝒳) → ℝ :=
    fun ω xarr =>
      ⨆ g : {g : 𝒳 → ℝ // g ∈ S},
        |repeatedMeasuresEmpiricalProcessFunctional Px f0 xarr
            (fun (i : Fin n) (j : Fin m) => w ω i (xarr i j))
            (fun (i : Fin n) (x : 𝒳) => w ω i x) g.1|
          / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr) with hPsi
  have hw_def : ∀ (ω : Ωp) (i : Fin n) (x : 𝒳),
      w ω i x = Real.sign (U ω i x) * min |U ω i x| β := fun ω i x => rfl
  have hb_def : ∀ (ω : Ωp), b ω = fun i x => U ω i x := fun ω => rfl
  have hPsi_def : ∀ (ω : Ωp) (xarr : Fin n → Fin m → 𝒳),
      Psi ω xarr = ⨆ g : {g : 𝒳 → ℝ // g ∈ S},
        |repeatedMeasuresEmpiricalProcessFunctional Px f0 xarr
            (fun (i : Fin n) (j : Fin m) => w ω i (xarr i j))
            (fun (i : Fin n) (x : 𝒳) => w ω i x) g.1|
          / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr) := fun ω xarr => rfl
  have meas_gen : ∀ {Ω' : Type _} [m' : MeasurableSpace Ω']
      (U' : Ω' → Fin n → 𝒳 → ℝ) (X' : Ω' → Fin n → Fin m → 𝒳),
      (∀ i : Fin n, Measurable fun p : Ω' × 𝒳 => U' p.1 i p.2) →
      (∀ (i : Fin n) (j : Fin m), Measurable fun ω' : Ω' => X' ω' i j) →
      Measurable fun ω' : Ω' =>
        ⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 (X' ω')
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U' ω' i (X' ω' i j)) * min |U' ω' i (X' ω' i j)| β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U' ω' i x) * min |U' ω' i x| β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr) := by
    intro Ω' _ U' X' hU' hX'
    classical
    have habs : Measurable fun z : ℝ => |z| := continuous_abs.measurable
    have hsign : Measurable fun z : ℝ => Real.sign z := by
      have hEq : (fun z : ℝ => Real.sign z) =
          fun z => (if 0 < z then (1 : ℝ) else 0) - (if z < 0 then (1 : ℝ) else 0) := by
        funext z
        rcases lt_trichotomy z 0 with h | h | h
        · obtain hs | hs := Real.sign_apply_eq_of_ne_zero z (ne_of_lt h)
          · rw [hs, if_neg (not_lt.mpr h.le), if_pos h]
            norm_num
          · exfalso
            have hp := Real.sign_mul_pos_of_ne_zero z (ne_of_lt h)
            rw [hs, one_mul] at hp
            linarith
        · subst h
          simp [Real.sign_zero]
        · rw [Real.sign_of_pos h, if_pos h, if_neg (not_lt.mpr h.le)]
          norm_num
      rw [hEq]
      exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).sub
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    have hwP : ∀ i : Fin n, Measurable fun p : Ω' × 𝒳 =>
        Real.sign (U' p.1 i p.2) * min |U' p.1 i p.2| β := by
      intro i
      have h : Measurable fun p : Ω' × 𝒳 => U' p.1 i p.2 := hU' i
      exact (hsign.comp h).mul (Measurable.min (habs.comp h) measurable_const)
    have hint : ∀ (i : Fin n) (h : 𝒳 → ℝ), Measurable h →
        Measurable fun ω' : Ω' => ∫ x : 𝒳,
          (Real.sign (U' ω' i x) * min |U' ω' i x| β) * h x ∂Px := by
      intro i h hhm
      have hjoint : Measurable fun p : Ω' × 𝒳 =>
          (Real.sign (U' p.1 i p.2) * min |U' p.1 i p.2| β) * h p.2 :=
        (hwP i).mul (hhm.comp measurable_snd)
      exact (StronglyMeasurable.integral_prod_right' hjoint.stronglyMeasurable).measurable
    have hterm : ∀ g : {g : 𝒳 → ℝ // g ∈ S},
        Measurable fun ω' : Ω' =>
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 (X' ω')
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U' ω' i (X' ω' i j)) * min |U' ω' i (X' ω' i j)| β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U' ω' i x) * min |U' ω' i x| β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr) := by
      intro g
      have hgm : Measurable g.1 := hS_meas g.1 g.2
      have hψ : Measurable fun x : 𝒳 => g.1 x - f0 x := hgm.sub hf0
      have hIi : ∀ i : Fin n, Measurable fun ω' : Ω' => ∫ x : 𝒳,
          (Real.sign (U' ω' i x) * min |U' ω' i x| β) * (g.1 x - f0 x) ∂Px :=
        fun i => hint i (fun x => g.1 x - f0 x) hψ
      have hWX : ∀ (i : Fin n) (j : Fin m), Measurable fun ω' : Ω' =>
          Real.sign (U' ω' i (X' ω' i j)) * min |U' ω' i (X' ω' i j)| β := by
        intro i j
        simpa using (hwP i).comp (Measurable.prodMk measurable_id (hX' i j))
      have hSX : ∀ (i : Fin n) (j : Fin m),
          Measurable fun ω' : Ω' => g.1 (X' ω' i j) - f0 (X' ω' i j) :=
        fun i j => (hgm.comp (hX' i j)).sub (hf0.comp (hX' i j))
      simp only [repeatedMeasuresEmpiricalProcessFunctional]
      measurability
    exact Measurable.iSup hterm
  have hXm : Measurable fun ω : Ωp => fun (i : Fin n) (j : Fin m) => X ω i j := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact hA1 i j
  have hbm : Measurable b := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro x
    simpa using (hA2 i).comp (Measurable.prodMk measurable_id measurable_const)
  have hmGle :
      MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)) ≤
        ‹MeasurableSpace Ωp› := measurable_iff_comap_le.mp hbm
  have hA : @MeasurableSet (Ωp × (Fin n → Fin m → 𝒳))
      (MeasurableSpace.prod
        (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
        (inferInstance : MeasurableSpace (Fin n → Fin m → 𝒳)))
      {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c} := by
    letI : MeasurableSpace Ωp :=
      MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))
    have hU : ∀ i : Fin n,
        Measurable fun p : (Ωp × (Fin n → Fin m → 𝒳)) × 𝒳 => U p.1.1 i p.2 := by
      intro i
      exact (hA0 i).comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)
    have hXq : ∀ (i : Fin n) (j : Fin m),
        Measurable fun q : Ωp × (Fin n → Fin m → 𝒳) => q.2 i j := by
      intro i j
      exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    have hmain : Measurable fun q : Ωp × (Fin n → Fin m → 𝒳) =>
        ⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 q.2
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U q.1 i (q.2 i j)) * min |U q.1 i (q.2 i j)| β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U q.1 i x) * min |U q.1 i x| β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr) :=
      meas_gen (U' := fun (q : Ωp × (Fin n → Fin m → 𝒳)) (i : Fin n) (x : 𝒳) => U q.1 i x)
        (X' := fun (q : Ωp × (Fin n → Fin m → 𝒳)) => q.2) hU hXq
    simp only [hPsi, hw]
    exact measurableSet_le hmain measurable_const
  constructor
  · show MeasurableSet {ω : Ωp | Psi ω (X ω) ≤ c}
    classical
    have habs : Measurable fun z : ℝ => |z| := continuous_abs.measurable
    have hsign : Measurable fun z : ℝ => Real.sign z := by
      have hEq : (fun z : ℝ => Real.sign z) =
          fun z => (if 0 < z then (1 : ℝ) else 0) - (if z < 0 then (1 : ℝ) else 0) := by
        funext z
        rcases lt_trichotomy z 0 with h | h | h
        · obtain hs | hs := Real.sign_apply_eq_of_ne_zero z (ne_of_lt h)
          · rw [hs, if_neg (not_lt.mpr h.le), if_pos h]
            norm_num
          · exfalso
            have hp := Real.sign_mul_pos_of_ne_zero z (ne_of_lt h)
            rw [hs, one_mul] at hp
            linarith
        · subst h
          simp [Real.sign_zero]
        · rw [Real.sign_of_pos h, if_pos h, if_neg (not_lt.mpr h.le)]
          norm_num
      rw [hEq]
      exact (Measurable.ite measurableSet_Ioi measurable_const measurable_const).sub
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    have hwP : ∀ i : Fin n, Measurable fun p : Ωp × 𝒳 => w p.1 i p.2 := by
      intro i
      have h : Measurable fun p : Ωp × 𝒳 => U p.1 i p.2 := hA2 i
      have h1 : Measurable fun p : Ωp × 𝒳 => Real.sign (U p.1 i p.2) := hsign.comp h
      have h2 : Measurable fun p : Ωp × 𝒳 => min |U p.1 i p.2| β :=
        Measurable.min (habs.comp h) measurable_const
      have h3 := h1.mul h2
      simpa only [hw_def] using h3
    have hint : ∀ (i : Fin n) (h : 𝒳 → ℝ), Measurable h →
        Measurable fun ω : Ωp => ∫ x : 𝒳, w ω i x * h x ∂Px := by
      intro i h hhm
      have hjoint : Measurable fun p : Ωp × 𝒳 => w p.1 i p.2 * h p.2 :=
        (hwP i).mul (hhm.comp measurable_snd)
      exact (StronglyMeasurable.integral_prod_right' hjoint.stronglyMeasurable).measurable
    have hterm : ∀ g : {g : 𝒳 → ℝ // g ∈ S},
        Measurable fun ω : Ωp =>
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 (X ω)
              (fun (i : Fin n) (j : Fin m) => w ω i (X ω i j))
              (fun (i : Fin n) (x : 𝒳) => w ω i x) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr) := by
      intro g
      have hgm : Measurable g.1 := hS_meas g.1 g.2
      have hψ : Measurable fun x : 𝒳 => g.1 x - f0 x := hgm.sub hf0
      have hIi : ∀ i : Fin n,
          Measurable fun ω : Ωp => ∫ x : 𝒳, w ω i x * (g.1 x - f0 x) ∂Px :=
        fun i => hint i (fun x => g.1 x - f0 x) hψ
      have hWX : ∀ (i : Fin n) (j : Fin m), Measurable fun ω : Ωp => w ω i (X ω i j) := by
        intro i j
        simpa using (hwP i).comp (Measurable.prodMk measurable_id (hA1 i j))
      have hSX : ∀ (i : Fin n) (j : Fin m),
          Measurable fun ω : Ωp => g.1 (X ω i j) - f0 (X ω i j) :=
        fun i j => (hgm.comp (hA1 i j)).sub (hf0.comp (hA1 i j))
      simp only [repeatedMeasuresEmpiricalProcessFunctional]
      measurability
    have hPsiM : Measurable fun ω : Ωp => Psi ω (X ω) := by
      simp only [hPsi]
      exact Measurable.iSup (fun g => hterm g)
    exact measurableSet_le hPsiM measurable_const
  · show 1 - Real.exp (-t) ≤ μ.real {ω : Ωp | Psi ω (X ω) ≤ c}
    let ν : Measure (Fin n → Fin m → 𝒳) := μ.map X
    have hAamb : Measurable fun q : Ωp × (Fin n → Fin m → 𝒳) =>
        ⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 q.2
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U q.1 i (q.2 i j)) * min |U q.1 i (q.2 i j)| β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U q.1 i x) * min |U q.1 i x| β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr) := by
      have hU : ∀ i : Fin n,
          Measurable fun p : (Ωp × (Fin n → Fin m → 𝒳)) × 𝒳 => U p.1.1 i p.2 := by
        intro i
        exact (hA2 i).comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)
      have hXq : ∀ (i : Fin n) (j : Fin m),
          Measurable fun q : Ωp × (Fin n → Fin m → 𝒳) => q.2 i j := by
        intro i j
        exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
      exact meas_gen (U' := fun (q : Ωp × (Fin n → Fin m → 𝒳)) (i : Fin n) (x : 𝒳) => U q.1 i x)
        (X' := fun (q : Ωp × (Fin n → Fin m → 𝒳)) => q.2) hU hXq
    have hAambSet : MeasurableSet {q : Ωp × (Fin n → Fin m → 𝒳) |
        (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
          |repeatedMeasuresEmpiricalProcessFunctional Px f0 q.2
              (fun (i : Fin n) (j : Fin m) =>
                Real.sign (U q.1 i (q.2 i j)) * min |U q.1 i (q.2 i j)| β)
              (fun (i : Fin n) (x : 𝒳) =>
                Real.sign (U q.1 i x) * min |U q.1 i x| β) g.1|
            / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) ≤ c} :=
      measurableSet_le hAamb measurable_const
    have hsec : ∀ ω : Ωp, MeasurableSet {y : Fin n → Fin m → 𝒳 | Psi ω y ≤ c} := by
      intro ω
      have h1 := hAambSet.preimage
        (Measurable.prodMk measurable_const measurable_id :
          Measurable fun y : Fin n → Fin m → 𝒳 => (ω, y))
      simpa only [hPsi, hw, Set.mem_preimage, Set.mem_setOf_eq] using h1
    have hX'm : Measurable fun ω : Ωp => fun p : Fin n × Fin m => X ω p.1 p.2 := by
      refine measurable_pi_iff.mpr ?_
      intro p
      exact hA1 p.1 p.2
    have hbX' : ProbabilityTheory.IndepFun b
        (fun ω : Ωp => fun p : Fin n × Fin m => X ω p.1 p.2) μ := hA3
    let ν' : Measure (Fin n × Fin m → 𝒳) :=
      μ.map (fun ω : Ωp => fun p : Fin n × Fin m => X ω p.1 p.2)
    have hpair : Measure.map (fun ω : Ωp =>
        (b ω, fun p : Fin n × Fin m => X ω p.1 p.2)) μ
        = (Measure.map b μ).prod ν' :=
      Statlib.HypothesisTesting.indepFun_map_pair hbm.aemeasurable hX'm.aemeasurable hbX'
    have hsetfib : ∀ ω : Ωp,
        Prod.mk ω ⁻¹' {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c}
          = {xarr : Fin n → Fin m → 𝒳 |
              (⨆ g : {g : 𝒳 → ℝ // g ∈ S},
                |repeatedMeasuresEmpiricalProcessFunctional Px f0 xarr
                    (fun (i : Fin n) (j : Fin m) =>
                      Real.sign (U ω i (xarr i j)) * min |U ω i (xarr i j)| β)
                    (fun (i : Fin n) (x : 𝒳) =>
                      Real.sign (U ω i x) * min |U ω i x| β) g.1|
                  / (∫ x : 𝒳, (g.1 x - f0 x) ^ 2 ∂Px + Rr)) ≤ c} := by
      intro ω
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, hPsi, hw]
    have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (1 - Real.exp (-t)) ≤
        ν (Prod.mk ω ⁻¹' {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c}) := by
      filter_upwards [hA4] with ω hω
      have h2 : 1 - Real.exp (-t) ≤
          (ν (Prod.mk ω ⁻¹' {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c})).toReal := by
        rw [hsetfib ω]
        exact hω
      calc ENNReal.ofReal (1 - Real.exp (-t))
          ≤ ENNReal.ofReal
              ((ν (Prod.mk ω ⁻¹' {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c})).toReal) :=
            ENNReal.ofReal_le_ofReal h2
        _ = ν (Prod.mk ω ⁻¹' {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c}) :=
            ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hF : @Measurable Ωp ℝ≥0∞
        (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
        ENNReal.measurableSpace
        fun ω : Ωp => ν (Prod.mk ω ⁻¹' {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c}) := by
      have h1 := @measurable_measure_prodMk_left Ωp (Fin n → Fin m → 𝒳)
        (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
        (inferInstance : MeasurableSpace (Fin n → Fin m → 𝒳)) ν inferInstance
        {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c} hA
      simpa only [Set.preimage_setOf_eq] using h1
    have hprodsup : MeasurableSpace.prod
        (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
        (inferInstance : MeasurableSpace (Fin n → Fin m → 𝒳))
        = MeasurableSpace.comap Prod.fst
            (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
          ⊔ MeasurableSpace.comap Prod.snd
              (inferInstance : MeasurableSpace (Fin n → Fin m → 𝒳)) := rfl
    have hgen : MeasurableSpace.prod
        (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ)))
        (inferInstance : MeasurableSpace (Fin n → Fin m → 𝒳))
        = MeasurableSpace.generateFrom
            {r : Set (Ωp × (Fin n → Fin m → 𝒳)) |
              ∃ a : Set Ωp, @MeasurableSet Ωp
                  (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))) a ∧
                ∃ t : Set (Fin n → Fin m → 𝒳), MeasurableSet t ∧ r = a ×ˢ t} := by
      rw [hprodsup]
      refine le_antisymm ?_ ?_
      · refine sup_le ?_ ?_
        · intro u hu
          obtain ⟨a, ha, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hu
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨a, ha, Set.univ, MeasurableSet.univ, by ext p; simp⟩
        · intro u hu
          obtain ⟨w, hw, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hu
          exact MeasurableSpace.measurableSet_generateFrom
            ⟨Set.univ, MeasurableSet.univ, w, hw, by ext p; simp⟩
      · refine MeasurableSpace.generateFrom_le ?_
        rintro r ⟨a, ha, w, hw, rfl⟩
        exact MeasurableSet.prod ha hw
    haveI hμprob : IsProbabilityMeasure μ := hμ
    have hXm' : Measurable X := hXm
    have hfm : Measurable fun ω : Ωp => (ω, X ω) := Measurable.prodMk measurable_id hXm'
    have hconst : ∫⁻ _ω : Ωp, ENNReal.ofReal (1 - Real.exp (-t)) ∂μ
        = ENNReal.ofReal (1 - Real.exp (-t)) := by
      rw [lintegral_const, measure_univ, mul_one]
    have hle : MeasurableSpace.generateFrom
        {r : Set (Ωp × (Fin n → Fin m → 𝒳)) |
          ∃ a : Set Ωp, @MeasurableSet Ωp
              (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))) a ∧
            ∃ t : Set (Fin n → Fin m → 𝒳), MeasurableSet t ∧ r = a ×ˢ t}
        ≤ (inferInstance : MeasurableSpace (Ωp × (Fin n → Fin m → 𝒳))) := by
      refine MeasurableSpace.generateFrom_le ?_
      rintro r ⟨a, ha, t, ht, rfl⟩
      exact MeasurableSet.prod (hmGle a ha) ht
    have hCuniv : (Set.univ : Set (Ωp × (Fin n → Fin m → 𝒳))) ∈
        {r : Set (Ωp × (Fin n → Fin m → 𝒳)) |
          ∃ a : Set Ωp, @MeasurableSet Ωp
              (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))) a ∧
            ∃ t : Set (Fin n → Fin m → 𝒳), MeasurableSet t ∧ r = a ×ˢ t} :=
      ⟨Set.univ, MeasurableSet.univ, Set.univ, MeasurableSet.univ, by ext q; simp⟩
    have htrimval : ∀ (μ₀ : Measure (Ωp × (Fin n → Fin m → 𝒳)))
        (s : Set (Ωp × (Fin n → Fin m → 𝒳))),
        @MeasurableSet (Ωp × (Fin n → Fin m → 𝒳)) (MeasurableSpace.generateFrom
          {r : Set (Ωp × (Fin n → Fin m → 𝒳)) |
            ∃ a : Set Ωp, @MeasurableSet Ωp
                (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))) a ∧
              ∃ t : Set (Fin n → Fin m → 𝒳), MeasurableSet t ∧ r = a ×ˢ t}) s →
        (Measure.trim μ₀ hle) s = μ₀ s := by
      intro μ₀ s hs
      have hsm : MeasurableSet s := hle s hs
      have h1 : ∫⁻ q, s.indicator 1 q ∂Measure.trim μ₀ hle
          = ∫⁻ q, s.indicator 1 q ∂μ₀ :=
        lintegral_trim hle (measurable_const.indicator hs)
      rwa [lintegral_indicator_one hs, lintegral_indicator_one hsm] at h1
    have hA_gen : @MeasurableSet (Ωp × (Fin n → Fin m → 𝒳)) (MeasurableSpace.generateFrom
        {r : Set (Ωp × (Fin n → Fin m → 𝒳)) |
          ∃ a : Set Ωp, @MeasurableSet Ωp
              (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))) a ∧
            ∃ t : Set (Fin n → Fin m → 𝒳), MeasurableSet t ∧ r = a ×ˢ t})
        {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c} := by
      rw [← hgen]
      exact hA
    have hkey : ENNReal.ofReal (1 - Real.exp (-t)) ≤ μ {ω : Ωp | Psi ω (X ω) ≤ c} := by
      have hA_amb : MeasurableSet {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c} :=
        hle _ hA_gen
      have hcur : Measurable fun y : Fin n → Fin m → 𝒳 => fun p : Fin n × Fin m => y p.1 p.2 := by
        refine measurable_pi_iff.mpr ?_
        intro p
        exact (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
      have hξeq : Measure.trim (Measure.map (fun ω : Ωp => (ω, X ω)) μ) hle
          = Measure.trim (μ.prod ν) hle := by
        refine Measure.ext_of_generateFrom_of_iUnion
          {r : Set (Ωp × (Fin n → Fin m → 𝒳)) |
            ∃ a : Set Ωp, @MeasurableSet Ωp
                (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))) a ∧
              ∃ t : Set (Fin n → Fin m → 𝒳), MeasurableSet t ∧ r = a ×ˢ t}
          (fun _ => Set.univ) rfl ?_ ?_ ?_ ?_ ?_
        · rintro s ⟨a, ha, u, hu, rfl⟩ w ⟨a', ha', u', hu', rfl⟩ -
          exact ⟨a ∩ a', ha.inter ha', u ∩ u', hu.inter hu', by
            ext q; simp only [Set.mem_inter_iff, Set.mem_prod]; tauto⟩
        · ext q; simp
        · intro _
          exact hCuniv
        · intro _
          rw [htrimval _ _ (MeasurableSpace.measurableSet_generateFrom hCuniv),
            Measure.map_apply hfm (hle _ (MeasurableSpace.measurableSet_generateFrom hCuniv))]
          simp
        · rintro s ⟨a, ha, u, hu, rfl⟩
          obtain ⟨a₀, ha₀, rfl⟩ := MeasurableSpace.measurableSet_comap.mp ha
          have hC1 : ((b ⁻¹' a₀) ×ˢ u) ∈
              {r : Set (Ωp × (Fin n → Fin m → 𝒳)) |
                ∃ a : Set Ωp, @MeasurableSet Ωp
                    (MeasurableSpace.comap b (inferInstance : MeasurableSpace (Fin n → 𝒳 → ℝ))) a ∧
                  ∃ t : Set (Fin n → Fin m → 𝒳), MeasurableSet t ∧ r = a ×ˢ t} :=
            ⟨b ⁻¹' a₀, MeasurableSpace.measurableSet_comap.mpr ⟨a₀, ha₀, rfl⟩, u, hu, rfl⟩
          have hC1m := MeasurableSpace.measurableSet_generateFrom hC1
          have ham : MeasurableSet (b ⁻¹' a₀) :=
            hmGle (b ⁻¹' a₀) (MeasurableSpace.measurableSet_comap.mpr ⟨a₀, ha₀, rfl⟩)
          have hamb : MeasurableSet ((b ⁻¹' a₀) ×ˢ u) := MeasurableSet.prod ham hu
          have hunc : Measurable fun q : Fin n × Fin m → 𝒳 => fun i j => q (i, j) := by
            refine measurable_pi_iff.mpr ?_
            intro i
            refine measurable_pi_iff.mpr ?_
            intro j
            exact measurable_pi_apply (i, j)
          have hu' : MeasurableSet ((fun q : Fin n × Fin m → 𝒳 => fun i j => q (i, j)) ⁻¹' u) :=
            hunc hu
          have hmul := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hbX')
            a₀ _ ha₀ hu'
          rw [htrimval _ _ hC1m, htrimval _ _ hC1m, Measure.map_apply hfm hamb,
            Measure.prod_prod]
          have hS : (fun ω p => X ω p.1 p.2) ⁻¹'
              ((fun q : Fin n × Fin m → 𝒳 => fun i j => q (i, j)) ⁻¹' u) = X ⁻¹' u := by
            ext ω
            simp
          have hseteq : (fun ω : Ωp => (ω, X ω)) ⁻¹' ((b ⁻¹' a₀) ×ˢ u)
              = b ⁻¹' a₀ ∩ (fun ω p => X ω p.1 p.2) ⁻¹'
                  ((fun q : Fin n × Fin m → 𝒳 => fun i j => q (i, j)) ⁻¹' u) := by
            ext ω
            simp
          rw [hseteq, hmul, hS, Measure.map_apply hXm' hu]
      have hch : μ {ω : Ωp | Psi ω (X ω) ≤ c}
          = ∫⁻ ω, ν (Prod.mk ω ⁻¹' {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c}) ∂μ := by
        rw [show {ω : Ωp | Psi ω (X ω) ≤ c}
            = (fun ω : Ωp => (ω, X ω)) ⁻¹'
                {q : Ωp × (Fin n → Fin m → 𝒳) | Psi q.1 q.2 ≤ c} from rfl,
          ← Measure.map_apply hfm hA_amb,
          ← htrimval (Measure.map (fun ω : Ωp => (ω, X ω)) μ) _ hA_gen, hξeq,
          htrimval (μ.prod ν) _ hA_gen]
        exact Measure.prod_apply hA_amb
      rw [hch, ← hconst]
      exact lintegral_mono_ae hpt
    have hfin : 1 - Real.exp (-t) ≤ μ.real {ω : Ωp | Psi ω (X ω) ≤ c} := by
      calc 1 - Real.exp (-t)
          = (ENNReal.ofReal (1 - Real.exp (-t))).toReal := by
            have hexp : Real.exp (-t) ≤ 1 := by
              rw [← Real.exp_zero]
              exact Real.exp_le_exp.mpr (by linarith)
            rw [ENNReal.toReal_ofReal (by linarith)]
        _ ≤ (μ {ω : Ωp | Psi ω (X ω) ≤ c}).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) hkey
        _ = μ.real {ω : Ωp | Psi ω (X ω) ≤ c} := rfl
    exact hfin
  /- @proof-region region.target-node.session.5ca937ee2f9108ba end -/

end

end Statlib.Imported

