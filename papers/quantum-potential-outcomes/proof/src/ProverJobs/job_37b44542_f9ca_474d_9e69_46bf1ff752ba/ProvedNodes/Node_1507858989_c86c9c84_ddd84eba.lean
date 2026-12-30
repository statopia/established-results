import Lean
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Vocabulary
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Base
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.ProvedNodes.Node_2523873166_640ab7c1_a3174944
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.ProvedNodes.Node_3003408243_360f693c_6705d380
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.ProvedNodes.Node_846368664_08f37efb_2a02a978

namespace PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba


open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.ATETrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.ATETrial))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported.ATETrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem ate_arm_sample_variance_consistency_c86c9c84 : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    {arms : Finset (S × R)} {Y : R → Type*} [∀ r : R, Fintype (Y r)]
    {Ω : ℕ → Type*} [∀ k : ℕ, MeasurableSpace (Ω k)]
    {n : ℕ → ℕ} (E : (k : ℕ) → ATETrial arms Y (n k) (Ω k))
    (m : ℕ → ATEArm arms → ℕ)
    (hmPos : ∀ (k : ℕ) (h : ATEArm arms), 0 < m k h)
    (hmSum : ∀ k : ℕ, (∑ h : ATEArm arms, m k h) = n k)
    (hcomplete : ∀ k : ℕ, (E k).completeRandomization (m k))
    (hrandomized : ∀ k : ℕ, (E k).randomizedAssignment)
    (hconsistent : ∀ k : ℕ, (E k).quantumConsistency)
    (hindep : ∀ k : ℕ, (E k).conditionallyIndependent)
    (b : (h : ATEArm arms) → Y h.val.2 → ℝ) (g : ATEArm arms)
    (hmInf : Tendsto (fun k : ℕ => m k g) atTop atTop)
    (hbound : ∃ B : ℝ, 0 < B ∧ ∀ (k : ℕ) (i : Fin (n k)),
      ∀ᵐ ω ∂((E k).law.toMeasure), |b g ((E k).potential i g ω)| ≤ B),
    let P := fun k : ℕ => (E k).law.toMeasure
    let p := fun (k : ℕ) (i : Fin (n k)) (y : Y g.val.2) =>
      (P k).real ((E k).potentialEvent i g y)
    let mu := fun (k : ℕ) (i : Fin (n k)) => ateWeightedMean (p k i) (b g)
    let v := fun (k : ℕ) (i : Fin (n k)) => ateWeightedVar (p k i) (b g)
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun k : ℕ => (P k).real {ω : Ω k |
        ε < |(E k).sampleVar (m k) b g ω -
          (atePopCov (mu k) (mu k) + atePopMean (v k))|}) atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.48dde72bfefe08a7 begin -/
  classical
  intro S R _ _ arms Y _ Ω _ n E m hmPos hmSum hcomplete hrandomized hconsistent
    hindep b g hmInf hbound P p mu v ε hε
  have hmn (k : ℕ) : m k g ≤ n k := by
    rw [← hmSum k]
    exact Finset.single_le_sum (fun h _ => Nat.zero_le (m k h)) (Finset.mem_univ g)
  have hm2 : ∀ᶠ k in atTop, 2 ≤ m k g := (tendsto_atTop.1 hmInf) 2
  let B : ℝ := 1 + ∑ y : Y g.val.2, |b g y|
  have hB : 0 < B := by
    dsimp [B]
    have h := Finset.sum_nonneg (s := (Finset.univ : Finset (Y g.val.2)))
      (fun y _ => abs_nonneg (b g y))
    linarith
  have hb (y : Y g.val.2) : |b g y| ≤ B := by
    have h := Finset.single_le_sum (fun y _ => abs_nonneg (b g y)) (Finset.mem_univ y)
    dsimp [B]
    linarith
  let c : (h : ATEArm arms) → Y h.val.2 → ℝ := fun h y => (b h y) ^ 2
  let q : (k : ℕ) → Fin (n k) → ℝ := fun k i => ateWeightedMean (p k i) (c g)
  let a₁ : ℕ → ℝ := fun k => atePopMean (mu k)
  let a₂ : ℕ → ℝ := fun k => atePopMean (q k)
  let M₁ : (k : ℕ) → Ω k → ℝ := fun k => (E k).armMean (m k) b g
  let M₂ : (k : ℕ) → Ω k → ℝ := fun k => (E k).armMean (m k) c g
  let δ₁ : ℝ := ε / (16 * B)
  let δ₂ : ℝ := ε / 8
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₂ : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hc (y : Y g.val.2) : |c g y| ≤ B ^ 2 := by
    dsimp [c]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (b g y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hb y) _
  let A₁ : (k : ℕ) → Set (Ω k) := fun k => {w | δ₁ < |M₁ k w - a₁ k|}
  let A₂ : (k : ℕ) → Set (Ω k) := fun k => {w | δ₂ < |M₂ k w - a₂ k|}
  have htail₁ (k : ℕ) (hk : 2 ≤ m k g) :
      (P k).real (A₁ k) ≤ 18 * B ^ 2 / ((m k g : ℝ) * δ₁ ^ 2) :=
    ate_arm_mean_tail_bound_360f693c (E k) (m k) (hmPos k) (hmSum k) (hcomplete k)
      (hrandomized k) (hconsistent k) (hindep k) g hk b B hB hb δ₁ hδ₁
  have htail₂ (k : ℕ) (hk : 2 ≤ m k g) :
      (P k).real (A₂ k) ≤ 18 * (B ^ 2) ^ 2 / ((m k g : ℝ) * δ₂ ^ 2) :=
    ate_arm_mean_tail_bound_360f693c (E k) (m k) (hmPos k) (hmSum k) (hcomplete k)
      (hrandomized k) (hconsistent k) (hindep k) g hk c (B ^ 2) (by positivity) hc δ₂ hδ₂
  have hp (k : ℕ) (i : Fin (n k)) : (∑ y, p k i y) = 1 := by
    have hmeas (y : Y g.val.2) : MeasurableSet ((E k).potentialEvent i g y) := by
      exact (E k).measurablePotential i g (by trivial : @MeasurableSet _ ⊤ {y})
    have hdis : Pairwise (Function.onFun Disjoint ((E k).potentialEvent i g)) := by
      intro x y hxy
      change Disjoint ((E k).potentialEvent i g x) ((E k).potentialEvent i g y)
      rw [Set.disjoint_left]
      intro w hx hy
      change (E k).potential i g w = x at hx
      change (E k).potential i g w = y at hy
      exact hxy (hx.symm.trans hy)
    have hun : (⋃ y, (E k).potentialEvent i g y) = Set.univ := by
      ext w
      simp [ATETrial.potentialEvent]
    change (∑ y, (P k).real ((E k).potentialEvent i g y)) = 1
    rw [← measureReal_iUnion_fintype hdis hmeas, hun]
    exact measureReal_univ_eq_one
  have hmeanBound {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℝ) (D : ℝ)
      (hs : 0 < s.card) (hx : ∀ i ∈ s, |x i| ≤ D) :
      |(∑ i ∈ s, x i) / (s.card : ℝ)| ≤ D := by
    have hs' : (0 : ℝ) < s.card := by exact_mod_cast hs
    rw [abs_div, abs_of_pos hs', div_le_iff₀ hs']
    calc
      |∑ i ∈ s, x i| ≤ ∑ i ∈ s, |x i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ s, D := Finset.sum_le_sum hx
      _ = D * (s.card : ℝ) := by simp [nsmul_eq_mul, mul_comm]
  have hweightedBound (k : ℕ) (i : Fin (n k)) (x : Y g.val.2 → ℝ) (D : ℝ)
      (hx : ∀ y, |x y| ≤ D) : |ateWeightedMean (p k i) x| ≤ D := by
    unfold ateWeightedMean
    calc
      |∑ y, x y * p k i y| ≤ ∑ y, |x y * p k i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, D * p k i y := by
        apply Finset.sum_le_sum
        intro y _
        have hpy : 0 ≤ p k i y := measureReal_nonneg
        rw [abs_mul, abs_of_nonneg hpy]
        exact mul_le_mul_of_nonneg_right (hx y) hpy
      _ = D := by rw [← Finset.mul_sum, hp, mul_one]
  have hμ (k : ℕ) (i : Fin (n k)) : |mu k i| ≤ B := hweightedBound k i (b g) B hb
  have ha₁ (k : ℕ) : |a₁ k| ≤ B := by
    have hs : 0 < (Finset.univ : Finset (Fin (n k))).card := by
      simpa using lt_of_lt_of_le (hmPos k g) (hmn k)
    simpa [a₁, atePopMean] using hmeanBound Finset.univ (mu k) B hs (fun i _ => hμ k i)
  have hscore (k : ℕ) (w : Ω k) (i : Fin (n k))
      (hi : i ∈ assigned ((E k).alloc w) g) : |(E k).score b w i| ≤ B := by
    have he : (E k).alloc w i = g := (Finset.mem_filter.mp hi).2
    rw [← he] at hb
    exact hb ((E k).obs w i)
  have hM₁ (k : ℕ) (w : Ω k) (hw : (assigned ((E k).alloc w) g).card = m k g) :
      |M₁ k w| ≤ B := by
    have hs : 0 < (assigned ((E k).alloc w) g).card := by rw [hw]; exact hmPos k g
    have hh := hmeanBound (assigned ((E k).alloc w) g) ((E k).score b w) B
      hs (fun i hi => hscore k w i hi)
    simpa only [hw, M₁, ATETrial.armMean] using hh
  have hv (k : ℕ) (i : Fin (n k)) : v k i = q k i - (mu k i) ^ 2 := by
    change (∑ y, (b g y - mu k i) ^ 2 * p k i y) = _
    calc
      _ = ∑ y, (c g y * p k i y - (2 * mu k i) * (b g y * p k i y) +
          (mu k i) ^ 2 * p k i y) := by
        apply Finset.sum_congr rfl
        intro y _
        dsimp only [c]
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, hp]
        change q k i - (2 * mu k i) * mu k i + (mu k i) ^ 2 * 1 = _
        ring
  have hsupport (k : ℕ) : ∀ᵐ w ∂P k, (assigned ((E k).alloc w) g).card = m k g := by
    rw [ae_iff]
    let H : (Fin (n k) → ATEArm arms) → Set (Ω k) :=
      fun γ => if (assigned γ g).card = m k g then ∅ else (E k).allocEvent γ
    have he : {w | ¬ (assigned ((E k).alloc w) g).card = m k g} = ⋃ γ, H γ := by
      ext w
      constructor
      · intro hw
        change ¬ (assigned ((E k).alloc w) g).card = m k g at hw
        exact Set.mem_iUnion.mpr ⟨(E k).alloc w, by simp [H, hw, ATETrial.allocEvent]⟩
      · intro hw
        obtain ⟨γ, hγ⟩ := Set.mem_iUnion.mp hw
        by_cases hg : (assigned γ g).card = m k g
        · simp [H, hg] at hγ
        · have heq : (E k).alloc w = γ := by simpa [H, hg, ATETrial.allocEvent] using hγ
          simpa [heq] using hg
    rw [he, measure_iUnion_null_iff]
    intro γ
    by_cases hg : (assigned γ g).card = m k g
    · simp [H, hg]
    · simp only [H, if_neg hg]
      rw [← measureReal_eq_zero_iff]
      have hbad : ¬ ∀ a : ATEArm arms, (assigned γ a).card = m k a := fun h => hg (h g)
      have hcγ := hcomplete k γ
      unfold ATETrial.completeRandomization at hcγ
      dsimp only at hcγ
      rw [if_neg hbad] at hcγ
      exact hcγ
  have hcenter {N : ℕ} (s : Finset (Fin N)) (x : Fin N → ℝ) (a : ℝ)
      (ha : (∑ i ∈ s, x i) = (s.card : ℝ) * a) :
      (∑ i ∈ s, (x i - a) ^ 2) = (∑ i ∈ s, x i ^ 2) - (s.card : ℝ) * a ^ 2 := by
    calc
      _ = ∑ i ∈ s, (x i ^ 2 - (2 * a) * x i + a ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ha]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  let U : (k : ℕ) → Ω k → ℝ := fun k w => M₂ k w - M₁ k w ^ 2
  let V : ℕ → ℝ := fun k => a₂ k - a₁ k ^ 2
  let T : ℕ → ℝ := fun k => atePopCov (mu k) (mu k) + atePopMean (v k)
  have hsample (k : ℕ) (w : Ω k) (hw : (assigned ((E k).alloc w) g).card = m k g) :
      (E k).sampleVar (m k) b g w = (m k g : ℝ) * U k w / ((m k g : ℝ) - 1) := by
    let s := assigned ((E k).alloc w) g
    let x := (E k).score b w
    have hm : (m k g : ℝ) ≠ 0 := by exact_mod_cast (hmPos k g).ne'
    have hsum : (∑ i ∈ s, x i) = (m k g : ℝ) * M₁ k w := by
      change (∑ i ∈ s, x i) = (m k g : ℝ) * ((∑ i ∈ s, x i) / (m k g : ℝ))
      field_simp
    have hsum₂ : (∑ i ∈ s, x i ^ 2) = (m k g : ℝ) * M₂ k w := by
      change (∑ i ∈ s, x i ^ 2) = (m k g : ℝ) * ((∑ i ∈ s, x i ^ 2) / (m k g : ℝ))
      field_simp
    change (∑ i ∈ s, (x i - M₁ k w) ^ 2) / _ = _
    change s.card = m k g at hw
    rw [hcenter s x (M₁ k w) (by rw [hw, hsum]), hw, hsum₂]
    congr 1
    dsimp only [U]
    ring
  let D : ℕ → ℝ := fun k => (∑ i : Fin (n k), (mu k i - a₁ k) ^ 2) / (n k : ℝ)
  have hD (k : ℕ) : D k = V k - atePopMean (v k) := by
    have hn : (n k : ℝ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (hmPos k g) (hmn k)).ne'
    have hsum : (∑ i, mu k i) = (n k : ℝ) * a₁ k := by
      change (∑ i, mu k i) = (n k : ℝ) * ((∑ i, mu k i) / (n k : ℝ))
      field_simp
    have hsumv : (∑ i, v k i) = (∑ i, q k i) - (∑ i, (mu k i) ^ 2) := by
      simp only [hv, Finset.sum_sub_distrib]
    change (∑ i, (mu k i - a₁ k) ^ 2) / (n k : ℝ) = _
    rw [hcenter Finset.univ (mu k) (a₁ k) (by simpa using hsum)]
    simp only [Finset.card_univ, Fintype.card_fin, V, a₂, atePopMean, hsumv]
    field_simp
    <;> ring
  have hDb (k : ℕ) : |D k| ≤ 4 * B ^ 2 := by
    have hs : 0 < (Finset.univ : Finset (Fin (n k))).card := by
      simpa using lt_of_lt_of_le (hmPos k g) (hmn k)
    simpa [D] using hmeanBound Finset.univ (fun i => (mu k i - a₁ k) ^ 2)
      (4 * B ^ 2) hs (fun i _ => by
        have hle : |mu k i - a₁ k| ≤ 2 * B := by
          linarith [abs_sub (mu k i) (a₁ k), hμ k i, ha₁ k]
        change |(mu k i - a₁ k) ^ 2| ≤ 4 * B ^ 2
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (mu k i - a₁ k)]
        calc
          _ ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle _
          _ = _ := by ring)
  have hpop (k : ℕ) (hk : 2 ≤ m k g) :
      T k - V k = D k / ((n k : ℝ) - 1) := by
    have hn : (2 : ℝ) ≤ n k := by exact_mod_cast hk.trans (hmn k)
    have hn₀ : (n k : ℝ) ≠ 0 := by linarith
    have hn₁ : (n k : ℝ) - 1 ≠ 0 := by linarith
    have he : atePopCov (mu k) (mu k) = (n k : ℝ) * D k / ((n k : ℝ) - 1) := by
      simp only [atePopCov, ← pow_two, D, a₁]
      field_simp
    change atePopCov (mu k) (mu k) + atePopMean (v k) - V k = _
    rw [he]
    have hh : atePopMean (v k) - V k = -(D k) := by linarith [hD k]
    rw [show (n k : ℝ) * D k / ((n k : ℝ) - 1) + atePopMean (v k) - V k =
      (n k : ℝ) * D k / ((n k : ℝ) - 1) + (atePopMean (v k) - V k) by ring, hh]
    field_simp
    <;> ring
  have ha₂ (k : ℕ) : |a₂ k| ≤ B ^ 2 := by
    have hs : 0 < (Finset.univ : Finset (Fin (n k))).card := by
      simpa using lt_of_lt_of_le (hmPos k g) (hmn k)
    simpa [a₂, atePopMean] using hmeanBound Finset.univ (q k) (B ^ 2) hs
      (fun i _ => hweightedBound k i (c g) (B ^ 2) hc)
  have hV (k : ℕ) : |V k| ≤ 2 * B ^ 2 := by
    have ha : |a₁ k ^ 2| ≤ B ^ 2 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (a₁ k)]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha₁ k) _
    change |a₂ k - a₁ k ^ 2| ≤ _
    linarith [abs_sub (a₂ k) (a₁ k ^ 2), ha₂ k]
  have hclose (k : ℕ) (w : Ω k) (hw : (assigned ((E k).alloc w) g).card = m k g)
      (h₁ : |M₁ k w - a₁ k| ≤ δ₁) (h₂ : |M₂ k w - a₂ k| ≤ δ₂) :
      |U k w - V k| ≤ ε / 4 := by
    have hplus : |M₁ k w + a₁ k| ≤ 2 * B := by
      linarith [abs_add_le (M₁ k w) (a₁ k), hM₁ k w hw, ha₁ k]
    have hsq : |M₁ k w ^ 2 - a₁ k ^ 2| ≤ ε / 8 := by
      rw [show M₁ k w ^ 2 - a₁ k ^ 2 = (M₁ k w - a₁ k) * (M₁ k w + a₁ k) by ring,
        abs_mul]
      calc
        _ ≤ δ₁ * (2 * B) := mul_le_mul h₁ hplus (abs_nonneg _) hδ₁.le
        _ = _ := by dsimp only [δ₁]; field_simp <;> norm_num <;> ring
    change |(M₂ k w - M₁ k w ^ 2) - (a₂ k - a₁ k ^ 2)| ≤ _
    rw [show (M₂ k w - M₁ k w ^ 2) - (a₂ k - a₁ k ^ 2) =
      (M₂ k w - a₂ k) - (M₁ k w ^ 2 - a₁ k ^ 2) by ring]
    have hh := abs_sub (M₂ k w - a₂ k) (M₁ k w ^ 2 - a₁ k ^ 2)
    dsimp only [δ₂] at h₂
    linarith
  have hmReal : Tendsto (fun k => (m k g : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hmInf
  have hmLarge : ∀ᶠ k in atTop, 1 + 12 * B ^ 2 / ε ≤ (m k g : ℝ) :=
    (tendsto_atTop.1 hmReal) _
  have hgood (k : ℕ) (hk : 2 ≤ m k g) (hL : 1 + 12 * B ^ 2 / ε ≤ (m k g : ℝ))
      (w : Ω k) (hw : (assigned ((E k).alloc w) g).card = m k g)
      (h₁ : |M₁ k w - a₁ k| ≤ δ₁) (h₂ : |M₂ k w - a₂ k| ≤ δ₂) :
      |(E k).sampleVar (m k) b g w - T k| ≤ ε := by
    let r : ℝ := m k g
    let t : ℝ := n k
    have hr : 2 ≤ r := by dsimp [r]; exact_mod_cast hk
    have hrt : r ≤ t := by dsimp [r, t]; exact_mod_cast hmn k
    have hr1 : 0 < r - 1 := by linarith
    have ht1 : 0 < t - 1 := by linarith
    have hratio : r / (r - 1) ≤ 2 := (div_le_iff₀ hr1).2 (by linarith)
    have hratio₀ : 0 ≤ r / (r - 1) := div_nonneg (by linarith) hr1.le
    have hcalc : r * U k w / (r - 1) - V k =
        r / (r - 1) * (U k w - V k) + V k / (r - 1) := by
      field_simp [hr1.ne']
      <;> ring
    have hsample' : |(E k).sampleVar (m k) b g w - V k| ≤
        ε / 2 + (2 * B ^ 2) / (r - 1) := by
      rw [hsample k w hw]
      change |r * U k w / (r - 1) - V k| ≤ _
      rw [hcalc]
      calc
        _ ≤ |r / (r - 1) * (U k w - V k)| + |V k / (r - 1)| := abs_add_le _ _
        _ ≤ 2 * (ε / 4) + (2 * B ^ 2) / (r - 1) := by
          rw [abs_mul, abs_of_nonneg hratio₀, abs_div, abs_of_pos hr1]
          exact add_le_add (mul_le_mul hratio (hclose k w hw h₁ h₂) (abs_nonneg _) (by norm_num))
            (div_le_div_of_nonneg_right (hV k) hr1.le)
        _ = _ := by ring
    have hpop' : |V k - T k| ≤ (4 * B ^ 2) / (r - 1) := by
      rw [abs_sub_comm, hpop k hk]
      change |D k / (t - 1)| ≤ _
      rw [abs_div, abs_of_pos ht1]
      exact (div_le_div_of_nonneg_right (hDb k) ht1.le).trans
        (div_le_div_of_nonneg_left (by positivity) hr1 (by linarith))
    have hcorr : 6 * B ^ 2 / (r - 1) ≤ ε / 2 := by
      change 1 + 12 * B ^ 2 / ε ≤ r at hL
      have h := (div_le_iff₀ hε).1 (show 12 * B ^ 2 / ε ≤ r - 1 by linarith)
      apply (div_le_iff₀ hr1).2
      nlinarith
    calc
      _ ≤ |(E k).sampleVar (m k) b g w - V k| + |V k - T k| := abs_sub_le _ _ _
      _ ≤ (ε / 2 + (2 * B ^ 2) / (r - 1)) + (4 * B ^ 2) / (r - 1) :=
        add_le_add hsample' hpop'
      _ = ε / 2 + 6 * B ^ 2 / (r - 1) := by ring
      _ ≤ ε := by linarith
  let Bad : (k : ℕ) → Set (Ω k) :=
    fun k => {w | ¬ (assigned ((E k).alloc w) g).card = m k g}
  let F : ℕ → ℝ := fun k => (P k).real {w | ε < |(E k).sampleVar (m k) b g w - T k|}
  let K : ℝ := 18 * B ^ 2 / δ₁ ^ 2 + 18 * (B ^ 2) ^ 2 / δ₂ ^ 2
  have hupper : ∀ᶠ k in atTop, F k ≤ K * (m k g : ℝ)⁻¹ := by
    filter_upwards [hm2, hmLarge] with k hk hL
    have hBad : (P k).real (Bad k) = 0 := by
      rw [measureReal_eq_zero_iff]
      exact ae_iff.mp (hsupport k)
    have hincl : {w | ε < |(E k).sampleVar (m k) b g w - T k|} ⊆
        (A₁ k ∪ A₂ k) ∪ Bad k := by
      intro w hw
      by_contra hnot
      have h₁ : |M₁ k w - a₁ k| ≤ δ₁ := le_of_not_gt (fun h => hnot (Or.inl (Or.inl h)))
      have h₂ : |M₂ k w - a₂ k| ≤ δ₂ := le_of_not_gt (fun h => hnot (Or.inl (Or.inr h)))
      have hvalid : (assigned ((E k).alloc w) g).card = m k g := by
        by_contra h
        exact hnot (Or.inr h)
      exact (not_lt_of_ge (hgood k hk hL w hvalid h₁ h₂)) hw
    calc
      F k ≤ (P k).real ((A₁ k ∪ A₂ k) ∪ Bad k) := measureReal_mono hincl
      _ ≤ (P k).real (A₁ k ∪ A₂ k) + (P k).real (Bad k) := measureReal_union_le _ _
      _ = (P k).real (A₁ k ∪ A₂ k) := by rw [hBad, add_zero]
      _ ≤ (P k).real (A₁ k) + (P k).real (A₂ k) := measureReal_union_le _ _
      _ ≤ _ := (add_le_add (htail₁ k hk) (htail₂ k hk)).trans (by
        dsimp only [K]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring_nf
        <;> rfl)
  have hlim : Tendsto (fun k => K * (m k g : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hmReal).const_mul K
  change Tendsto F atTop (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => measureReal_nonneg) hupper
  /- @proof-region region.target-node.session.48dde72bfefe08a7 end -/

end

end Statlib.Imported

