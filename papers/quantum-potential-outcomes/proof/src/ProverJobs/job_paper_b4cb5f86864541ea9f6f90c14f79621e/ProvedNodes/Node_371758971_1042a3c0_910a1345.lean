import Lean
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Vocabulary
import ProverJobs.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Base

namespace PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_b4cb5f86864541ea9f6f90c14f79621e.Statlib.Imported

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

set_option autoImplicit false in
theorem conditional_scored_contrast_moments_1042a3c0 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (C : Set Ω) (hC : MeasurableSet C) (hCpos : 0 < P.real C)
    {I : Type*} [Fintype I] (Y : I → Type*) [∀ i : I, Fintype (Y i)]
    (O B : (i : I) → Y i → Set Ω)
    (hOmeas : ∀ (i : I) (y : Y i), MeasurableSet (O i y))
    (hBmeas : ∀ (i : I) (y : Y i), MeasurableSet (B i y))
    (hOcover : ∀ i : I, (⋃ y : Y i, O i y) = C)
    (hOdisj : ∀ (i : I) (y z : Y i), y ≠ z → Disjoint (O i y) (O i z))
    (hconsistent : ∀ (i : I) (y : Y i),
      P.real (O i y) / P.real C = P.real (C ∩ B i y) / P.real C)
    (hrandomized : ∀ (i : I) (y : Y i),
      P.real (C ∩ B i y) = P.real C * P.real (B i y))
    (hindep : ∀ (i j : I), i ≠ j → ∀ (y : Y i) (z : Y j),
      P.real (O i y ∩ O j z) / P.real C =
        (P.real (O i y) / P.real C) * (P.real (O j z) / P.real C))
    (score : (i : I) → Y i → ℝ) (b : I → ℝ)
    (H : Ω → ℝ) (hHmeas : Measurable H)
    (hH : ∀ ω : Ω, ω ∈ C → H ω =
      ∑ i : I, b i * (∑ y : Y i, (O i y).indicator (fun _ : Ω => score i y) ω)),
    let w := P.real C
    let p := fun (i : I) (y : Y i) => P.real (B i y)
    let mu := fun i : I => ateWeightedMean (p i) (score i)
    let v := fun i : I => ateWeightedVar (p i) (score i)
    let D := ∑ i : I, b i * mu i
    let V := ∑ i : I, b i ^ (2 : ℕ) * v i
    ((∫ ω in C, H ω ∂P), (∫ ω in C, (H ω - D) ^ (2 : ℕ) ∂P)) =
      (w * D, w * V) := by
  /- @proof-region region.target-node.session.aaedd905b828e2f9 begin -/
  classical
  intro Ω mΩ P hP C hC hCpos I hI Y hY O B hOmeas hBmeas hOcover hOdisj
    hconsistent hrandomized hindep score b H hHmeas hH w p mu v D V
  have hw : w ≠ 0 := ne_of_gt hCpos
  have hsub (i : I) (y : Y i) : O i y ⊆ C := by
    intro ω hω
    rw [← hOcover i]
    exact Set.mem_iUnion.mpr ⟨y, hω⟩
  have hmass (i : I) (y : Y i) : P.real (O i y) = w * p i y := by
    have he := hconsistent i y
    rw [hrandomized i y] at he
    exact (div_left_inj' hw).mp he
  have hmass₂ (i j : I) (hij : i ≠ j) (y : Y i) (z : Y j) :
      P.real (O i y ∩ O j z) = w * (p i y * p j z) := by
    have he := hindep i j hij y z
    rw [hmass i y, hmass j z] at he
    change P.real (O i y ∩ O j z) / w = (w * p i y / w) * (w * p j z / w) at he
    have hcancel (r : ℝ) : w * r / w = r := by field_simp
    rw [hcancel, hcancel] at he
    have h := (div_eq_iff hw).mp he
    simpa only [mul_comm (p i y * p j z) w] using h
  let ind (S : Set Ω) (a : ℝ) : Ω → ℝ := S.indicator (fun _ => a)
  have hind (S : Set Ω) (a : ℝ) (ω : Ω) : ind S a ω = if ω ∈ S then a else 0 := by
    classical
    rfl
  have hIntegrable (S : Set Ω) (hS : MeasurableSet S) (a : ℝ) :
      Integrable (ind S a) (P.restrict C) := (integrable_const a).indicator hS
  have hIntegral (S : Set Ω) (hS : MeasurableSet S) (hs : S ⊆ C) (a : ℝ) :
      (∫ ω in C, ind S a ω ∂P) = P.real S * a := by
    change (∫ ω, S.indicator (fun _ => a) ω ∂(P.restrict C)) = _
    rw [integral_indicator hS, setIntegral_const, measureReal_restrict_apply hS,
      Set.inter_eq_left.mpr hs]
    rfl
  let X (i : I) (f : Y i → ℝ) (ω : Ω) := ∑ y : Y i, ind (O i y) (f y) ω
  have hpick (i : I) (f : Y i → ℝ) (ω : Ω) (y : Y i) (hy : ω ∈ O i y) :
      X i f ω = f y := by
    change (∑ z : Y i, ind (O i z) (f z) ω) = f y
    rw [Finset.sum_eq_single y]
    · simp [hind, hy]
    · intro z _ hzy
      have hz : ω ∉ O i z := fun hz => Set.disjoint_left.mp (hOdisj i z y hzy) hz hy
      simp [hind, hz]
    · simp
  have hex (i : I) (ω : Ω) (hω : ω ∈ C) : ∃ y : Y i, ω ∈ O i y := by
    rw [← hOcover i] at hω
    exact Set.mem_iUnion.mp hω
  have hIntX (i : I) (f : Y i → ℝ) : Integrable (X i f) (P.restrict C) :=
    integrable_finset_sum _ (fun y _ => hIntegrable _ (hOmeas i y) _)
  have hMeanX (i : I) (f : Y i → ℝ) :
      (∫ ω in C, X i f ω ∂P) = w * ∑ y : Y i, p i y * f y := by
    change (∫ ω in C, ∑ y : Y i, ind (O i y) (f y) ω ∂P) = _
    rw [integral_finset_sum Finset.univ (fun y _ => hIntegrable _ (hOmeas i y) _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [hIntegral _ (hOmeas i y) (hsub i y), hmass, mul_assoc]
  have hnorm (i : I) : ∑ y : Y i, p i y = 1 := by
    have he : (∫ ω in C, X i (fun _ => 1) ω ∂P) = (∫ _ in C, (1 : ℝ) ∂P) := by
      apply setIntegral_congr_fun hC
      intro ω hω
      obtain ⟨y, hy⟩ := hex i ω hω
      exact hpick i (fun _ => 1) ω y hy
    rw [hMeanX, setIntegral_const] at he
    apply mul_left_cancel₀ hw
    simpa [w] using he
  have hmu (i : I) : mu i = ∑ y : Y i, p i y * score i y := by
    simp only [mu, ateWeightedMean, mul_comm]
  let f (i : I) (y : Y i) := score i y - mu i
  have hv (i : I) : v i = ∑ y : Y i, p i y * (f i y)^2 := by
    simp only [v, ateWeightedVar, f, mu, mul_comm]
  have hf (i : I) : ∑ y : Y i, p i y * f i y = 0 := by
    simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hnorm, one_mul, ← hmu, sub_self]
  have hcenter (i : I) (ω : Ω) (hω : ω ∈ C) : X i (score i) ω - mu i = X i (f i) ω := by
    obtain ⟨y, hy⟩ := hex i ω hω
    rw [hpick i (score i) ω y hy, hpick i (f i) ω y hy]
  let T (i j : I) (y : Y i) (z : Y j) := ind (O i y ∩ O j z) (f i y * f j z)
  have hTInt (i j : I) (y : Y i) (z : Y j) : Integrable (T i j y z) (P.restrict C) :=
    hIntegrable _ ((hOmeas i y).inter (hOmeas j z)) _
  have hXX (i j : I) (ω : Ω) : X i (f i) ω * X j (f j) ω = ∑ y : Y i, ∑ z : Y j, T i j y z ω := by
    dsimp only [X]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    by_cases hy : ω ∈ O i y <;> by_cases hz : ω ∈ O j z <;>
      simp [T, hind, hy, hz]
  have hIntXX (i j : I) : Integrable (fun ω => X i (f i) ω * X j (f j) ω) (P.restrict C) := by
    simp only [hXX]
    exact integrable_finset_sum _ (fun y _ => integrable_finset_sum _ (fun z _ => hTInt i j y z))
  have hCross (i j : I) (hij : i ≠ j) :
      (∫ ω in C, X i (f i) ω * X j (f j) ω ∂P) = 0 := by
    have he (y : Y i) (z : Y j) : (∫ ω in C, T i j y z ω ∂P) =
        w * ((p i y * f i y) * (p j z * f j z)) := by
      have hS : O i y ∩ O j z ⊆ C := fun _ hx => hsub i y hx.1
      change (∫ ω in C, ind (O i y ∩ O j z) (f i y * f j z) ω ∂P) = _
      rw [hIntegral _ ((hOmeas i y).inter (hOmeas j z)) hS, hmass₂ i j hij]
      ring
    simp only [hXX]
    rw [integral_finset_sum Finset.univ (fun y _ =>
      integrable_finset_sum Finset.univ (fun z _ => hTInt i j y z))]
    have he' (y : Y i) : (∫ ω in C, ∑ z : Y j, T i j y z ω ∂P) = 0 := by
      rw [integral_finset_sum Finset.univ (fun z _ => hTInt i j y z)]
      simp only [he, ← Finset.mul_sum, hf, mul_zero]
    simp [he']
  have hDiag (i : I) : (∫ ω in C, X i (f i) ω * X i (f i) ω ∂P) = w * v i := by
    calc
      _ = ∫ ω in C, X i (fun y => (f i y)^2) ω ∂P := by
        apply setIntegral_congr_fun hC
        intro ω hω
        obtain ⟨y, hy⟩ := hex i ω hω
        change X i (f i) ω * X i (f i) ω = X i (fun z => (f i z)^2) ω
        rw [hpick i (f i) ω y hy, hpick i (fun z => (f i z)^2) ω y hy, pow_two]
      _ = _ := by rw [hMeanX, hv]
  apply Prod.ext
  · calc
      (∫ ω in C, H ω ∂P) = ∫ ω in C, ∑ i : I, b i * X i (score i) ω ∂P := by
        apply setIntegral_congr_fun hC
        exact hH
      _ = ∑ i : I, b i * (w * mu i) := by
        rw [integral_finset_sum Finset.univ (fun i _ => (hIntX i (score i)).const_mul (b i))]
        simp only [integral_const_mul, hMeanX, ← hmu]
      _ = w * D := by
        change _ = w * ∑ i : I, b i * mu i
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  · have hHD (ω : Ω) (hω : ω ∈ C) : H ω - D = ∑ i : I, b i * X i (f i) ω := by
      change H ω - (∑ i : I, b i * mu i) = _
      have he : H ω = ∑ i : I, b i * X i (score i) ω := hH ω hω
      rw [he, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub, hcenter i ω hω]
    let U (i j : I) (ω : Ω) := (b i * b j) * (X i (f i) ω * X j (f j) ω)
    have hUInt (i j : I) : Integrable (U i j) (P.restrict C) := (hIntXX i j).const_mul _
    have hU (i j : I) : (∫ ω in C, U i j ω ∂P) = if j = i then w * (b i ^ 2 * v i) else 0 := by
      change (∫ ω in C, (b i * b j) * (X i (f i) ω * X j (f j) ω) ∂P) = _
      rw [integral_const_mul]
      by_cases h : j = i
      · rw [if_pos h, h, hDiag]
        ring
      · rw [if_neg h, hCross i j (Ne.symm h), mul_zero]
    calc
      (∫ ω in C, (H ω - D)^2 ∂P) = ∫ ω in C, ∑ i : I, ∑ j : I, U i j ω ∂P := by
        apply setIntegral_congr_fun hC
        intro ω hω
        change (H ω - D)^2 = ∑ i : I, ∑ j : I, U i j ω
        rw [hHD ω hω, pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [U]
        ring
      _ = ∑ i : I, w * (b i ^ 2 * v i) := by
        rw [integral_finset_sum Finset.univ (fun i _ =>
          integrable_finset_sum Finset.univ (fun j _ => hUInt i j))]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finset_sum Finset.univ (fun j _ => hUInt i j)]
        simp [hU]
      _ = w * V := by
        change _ = w * ∑ i : I, b i ^ 2 * v i
        rw [Finset.mul_sum]
  /- @proof-region region.target-node.session.aaedd905b828e2f9 end -/

end Statlib.Imported

