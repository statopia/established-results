import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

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
theorem fixed_array_randomization_0a586c8c : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (n : ℕ) (hn : 2 ≤ n)
    (size : CLTArm arms → ℕ)
    (hsizePos : ∀ g : CLTArm arms, 0 < size g)
    (hsizeSum : (∑ g : CLTArm arms, size g) = n)
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (alloc : Ω → Fin n → CLTArm arms)
    (halloc : @Measurable Ω (Fin n → CLTArm arms) _ ⊤ alloc)
    (hcomplete : by
      classical
      let valid : (Fin n → CLTArm arms) → Prop :=
        fun gamma => ∀ g : CLTArm arms, (assigned gamma g).card = size g
      exact ∀ gamma : Fin n → CLTArm arms,
        P.toMeasure.real {ω : Ω | alloc ω = gamma} =
          if valid gamma then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (x : CLTArm arms → Fin n → ℝ),
    let H : CLTArm arms → Ω → ℝ := fun g ω =>
      (∑ i ∈ assigned (alloc ω) g, x g i) / (size g : ℝ)
    (∀ g : CLTArm arms, (∫ ω, H g ω ∂P.toMeasure) = cltPopMean (x g)) ∧
    (∀ g h : CLTArm arms,
      ProbabilityTheory.covariance (H g) (H h) P.toMeasure =
        (if g = h then cltPopCov (x g) (x g) / (size g : ℝ) else 0) -
          cltPopCov (x g) (x h) / (n : ℝ)) := by
  /- @proof-region region.target-node.session.7cd3fe30a366408c begin -/
  classical
  intro S R _ _ arms n hn size hsizePos hsizeSum Ω _ P alloc halloc hcomplete x H
  let A := Fin n → CLTArm arms
  let μ := P.toMeasure
  let V : A → Prop := fun γ => ∀ g, (assigned γ g).card = size g
  let w : A → ℝ := fun γ => if V γ then ((Finset.univ.filter V).card : ℝ)⁻¹ else 0
  let L : (A → ℝ) → ℝ := fun f => ∑ γ : A, w γ * f γ
  have hw (γ : A) : μ.real {ω | alloc ω = γ} = w γ := hcomplete γ
  have hmeas (γ : A) : MeasurableSet {ω | alloc ω = γ} :=
    halloc (t := {γ}) (by trivial)
  have hre (f : A → ℝ) (ω : Ω) :
      (∑ γ : A, Set.indicator {ω' | alloc ω' = γ} (fun _ => f γ) ω) = f (alloc ω) := by
    classical
    rw [Finset.sum_eq_single (alloc ω)]
    · simp
    · intro γ _ hγ
      exact Set.indicator_of_notMem (Ne.symm hγ) _
    · simp
  have hL (f : A → ℝ) : (∫ ω, f (alloc ω) ∂μ) = L f := by
    simp_rw [← hre f]
    rw [integral_finset_sum _ (fun γ _ => (integrable_const (f γ)).indicator (hmeas γ))]
    apply Finset.sum_congr rfl
    intro γ _
    rw [integral_indicator (hmeas γ), integral_const, measureReal_restrict_apply_univ, hw]
    rfl
  have hOne : L (fun _ => 1) = 1 := by
    rw [← hL, integral_const]
    simp [μ]
  have hSupport (f : A → ℝ) (c : ℝ) (hf : ∀ γ, V γ → f γ = c) : L f = c := by
    calc
      L f = L (fun _ => c) := by
        apply Finset.sum_congr rfl
        intro γ _
        by_cases hv : V γ
        · rw [hf γ hv]
        · simp [w, hv]
      _ = c * L (fun _ => 1) := by simp [L, Finset.mul_sum, mul_comm]
      _ = c := by rw [hOne, mul_one]
  have hLsum (f : Fin n → A → ℝ) :
      L (fun γ => ∑ i, f i γ) = ∑ i, L (f i) := by
    simp only [L, Finset.mul_sum]
    exact Finset.sum_comm
  have hLscale (c : ℝ) (f : A → ℝ) : L (fun γ => c * f γ) = c * L f := by
    simp only [L, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  let Z : Fin n → CLTArm arms → A → ℝ := fun i g γ => if γ i = g then 1 else 0
  have hZsum (g : CLTArm arms) (γ : A) :
      (∑ i, Z i g γ) = ((assigned γ g).card : ℝ) := by
    rw [show (∑ i, Z i g γ) = ∑ i ∈ assigned γ g, (1 : ℝ) by
      exact (Finset.sum_filter (fun i => γ i = g) (fun _ => (1 : ℝ))).symm]
    simp
  have hPerm (e : Equiv.Perm (Fin n)) (f : A → ℝ) :
      L (fun γ => f (γ ∘ e)) = L f := by
    let E : A ≃ A :=
      { toFun := fun γ => γ ∘ e
        invFun := fun γ => γ ∘ e.symm
        left_inv := by intro γ; funext i; simp [Function.comp_def]
        right_inv := by intro γ; funext i; simp [Function.comp_def] }
    have hv (γ : A) : V (E γ) ↔ V γ := by
      have hc (g : CLTArm arms) : (assigned (E γ) g).card = (assigned γ g).card := by
        have hr : (∑ i, Z i g (E γ)) = ∑ i, Z i g γ :=
          Equiv.sum_comp e (fun i => Z i g γ)
        simp only [hZsum] at hr
        exact_mod_cast hr
      change (∀ g, (assigned (E γ) g).card = size g) ↔ ∀ g, (assigned γ g).card = size g
      simp only [hc]
    calc
      L (fun γ => f (γ ∘ e)) = ∑ γ : A, w (E γ) * f (E γ) := by
        apply Finset.sum_congr rfl
        intro γ _
        change w γ * f (E γ) = w (E γ) * f (E γ)
        simp only [w, hv]
      _ = L f := Equiv.sum_comp E (fun γ => w γ * f γ)
  have hFirstConst (g : CLTArm arms) (i k : Fin n) : L (Z i g) = L (Z k g) := by
    simpa only [Z, Function.comp_def, Equiv.swap_apply_left] using
      (hPerm (Equiv.swap i k) (Z i g)).symm
  have hSecondConst (g h : CLTArm arms) (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l) :
      L (fun γ => Z i g γ * Z j h γ) = L (fun γ => Z k g γ * Z l h γ) := by
    let p := Equiv.swap i k
    have hp : p i = k := Equiv.swap_apply_left _ _
    have hj : k ≠ p j := fun he => hij (p.injective (hp.trans he))
    let q := Equiv.swap (p j) l
    have hqi : q (p i) = k := by
      rw [hp]
      exact Equiv.swap_apply_of_ne_of_ne hj hkl
    have hqj : q (p j) = l := Equiv.swap_apply_left _ _
    simpa only [Z, Function.comp_def, Equiv.trans_apply, hqi, hqj] using
      (hPerm (p.trans q) (fun γ => Z i g γ * Z j h γ)).symm
  have hnR : (n : ℝ) ≠ 0 := by
    have hnPos : 0 < n := by omega
    positivity
  have hFirst (g : CLTArm arms) (i : Fin n) : L (Z i g) = (size g : ℝ) / n := by
    apply (eq_div_iff hnR).2
    calc
      L (Z i g) * (n : ℝ) = ∑ j : Fin n, L (Z j g) := by
        simp [hFirstConst g _ i, mul_comm]
      _ = L (fun γ => ∑ j : Fin n, Z j g γ) := (hLsum _).symm
      _ = (size g : ℝ) := hSupport _ _ (fun γ hv => by rw [hZsum, hv g])
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by
    intro he
    have hv := congrArg Fin.val he
    change (0 : ℕ) = 1 at hv
    omega
  let D (g h : CLTArm arms) : ℝ := if g = h then (size g : ℝ) / n else 0
  let O (g h : CLTArm arms) : ℝ := L (fun γ => Z i₀ g γ * Z i₁ h γ)
  have hSecond (g h : CLTArm arms) (i j : Fin n) :
      L (fun γ => Z i g γ * Z j h γ) = if i = j then D g h else O g h := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      by_cases hgh : g = h
      · subst h
        rw [show (fun γ => Z i g γ * Z i g γ) = Z i g by
          funext γ
          by_cases he : γ i = g <;> simp [Z, he]]
        simpa [D] using hFirst g i
      · have hz : (fun γ => Z i g γ * Z i h γ) = fun _ => 0 := by
          funext γ
          by_cases he : γ i = g
          · simp [Z, he, hgh]
          · simp [Z, he]
        rw [hz, hSupport _ 0 (fun _ _ => rfl)]
        simp [D, hgh]
    · rw [if_neg hij]
      exact hSecondConst g h i j i₀ i₁ hij h01
  have hMix (d o : ℝ) (a b : Fin n → ℝ) :
      (∑ i, ∑ j, (if i = j then d else o) * (a i * b j)) =
        (d - o) * (∑ i, a i * b i) + o * (∑ i, a i) * (∑ j, b j) := by
    have hrow (i : Fin n) :
        (∑ j, (if i = j then d else o) * (a i * b j)) =
          (d - o) * (a i * b i) + (o * a i) * (∑ j, b j) := by
      have hterm (j : Fin n) :
          (if i = j then d else o) * (a i * b j) =
            (if j = i then (d - o) * (a i * b i) else 0) + (o * a i) * b j := by
        by_cases he : j = i
        · subst j
          simp only [if_true]
          ring
        · simp only [if_neg he, if_neg (Ne.symm he), zero_add]
          ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        if_true, Finset.mul_sum]
    simp only [hrow, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  have hPairSum (g h : CLTArm arms) (a b : Fin n → ℝ) :
      L (fun γ => (∑ i, Z i g γ * a i) * (∑ j, Z j h γ * b j)) =
        (D g h - O g h) * (∑ i, a i * b i) + O g h * (∑ i, a i) * (∑ j, b j) := by
    calc
      _ = L (fun γ => ∑ i, ∑ j, (a i * b j) * (Z i g γ * Z j h γ)) := by
        congr 1
        funext γ
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = ∑ i, ∑ j, (if i = j then D g h else O g h) * (a i * b j) := by
        simp_rw [hLsum, hLscale, hSecond]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := hMix _ _ _ _
  have hCount (g h : CLTArm arms) :
      (D g h - O g h) * (n : ℝ) + O g h * (n : ℝ) * (n : ℝ) =
        (size g : ℝ) * (size h : ℝ) := by
    have hh := hPairSum g h (fun _ => 1) (fun _ => 1)
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at hh
    rw [← hh]
    exact hSupport _ _ (fun γ hv => by rw [hZsum, hZsum, hv g, hv h])
  have hmR (g : CLTArm arms) : (size g : ℝ) ≠ 0 := by
    have hg := hsizePos g
    positivity
  have hnSub : (n : ℝ) - 1 ≠ 0 := by
    have hh : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hDelta (g h : CLTArm arms) : D g h - O g h =
      (D g h * (n : ℝ) * (n : ℝ) - (size g : ℝ) * (size h : ℝ)) /
        ((n : ℝ) * ((n : ℝ) - 1)) := by
    apply (eq_div_iff (mul_ne_zero hnR hnSub)).2
    linear_combination -(hCount g h)
  let F (g : CLTArm arms) (γ : A) : ℝ :=
    (size g : ℝ)⁻¹ * ∑ i, Z i g γ * x g i
  have hF (g : CLTArm arms) (ω : Ω) : H g ω = F g (alloc ω) := by
    change (∑ i ∈ assigned (alloc ω) g, x g i) / (size g : ℝ) = _
    rw [assigned, Finset.sum_filter, div_eq_inv_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : alloc ω i = g <;> simp [Z, hi]
  have hMean (g : CLTArm arms) : (∫ ω, H g ω ∂μ) = cltPopMean (x g) := by
    calc
      _ = L (F g) := by simpa only [hF] using hL (F g)
      _ = _ := by
        change L (fun γ => (size g : ℝ)⁻¹ * ∑ i, Z i g γ * x g i) = _
        rw [hLscale, hLsum]
        simp_rw [mul_comm (Z _ _ _) (x _ _), hLscale, hFirst]
        rw [← Finset.sum_mul]
        unfold cltPopMean
        field_simp [hmR g, hnR]
  let a (g : CLTArm arms) (i : Fin n) : ℝ := x g i - cltPopMean (x g)
  have ha (g : CLTArm arms) : (∑ i, a g i) = 0 := by
    simp only [a, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, cltPopMean]
    field_simp [hnR]
    simp
  have hCenter (g : CLTArm arms) (γ : A) (hv : V γ) :
      F g γ - cltPopMean (x g) = (size g : ℝ)⁻¹ * ∑ i, Z i g γ * a g i := by
    simp only [a, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hZsum, hv g, F]
    field_simp [hmR g]
  refine ⟨hMean, ?_⟩
  intro g h
  change (∫ ω, (H g ω - (∫ ω', H g ω' ∂μ)) * (H h ω - (∫ ω', H h ω' ∂μ)) ∂μ) = _
  rw [hMean g, hMean h]
  calc
    _ = L (fun γ => (F g γ - cltPopMean (x g)) * (F h γ - cltPopMean (x h))) := by
      simpa only [hF] using hL (fun γ => (F g γ - cltPopMean (x g)) * (F h γ - cltPopMean (x h)))
    _ = L (fun γ => ((size g : ℝ)⁻¹ * (size h : ℝ)⁻¹) *
          ((∑ i, Z i g γ * a g i) * (∑ j, Z j h γ * a h j))) := by
      apply Finset.sum_congr rfl
      intro γ _
      by_cases hv : V γ
      · simp only [hCenter _ γ hv]
        ring
      · simp [w, hv]
    _ = ((size g : ℝ)⁻¹ * (size h : ℝ)⁻¹) * ((D g h - O g h) * (∑ i, a g i * a h i)) := by
      rw [hLscale, hPairSum, ha, mul_zero, zero_mul, add_zero]
    _ = _ := by
      rw [hDelta]
      change _ = (if g = h then (∑ i, a g i * a g i) / ((n : ℝ) - 1) / (size g : ℝ) else 0) -
        (∑ i, a g i * a h i) / ((n : ℝ) - 1) / (n : ℝ)
      by_cases hg : g = h
      · subst h
        simp only [D, if_true]
        field_simp [hnR, hnSub, hmR g]
        <;> ring
      · simp only [D, if_neg hg, zero_mul, zero_sub]
        field_simp [hnR, hnSub, hmR g, hmR h]
        <;> ring
  /- @proof-region region.target-node.session.7cd3fe30a366408c end -/

end

end Statlib.Imported

