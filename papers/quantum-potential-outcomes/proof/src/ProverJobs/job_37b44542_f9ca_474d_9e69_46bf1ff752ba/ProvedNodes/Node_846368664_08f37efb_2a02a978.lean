import Lean
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Vocabulary
import ProverJobs.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Base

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
theorem ate_randomization_arm_moments_08f37efb : ∀ {S R Omega : Type*} [DecidableEq S] [DecidableEq R] [MeasurableSpace Omega]
    {arms : Finset (S × R)} {Y : R → Type*} {n : ℕ}
    (E : ATETrial arms Y n Omega) (hn : 2 ≤ n)
    (m : ATEArm arms → ℕ) (hmPos : ∀ g : ATEArm arms, 0 < m g)
    (hmSum : (∑ g : ATEArm arms, m g) = n)
    (hcomplete : E.completeRandomization m)
    (x : ATEArm arms → Fin n → ℝ),
    let P := E.law.toMeasure
    let a := fun g : ATEArm arms => atePopMean (x g)
    let L := fun (g : ATEArm arms) (w : Omega) =>
      (∑ i ∈ assigned (E.alloc w) g, x g i) / (m g : ℝ)
    (∀ g : ATEArm arms, (∫ w, L g w ∂P) = a g) ∧
      (∀ g h : ATEArm arms,
        (∫ w, (L g w - a g) * (L h w - a h) ∂P) =
          (((if g = h then (1 : ℝ) else 0) / (m g : ℝ)) - 1 / (n : ℝ)) *
            atePopCov (x g) (x h)) := by
  /- @proof-region region.target-node.session.0a320607a0e7837b begin -/
  classical
  intro S R Ω _ _ _ arms Y n E hn m hmPos hmSum hcomplete x
  dsimp only
  let P := E.law.toMeasure
  let A := Fin n → ATEArm arms
  letI : MeasurableSpace A := ⊤
  have hAlloc : Measurable (E.alloc : Ω → A) := by
    let f : (Fin n → Σ g : ATEArm arms, Y g.val.2) → A :=
      fun v i => (v i).1
    have hf : @Measurable _ A ⊤ _ f := by
      intro s hs
      trivial
    exact hf.comp E.measurableRecord
  let valid : A → Prop := fun γ => ∀ g, (assigned γ g).card = m g
  let p : A → ℝ := fun γ => P.real (E.allocEvent γ)
  have hp (γ : A) : p γ = if valid γ then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0 :=
    hcomplete γ
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm0 (g : ATEArm arms) : (m g : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (hmPos g))
  let Q := Measure.map (E.alloc : Ω → A) P
  let ex : (A → ℝ) → ℝ := fun f => ∑ γ, p γ * f γ
  have hIntegral (f : A → ℝ) : (∫ w, f (E.alloc w) ∂P) = ex f := by
    letI : MeasurableSingletonClass A := ⟨fun _ => by trivial⟩
    letI : IsFiniteMeasure Q := Measure.isFiniteMeasure_map P E.alloc
    have hf : Integrable f Q := Integrable.of_finite
    calc
      (∫ w, f (E.alloc w) ∂P) = ∫ γ, f γ ∂Q :=
        (integral_map hAlloc.aemeasurable hf.aestronglyMeasurable).symm
      _ = ex f := by
        rw [integral_fintype f hf]
        apply Finset.sum_congr rfl
        intro γ _
        change Q.real {γ} • f γ = p γ * f γ
        rw [Measure.real_def, Measure.map_apply hAlloc (by trivial : MeasurableSet {γ})]
        rfl
  have hexOne : ex (fun _ => 1) = 1 := by
    rw [← hIntegral]
    simp [P]
  have hexCongr (f k : A → ℝ) (H : ∀ γ, valid γ → f γ = k γ) : ex f = ex k := by
    apply Finset.sum_congr rfl
    intro γ _
    by_cases hγ : valid γ
    · rw [H γ hγ]
    · simp [hp, hγ]
  have hexConst (c : ℝ) : ex (fun _ => c) = c := by
    change ∑ γ, p γ * c = c
    rw [← Finset.sum_mul]
    have h : (∑ γ, p γ) = 1 := by simpa [ex] using hexOne
    rw [h, one_mul]
  have hexMul (c : ℝ) (f : A → ℝ) : ex (fun γ => c * f γ) = c * ex f := by
    simp only [ex, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro γ _
    ring
  have hexSum {ι : Type} (s : Finset ι) (f : ι → A → ℝ) :
      ex (fun γ => ∑ i ∈ s, f i γ) = ∑ i ∈ s, ex (f i) := by
    simp only [ex, Finset.mul_sum]
    rw [Finset.sum_comm]
  let Z (g : ATEArm arms) (i : Fin n) (γ : A) : ℝ := if γ i = g then 1 else 0
  have hZS (g : ATEArm arms) (u : Fin n → ℝ) (γ : A) :
      (∑ i, Z g i γ * u i) = ∑ i ∈ assigned γ g, u i := by
    rw [assigned, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : γ i = g <;> simp [Z, h]
  have hZcount (g : ATEArm arms) (γ : A) (hγ : valid γ) :
      (∑ i, Z g i γ) = (m g : ℝ) := by
    simpa [hγ g] using hZS g (fun _ => 1) γ
  have hexPerm (σ : Equiv.Perm (Fin n)) (f : A → ℝ) :
      ex (fun γ => f (γ ∘ σ)) = ex f := by
    let τ : A ≃ A := Equiv.arrowCongr σ.symm (Equiv.refl _)
    have hτ (γ : A) : τ γ = γ ∘ σ := by simp [τ, Equiv.arrowCongr]; rfl
    have hpτ (γ : A) : p (τ γ) = p γ := by
      have hcards (g : ATEArm arms) : (assigned (τ γ) g).card = (assigned γ g).card := by
        have hsum (δ : A) : (∑ i, Z g i δ) = ((assigned δ g).card : ℝ) := by
          simpa using hZS g (fun _ => 1) δ
        exact_mod_cast (show ((assigned (τ γ) g).card : ℝ) = ((assigned γ g).card : ℝ) by
          rw [← hsum, ← hsum, hτ]
          exact Equiv.sum_comp σ (Z g · γ))
      have hv : valid (τ γ) ↔ valid γ := by simp only [valid, hcards]
      rw [hp, hp, if_congr hv rfl rfl]
    calc
      ex (fun γ => f (γ ∘ σ)) = ∑ γ, p (τ γ) * f (τ γ) := by
        apply Finset.sum_congr rfl
        intro γ _
        rw [hpτ, hτ]
      _ = ex f := τ.sum_comp (fun γ => p γ * f γ)
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by
    intro h
    have H := congrArg Fin.val h
    change 0 = 1 at H
    omega
  have hFirst (g : ATEArm arms) (i : Fin n) : ex (Z g i) = (m g : ℝ) / n := by
    have hc (j : Fin n) : ex (Z g j) = ex (Z g i) := by
      simpa only [Z, Function.comp_apply, Equiv.swap_apply_left] using
        hexPerm (Equiv.swap i j) (Z g i)
    have H : (n : ℝ) * ex (Z g i) = (m g : ℝ) := calc
      _ = ∑ j : Fin n, ex (Z g j) := by simp [hc]
      _ = ex (fun γ => ∑ j, Z g j γ) := (hexSum Finset.univ (Z g)).symm
      _ = ex (fun _ => (m g : ℝ)) := hexCongr _ _ (hZcount g)
      _ = _ := hexConst _
    apply (eq_div_iff hn0).2
    linarith
  let d (g h : ATEArm arms) : ℝ := if g = h then 1 else 0
  have hDiag (g h : ATEArm arms) (i : Fin n) (γ : A) :
      Z g i γ * Z h i γ = d g h * Z g i γ := by
    by_cases hh : g = h
    · subst h
      by_cases hg : γ i = g <;> simp [Z, d, hg]
    · by_cases hg : γ i = g
      · simp [Z, d, hh, hg]
      · simp [Z, hg]
  have hErase (i : Fin n) (f : Fin n → ℝ) :
      (∑ j ∈ Finset.univ.erase i, f j) = (∑ j, f j) - f i := by
    have H := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
    linarith only [H]
  have hCard (i : Fin n) : ((Finset.univ.erase i).card : ℝ) = (n : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (show (↑(n - 1) : ℝ) = (n : ℝ) - 1 by push_cast [show 1 ≤ n by omega]; rfl)
  have hPairConst (g h : ATEArm arms) (i j : Fin n) (hij : i ≠ j) :
      ex (fun γ => Z g i γ * Z h j γ) = ex (fun γ => Z g i₀ γ * Z h i₁ γ) := by
    let σ₁ := Equiv.swap i₀ i
    have hs₁ : σ₁ i₀ = i := Equiv.swap_apply_left _ _
    have hne : i ≠ σ₁ i₁ := by
      intro he
      exact hi₀₁ (σ₁.injective (hs₁.trans he))
    let σ₂ := Equiv.swap (σ₁ i₁) j
    let σ : Equiv.Perm (Fin n) := σ₁.trans σ₂
    have hsi : σ i₀ = i := by
      change σ₂ (σ₁ i₀) = i
      rw [hs₁]
      exact Equiv.swap_apply_of_ne_of_ne hne hij
    have hsj : σ i₁ = j := Equiv.swap_apply_left _ _
    simpa only [Z, Function.comp_apply, hsi, hsj] using
      hexPerm σ (fun γ => Z g i₀ γ * Z h i₁ γ)
  have hSecond (g h : ATEArm arms) (i j : Fin n) (hij : i ≠ j) :
      ex (fun γ => Z g i γ * Z h j γ) = ((m h : ℝ) - d g h) * ((m g : ℝ) / n) / ((n : ℝ) - 1) := by
    let b := ex (fun γ => Z g i γ * Z h j γ)
    have hb (k : Fin n) (hk : k ∈ Finset.univ.erase i) :
        ex (fun γ => Z g i γ * Z h k γ) = b :=
      (hPairConst g h i k (Finset.mem_erase.mp hk).1.symm).trans (hPairConst g h i j hij).symm
    have H : ((n : ℝ) - 1) * b = ((m h : ℝ) - d g h) * ((m g : ℝ) / n) := calc
      _ = ∑ k ∈ Finset.univ.erase i, ex (fun γ => Z g i γ * Z h k γ) := by
        rw [Finset.sum_congr rfl hb]
        rw [Finset.sum_const, nsmul_eq_mul, hCard]
      _ = ex (fun γ => ∑ k ∈ Finset.univ.erase i, Z g i γ * Z h k γ) :=
        (hexSum _ _).symm
      _ = ex (fun γ => ((m h : ℝ) - d g h) * Z g i γ) := by
        apply hexCongr
        intro γ hγ
        rw [← Finset.mul_sum, hErase, hZcount h γ hγ, mul_sub, hDiag]
        ring
      _ = _ := by rw [hexMul, hFirst]
    apply (eq_div_iff hn1).2
    linarith only [H]
  let a (g : ATEArm arms) := atePopMean (x g)
  let u (g : ATEArm arms) (i : Fin n) := x g i - a g
  let l (g : ATEArm arms) (γ : A) := (∑ i ∈ assigned γ g, x g i) / (m g : ℝ)
  have hCentered (g : ATEArm arms) : ∑ i, u g i = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, a, atePopMean]
    field_simp
    <;> ring
  have hLCentered (g : ATEArm arms) (γ : A) (hγ : valid γ) :
      l g γ - a g = (m g : ℝ)⁻¹ * ∑ i, Z g i γ * u g i := by
    rw [hZS]
    simp only [l, u, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hγ g]
    field_simp [hm0 g]
    <;> ring
  constructor
  · intro g
    change (∫ w, l g (E.alloc w) ∂P) = a g
    rw [hIntegral]
    calc
      ex (l g) = ex (fun γ => ∑ i, (Z g i γ) * (x g i / (m g : ℝ))) := by
        apply hexCongr
        intro γ _
        simp only [l]
        rw [← hZS]
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, (x g i / (m g : ℝ)) * ((m g : ℝ) / n) := by
        simp_rw [mul_comm (Z g _ _), hexSum, hexMul, hFirst]
      _ = a g := by
        simp only [a, atePopMean, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hm0 g, hn0]
  · intro g h
    change (∫ w, (l g (E.alloc w) - a g) * (l h (E.alloc w) - a h) ∂P) =
      (d g h / (m g : ℝ) - 1 / (n : ℝ)) * atePopCov (x g) (x h)
    rw [hIntegral (fun γ => (l g γ - a g) * (l h γ - a h))]
    let c₀ := d g h * ((m g : ℝ) / n)
    let c₁ := ((m h : ℝ) - d g h) * ((m g : ℝ) / n) / ((n : ℝ) - 1)
    let k := (m g : ℝ)⁻¹ * (m h : ℝ)⁻¹
    let F (i j : Fin n) (γ : A) := (u g i * u h j) * (Z g i γ * Z h j γ)
    have hRow (i : Fin n) : (∑ j, ex (F i j)) = (c₀ - c₁) * (u g i * u h i) := by
      have hD : ex (F i i) = (u g i * u h i) * c₀ := by
        change ex (fun γ => (u g i * u h i) * (Z g i γ * Z h i γ)) = _
        simp_rw [hexMul, hDiag, hexMul, hFirst]
        rfl
      have hO (j : Fin n) (hj : j ∈ Finset.univ.erase i) :
          ex (F i j) = (u g i * u h j) * c₁ := by
        change ex (fun γ => (u g i * u h j) * (Z g i γ * Z h j γ)) = _
        rw [hexMul, hSecond g h i j (Finset.mem_erase.mp hj).1.symm]
      calc
        _ = (∑ j ∈ Finset.univ.erase i, ex (F i j)) + ex (F i i) :=
          (Finset.sum_erase_add Finset.univ (fun j => ex (F i j)) (Finset.mem_univ i)).symm
        _ = (u g i * (-(u h i))) * c₁ + (u g i * u h i) * c₀ := by
          rw [Finset.sum_congr rfl hO, hD, ← Finset.sum_mul, ← Finset.mul_sum, hErase, hCentered]
          ring
        _ = _ := by ring
    have hCoef : k * (c₀ - c₁) = (d g h / (m g : ℝ) - 1 / (n : ℝ)) / ((n : ℝ) - 1) := by
      by_cases he : g = h
      · subst h
        simp only [k, c₀, c₁, d, if_pos rfl]
        field_simp [hm0 g, hn0, hn1]
        <;> ring
      · simp only [k, c₀, c₁, d, if_neg he]
        field_simp [hm0 g, hm0 h, hn0, hn1]
        <;> ring
    calc
      _ = ex (fun γ => k * ∑ i, ∑ j, F i j γ) := by
        apply hexCongr
        intro γ hγ
        rw [hLCentered g γ hγ, hLCentered h γ hγ]
        calc
          _ = k * ((∑ i, Z g i γ * u g i) * ∑ j, Z h j γ * u h j) := by unfold k; ring
          _ = _ := by
            congr 1
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            unfold F
            ring
      _ = k * ∑ i, ∑ j, ex (F i j) := by simp_rw [hexMul, hexSum]
      _ = (k * (c₀ - c₁)) * ∑ i, u g i * u h i := by
        simp_rw [hRow, ← Finset.mul_sum]
        ring
      _ = _ := by
        rw [hCoef]
        change ((d g h / (m g : ℝ) - 1 / (n : ℝ)) / ((n : ℝ) - 1)) *
          (∑ i, u g i * u h i) =
          (d g h / (m g : ℝ) - 1 / (n : ℝ)) * ((∑ i, u g i * u h i) / ((n : ℝ) - 1))
        ring
  /- @proof-region region.target-node.session.0a320607a0e7837b end -/

end

end Statlib.Imported

