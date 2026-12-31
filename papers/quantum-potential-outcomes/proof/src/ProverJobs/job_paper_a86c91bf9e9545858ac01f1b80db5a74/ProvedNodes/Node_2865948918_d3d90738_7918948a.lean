import Lean
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Vocabulary
import ProverJobs.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Base

namespace PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported.QuantumATE
open QuantumATE

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators ComplexOrder
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.QuantumATE then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.QuantumATE))
open _root_.PaperProofTasks.job_paper_a86c91bf9e9545858ac01f1b80db5a74.Statlib.Imported.QuantumATE

set_option autoImplicit false in
theorem conditional_arm_sample_variance_d3d90738 : ∀ {n d : ℕ} {S R A : Type*} [Fintype A]
    (O : R → Type*) [∀ r : R, Fintype (O r)] (arm : A ↪ S × R)
    (size : A → ℕ) (gamma : Allocation n size)
    (rho : Fin n → S → Density d) (M : ∀ r : R, POVM d (O r))
    (b : (a : A) → O (arm a).2 → ℝ)
    (P : FiniteLaw (Observed arm O gamma))
    (marginal_born : ∀ (i : Fin n) (y : O (arm (gamma.val i)).2),
      observedMarginal (arm := arm) (gamma := gamma) P i y =
        born rho M i (arm (gamma.val i)).1 (arm (gamma.val i)).2 y)
    (mass_product : ∀ z : Observed arm O gamma,
      P.mass z = ∏ i : Fin n, observedMarginal (arm := arm) (gamma := gamma) P i (z i))
    (g : A) (size_ge_two : 2 ≤ size g),
    let units : Finset (Fin n) := assignedUnits gamma.val g
    let k : ℝ := (size g : ℝ)
    let mu : Fin n → ℝ := fun i => weightedMean (arm := arm) rho M b i g
    let v : Fin n → ℝ := fun i => weightedVariance (arm := arm) rho M b i g
    let m : ℝ := (∑ i ∈ units, mu i) / k
    (∑ z : Observed arm O gamma, P.mass z * sampleVariance (arm := arm) b g gamma z) =
      (∑ i ∈ units, (mu i - m) ^ (2 : ℕ)) / (k - 1) + (∑ i ∈ units, v i) / k := by
  /- @proof-region region.target-node.session.c6dfc806af479cb2 begin -/
  classical
  intro n d S R A _ O _ arm size gamma rho M b P marginal_born mass_product g size_ge_two
  intro units k mu v m
  let T := Observed arm O gamma
  let p (i : Fin n) (y : O (arm (gamma.val i)).2) :=
    observedMarginal (arm := arm) (gamma := gamma) P i y
  let E (f : T → ℝ) : ℝ := ∑ z : T, P.mass z * f z
  have coord (i : Fin n) (f : O (arm (gamma.val i)).2 → ℝ) :
      (∑ y, p i y * f y) = E (fun z => f (z i)) := by
    unfold p observedMarginal E
    simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp <;> rfl
  have ptotal (i : Fin n) : (∑ y, p i y) = 1 := by
    calc
      (∑ y, p i y) = ∑ z : T, P.mass z := by simpa only [E, mul_one] using coord i (fun _ => 1)
      _ = 1 := P.total
  have prodmoment (f : (i : Fin n) → O (arm (gamma.val i)).2 → ℝ) :
      E (fun z => ∏ i, f i (z i)) = ∏ i, ∑ y, p i y * f i y := by
    unfold E
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [mass_product, Finset.prod_mul_distrib]
  have prodTwo (a : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j)
      (ha : ∀ l, l ≠ i → l ≠ j → a l = 1) :
      (∏ l, a l) = a i * a j := by
    rw [← Finset.prod_erase_mul Finset.univ a (Finset.mem_univ i)]
    have hj : j ∈ (Finset.univ : Finset (Fin n)).erase i := by simp [Ne.symm hij]
    rw [Finset.prod_eq_single j (fun l hl hlj => ha l (Finset.mem_erase.mp hl).1 hlj)
      (fun h => (h hj).elim), mul_comm]
  have cross (i j : Fin n) (hij : i ≠ j)
      (f : O (arm (gamma.val i)).2 → ℝ) (h : O (arm (gamma.val j)).2 → ℝ) :
      E (fun z => f (z i) * h (z j)) =
        E (fun z => f (z i)) * E (fun z => h (z j)) := by
    let F : (l : Fin n) → O (arm (gamma.val l)).2 → ℝ :=
      Function.update (Function.update (fun _ _ => 1) i f) j h
    have Fi : F i = f := by simp [F, Function.update_of_ne hij]
    have Fj : F j = h := by simp [F]
    have Fo (l) (hli : l ≠ i) (hlj : l ≠ j) : F l = fun _ => 1 := by
      simp [F, Function.update_of_ne hli, Function.update_of_ne hlj]
    have hpoint (z : T) : (∏ l, F l (z l)) = f (z i) * h (z j) := by
      rw [prodTwo (fun l => F l (z l)) i j hij (by
        intro l hli hlj
        change F l (z l) = 1
        rw [Fo l hli hlj])]
      simp only [Fi, Fj]
    calc
      _ = E (fun z => ∏ l, F l (z l)) := congrArg E (funext fun z => (hpoint z).symm)
      _ = ∏ l, ∑ y, p l y * F l y := prodmoment F
      _ = (∑ y, p i y * f y) * (∑ y, p j y * h y) := by
        rw [prodTwo (fun l => ∑ y, p l y * F l y) i j hij (by
          intro l hli hlj
          simpa only [Fo l hli hlj, mul_one] using ptotal l)]
        simp only [Fi, Fj]
      _ = _ := by rw [coord, coord]
  let Y (i : Fin n) (z : T) := b (gamma.val i) (z i)
  have assigned (i : Fin n) (hi : i ∈ units) : gamma.val i = g := by
    simpa [units, assignedUnits] using hi
  have hmean (i : Fin n) (hi : i ∈ units) :
      (∑ y, p i y * b (gamma.val i) y) = mu i := by
    simp only [p, marginal_born]
    change weightedMean rho M b i (gamma.val i) = mu i
    rw [assigned i hi]
  have hvar (i : Fin n) (hi : i ∈ units) :
      (∑ y, p i y * (b (gamma.val i) y - mu i) ^ 2) = v i := by
    have hnative : weightedMean rho M b i (gamma.val i) = mu i := by
      rw [assigned i hi]
    simp only [← hnative, p, marginal_born]
    change weightedVariance rho M b i (gamma.val i) = v i
    rw [assigned i hi]
  have EY (i : Fin n) (hi : i ∈ units) : E (Y i) = mu i :=
    (coord i (b (gamma.val i))).symm.trans (hmean i hi)
  have EYsq (i : Fin n) (hi : i ∈ units) :
      E (fun z => (Y i z) ^ 2) = (mu i) ^ 2 + v i := by
    have hv := hvar i hi
    have hExpand (y : O (arm (gamma.val i)).2) :
        p i y * (b (gamma.val i) y - mu i) ^ 2 =
          p i y * (b (gamma.val i) y) ^ 2 - (p i y * b (gamma.val i) y) * (2 * mu i) +
            p i y * (mu i) ^ 2 := by ring
    simp_rw [hExpand] at hv
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul _ (fun y => p i y * b (gamma.val i) y),
      ← Finset.sum_mul _ (p i), hmean i hi, ptotal i] at hv
    rw [← coord i (fun y => (b (gamma.val i) y) ^ 2)]
    linarith only [hv]
  have EYmul (i : Fin n) (hi : i ∈ units) (j : Fin n) (hj : j ∈ units) :
      E (fun z => Y i z * Y j z) = mu i * mu j + if j = i then v i else 0 := by
    by_cases hji : j = i
    · subst j
      simpa only [if_pos rfl, pow_two] using EYsq i hi
    · have h := cross i j (Ne.symm hji) (b (gamma.val i)) (b (gamma.val j))
      change E (fun z => Y i z * Y j z) = E (Y i) * E (Y j) at h
      simpa only [EY i hi, EY j hj, if_neg hji, add_zero] using h
  have Esum (s : Finset (Fin n)) (f : Fin n → T → ℝ) :
      E (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, E (f i) := by
    unfold E
    simp only [Finset.mul_sum]
    exact Finset.sum_comm
  have Esub (f h : T → ℝ) : E (fun z => f z - h z) = E f - E h := by
    simp only [E, mul_sub, Finset.sum_sub_distrib]
  have Ediv (f : T → ℝ) (c : ℝ) : E (fun z => f z / c) = E f / c := by
    simp only [E, div_eq_mul_inv]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    exact (mul_assoc _ _ _).symm
  have sqsum (x : Fin n → ℝ) :
      (∑ i ∈ units, x i) ^ 2 = ∑ i ∈ units, ∑ j ∈ units, x i * x j := by
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have Esquares : E (fun z => ∑ i ∈ units, (Y i z) ^ 2) =
      (∑ i ∈ units, (mu i) ^ 2) + ∑ i ∈ units, v i := by
    rw [Esum units (fun i z => (Y i z) ^ 2), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl EYsq
  have Esumsq : E (fun z => (∑ i ∈ units, Y i z) ^ 2) =
      (∑ i ∈ units, mu i) ^ 2 + ∑ i ∈ units, v i := by
    rw [show (fun z : T => (∑ i ∈ units, Y i z) ^ 2) =
      (fun z => ∑ i ∈ units, ∑ j ∈ units, Y i z * Y j z) from funext fun z => sqsum (fun i => Y i z)]
    rw [Esum units (fun i z => ∑ j ∈ units, Y i z * Y j z), sqsum mu,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Esum units (fun j z => Y i z * Y j z)]
    calc
      _ = ∑ j ∈ units, (mu i * mu j + if j = i then v i else 0) :=
        Finset.sum_congr rfl (EYmul i hi)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp only [hi, if_true]
  have hcard : (units.card : ℝ) = k := congrArg (fun a : ℕ => (a : ℝ)) (gamma.property g)
  have hk : (2 : ℝ) ≤ k := by
    change (2 : ℝ) ≤ (size g : ℝ)
    exact_mod_cast size_ge_two
  have hk0 : k ≠ 0 := by linarith
  have hk1 : k - 1 ≠ 0 := by linarith
  have center (x : Fin n → ℝ) :
      (∑ i ∈ units, (x i - (∑ j ∈ units, x j) / k) ^ 2) =
        (∑ i ∈ units, (x i) ^ 2) - (∑ i ∈ units, x i) ^ 2 / k := by
    let c := (∑ j ∈ units, x j) / k
    change (∑ i ∈ units, (x i - c) ^ 2) = _
    calc
      _ = ∑ i ∈ units, ((x i) ^ 2 - x i * (2 * c) + c ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          Finset.sum_const, nsmul_eq_mul, hcard]
        dsimp only [c]
        field_simp [hk0]
        <;> ring
  have hsample (z : T) : sampleVariance b g gamma z =
      ((∑ i ∈ units, (Y i z) ^ 2) - (∑ i ∈ units, Y i z) ^ 2 / k) / (k - 1) := by
    change (∑ i ∈ units, (Y i z - (∑ j ∈ units, Y j z) / k) ^ 2) / (k - 1) = _
    rw [center (fun i => Y i z)]
  change E (sampleVariance b g gamma) = _
  rw [show sampleVariance b g gamma = (fun z : T =>
    ((∑ i ∈ units, (Y i z) ^ 2) - (∑ i ∈ units, Y i z) ^ 2 / k) / (k - 1)) from funext hsample]
  rw [Ediv, Esub, Ediv, Esquares, Esumsq]
  rw [show (∑ i ∈ units, (mu i - m) ^ 2) =
    (∑ i ∈ units, (mu i) ^ 2) - (∑ i ∈ units, mu i) ^ 2 / k from center mu]
  field_simp [hk0, hk1]
  <;> ring
  /- @proof-region region.target-node.session.c6dfc806af479cb2 end -/

end
end Statlib.Imported

