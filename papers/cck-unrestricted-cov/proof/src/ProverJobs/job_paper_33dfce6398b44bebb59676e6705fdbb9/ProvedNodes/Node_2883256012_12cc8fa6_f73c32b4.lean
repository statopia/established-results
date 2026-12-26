import Lean
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Vocabulary
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Base

namespace PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

set_option autoImplicit false in
theorem sign_max_moment_12cc8fa6 : ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (B : Fin m → Fin n → ℝ)
    (hNorm : ∀ alpha : Fin m, (∑ i : Fin n, (B alpha i) ^ 2) ≤ 1),
    let s : (Fin n → Bool) → Fin n → ℝ :=
      fun x i => 2 * (if x i then (1 : ℝ) else 0) - 1
    let L : Fin m → (Fin n → Bool) → ℝ :=
      fun alpha x => ∑ i : Fin n, B alpha i * s x i
    let Z : (Fin n → Bool) → ℝ :=
      fun x => max 0 (⨆ alpha : Fin m, L alpha x)
    (∑ x : Fin n → Bool, Z x) / (Fintype.card (Fin n → Bool) : ℝ) ≤
      Real.sqrt (2 * Real.log ((m : ℝ) + 1)) := by
  /- @proof-region region.target-node.session.b9401fd536738441 begin -/
  classical
  intro n m hn hm B hNorm s L Z
  let N : ℝ := Fintype.card (Fin n → Bool)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Fin n → Bool))
  let t := Real.sqrt (2 * Real.log ((m : ℝ) + 1))
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlog : 0 < Real.log ((m : ℝ) + 1) := by
    apply Real.log_pos
    linarith
  have ht : 0 < t := by dsimp [t]; positivity
  have ht2 : t ^ 2 = 2 * Real.log ((m : ℝ) + 1) := by
    dsimp [t]
    exact Real.sq_sqrt (by positivity)
  have hscalar (u : ℝ) : (Real.exp u + Real.exp (-u)) / 2 ≤ Real.exp (u ^ 2 / 2) := by
    rw [← Real.cosh_eq]
    exact Real.cosh_le_exp_half_sq u
  have hbranch (a : Fin m) :
      (∑ x : Fin n → Bool, Real.exp (t * L a x)) / N ≤ Real.exp (t ^ 2 / 2) := by
    let g (i : Fin n) (b : Bool) := Real.exp (t * (B a i * (2 * (if b then 1 else 0) - 1)))
    have hfactor (x : Fin n → Bool) : Real.exp (t * L a x) = ∏ i, g i (x i) := by
      change Real.exp (t * ∑ i, B a i * s x i) = _
      rw [Finset.mul_sum, Real.exp_sum]
    have hprod := Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset Bool) g
    rw [Fintype.piFinset_univ] at hprod
    have hsize : N = ∏ _i : Fin n, (2 : ℝ) := by
      simp [N, Finset.prod_const]
    simp_rw [hfactor]
    rw [hprod, hsize, ← Finset.prod_div_distrib]
    calc
      (∏ i : Fin n, (∑ b : Bool, g i b) / 2) ≤
          ∏ i : Fin n, Real.exp ((t * B a i) ^ 2 / 2) := by
        apply Finset.prod_le_prod
        · intro i hi
          exact div_nonneg (Finset.sum_nonneg fun b hb => (Real.exp_pos _).le) (by norm_num)
        · intro i hi
          rw [Fintype.sum_bool]
          have htrue : g i true = Real.exp (t * B a i) := by dsimp [g]; congr 1; ring
          have hfalse : g i false = Real.exp (-(t * B a i)) := by dsimp [g]; congr 1; ring
          rw [htrue, hfalse]
          exact hscalar (t * B a i)
      _ = Real.exp ((t ^ 2 / 2) * ∑ i, B a i ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ ≤ Real.exp (t ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left (hNorm a) (by positivity)
          _ = _ := mul_one _
  have hw : (∑ _ : Fin n → Bool, (1 : ℝ) / N) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    change N * (1 / N) = 1
    field_simp
  have hj := convexOn_exp.map_sum_le (t := Finset.univ) (w := fun _ : Fin n → Bool => 1 / N)
    (p := fun x => t * Z x) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
  change Real.exp (∑ x : Fin n → Bool, (1 / N) * (t * Z x)) ≤
    ∑ x : Fin n → Bool, (1 / N) * Real.exp (t * Z x) at hj
  have hJ : Real.exp (t * ((∑ x : Fin n → Bool, Z x) / N)) ≤
      (∑ x : Fin n → Bool, Real.exp (t * Z x)) / N := by
    convert hj using 1
    · congr 1
      rw [div_eq_mul_inv, mul_comm (∑ x : Fin n → Bool, Z x), ← mul_assoc, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    · rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
      simp only [one_div]
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hpoint (x : Fin n → Bool) :
      Real.exp (t * Z x) ≤ 1 + ∑ a : Fin m, Real.exp (t * L a x) := by
    let S := ∑ a : Fin m, Real.exp (t * L a x)
    have hS : 0 ≤ S := Finset.sum_nonneg fun a ha => (Real.exp_pos _).le
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image Finset.univ (fun a => L a x)
      ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    have hsup : (⨆ a' : Fin m, L a' x) ≤ L a x := ciSup_le fun a' => hmax a' (Finset.mem_univ a')
    change Real.exp (t * max 0 (⨆ a' : Fin m, L a' x)) ≤ 1 + S
    rcases le_total (⨆ a' : Fin m, L a' x) 0 with h | h
    · rw [max_eq_left h, mul_zero, Real.exp_zero]
      linarith
    · rw [max_eq_right h]
      calc
        _ ≤ Real.exp (t * L a x) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsup ht.le)
        _ ≤ S := Finset.single_le_sum (f := fun i => Real.exp (t * L i x))
          (fun i hi => (Real.exp_pos _).le) ha
        _ ≤ 1 + S := by linarith
  have hall : (∑ x : Fin n → Bool, Real.exp (t * Z x)) / N ≤
      ((m : ℝ) + 1) * Real.exp (t ^ 2 / 2) := by
    calc
      _ ≤ (∑ x : Fin n → Bool, (1 + ∑ a : Fin m, Real.exp (t * L a x))) / N :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hx => hpoint x) hN.le
      _ = 1 + ∑ a : Fin m, (∑ x : Fin n → Bool, Real.exp (t * L a x)) / N := by
        rw [Finset.sum_add_distrib, add_div, Finset.sum_comm]
        rw [Finset.sum_div, hw, Finset.sum_div]
      _ ≤ 1 + ∑ _a : Fin m, Real.exp (t ^ 2 / 2) :=
        add_le_add_right (Finset.sum_le_sum fun a ha => hbranch a) 1
      _ ≤ ((m : ℝ) + 1) * Real.exp (t ^ 2 / 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, add_mul]
        have he : 1 ≤ Real.exp (t ^ 2 / 2) := Real.one_le_exp (by positivity)
        linarith
  have hopt : Real.exp (t * t) = ((m : ℝ) + 1) * Real.exp (t ^ 2 / 2) := by
    have hh : t * t = Real.log ((m : ℝ) + 1) + t ^ 2 / 2 := by nlinarith [ht2]
    rw [hh, Real.exp_add, Real.exp_log (by positivity : 0 < (m : ℝ) + 1)]
  change (∑ x : Fin n → Bool, Z x) / N ≤ t
  apply le_of_mul_le_mul_left _ ht
  apply Real.exp_le_exp.mp
  rw [hopt]
  exact hJ.trans hall
  /- @proof-region region.target-node.session.b9401fd536738441 end -/

end Statlib.Imported

