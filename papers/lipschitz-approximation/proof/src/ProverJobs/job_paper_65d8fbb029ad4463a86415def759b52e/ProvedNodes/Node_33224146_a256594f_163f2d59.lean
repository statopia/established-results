import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Vocabulary
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e

open scoped BigOperators
open Finset
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e.Statlib.Imported

open scoped BigOperators
open Finset
noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_33224146_a256594f : ∀ (q : ℕ) (k al : Fin q → ℕ) (h V : ℝ) (n : ℕ)
      (P G : (Fin q → Fin 2) → ℝ) (hV : V ≠ 0) (hh : h ≠ 0),
      h^n * ∑ eta : Fin q → Fin 2,
        ((-1:ℝ)^(∑ i, al i*k i) * ((2:ℝ)^q)⁻¹ * (h^n)⁻¹ *
          ((∑ nu : Fin q → Fin 2, (-1:ℝ)^(∑ i, (eta i:ℕ)*(k i+(nu i:ℕ))) * P nu) / V)) *
        (V * ((-1:ℝ)^(∑ i, (al i+(eta i:ℕ))*k i) *
          ∑ nu : Fin q → Fin 2, (-1:ℝ)^(∑ i, (eta i:ℕ)*(nu i:ℕ)) * G nu)) =
        ∑ nu : Fin q → Fin 2, G nu * P nu := by
  /- @proof-region region.target-node.session.2fe8eaf7075df47c begin -/
  intro q k al h V n P G hV hh
  classical
  let char (q : ℕ) (k : Fin q → ℕ) (eta nu : Fin q → Fin 2) : ℝ :=
    ∏ i : Fin q, (-1 : ℝ) ^ ((eta i : ℕ) * (k i + (nu i : ℕ)))

  have char_orthogonal : ∀ (q : ℕ) (k : Fin q → ℕ) (nu mu : Fin q → Fin 2),
      (∑ eta : Fin q → Fin 2, char q k eta nu * char q k eta mu) =
        if nu = mu then (2 : ℝ)^q else 0 := by
    intro q k nu mu
    classical
    have hbit : ∀ i : Fin q,
        (∑ e : Fin 2, (-1:ℝ)^((e:ℕ)*(k i + (nu i:ℕ))) *
          (-1:ℝ)^((e:ℕ)*(k i + (mu i:ℕ)))) = if nu i = mu i then 2 else 0 := by
      intro i
      have hs : (-1:ℝ)^(k i) * (-1:ℝ)^(k i) = 1 := by
        rw [← pow_add, show k i + k i = 2 * k i by omega, pow_mul]
        norm_num
      rw [Fin.sum_univ_two]
      generalize hnu : nu i = a
      generalize hmu : mu i = b
      fin_cases a <;> fin_cases b <;> norm_num [pow_add] <;> nlinarith [hs]
    calc (∑ eta : Fin q → Fin 2, char q k eta nu * char q k eta mu)
        = ∏ i : Fin q, ∑ e : Fin 2,
            (-1:ℝ)^((e:ℕ)*(k i + (nu i:ℕ))) * (-1:ℝ)^((e:ℕ)*(k i + (mu i:ℕ))) := by
            simpa only [char, ← Finset.prod_mul_distrib] using
              (Fintype.prod_sum (fun (i : Fin q) (e : Fin 2) =>
                (-1:ℝ)^((e:ℕ)*(k i + (nu i:ℕ))) * (-1:ℝ)^((e:ℕ)*(k i + (mu i:ℕ))))).symm
      _ = ∏ i : Fin q, if nu i = mu i then (2:ℝ) else 0 := Finset.prod_congr rfl (fun i _ => hbit i)
      _ = if nu = mu then (2:ℝ)^q else 0 := by
        by_cases he : nu = mu
        · subst mu
          simp
        · rw [if_neg he]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp he
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

  have walsh_pairing : ∀ (q : ℕ) (k : Fin q → ℕ) (F G : (Fin q → Fin 2) → ℝ),
      ((2:ℝ)^q)⁻¹ *
        (∑ eta : Fin q → Fin 2,
          (∑ nu : Fin q → Fin 2, char q k eta nu * F nu) *
          (∑ mu : Fin q → Fin 2, char q k eta mu * G mu)) =
        ∑ nu : Fin q → Fin 2, F nu * G nu := by
    intro q k F G
    classical
    have he : (∑ eta : Fin q → Fin 2,
          (∑ nu : Fin q → Fin 2, char q k eta nu * F nu) *
          (∑ mu : Fin q → Fin 2, char q k eta mu * G mu)) =
        ∑ nu : Fin q → Fin 2, ∑ mu : Fin q → Fin 2,
          F nu * G mu * (∑ eta : Fin q → Fin 2, char q k eta nu * char q k eta mu) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro nu _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro mu _
      apply Finset.sum_congr rfl
      intro eta _
      ring
    rw [he]
    have hs : (∑ nu : Fin q → Fin 2, ∑ mu : Fin q → Fin 2,
        F nu * G mu * (∑ eta : Fin q → Fin 2, char q k eta nu * char q k eta mu)) =
        (2:ℝ)^q * ∑ nu : Fin q → Fin 2, F nu * G nu := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro nu _
      simp_rw [char_orthogonal]
      rw [Finset.sum_eq_single nu]
      · simp
        ring
      · intro mu _ hm
        rw [if_neg (Ne.symm hm), mul_zero]
      · simp
    rw [hs, inv_mul_cancel_left₀ (by positivity : (2:ℝ)^q ≠ 0)]

  classical
  have hcoef : ∀ eta : Fin q → Fin 2,
      (-1:ℝ)^(∑ i, (al i+(eta i:ℕ))*k i) *
        (∑ nu : Fin q → Fin 2, (-1:ℝ)^(∑ i, (eta i:ℕ)*(nu i:ℕ)) * G nu) =
      (-1:ℝ)^(∑ i, al i*k i) *
        (∑ nu : Fin q → Fin 2, (-1:ℝ)^(∑ i, (eta i:ℕ)*(k i+(nu i:ℕ))) * G nu) := by
    intro eta
    have h1 : (∑ i, (al i+(eta i:ℕ))*k i) = (∑ i, al i*k i) + ∑ i, (eta i:ℕ)*k i := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [h1, pow_add]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro nu _
    have h2 : (∑ i, (eta i:ℕ)*(k i+(nu i:ℕ))) =
        (∑ i, (eta i:ℕ)*k i) + ∑ i, (eta i:ℕ)*(nu i:ℕ) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [h2, pow_add]
    ring
  simp_rw [hcoef]
  have hs : (-1:ℝ)^(∑ i, al i*k i) * (-1:ℝ)^(∑ i, al i*k i) = 1 := by
    rw [← pow_add, show (∑ i, al i*k i) + (∑ i, al i*k i) = 2*(∑ i, al i*k i) by omega, pow_mul]
    norm_num
  have hterm : ∀ eta : Fin q → Fin 2,
      h^n *
      (((-1:ℝ)^(∑ i, al i*k i) * ((2:ℝ)^q)⁻¹ * (h^n)⁻¹ *
        ((∑ nu : Fin q → Fin 2, (-1:ℝ)^(∑ i, (eta i:ℕ)*(k i+(nu i:ℕ))) * P nu) / V)) *
      (V * ((-1:ℝ)^(∑ i, al i*k i) *
        ∑ nu : Fin q → Fin 2, (-1:ℝ)^(∑ i, (eta i:ℕ)*(k i+(nu i:ℕ))) * G nu))) =
      ((2:ℝ)^q)⁻¹ *
        (∑ nu : Fin q → Fin 2, char q k eta nu * P nu) *
        (∑ nu : Fin q → Fin 2, char q k eta nu * G nu) := by
    intro eta
    simp only [char, Finset.prod_pow_eq_pow_sum]
    field_simp [hV, hh]
    have hs2 : ((-1:ℝ)^(∑ i, al i*k i))^2 = 1 := by nlinarith [hs]
    rw [hs2]
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [show (∑ eta : Fin q → Fin 2,
      ((2:ℝ)^q)⁻¹ * (∑ nu, char q k eta nu*P nu) * (∑ nu, char q k eta nu*G nu)) =
      ((2:ℝ)^q)⁻¹ * ∑ eta : Fin q → Fin 2,
       (∑ nu, char q k eta nu*P nu) * (∑ nu, char q k eta nu*G nu) by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro eta _; ring]
  rw [walsh_pairing]
  apply Finset.sum_congr rfl
  intro nu _
  ring
  /- @proof-region region.target-node.session.2fe8eaf7075df47c end -/

end Statlib.Imported
end

