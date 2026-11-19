import Lean
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Vocabulary
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Base
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_3261842270_42a9c3aa_7755f3aa
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ProvedNodes.Node_3609951342_599ace65_0d89f124
import ProverJobs.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.ExternalNodes.Node_cc4e1aa7f2124cc4b7de

namespace PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Net then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Net))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.Net
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNNRep))
open _root_.PaperProofTasks.job_paper_9f402fdfb62b4a96b06ca2cc3eb488cc.Statlib.Imported.SSNNRep

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_2783067670_1a5aea03 : ∀ (D : ℕ) (hD : 1 ≤ D),
    ∃ Θ : Net D, ∃ (hout : Θ.dim (D + 1) = 1),
      Θ.dim 0 = 1 ∧
      (∀ l, l ≤ D + 1 → Θ.dim l ≤ 3) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Θ.eval (fun _ : Fin (Θ.dim 0) => t) (Fin.cast hout.symm (0 : Fin 1))
          = PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicSquareInterp
              D t) ∧
      rho Θ ≤ Real.sqrt (2 * Real.exp 1) := by
  /- @proof-region region.target-node.session.4d8e5f14f2e7f35c begin -/
  intro D hD
  have hdim0 :
      (fun l : ℕ => if l = 0 then 1 else if l = D + 1 then 1 else 3) 0 = 1 := by
    simp
  have hdimTop :
      (fun l : ℕ => if l = 0 then 1 else if l = D + 1 then 1 else 3) (D + 1) = 1 := by
    show (if D + 1 = 0 then 1 else if D + 1 = D + 1 then 1 else 3) = 1
    rw [if_neg (by omega), if_pos rfl]
  have hdimle : ∀ l, l ≤ D + 1 →
      (fun l : ℕ => if l = 0 then 1 else if l = D + 1 then 1 else 3) l ≤ 3 := by
    intro l _
    show (if l = 0 then 1 else if l = D + 1 then 1 else 3) ≤ 3
    split_ifs <;> omega
  let dimfun : ℕ → ℕ := fun l => if l = 0 then 1 else if l = D + 1 then 1 else 3
  let a : ℕ → ℝ := fun l => (1 / 2 : ℝ) ^ l
  let Wt : (l : ℕ) → Matrix (Fin (dimfun (l + 1))) (Fin (dimfun l)) ℝ := fun l =>
    Matrix.of (fun (i : Fin (dimfun (l + 1))) (j : Fin (dimfun l)) =>
      if l = 0 then (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 1)
      else if l = D then (if j.val = 0 then a D else if j.val = 1 then a D else 1)
      else (if i.val = 0 then (if j.val = 0 then -1 else if j.val = 1 then -1 else 0)
            else if i.val = 1 then (if j.val = 0 then 1 else if j.val = 1 then 1 else 0)
            else (if j.val = 0 then a l else if j.val = 1 then a l else 1)))
  let bt : (l : ℕ) → Fin (dimfun (l + 1)) → ℝ := fun l =>
    fun (i : Fin (dimfun (l + 1))) =>
      if l = 0 then (if i.val = 0 then -(1 / 2 : ℝ) else if i.val = 1 then 1 / 2 else 0)
      else if l = D then - (a D) ^ 2
      else (if i.val = 0 then a l / 2 else if i.val = 1 then -(a l / 2) else - (a l) ^ 2)
  let Theta : Net D := ⟨dimfun, Wt, bt⟩
  let u : ℕ → ℝ → ℝ := fun j t =>
    t ^ 2 + (a j) ^ 2 * Int.fract (t / a j) * (1 - Int.fract (t / a j))
  refine ⟨Theta, hdimTop, ?_⟩
  refine ⟨hdim0, hdimle, ?_, statopia_math_node_3261842270_42a9c3aa D hD⟩
  intro t ht
  have hDpos : (0 : ℕ) < D := by omega
  have hval := PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.paper_fa835b70b2ff4a0ea67643c5379a4f0c D hDpos t ht.1 ht.2
  have hφ_nonneg : ∀ x : ℝ, 0 ≤ Int.fract x * (1 - Int.fract x) := by
    intro x
    apply mul_nonneg (Int.fract_nonneg x)
    linarith [Int.fract_lt_one x]
  have hφ_le : ∀ x : ℝ, Int.fract x * (1 - Int.fract x) ≤ 1 / 4 := by
    intro x
    have h := sq_nonneg (Int.fract x - 1 / 2)
    nlinarith [h]
  have hapos : (0 : ℝ) < a D := by
    change (0 : ℝ) < (1 / 2 : ℝ) ^ D
    positivity
  rw [show PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicSquareInterp D t
        = u D t by
      have hδa :
          PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh D = a D := by
        change PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh D
          = (1 / 2 : ℝ) ^ D
        unfold PaperProofTasks.job_paper_fa835b70b2ff4a0ea67643c5379a4f0c.Statlib.Imported.dyadicMesh
        rw [← inv_pow]
        rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num]
      rw [hδa] at hval
      have huu : u D t
          = t ^ 2 + (a D) ^ 2 * Int.fract (t / a D) * (1 - Int.fract (t / a D)) := rfl
      rw [huu]
      linarith [hval]]
  have hfrac_two : ∀ z : ℝ, Int.fract (2 * z) = Int.fract (2 * Int.fract z) := by
    intro z
    rw [Int.fract_eq_fract]
    refine ⟨2 * ⌊z⌋, ?_⟩
    have h₁ : (⌊z⌋ : ℝ) + Int.fract z = z := Int.floor_add_fract z
    push_cast
    linarith
  have hfrac_two_lt : ∀ u : ℝ, 0 ≤ u → u < 1 → u < 1 / 2 → Int.fract (2 * u) = 2 * u := by
    intro u h0 h1 h2
    rw [Int.fract_eq_self]
    constructor <;> linarith
  have hfrac_two_ge : ∀ u : ℝ, 0 ≤ u → u < 1 → 1 / 2 ≤ u → Int.fract (2 * u) = 2 * u - 1 := by
    intro u h0 h1 h2
    have hcast : (2 * u : ℝ) = (2 * u - 1) + ((1 : ℤ) : ℝ) := by push_cast; ring
    have e1 : Int.fract (2 * u) = Int.fract (2 * u - 1) := by
      conv_lhs => rw [hcast]
      rw [Int.fract_add_intCast]
    rw [e1, Int.fract_eq_self]
    constructor <;> linarith
  have hφ_incr : ∀ z : ℝ,
      Int.fract z * (1 - Int.fract z) - (1/4) * (Int.fract (2 * z) * (1 - Int.fract (2 * z)))
        = (1/2) * (1/2 - |Int.fract z - 1/2|) := by
    intro z
    have hf0 : 0 ≤ Int.fract z := Int.fract_nonneg z
    have hf1 : Int.fract z < 1 := Int.fract_lt_one z
    have h2 : Int.fract (2 * z) = Int.fract (2 * Int.fract z) := hfrac_two z
    rcases lt_or_ge (Int.fract z) (1 / 2) with hlt | hge
    · have hff : Int.fract (2 * Int.fract z) = 2 * Int.fract z := hfrac_two_lt _ hf0 hf1 hlt
      rw [h2, hff, abs_of_neg (show Int.fract z - 1 / 2 < 0 by linarith)]
      ring
    · have hff : Int.fract (2 * Int.fract z) = 2 * Int.fract z - 1 := hfrac_two_ge _ hf0 hf1 hge
      rw [h2, hff, abs_of_nonneg (show 0 ≤ Int.fract z - 1 / 2 by linarith)]
      ring
  have hτ_double : ∀ z : ℝ,
      (1/2 - |Int.fract (2 * z) - 1/2|)
        = 1/2 - |2 * (1/2 - |Int.fract z - 1/2|) - 1/2| := by
    intro z
    have hf0 : 0 ≤ Int.fract z := Int.fract_nonneg z
    have hf1 : Int.fract z < 1 := Int.fract_lt_one z
    have h2 : Int.fract (2 * z) = Int.fract (2 * Int.fract z) := hfrac_two z
    rcases lt_or_ge (Int.fract z) (1 / 2) with hlt | hge
    · have hff : Int.fract (2 * Int.fract z) = 2 * Int.fract z := hfrac_two_lt _ hf0 hf1 hlt
      rw [h2, hff, abs_of_neg (show Int.fract z - 1 / 2 < 0 by linarith)]
      have heq : 2 * (1 / 2 - -(Int.fract z - 1 / 2)) - 1 / 2 = 2 * Int.fract z - 1 / 2 := by
        ring
      rw [heq]
    · have hff : Int.fract (2 * Int.fract z) = 2 * Int.fract z - 1 := hfrac_two_ge _ hf0 hf1 hge
      rw [h2, hff, abs_of_nonneg (show 0 ≤ Int.fract z - 1 / 2 by linarith)]
      have heq :
          2 * (1 / 2 - (Int.fract z - 1 / 2)) - 1 / 2 = -((2 * Int.fract z - 1) - 1 / 2) := by
        ring
      rw [heq, abs_neg]
  have ha_ne : ∀ j : ℕ, a j ≠ 0 := by
    intro j
    have h : (0 : ℝ) < a j := by
      change (0 : ℝ) < (1 / 2 : ℝ) ^ j
      positivity
    exact ne_of_gt h
  have hu_nonneg : ∀ (j : ℕ) (s : ℝ), 0 ≤ u j s := by
    intro j s
    have h2 : 0 ≤ (a j) ^ 2 * Int.fract (s / a j) * (1 - Int.fract (s / a j)) :=
      mul_nonneg (mul_nonneg (sq_nonneg (a j)) (Int.fract_nonneg (s / a j)))
        (by linarith [Int.fract_lt_one (s / a j)])
    show (0 : ℝ) ≤ s ^ 2 + (a j) ^ 2 * Int.fract (s / a j) * (1 - Int.fract (s / a j))
    linarith [sq_nonneg s, h2]
  have hdim3 : ∀ i, 1 ≤ i → i ≤ D → dimfun i = 3 := by
    intro i hi1 hiD
    show (if i = 0 then 1 else if i = D + 1 then 1 else 3) = 3
    rw [if_neg (by omega), if_neg (by omega)]
  have ha_rec : ∀ i : ℕ, 1 ≤ i → a (i - 1) = 2 * a i := by
    intro i hi
    obtain ⟨m, hm⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [hm]
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    change (1 / 2 : ℝ) ^ m = 2 * (1 / 2 : ℝ) ^ (m + 1)
    rw [pow_succ]
    ring
  have hdiv : ∀ i : ℕ, 1 ≤ i → t / a i = 2 * (t / a (i - 1)) := by
    intro i hi
    have ha2 : a i = a (i - 1) / 2 := by
      have := ha_rec i hi
      linarith
    have hne : a (i - 1) ≠ 0 := ha_ne (i - 1)
    rw [ha2]
    field_simp
  let Z : ℕ → ℝ := fun k =>
    if k = 0 then t else 2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|)
  have hfr_eq : |Int.fract t - 1/2| = |t - 1/2| := by
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · rw [Int.fract_eq_self.mpr ⟨ht.1, hlt⟩]
    · rw [heq]
      have h1 : Int.fract (1 : ℝ) = 0 := by
        rw [Int.fract_eq_zero_iff]
        exact ⟨1, by norm_num⟩
      rw [h1]
      norm_num
  have hZ0 : Z 0 = t := by
    show (if (0 : ℕ) = 0 then t
        else 2 * a 0 * (1/2 - |Int.fract (t / a (0 - 1)) - 1/2|)) = t
    rw [if_pos rfl]
  
  have huinc : ∀ k : ℕ, 1 ≤ k → u (k - 1) t - a k * Z k = u k t := by
    intro k hk
    have hzk : Z k = 2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|) := by
      show (if k = 0 then t else 2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|))
        = 2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|)
      rw [if_neg (by omega)]
    have hrec : a (k - 1) = 2 * a k := ha_rec k hk
    have hrec2 : (a (k - 1))^2 = 4 * (a k)^2 := by rw [hrec]; ring
    have hdv : t / a k = 2 * (t / a (k - 1)) := hdiv k hk
    have hinc := hφ_incr (t / a (k - 1))
    rw [hzk]
    show (t^2 + (a (k - 1))^2 * Int.fract (t / a (k - 1)) * (1 - Int.fract (t / a (k - 1))))
        - a k * (2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|))
      = t^2 + (a k)^2 * Int.fract (t / a k) * (1 - Int.fract (t / a k))
    rw [hdv]
    have hF2 : Int.fract (2 * (t / a (k - 1))) * (1 - Int.fract (2 * (t / a (k - 1))))
        = 4 * (Int.fract (t / a (k - 1)) * (1 - Int.fract (t / a (k - 1))))
          - 2 * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|) := by linarith [hinc]
    have hassoc : (a k)^2 * Int.fract (2 * (t / a (k - 1))) * (1 - Int.fract (2 * (t / a (k - 1))))
        = (a k)^2 * (Int.fract (2 * (t / a (k - 1))) * (1 - Int.fract (2 * (t / a (k - 1))))) := by ring
    rw [hrec2, hassoc, hF2]
    ring
  have hu0 : u 0 t = t := by
    have ha0 : a 0 = 1 := by
      change (1 / 2 : ℝ) ^ 0 = 1
      rw [pow_zero]
    have hsq : (Int.fract t - 1/2)^2 = (t - 1/2)^2 := by
      rw [← sq_abs, hfr_eq, sq_abs]
    show t ^ 2 + (a 0) ^ 2 * Int.fract (t / a 0) * (1 - Int.fract (t / a 0)) = t
    rw [ha0, div_one, one_pow, one_mul]
    nlinarith [hsq]
  have ha1 : a 1 = 1/2 := by
    change (1 / 2 : ℝ) ^ 1 = 1 / 2
    rw [pow_one]
  have hrelu_t : relu t = u 0 t := by
    rw [hu0]
    show max t 0 = t
    exact le_antisymm (max_le (le_refl t) ht.1) (le_max_left t 0)
  have hZ0a1 : Z 0 - a 1 = t - 1/2 := by rw [hZ0, ha1]
  have hZ0a1' : a 1 - Z 0 = 1/2 - t := by rw [hZ0, ha1]
  have hL4_one : |Z 0 - a 1| = a 1 - Z 1 := by
    have hZ1 : Z 1 = 1/2 - |Int.fract t - 1/2| := by
      show (if (1 : ℕ) = 0 then t
          else 2 * a 1 * (1/2 - |Int.fract (t / a (1 - 1)) - 1/2|)) = 1/2 - |Int.fract t - 1/2|
      rw [if_neg (by norm_num)]
      have ha0 : a 0 = 1 := by
        change (1 / 2 : ℝ) ^ 0 = 1
        rw [pow_zero]
      have hsub : (1 : ℕ) - 1 = 0 := by omega
      rw [hsub, ha0, ha1, div_one]
      ring
    rw [hZ0, ha1, hZ1]
    have hs : (1 : ℝ) / 2 - (1/2 - |Int.fract t - 1/2|) = |Int.fract t - 1/2| := by ring
    rw [hs]
    exact hfr_eq.symm
  have hL4 : ∀ k : ℕ, 1 ≤ k → k ≤ D → |Z (k - 1) - a k| = a k - Z k := by
    intro k hk1 hkD
    rcases eq_or_lt_of_le hk1 with h1 | h2
    · rw [← h1]
      exact hL4_one
    · have hZk : Z k = 2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|) := by
        show (if k = 0 then t else 2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|))
          = 2 * a k * (1/2 - |Int.fract (t / a (k - 1)) - 1/2|)
        rw [if_neg (by omega)]
      have hZkm : Z (k - 1)
          = 2 * a (k - 1) * (1/2 - |Int.fract (t / a ((k - 1) - 1)) - 1/2|) := by
        show (if k - 1 = 0 then t
            else 2 * a (k - 1) * (1/2 - |Int.fract (t / a ((k - 1) - 1)) - 1/2|))
          = 2 * a (k - 1) * (1/2 - |Int.fract (t / a ((k - 1) - 1)) - 1/2|)
        rw [if_neg (by omega)]
      have hdv : t / a (k - 1) = 2 * (t / a ((k - 1) - 1)) := hdiv (k - 1) (by omega)
      rw [hZk, hZkm, hdv, hτ_double (t / a ((k - 1) - 1))]
      set σ : ℝ := 1/2 - |Int.fract (t / a ((k - 1) - 1)) - 1/2| with hσ
      have hb : a (k - 1) = 2 * a k := ha_rec k hk1
      have hakpos : 0 < a k := by change 0 < (1 / 2 : ℝ) ^ k; positivity
      have key1 : 2 * a (k - 1) * σ - a k = a k * (4 * σ - 1) := by rw [hb]; ring
      have key2 : |a k * (4 * σ - 1)| = a k * |4 * σ - 1| := by
        rw [abs_mul, abs_of_pos hakpos]
      have key3 : |4 * σ - 1| = 2 * |2 * σ - 1/2| := by
        have he : 4 * σ - 1 = 2 * (2 * σ - 1/2) := by ring
        rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [key1, key2, key3]
      have key4 : a k - 2 * a k * (1/2 - |2 * σ - 1/2|) = 2 * a k * |2 * σ - 1/2| := by ring
      rw [key4]
      ring
  exact statopia_math_node_3609951342_599ace65 D hD t ht.1 ht.2
  /- @proof-region region.target-node.session.4d8e5f14f2e7f35c end -/

end Statlib.Imported

