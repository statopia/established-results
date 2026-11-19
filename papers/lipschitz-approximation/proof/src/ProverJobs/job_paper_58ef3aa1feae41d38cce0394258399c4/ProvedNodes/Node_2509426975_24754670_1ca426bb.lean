import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3207542314_84500998_e13b4a82
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3274047771_a3b24dd4_d6574bc6
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_4017677425_b5a12e6c_a8a170bd

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_2509426975_24754670 : ∀ (d : ℕ) (hd : 2 ≤ d) (Theta1 Theta2 : SSNN)
    (hD2 : 1 ≤ Theta2.depth)
    (hcomp : Theta2.dim 0 = Theta1.dim (Theta1.depth + 1)),
    ∃ (Theta : SSNN) (hD : Theta.depth = Theta1.depth + Theta2.depth)
      (hin : Theta.dim 0 = Theta1.dim 0)
      (hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1)),
      (∀ x : Fin (Theta1.dim 0) → ℝ,
        ∀ i : Fin (Theta.dim (Theta.depth + 1)),
          Theta.eval (fun k => x (Fin.cast hin k)) i =
            Theta2.eval (fun k => Theta1.eval x (Fin.cast hcomp k)) (Fin.cast hout i)) ∧
      SSNN.splitNormProduct Theta ≤
        SSNN.splitNormProduct Theta1 * SSNN.splitNormProduct Theta2 := by
  /- @proof-region region.target-node.session.d6007706aa44e71d begin -/
  intro d hd Theta1 Theta2 hD2 hcomp
  classical
  have hD2pos : 1 ≤ Theta2.depth := hD2
  set dimF : ℕ → ℕ := fun k => if k ≤ Theta1.depth then Theta1.dim k else Theta2.dim (k - Theta1.depth) with hdimF
  have hdimle : ∀ k, k ≤ Theta1.depth → dimF k = Theta1.dim k := by
    intro k hk
    rw [hdimF]
    simp [hk]
  have hdimgt : ∀ k, Theta1.depth < k → dimF k = Theta2.dim (k - Theta1.depth) := by
    intro k hk
    rw [hdimF]
    simp [Nat.not_le.mpr hk]
  have hEcast : ∀ k, 1 ≤ k → dimF (Theta1.depth + k) = Theta2.dim k := by
    intro k hk
    rw [hdimgt (Theta1.depth + k) (by omega)]
    congr 1
    omega
  have hrow : ∀ j, ¬ j < Theta1.depth → ¬ j = Theta1.depth →
      dimF (j + 1) = Theta2.dim (j - Theta1.depth + 1) := by
    intro j hj hj'
    rw [hdimgt (j + 1) (by omega)]
    congr 1
    omega
  set wF : (j : ℕ) → Matrix (Fin (dimF (j + 1))) (Fin (dimF j)) ℝ := fun j =>
    if hj : j < Theta1.depth then
      fun i q => Theta1.weight j (Fin.cast (hdimle (j + 1) (by omega)) i)
        (Fin.cast (hdimle j (by omega)) q)
    else if hj' : j = Theta1.depth then
      fun i q =>
        ∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast (by rw [hdimgt (j + 1) (by omega), hj']; congr 1; omega) i) p *
            Theta1.weight Theta1.depth (Fin.cast hcomp p)
              (Fin.cast (by rw [hdimle j (le_of_eq hj'), hj']) q)
    else
      fun i q =>
        Theta2.weight (j - Theta1.depth)
          (Fin.cast (hrow j hj hj') i)
          (Fin.cast (hdimgt j (by omega)) q) with hwF
  set bF : (j : ℕ) → Fin (dimF (j + 1)) → ℝ := fun j =>
    if hj : j < Theta1.depth then
      fun i => Theta1.bias j (Fin.cast (hdimle (j + 1) (by omega)) i)
    else if hj' : j = Theta1.depth then
      fun i =>
        (∑ p : Fin (Theta2.dim 0),
          Theta2.weight 0 (Fin.cast (by rw [hdimgt (j + 1) (by omega), hj']; congr 1; omega) i) p *
            Theta1.bias Theta1.depth (Fin.cast hcomp p)) +
          Theta2.bias 0 (Fin.cast (by rw [hdimgt (j + 1) (by omega), hj']; congr 1; omega) i)
    else
      fun i =>
        Theta2.bias (j - Theta1.depth)
          (Fin.cast (hrow j hj hj') i) with hbF
  let Theta : SSNN := ⟨Theta1.depth + Theta2.depth, dimF, wF, bF⟩
  have hD : Theta.depth = Theta1.depth + Theta2.depth := rfl
  have hin : Theta.dim 0 = Theta1.dim 0 := hdimle 0 (Nat.zero_le _)
  have hD2one : 1 ≤ Theta2.depth + 1 := by omega
  have hout : Theta.dim (Theta.depth + 1) = Theta2.dim (Theta2.depth + 1) :=
    hEcast (Theta2.depth + 1) hD2one
  have fin_cast_irrel : ∀ {a b : ℕ} (h1 h2 : a = b) (i : Fin a), Fin.cast h1 i = Fin.cast h2 i := by
    intro a b h1 h2 i
    rw [Subsingleton.elim h1 h2]
  have fin_cast_castA : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (i : Fin a),
      Fin.cast h2 (Fin.cast h1 i) = Fin.cast (h1.trans h2) i := by
    intro a b c h1 h2 i
    cases h1
    cases h2
    simp [Fin.cast_eq_self]
  have fcs1 : ∀ {a b : ℕ} (h : a = b) (i : Fin a), Fin.cast h.symm (Fin.cast h i) = i := by
    intro a b h i
    rw [fin_cast_castA h h.symm i, Fin.cast_eq_self]
  have fcs2 : ∀ {a b : ℕ} (h : a = b) (i : Fin b), Fin.cast h (Fin.cast h.symm i) = i := by
    intro a b h i
    rw [fin_cast_castA h.symm h i, Fin.cast_eq_self]
  have sum_cast : ∀ {n m : ℕ} (h : n = m) (F : Fin m → ℝ) (G : Fin n → ℝ),
      (∀ i, G i = F (Fin.cast h i)) → ∑ i : Fin n, G i = ∑ i : Fin m, F i := by
    intro n m h F G hG
    have hinj : ∀ x y : Fin n, Fin.cast h x = Fin.cast h y → x = y := by
      intro x y hxy
      rw [← fcs1 h x, hxy, fcs1 h y]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hG i)]
    refine Finset.sum_bij (fun (a : Fin n) (_ : a ∈ (Finset.univ : Finset (Fin n))) => Fin.cast h a) ?_ ?_ ?_ ?_
    · intro a _
      exact Finset.mem_univ _
    · intro a1 _ a2 _ he
      exact hinj a1 a2 he
    · intro b _
      exact ⟨Fin.cast h.symm b, Finset.mem_univ _, fcs2 h b⟩
    · intro a _
      rfl
  refine ⟨Theta, hD, hin, hout, ?_, ?_⟩
  · intro x i
    set X : Fin (Theta.dim 0) → ℝ := fun k => x (Fin.cast hin k) with hX
    set X1 : Fin (Theta1.dim 0) → ℝ := fun k => X (Fin.cast hin.symm k) with hX1
    have hX1x : X1 = x := by
      funext k
      have h1 : X1 k = X (Fin.cast hin.symm k) := by rw [hX1]
      rw [h1, hX]
      exact congrArg x (fcs2 hin k)
    have hbase : ∀ (m : ℕ) (hm : m ≤ Theta1.depth) (u : Fin (Theta.dim m)),
        evalAux Theta m X u = evalAux Theta1 m X1 (Fin.cast (hdimle m hm) u) := by
      intro m
      induction m with
      | zero =>
        intro hm u
        show X u = X1 (Fin.cast (hdimle 0 hm) u)
        have h2 : X1 (Fin.cast (hdimle 0 hm) u) = X u := by
          rw [hX1]
          exact congrArg X (by rw [fin_cast_irrel (hdimle 0 hm) hin u, fcs1 hin u])
        rw [h2]
      | succ m ih =>
        intro hm u
        have hmle : m ≤ Theta1.depth := by omega
        have hmlt : m < Theta1.depth := by omega
        have hdep : m < Theta.depth := by
          show m < Theta1.depth + Theta2.depth
          omega
        have hw : ∀ q : Fin (Theta.dim m),
            wF m u q = Theta1.weight m (Fin.cast (hdimle (m + 1) hm) u) (Fin.cast (hdimle m hmle) q) := by
          intro q
          rw [hwF]
          simp only [dif_pos hmlt]
        have hb : bF m u = Theta1.bias m (Fin.cast (hdimle (m + 1) hm) u) := by
          rw [hbF]
          simp only [dif_pos hmlt]
        have hsum : (∑ q : Fin (Theta.dim m), wF m u q * evalAux Theta m X q)
            = ∑ q : Fin (Theta1.dim m),
                Theta1.weight m (Fin.cast (hdimle (m + 1) hm) u) q * evalAux Theta1 m X1 q := by
          refine sum_cast (n := Theta.dim m) (m := Theta1.dim m) (hdimle m hmle)
            (fun q => Theta1.weight m (Fin.cast (hdimle (m + 1) hm) u) q * evalAux Theta1 m X1 q)
            (fun q => wF m u q * evalAux Theta m X q) ?_
          intro q
          show wF m u q * evalAux Theta m X q
              = Theta1.weight m (Fin.cast (hdimle (m + 1) hm) u) (Fin.cast (hdimle m hmle) q)
                * evalAux Theta1 m X1 (Fin.cast (hdimle m hmle) q)
          rw [hw q, ih hmle q]
        have harg : (∑ q : Fin (Theta.dim m), wF m u q * evalAux Theta m X q) + bF m u
            = (∑ q : Fin (Theta1.dim m),
                Theta1.weight m (Fin.cast (hdimle (m + 1) hm) u) q * evalAux Theta1 m X1 q)
              + Theta1.bias m (Fin.cast (hdimle (m + 1) hm) u) := by
          rw [hsum, hb]
        show (if m < Theta.depth then (fun v : ℝ => max v 0) else fun v : ℝ => v)
              ((∑ q : Fin (Theta.dim m), wF m u q * evalAux Theta m X q) + bF m u)
            = (if m < Theta1.depth then (fun v : ℝ => max v 0) else fun v : ℝ => v)
              ((∑ q : Fin (Theta1.dim m),
                  Theta1.weight m (Fin.cast (hdimle (m + 1) hm) u) q * evalAux Theta1 m X1 q)
                + Theta1.bias m (Fin.cast (hdimle (m + 1) hm) u))
        rw [if_pos hdep, if_pos hmlt, harg]
    set Y : Fin (Theta2.dim 0) → ℝ :=
      fun k => evalAux Theta1 (Theta1.depth + 1) X1 (Fin.cast hcomp k) with hY
    have hYY : Y = fun k => Theta1.eval x (Fin.cast hcomp k) := by
      funext k
      rw [hY]
      show evalAux Theta1 (Theta1.depth + 1) X1 (Fin.cast hcomp k)
        = evalAux Theta1 (Theta1.depth + 1) x (Fin.cast hcomp k)
      rw [hX1x]
    have h1refl : 1 ≤ 1 := le_refl 1
    have hle : Theta1.depth ≤ Theta1.depth := le_refl _
    have hnlt : ¬ Theta1.depth < Theta1.depth := by omega
    have hcond1 : Theta1.depth < Theta.depth := by
      show Theta1.depth < Theta1.depth + Theta2.depth
      omega
    have hcond2 : 0 < Theta2.depth := by omega
    have hU : ∀ q : Fin (Theta.dim Theta1.depth),
        evalAux Theta Theta1.depth X q
          = evalAux Theta1 Theta1.depth X1 (Fin.cast (hdimle Theta1.depth hle) q) :=
      fun q => hbase Theta1.depth hle q
    have hB : ∀ v : Fin (Theta.dim (Theta1.depth + 1)),
        evalAux Theta (Theta1.depth + 1) X v = evalAux Theta2 1 Y (Fin.cast (hEcast 1 h1refl) v) := by
      intro v
      have hwq : ∀ q : Fin (Theta.dim Theta1.depth),
          wF Theta1.depth v q = ∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p *
              Theta1.weight Theta1.depth (Fin.cast hcomp p) (Fin.cast (hdimle Theta1.depth hle) q) := by
        intro q
        rw [hwF]
        simp only [dif_neg hnlt, dif_pos trivial]
      have hbq : bF Theta1.depth v =
          (∑ p : Fin (Theta2.dim 0),
            Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p *
              Theta1.bias Theta1.depth (Fin.cast hcomp p))
            + Theta2.bias 0 (Fin.cast (hEcast 1 h1refl) v) := by
        rw [hbF]
        simp only [dif_neg hnlt, dif_pos trivial]
      have hYp : ∀ p : Fin (Theta2.dim 0), Y p =
          (∑ q' : Fin (Theta1.dim Theta1.depth),
              Theta1.weight Theta1.depth (Fin.cast hcomp p) q' * evalAux Theta1 Theta1.depth X1 q')
            + Theta1.bias Theta1.depth (Fin.cast hcomp p) := by
        intro p
        rw [hY]
        show (if Theta1.depth < Theta1.depth then (fun t : ℝ => max t 0) else fun t : ℝ => t)
            ((∑ q' : Fin (Theta1.dim Theta1.depth),
                Theta1.weight Theta1.depth (Fin.cast hcomp p) q' * evalAux Theta1 Theta1.depth X1 q')
              + Theta1.bias Theta1.depth (Fin.cast hcomp p))
          = (∑ q' : Fin (Theta1.dim Theta1.depth),
                Theta1.weight Theta1.depth (Fin.cast hcomp p) q' * evalAux Theta1 Theta1.depth X1 q')
              + Theta1.bias Theta1.depth (Fin.cast hcomp p)
        rw [if_neg hnlt]
      have hLHS : (∑ q : Fin (Theta.dim Theta1.depth), wF Theta1.depth v q * evalAux Theta Theta1.depth X q)
          = ∑ q' : Fin (Theta1.dim Theta1.depth),
              (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
                * Theta1.weight Theta1.depth (Fin.cast hcomp p) q')
              * evalAux Theta1 Theta1.depth X1 q' := by
        refine sum_cast (n := Theta.dim Theta1.depth) (m := Theta1.dim Theta1.depth) (hdimle Theta1.depth hle)
          (fun q' => (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
            * Theta1.weight Theta1.depth (Fin.cast hcomp p) q') * evalAux Theta1 Theta1.depth X1 q')
          (fun q => wF Theta1.depth v q * evalAux Theta Theta1.depth X q) ?_
        intro q
        show wF Theta1.depth v q * evalAux Theta Theta1.depth X q
            = (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
                * Theta1.weight Theta1.depth (Fin.cast hcomp p) (Fin.cast (hdimle Theta1.depth hle) q))
              * evalAux Theta1 Theta1.depth X1 (Fin.cast (hdimle Theta1.depth hle) q)
        rw [hwq q, hU q]
      have hswap : (∑ q' : Fin (Theta1.dim Theta1.depth),
            (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
              * Theta1.weight Theta1.depth (Fin.cast hcomp p) q')
            * evalAux Theta1 Theta1.depth X1 q')
          = ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
            * (∑ q' : Fin (Theta1.dim Theta1.depth),
                Theta1.weight Theta1.depth (Fin.cast hcomp p) q' * evalAux Theta1 Theta1.depth X1 q') := by
        rw [show (∑ q' : Fin (Theta1.dim Theta1.depth),
              (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
                * Theta1.weight Theta1.depth (Fin.cast hcomp p) q')
              * evalAux Theta1 Theta1.depth X1 q')
            = ∑ q' : Fin (Theta1.dim Theta1.depth), ∑ p : Fin (Theta2.dim 0),
              (Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
                * Theta1.weight Theta1.depth (Fin.cast hcomp p) q')
              * evalAux Theta1 Theta1.depth X1 q' from by
          apply Finset.sum_congr rfl
          intro q' _
          rw [Finset.sum_mul]]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q' _
        ring
      have hRHS : (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p * Y p)
          = ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
            * ((∑ q' : Fin (Theta1.dim Theta1.depth),
                Theta1.weight Theta1.depth (Fin.cast hcomp p) q' * evalAux Theta1 Theta1.depth X1 q')
              + Theta1.bias Theta1.depth (Fin.cast hcomp p)) := by
        apply Finset.sum_congr rfl
        intro p _
        rw [hYp p]
      have hsplit : (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
            * ((∑ q' : Fin (Theta1.dim Theta1.depth),
                Theta1.weight Theta1.depth (Fin.cast hcomp p) q' * evalAux Theta1 Theta1.depth X1 q')
              + Theta1.bias Theta1.depth (Fin.cast hcomp p)))
          = (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
              * (∑ q' : Fin (Theta1.dim Theta1.depth),
                  Theta1.weight Theta1.depth (Fin.cast hcomp p) q' * evalAux Theta1 Theta1.depth X1 q'))
            + ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p
              * Theta1.bias Theta1.depth (Fin.cast hcomp p) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p _
        ring
      show (if Theta1.depth < Theta.depth then (fun t : ℝ => max t 0) else fun t : ℝ => t)
            ((∑ q : Fin (Theta.dim Theta1.depth), wF Theta1.depth v q * evalAux Theta Theta1.depth X q)
              + bF Theta1.depth v)
          = (if 0 < Theta2.depth then (fun t : ℝ => max t 0) else fun t : ℝ => t)
            ((∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast (hEcast 1 h1refl) v) p * Y p)
              + Theta2.bias 0 (Fin.cast (hEcast 1 h1refl) v))
      rw [if_pos hcond1, if_pos hcond2]
      exact congrArg (fun t : ℝ => max t 0) (by
        rw [hLHS, hbq, hRHS, hsplit, hswap]
        ring)
    have hC : ∀ (m : ℕ) (hm : 1 ≤ m) (u : Fin (Theta.dim (Theta1.depth + m))),
        evalAux Theta (Theta1.depth + m) X u = evalAux Theta2 m Y (Fin.cast (hEcast m hm) u) := by
      intro m
      induction m with
      | zero =>
        intro hm
        omega
      | succ m ih =>
        intro hm u
        by_cases hm0 : m = 0
        · subst hm0
          rw [hB u]
        · have hmpos : 1 ≤ m := by omega
          have fin_cast_val : ∀ {a b : ℕ} (h : a = b) (i : Fin a), (Fin.cast h i).val = i.val := by
            intro a b h i
            cases h
            rw [Fin.cast_eq_self]
          have matVal : ∀ {a b : ℕ} (h : a = b)
              (i : Fin (Theta2.dim (a + 1))) (i' : Fin (Theta2.dim (b + 1)))
              (j : Fin (Theta2.dim a)) (j' : Fin (Theta2.dim b)),
              i.val = i'.val → j.val = j'.val → Theta2.weight a i j = Theta2.weight b i' j' := by
            intro a b h i i' j j' hi hj
            subst h
            rw [Fin.ext hi, Fin.ext hj]
          have biasVal : ∀ {a b : ℕ} (h : a = b)
              (i : Fin (Theta2.dim (a + 1))) (i' : Fin (Theta2.dim (b + 1))),
              i.val = i'.val → Theta2.bias a i = Theta2.bias b i' := by
            intro a b h i i' hi
            subst h
            rw [Fin.ext hi]
          have hEm : Theta1.depth + m - Theta1.depth = m := by omega
          have hwq : ∀ q : Fin (Theta.dim (Theta1.depth + m)),
              wF (Theta1.depth + m) u q
                = Theta2.weight m (Fin.cast (hEcast (m + 1) hm) u) (Fin.cast (hEcast m hmpos) q) := by
            intro q
            rw [hwF]
            simp only [dif_neg (show ¬ Theta1.depth + m < Theta1.depth by omega),
              dif_neg (show ¬ Theta1.depth + m = Theta1.depth by omega)]
            apply matVal (h := hEm)
            · simp [fin_cast_val]
            · simp [fin_cast_val]
          have hbq : bF (Theta1.depth + m) u = Theta2.bias m (Fin.cast (hEcast (m + 1) hm) u) := by
            rw [hbF]
            simp only [dif_neg (show ¬ Theta1.depth + m < Theta1.depth by omega),
              dif_neg (show ¬ Theta1.depth + m = Theta1.depth by omega)]
            apply biasVal (h := hEm)
            simp [fin_cast_val]
          have hsum : (∑ q : Fin (Theta.dim (Theta1.depth + m)),
                wF (Theta1.depth + m) u q * evalAux Theta (Theta1.depth + m) X q)
              = ∑ q : Fin (Theta2.dim m),
                  Theta2.weight m (Fin.cast (hEcast (m + 1) hm) u) q * evalAux Theta2 m Y q := by
            refine sum_cast (n := Theta.dim (Theta1.depth + m)) (m := Theta2.dim m) (hEcast m hmpos)
              (fun q => Theta2.weight m (Fin.cast (hEcast (m + 1) hm) u) q * evalAux Theta2 m Y q)
              (fun q => wF (Theta1.depth + m) u q * evalAux Theta (Theta1.depth + m) X q) ?_
            intro q
            show wF (Theta1.depth + m) u q * evalAux Theta (Theta1.depth + m) X q
                = Theta2.weight m (Fin.cast (hEcast (m + 1) hm) u) (Fin.cast (hEcast m hmpos) q)
                  * evalAux Theta2 m Y (Fin.cast (hEcast m hmpos) q)
            rw [hwq q, ih hmpos q]
          show (if Theta1.depth + m < Theta.depth then (fun t : ℝ => max t 0) else fun t : ℝ => t)
                ((∑ q : Fin (Theta.dim (Theta1.depth + m)),
                    wF (Theta1.depth + m) u q * evalAux Theta (Theta1.depth + m) X q)
                  + bF (Theta1.depth + m) u)
              = (if m < Theta2.depth then (fun t : ℝ => max t 0) else fun t : ℝ => t)
                ((∑ q : Fin (Theta2.dim m),
                    Theta2.weight m (Fin.cast (hEcast (m + 1) hm) u) q * evalAux Theta2 m Y q)
                  + Theta2.bias m (Fin.cast (hEcast (m + 1) hm) u))
          by_cases hlt : m < Theta2.depth
          · have hd1 : Theta1.depth + m < Theta.depth := by
              show Theta1.depth + m < Theta1.depth + Theta2.depth
              omega
            rw [if_pos hd1, if_pos hlt, hsum, hbq]
          · have hd1' : ¬ Theta1.depth + m < Theta.depth := by
              show ¬ Theta1.depth + m < Theta1.depth + Theta2.depth
              omega
            rw [if_neg hd1', if_neg hlt, hsum, hbq]
    have hfin := hC (Theta2.depth + 1) hD2one i
    show evalAux Theta (Theta1.depth + (Theta2.depth + 1)) X i
      = Theta2.eval (fun k => Theta1.eval x (Fin.cast hcomp k)) (Fin.cast hout i)
    rw [hfin, hYY]
    simp only [eval]
  · have hnn : ∀ (Xi : SSNN) (j : ℕ), 0 ≤ ssnpFactor Xi j := by
      have hadm_ne : ∀ (Xi : SSNN) (n : ℕ), (admSet Xi n).Nonempty := by
        intro Xi n
        cases n with
        | zero => exact ⟨Finset.univ, rfl⟩
        | succ m =>
          by_cases h : m = Xi.depth
          · exact ⟨Finset.univ, by simp [admSet, h]⟩
          · exact ⟨∅, by simp [admSet, h]⟩
      have hbdd : ∀ (Xi : SSNN) (j : ℕ),
          BddAbove {c : ℝ | ∃ (I : Finset (Fin (Xi.dim (j + 1)))) (J : Finset (Fin (Xi.dim j))),
            I ∈ admSet Xi (j + 1) ∧ J ∈ admSet Xi j ∧ c = submatrixNorm (Xi.weight j) I J} := by
        intro Xi j
        refine ⟨∑ p : Finset (Fin (Xi.dim (j + 1))) × Finset (Fin (Xi.dim j)),
          |submatrixNorm (Xi.weight j) p.1 p.2|, ?_⟩
        rintro c ⟨I, J, hI, hJ, rfl⟩
        have h1 : |submatrixNorm (Xi.weight j) I J| ≤
            ∑ p : Finset (Fin (Xi.dim (j + 1))) × Finset (Fin (Xi.dim j)),
              |submatrixNorm (Xi.weight j) p.1 p.2| :=
          Finset.single_le_sum
            (f := fun p : Finset (Fin (Xi.dim (j + 1))) × Finset (Fin (Xi.dim j)) =>
              |submatrixNorm (Xi.weight j) p.1 p.2|)
            (fun p _ => abs_nonneg _) (Finset.mem_univ (I, J))
        exact le_trans (le_abs_self _) h1
      intro Xi j
      obtain ⟨I, hI⟩ := hadm_ne Xi (j + 1)
      obtain ⟨J, hJ⟩ := hadm_ne Xi j
      have hne : ({c : ℝ | ∃ (I : Finset (Fin (Xi.dim (j + 1)))) (J : Finset (Fin (Xi.dim j))),
          I ∈ admSet Xi (j + 1) ∧ J ∈ admSet Xi j ∧ c = submatrixNorm (Xi.weight j) I J}).Nonempty :=
        ⟨_, I, J, hI, hJ, rfl⟩
      have hub := (Real.isLUB_sSup hne (hbdd Xi j)).1
      have hmem : submatrixNorm (Xi.weight j) I J ∈
          {c : ℝ | ∃ (I : Finset (Fin (Xi.dim (j + 1)))) (J : Finset (Fin (Xi.dim j))),
            I ∈ admSet Xi (j + 1) ∧ J ∈ admSet Xi j ∧ c = submatrixNorm (Xi.weight j) I J} :=
        ⟨I, J, hI, hJ, rfl⟩
      have h1 := hub hmem
      have h2 : 0 ≤ submatrixNorm (Xi.weight j) I J := by
        rw [submatrixNorm]
        split_ifs with h
        · exact norm_nonneg _
        · exact le_refl 0
      have h3 : ssnpFactor Xi j = sSup {c : ℝ |
          ∃ (I : Finset (Fin (Xi.dim (j + 1)))) (J : Finset (Fin (Xi.dim j))),
            I ∈ admSet Xi (j + 1) ∧ J ∈ admSet Xi j ∧ c = submatrixNorm (Xi.weight j) I J} := rfl
      rw [h3]
      linarith
    have hpre : ∀ j, j < Theta1.depth → ssnpFactor Theta j = ssnpFactor Theta1 j := by
      intro j hj
      have hS : Theta.dim (j + 1) = Theta1.dim (j + 1) := hdimle (j + 1) (by omega)
      have hQ : Theta.dim j = Theta1.dim j := hdimle j (by omega)
      have hQp : 1 ≤ j → Theta.dim (j - 1) = Theta1.dim (j - 1) := fun _ => hdimle (j - 1) (by omega)
      have hW : ∀ (i : Fin (Theta.dim (j + 1))) (q : Fin (Theta.dim j)),
          Theta.weight j i q = Theta1.weight j (Fin.cast hS i) (Fin.cast hQ q) := by
        intro i q
        have hw : wF j i q = Theta1.weight j (Fin.cast (hdimle (j + 1) (by omega)) i)
            (Fin.cast (hdimle j (by omega)) q) := by
          rw [hwF]
          simp only [dif_pos hj]
        exact hw
      have hb : ∀ i : Fin (Theta.dim (j + 1)), Theta.bias j i = Theta1.bias j (Fin.cast hS i) := by
        intro i
        have hw : bF j i = Theta1.bias j (Fin.cast (hdimle (j + 1) (by omega)) i) := by
          rw [hbF]
          simp only [dif_pos hj]
        exact hw
      have hWp : ∀ (hn : 1 ≤ j) (i : Fin (Theta.dim j)) (q : Fin (Theta.dim (j - 1))),
          Theta.weight (j - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
            Theta1.weight (j - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) (Fin.cast hQ i))
              (Fin.cast (hQp hn) q) := by
        intro hn i q
        have hj1 : j - 1 < Theta1.depth := by omega
        have hw : wF (j - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
            Theta1.weight (j - 1)
              (Fin.cast (hdimle ((j - 1) + 1) (by omega)) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i))
              (Fin.cast (hdimle (j - 1) (by omega)) q) := by
          rw [hwF]
          simp only [dif_pos hj1]
        exact hw
      have hbp : ∀ (hn : 1 ≤ j) (i : Fin (Theta.dim j)),
          Theta.bias (j - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
            Theta1.bias (j - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) (Fin.cast hQ i)) := by
        intro hn i
        have hj1 : j - 1 < Theta1.depth := by omega
        have hw : bF (j - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
            Theta1.bias (j - 1)
              (Fin.cast (hdimle ((j - 1) + 1) (by omega)) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i)) := by
          rw [hbF]
          simp only [dif_pos hj1]
        exact hw
      refine statopia_math_node_4017677425_b5a12e6c Theta Theta1 j j (by omega) (by omega)
        (by
          refine ⟨fun h2 => ?_, fun h2 => ?_⟩
          · omega
          · omega)
        Iff.rfl hS hQ hQp ?_ ?_ hWp hbp
      · intro i q
        rw [hW i q]
      · intro i
        rw [hb i]
    have fcval : ∀ {a b : ℕ} (h : a = b) (i : Fin a), (Fin.cast h i).val = i.val := by
      intro a b h i
      cases h
      rw [Fin.cast_eq_self]
    have matValT : ∀ {a b : ℕ} (h : a = b)
        (i : Fin (Theta2.dim (a + 1))) (i' : Fin (Theta2.dim (b + 1)))
        (j : Fin (Theta2.dim a)) (j' : Fin (Theta2.dim b)),
        i.val = i'.val → j.val = j'.val → Theta2.weight a i j = Theta2.weight b i' j' := by
      intro a b h i i' j j' hi hj
      subst h
      rw [Fin.ext hi, Fin.ext hj]
    have biasValT : ∀ {a b : ℕ} (h : a = b)
        (i : Fin (Theta2.dim (a + 1))) (i' : Fin (Theta2.dim (b + 1))),
        i.val = i'.val → Theta2.bias a i = Theta2.bias b i' := by
      intro a b h i i' hi
      subst h
      rw [Fin.ext hi]
    have shiftW : ∀ (m : ℕ) (hm : 1 ≤ m) (u : Fin (Theta.dim (Theta1.depth + m + 1)))
        (q : Fin (Theta.dim (Theta1.depth + m))),
        Theta.weight (Theta1.depth + m) u q =
          Theta2.weight m (Fin.cast (hEcast (m + 1) (by omega)) u) (Fin.cast (hEcast m hm) q) := by
      intro m hm u q
      have hlt : ¬ Theta1.depth + m < Theta1.depth := by omega
      have hne : ¬ Theta1.depth + m = Theta1.depth := by omega
      have hw : wF (Theta1.depth + m) u q =
          Theta2.weight (Theta1.depth + m - Theta1.depth)
            (Fin.cast (hrow (Theta1.depth + m) hlt hne) u)
            (Fin.cast (hdimgt (Theta1.depth + m) (by omega)) q) := by
        rw [hwF]
        simp only [dif_neg hlt, dif_neg hne]
      show wF (Theta1.depth + m) u q =
        Theta2.weight m (Fin.cast (hEcast (m + 1) (by omega)) u) (Fin.cast (hEcast m hm) q)
      rw [hw]
      apply matValT (h := (show Theta1.depth + m - Theta1.depth = m by omega))
      · simp [fcval]
      · simp [fcval]
    have shiftB : ∀ (m : ℕ) (hm : 1 ≤ m) (u : Fin (Theta.dim (Theta1.depth + m + 1))),
        Theta.bias (Theta1.depth + m) u = Theta2.bias m (Fin.cast (hEcast (m + 1) (by omega)) u) := by
      intro m hm u
      have hlt : ¬ Theta1.depth + m < Theta1.depth := by omega
      have hne : ¬ Theta1.depth + m = Theta1.depth := by omega
      have hw : bF (Theta1.depth + m) u =
          Theta2.bias (Theta1.depth + m - Theta1.depth)
            (Fin.cast (hrow (Theta1.depth + m) hlt hne) u) := by
        rw [hbF]
        simp only [dif_neg hlt, dif_neg hne]
      show bF (Theta1.depth + m) u = Theta2.bias m (Fin.cast (hEcast (m + 1) (by omega)) u)
      rw [hw]
      apply biasValT (h := (show Theta1.depth + m - Theta1.depth = m by omega))
      simp [fcval]
    have hnlt : ¬ Theta1.depth < Theta1.depth := by omega
    have hS1 : Theta.dim (Theta1.depth + 1) = Theta2.dim 1 := hEcast 1 (le_refl 1)
    have hSm1 : Theta.dim (Theta1.depth + 2) = Theta2.dim 2 := hEcast 2 (by omega)
    have hQ1 : Theta.dim Theta1.depth = Theta1.dim Theta1.depth := hdimle Theta1.depth (le_refl _)
    have hSm0 : 1 ≤ Theta1.depth →
        Theta.dim ((Theta1.depth - 1) + 1) = Theta1.dim ((Theta1.depth - 1) + 1) :=
      fun _ => hdimle ((Theta1.depth - 1) + 1) (by omega)
    have hQ0 : 1 ≤ Theta1.depth → Theta.dim (Theta1.depth - 1) = Theta1.dim (Theta1.depth - 1) :=
      fun _ => hdimle (Theta1.depth - 1) (by omega)
    have h4w : ∀ (h1 : 1 ≤ Theta1.depth) (i : Fin (Theta.dim ((Theta1.depth - 1) + 1)))
        (q : Fin (Theta.dim (Theta1.depth - 1))),
        Theta.weight (Theta1.depth - 1) i q =
          Theta1.weight (Theta1.depth - 1) (Fin.cast (hSm0 h1) i) (Fin.cast (hQ0 h1) q) := by
      intro h1 i q
      have hlt : Theta1.depth - 1 < Theta1.depth := by omega
      have hw : wF (Theta1.depth - 1) i q =
          Theta1.weight (Theta1.depth - 1)
            (Fin.cast (hdimle ((Theta1.depth - 1) + 1) (by omega)) i)
            (Fin.cast (hdimle (Theta1.depth - 1) (by omega)) q) := by
        rw [hwF]
        simp only [dif_pos hlt]
      exact hw
    have h4b : ∀ (h1 : 1 ≤ Theta1.depth) (i : Fin (Theta.dim ((Theta1.depth - 1) + 1))),
        Theta.bias (Theta1.depth - 1) i =
          Theta1.bias (Theta1.depth - 1) (Fin.cast (hSm0 h1) i) := by
      intro h1 i
      have hlt : Theta1.depth - 1 < Theta1.depth := by omega
      have hw : bF (Theta1.depth - 1) i =
          Theta1.bias (Theta1.depth - 1)
            (Fin.cast (hdimle ((Theta1.depth - 1) + 1) (by omega)) i) := by
        rw [hbF]
        simp only [dif_pos hlt]
      exact hw
    have h5w : ∀ (i : Fin (Theta.dim (Theta1.depth + 1))) (q : Fin (Theta.dim Theta1.depth)),
        Theta.weight Theta1.depth i q =
          ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p *
            Theta1.weight Theta1.depth (Fin.cast hcomp p) (Fin.cast hQ1 q) := by
      intro i q
      have hw : wF Theta1.depth i q =
          ∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p *
            Theta1.weight Theta1.depth (Fin.cast hcomp p) (Fin.cast hQ1 q) := by
        rw [hwF]
        simp only [dif_neg hnlt, dif_pos trivial]
      exact hw
    have h5b : ∀ i : Fin (Theta.dim (Theta1.depth + 1)),
        Theta.bias Theta1.depth i =
          (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p *
            Theta1.bias Theta1.depth (Fin.cast hcomp p)) + Theta2.bias 0 (Fin.cast hS1 i) := by
      intro i
      have hw : bF Theta1.depth i =
          (∑ p : Fin (Theta2.dim 0), Theta2.weight 0 (Fin.cast hS1 i) p *
            Theta1.bias Theta1.depth (Fin.cast hcomp p)) + Theta2.bias 0 (Fin.cast hS1 i) := by
        rw [hbF]
        simp only [dif_neg hnlt, dif_pos trivial]
      exact hw
    have h6w : ∀ (i : Fin (Theta.dim (Theta1.depth + 2))) (q : Fin (Theta.dim (Theta1.depth + 1))),
        Theta.weight (Theta1.depth + 1) i q = Theta2.weight 1 (Fin.cast hSm1 i) (Fin.cast hS1 q) := by
      intro i q
      have hlt : ¬ Theta1.depth + 1 < Theta1.depth := by omega
      have hne : ¬ Theta1.depth + 1 = Theta1.depth := by omega
      have hw : wF (Theta1.depth + 1) i q =
          Theta2.weight (Theta1.depth + 1 - Theta1.depth)
            (Fin.cast (hrow (Theta1.depth + 1) hlt hne) i)
            (Fin.cast (hdimgt (Theta1.depth + 1) (by omega)) q) := by
        rw [hwF]
        simp only [dif_neg hlt, dif_neg hne]
      show wF (Theta1.depth + 1) i q = Theta2.weight 1 (Fin.cast hSm1 i) (Fin.cast hS1 q)
      rw [hw]
      apply matValT (h := (show Theta1.depth + 1 - Theta1.depth = 1 by omega))
      · simp [fcval]
      · simp [fcval]
    have h6b : ∀ i : Fin (Theta.dim (Theta1.depth + 2)),
        Theta.bias (Theta1.depth + 1) i = Theta2.bias 1 (Fin.cast hSm1 i) := by
      intro i
      have hlt : ¬ Theta1.depth + 1 < Theta1.depth := by omega
      have hne : ¬ Theta1.depth + 1 = Theta1.depth := by omega
      have hw : bF (Theta1.depth + 1) i =
          Theta2.bias (Theta1.depth + 1 - Theta1.depth)
            (Fin.cast (hrow (Theta1.depth + 1) hlt hne) i) := by
        rw [hbF]
        simp only [dif_neg hlt, dif_neg hne]
      show bF (Theta1.depth + 1) i = Theta2.bias 1 (Fin.cast hSm1 i)
      rw [hw]
      apply biasValT (h := (show Theta1.depth + 1 - Theta1.depth = 1 by omega))
      simp [fcval]
    have hboundary := statopia_math_node_3207542314_84500998 Theta1 Theta2 Theta hD2 hcomp hD
      hS1 hSm1 hQ1 hSm0 hQ0 h4w h4b h5w h5b h6w h6b
    have hmid : ssnpFactor Theta Theta1.depth
        ≤ ssnpFactor Theta1 Theta1.depth * ssnpFactor Theta2 0 := hboundary.1
    have hpost : ∀ k, 1 ≤ k → k ≤ Theta2.depth →
        ssnpFactor Theta (Theta1.depth + k) ≤ ssnpFactor Theta2 k := by
      intro k hk hkD
      rcases eq_or_lt_of_le hk with hk1 | hk2
      · rw [← hk1]
        exact hboundary.2
      · have hS : Theta.dim (Theta1.depth + k + 1) = Theta2.dim (k + 1) := by
          rw [Nat.add_assoc]
          exact hEcast (k + 1) (by omega)
        have hQ : Theta.dim (Theta1.depth + k) = Theta2.dim k := hEcast k hk
        have hQp : 1 ≤ Theta1.depth + k → Theta.dim (Theta1.depth + k - 1) = Theta2.dim (k - 1) := by
          intro _
          rw [show Theta1.depth + k - 1 = Theta1.depth + (k - 1) from by omega]
          exact hEcast (k - 1) (by omega)
        have hW : ∀ (i : Fin (Theta.dim (Theta1.depth + k + 1)))
            (q : Fin (Theta.dim (Theta1.depth + k))),
            Theta.weight (Theta1.depth + k) i q =
              Theta2.weight k (Fin.cast hS i) (Fin.cast hQ q) := fun i q => shiftW k hk i q
        have hb : ∀ i : Fin (Theta.dim (Theta1.depth + k + 1)),
            Theta.bias (Theta1.depth + k) i = Theta2.bias k (Fin.cast hS i) :=
          fun i => shiftB k hk i
        have hWp : ∀ (hn : 1 ≤ Theta1.depth + k) (i : Fin (Theta.dim (Theta1.depth + k)))
            (q : Fin (Theta.dim (Theta1.depth + k - 1))),
            Theta.weight (Theta1.depth + k - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
              Theta2.weight (k - 1)
                (Fin.cast (by
                  have hn' : 1 ≤ k := by omega
                  rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i)) (Fin.cast (hQp hn) q) := by
          intro hn i q
          have hlt : ¬ Theta1.depth + k - 1 < Theta1.depth := by omega
          have hne : ¬ Theta1.depth + k - 1 = Theta1.depth := by omega
          have hw : wF (Theta1.depth + k - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
              Theta2.weight (Theta1.depth + k - 1 - Theta1.depth)
                (Fin.cast (hrow (Theta1.depth + k - 1) hlt hne)
                  (Fin.cast (by rw [Nat.sub_add_cancel hn]) i))
                (Fin.cast (hdimgt (Theta1.depth + k - 1) (by omega)) q) := by
            rw [hwF]
            simp only [dif_neg hlt, dif_neg hne]
          show wF (Theta1.depth + k - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) q =
            Theta2.weight (k - 1)
              (Fin.cast (by
                have hn' : 1 ≤ k := by omega
                rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i)) (Fin.cast (hQp hn) q)
          rw [hw]
          apply matValT (h := (show Theta1.depth + k - 1 - Theta1.depth = k - 1 by omega))
          · simp [fcval]
          · simp [fcval]
        have hbp : ∀ (hn : 1 ≤ Theta1.depth + k) (i : Fin (Theta.dim (Theta1.depth + k))),
            Theta.bias (Theta1.depth + k - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
              Theta2.bias (k - 1)
                (Fin.cast (by
                  have hn' : 1 ≤ k := by omega
                  rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i)) := by
          intro hn i
          have hlt : ¬ Theta1.depth + k - 1 < Theta1.depth := by omega
          have hne : ¬ Theta1.depth + k - 1 = Theta1.depth := by omega
          have hw : bF (Theta1.depth + k - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
              Theta2.bias (Theta1.depth + k - 1 - Theta1.depth)
                (Fin.cast (hrow (Theta1.depth + k - 1) hlt hne)
                  (Fin.cast (by rw [Nat.sub_add_cancel hn]) i)) := by
            rw [hbF]
            simp only [dif_neg hlt, dif_neg hne]
          show bF (Theta1.depth + k - 1) (Fin.cast (by rw [Nat.sub_add_cancel hn]) i) =
            Theta2.bias (k - 1)
              (Fin.cast (by
                have hn' : 1 ≤ k := by omega
                rw [Nat.sub_add_cancel hn']) (Fin.cast hQ i))
          rw [hw]
          apply biasValT (h := (show Theta1.depth + k - 1 - Theta1.depth = k - 1 by omega))
          simp [fcval]
        exact le_of_eq (statopia_math_node_4017677425_b5a12e6c Theta Theta2 (Theta1.depth + k) k
          (by omega) hkD
          (by
            refine ⟨fun h2 => ?_, fun h2 => ?_⟩
            · omega
            · omega)
          (by
            refine ⟨fun h2 => ?_, fun h2 => ?_⟩
            · omega
            · omega)
          hS hQ hQp hW hb hWp hbp)
    have first_factor : ∀ (h : ℕ → ℝ) (n : ℕ),
        (∏ k ∈ Finset.range (n + 1), h k) = h 0 * ∏ k ∈ Finset.range n, h (1 + k) := by
      intro h n
      rw [show n + 1 = 1 + n from by omega, Finset.prod_range_add h 1 n, Finset.prod_range_one]
    have split_add : ∀ (h : ℕ → ℝ) (a b : ℕ),
        (∏ j ∈ Finset.range (a + b), h j)
          = (∏ j ∈ Finset.range a, h j) * ∏ k ∈ Finset.range b, h (a + k) := by
      intro h a b
      exact Finset.prod_range_add h a b
    have hA : splitNormProduct Theta
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j)
          * (ssnpFactor Theta Theta1.depth
            * ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (1 + k))) := by
      simp only [splitNormProduct]
      rw [show Theta.depth + 1 = Theta1.depth + (Theta2.depth + 1) from by
        show Theta1.depth + Theta2.depth + 1 = Theta1.depth + (Theta2.depth + 1)
        omega]
      rw [split_add (fun j => ssnpFactor Theta j) Theta1.depth (Theta2.depth + 1)]
      rw [first_factor (fun k => ssnpFactor Theta (Theta1.depth + k)) Theta2.depth]
      simp only [Nat.add_zero]
    have hB : splitNormProduct Theta1
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
          * ssnpFactor Theta1 Theta1.depth := by
      simp only [splitNormProduct]
      rw [Finset.prod_range_succ]
    have hC : splitNormProduct Theta2
        = ssnpFactor Theta2 0 * ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (1 + k) := by
      simp only [splitNormProduct]
      rw [first_factor (fun k => ssnpFactor Theta2 k) Theta2.depth]
    rw [hA, hB, hC]
    have hP : (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j)
        = ∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact hpre j (Finset.mem_range.mp hj)
    have hQ : (∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (1 + k)))
        ≤ ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (1 + k) := by
      refine Finset.prod_le_prod (s := Finset.range Theta2.depth) ?_ ?_
      · intro k _
        exact hnn Theta (Theta1.depth + (1 + k))
      · intro k hk
        have hk' : k < Theta2.depth := Finset.mem_range.mp hk
        exact hpost (1 + k) (by omega) (by omega)
    have hPnn : 0 ≤ ∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j :=
      Finset.prod_nonneg (fun j _ => hnn Theta1 j)
    have hQnn : 0 ≤ ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (1 + k) :=
      Finset.prod_nonneg (fun k _ => hnn Theta2 (1 + k))
    calc (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta j)
          * (ssnpFactor Theta Theta1.depth
            * ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (1 + k)))
        = (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
          * (ssnpFactor Theta Theta1.depth
            * ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta (Theta1.depth + (1 + k))) := by
          rw [hP]
      _ ≤ (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
          * (ssnpFactor Theta Theta1.depth
            * ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (1 + k)) := by
          apply mul_le_mul_of_nonneg_left _ hPnn
          exact mul_le_mul_of_nonneg_left hQ (hnn Theta Theta1.depth)
      _ ≤ (∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
          * ((ssnpFactor Theta1 Theta1.depth * ssnpFactor Theta2 0)
            * ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (1 + k)) := by
          apply mul_le_mul_of_nonneg_left _ hPnn
          exact mul_le_mul_of_nonneg_right hmid hQnn
      _ = ((∏ j ∈ Finset.range Theta1.depth, ssnpFactor Theta1 j)
            * ssnpFactor Theta1 Theta1.depth)
          * (ssnpFactor Theta2 0
            * ∏ k ∈ Finset.range Theta2.depth, ssnpFactor Theta2 (1 + k)) := by
          ring
  /- @proof-region region.target-node.session.d6007706aa44e71d end -/

end
end Statlib.Imported

