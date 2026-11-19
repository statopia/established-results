import Lean
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Vocabulary
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.Base
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_2982512821_a5a355ea_89063ed7
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3436995442_703fef74_d416e31d
import ProverJobs.job_paper_5a2a9ed20cb24557815b594d27203e7e.ProvedNodes.Node_3715410128_4891d404_b332cb72

namespace PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FNN))
open _root_.PaperProofTasks.job_paper_5a2a9ed20cb24557815b594d27203e7e.Statlib.Imported.FNN

noncomputable section
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_4189423890_111f42e6 : ∀ (D : ℕ) (hD : 1 ≤ D) (Θ : FNN)
    (hH : Θ.H = D)
    (hp0 : Θ.p 0 = 1)
    (hp : ∀ i : ℕ, 1 ≤ i → i ≤ D → Θ.p i = 3)
    (hpD : Θ.p (D + 1) = 1)
    (hpl : ∀ ℓ : ℕ, D + 1 ≤ ℓ → Θ.p ℓ = 1)
    (hW0 : ∀ (i : Fin (Θ.p 1)) (j : Fin (Θ.p 0)),
      Θ.W 0 i j =
        (if (i : ℕ) = 0 then (1 : ℝ) else if (i : ℕ) = 1 then (-1 : ℝ) else 1))
    (hb0 : ∀ (i : Fin (Θ.p 1)),
      Θ.b 0 i =
        (if (i : ℕ) = 0 then (-1 / 2 : ℝ) else if (i : ℕ) = 1 then (1 / 2 : ℝ) else 0))
    (hW : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 →
      ∀ (i : Fin (Θ.p (ℓ + 1))) (j : Fin (Θ.p ℓ)),
      Θ.W ℓ i j =
        (if (i : ℕ) = 0 then
          (if (j : ℕ) = 0 then (-1 : ℝ) else if (j : ℕ) = 1 then (-1 : ℝ) else 0)
        else if (i : ℕ) = 1 then
          (if (j : ℕ) = 0 then (1 : ℝ) else if (j : ℕ) = 1 then (1 : ℝ) else 0)
        else
          (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ))
           else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(ℓ : ℤ)) else 1)))
    (hb : ∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ D - 1 → ∀ (i : Fin (Θ.p (ℓ + 1))),
      Θ.b ℓ i =
        (if (i : ℕ) = 0 then (2 : ℝ) ^ (-(ℓ : ℤ)) / 2
         else if (i : ℕ) = 1 then -((2 : ℝ) ^ (-(ℓ : ℤ)) / 2)
         else -((2 : ℝ) ^ (-(ℓ : ℤ))) ^ 2))
    (hWD : ∀ (i : Fin (Θ.p (D + 1))) (j : Fin (Θ.p D)),
      Θ.W D i j =
        (if (j : ℕ) = 0 then (2 : ℝ) ^ (-(D : ℤ))
         else if (j : ℕ) = 1 then (2 : ℝ) ^ (-(D : ℤ)) else 1))
    (hbD : ∀ (i : Fin (Θ.p (D + 1))), Θ.b D i = -((2 : ℝ) ^ (-(D : ℤ))) ^ 2)
    (hple : ∀ ℓ : ℕ, ℓ ≤ D + 1 → Θ.p ℓ ≤ 3),
    Θ.RealizesOn (dyadicInterp D) := by
  /- @proof-region region.target-node.session.61a544dc2aa5f8c8 begin -/
  intro D hD Θ hH hp0 hp hpD hpl hW0 hb0 hW hb hWD hbD hple
  subst D
  intro x hx i
  set X : Fin (Θ.p 0) → ℝ := fun _ => x with hXdef
  have hr : ∀ t : ℝ, relu t + relu (-t) = |t| := by
    intro t
    unfold relu
    rw [abs_eq_max_neg]
    rcases le_total 0 t with ht | ht
    · rw [max_eq_left ht, max_eq_right (by linarith), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right ht, max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
  set a : ℕ → ℝ := fun n => (2 : ℝ) ^ (-(n : ℤ)) with hadef
  have ha1 : a 1 = (1 / 2 : ℝ) := by
    rw [hadef]
    norm_num
  have hasucc : ∀ n : ℕ, a (n + 1) = a n / 2 := by
    intro n
    rw [hadef]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show -((n : ℤ) + 1) = -(n : ℤ) + (-1) by ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]
  set z : ℕ → ℝ := fun n =>
      (2 : ℝ) ^ (-(n : ℤ)) *
        (if Even (Nat.floor (x * (2 : ℝ) ^ n)) then
          x * (2 : ℝ) ^ n - (Nat.floor (x * (2 : ℝ) ^ n) : ℝ)
        else 1 - (x * (2 : ℝ) ^ n - (Nat.floor (x * (2 : ℝ) ^ n) : ℝ))) with hzdef
  have hcast : ∀ n : ℕ, (2 : ℝ) ^ (-((n : ℤ) + 1)) = a (n + 1) := by
    intro n
    rw [hadef]
    simp only [Nat.cast_add, Nat.cast_one]
  have hzf : ∀ n : ℕ, 1 ≤ n → 0 ≤ z n ∧ z n ≤ a n ∧
      z (n + 1) = a (n + 1) - |z n - a (n + 1)| ∧
      dyadicInterp (n - 1) x - dyadicInterp n x = a n * z n := by
    intro n hn
    obtain ⟨e1, e2, e3, e4, -⟩ := statopia_math_node_3715410128_4891d404 n x hn hx
    exact ⟨e1, e2, by rw [← hcast n]; exact e3, e4⟩
  have hz1 : z 1 = (1 / 2 : ℝ) - |x - 1 / 2| := by
    rw [hzdef]
    simp only [pow_one, Nat.cast_one,
      show (2 : ℝ) ^ (-(1 : ℤ)) = 1 / 2 by norm_num]
    set j : ℕ := Nat.floor (x * 2) with hjdef
    have ht0 : (0 : ℝ) ≤ x * 2 := by linarith [hx.1]
    have ht2 : x * 2 ≤ 2 := by linarith [hx.2]
    have hjt : (j : ℝ) ≤ x * 2 := by
      rw [hjdef]
      exact Nat.floor_le ht0
    have htj : x * 2 < (j : ℝ) + 1 := by
      rw [hjdef]
      exact Nat.lt_floor_add_one _
    have hjle : j ≤ 2 := by
      have h2 : (j : ℝ) ≤ 2 := by linarith
      exact_mod_cast h2
    interval_cases j <;> push_cast at hjt htj
    · have hev : Even 0 := ⟨0, rfl⟩
      rw [if_pos hev]
      have hneg : x - 1 / 2 < 0 := by linarith
      rw [abs_of_neg hneg]
      push_cast
      linarith
    · have hev : ¬ Even 1 := by rintro ⟨k, hk⟩; omega
      rw [if_neg hev]
      have hpos : 0 ≤ x - 1 / 2 := by linarith
      rw [abs_of_nonneg hpos]
      push_cast
      linarith
    · have hev : Even 2 := ⟨1, rfl⟩
      rw [if_pos hev]
      have hpos : 0 ≤ x - 1 / 2 := by linarith
      rw [abs_of_nonneg hpos]
      push_cast
      linarith
  have sum1 : ∀ (m : ℕ) (hm : m = 1) (F : Fin m → ℝ), ∑ j : Fin m, F j = F ⟨0, by omega⟩ := by
    intro m hm F
    subst m
    rw [Fin.sum_univ_one]
    exact congrArg F (Fin.ext (by simp))
  have sum3 : ∀ (m : ℕ) (hm : m = 3) (F : Fin m → ℝ),
      ∑ j : Fin m, F j = F ⟨0, by omega⟩ + F ⟨1, by omega⟩ + F ⟨2, by omega⟩ := by
    intro m hm F
    subst m
    rw [Fin.sum_univ_three]
    have e0 : ((0 : Fin 3)) = ⟨0, by omega⟩ := Fin.ext (by simp)
    have e1 : ((1 : Fin 3)) = ⟨1, by omega⟩ := Fin.ext (by simp)
    have e2 : ((2 : Fin 3)) = ⟨2, by omega⟩ := Fin.ext (by simp)
    rw [e0, e1, e2]
  have hbase : ∀ (h : Θ.p 1 = 3),
      evalAux Θ 1 X ⟨0, by omega⟩ + evalAux Θ 1 X ⟨1, by omega⟩ = a 1 - z 1 ∧
      evalAux Θ 1 X ⟨2, by omega⟩ = dyadicInterp (1 - 1) x := by
    intro h
    have hp01 : Θ.p (0 + 1) = 3 := h
    have w0 : Θ.W 0 ⟨0, by omega⟩ ⟨0, by omega⟩ = (1 : ℝ) := by simp [hW0]
    have w1 : Θ.W 0 ⟨1, by omega⟩ ⟨0, by omega⟩ = (-1 : ℝ) := by simp [hW0]
    have w2 : Θ.W 0 ⟨2, by omega⟩ ⟨0, by omega⟩ = (1 : ℝ) := by simp [hW0]
    have b0 : Θ.b 0 ⟨0, by omega⟩ = (-1 / 2 : ℝ) := by simp [hb0]
    have b1 : Θ.b 0 ⟨1, by omega⟩ = (1 / 2 : ℝ) := by simp [hb0]
    have b2 : Θ.b 0 ⟨2, by omega⟩ = (0 : ℝ) := by simp [hb0]
    have hz0 : evalAux Θ 0 X ⟨0, by omega⟩ = x := rfl
    have k0 : evalAux Θ 1 X ⟨0, by omega⟩
        = relu ((∑ j : Fin (Θ.p 0), Θ.W 0 ⟨0, by omega⟩ j * evalAux Θ 0 X j) + Θ.b 0 ⟨0, by omega⟩) := rfl
    have k1 : evalAux Θ 1 X ⟨1, by omega⟩
        = relu ((∑ j : Fin (Θ.p 0), Θ.W 0 ⟨1, by omega⟩ j * evalAux Θ 0 X j) + Θ.b 0 ⟨1, by omega⟩) := rfl
    have k2 : evalAux Θ 1 X ⟨2, by omega⟩
        = relu ((∑ j : Fin (Θ.p 0), Θ.W 0 ⟨2, by omega⟩ j * evalAux Θ 0 X j) + Θ.b 0 ⟨2, by omega⟩) := rfl
    have e0 : evalAux Θ 1 X ⟨0, by omega⟩ = relu (x - 1 / 2) := by
      rw [k0, sum1 (Θ.p 0) hp0 (fun j => Θ.W 0 ⟨0, by omega⟩ j * evalAux Θ 0 X j), w0, hz0, b0]
      ring_nf
    have e1 : evalAux Θ 1 X ⟨1, by omega⟩ = relu (1 / 2 - x) := by
      rw [k1, sum1 (Θ.p 0) hp0 (fun j => Θ.W 0 ⟨1, by omega⟩ j * evalAux Θ 0 X j), w1, hz0, b1]
      ring_nf
    have e2 : evalAux Θ 1 X ⟨2, by omega⟩ = x := by
      rw [k2, sum1 (Θ.p 0) hp0 (fun j => Θ.W 0 ⟨2, by omega⟩ j * evalAux Θ 0 X j), w2, hz0, b2]
      rw [show (1 : ℝ) * x + 0 = x by ring, relu, max_eq_left hx.1]
    constructor
    · rw [e0, e1]
      rw [show relu (1 / 2 - x) = relu (-(x - 1 / 2)) from by
        rw [show (1 : ℝ) / 2 - x = -(x - 1 / 2) by ring]]
      rw [hr (x - 1 / 2), hz1, ha1]
      ring
    · rw [e2]
      rfl
  have hstep : ∀ (n : ℕ) (hn0 : 1 ≤ n) (hle : n ≤ Θ.H - 1) (hpn : Θ.p n = 3) (hpn1 : Θ.p (n + 1) = 3),
      (evalAux Θ n X ⟨0, by omega⟩ + evalAux Θ n X ⟨1, by omega⟩ = a n - z n ∧
        evalAux Θ n X ⟨2, by omega⟩ = dyadicInterp (n - 1) x) →
      (evalAux Θ (n + 1) X ⟨0, by omega⟩ + evalAux Θ (n + 1) X ⟨1, by omega⟩ = a (n + 1) - z (n + 1) ∧
        evalAux Θ (n + 1) X ⟨2, by omega⟩ = dyadicInterp ((n + 1) - 1) x) := by
    intro n hn0 hle hpn hpn1 hprev
    obtain ⟨hs, h3h⟩ := hprev
    have hA : a (n + 1) = a n / 2 := hasucc n
    have hfold : z (n + 1) = a (n + 1) - |z n - a (n + 1)| := (hzf n hn0).2.2.1
    have hdiff : dyadicInterp (n - 1) x - dyadicInterp n x = a n * z n := (hzf n hn0).2.2.2
    have w00 : Θ.W n ⟨0, by omega⟩ ⟨0, by omega⟩ = (-1 : ℝ) := by simp [hW n hn0 hle]
    have w01 : Θ.W n ⟨0, by omega⟩ ⟨1, by omega⟩ = (-1 : ℝ) := by simp [hW n hn0 hle]
    have w02 : Θ.W n ⟨0, by omega⟩ ⟨2, by omega⟩ = (0 : ℝ) := by simp [hW n hn0 hle]
    have w10 : Θ.W n ⟨1, by omega⟩ ⟨0, by omega⟩ = (1 : ℝ) := by simp [hW n hn0 hle]
    have w11 : Θ.W n ⟨1, by omega⟩ ⟨1, by omega⟩ = (1 : ℝ) := by simp [hW n hn0 hle]
    have w12 : Θ.W n ⟨1, by omega⟩ ⟨2, by omega⟩ = (0 : ℝ) := by simp [hW n hn0 hle]
    have w20 : Θ.W n ⟨2, by omega⟩ ⟨0, by omega⟩ = a n := by simp [hW n hn0 hle, hadef]
    have w21 : Θ.W n ⟨2, by omega⟩ ⟨1, by omega⟩ = a n := by simp [hW n hn0 hle, hadef]
    have w22 : Θ.W n ⟨2, by omega⟩ ⟨2, by omega⟩ = (1 : ℝ) := by simp [hW n hn0 hle]
    have bb0 : Θ.b n ⟨0, by omega⟩ = a n / 2 := by simp [hb n hn0 hle, hadef]
    have bb1 : Θ.b n ⟨1, by omega⟩ = -(a n / 2) := by simp [hb n hn0 hle, hadef]
    have bb2 : Θ.b n ⟨2, by omega⟩ = -(a n) ^ 2 := by simp [hb n hn0 hle, hadef]
    have p0u : evalAux Θ (n + 1) X ⟨0, by omega⟩
        = relu ((∑ j : Fin (Θ.p n), Θ.W n ⟨0, by omega⟩ j * evalAux Θ n X j) + Θ.b n ⟨0, by omega⟩) := rfl
    have p1u : evalAux Θ (n + 1) X ⟨1, by omega⟩
        = relu ((∑ j : Fin (Θ.p n), Θ.W n ⟨1, by omega⟩ j * evalAux Θ n X j) + Θ.b n ⟨1, by omega⟩) := rfl
    have p2u : evalAux Θ (n + 1) X ⟨2, by omega⟩
        = relu ((∑ j : Fin (Θ.p n), Θ.W n ⟨2, by omega⟩ j * evalAux Θ n X j) + Θ.b n ⟨2, by omega⟩) := rfl
    have p0 : evalAux Θ (n + 1) X ⟨0, by omega⟩ = relu (z n - a (n + 1)) := by
      rw [p0u, sum3 (Θ.p n) hpn (fun j => Θ.W n ⟨0, by omega⟩ j * evalAux Θ n X j),
        w00, w01, w02, bb0]
      congr 1
      linarith [hs, hA]
    have p1 : evalAux Θ (n + 1) X ⟨1, by omega⟩ = relu (a (n + 1) - z n) := by
      rw [p1u, sum3 (Θ.p n) hpn (fun j => Θ.W n ⟨1, by omega⟩ j * evalAux Θ n X j),
        w10, w11, w12, bb1]
      congr 1
      linarith [hs, hA]
    have p2 : evalAux Θ (n + 1) X ⟨2, by omega⟩ = relu (dyadicInterp n x) := by
      rw [p2u, sum3 (Θ.p n) hpn (fun j => Θ.W n ⟨2, by omega⟩ j * evalAux Θ n X j),
        w20, w21, w22, bb2]
      congr 1
      have h1 : a n * evalAux Θ n X ⟨0, by omega⟩ + a n * evalAux Θ n X ⟨1, by omega⟩
          + 1 * evalAux Θ n X ⟨2, by omega⟩ + -a n ^ 2
          = a n * (evalAux Θ n X ⟨0, by omega⟩ + evalAux Θ n X ⟨1, by omega⟩)
            + evalAux Θ n X ⟨2, by omega⟩ - a n ^ 2 := by ring
      rw [h1, hs, h3h]
      have h2 : a n * (a n - z n) = a n ^ 2 - a n * z n := by ring
      rw [h2]
      have h3 : a n * z n = dyadicInterp (n - 1) x - dyadicInterp n x := by linarith [hdiff]
      rw [h3]
      ring
    refine ⟨?_, ?_⟩
    · rw [p0, p1]
      rw [show relu (a (n + 1) - z n) = relu (-(z n - a (n + 1))) from by
        rw [show a (n + 1) - z n = -(z n - a (n + 1)) by ring]]
      rw [hr (z n - a (n + 1))]
      linarith [hfold]
    · rw [p2, relu, max_eq_left (le_trans (sq_nonneg x) (statopia_math_node_2982512821_a5a355ea n x hx).2.2.2.1)]
      rfl
  have key : ∀ m : ℕ, 1 ≤ m → m ≤ Θ.H → ∀ h : Θ.p m = 3,
      evalAux Θ m X ⟨0, by omega⟩ + evalAux Θ m X ⟨1, by omega⟩ = a m - z m ∧
      evalAux Θ m X ⟨2, by omega⟩ = dyadicInterp (m - 1) x := by
    intro m
    induction m with
    | zero =>
      intro h1 _ _
      omega
    | succ n ih =>
      intro hn1 hnD h
      have hnD1 : n + 1 ≤ Θ.H := hnD
      have hpn1 : Θ.p (n + 1) = 3 := h
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        exact hbase h
      · have hD1 : n ≤ Θ.H - 1 := by omega
        have hpn : Θ.p n = 3 := hp n hn (by omega)
        exact hstep n hn hD1 hpn hpn1 (ih hn (by omega) hpn)
  have hpD3 : Θ.p Θ.H = 3 := hp Θ.H hD le_rfl
  have heval : Θ.eval X i
      = (∑ j : Fin (Θ.p Θ.H), Θ.W Θ.H i j * evalAux Θ Θ.H X j) + Θ.b Θ.H i := rfl
  have wD0 : Θ.W Θ.H i ⟨0, by omega⟩ = a Θ.H := by simp [hWD i, hadef]
  have wD1 : Θ.W Θ.H i ⟨1, by omega⟩ = a Θ.H := by simp [hWD i, hadef]
  have wD2 : Θ.W Θ.H i ⟨2, by omega⟩ = (1 : ℝ) := by simp [hWD i]
  have hbDi : Θ.b Θ.H i = -a Θ.H ^ 2 := hbD i
  have hsumD : (∑ j : Fin (Θ.p Θ.H), Θ.W Θ.H i j * evalAux Θ Θ.H X j)
      = a Θ.H * (evalAux Θ Θ.H X ⟨0, by omega⟩ + evalAux Θ Θ.H X ⟨1, by omega⟩)
        + evalAux Θ Θ.H X ⟨2, by omega⟩ := by
    rw [sum3 (Θ.p Θ.H) hpD3 (fun j => Θ.W Θ.H i j * evalAux Θ Θ.H X j), wD0, wD1, wD2]
    ring
  obtain ⟨hk1, hk2⟩ := key Θ.H hD le_rfl (hp Θ.H hD le_rfl)
  have hdy : dyadicInterp (Θ.H - 1) x - dyadicInterp Θ.H x = a Θ.H * z Θ.H := (hzf Θ.H hD).2.2.2
  rw [heval, hsumD, hk1, hk2, hbDi]
  have h1 : a Θ.H * (a Θ.H - z Θ.H) = a Θ.H ^ 2 - a Θ.H * z Θ.H := by ring
  rw [h1]
  have h2 : a Θ.H * z Θ.H = dyadicInterp (Θ.H - 1) x - dyadicInterp Θ.H x := by linarith [hdy]
  rw [h2]
  ring
  /- @proof-region region.target-node.session.61a544dc2aa5f8c8 end -/

end Statlib.Imported
end

