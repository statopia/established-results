import Mathlib

open scoped Matrix.Norms.L2Operator
open Set BigOperators

namespace LipschitzNN

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev V (d : ℕ) := E d

/-- The unit cube in `d` dimensions. -/
def cube (d : ℕ) : Set (E d) := {x | ∀ i : Fin d, 0 ≤ x.ofLp i ∧ x.ofLp i ≤ 1}

lemma zero_mem_cube (d : ℕ) : (0 : E d) ∈ cube d := by
  intro i
  simp [cube]

lemma cube_convex (d : ℕ) : Convex ℝ (cube d) := by
  intro x hx y hy a b ha hb hab
  intro i
  simp only [cube, Set.mem_setOf_eq] at hx hy ⊢
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  simp only [smul_eq_mul]
  constructor
  · nlinarith [hx i |>.1, hy i |>.1, ha, hb]
  · nlinarith [hx i |>.2, hy i |>.2, ha, hb]

/-- Coordinate unit vector. -/
noncomputable def coord (d : ℕ) (i : Fin d) : E d := EuclideanSpace.single i 1

/-- A partial derivative indexed by a word of coordinate directions. -/
noncomputable def partialDerivWithin {d k : ℕ} (w : Fin k → Fin d)
    (f : E d → ℝ) (x : E d) : ℝ :=
  iteratedFDerivWithin ℝ k f (cube d) x (fun j => coord d (w j))

/-- Number of full derivatives in the Hölder class. -/
noncomputable def holderOrder (s : ℝ) : ℕ := Nat.ceil s - 1

/-- The remainder exponent in the Hölder class. -/
noncomputable def holderExp (s : ℝ) : ℝ := s - (holderOrder s : ℝ)

/-- Membership in the classical `C^{s}` Hölder ball on `[0,1]^d`. -/
noncomputable def InHolder (d : ℕ) (s B : ℝ) (f : E d → ℝ) : Prop :=
  0 ≤ B ∧ ContDiffOn ℝ (holderOrder s) f (cube d) ∧
    (∀ k : ℕ, k ≤ holderOrder s → ∀ w : Fin k → Fin d,
      ∀ x ∈ cube d, |partialDerivWithin w f x| ≤ B) ∧
    (∀ w : Fin (holderOrder s) → Fin d,
      ∀ x ∈ cube d, ∀ y ∈ cube d, x ≠ y →
        |partialDerivWithin w f x - partialDerivWithin w f y| ≤
          B * ‖x - y‖ ^ holderExp s)

lemma inHolder_abs_le {d : ℕ} {s B : ℝ} {f : E d → ℝ}
    (hf : InHolder d s B f) {x : E d} (hx : x ∈ cube d) : |f x| ≤ B := by
  have h := hf.2.2.1 0 (Nat.zero_le _) (Fin.elim0 : Fin 0 → Fin d) x hx
  simpa [partialDerivWithin] using h

/-- A ReLU network layer. -/
structure Layer (m n : ℕ) where
  W : Matrix (Fin m) (Fin n) ℝ
  b : Fin m → ℝ

namespace Layer

def apply {m n : ℕ} (L : Layer m n) (x : Fin n → ℝ) : Fin m → ℝ :=
  L.W.mulVec x + L.b

end Layer

def reluVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max (x i) 0

/-- A ReLU network with variable layer widths, matching the paper's FNN class. -/
inductive Net : ℕ → ℕ → Type
  | affine {n m : ℕ} (L : Layer m n) : Net n m
  | relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) : Net n k

namespace Net

def depth {n m : ℕ} : Net n m → ℕ
  | .affine _ => 0
  | .relu _ rest => rest.depth + 1

def width {n m : ℕ} : Net n m → ℕ
  | .affine _ => max n m
  | .relu _ rest => max n rest.width

def evalVec {n m : ℕ} : Net n m → (Fin n → ℝ) → (Fin m → ℝ)
  | .affine L, x => L.apply x
  | .relu L rest, x => evalVec rest (reluVec (L.apply x))

def eval {d : ℕ} (net : Net d 1) (x : E d) : ℝ :=
  evalVec net (fun i => x i) 0

lemma depth_pos_of_relu {n m k : ℕ} (L : Layer m n) (rest : Net m k) :
    0 < (Net.relu L rest).depth := by
  simp [depth]

lemma width_pos {n m : ℕ} (net : Net n m) (h : 0 < n ∨ 0 < m) : 0 < net.width := by
  cases net with
  | affine L =>
      simp only [width]
      rcases h with hn | hm
      · have : n ≤ max n m := le_max_left n m
        omega
      · have : m ≤ max n m := le_max_right n m
        omega
  | relu L rest =>
      have hr : 0 < n ∨ 0 < rest.width := by
        rcases h with hn | hm
        · exact Or.inl hn
        · exact Or.inr (width_pos rest (Or.inr hm))
      simp only [width]
      rcases hr with hn | hrw
      · have : n ≤ max n rest.width := le_max_left n rest.width
        omega
      · have : rest.width ≤ max n rest.width := le_max_right n rest.width
        omega

end Net

/-- Two affine rows are opposite if their linear and bias parts are negatives. -/
def OppositeRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (i j : Fin m) : Prop :=
  A i = -A j ∧ b i = -b j

/-- A row set is admissible when it contains no opposite affine row pair. -/
def Admissible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ OppositeRow A b i j

noncomputable def admissibleSets {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Finset (Finset (Fin m)) := by
  classical
  exact Finset.univ.filter (fun S : Finset (Fin m) => Admissible A b S)

lemma empty_admissible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : Admissible A b ∅ := by
  simp [Admissible]

lemma admissibleSets_nonempty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : (admissibleSets A b).Nonempty := by
  refine ⟨∅, ?_⟩
  simp [admissibleSets, empty_admissible]

lemma singleton_univ_nonempty (n : ℕ) :
    ({Finset.univ} : Finset (Finset (Fin n))).Nonempty := by
  simp

/-- Operator norm of the submatrix selected by two row and column sets. -/
noncomputable def submatrixNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin m)) (T : Finset (Fin n)) : ℝ :=
  ‖A.submatrix (fun i : {i // i ∈ S} => i.1) (fun j : {j // j ∈ T} => j.1)‖

/-- One-layer SSNP factor. -/
noncomputable def layerFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (prev : Finset (Finset (Fin n))) (hprev : prev.Nonempty) : ℝ :=
  let cur := admissibleSets A b
  let vals := (cur.product prev).image (fun ST => submatrixNorm A ST.1 ST.2)
  have hvals : vals.Nonempty := by
    obtain ⟨T, hT⟩ := hprev
    have hcur : cur.Nonempty := admissibleSets_nonempty A b
    obtain ⟨S, hS⟩ := hcur
    exact ⟨submatrixNorm A S T, Finset.mem_image.mpr ⟨(S, T), Finset.mem_product.mpr ⟨hS, hT⟩, rfl⟩⟩
  vals.sup' hvals id

namespace Net

/-- Recursive split spectral norm product from a given input active-set family. -/
noncomputable def ssnppAux : {n m : ℕ} → Net n m →
    (prev : Finset (Finset (Fin n))) → prev.Nonempty → ℝ
  | _, _, .affine L, prev, hprev => layerFactor L.W L.b prev hprev
  | _, _, .relu L rest, prev, hprev =>
      layerFactor L.W L.b prev hprev *
        ssnppAux rest (admissibleSets L.W L.b) (admissibleSets_nonempty L.W L.b)

/-- The split spectral norm product of a network. -/
noncomputable def ssnpp {d : ℕ} (net : Net d 1) : ℝ :=
  ssnppAux net {Finset.univ} (singleton_univ_nonempty d)

end Net

/-- Membership in the split-spectral-norm-constrained network class. -/
noncomputable def InSSNN (d L W : ℕ) (G : ℝ) (f : E d → ℝ) : Prop :=
  ∃ net : Net d 1, net.depth = L ∧ net.width ≤ W ∧
    Net.ssnpp net ≤ G ∧ ∀ x ∈ cube d, Net.eval net x = f x

end LipschitzNN
