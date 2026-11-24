import Statlib.HighDim.MatrixAnalysis.SingularValueProperties
import Statlib.HighDim.Vocabulary.SVD
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Vocabulary
import ProverJobs.paper_fresh_20261107t172547669297z_tensor_heterogeneous.Base

open Statlib.Imported
open MeasureTheory
open scoped BigOperators

namespace Statlib.Imported
open MeasureTheory
open scoped BigOperators

set_option autoImplicit false in
theorem statopia_math_node_2748078332_d0c9637b : ∀ (m n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ)
    (s : Statlib.HighDim.Vocabulary.SVD X)
    (hsorted : ∀ i : Fin (min m n),
      s.sigma (Fin.castLE (min_le_left m n) i) (Fin.castLE (min_le_right m n) i)
        = Statlib.HighDim.Vocabulary.singularValues X i),
    ∀ t : Fin (min m n), (t : ℕ) < Matrix.rank X →
      s.sigma (Fin.castLE (min_le_left m n) t) (Fin.castLE (min_le_right m n) t) ≠ 0 := by
  /- @proof-region region.target-node.session.f07d74ebab04167e begin -/
  intro m n X s hsorted t ht
  obtain ⟨U, V, sigma, hU, hV, hdiag, hnn, hdec⟩ := s
  have hvocab : Statlib.HighDim.Vocabulary.singularValues X t
      = Statlib.HighDim.MatrixAnalysis.singularValues X t :=
    (Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary X t).symm
  rw [hsorted t, hvocab]
  intro hdt
  have hne : Nonempty (Fin m) ∨ Nonempty (Fin n) := by
    have hminpos : 0 < min m n := Nat.lt_of_le_of_lt (Nat.zero_le _) t.2
    rcases Nat.eq_zero_or_pos m with hm | hm
    · refine Or.inr ⟨⟨0, ?_⟩⟩
      rcases Nat.eq_zero_or_pos n with hn | hn
      · simp [hm, hn] at hminpos
      · exact hn
    · exact Or.inl ⟨⟨0, hm⟩⟩
  obtain ⟨-, hnonneg, hanti, -⟩ :=
    Statlib.HighDim.MatrixAnalysis.singular_value_properties X hne
  have hkey : ∀ (k : Fin (min m n)) (i : Fin m) (j : Fin n),
      (i : ℕ) = (k : ℕ) → (j : ℕ) = (k : ℕ) →
      sigma i j = Statlib.HighDim.MatrixAnalysis.singularValues X k := by
    intro k i j hi hj
    have h1 : i = Fin.castLE (min_le_left m n) k := Fin.ext (by simpa using hi)
    have h2 : j = Fin.castLE (min_le_right m n) k := Fin.ext (by simpa using hj)
    have hsk : sigma (Fin.castLE (min_le_left m n) k) (Fin.castLE (min_le_right m n) k)
        = Statlib.HighDim.Vocabulary.singularValues X k := hsorted k
    rw [h1, h2, hsk]
    exact (Statlib.HighDim.MatrixAnalysis.singularValues_eq_vocabulary X k).symm
  have hzero_ge : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → (t : ℕ) ≤ (j : ℕ) →
      sigma i j = 0 := by
    intro i j hval hge
    have hilt : i.1 < min m n := by omega
    have htk : (t : ℕ) ≤ i.1 := by rw [hval]; exact hge
    have hzero_k : Statlib.HighDim.MatrixAnalysis.singularValues X ⟨i.1, hilt⟩ = 0 := by
      have hmono : Statlib.HighDim.MatrixAnalysis.singularValues X ⟨i.1, hilt⟩
          ≤ Statlib.HighDim.MatrixAnalysis.singularValues X t :=
        hanti (i := t) (j := ⟨i.1, hilt⟩) htk
      rw [hdt] at hmono
      exact le_antisymm hmono (hnonneg ⟨i.1, hilt⟩)
    have hstep : sigma i j = Statlib.HighDim.MatrixAnalysis.singularValues X ⟨i.1, hilt⟩ :=
      hkey ⟨i.1, hilt⟩ i j (by rfl) hval.symm
    rw [hstep, hzero_k]
  set P : Matrix (Fin m) (Fin t) ℝ :=
    fun i s => sigma i (Fin.castLE (min_le_right m n) ⟨s.1, lt_trans s.2 t.2⟩) with hP
  set Q : Matrix (Fin t) (Fin n) ℝ :=
    fun s j => if (j : ℕ) = (s : ℕ) then (1 : ℝ) else 0 with hQ
  have hfactor : sigma = P * Q := by
    ext i j
    simp only [Matrix.mul_apply]
    by_cases hjt : (j : ℕ) < (t : ℕ)
    · have harg : Fin.castLE (min_le_right m n) ⟨j.1, lt_trans hjt t.2⟩ = j := Fin.ext rfl
      have hsingle : (∑ s : Fin t, P i s * Q s j) = P i ⟨j.1, hjt⟩ * Q ⟨j.1, hjt⟩ j := by
        apply Finset.sum_eq_single
        · intro b _ hb
          have hne2 : (j : ℕ) ≠ (b : ℕ) := by
            intro h
            exact hb (Fin.ext (by simpa using h.symm))
          rw [hP, hQ]
          simp [hne2]
        · intro h
          exact absurd (Finset.mem_univ _) h
      have hPQ : P i ⟨j.1, hjt⟩ * Q ⟨j.1, hjt⟩ j = sigma i j := by
        rw [hP, hQ]
        simp [harg]
      rw [hsingle, hPQ]
    · have hsum0 : (∑ s : Fin t, P i s * Q s j) = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        have hne2 : (j : ℕ) ≠ (b : ℕ) := by
          have hb2 : (b : ℕ) < (t : ℕ) := b.2
          omega
        rw [hP, hQ]
        simp [hne2]
      rw [hsum0]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · exact hzero_ge i j hij (by omega)
      · exact hdiag i j hij
  have h3 : Matrix.rank P ≤ (t : ℕ) := by
    simpa using Matrix.rank_le_card_width P
  have hrankX : Matrix.rank X ≤ (t : ℕ) := by
    have h1 : Matrix.rank X ≤ Matrix.rank sigma := by
      rw [hdec]
      calc Matrix.rank (U * sigma * V.transpose) ≤ Matrix.rank (U * sigma) :=
            Matrix.rank_mul_le_left (U * sigma) V.transpose
        _ ≤ Matrix.rank sigma := Matrix.rank_mul_le_right U sigma
    have h2 : Matrix.rank sigma ≤ Matrix.rank P := by
      rw [hfactor]
      exact Matrix.rank_mul_le_left P Q
    exact le_trans h1 (le_trans h2 h3)
  omega
  /- @proof-region region.target-node.session.f07d74ebab04167e end -/

end Statlib.Imported
