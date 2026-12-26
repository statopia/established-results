import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix MeasureTheory ProbabilityTheory

instance instMeasurableSpaceMatrix {m n : Type*} {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin r, (M i j) ^ 2)

noncomputable def norm2Inf {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => rowNorm M i)

noncomputable def frobNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2)

example {n r : ℕ} (i : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => rowNorm M i) := by
  unfold rowNorm
  measurability

example {n r : ℕ} (hn : 0 < n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => norm2Inf hn M) := by
  unfold norm2Inf
  measurability

example {n r : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => frobNorm M) := by
  unfold frobNorm
  measurability

example {n r : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => ‖M‖) := by
  measurability

example {n : ℕ} (m : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ => fun i j => if i = m ∨ j = m then M i j else 0) := by
  measurability

example {n : ℕ} (m : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ => fun i j => if i = m ∨ j = m then (0:ℝ) else M i j) := by
  measurability

example {n r s : ℕ} :
    Measurable (fun p : Matrix (Fin n) (Fin r) ℝ × Matrix (Fin r) (Fin s) ℝ => p.1 * p.2) := by
  measurability

#check @MeasureTheory.ofReal_measureReal
#check @MeasureTheory.Measure.measureReal_def
