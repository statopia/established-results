import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix MeasureTheory

instance instMeasurableSpaceMatrix {m n : Type*} {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

instance instOpensMeasurableSpaceMatrix {m n : Type*} [Countable m] [Countable n]
    {α : Type*} [TopologicalSpace α] [SecondCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] :
    OpensMeasurableSpace (Matrix m n α) :=
  inferInstanceAs (OpensMeasurableSpace (m → n → α))

example {n r : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => ‖M‖) := by
  exact continuous_norm.measurable

noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin r, (M i j) ^ 2)

noncomputable def norm2Inf {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => rowNorm M i)

lemma measurable_entry {n r : ℕ} (i : Fin n) (j : Fin r) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => M i j) := by
  exact (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_rowNorm {n r : ℕ} (i : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => rowNorm M i) := by
  unfold rowNorm
  refine Measurable.sqrt ?_
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (measurable_entry i j).pow_const 2

lemma measurable_norm2Inf {n r : ℕ} (hn : 0 < n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => norm2Inf hn M) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have h := Finset.measurable_sup' (s := Finset.univ)
    (f := fun i M => rowNorm M i) hne (fun i _ => measurable_rowNorm i)
  simpa [norm2Inf] using h
