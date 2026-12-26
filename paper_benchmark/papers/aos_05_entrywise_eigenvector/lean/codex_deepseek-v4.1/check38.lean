import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix MeasureTheory

instance instMeasurableSpaceMatrix {m n : Type*} {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs (MeasurableSpace (m → n → α))

instance instOpensMeasurableSpaceMatrix {m n : Type*} [Countable m] [Countable n]
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] :
    OpensMeasurableSpace (Matrix m n α) :=
  inferInstanceAs (OpensMeasurableSpace (m → n → α))

#check @measurable_pi_apply
#synth OpensMeasurableSpace (Matrix (Fin 3) (Fin 3) ℝ)

noncomputable def rowNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) (i : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin r, (M i j) ^ 2)

noncomputable def norm2Inf {n : ℕ} (hn : 0 < n) (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => rowNorm M i)

noncomputable def frobNorm {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin r, (M i j) ^ 2)

lemma measurable_entry {n r : ℕ} (i : Fin n) (j : Fin r) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => M i j) := by
  exact (measurable_pi_apply j).comp (measurable_pi_apply i)

lemma measurable_rowNorm {n r : ℕ} (i : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => rowNorm M i) := by
  unfold rowNorm
  refine Measurable.sqrt ?_
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (measurable_entry i j).pow_const 2

lemma measurable_frobNorm {n r : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => frobNorm M) := by
  unfold frobNorm
  refine Measurable.sqrt ?_
  refine Finset.measurable_sum _ (fun i _ => ?_)
  refine Finset.measurable_sum _ (fun j _ => ?_)
  exact (measurable_entry i j).pow_const 2

lemma measurable_norm2Inf {n r : ℕ} (hn : 0 < n) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => norm2Inf hn M) := by
  unfold norm2Inf
  convert Finset.measurable_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (f := fun i M => rowNorm M i) (fun i _ => measurable_rowNorm i) using 1
  · ext M
    rfl

lemma continuous_frobNorm {n r : ℕ} :
    Continuous (fun M : Matrix (Fin n) (Fin r) ℝ => frobNorm M) := by
  unfold frobNorm
  refine Continuous.sqrt ?_
  refine continuous_finset_sum _ (fun i _ => ?_)
  refine continuous_finset_sum _ (fun j _ => ?_)
  exact (continuous_apply_apply i j).pow 2

example {n r : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => ‖M‖) := by
  exact continuous_norm.measurable
