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

lemma measurable_entry {n r : ℕ} (i : Fin n) (j : Fin r) :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => M i j) :=
  (measurable_pi_apply (π := fun _ : Fin r => ℝ) j).comp
    (measurable_pi_apply (π := fun _ : Fin n => Fin r → ℝ) i)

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
  exact Finset.measurable_sup' _ (fun i _ => measurable_rowNorm i)

#synth NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ)
#synth Norm (Matrix (Fin 3) (Fin 3) ℝ)

lemma measurable_opNorm {n r : ℕ} :
    Measurable (fun M : Matrix (Fin n) (Fin r) ℝ => ‖M‖) := by
  exact continuous_norm.measurable

lemma measurable_rowColBlock {n : ℕ} (m : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℝ => rowColBlock M m) := by
  -- placeholder
  sorry
