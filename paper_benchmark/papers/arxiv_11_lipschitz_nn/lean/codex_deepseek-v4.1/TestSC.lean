import Base
open Set BigOperators Filter MeasureTheory

namespace LipschitzNN

lemma foo {d : ℕ} {H : Fin d → ℝ} {ell : Fin d} (h : 0 < H ell) : 0 < H ell := h

example {d : ℕ} {H : Fin d → ℝ} (hHpos : ∀ k : Fin d, 0 < H k) (ell : Fin d) : True := by
  have h2 := foo (hHpos ell)
  trivial

end LipschitzNN
