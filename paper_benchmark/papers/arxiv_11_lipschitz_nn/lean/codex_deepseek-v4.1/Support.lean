import Base

open scoped Matrix.Norms.L2Operator
open Set BigOperators

namespace LipschitzNN

lemma Finset.sup'_proof_irrel {α β : Type*} [SemilatticeSup α] (s : Finset β)
    (h1 h2 : s.Nonempty) (f : β → α) :
    s.sup' h1 f = s.sup' h2 f := rfl

lemma Finset.inf'_proof_irrel {α β : Type*} [SemilatticeInf α] (s : Finset β)
    (h1 h2 : s.Nonempty) (f : β → α) :
    s.inf' h1 f = s.inf' h2 f := rfl

namespace Layer

lemma layerFactor_proof_irrel {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (prev : Finset (Finset (Fin n))) (h1 h2 : prev.Nonempty) :
    layerFactor A b prev h1 = layerFactor A b prev h2 := rfl

end Layer

namespace Net

lemma ssnppAux_proof_irrel {n m : ℕ} (net : Net n m)
    (prev : Finset (Finset (Fin n))) (h1 h2 : prev.Nonempty) :
    ssnppAux net prev h1 = ssnppAux net prev h2 := rfl

lemma ssnpp_eq_ssnppAux {n : ℕ} (net : Net n 1) (prev : Finset (Finset (Fin n)))
    (hprev : prev.Nonempty) (huniv : prev = {Finset.univ}) :
    ssnpp net = ssnppAux net prev hprev := by
  subst huniv
  simp only [ssnpp]

end Net

end LipschitzNN
