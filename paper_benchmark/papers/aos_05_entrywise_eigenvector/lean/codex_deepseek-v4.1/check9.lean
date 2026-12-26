import Mathlib
#check Finset.univ_nonempty
#check Finset.univ_nonempty_iff
#check Finset.Nonempty
example {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty := by
  exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
example {n : ℕ} (hn : 0 < n) : (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨⟨0, hn⟩, Finset.mem_univ _⟩
