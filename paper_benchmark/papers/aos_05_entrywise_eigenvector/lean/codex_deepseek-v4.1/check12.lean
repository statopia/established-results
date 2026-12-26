import Mathlib
#check Pi.norm_def
#check pi_norm_le_iff_of_nonneg
#check norm_le_pi_norm
#check Pi.norm_apply_le
example {r : ℕ} [NeZero r] (v : Fin r → ℝ) :
    ‖v‖ = Finset.univ.sup' (Finset.univ_nonempty) (fun i => |v i|) := by
  rw [Pi.norm_def]
  congrm Finset.sup' _ _
  ext i
  simp
