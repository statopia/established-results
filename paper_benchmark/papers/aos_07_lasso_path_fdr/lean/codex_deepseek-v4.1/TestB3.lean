import AppendixB3

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

namespace LassoFDR
noncomputable section

lemma continuous_matVec_pair_test {n p : ℕ} :
    Continuous (fun q : Mat n p × Vec p => matVec q.1 q.2) := by
  have hsum : Continuous (fun q : Mat n p × Vec p =>
      (fun i : Fin n => ∑ j : Fin p, q.1 i j * q.2 j)) := by
    rw [continuous_pi_iff]
    intro i
    fun_prop
  have hfun : (fun q : Mat n p × Vec p => matVec q.1 q.2) =
      (fun x : Fin n → ℝ => WithLp.toLp 2 x) ∘
        (fun q : Mat n p × Vec p => (fun i : Fin n => ∑ j : Fin p, q.1 i j * q.2 j)) := by
    funext q
    ext i
    simp [matVec, Matrix.toEuclideanLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hsum

lemma continuous_yOf_test {n p : ℕ} :
    Continuous (fun ω : Sample n p => yOf ω) := by
  have hX : Continuous (fun ω : Sample n p => Xof ω) := by
    exact continuous_matOfDesign.comp continuous_fst
  have hβ : Continuous (fun ω : Sample n p => betaOf ω) := by
    unfold betaOf
    exact (PiLp.continuous_toLp 2 (fun _ : Fin p => ℝ)).comp
      (continuous_fst.comp continuous_snd)
  have hz : Continuous (fun ω : Sample n p => zOf ω) := by
    unfold zOf
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (continuous_snd.comp continuous_snd)
  have hpair : Continuous (fun ω : Sample n p => (Xof ω, betaOf ω)) :=
    hX.prodMk hβ
  exact (continuous_matVec_pair_test.comp hpair).add hz

end
end LassoFDR
