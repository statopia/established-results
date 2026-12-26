import Common
import UStat

open MeasureTheory Measure ProbabilityTheory Filter Matrix
open scoped Topology BigOperators ENNReal NNReal Pointwise

namespace LocalPolyDensity

noncomputable section

set_option maxHeartbeats 1000000

lemma measurable_pair_obs (a b : ℕ) :
    Measurable (fun ω : SampleSpace => (obs a ω, obs b ω)) :=
  (measurable_obs a).prodMk (measurable_obs b)

lemma indepFun_pair_obs {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b c : ℕ}
    (hca : c ≠ a) (hcb : c ≠ b) :
    IndepFun (fun ω => (obs a ω, obs b ω)) (obs c) (sampleMeasure μ) := by
  let S : Finset ℕ := {a, b}
  have hc : c ∉ S := by
    simp [S, hca, hcb]
  let φ : (S → ℝ) → ℝ × ℝ := fun y =>
    (y ⟨a, by simp [S]⟩, y ⟨b, by simp [S]⟩)
  have hφ : Measurable φ :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h := @DGP.indepFun_obs_finset_map_last μ _ S c hc _ _ φ hφ
  have hleft : (fun ω => φ (fun i : S => obs (i : ℕ) ω)) =
      fun ω => (obs a ω, obs b ω) := by
    funext ω
    rfl
  rw [hleft] at h
  exact h

lemma indepFun_pair_pair {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b c d : ℕ}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    IndepFun (fun ω => (obs a ω, obs b ω)) (fun ω => (obs c ω, obs d ω))
      (sampleMeasure μ) := by
  let S : Finset ℕ := {a, b}
  let T : Finset ℕ := {c, d}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hxS hxT
    rcases hxS with rfl | rfl <;> rcases hxT with h | h
    · exact hac h
    · exact had h
    · exact hbc h
    · exact hbd h
  let φ : (S → ℝ) → ℝ × ℝ := fun y =>
    (y ⟨a, by simp [S]⟩, y ⟨b, by simp [S]⟩)
  let ψ : (T → ℝ) → ℝ × ℝ := fun y =>
    (y ⟨c, by simp [T]⟩, y ⟨d, by simp [T]⟩)
  have hφ : Measurable φ :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hψ : Measurable ψ :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  letI := sampleMeasure_isProbability μ
  have h := (obs_iIndepFun μ).indepFun_finset S T hdisj measurable_obs
  have hcomp := h.comp hφ hψ
  have hleft : (fun ω => φ (fun i : S => obs (i : ℕ) ω)) =
      fun ω => (obs a ω, obs b ω) := by
    funext ω
    rfl
  have hright : (fun ω => ψ (fun i : T => obs (i : ℕ) ω)) =
      fun ω => (obs c ω, obs d ω) := by
    funext ω
    rfl
  simpa [Function.comp_def, hleft, hright] using hcomp

end

end LocalPolyDensity
