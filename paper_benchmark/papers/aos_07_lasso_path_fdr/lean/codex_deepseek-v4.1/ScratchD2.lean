import AppendixC7
open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator
namespace LassoFDR
noncomputable section

def FDPapprox (v t s : ℝ) : ℝ := v / max (v + t) s
def TPPapprox (t k s : ℝ) : ℝ := t / max k s

example (v t s : ℝ) (h : max (v + t) s ≠ 0) :
    ContinuousAt (fun x : ℝ × ℝ × ℝ => FDPapprox x.1 x.2.1 x.2.2) (v, t, s) := by
  unfold FDPapprox
  have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.1) (v, t, s) := continuous_fst.continuousAt
  have h2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.1) (v, t, s) :=
    (continuous_fst.comp continuous_snd).continuousAt
  have h3 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.2) (v, t, s) :=
    (continuous_snd.comp continuous_snd).continuousAt
  exact h1.div ((h1.add h2).max h3) h

example {v0 t0 : ℝ} (h : 0 < v0 + t0) :
    ∀ η > 0, ∃ δ > 0, ∀ (x : ℝ × ℝ × ℝ),
      |x.1 - v0| < δ → |x.2.1 - t0| < δ → |x.2.2 - 0| < δ →
      |FDPapprox x.1 x.2.1 x.2.2 - FDPapprox v0 t0 0| < η := by
  intro η hη
  have hmax : max (v0 + t0) (0 : ℝ) ≠ 0 := by rw [max_eq_left h.le]; exact ne_of_gt h
  have hc : ContinuousAt (fun x : ℝ × ℝ × ℝ => FDPapprox x.1 x.2.1 x.2.2) (v0, t0, (0 : ℝ)) := by
    unfold FDPapprox
    have h1 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.1) (v0, t0, 0) := continuous_fst.continuousAt
    have h2 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.1) (v0, t0, 0) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have h3 : ContinuousAt (fun x : ℝ × ℝ × ℝ => x.2.2) (v0, t0, 0) :=
      (continuous_snd.comp continuous_snd).continuousAt
    exact h1.div ((h1.add h2).max h3) hmax
  obtain ⟨δ, hδ, hclose⟩ := (Metric.continuousAt_iff.mp hc) η hη
  refine ⟨δ / 3, by positivity, ?_⟩
  intro x hx1 hx2 hx3
  apply hclose
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [max_lt_iff]
  exact ⟨by linarith, by linarith, by linarith⟩

example (a b c : ℝ) (x : ℝ × ℝ × ℝ) (ha : |x.1 - a| < 1) (hb : |x.2.1 - b| < 1) (hc : |x.2.2 - c| < 1) :
    dist x (a,b,c) < 1 := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [max_lt_iff]
  exact ⟨ha, hb, hc⟩
