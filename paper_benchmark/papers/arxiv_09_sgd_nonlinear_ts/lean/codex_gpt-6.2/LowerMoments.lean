import Iteration

open scoped RealInnerProductSpace ENNReal NNReal Topology
open Set Filter Real MeasureTheory
noncomputable section
namespace SGD

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem joint_difference_inLp {p : ℝ} (hp : 0 < p) (joint : ProbabilityMeasure (E×E))
    (h : jointCost p joint < ⊤) : inLp (joint : Measure (E×E)) p difference := by
  have hm : Measurable (difference (E := E)) := measurable_fst.sub measurable_snd
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  change (jointCost p joint)^(1/p) < ⊤
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h.ne

-- Equation (52): the same Lp coupling controls every positive lower order.
theorem lower_order_coupling {p s q : ℝ} (hs : 0 < s) (hsp : s ≤ p) (hq : 0 ≤ q)
    (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (hone : ∀ x y : E, inLp (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ∧
      moment (ν : Measure A) p (fun z => F (x,z)-F (y,z)) ≤ q*‖x-y‖^p)
    (n : ℕ) (x y : E) :
    let joint := jointIterates ν F hF n (pointLaw (x,y))
    inLp (joint : Measure (E×E)) s difference ∧
    lp (joint : Measure (E×E)) s difference ≤ (q^(1/p))^n * ‖x-y‖ := by
  dsimp only
  have hp := hs.trans_le hsp
  have hpoint : jointCost p (pointLaw (x,y)) < ⊤ := by
    rw [jointCost_point]
    exact ENNReal.ofReal_lt_top
  have hbound := jointCost_iterate hp hq ν F hF hone n (pointLaw (x,y))
  have hfin := hbound.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hpoint)
  have hi := joint_difference_inLp hp _ hfin
  refine ⟨hi.mono_exponent (ENNReal.ofReal_le_ofReal hsp), ?_⟩
  have h := (lp_exponent_mono hs hsp hi).trans (joint_lp_iterate hp hq ν F hF hone n (pointLaw (x,y)) hpoint)
  have hiLp : lp (pointLaw (x,y) : Measure (E×E)) p difference = ‖x-y‖ := by
    unfold lp
    rw [← jointCost_eq_moment, jointCost_point, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
    rw [one_div, Real.rpow_rpow_inv (norm_nonneg _) hp.ne']
  rwa [hiLp] at h

end SGD
