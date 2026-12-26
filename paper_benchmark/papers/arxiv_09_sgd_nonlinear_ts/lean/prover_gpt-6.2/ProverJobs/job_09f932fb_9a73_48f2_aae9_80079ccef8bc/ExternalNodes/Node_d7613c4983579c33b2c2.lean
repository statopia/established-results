import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

-- External DAG node: ext_model_6 (AXIOM)
example : Prop := (open MeasureTheory Statlib.Imported in (open scoped ENNReal in (∀ {Omega : Type*} {F : MeasurableSpace Omega}
    (P : @Measure Omega F) [IsProbabilityMeasure P]
    (G : MeasurableSpace Omega) (hGF : G ≤ F)
    (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 2 ≤ p)
    (U V : Omega → SGDState d)
    (hU : MemLp U (ENNReal.ofReal p) P)
    (hV : MemLp V (ENNReal.ofReal p) P)
    (hUG : @Measurable Omega (SGDState d) G _ U)
    (hVG : P[V | G] =ᵐ[P] (0 : Omega → SGDState d)),
    (@sgdMomentNorm Omega F d p P (U + V)) ^ (2 : ℕ) ≤
      (@sgdMomentNorm Omega F d p P U) ^ (2 : ℕ) +
        (p - 1) * (@sgdMomentNorm Omega F d p P V) ^ (2 : ℕ))))
axiom ext_rio_s_inequality_rio_2009_euclidean_martingale_d7613c49 : (open MeasureTheory Statlib.Imported in (open scoped ENNReal in (∀ {Omega : Type*} {F : MeasurableSpace Omega}
    (P : @Measure Omega F) [IsProbabilityMeasure P]
    (G : MeasurableSpace Omega) (hGF : G ≤ F)
    (d : ℕ) (hd : 1 ≤ d) (p : ℝ) (hp : 2 ≤ p)
    (U V : Omega → SGDState d)
    (hU : MemLp U (ENNReal.ofReal p) P)
    (hV : MemLp V (ENNReal.ofReal p) P)
    (hUG : @Measurable Omega (SGDState d) G _ U)
    (hVG : P[V | G] =ᵐ[P] (0 : Omega → SGDState d)),
    (@sgdMomentNorm Omega F d p P (U + V)) ^ (2 : ℕ) ≤
      (@sgdMomentNorm Omega F d p P U) ^ (2 : ℕ) +
        (p - 1) * (@sgdMomentNorm Omega F d p P V) ^ (2 : ℕ))))

