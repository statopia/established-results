import MediationPaper

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology BigOperators ENNReal Real Matrix

noncomputable section
namespace Mediation

set_option maxHeartbeats 1500000

/-- Fubini for four independent coordinates, grouping the last three together. -/
lemma integral_four {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μ : Measure A) (ν : Measure B)
    (ξ : Measure C) (η : Measure D) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure η]
    (f : ((A × B) × C) × D → ℂ) (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ 1) :
    ∫ z, f z ∂(((μ.prod ν).prod ξ).prod η) =
      ∫ a, ∫ z : (B × C) × D, f (((a,z.1.1),z.1.2),z.2) ∂((ν.prod ξ).prod η) ∂μ := by
  have hi : Integrable f (((μ.prod ν).prod ξ).prod η) := integrable_bounded hf hb
  rw [integral_prod _ hi, integral_prod _ hi.integral_prod_left,
    integral_prod _ hi.integral_prod_left.integral_prod_left]
  apply integral_congr_ae
  filter_upwards with a
  have hfa : Measurable (fun z : (B × C) × D => f (((a,z.1.1),z.1.2),z.2)) := by
    exact hf.comp (((measurable_const.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)
  have hia : Integrable (fun z : (B × C) × D => f (((a,z.1.1),z.1.2),z.2)) ((ν.prod ξ).prod η) :=
    integrable_bounded hfa (fun z => hb _)
  rw [integral_prod _ hia, integral_prod _ hia.integral_prod_left]

lemma triple_map_integral {A B C A' B' C' : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    [MeasurableSpace A'] [MeasurableSpace B'] [MeasurableSpace C']
    (μ : Measure A) (ν : Measure B) (ξ : Measure C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    (f : (A' × B') × C' → ℂ) (hf : Measurable f)
    (T : A → A') (S : B → B') (R : C → C')
    (hT : Measurable T) (hS : Measurable S) (hR : Measurable R) :
    ∫ z : (A × B) × C, f ((T z.1.1,S z.1.2),R z.2) ∂((μ.prod ν).prod ξ) =
      ∫ z, f z ∂(((μ.map T).prod (ν.map S)).prod (ξ.map R)) := by
  rw [Measure.map_prod_map μ ν hT hS, Measure.map_prod_map (μ.prod ν) ξ (hT.prodMap hS) hR]
  exact (integral_map ((hT.prodMap hS).prodMap hR).aemeasurable hf.aestronglyMeasurable).symm

namespace PaperModel
variable (P : PaperModel)

abbrev LatentRaw (n : ℕ) := (Mat (P.N n) (P.p n) × Mat (P.N n) (P.p n)) × Vec (P.N n)
abbrev LatentRed (n : ℕ) := (Mat (P.r n) (P.p n) × Vec (P.p n)) × Vec (P.r n)

def latentRawLaw (n) : Measure (P.LatentRaw n) :=
  ((stdMatrix (P.N n) (P.p n)).prod (stdMatrix (P.N n) (P.p n))).prod (stdGaussian (Fin (P.N n)))
def latentRedLaw (n) : Measure (P.LatentRed n) :=
  ((stdMatrix (P.r n) (P.p n)).prod (stdGaussian (Fin (P.p n)))).prod (stdGaussian (Fin (P.r n)))
instance (n) : IsProbabilityMeasure (P.latentRawLaw n) := by unfold latentRawLaw; infer_instance
instance (n) : IsProbabilityMeasure (P.latentRedLaw n) := by unfold latentRedLaw; infer_instance

def rawKernel (n) (t : ℝ) (B : P.Design n) : ℂ :=
  ∫ z : P.LatentRaw n, cexpR t (P.rawStatistic n (((B,z.1.1),z.1.2),z.2)) ∂P.latentRawLaw n
def redKernel (n : ℕ) (t : ℝ) (q : ℝ) : ℂ :=
  ∫ z : P.LatentRed n, cexpR t (P.redStatistic n (((q,z.1.1),z.1.2),z.2)) ∂P.latentRedLaw n

lemma rawKernelm (n) (t : ℝ) : Measurable (P.rawKernel n t) := by
  unfold rawKernel
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_cexpR t).comp ((P.rawStatisticm n).comp
    (((measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)))).stronglyMeasurable

lemma redKernelm (n) (t : ℝ) : Measurable (P.redKernel n t) := by
  unfold redKernel
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  exact ((measurable_cexpR t).comp ((P.redStatisticm n).comp
    (((measurable_fst.prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)))).stronglyMeasurable

lemma rawKernel_bound (n) (t) (B) : ‖P.rawKernel n t B‖ ≤ 1 := by
  unfold rawKernel
  simpa using norm_integral_le_of_norm_le_const (μ := P.latentRawLaw n)
    (ae_of_all _ (fun z => le_of_eq (norm_cexpR t (P.rawStatistic n (((B,z.1.1),z.1.2),z.2)))))
lemma redKernel_bound (n) (t) (q) : ‖P.redKernel n t q‖ ≤ 1 := by
  unfold redKernel
  simpa using norm_integral_le_of_norm_le_const (μ := P.latentRedLaw n)
    (ae_of_all _ (fun z => le_of_eq (norm_cexpR t (P.redStatistic n (((q,z.1.1),z.1.2),z.2)))))

end PaperModel
end Mediation
