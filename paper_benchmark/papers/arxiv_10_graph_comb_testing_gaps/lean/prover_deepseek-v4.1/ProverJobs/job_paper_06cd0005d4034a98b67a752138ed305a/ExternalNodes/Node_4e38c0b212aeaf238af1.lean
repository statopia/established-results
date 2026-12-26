import Lean
import ProverJobs.job_paper_06cd0005d4034a98b67a752138ed305a.Base

namespace PaperProofTasks.job_paper_06cd0005d4034a98b67a752138ed305a

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory in (open ProbabilityTheory in (open scoped ENNReal BigOperators in (∀ (N n : ℕ)
    (hN : 0 < N)
    (hn : n ≤ N)
    (C : Fin N → ℝ)
    (iidLaw : Measure (Fin n → Fin N))
    (worLaw : Measure (Fin n → Fin N))
    [MeasureTheory.IsProbabilityMeasure iidLaw]
    [MeasureTheory.IsProbabilityMeasure worLaw]
    (h_iid_indep :
      ProbabilityTheory.iIndepFun (fun (i : Fin n) (g : Fin n → Fin N) => g i) iidLaw)
    (h_iid_uniform : ∀ (i : Fin n) (j : Fin N),
      iidLaw {g : Fin n → Fin N | g i = j} = (N : NNReal)⁻¹)
    (h_wor_support : ∀ᵐ g ∂worLaw, Function.Injective (g : Fin n → Fin N))
    (h_wor_uniform : ∀ (v : Fin n → Fin N), Function.Injective v →
      worLaw {g : Fin n → Fin N | g = v}
        = (Fintype.card {g : Fin n → Fin N // Function.Injective g} : NNReal)⁻¹)
    (h_wor_card :
      Fintype.card {g : Fin n → Fin N // Function.Injective g} = N.descFactorial n)
    (f : ℝ → ℝ)
    (hf_cont : Continuous f)
    (hf_convex : ConvexOn ℝ Set.univ f),
    ∫ g : Fin n → Fin N, f (∑ i : Fin n, C (g i)) ∂worLaw
      ≤ ∫ g : Fin n → Fin N, f (∑ i : Fin n, C (g i)) ∂iidLaw))))
axiom ext_hoeffding_1963_theorem_4_4e38c0b2 : (open MeasureTheory in (open ProbabilityTheory in (open scoped ENNReal BigOperators in (∀ (N n : ℕ)
    (hN : 0 < N)
    (hn : n ≤ N)
    (C : Fin N → ℝ)
    (iidLaw : Measure (Fin n → Fin N))
    (worLaw : Measure (Fin n → Fin N))
    [MeasureTheory.IsProbabilityMeasure iidLaw]
    [MeasureTheory.IsProbabilityMeasure worLaw]
    (h_iid_indep :
      ProbabilityTheory.iIndepFun (fun (i : Fin n) (g : Fin n → Fin N) => g i) iidLaw)
    (h_iid_uniform : ∀ (i : Fin n) (j : Fin N),
      iidLaw {g : Fin n → Fin N | g i = j} = (N : NNReal)⁻¹)
    (h_wor_support : ∀ᵐ g ∂worLaw, Function.Injective (g : Fin n → Fin N))
    (h_wor_uniform : ∀ (v : Fin n → Fin N), Function.Injective v →
      worLaw {g : Fin n → Fin N | g = v}
        = (Fintype.card {g : Fin n → Fin N // Function.Injective g} : NNReal)⁻¹)
    (h_wor_card :
      Fintype.card {g : Fin n → Fin N // Function.Injective g} = N.descFactorial n)
    (f : ℝ → ℝ)
    (hf_cont : Continuous f)
    (hf_convex : ConvexOn ℝ Set.univ f),
    ∫ g : Fin n → Fin N, f (∑ i : Fin n, C (g i)) ∂worLaw
      ≤ ∫ g : Fin n → Fin N, f (∑ i : Fin n, C (g i)) ∂iidLaw))))

