import Lean
import ProverJobs.job_paper_430c515445314a6ea54aa2d5f4ff575a.Base

namespace PaperProofTasks.job_paper_430c515445314a6ea54aa2d5f4ff575a

-- External DAG node: ext_model_1 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (n : ℕ) (hn : 1 ≤ n) (hn_even : Even n)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (μ : ℝ) (hmean : ∫ x, x ∂ν = μ)
    (sigmaX : ℝ) (hsigma_nonneg : 0 ≤ sigmaX)
    (hvar : ∫ x, (x - μ) ^ 2 ∂ν = sigmaX ^ 2)
    (hint : Integrable (fun x : ℝ => |x - μ|) ν)
    (eps : ℝ) (heps_nonneg : 0 ≤ eps) (heps_lt : eps < (1 : ℝ) / 2)
    (rho : ℝ) (hrho_pos : 0 < rho) (hrho_lt : rho < 1)
    (hrho_ge : Real.exp (-((n : ℝ) / 2)) / 4 ≤ rho)
    (hzeta_lt : 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ) < (1 : ℝ) / 4)
    (Q : Measure (Prod (Fin n → ℝ) (Fin n → ℝ))) (hQ : IsProbabilityMeasure Q)
    (hclean : Q.map Prod.fst = MeasureTheory.Measure.pi (fun _ : Fin n => ν))
    (hadversary : ∀ᵐ q ∂Q,
      (Finset.univ.filter (fun i : Fin n => q.1 i ≠ q.2 i)).card ≤ Nat.floor (eps * (n : ℝ))), let zeta : ℝ := 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ)
      let tm : (Fin n → ℝ) → ℝ := fun u =>
        let vals : List ℝ := List.ofFn (fun i : Fin n => u i - μ)
        let m : ℕ := n / 2
        let first : List ℝ := vals.take m
        let second : List ℝ := (vals.drop m).take m
        let sorted : List ℝ := first.mergeSort (fun x y => decide (x ≤ y))
        let alpha : ℝ := Statlib.Imported.nthOrderStat sorted (Nat.ceil (zeta * (n : ℝ) / 2))
        let beta : ℝ :=
          Statlib.Imported.nthOrderStat sorted (Nat.floor ((1 - zeta) * (n : ℝ) / 2))
        (2 / (n : ℝ)) *
          ((second.map (fun x => Statlib.Imported.truncateAB alpha beta x)).sum)
      let qlow : ℝ := sInf {t : ℝ | 2 * zeta ≤ ν.real (Set.Iic (t + μ))}
      let qup : ℝ := sInf {t : ℝ | (1 : ℝ) - 2 * zeta ≤ ν.real (Set.Iic (t + μ))}
      let lowerTail : ℝ :=
        ∫ y, |y - μ| * (if y - μ ≤ qlow then (1 : ℝ) else 0) ∂ν
      let upperTail : ℝ :=
        ∫ y, |y - μ| * (if qup ≤ y - μ then (1 : ℝ) else 0) ∂ν
      let tailE : ℝ := max lowerTail upperTail
      (1 - rho ≤ Q.real {q : Prod (Fin n → ℝ) (Fin n → ℝ) | |tm q.2 - μ| ≤
          4 * tailE + 2 * sigmaX * Real.sqrt (2 * Real.log (4 / rho) / (n : ℝ))}) ∧
      (1 - 4 * Real.exp (-(zeta * (n : ℝ) / 24)) ≤
        Q.real {q : Prod (Fin n → ℝ) (Fin n → ℝ) | |tm q.2 - μ| ≤
          10 * Real.sqrt zeta * sigmaX})))
axiom ExternalRevision_1b8b6ccfb72d9a8d8086cf5f3ca1ece0e651bf223f160d8833cf3496342a4c10.citation : (open MeasureTheory ProbabilityTheory Filter Topology in (∀ (n : ℕ) (hn : 1 ≤ n) (hn_even : Even n)
    (ν : Measure ℝ) (hν : IsProbabilityMeasure ν)
    (μ : ℝ) (hmean : ∫ x, x ∂ν = μ)
    (sigmaX : ℝ) (hsigma_nonneg : 0 ≤ sigmaX)
    (hvar : ∫ x, (x - μ) ^ 2 ∂ν = sigmaX ^ 2)
    (hint : Integrable (fun x : ℝ => |x - μ|) ν)
    (eps : ℝ) (heps_nonneg : 0 ≤ eps) (heps_lt : eps < (1 : ℝ) / 2)
    (rho : ℝ) (hrho_pos : 0 < rho) (hrho_lt : rho < 1)
    (hrho_ge : Real.exp (-((n : ℝ) / 2)) / 4 ≤ rho)
    (hzeta_lt : 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ) < (1 : ℝ) / 4)
    (Q : Measure (Prod (Fin n → ℝ) (Fin n → ℝ))) (hQ : IsProbabilityMeasure Q)
    (hclean : Q.map Prod.fst = MeasureTheory.Measure.pi (fun _ : Fin n => ν))
    (hadversary : ∀ᵐ q ∂Q,
      (Finset.univ.filter (fun i : Fin n => q.1 i ≠ q.2 i)).card ≤ Nat.floor (eps * (n : ℝ))), let zeta : ℝ := 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ)
      let tm : (Fin n → ℝ) → ℝ := fun u =>
        let vals : List ℝ := List.ofFn (fun i : Fin n => u i - μ)
        let m : ℕ := n / 2
        let first : List ℝ := vals.take m
        let second : List ℝ := (vals.drop m).take m
        let sorted : List ℝ := first.mergeSort (fun x y => decide (x ≤ y))
        let alpha : ℝ := Statlib.Imported.nthOrderStat sorted (Nat.ceil (zeta * (n : ℝ) / 2))
        let beta : ℝ :=
          Statlib.Imported.nthOrderStat sorted (Nat.floor ((1 - zeta) * (n : ℝ) / 2))
        (2 / (n : ℝ)) *
          ((second.map (fun x => Statlib.Imported.truncateAB alpha beta x)).sum)
      let qlow : ℝ := sInf {t : ℝ | 2 * zeta ≤ ν.real (Set.Iic (t + μ))}
      let qup : ℝ := sInf {t : ℝ | (1 : ℝ) - 2 * zeta ≤ ν.real (Set.Iic (t + μ))}
      let lowerTail : ℝ :=
        ∫ y, |y - μ| * (if y - μ ≤ qlow then (1 : ℝ) else 0) ∂ν
      let upperTail : ℝ :=
        ∫ y, |y - μ| * (if qup ≤ y - μ then (1 : ℝ) else 0) ∂ν
      let tailE : ℝ := max lowerTail upperTail
      (1 - rho ≤ Q.real {q : Prod (Fin n → ℝ) (Fin n → ℝ) | |tm q.2 - μ| ≤
          4 * tailE + 2 * sigmaX * Real.sqrt (2 * Real.log (4 / rho) / (n : ℝ))}) ∧
      (1 - 4 * Real.exp (-(zeta * (n : ℝ) / 24)) ≤
        Q.real {q : Prod (Fin n → ℝ) (Fin n → ℝ) | |tm q.2 - μ| ≤
          10 * Real.sqrt zeta * sigmaX})))

