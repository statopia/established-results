import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5

-- External DAG node: ext_model_5 (AXIOM)
example : Prop := (open MeasureTheory ProbabilityTheory Statlib.Imported in (∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Omega → ℝ) (hW : Measurable W) (hVariance : MemLp W 2 P)
    (n : ℕ) (hn : 0 < n) (hnEven : Even n)
    (eps : ℝ) (heps : 0 ≤ eps) (hepsHalf : eps < 1 / 2)
    (K : Kernel (Fin n → ℝ) (Fin n → ℝ)) [IsMarkovKernel K]
    (hBudget : ∀ᵐ z ∂((Measure.pi (fun _ : Fin n => P.map W)).compProd K),
      ((Finset.univ : Finset (Fin n)).filter (fun i => z.1 i ≠ z.2 i)).card ≤
        Nat.floor (eps * (n : ℝ)))
    (rho : ℝ) (hrho : 0 < rho) (hrhoOne : rho < 1)
    (hrhoLower : Real.exp (-(n : ℝ) / 2) / 4 ≤ rho)
    (hTrim : 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ) < 1 / 4),
    let joint := (Measure.pi (fun _ : Fin n => P.map W)).compProd K
    let mu := ∫ w, W w ∂P
    let centered := fun w : Omega => W w - mu
    let sigmaW := Real.sqrt (∫ w, (centered w) ^ (2 : ℕ) ∂P)
    let zeta := 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ)
    let Q := fun u : ℝ => sInf {x : ℝ | u ≤ P.real {w : Omega | centered w ≤ x}}
    let tail := fun t : ℝ => max
      (∫ w, Set.indicator {v : Omega | centered v ≤ Q (t / 2)}
        (fun v => |centered v|) w ∂P)
      (∫ w, Set.indicator {v : Omega | centered v ≥ Q (1 - t / 2)}
        (fun v => |centered v|) w ∂P)
    (1 - rho ≤ joint.real {z : (Fin n → ℝ) × (Fin n → ℝ) |
      |t311Trim zeta z.2 - mu| ≤
        4 * tail (4 * zeta) + 2 * sigmaW * Real.sqrt (2 * Real.log (4 / rho) / (n : ℝ))}) ∧
    (1 - 4 * Real.exp (-zeta * (n : ℝ) / 24) ≤
      joint.real {z : (Fin n → ℝ) × (Fin n → ℝ) |
        |t311Trim zeta z.2 - mu| ≤ 10 * Real.sqrt zeta * sigmaW})))
axiom ext_lemma_3_6_trimmed_mean_lugosi_and_mendelson_2021_f9016d08 : (open MeasureTheory ProbabilityTheory Statlib.Imported in (∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (W : Omega → ℝ) (hW : Measurable W) (hVariance : MemLp W 2 P)
    (n : ℕ) (hn : 0 < n) (hnEven : Even n)
    (eps : ℝ) (heps : 0 ≤ eps) (hepsHalf : eps < 1 / 2)
    (K : Kernel (Fin n → ℝ) (Fin n → ℝ)) [IsMarkovKernel K]
    (hBudget : ∀ᵐ z ∂((Measure.pi (fun _ : Fin n => P.map W)).compProd K),
      ((Finset.univ : Finset (Fin n)).filter (fun i => z.1 i ≠ z.2 i)).card ≤
        Nat.floor (eps * (n : ℝ)))
    (rho : ℝ) (hrho : 0 < rho) (hrhoOne : rho < 1)
    (hrhoLower : Real.exp (-(n : ℝ) / 2) / 4 ≤ rho)
    (hTrim : 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ) < 1 / 4),
    let joint := (Measure.pi (fun _ : Fin n => P.map W)).compProd K
    let mu := ∫ w, W w ∂P
    let centered := fun w : Omega => W w - mu
    let sigmaW := Real.sqrt (∫ w, (centered w) ^ (2 : ℕ) ∂P)
    let zeta := 8 * eps + 24 * Real.log (4 / rho) / (n : ℝ)
    let Q := fun u : ℝ => sInf {x : ℝ | u ≤ P.real {w : Omega | centered w ≤ x}}
    let tail := fun t : ℝ => max
      (∫ w, Set.indicator {v : Omega | centered v ≤ Q (t / 2)}
        (fun v => |centered v|) w ∂P)
      (∫ w, Set.indicator {v : Omega | centered v ≥ Q (1 - t / 2)}
        (fun v => |centered v|) w ∂P)
    (1 - rho ≤ joint.real {z : (Fin n → ℝ) × (Fin n → ℝ) |
      |t311Trim zeta z.2 - mu| ≤
        4 * tail (4 * zeta) + 2 * sigmaW * Real.sqrt (2 * Real.log (4 / rho) / (n : ℝ))}) ∧
    (1 - 4 * Real.exp (-zeta * (n : ℝ) / 24) ≤
      joint.real {z : (Fin n → ℝ) × (Fin n → ℝ) |
        |t311Trim zeta z.2 - mu| ≤ 10 * Real.sqrt zeta * sigmaW})))

