import Lean
import ProverJobs.job_226f99d3_d205_4147_83fe_f52617aceafe.Base

namespace PaperProofTasks.job_226f99d3_d205_4147_83fe_f52617aceafe

-- External DAG node: ext_model_2 (AXIOM)
example : Prop := (open MeasureTheory Statlib.Imported in (open scoped ENNReal in (∀ (m : ℕ) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (HKSpace m))
    (hmu : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → HKModelLaw (mu t)),
    let J := Set.Icc (0 : ℝ) 1
    let dt := volume.restrict J
    let energy := fun (rho : Measure (HKSpace m)) (u : HKSpace m → ℝ)
        (w : HKSpace m → HKSpace m) =>
      ∫⁻ x, ENNReal.ofReal (lam * (u x)^2 + (1 - lam) * ‖w x‖^2) ∂rho
    let competitor := fun (path : ℝ → Measure (HKSpace m)) (xi : ℝ → HKSpace m → ℝ)
        (v : ℝ → HKSpace m → HKSpace m) =>
      HKWeakEquation lam path xi v ∧
      (∀ᵐ t ∂dt, energy (path t) (xi t) (v t) < ∞ ∧
        ∀ eps : ℝ≥0∞, 0 < eps → ∃ f : HKSpace m → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          energy (path t) (fun x : HKSpace m => xi t x - f x)
            (fun x : HKSpace m => v t x - hkGradient f x) < eps)
    let action := fun (path : ℝ → Measure (HKSpace m)) (xi : ℝ → HKSpace m → ℝ)
        (v : ℝ → HKSpace m → HKSpace m) => ∫⁻ t, energy (path t) (xi t) (v t) ∂dt
    let distSq := fun (rho sigma : Measure (HKSpace m)) =>
      sInf { a : ℝ≥0∞ | ∃ (path : ℝ → Measure (HKSpace m))
        (u : ℝ → HKSpace m → ℝ) (w : ℝ → HKSpace m → HKSpace m),
        path 0 = rho ∧ path 1 = sigma ∧ competitor path u w ∧ a = action path u w }
    let solves := fun (xi : ℝ → HKSpace m → ℝ) (v : ℝ → HKSpace m → HKSpace m) =>
      Measurable (fun z : J × HKSpace m => (xi z.1.val z.2, v z.1.val z.2)) ∧
      competitor mu xi v ∧ action mu xi v < ∞
    ((∃ g : ℝ → ℝ, MemLp g 2 dt ∧ (∀ᵐ t ∂dt, 0 ≤ g t) ∧
        ∀ s t : ℝ, s ∈ J → t ∈ J → s ≤ t →
          distSq (mu s) (mu t) ≤ ENNReal.ofReal ((∫ r in s..t, g r)^2)) ↔
      ∃ (xi : ℝ → HKSpace m → ℝ) (v : ℝ → HKSpace m → HKSpace m), solves xi v) ∧
    (∀ (xi1 xi2 : ℝ → HKSpace m → ℝ) (v1 v2 : ℝ → HKSpace m → HKSpace m),
      solves xi1 v1 → solves xi2 v2 →
      (0 < lam → ∀ᵐ t ∂dt, ∀ᵐ x ∂(mu t), xi1 t x = xi2 t x) ∧
      (lam < 1 → ∀ᵐ t ∂dt, ∀ᵐ x ∂(mu t), v1 t x = v2 t x)))))
axiom ext_proposition_2_6_4e38c0b2 : (open MeasureTheory Statlib.Imported in (open scoped ENNReal in (∀ (m : ℕ) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (HKSpace m))
    (hmu : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 → HKModelLaw (mu t)),
    let J := Set.Icc (0 : ℝ) 1
    let dt := volume.restrict J
    let energy := fun (rho : Measure (HKSpace m)) (u : HKSpace m → ℝ)
        (w : HKSpace m → HKSpace m) =>
      ∫⁻ x, ENNReal.ofReal (lam * (u x)^2 + (1 - lam) * ‖w x‖^2) ∂rho
    let competitor := fun (path : ℝ → Measure (HKSpace m)) (xi : ℝ → HKSpace m → ℝ)
        (v : ℝ → HKSpace m → HKSpace m) =>
      HKWeakEquation lam path xi v ∧
      (∀ᵐ t ∂dt, energy (path t) (xi t) (v t) < ∞ ∧
        ∀ eps : ℝ≥0∞, 0 < eps → ∃ f : HKSpace m → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧
          energy (path t) (fun x : HKSpace m => xi t x - f x)
            (fun x : HKSpace m => v t x - hkGradient f x) < eps)
    let action := fun (path : ℝ → Measure (HKSpace m)) (xi : ℝ → HKSpace m → ℝ)
        (v : ℝ → HKSpace m → HKSpace m) => ∫⁻ t, energy (path t) (xi t) (v t) ∂dt
    let distSq := fun (rho sigma : Measure (HKSpace m)) =>
      sInf { a : ℝ≥0∞ | ∃ (path : ℝ → Measure (HKSpace m))
        (u : ℝ → HKSpace m → ℝ) (w : ℝ → HKSpace m → HKSpace m),
        path 0 = rho ∧ path 1 = sigma ∧ competitor path u w ∧ a = action path u w }
    let solves := fun (xi : ℝ → HKSpace m → ℝ) (v : ℝ → HKSpace m → HKSpace m) =>
      Measurable (fun z : J × HKSpace m => (xi z.1.val z.2, v z.1.val z.2)) ∧
      competitor mu xi v ∧ action mu xi v < ∞
    ((∃ g : ℝ → ℝ, MemLp g 2 dt ∧ (∀ᵐ t ∂dt, 0 ≤ g t) ∧
        ∀ s t : ℝ, s ∈ J → t ∈ J → s ≤ t →
          distSq (mu s) (mu t) ≤ ENNReal.ofReal ((∫ r in s..t, g r)^2)) ↔
      ∃ (xi : ℝ → HKSpace m → ℝ) (v : ℝ → HKSpace m → HKSpace m), solves xi v) ∧
    (∀ (xi1 xi2 : ℝ → HKSpace m → ℝ) (v1 v2 : ℝ → HKSpace m → HKSpace m),
      solves xi1 v1 → solves xi2 v2 →
      (0 < lam → ∀ᵐ t ∂dt, ∀ᵐ x ∂(mu t), xi1 t x = xi2 t x) ∧
      (lam < 1 → ∀ᵐ t ∂dt, ∀ᵐ x ∂(mu t), v1 t x = v2 t x)))))

