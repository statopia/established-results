import Lean
import ProverJobs.job_5f172dc9_269f_4568_a810_1a6f1ff3928b.Base

namespace PaperProofTasks.job_5f172dc9_269f_4568_a810_1a6f1ff3928b

-- External DAG node: ext_model_5 (AXIOM)
example : Prop := (open Complex Set Filter Topology in (∀ (Ωreg U : Set ℂ)
    (hΩ_ne : Ωreg.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ωreg)
    (hΩ_open : IsOpen Ωreg)
    (hU_open : IsOpen U)
    (hclosure_sub : closure Ωreg ⊆ U)
    (hbd_pwC1 : ContDiffOn ℝ 1 (id : ℂ → ℂ) (frontier Ωreg))
    (hbd_inj : Set.InjOn (id : ℂ → ℂ) (frontier Ωreg))
    (hbd_closed : IsClosed (frontier Ωreg))
    (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U)
      (hineq : ∀ z ∈ frontier Ωreg, ‖g z‖ < ‖f z‖),
      (Function.support (MeromorphicOn.divisor f Ωreg)).Finite ∧
      (Function.support (MeromorphicOn.divisor (f + g) Ωreg)).Finite ∧
      (∑ᶠ z, (MeromorphicOn.divisor f Ωreg z : ℝ)) =
        ∑ᶠ z, (MeromorphicOn.divisor (f + g) Ωreg z : ℝ)))
axiom ext_rouche_s_theorem_f9016d08 : (open Complex Set Filter Topology in (∀ (Ωreg U : Set ℂ)
    (hΩ_ne : Ωreg.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ωreg)
    (hΩ_open : IsOpen Ωreg)
    (hU_open : IsOpen U)
    (hclosure_sub : closure Ωreg ⊆ U)
    (hbd_pwC1 : ContDiffOn ℝ 1 (id : ℂ → ℂ) (frontier Ωreg))
    (hbd_inj : Set.InjOn (id : ℂ → ℂ) (frontier Ωreg))
    (hbd_closed : IsClosed (frontier Ωreg))
    (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f U)
    (hg : AnalyticOnNhd ℂ g U)
      (hineq : ∀ z ∈ frontier Ωreg, ‖g z‖ < ‖f z‖),
      (Function.support (MeromorphicOn.divisor f Ωreg)).Finite ∧
      (Function.support (MeromorphicOn.divisor (f + g) Ωreg)).Finite ∧
      (∑ᶠ z, (MeromorphicOn.divisor f Ωreg z : ℝ)) =
        ∑ᶠ z, (MeromorphicOn.divisor (f + g) Ωreg z : ℝ)))

