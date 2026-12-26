import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_3304120275_995bbecd_885de1c7

namespace PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a

open MeasureTheory Filter
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Statlib.Imported

open MeasureTheory Filter
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem reparameterized_competitor_energy_bound_cc499448 : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (ν : ℝ → Measure (Fin n → DataSpace d))
    (hν : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (ν u))
    (Ψ : ℝ → (Fin n → DataSpace d) → ℝ)
    (V : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d))
    (hweak : ∀ f : (Fin n → DataSpace d) → ℝ,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
      AbsolutelyContinuousOnInterval (fun u : ℝ => ∫ z, f z ∂(ν u)) 0 1 ∧
      ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(ν u'))
          ((1 - lam) * (∫ z,
              (∑ i : Fin n, ∑ a : Fin d,
                fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                  (z i) (Pi.single a (1 : ℝ)) * V u z i a) ∂(ν u)) +
            lam * (∫ z, f z * Ψ u z ∂(ν u))) u)
    (htangent : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ ε : ℝ, 0 < ε →
        ∃ φ : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
          (∫⁻ z, ENNReal.ofReal
              (lam * (Ψ u z - φ z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                  (V u z i a -
                    fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(ν u))
            < ENNReal.ofReal ε)
    (h : ℝ → ℝ)
    (hh_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h u)
    (hh_meas : AEStronglyMeasurable h (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hh_sq : Integrable (fun u => (h u) ^ 2) (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (henergy : ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∫⁻ z, ENNReal.ofReal
          (lam * (Ψ u z) ^ 2 +
            (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V u z i a) ^ 2) ∂(ν u))
        ≤ ENNReal.ofReal ((h u) ^ 2)),
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
      sInf { A : ENNReal |
        ∃ (μ : ℝ → Measure (Fin n → DataSpace d))
          (ξ : ℝ → (Fin n → DataSpace d) → ℝ)
          (v : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d)),
          μ 0 = ν s ∧ μ 1 = ν t ∧
          (∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (μ u)) ∧
          (∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            ∀ ε : ℝ, 0 < ε →
              ∃ φ : (Fin n → DataSpace d) → ℝ,
                ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
                (∫⁻ z, ENNReal.ofReal
                    (lam * (ξ u z - φ z) ^ 2 +
                      (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                        (v u z i a -
                          fderiv ℝ (fun y : DataSpace d => φ (Function.update z i y))
                            (z i) (Pi.single a (1 : ℝ))) ^ 2) ∂(μ u))
                  < ENNReal.ofReal ε) ∧
          (∀ f : (Fin n → DataSpace d) → ℝ,
            (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
            AbsolutelyContinuousOnInterval (fun u : ℝ => ∫ z, f z ∂(μ u)) 0 1 ∧
            ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
              HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(μ u'))
                ((1 - lam) * (∫ z,
                    (∑ i : Fin n, ∑ a : Fin d,
                      fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                        (z i) (Pi.single a (1 : ℝ)) * v u z i a) ∂(μ u)) +
                  lam * (∫ z, f z * ξ u z ∂(μ u))) u) ∧
          A = (∫⁻ u, (∫⁻ z, ENNReal.ofReal
              (lam * (ξ u z) ^ 2 +
                (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v u z i a) ^ 2) ∂(μ u))
            ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) }
        ≤ ENNReal.ofReal ((∫ u in s..t, h u) ^ 2) ∧
      ENNReal.ofReal ((∫ u in s..t, h u) ^ 2) < ⊤ := by
  /- @proof-region region.target-node.session.651a2e8520cae116 begin -/
  intro d n hn lam hlam0 hlam1 ν hν Ψ V hW hT h hh_nonneg hh_meas hh_sq hh_bound
    s t hs hst ht
  refine ⟨?_, ENNReal.ofReal_lt_top⟩
  by_cases h_eq : s = t
  · subst t
    refine le_trans (csInf_le (a := (0 : ENNReal)) (OrderBot.bddBelow _) ?_) bot_le
    refine ⟨fun _ => ν s, fun _ _ => 0, fun _ _ _ => 0, ?_⟩
    refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
    · intro u hu
      exact hν s ⟨hs, le_trans hst ht⟩
    · refine Filter.Eventually.of_forall ?_
      intro u ε hε
      refine ⟨(0 : (Fin n → DataSpace d) → ℝ), contDiff_const, ?_, ?_⟩
      · simp [HasCompactSupport]
      simp [ENNReal.ofReal_pos.mpr hε]
    · intro f hf
      rcases hf with ⟨hf, hsupp⟩
      constructor
      · apply LipschitzOnWith.absolutelyContinuousOnInterval (K := (0 : NNReal))
        intro x hx y hy
        simp
      · refine Filter.Eventually.of_forall ?_
        intro u
        simpa using (hasDerivAt_const (x := u)
          (c := ∫ z, f z ∂(ν s)) : HasDerivAt (fun _ : ℝ => ∫ z, f z ∂(ν s)) 0 u)
    · simp
  · have h_lt : s < t := lt_of_le_of_ne hst h_eq
    have hS_bound : ∀ η : ℝ, 0 < η →
        sInf { A : ENNReal |
          ∃ (μ : ℝ → Measure (Fin n → DataSpace d))
            (ξ : ℝ → (Fin n → DataSpace d) → ℝ)
            (v : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d)),
            μ 0 = ν s ∧ μ 1 = ν t ∧
            (∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (μ u)) ∧
            (∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
              ∀ ε : ℝ, 0 < ε →
                ∃ φ : (Fin n → DataSpace d) → ℝ,
                  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧
                  HasCompactSupport φ ∧
                  (∫⁻ z, ENNReal.ofReal
                      (lam * (ξ u z - φ z) ^ 2 +
                       (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                         (v u z i a -
                           fderiv ℝ (fun y : DataSpace d =>
                               φ (Function.update z i y)) (z i)
                             (Pi.single a (1 : ℝ))) ^ 2) ∂(μ u))
                    < ENNReal.ofReal ε) ∧
            (∀ f : (Fin n → DataSpace d) → ℝ,
              (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
              AbsolutelyContinuousOnInterval
                (fun u : ℝ => ∫ z, f z ∂(μ u)) 0 1 ∧
              ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
                HasDerivAt (fun r : ℝ => ∫ z, f z ∂(μ r))
                  ((1 - lam) *
                      (∫ z, ∑ i : Fin n, ∑ a : Fin d,
                        (fderiv ℝ (fun y : DataSpace d =>
                            f (Function.update z i y)) (z i)
                          (Pi.single a (1 : ℝ))) * v u z i a ∂(μ u)) +
                   lam * (∫ z, f z * ξ u z ∂(μ u))) u) ∧
            A = ∫⁻ u, ∫⁻ z, ENNReal.ofReal
                  (lam * (ξ u z) ^ 2 +
                   (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                     (v u z i a) ^ 2) ∂(μ u)
                ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) }
          ≤ ENNReal.ofReal
              (((∫ u in s..t, h u) + η * (t - s)) *
                (∫ u in s..t, h u)) := by
      intro η hη
      rcases time_changed_competitor_action_bound_995bbecd d n hn lam hlam0 hlam1
          ν hν Ψ V hW hT h hh_nonneg hh_meas hh_sq hh_bound
          s t η hs h_lt ht hη with
        ⟨mu, xi, vv, hmu0, hmu1, hfin, htan, hweak, hact⟩
      refine le_trans (csInf_le (OrderBot.bddBelow _) ?_) hact
      exact ⟨mu, xi, vv, hmu0, hmu1, hfin, htan, hweak, rfl⟩
    let H : ℝ := ∫ u in s..t, h u
    have hc : 0 < t - s := sub_pos.mpr h_lt
    have hH0 : 0 ≤ H := by
      dsimp [H]
      exact intervalIntegral.integral_nonneg hst (by
        intro u hu
        exact hh_nonneg u ⟨le_trans hs hu.1, le_trans hu.2 ht⟩)
    change _ ≤ ENNReal.ofReal (H ^ 2)
    apply ENNReal.le_of_forall_pos_le_add
    intro eps heps _
    by_cases hH : H = 0
    · refine (hS_bound 1 zero_lt_one).trans ?_
      have hInt0 : (∫ u in s..t, h u) = 0 := hH
      simp [hInt0]
    · have hHpos : 0 < H := lt_of_le_of_ne hH0 (Ne.symm hH)
      let eta : ℝ := (eps : ℝ) / (4 * (t - s) * H)
      have heta : 0 < eta := by
        dsimp [eta]
        exact div_pos (by exact_mod_cast heps)
          (mul_pos (mul_pos (by norm_num) hc) hHpos)
      have hb := hS_bound eta heta
      have heta_cH : eta * (t - s) * H = (eps : ℝ) / 4 := by
        dsimp [eta]
        field_simp [hc.ne', hH]
      have harg : (H + eta * (t - s)) * H = H ^ 2 + (eps : ℝ) / 4 := by
        calc
          (H + eta * (t - s)) * H = H ^ 2 + eta * (t - s) * H := by ring
          _ = H ^ 2 + (eps : ℝ) / 4 := by rw [heta_cH]
      have hepsr : 0 < (eps : ℝ) := by exact_mod_cast heps
      have hreal : (H + eta * (t - s)) * H ≤ H ^ 2 + (eps : ℝ) := by
        rw [harg]
        nlinarith
      refine hb.trans ?_
      calc
        ENNReal.ofReal ((H + eta * (t - s)) * H)
            ≤ ENNReal.ofReal (H ^ 2 + (eps : ℝ)) := ENNReal.ofReal_le_ofReal hreal
        _ = ENNReal.ofReal (H ^ 2) + ENNReal.ofReal (eps : ℝ) :=
          ENNReal.ofReal_add (sq_nonneg H) hepsr.le
        _ = ENNReal.ofReal (H ^ 2) + (eps : ENNReal) := by simp
  /- @proof-region region.target-node.session.651a2e8520cae116 end -/

end Statlib.Imported

