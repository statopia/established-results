import Lean
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Vocabulary
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.Base
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_213126105_f9473dde_44474afc
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2170370815_ffd388c9_2e43cc65
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_2423842585_b02485df_a34505cf
import ProverJobs.job_45edad3f_a972_4a73_ac64_f3d3f881da2a.ProvedNodes.Node_41805323_ac686448_f63c1a00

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
theorem product_transport_source_ae96a58a : ∀ (d n : ℕ) (hn : 0 < n)
    (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (mu : ℝ → Measure (DataSpace d))
    (hmu : ∀ t ∈ Set.Icc (0 : ℝ) 1, InP2ac (mu t))
    (psi psiTilde : ℝ → DataSpace d → ℝ)
    (hreg : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      LocallyLipschitz (psiTilde t) ∧ psi t =ᵐ[mu t] psiTilde t)
    (hEmeas : AEMeasurable
      (fun t : ℝ =>
        ∫⁻ x, ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 + (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
      (volume.restrict (Set.Icc (0 : ℝ) 1)))
    (hEint :
      (∫⁻ t, (∫⁻ x, ENNReal.ofReal
          (lam * (psiTilde t x) ^ 2 +
            (1 - lam) * gradSq (psiTilde t) x) ∂(mu t))
        ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) < ⊤)
    (hscalar : ∀ f : DataSpace d → ℝ, SmoothCompactSupport f →
      AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ x, f x ∂(mu t)) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ x, f x ∂(mu s))
          ((1 - lam) * (∫ x, gradInner f (psiTilde t) x ∂(mu t)) +
           lam * (∫ x, f x * psi t x ∂(mu t))) t),
    (∀ F : (Fin n → DataSpace d) → ℝ,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F) →
      AbsolutelyContinuousOnInterval
          (fun t : ℝ => ∫ z, F z ∂(Measure.pi (fun _ : Fin n => mu t))) 0 1 ∧
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s : ℝ => ∫ z, F z ∂(Measure.pi (fun _ : Fin n => mu s)))
          ((1 - lam) * (∫ z, (∑ i : Fin n,
              gradInner (fun y : DataSpace d => F (Function.update z i y))
                (psiTilde t) (z i)) ∂(Measure.pi (fun _ : Fin n => mu t))) +
           lam * (∫ z, F z * (∑ i : Fin n, psi t (z i))
             ∂(Measure.pi (fun _ : Fin n => mu t)))) t) ∧
    (∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ eps : ℝ, 0 < eps →
        ∃ phi : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧ HasCompactSupport phi ∧
          (∫⁻ x : Fin n → DataSpace d,
            ENNReal.ofReal
              (lam * ((∑ i : Fin n, psi t (x i)) - phi x) ^ 2 +
               (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                 (pderiv (psiTilde t) (x i) a -
                  pderiv (fun y : DataSpace d => phi (Function.update x i y))
                    (x i) a) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => mu t))) < ENNReal.ofReal eps) ∧
    (∫⁻ t in Set.Icc (0 : ℝ) 1,
      (∫⁻ z : Fin n → DataSpace d,
        ENNReal.ofReal
          (lam * (∑ i : Fin n, psi t (z i)) ^ 2 +
            (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
        ∂(Measure.pi (fun _ : Fin n => mu t))) ∂volume) < ⊤ ∧
    (∃ g : ℝ → ℝ,
      Measurable g ∧
      MemLp g (2 : ENNReal) (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 →
        let dSq : ENNReal :=
          sInf { A : ENNReal |
            ∃ (muPath : ℝ → Measure (Fin n → DataSpace d))
              (xi : ℝ → (Fin n → DataSpace d) → ℝ)
              (v : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d)),
              muPath 0 = Measure.pi (fun _ : Fin n => mu s) ∧
              muPath 1 = Measure.pi (fun _ : Fin n => mu t) ∧
              (∀ u ∈ Set.Icc (0 : ℝ) 1, IsFiniteMeasure (muPath u)) ∧
              (∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
                ∀ ε : ℝ, 0 < ε →
                  ∃ φ : (Fin n → DataSpace d) → ℝ,
                    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧
                    (∫⁻ z, ENNReal.ofReal
                        (lam * (xi u z - φ z) ^ 2 +
                          (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                            (v u z i a -
                              fderiv ℝ (fun y : DataSpace d =>
                                  φ (Function.update z i y))
                                (z i) (Pi.single a (1 : ℝ))) ^ 2)
                      ∂(muPath u)) < ENNReal.ofReal ε) ∧
              (∀ f : (Fin n → DataSpace d) → ℝ,
                (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
                AbsolutelyContinuousOnInterval
                  (fun u : ℝ => ∫ z, f z ∂(muPath u)) 0 1 ∧
                ∀ᵐ u ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
                  HasDerivAt (fun u' : ℝ => ∫ z, f z ∂(muPath u'))
                    ((1 - lam) * (∫ z,
                        (∑ i : Fin n, ∑ a : Fin d,
                          fderiv ℝ (fun y : DataSpace d =>
                              f (Function.update z i y))
                            (z i) (Pi.single a (1 : ℝ)) * v u z i a)
                        ∂(muPath u)) +
                      lam * (∫ z, f z * xi u z ∂(muPath u))) u) ∧
              A = (∫⁻ u, (∫⁻ z, ENNReal.ofReal
                  (lam * (xi u z) ^ 2 +
                    (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (v u z i a) ^ 2)
                  ∂(muPath u))
                ∂(volume.restrict (Set.Icc (0 : ℝ) 1))) };
        dSq < ⊤ ∧
          Real.sqrt dSq.toReal ≤ ∫ u in s..t, g u) := by
  /- @proof-region region.target-node.session.1d441f00f66b2a04 begin -/
  classical
  intro d n hn lam hlam0 hlam1 mu hmu psi psiTilde hreg hFmeas hFint hscalar
  dsimp only
  have hWeak : ∀ F : (Fin n → DataSpace d) → ℝ,
      (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F ∧ HasCompactSupport F) →
      AbsolutelyContinuousOnInterval
          (fun t : ℝ => ∫ z, F z ∂(Measure.pi (fun _ : Fin n => mu t))) 0 1 ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          HasDerivAt
            (fun s : ℝ => ∫ z, F z ∂(Measure.pi (fun _ : Fin n => mu s)))
            ((1 - lam) *
                (∫ z, (∑ i : Fin n,
                  gradInner (fun y : DataSpace d => F (Function.update z i y))
                    (psiTilde t) (z i)) ∂(Measure.pi (fun _ : Fin n => mu t))) +
             lam *
                (∫ z, F z * (∑ i : Fin n, psi t (z i))
                  ∂(Measure.pi (fun _ : Fin n => mu t)))) t := by
    intro F hF
    exact product_weak_solution_ffd388c9 hn lam hlam0 hlam1 mu hmu psi psiTilde
      hreg hFint hscalar F hF
  have hTan : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ eps : ℝ, 0 < eps →
        ∃ phi : (Fin n → DataSpace d) → ℝ,
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧ HasCompactSupport phi ∧
          (∫⁻ x : Fin n → DataSpace d,
            ENNReal.ofReal
              (lam * ((∑ i : Fin n, psi t (x i)) - phi x) ^ 2 +
               (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                 (pderiv (psiTilde t) (x i) a -
                  pderiv (fun y : DataSpace d => phi (Function.update x i y))
                    (x i) a) ^ 2)
            ∂(Measure.pi (fun _ : Fin n => mu t))) < ENNReal.ofReal eps :=
    product_tangent_approx_ac686448 d n hn lam hlam0 hlam1 mu hmu
      psi psiTilde hreg hFmeas hFint
  have hEnergy :
      ∫⁻ t in Set.Icc (0 : ℝ) 1,
        (∫⁻ z : Fin n → DataSpace d,
          ENNReal.ofReal
            (lam * (∑ i : Fin n, psi t (z i)) ^ 2 +
             (1 - lam) * ∑ i : Fin n, gradSq (psiTilde t) (z i))
          ∂(Measure.pi (fun _ : Fin n => mu t))) ∂volume < ⊤ :=
    product_energy_finite_b02485df d n hn lam hlam0 hlam1 mu hmu
      psi psiTilde hreg hFint
  refine ⟨hWeak, hTan, hEnergy, ?_⟩
  · let nu : ℝ → Measure (Fin n → DataSpace d) :=
      fun t : ℝ => Measure.pi (fun _ : Fin n => mu t)
    let Psi : ℝ → (Fin n → DataSpace d) → ℝ :=
      fun (t : ℝ) (z : Fin n → DataSpace d) => ∑ i : Fin n, psi t (z i)
    let V : ℝ → (Fin n → DataSpace d) → (Fin n → DataSpace d) :=
      fun (t : ℝ) (z : Fin n → DataSpace d) (i : Fin n) (a : Fin d) =>
        pderiv (psiTilde t) (z i) a
    have hnu : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        nu t = Measure.pi (fun _ : Fin n => mu t) := fun _ _ => rfl
    have hPsi : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : Fin n → DataSpace d,
        Psi t z = ∑ i : Fin n, psi t (z i) := fun _ _ _ => rfl
    have hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : Fin n → DataSpace d,
        ∀ i : Fin n, ∀ a : Fin d, V t z i a = pderiv (psiTilde t) (z i) a :=
      fun _ _ _ _ _ => rfl
    have hW' : ∀ f : (Fin n → DataSpace d) → ℝ,
        (ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f) →
        AbsolutelyContinuousOnInterval (fun t : ℝ => ∫ z, f z ∂(nu t)) 0 1 ∧
        ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          HasDerivAt (fun s : ℝ => ∫ z, f z ∂(nu s))
            ((1 - lam) *
                (∫ z, (∑ i : Fin n, ∑ a : Fin d,
                    fderiv ℝ (fun y : DataSpace d => f (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ)) * V t z i a) ∂(nu t)) +
             lam * (∫ z, f z * Psi t z ∂(nu t))) t := by
      intro f hf
      have hf0 := hWeak f hf
      simpa [nu, Psi, V, gradInner, pderiv] using hf0
    have hT' : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        ∀ ε : ℝ, 0 < ε →
          ∃ phi : (Fin n → DataSpace d) → ℝ,
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) phi ∧ HasCompactSupport phi ∧
            ∫⁻ z : Fin n → DataSpace d,
              ENNReal.ofReal
                (lam * (Psi t z - phi z) ^ 2 +
                 (1 - lam) * ∑ i : Fin n, ∑ a : Fin d,
                   (V t z i a -
                    fderiv ℝ (fun y : DataSpace d => phi (Function.update z i y))
                      (z i) (Pi.single a (1 : ℝ))) ^ 2)
              ∂(nu t) < ENNReal.ofReal ε := by
      filter_upwards [hTan] with t ht
      intro ε hε
      rcases ht ε hε with ⟨phi, hphi1, hphi2, hphi3⟩
      refine ⟨phi, hphi1, hphi2, ?_⟩
      simpa [nu, Psi, V, pderiv] using hphi3
    have hAct' :
        ∫⁻ t : ℝ,
          (∫⁻ z : Fin n → DataSpace d,
            ENNReal.ofReal
              (lam * (Psi t z) ^ 2 +
               (1 - lam) * ∑ i : Fin n, ∑ a : Fin d, (V t z i a) ^ 2)
            ∂(nu t))
          ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) < ⊤ := by
      simpa [nu, Psi, V, pderiv, gradSq] using hEnergy
    have hfun := hk_ac2_from_tangent_weak_energy_f9473dde d n hn lam hlam0 hlam1
      mu hmu psi psiTilde hreg hFmeas hFint nu hnu Psi hPsi V hV hW' hT' hAct'
    rcases hfun with ⟨g, hgMeas, hgMem, hgBound⟩
    refine ⟨g, hgMeas, hgMem, ?_⟩
    intro s t hs hst ht
    have hb := hgBound s t hs hst ht
    simpa [nu] using hb
  /- @proof-region region.target-node.session.1d441f00f66b2a04 end -/

end Statlib.Imported

