import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem sample_mean_residual_independent_c9032e13 : ∀ (d n : ℕ) (hn : 0 < n)
    (Sigma : Matrix (Fin d) (Fin d) ℝ)
    (hSigma_symm : Sigmaᵀ = Sigma)
    (hSigma_psd : Sigma.PosSemidef),
    IndepFun
      (fun x : Fin n → Vec d => Real.sqrt (n : ℝ) • sampleMean n x)
      (fun x : Fin n → Vec d => fun i : Fin n => x i - sampleMean n x)
      (sampleMeasure n (0 : Vec d) Sigma) := by
  /- @proof-region region.target-node.session.ef9f7b535d61af99 begin -/
  intro d n hn Sigma hSigma_symm hSigma_psd
  let P : Measure (Fin n → Vec d) := sampleMeasure n (0 : Vec d) Sigma
  let W : (Fin n → Vec d) → Vec d :=
    fun x => Real.sqrt (n : ℝ) • sampleMean n x
  let R : (Fin n → Vec d) → Fin n → Vec d :=
    fun x i => x i - sampleMean n x
  show IndepFun W R P
  have h_indep : IndepFun W R P := by
    have hMat : ((1 / 2 : ℝ) • (Sigma + Sigmaᵀ)) = Sigma := by
      rw [hSigma_symm]
      ext i j
      simp [Matrix.add_apply, Matrix.smul_apply]
      ring
    have hSig : ((1 / 2 : ℝ) • (Sigma + Sigmaᵀ)).PosSemidef := by
      rw [hMat]
      exact hSigma_psd
    have hStd : IsProbabilityMeasure (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) 1) := by
      infer_instance
    have hMapProb : IsProbabilityMeasure
        (Measure.map (fun y : Fin d → ℝ => (0 : Vec d) + hSig.sqrt *ᵥ y)
          (Measure.pi fun _ : Fin d => gaussianReal (0 : ℝ) 1)) := by
      have hmeas : Measurable (fun y : Fin d → ℝ => (0 : Vec d) + hSig.sqrt *ᵥ y) := by
        fun_prop
      exact MeasureTheory.Measure.isProbabilityMeasure_map hmeas.aemeasurable
    have hP : IsProbabilityMeasure P := by
      dsimp [P, sampleMeasure, Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure]
      rw [dif_pos hSig]
      infer_instance
    have hWm : Measurable W := by
      dsimp [W, sampleMean]
      fun_prop
    have hRm : Measurable R := by
      dsimp [R, sampleMean]
      fun_prop
    let m : ℕ := n * d
    let e : Fin m ≃ Fin n × Fin d := (finProdFinEquiv (m := n) (n := d)).symm
    let M : Matrix (Fin d) (Fin d) ℝ := hSig.sqrt
    let eS : Fin m ≃ (Σ _ : Fin n, Fin d) :=
      e.trans (Equiv.sigmaEquivProd (Fin n) (Fin d)).symm
    let F : (Fin m → ℝ) → (Fin n → Vec d) :=
      fun z i j => z (eS.symm ⟨i, j⟩)
    let T : (Fin m → ℝ) → (Fin n → Vec d) :=
      fun z i j => (M *ᵥ (fun k : Fin d => z (eS.symm ⟨i, k⟩))) j
    have hGauss : ∀ (_ : Fin n), Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma =
        Measure.map (fun y : Vec d => (0 : Vec d) + M *ᵥ y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      intro _
      dsimp [M, Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure,
        Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
      rw [dif_pos hSig]
    have hMapProbM : IsProbabilityMeasure
        (Measure.map (fun y : Vec d => (0 : Vec d) + M *ᵥ y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := by
      dsimp [M, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
      exact hMapProb
    haveI : IsProbabilityMeasure
        (Measure.map (fun y : Vec d => (0 : Vec d) + M *ᵥ y)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) := hMapProbM
    have hSample : sampleMeasure n (0 : Vec d) Sigma =
        Measure.map (fun x : Fin n → Vec d => fun i =>
          (0 : Vec d) + M *ᵥ x i)
          (Measure.pi fun _ : Fin n =>
            Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d) := by
      dsimp [sampleMeasure]
      rw [show (fun _ : Fin n => Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d) Sigma) =
          (fun _ : Fin n => Measure.map (fun y : Vec d => (0 : Vec d) + M *ᵥ y)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)) from funext hGauss]
      symm
      exact MeasureTheory.Measure.pi_map_pi
        (μ := fun _ : Fin n =>
          Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d)
        (f := fun _ : Fin n => fun y : Vec d => (0 : Vec d) + M *ᵥ y)
        (by
          intro i
          dsimp [M]
          fun_prop)
    have hCurry : Measure.map
        (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) => ℝ))
        (Measure.pi fun _ : (Σ _ : Fin n, Fin d) => gaussianReal (0 : ℝ) 1) =
        Measure.pi fun _ : Fin n =>
          Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d := by
      have h := MeasureTheory.Measure.infinitePi_map_piCurry
        (μ := fun _ : Fin n => fun _ : Fin d => gaussianReal (0 : ℝ) 1)
      simp only [MeasureTheory.Measure.infinitePi_eq_pi] at h
      simpa [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi] using h
    have hCongr : Measure.map
        (MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : Fin n, Fin d) => ℝ) eS)
        (Measure.pi fun _ : Fin m => gaussianReal (0 : ℝ) 1) =
        Measure.pi fun _ : (Σ _ : Fin n, Fin d) => gaussianReal (0 : ℝ) 1 := by
      exact (MeasureTheory.measurePreserving_piCongrLeft
        (μ := fun _ : (Σ _ : Fin n, Fin d) => gaussianReal (0 : ℝ) 1) eS).map_eq
    have hFlat : Measure.map F (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) =
        Measure.pi fun _ : Fin n =>
          Statlib.StatFoundation.RandomVariable.Gaussian.standardPi d := by
      have hFcomp : F = (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) => ℝ)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : Fin n, Fin d) => ℝ) eS) := by
        funext z i j
        change z (eS.symm ⟨i, j⟩) =
          ((Equiv.piCongrLeft (fun _ : (Σ _ : Fin n, Fin d) => ℝ) eS) z) ⟨i, j⟩
        rw [Equiv.piCongrLeft_apply]
        simp
      have hmap : Measure.map
          ((MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) => ℝ)) ∘
            (MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : Fin n, Fin d) => ℝ) eS))
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) =
          Measure.map (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) => ℝ))
            (Measure.map (MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : Fin n, Fin d) => ℝ) eS)
              (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m)) :=
        (MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)).symm
      have hStdM : Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m =
          Measure.pi fun _ : Fin m => gaussianReal (0 : ℝ) 1 := rfl
      rw [hFcomp, hmap, hStdM, hCongr, hCurry]
    let applyM : (Fin n → Vec d) → (Fin n → Vec d) :=
      fun x i => (0 : Vec d) + M *ᵥ x i
    have hPmap : P = Measure.map T
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) := by
      have hTF : applyM ∘ F = T := by
        funext z i j
        simp [applyM, T, F]
      have hmap2 : Measure.map applyM
          (Measure.map F (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m)) =
          Measure.map (applyM ∘ F)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) :=
        MeasureTheory.Measure.map_map (by fun_prop) (by fun_prop)
      dsimp [P]
      rw [hSample, ← hFlat, hmap2, hTF]
    have hBaseGauss : Statlib.StatFoundation.RandomVariable.Gaussian.IsCenteredGaussianVector
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m)
        (id : (Fin m → ℝ) → Fin m → ℝ)
        (1 : Matrix (Fin m) (Fin m) ℝ) := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · have hd0 : d = 0 := by
          rcases Nat.mul_eq_zero.mp hm0 with h | h
          · exact False.elim (Nat.ne_of_gt hn h)
          · exact h
        subst d
        refine ⟨measurable_id, ?_, ?_⟩
        · intro u
          simp [m, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
        · intro u
          simp [m, Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
      · have h := Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.canonicalGaussianVector_isCenteredGaussianVector
          hmpos (1 : Matrix (Fin m) (Fin m) ℝ) Matrix.PosSemidef.one
        simpa [Statlib.StatFoundation.RandomVariable.Gaussian.Slepian.identity_canonicalGaussianVector m] using h
    have hcoord : ∀ (i : Fin n) (a : Fin d), eS.symm ⟨i, a⟩ = e.symm (i, a) := by
      intro i a
      simp [eS, e]
    have hsumCoord : ∀ (z : Fin m → ℝ) (a : Fin d),
        (∑ l : Fin m, if (e l).2 = a then z l else 0) =
          ∑ i : Fin n, z (eS.symm ⟨i, a⟩) := by
      intro z a
      calc
        (∑ l : Fin m, if (e l).2 = a then z l else 0)
            = ∑ p : Fin n × Fin d,
                (if p.2 = a then z (e.symm p) else 0) := by
              simpa using (Equiv.sum_comp e
                (fun p : Fin n × Fin d => if p.2 = a then z (e.symm p) else 0))
        _ = ∑ i : Fin n, ∑ k : Fin d,
              (if k = a then z (e.symm (i, k)) else 0) := by
              rw [Fintype.sum_prod_type]
        _ = ∑ i : Fin n, z (e.symm (i, a)) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [Finset.sum_ite_eq']
              simp
        _ = ∑ i : Fin n, z (eS.symm ⟨i, a⟩) := by
              refine Finset.sum_congr rfl ?_
              intro i _
              rw [hcoord]
    let Wraw : (Fin m → ℝ) → Vec d := fun z =>
      Real.sqrt (n : ℝ) • sampleMean n (F z)
    let Rraw : (Fin m → ℝ) → Fin n → Vec d := fun z i =>
      F z i - sampleMean n (F z)
    let Rflat : (Fin m → ℝ) → Fin m → ℝ := fun z l =>
      Rraw z (e l).1 (e l).2
    let A0 : Matrix (Fin d) (Fin m) ℝ :=
      Matrix.of fun a l => (Real.sqrt (n : ℝ) / (n : ℝ)) *
        (if (e l).2 = a then (1 : ℝ) else 0)
    let B0 : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun k l => (if k = l then (1 : ℝ) else 0) -
        (1 / (n : ℝ)) * (if (e l).2 = (e k).2 then (1 : ℝ) else 0)
    have hWraw : Wraw = fun z => A0.mulVec z := by
      funext z a
      have h1 : Wraw z a = (Real.sqrt (n : ℝ) / (n : ℝ)) *
          ∑ i : Fin n, z (eS.symm ⟨i, a⟩) := by
        simp [Wraw, sampleMean, F, Finset.sum_apply]
        ring
      have h3 : A0.mulVec z a = ∑ l : Fin m,
          (Real.sqrt (n : ℝ) / (n : ℝ)) *
            (if (e l).2 = a then (1 : ℝ) else 0) * z l := by
        rw [show A0.mulVec z a = ∑ l : Fin m, A0 a l * z l from by
          simp [Matrix.mulVec, dotProduct]]
        refine Finset.sum_congr rfl ?_
        intro l _
        by_cases hla : (e l).2 = a
        · simp [A0, hla, mul_assoc]
        · simp [A0, hla]
      have h4 : (∑ l : Fin m, (Real.sqrt (n : ℝ) / (n : ℝ)) *
            (if (e l).2 = a then (1 : ℝ) else 0) * z l) =
          (Real.sqrt (n : ℝ) / (n : ℝ)) *
            ∑ l : Fin m, (if (e l).2 = a then z l else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro l _
        by_cases hla : (e l).2 = a
        · simp [hla, mul_assoc]
        · simp [hla]
      calc
        Wraw z a = (Real.sqrt (n : ℝ) / (n : ℝ)) *
            ∑ i : Fin n, z (eS.symm ⟨i, a⟩) := h1
        _ = (Real.sqrt (n : ℝ) / (n : ℝ)) *
            ∑ l : Fin m, (if (e l).2 = a then z l else 0) := by
              rw [hsumCoord]
        _ = A0.mulVec z a := by
              rw [h3, ← h4]
    have hFflat : ∀ (z : Fin m → ℝ) (k : Fin m),
        F z (e k).1 (e k).2 = z k := by
      intro z k
      simpa [F, eS, e] using congrArg z (Equiv.symm_apply_apply e k)
    have hRflat : Rflat = fun z => B0.mulVec z := by
      funext z k
      have h1 : Rflat z k = z k - (1 / (n : ℝ)) *
          ∑ i : Fin n, z (eS.symm ⟨i, (e k).2⟩) := by
        simp [Rflat, Rraw, sampleMean, F, Finset.sum_apply, hFflat]
      have h3 : B0.mulVec z k = ∑ l : Fin m,
          ((if k = l then (1 : ℝ) else 0) -
            (1 / (n : ℝ)) * (if (e l).2 = (e k).2 then (1 : ℝ) else 0)) * z l := by
        rw [show B0.mulVec z k = ∑ l : Fin m, B0 k l * z l from by
          simp [Matrix.mulVec, dotProduct]]
        refine Finset.sum_congr rfl ?_
        intro l _
        simp [B0]
      have h4 : (∑ l : Fin m,
          ((if k = l then (1 : ℝ) else 0) -
            (1 / (n : ℝ)) * (if (e l).2 = (e k).2 then (1 : ℝ) else 0)) * z l) =
          z k - (1 / (n : ℝ)) *
            ∑ l : Fin m, (if (e l).2 = (e k).2 then z l else 0) := by
        have hfirst : (∑ l : Fin m, (if k = l then (1 : ℝ) else 0) * z l) = z k := by
          rw [show (∑ l : Fin m, (if k = l then (1 : ℝ) else 0) * z l) =
              ∑ l : Fin m, (if k = l then z l else 0) from by
            refine Finset.sum_congr rfl ?_
            intro l _
            by_cases hkl : k = l <;> simp [hkl]]
          simpa using (Finset.sum_ite_eq Finset.univ k (fun l => z l))
        have hsplit : (∑ l : Fin m,
            ((if k = l then (1 : ℝ) else 0) -
              (1 / (n : ℝ)) * (if (e l).2 = (e k).2 then (1 : ℝ) else 0)) * z l) =
            (∑ l : Fin m, (if k = l then (1 : ℝ) else 0) * z l) -
            (∑ l : Fin m, ((1 / (n : ℝ)) *
              (if (e l).2 = (e k).2 then (1 : ℝ) else 0)) * z l) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl ?_
          intro l _
          ring
        have hsecond : (∑ l : Fin m, ((1 / (n : ℝ)) *
              (if (e l).2 = (e k).2 then (1 : ℝ) else 0)) * z l) =
            (1 / (n : ℝ)) * ∑ l : Fin m,
              (if (e l).2 = (e k).2 then z l else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro l _
          by_cases hc : (e l).2 = (e k).2 <;> simp [hc, mul_assoc]
        calc
          (∑ l : Fin m,
            ((if k = l then (1 : ℝ) else 0) -
              (1 / (n : ℝ)) * (if (e l).2 = (e k).2 then (1 : ℝ) else 0)) * z l)
              = (∑ l : Fin m, (if k = l then (1 : ℝ) else 0) * z l) -
                (∑ l : Fin m, ((1 / (n : ℝ)) *
                  (if (e l).2 = (e k).2 then (1 : ℝ) else 0)) * z l) := hsplit
          _ = z k - (1 / (n : ℝ)) *
                ∑ l : Fin m, (if (e l).2 = (e k).2 then z l else 0) := by
                rw [hfirst, hsecond]
      calc
        Rflat z k = z k - (1 / (n : ℝ)) *
            ∑ i : Fin n, z (eS.symm ⟨i, (e k).2⟩) := h1
        _ = z k - (1 / (n : ℝ)) *
            ∑ l : Fin m, (if (e l).2 = (e k).2 then z l else 0) := by
              rw [hsumCoord]
        _ = B0.mulVec z k := by
              rw [h3]
              exact h4.symm
    have hcount : ∀ a : Fin d,
        (∑ k : Fin m, if (e k).2 = a then (1 : ℝ) else 0) = (n : ℝ) := by
      intro a
      have h := hsumCoord (fun _ : Fin m => (1 : ℝ)) a
      simpa using h
    have hcross : ∀ (a : Fin d) (b : Fin m),
        ∑ k : Fin m, ∑ l : Fin m,
          A0 a k * (1 : Matrix (Fin m) (Fin m) ℝ) k l * B0 b l = 0 := by
      intro a b
      have hinner : ∀ k : Fin m,
          (∑ l : Fin m,
            A0 a k * (1 : Matrix (Fin m) (Fin m) ℝ) k l * B0 b l) =
            A0 a k * B0 b k := by
        intro k
        rw [show (∑ l : Fin m,
            A0 a k * (1 : Matrix (Fin m) (Fin m) ℝ) k l * B0 b l) =
            ∑ l : Fin m, (if k = l then A0 a k * B0 b l else 0) from by
          refine Finset.sum_congr rfl ?_
          intro l _
          by_cases hkl : k = l
          · subst l
            simp [Matrix.one_apply]
          · simp [Matrix.one_apply, hkl]]
        simpa using (Finset.sum_ite_eq Finset.univ k (fun l => A0 a k * B0 b l))
      rw [Finset.sum_congr rfl (fun k _ => hinner k)]
      let c : ℝ := Real.sqrt (n : ℝ) / (n : ℝ)
      let δ : Fin m → ℝ := fun k => if (e k).2 = a then (1 : ℝ) else 0
      have hA : ∀ k : Fin m, A0 a k = c * δ k := by
        intro k
        simp [A0, c, δ]
      have hB : ∀ k : Fin m, B0 b k =
          (if b = k then (1 : ℝ) else 0) -
            (1 / (n : ℝ)) * (if (e k).2 = (e b).2 then (1 : ℝ) else 0) := by
        intro k
        simp [B0]
      have hsum1 : (∑ k : Fin m, (c * δ k) *
            (if b = k then (1 : ℝ) else 0)) = c * δ b := by
        rw [show (∑ k : Fin m, (c * δ k) *
              (if b = k then (1 : ℝ) else 0)) =
              ∑ k : Fin m, (if b = k then c * δ k else 0) from by
          refine Finset.sum_congr rfl ?_
          intro k _
          by_cases hbk : b = k <;> simp [hbk]]
        simpa using (Finset.sum_ite_eq Finset.univ b (fun k => c * δ k))
      have hsum2 : (∑ k : Fin m,
            (c * δ k) * ((1 / (n : ℝ)) *
              (if (e k).2 = (e b).2 then (1 : ℝ) else 0))) = c * δ b := by
        by_cases hab : (e b).2 = a
        · have hδb : δ b = (1 : ℝ) := by simp [δ, hab]
          have hcond : ∀ k : Fin m,
              (if (e k).2 = (e b).2 then (1 : ℝ) else 0) = δ k := by
            intro k
            dsimp [δ]
            rw [hab]
          calc
            (∑ k : Fin m, (c * δ k) * ((1 / (n : ℝ)) *
                (if (e k).2 = (e b).2 then (1 : ℝ) else 0)))
                = (∑ k : Fin m, (c / (n : ℝ)) * δ k) := by
                  refine Finset.sum_congr rfl ?_
                  intro k _
                  rw [hcond k]
                  have hδ2 : δ k * δ k = δ k := by
                    by_cases hk : (e k).2 = a <;> simp [δ, hk]
                  calc
                    (c * δ k) * ((1 / (n : ℝ)) * δ k)
                        = (c / (n : ℝ)) * (δ k * δ k) := by ring
                    _ = (c / (n : ℝ)) * δ k := by rw [hδ2]
            _ = (c / (n : ℝ)) * ∑ k : Fin m, δ k := by rw [Finset.mul_sum]
            _ = (c / (n : ℝ)) * (n : ℝ) := by
                  congr 1
                  exact hcount a
            _ = c := by
                  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
                  exact div_mul_cancel₀ c hnR
            _ = c * δ b := by rw [hδb, mul_one]
        · have hδb : δ b = 0 := by simp [δ, hab]
          have hzero : ∀ k : Fin m,
              (c * δ k) * ((1 / (n : ℝ)) *
                (if (e k).2 = (e b).2 then (1 : ℝ) else 0)) = 0 := by
            intro k
            by_cases hk : (e k).2 = a
            · have hk2 : (e k).2 ≠ (e b).2 := fun h => hab (by rw [← h]; exact hk)
              have hδk : δ k = (1 : ℝ) := by simp [δ, hk]
              rw [hδk, if_neg hk2]
              simp
            · simp [δ, hk]
          rw [Finset.sum_eq_zero (fun k _ => hzero k), hδb]
          simp
      have hprod : ∀ k : Fin m, A0 a k * B0 b k =
          (c * δ k) * (if b = k then (1 : ℝ) else 0) -
            (c * δ k) * ((1 / (n : ℝ)) *
              (if (e k).2 = (e b).2 then (1 : ℝ) else 0)) := by
        intro k
        rw [hA k, hB k, mul_sub]
      rw [Finset.sum_congr rfl (fun k _ => hprod k),
        Finset.sum_sub_distrib, hsum1, hsum2, sub_self]
    haveI hStdMProb : IsProbabilityMeasure
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) := by
      dsimp [Statlib.StatFoundation.RandomVariable.Gaussian.standardPi]
      infer_instance
    have hrawFlat : IndepFun
        (fun z : Fin m → ℝ => A0.mulVec z)
        (fun z : Fin m → ℝ => B0.mulVec z)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) :=
      Statlib.StatFoundation.RandomVariable.Gaussian.centeredGaussian_linearImages_indep
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m)
        (id : (Fin m → ℝ) → Fin m → ℝ)
        (1 : Matrix (Fin m) (Fin m) ℝ) hBaseGauss Matrix.PosSemidef.one
        A0 B0 hcross
    have hraw : IndepFun Wraw Rflat
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) := by
      rw [hWraw, hRflat]
      exact hrawFlat
    have hFm : Measurable F := by
      have hFcomp : F = (MeasurableEquiv.piCurry (fun (_ : Fin n) (_ : Fin d) => ℝ)) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : (Σ _ : Fin n, Fin d) => ℝ) eS) := by
        funext z i j
        change z (eS.symm ⟨i, j⟩) =
          ((Equiv.piCongrLeft (fun _ : (Σ _ : Fin n, Fin d) => ℝ) eS) z) ⟨i, j⟩
        rw [Equiv.piCongrLeft_apply]
        simp
      rw [hFcomp]
      fun_prop
    have happlyMm : Measurable applyM := by fun_prop
    have hTm : Measurable T := by
      have hTFapply : T = applyM ∘ F := by
        funext z i
        simp [T, applyM, F]
      rw [hTFapply]
      exact happlyMm.comp hFm
    have hWTm : Measurable (W ∘ T) := hWm.comp hTm
    have hRTm : Measurable (R ∘ T) := hRm.comp hTm
    have hWT : W ∘ T = (fun y : Vec d => M *ᵥ y) ∘ Wraw := by
      funext z
      have hTz : T z = fun i : Fin n => M *ᵥ F z i := rfl
      calc
        (W ∘ T) z = Real.sqrt (n : ℝ) •
            sampleMean n (fun i : Fin n => M *ᵥ F z i) := by
              rw [Function.comp_apply]
        _ = Real.sqrt (n : ℝ) •
            ((1 / (n : ℝ)) • ∑ i : Fin n, M *ᵥ F z i) := rfl
        _ = Real.sqrt (n : ℝ) •
            ((1 / (n : ℝ)) • M *ᵥ (∑ i : Fin n, F z i)) := by
              rw [← Matrix.mulVec_sum]
        _ = (Real.sqrt (n : ℝ) * (1 / (n : ℝ))) •
            M *ᵥ (∑ i : Fin n, F z i) := by rw [smul_smul]
        _ = M *ᵥ ((Real.sqrt (n : ℝ) * (1 / (n : ℝ))) •
            (∑ i : Fin n, F z i)) := by rw [Matrix.mulVec_smul]
        _ = M *ᵥ Wraw z := by
              congr 1
              dsimp [Wraw, sampleMean]
              rw [smul_smul]
        _ = ((fun y : Vec d => M *ᵥ y) ∘ Wraw) z := by rw [Function.comp_apply]
    have hFRflat : ∀ z : Fin m → ℝ, F (Rflat z) = Rraw z := by
      intro z
      funext i a
      have hc := hcoord i a
      simp [F, Rflat, hc]
    have hRT : R ∘ T =
        (fun w : Fin m → ℝ => applyM (F w)) ∘ Rflat := by
      funext z
      funext i
      have hcoordR : R (T z) i = M *ᵥ Rraw z i := by
        have hTz : T z = fun j : Fin n => M *ᵥ F z j := rfl
        calc
          R (T z) i = T z i - sampleMean n (T z) := rfl
          _ = M *ᵥ F z i - sampleMean n (fun j : Fin n => M *ᵥ F z j) := by
                rw [hTz]
          _ = M *ᵥ F z i -
                (1 / (n : ℝ)) • ∑ j : Fin n, M *ᵥ F z j := rfl
          _ = M *ᵥ F z i -
                (1 / (n : ℝ)) • M *ᵥ (∑ j : Fin n, F z j) := by
                rw [← Matrix.mulVec_sum]
          _ = M *ᵥ F z i -
                M *ᵥ ((1 / (n : ℝ)) • ∑ j : Fin n, F z j) := by
                rw [Matrix.mulVec_smul]
          _ = M *ᵥ (F z i -
                (1 / (n : ℝ)) • ∑ j : Fin n, F z j) := by
                rw [Matrix.mulVec_sub]
          _ = M *ᵥ Rraw z i := rfl
      change R (T z) i = applyM (F (Rflat z)) i
      rw [hFRflat z]
      exact hcoordR.trans (by simp [applyM])
    have hWT_RT : IndepFun (W ∘ T) (R ∘ T)
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) := by
      rw [hWT, hRT]
      exact hraw.comp (φ := fun y : Vec d => M *ᵥ y)
        (ψ := fun w : Fin m → ℝ => applyM (F w))
        (by fun_prop) ((happlyMm).comp hFm)
    let pair : (Fin n → Vec d) → Vec d × (Fin n → Vec d) :=
      fun x => (W x, R x)
    have hPairm : Measurable pair :=
      Measurable.prod (f := pair)
        (by simpa [pair] using hWm) (by simpa [pair] using hRm)
    have hiffQ := ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (μ := Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m)
      (f := W ∘ T) (g := R ∘ T) hWTm.aemeasurable hRTm.aemeasurable
    have hQpair : Measure.map (fun z : Fin m → ℝ => (W (T z), R (T z)))
        (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) =
        (Measure.map (W ∘ T)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m)).prod
          (Measure.map (R ∘ T)
            (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m)) :=
      hiffQ.mp hWT_RT
    have hWP : Measure.map W P =
        Measure.map (W ∘ T)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) := by
      rw [hPmap]
      exact MeasureTheory.Measure.map_map hWm hTm
    have hRP : Measure.map R P =
        Measure.map (R ∘ T)
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) := by
      rw [hPmap]
      exact MeasureTheory.Measure.map_map hRm hTm
    have hPairP : Measure.map pair P =
        Measure.map (fun z : Fin m → ℝ => (W (T z), R (T z)))
          (Statlib.StatFoundation.RandomVariable.Gaussian.standardPi m) := by
      rw [hPmap]
      simpa [pair, Function.comp_def] using
        (MeasureTheory.Measure.map_map hPairm hTm)
    have hprodEq : Measure.map pair P =
        (Measure.map W P).prod (Measure.map R P) := by
      rw [hPairP, hWP, hRP]
      exact hQpair
    have hiffP := ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (μ := P) (f := W) (g := R) hWm.aemeasurable hRm.aemeasurable
    exact hiffP.mpr (by simpa [pair] using hprodEq)
  exact h_indep
  /- @proof-region region.target-node.session.ef9f7b535d61af99 end -/

end Statlib.Imported

