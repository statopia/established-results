import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_5b9be9ff3e294584a0ce
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ExternalNodes.Node_e5bd168de5a04e059679

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22


open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem finite_benchmark_bound_99a4f79d : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {p m : ℕ}
    (Theta : Set (Vec p)) (hopen : IsOpen Theta)
    (theta0 : Vec p) (hzero : theta0 ∈ Theta)
    (P : Vec p → ProbabilityMeasure X) (mu : Measure X) (density : Vec p → X → ℝ)
    (hdensity : ∀ theta : Vec p, theta ∈ Theta →
      Measurable (density theta) ∧ (∀ᵐ x ∂mu, 0 ≤ density theta x) ∧
        (P theta : Measure X) = mu.withDensity (fun x : X => ENNReal.ofReal (density theta x)))
    (score : X → Vec p) (hscore : Measurable score)
    (hscoreL2 : MemLp score 2 (P theta0 : Measure X))
    (hdqm : DQM mu density Theta theta0 score)
    (hcenter : (∫ x, score x ∂(P theta0 : Measure X)) = 0)
    (hFisher : (fisher (P theta0 : Measure X) score).PosDef)
    (J : Vec p →L[ℝ] Vec m)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (lam : ℝ≥0∞) (hlam : lam < ⊤),
    let P0 : Measure X := (P theta0 : Measure X)
    ∃ (part : PositivePartition P0) (K : Kernel (CountSpace part.size) (Vec m))
      (C : ℝ≥0∞),
      profilePrivate kappa K ∧ C < ⊤ ∧
        (∀ h : Vec p,
          (∫⁻ a, ∫⁻ z, Efficiency41.loss W z (J h) ∂(K a)
            ∂(gaussianCount part score lam.toReal h)) ≤ C) ∧
        projectiveBenchmark P0 score J W kappa lam ≤ C := by
  /- @proof-region region.target-node.session.de06b78cecdef310 begin -/
  classical
  intro X _ _ p m Theta hopen theta0 hzero P mu density hdensity score hscore
    hscoreL2 hdqm hcenter hFisher J W hW kappa hkappa lam hlam
  dsimp only
  have hex :=
    PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.paper_156c0183d48647038cb71783d616c931
      Theta hopen theta0 hzero P mu density hdensity score hscore hscoreL2 hdqm hFisher
  obtain ⟨parts, _, _, _, _, _, hpos⟩ := hex
  obtain ⟨n, hn⟩ := hpos.exists
  have hwitness : ∃ (part : PositivePartition (P theta0 : Measure X))
      (K : Kernel (CountSpace part.size) (Vec m)) (C : ℝ≥0∞),
      profilePrivate kappa K ∧ C < ⊤ ∧ ∀ h : Vec p,
        (∫⁻ a, ∫⁻ z, Efficiency41.loss W z (J h) ∂(K a)
          ∂(gaussianCount part score lam.toReal h)) ≤ C := by
    let src := parts n
    dsimp [src] at hn
    unfold PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions.partitionInformation at hn
    unfold PaperProofTasks.job_paper_156c0183d48647038cb71783d616c931.Statlib.Imported.ScorePartitions.cellDerivative at hn
    let part : PositivePartition (P theta0 : Measure X) :=
      ⟨src.size, src.label, src.measurable_label, src.positive⟩
    let B : Matrix (Fin part.size) (Fin p) ℝ := fun i j =>
      ∫ x in part.label ⁻¹' {i}, score x j ∂(P theta0 : Measure X)
    have hBpos : ((B.transpose * Matrix.diagonal (fun j => (cellProb part j)⁻¹)) * B).PosDef := hn
    have hcoord (j : Fin p) : Integrable (fun x => score x j) (P theta0 : Measure X) := by
      let L : Vec p →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
        (EuclideanSpace.equiv (Fin p) ℝ).toContinuousLinearMap
      exact (L.comp_memLp' hscoreL2).integrable (by norm_num)
    have hmul (h : Vec p) : cellShift part score h = B.mulVec (fun j => h j) := by
      funext i
      unfold cellShift scoreEval
      rw [integral_finset_sum _ (fun j _ => (hcoord j).restrict.const_mul (h j))]
      simp only [integral_const_mul, Matrix.mulVec, dotProduct, B, mul_comm]
    let BL : Vec p →ₗ[ℝ] (Fin part.size → ℝ) :=
      B.mulVecLin.comp (EuclideanSpace.equiv (Fin p) ℝ).toLinearEquiv.toLinearMap
    have hBL : Function.Injective BL := by
      apply (LinearMap.ker_eq_bot).mp
      rw [Submodule.eq_bot_iff]
      intro h hh
      change B.mulVec (fun j => h j) = 0 at hh
      by_contra hne
      have hne' : (fun j => h j) ≠ 0 := by
        intro he
        apply hne
        exact (EuclideanSpace.equiv (Fin p) ℝ).injective he
      have hp := hBpos.dotProduct_mulVec_pos hne'
      rw [← Matrix.mulVec_mulVec, hh, Matrix.mulVec_zero] at hp
      simp at hp
    obtain ⟨D, hD⟩ := LinearMap.exists_leftInverse_of_injective BL
      ((LinearMap.ker_eq_bot).mpr hBL)
    have hleft (h : Vec p) : D (cellShift part score h) = h := by
      rw [hmul]
      exact DFunLike.congr_fun hD h
    let T : (Fin part.size → ℝ) →L[ℝ] Vec m :=
      (2 / Real.sqrt (1 + lam.toReal)) • J.comp D.toContinuousLinearMap
    obtain ⟨nu, hnu, _, L, hL, hLlaw⟩ :=
      PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.paper_851b789ed48e4a0faf7157b60f7036c1
        T kappa hkappa
    unfold PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.linearQueryProfilePrivate at hL
    let f : CountSpace part.size → (Fin part.size → ℝ) := fun a i => a.val i / 2
    have hf : Measurable f := by
      apply measurable_pi_lambda
      intro i
      exact ((measurable_pi_apply i).comp measurable_subtype_coe).div_const 2
    let K := L.comap f hf
    have hdist (a b : CountSpace part.size) : ‖f a - f b‖ ≤ countDist a b := by
      have hnonneg : 0 ≤ countDist a b := by
        unfold countDist
        positivity
      apply (pi_norm_le_iff_of_nonneg hnonneg).2
      intro i
      change ‖a.val i / 2 - b.val i / 2‖ ≤ _
      rw [← sub_div, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      unfold countDist
      have hi : |a.val i - b.val i| ≤ ∑ j : Fin part.size, |a.val j - b.val j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (a.val j - b.val j)) (Finset.mem_univ i)
      linarith
    have hK : profilePrivate kappa K := by
      letI : IsMarkovKernel L := hL.1
      refine ⟨Kernel.IsMarkovKernel.comap L hf, ?_⟩
      intro a b A hA
      rw [show K a = L (f a) from Kernel.comap_apply L hf a,
        show K b = L (f b) from Kernel.comap_apply L hf b]
      have he (d e : ℝ) (hle : d ≤ e) : Real.exp (kappa * d) ≤ Real.exp (kappa * e) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hkappa.1)
      have hd := hdist a b
      have hp : Efficiency41.phi kappa ‖f a - f b‖ ≤ Efficiency41.phi kappa (countDist a b) := by
        unfold Efficiency41.phi
        split_ifs with hz
        · exact hd
        · exact div_le_div_of_nonneg_right (sub_le_sub_right (he _ _ hd) 1) hkappa.1
      refine (hL.2 (f a) (f b) A hA).trans ?_
      exact add_le_add (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (he _ _ hd)) _)
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hkappa.2)))
    have hpi : ∑ i : Fin part.size, cellProb part i = 1 := by
      unfold cellProb
      rw [sum_measureReal_preimage_singleton Finset.univ
        (fun y _ => (measurableSet_singleton y).preimage part.measurable_label)]
      simp [Measure.real]
    have hsum (h : Vec p) : ∑ i : Fin part.size, cellShift part score h i = 0 := by
      let S : Fin part.size → Set X := fun i => part.label ⁻¹' {i}
      have hS : (⋃ i, S i) = Set.univ := by
        ext x
        simp [S]
      have hdisj : Pairwise (Function.onFun Disjoint S) := by
        intro i j hij
        apply Set.disjoint_left.mpr
        intro x hi hj
        exact hij ((show part.label x = i from hi).symm.trans (show part.label x = j from hj))
      have hint : Integrable (scoreEval score h) (P theta0 : Measure X) := by
        unfold scoreEval
        exact integrable_finset_sum _ (fun j _ => (hcoord j).const_mul (h j))
      change (∑ i, ∫ x in S i, scoreEval score h x ∂(P theta0 : Measure X)) = 0
      have hu := integral_iUnion
        (fun i => (measurableSet_singleton i).preimage part.measurable_label) hdisj hint.integrableOn
      rw [tsum_fintype, hS, Measure.restrict_univ] at hu
      rw [← hu]
      unfold scoreEval
      rw [integral_finset_sum _ (fun j _ => (hcoord j).const_mul (h j))]
      apply Finset.sum_eq_zero
      intro j _
      rw [integral_const_mul]
      let L' : Vec p →L[ℝ] ℝ := (ContinuousLinearMap.proj j).comp
        (EuclideanSpace.equiv (Fin p) ℝ).toContinuousLinearMap
      have hj := L'.integral_comp_comm (hscoreL2.integrable (by norm_num))
      change (∫ x, score x j ∂(P theta0 : Measure X)) = _ at hj
      rw [hj, hcenter, map_zero, mul_zero]
    let g : (Fin part.size → ℝ) → (Fin part.size → ℝ) := fun u i =>
      Real.sqrt lam.toReal * (u i - cellProb part i * ∑ j, u j)
    let U : Measure (Fin part.size → ℝ) := Measure.pi (fun j =>
      gaussianReal 0 ⟨cellProb part j, le_of_lt (part.positive j)⟩)
    let A (h : Vec p) (u : Fin part.size → ℝ) : CountSpace part.size :=
      ⟨Real.sqrt (1 + lam.toReal) • cellShift part score h + g u, by
        change (∑ i, (Real.sqrt (1 + lam.toReal) * cellShift part score h i +
          Real.sqrt lam.toReal * (u i - cellProb part i * ∑ j, u j))) = 0
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_add,
          ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, hpi, one_mul,
          sub_self, mul_zero]⟩
    have hg : Measurable g := by
      unfold g
      fun_prop
    have hA (h : Vec p) : Measurable (A h) := by
      apply Measurable.subtype_mk
      change Measurable (fun u => Real.sqrt (1 + lam.toReal) • cellShift part score h + g u)
      fun_prop
    have hcount (h : Vec p) : gaussianCount part score lam.toReal h = U.map (A h) := by
      have hs : MeasurableSet {v : Fin part.size → ℝ | (∑ j, v j) = 0} := by
        have hc : Continuous (fun v : Fin part.size → ℝ => ∑ j, v j) := by fun_prop
        exact (measurableSet_singleton (0 : ℝ)).preimage hc.measurable
      let e : CountSpace part.size → (Fin part.size → ℝ) := Subtype.val
      have he : MeasurableEmbedding e := MeasurableEmbedding.subtype_coe hs
      change Measure.comap e (Measure.map (e ∘ A h) U) = _
      rw [← Measure.map_map he.measurable (hA h), he.comap_map]
    let G : (Fin part.size → ℝ) → Vec m := fun u =>
      (Real.sqrt (1 + lam.toReal))⁻¹ • J (D (g u))
    have hquery (h : Vec p) (u : Fin part.size → ℝ) : T (f (A h u)) = J h + G u := by
      have hfA : f (A h u) = (2 : ℝ)⁻¹ •
          (Real.sqrt (1 + lam.toReal) • cellShift part score h + g u) := by
        funext i
        change _ / 2 = (2 : ℝ)⁻¹ * _
        ring
      have hs : Real.sqrt (1 + lam.toReal) ≠ 0 := by positivity
      rw [hfA]
      have hl : D.toContinuousLinearMap (cellShift part score h) = h := hleft h
      simp only [T, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, map_add, hl, G, smul_add, smul_smul]
      have he₁ : ((2 : ℝ)⁻¹ * Real.sqrt (1 + lam.toReal) * (2 / Real.sqrt (1 + lam.toReal))) = 1 := by
        field_simp
      have he₂ : ((2 : ℝ)⁻¹ * (2 / Real.sqrt (1 + lam.toReal))) = (Real.sqrt (1 + lam.toReal))⁻¹ := by
        field_simp
      rw [he₁, he₂, one_smul]
      rfl
    have hlaw (a : CountSpace part.size) : K a = (nu : Measure (Vec m)).map (fun z => T (f a) + z) :=
      (Kernel.comap_apply L hf a).trans (hLlaw (f a))
    have hmeasLoss (w : Vec m) : Measurable (fun z => Efficiency41.loss W z w) := by
      unfold Efficiency41.loss
      apply ENNReal.measurable_ofReal.comp
      have hc : Continuous (fun z : Vec m => ∑ i : Fin m, (z i - w i) *
          ∑ j : Fin m, W i j * (z j - w j)) := by fun_prop
      exact hc.measurable
    have hrisk (h : Vec p) :
        (∫⁻ a, ∫⁻ z, Efficiency41.loss W z (J h) ∂(K a)
          ∂(gaussianCount part score lam.toReal h)) =
        ∫⁻ u, ∫⁻ z, Efficiency41.loss W (G u + z) 0 ∂(nu : Measure (Vec m)) ∂U := by
      rw [hcount, lintegral_map ((hmeasLoss (J h)).lintegral_kernel) (hA h)]
      apply lintegral_congr
      intro u
      rw [hlaw, lintegral_map (hmeasLoss (J h)) (by fun_prop), hquery]
      apply lintegral_congr
      intro z
      unfold Efficiency41.loss
      have he (i : Fin m) : (J h + G u + z) i - (J h) i = (G u + z) i - (0 : Vec m) i := by
        change (J h i + G u i + z i) - J h i = G u i + z i - 0
        ring
      simp only [he]
    have hU : MemLp (fun u : Fin part.size → ℝ => u) 2 U := by
      apply memLp_pi_iff.mpr
      intro i
      let V := fun j : Fin part.size => gaussianReal 0 ⟨cellProb part j, le_of_lt (part.positive j)⟩
      have hp : MeasurePreserving (Function.eval i) U (V i) := by
        refine ⟨measurable_pi_apply i, ?_⟩
        change Measure.map (Function.eval i) (Measure.pi V) = V i
        rw [Measure.pi_map_eval]
        simp [V]
      have hm : MemLp id 2 (V i) := memLp_id_gaussianReal 2
      exact hm.comp_measurePreserving hp
    let gL : (Fin part.size → ℝ) →ₗ[ℝ] (Fin part.size → ℝ) :=
      { toFun := g
        map_add' := by
          intro x y
          funext i
          change Real.sqrt lam.toReal * ((x i + y i) - cellProb part i * ∑ j, (x j + y j)) =
            Real.sqrt lam.toReal * (x i - cellProb part i * ∑ j, x j) +
            Real.sqrt lam.toReal * (y i - cellProb part i * ∑ j, y j)
          rw [Finset.sum_add_distrib]
          ring
        map_smul' := by
          intro c x
          funext i
          change Real.sqrt lam.toReal * (c * x i - cellProb part i * ∑ j, c * x j) =
            c * (Real.sqrt lam.toReal * (x i - cellProb part i * ∑ j, x j))
          rw [← Finset.mul_sum]
          ring }
    have hG : MemLp G 2 U := by
      let F := (Real.sqrt (1 + lam.toReal))⁻¹ •
        J.comp (D.toContinuousLinearMap.comp gL.toContinuousLinearMap)
      exact F.comp_memLp' hU
    let V : Measure (Vec m) := nu
    letI : IsProbabilityMeasure V := inferInstanceAs (IsProbabilityMeasure (nu : Measure (Vec m)))
    letI : IsProbabilityMeasure U := by
      dsimp [U]
      infer_instance
    let E : (Fin part.size → ℝ) × Vec m → Vec m := fun uz => G uz.1 + uz.2
    have hE : MemLp E 2 (U.prod V) :=
      (hG.comp_measurePreserving measurePreserving_fst).add
        (hnu.comp_measurePreserving measurePreserving_snd)
    have hEi (i : Fin m) : MemLp (fun uz => E uz i) 2 (U.prod V) :=
      memLp_piLp_iff.mp hE i
    let Q : ((Fin part.size → ℝ) × Vec m) → ℝ := fun uz =>
      ∑ i : Fin m, E uz i * ∑ j : Fin m, W i j * E uz j
    have hQ : Integrable Q (U.prod V) := by
      unfold Q
      simp only [Finset.mul_sum]
      refine integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => ?_))
      have hj : MemLp (fun uz => W i j * E uz j) 2 (U.prod V) := (hEi j).const_smul (W i j)
      exact (hEi i).integrable_mul hj
    let C := ∫⁻ uz, ENNReal.ofReal (Q uz) ∂(U.prod V)
    have hC : C < ⊤ := hQ.lintegral_lt_top
    have hCeq : C = ∫⁻ u, ∫⁻ z, Efficiency41.loss W (G u + z) 0 ∂V ∂U := by
      unfold C
      have hmeas : AEMeasurable (fun uz => ENNReal.ofReal (Q uz)) (U.prod V) :=
        ENNReal.measurable_ofReal.comp_aemeasurable hQ.aemeasurable
      rw [lintegral_prod _ hmeas]
      simp only [Efficiency41.loss, Q, E, PiLp.zero_apply, sub_zero]
    refine ⟨part, K, C, hK, hC, fun h => ?_⟩
    rw [hrisk, hCeq]
  obtain ⟨part, K, C, hK, hC, hbound⟩ := hwitness
  refine ⟨part, K, C, hK, hC, hbound, ?_⟩
  unfold projectiveBenchmark
  rw [if_neg (ne_of_lt hlam)]
  refine iSup_le fun R => ?_
  refine (iInf_le _ part).trans ?_
  unfold partitionBenchmark
  exact (iInf_le _ ⟨K, hK⟩).trans (iSup_le fun h => hbound h.val)
  /- @proof-region region.target-node.session.de06b78cecdef310 end -/

end Statlib.Imported

