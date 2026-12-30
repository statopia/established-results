import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ProvedNodes.Node_2317753716_d6d3f02b_e9337a30
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.ExternalNodes.Node_2bb6197422434e66bad0

namespace PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants
open EndpointConstants

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.EndpointConstants then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.EndpointConstants))
open _root_.PaperProofTasks.job_paper_fd15edea3fe345489d38a70cd2606bb2.Statlib.Imported.EndpointConstants

set_option autoImplicit false in
theorem fixed_partition_linear_release_d61c5030 : ∀ {X : Type*} [MeasurableSpace X] {p m : ℕ}
    (P0 : Measure X) [IsProbabilityMeasure P0]
    (s : X → Vec p) (hs : Measurable s) (hsL2 : MemLp s 2 P0)
    (hs_centered : (∫ x, s x ∂P0) = 0)
    (part : PositivePartition P0) (J : Vec p →L[ℝ] Vec m)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1),
    let B : Matrix (Fin part.size) (Fin p) ℝ :=
      fun i j => ∫ x in part.label ⁻¹' {i}, s x j ∂P0
    let Ipart : Matrix (Fin p) (Fin p) ℝ :=
      B.transpose * (Matrix.diagonal (cellProb part))⁻¹ * B
    let Jmat : Matrix (Fin m) (Fin p) ℝ := derivativeMatrix J
    Ipart.PosDef →
      ∃ c : ℝ, 0 ≤ c ∧
        ∀ (lam R : ℝ), 0 < lam → 0 < R →
          partitionBenchmark part s J W kappa lam R ≤
            ENNReal.ofReal ((lam / (1 + lam)) *
              Matrix.trace (W * Jmat * Ipart⁻¹ * Jmat.transpose) + c / (1 + lam)) := by
  /- @proof-region region.target-node.session.28e6c36efcbcb9b2 begin -/
  classical
  intro X _ p m P0 _ s hs hsL2 hs_centered part J W hW kappa hkappa B Ipart Jmat hI
  let D := Matrix.diagonal (cellProb part)
  let T := Jmat * Ipart⁻¹ * B.transpose * D⁻¹
  have hIdef : Ipart = B.transpose * D⁻¹ * B := rfl
  have hIdet : IsUnit Ipart.det := by
    have hu := hI.isUnit
    exact isUnit_iff_ne_zero.mpr (by
      intro hz
      obtain ⟨u, hu⟩ := hu
      have hdet : Ipart.det * (↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ).det = 1 := by
        rw [← Matrix.det_mul, ← hu]
        simp
      simp [hz] at hdet)
  have hTB : T * B = Jmat := by
    calc
      T * B = Jmat * (Ipart⁻¹ * Ipart) := by
        simp only [T, hIdef, Matrix.mul_assoc]
      _ = Jmat := by simp [Matrix.nonsing_inv_mul Ipart hIdet]
  have hDdet : IsUnit D.det := by
    change IsUnit (Matrix.diagonal (cellProb part)).det
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    exact fun i _ => (part.positive i).ne'
  have hDinv : D⁻¹ = Matrix.diagonal (fun i => (cellProb part i)⁻¹) := by
    let E := Matrix.diagonal (fun i => (cellProb part i)⁻¹)
    have hDE : D * E = 1 := by
      change Matrix.diagonal (cellProb part) * Matrix.diagonal (fun i => (cellProb part i)⁻¹) = 1
      rw [Matrix.diagonal_mul_diagonal]
      convert (Matrix.diagonal_one : Matrix.diagonal (fun _ : Fin part.size => (1 : ℝ)) = 1) using 2
      funext i
      exact mul_inv_cancel₀ (part.positive i).ne'
    calc
      D⁻¹ = D⁻¹ * (D * E) := by rw [hDE, Matrix.mul_one]
      _ = E := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul D hDdet, Matrix.one_mul]
  have hCov : W * T * D * T.transpose = W * Jmat * Ipart⁻¹ * Jmat.transpose := by
    have hTD : T * D = Jmat * Ipart⁻¹ * B.transpose := by
      change (Jmat * Ipart⁻¹ * B.transpose * D⁻¹) * D = _
      rw [Matrix.mul_assoc (Jmat * Ipart⁻¹ * B.transpose),
        Matrix.nonsing_inv_mul D hDdet, Matrix.mul_one]
    calc
      W * T * D * T.transpose = W * (T * D) * T.transpose := by
        rw [← Matrix.mul_assoc W T D]
      _ = W * Jmat * Ipart⁻¹ * (T * B).transpose := by
        rw [hTD, Matrix.transpose_mul T B]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hTB]
  let A : Fin part.size → Set X := fun i => part.label ⁻¹' {i}
  have hAm (i : Fin part.size) : MeasurableSet (A i) :=
    part.measurable_label (MeasurableSet.singleton i)
  have hAu : (⋃ i, A i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨part.label x, rfl⟩
  have hAd : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    exact hij ((show part.label x = i from hxi).symm.trans (show part.label x = j from hxj))
  have hpi : (∑ i, cellProb part i) = 1 := by
    have hm := measure_iUnion (μ := P0) hAd hAm
    rw [hAu, measure_univ, tsum_fintype] at hm
    have ht := ENNReal.toReal_sum (s := Finset.univ) (f := fun i => P0 (A i))
      (fun i _ => measure_ne_top P0 (A i))
    rw [← hm] at ht
    simpa [cellProb, Measure.real, A] using ht.symm
  have hsInt : Integrable s P0 := memLp_one_iff_integrable.mp (hsL2.mono_exponent (by norm_num))
  have hsCoord (j : Fin p) : Integrable (fun x => s x j) P0 :=
    (EuclideanSpace.proj j : Vec p →L[ℝ] ℝ).integrable_comp hsInt
  have hBsum (j : Fin p) : (∑ i, B i j) = 0 := by
    have hi := integral_iUnion hAm hAd (hsCoord j).integrableOn
    rw [hAu, Measure.restrict_univ, tsum_fintype] at hi
    change (∑ i, ∫ x in A i, s x j ∂P0) = 0
    rw [← hi]
    change (∫ x, (EuclideanSpace.proj j : Vec p →L[ℝ] ℝ) (s x) ∂P0) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ hsInt, hs_centered, map_zero]
  have hBzero : B.transpose.mulVec (fun _ : Fin part.size => (1 : ℝ)) = 0 := by
    funext j
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hBsum j
  have hTpi : T.mulVec (cellProb part) = 0 := by
    have hDp : D⁻¹.mulVec (cellProb part) = fun _ => 1 := by
      funext i
      rw [hDinv, Matrix.mulVec_diagonal]
      exact inv_mul_cancel₀ (part.positive i).ne'
    change (Jmat * Ipart⁻¹ * B.transpose * D⁻¹).mulVec (cellProb part) = 0
    rw [← Matrix.mulVec_mulVec, hDp, ← Matrix.mulVec_mulVec, hBzero, Matrix.mulVec_zero]
  have hshift (h : Vec p) : cellShift part s h = B.mulVec h.ofLp := by
    funext i
    change (∫ x in A i, ∑ j, h j * s x j ∂P0) = ∑ j, B i j * h j
    rw [integral_finset_sum _ (fun j _ => ((hsCoord j).const_mul (h j)).integrableOn)]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_const_mul, mul_comm]
  have hshiftSum (h : Vec p) : (∑ i, cellShift part s h i) = 0 := by
    rw [hshift]
    change (∑ i, ∑ j, B i j * h j) = 0
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hBsum, zero_mul, Finset.sum_const_zero]
  have hJmat (h : Vec p) : Jmat.mulVec h.ofLp = (J h).ofLp := by
    have hb : (∑ j : Fin p, h j • EuclideanSpace.single j (1 : ℝ)) = h := by
      ext i
      simp [Pi.single_apply, mul_ite, Finset.sum_ite_eq']
    funext i
    nth_rw 2 [← hb]
    simp [Jmat, derivativeMatrix, Matrix.mulVec, dotProduct, mul_comm]
  have hTshift (h : Vec p) : T.mulVec (cellShift part s h) = (J h).ofLp := by
    rw [hshift, Matrix.mulVec_mulVec, hTB, hJmat]
  let E := PiLp 1 (fun _ : Fin part.size => ℝ)
  let emb : CountSpace part.size → E := fun a => WithLp.toLp 1 (fun i => a.val i / 2)
  have hemb : Measurable emb := by
    apply (WithLp.measurable_toLp 1 (Fin part.size → ℝ)).comp
    exact measurable_pi_iff.mpr (fun i => ((measurable_pi_apply i).comp measurable_subtype_coe).div_const 2)
  have hdist (a b : CountSpace part.size) : ‖emb a - emb b‖ = countDist a b := by
    rw [PiLp.norm_eq_of_L1, countDist, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change |a.val i / 2 - b.val i / 2| = (1 / 2 : ℝ) * |a.val i - b.val i|
    rw [← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  let L : E →ₗ[ℝ] Vec m := (2 : ℝ) •
    ((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap.comp
      (T.mulVecLin.comp (WithLp.linearEquiv 1 ℝ (Fin part.size → ℝ)).toLinearMap))
  let C : E →L[ℝ] Vec m := L.toContinuousLinearMap
  have hC (a : CountSpace part.size) : C (emb a) = WithLp.toLp 2 (T.mulVec a.val) := by
    ext i
    change (2 : ℝ) * (∑ j, T i j * (a.val j / 2)) = ∑ j, T i j * a.val j
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  obtain ⟨nu, hnuL2, hnuMean, K, hK, hKmap⟩ :=
    PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.paper_851b789ed48e4a0faf7157b60f7036c1 C kappa hkappa
  obtain ⟨_, hc, hRisk⟩ := gaussian_count_quadratic_release_risk_d6d3f02b P0 part s J W hW
    T hpi hTpi (↑nu : Measure (Vec m)) hnuL2 hnuMean
  unfold PaperProofTasks.job_paper_851b789ed48e4a0faf7157b60f7036c1.Statlib.Imported.linearQueryProfilePrivate at hK
  let K0 := K.comap emb hemb
  have hbase : profilePrivate kappa K0 := by
    refine ⟨?_, ?_⟩
    · letI : IsMarkovKernel K := hK.1
      change IsMarkovKernel (K.comap emb hemb)
      infer_instance
    · intro a b S hS
      change K (emb a) S ≤ ENNReal.ofReal (Real.exp (kappa * countDist a b)) * K (emb b) S +
        ENNReal.ofReal ((1 - kappa) * phi kappa (countDist a b))
      rw [← hdist a b]
      exact hK.2 (emb a) (emb b) S hS
  refine ⟨_, hc, ?_⟩
  intro lam R hlam hR
  let f : Vec m → Vec m := fun z => WithLp.toLp 2 (fun i => z i / Real.sqrt (1 + lam))
  have hf : Measurable f := by
    apply (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp
    exact measurable_pi_iff.mpr (fun i => (EuclideanSpace.proj i : Vec m →L[ℝ] ℝ).continuous.measurable.div_const _)
  let K1 := K0.map f
  have hpriv : profilePrivate kappa K1 := by
    refine ⟨?_, ?_⟩
    · letI : IsMarkovKernel K0 := hbase.1
      constructor
      intro a
      constructor
      change ((K0.map f) a) Set.univ = 1
      rw [Kernel.map_apply' _ hf _ MeasurableSet.univ, Set.preimage_univ, measure_univ]
    · intro a b S hS
      change ((K0.map f) a) S ≤ _ * ((K0.map f) b) S + _
      rw [Kernel.map_apply' _ hf _ hS, Kernel.map_apply' _ hf _ hS]
      exact hbase.2 a b (f ⁻¹' S) (hf hS)
  unfold partitionBenchmark
  apply (iInf_le _ ⟨K1, hpriv⟩).trans
  apply iSup_le
  intro h
  have hloss : Measurable (fun z : Vec m => loss W z (J h.val)) := by
    unfold loss
    fun_prop
  have hk1 (a : CountSpace part.size) : K1 a =
      Measure.map (fun z : Vec m => f (WithLp.toLp 2 (T.mulVec a.val) + z)) (↑nu : Measure (Vec m)) := by
    change (K0.map f) a = _
    rw [Kernel.map_apply _ hf, show K0 a = K (emb a) from rfl, hKmap, hC]
    exact Measure.map_map hf (measurable_const.add measurable_id)
  have hlin (a : CountSpace part.size) :
      (∫⁻ z, loss W z (J h.val) ∂K1 a) =
        ∫⁻ z, loss W (f (WithLp.toLp 2 (T.mulVec a.val) + z)) (J h.val) ∂(↑nu : Measure (Vec m)) := by
    rw [hk1]
    exact lintegral_map hloss (hf.comp (measurable_const.add measurable_id))
  simp only [hlin]
  change (∫⁻ a : CountSpace part.size, ∫⁻ z : Vec m,
      loss W (WithLp.toLp 2 (fun i : Fin m =>
        ((T.mulVec a.val) i + z i) / Real.sqrt (1 + lam))) (J h.val) ∂(↑nu : Measure (Vec m))
      ∂(gaussianCount part s lam h.val)) ≤ _
  rw [hRisk lam hlam h.val (hshiftSum h.val) (hTshift h.val), hCov]
  /- @proof-region region.target-node.session.28e6c36efcbcb9b2 end -/

end Statlib.Imported

