import Lean
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Vocabulary
import ProverJobs.job_paper_fd15edea3fe345489d38a70cd2606bb2.Base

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
theorem gaussian_count_quadratic_release_risk_d6d3f02b : ∀ {X : Type*} [MeasurableSpace X] {p m : ℕ}
    (P0 : Measure X) [IsProbabilityMeasure P0]
    (part : PositivePartition P0) (s : X → Vec p) (J : Vec p →L[ℝ] Vec m)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (T : Matrix (Fin m) (Fin part.size) ℝ)
    (hpi : (∑ r : Fin part.size, cellProb part r) = 1)
    (hTpi : T.mulVec (cellProb part) = 0)
    (nu : Measure (Vec m)) [IsProbabilityMeasure nu]
    (hnuL2 : MemLp (fun z : Vec m => z) 2 nu)
    (hnuMean : (∫ z : Vec m, z ∂nu) = 0),
    let D := Matrix.diagonal (cellProb part)
    let Q : Vec m → ℝ := fun z => ∑ i : Fin m, ∑ j : Fin m, W i j * z i * z j
    let c : ℝ := ∫ z : Vec m, Q z ∂nu
    Integrable Q nu ∧ 0 ≤ c ∧
      ∀ (lam : ℝ), 0 < lam → ∀ h : Vec p,
        (∑ r : Fin part.size, cellShift part s h r) = 0 →
        T.mulVec (cellShift part s h) = (fun i : Fin m => J h i) →
        (∫⁻ a : CountSpace part.size,
          ∫⁻ z : Vec m,
            loss W (WithLp.toLp 2 (fun i : Fin m =>
              ((T.mulVec a.val) i + z i) / Real.sqrt (1 + lam))) (J h) ∂nu
          ∂(gaussianCount part s lam h)) =
          ENNReal.ofReal (lam / (1 + lam) * Matrix.trace (W * T * D * T.transpose) +
            c / (1 + lam)) := by
  /- @proof-region region.target-node.session.f810f6793fe9769e begin -/
  classical
  intro X _ p m P0 _ part s J W hW T hpi hTpi nu _ hnuL2 hnuMean
  let D := Matrix.diagonal (cellProb part)
  let Q : Vec m → ℝ := fun z => ∑ i : Fin m, ∑ j : Fin m, W i j * z i * z j
  let c : ℝ := ∫ z : Vec m, Q z ∂nu
  change Integrable Q nu ∧ 0 ≤ c ∧ _
  have hzL2 (i : Fin m) : MemLp (fun z : Vec m => z i) 2 nu :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hnuL2
  have hQint : Integrable Q nu := by
    unfold Q
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    convert ((hzL2 i).integrable_mul (hzL2 j)).const_mul (W i j) using 1
    ext z
    change W i j * z i * z j = W i j * (z i * z j)
    ring
  have hPos (v : Fin m → ℝ) : 0 ≤ ∑ i, ∑ j, W i j * v i * v j := by
    have h := hW.posSemidef.dotProduct_mulVec_nonneg v
    unfold Matrix.mulVec dotProduct at h
    simpa [Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using h
  refine ⟨hQint, integral_nonneg (fun z => hPos (fun i => z i)), ?_⟩
  intro lam hlam h hδ hTδ
  let g : Fin part.size → Measure ℝ := fun j =>
    gaussianReal 0 ⟨cellProb part j, le_of_lt (part.positive j)⟩
  let μ := Measure.pi g
  let F : (Fin part.size → ℝ) → (Fin part.size → ℝ) := fun u i =>
    Real.sqrt (1 + lam) * cellShift part s h i +
      Real.sqrt lam * (u i - cellProb part i * ∑ j, u j)
  have hFsum (u : Fin part.size → ℝ) : ∑ i, F u i = 0 := by
    simp only [F, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hδ, hpi, one_mul, sub_self, mul_zero, add_zero]
  let L : (Fin part.size → ℝ) → CountSpace part.size := fun u => ⟨F u, hFsum u⟩
  have hF : Measurable F := by fun_prop
  have hL : Measurable L := by
    exact hF.subtype_mk
  have hEmb : MeasurableEmbedding (fun a : CountSpace part.size => a.val) := by
    apply MeasurableEmbedding.subtype_coe
    have hh : Continuous (fun u : Fin part.size → ℝ => ∑ i, u i) := by fun_prop
    exact hh.measurable (measurableSet_singleton (0 : ℝ))
  have hLaw : gaussianCount part s lam h = Measure.map L μ := by
    change Measure.comap (fun a : CountSpace part.size => a.val) (Measure.map F μ) = _
    ext A hA
    rw [hEmb.comap_apply, Measure.map_apply hF (hEmb.measurableSet_image.mpr hA),
      Measure.map_apply hL hA]
    congr 1
    ext u
    change F u ∈ Subtype.val '' A ↔ L u ∈ A
    constructor
    · rintro ⟨a, ha, hea⟩
      have he : a = L u := Subtype.ext hea
      exact he ▸ ha
    · intro hu
      exact ⟨L u, hu, rfl⟩
  let K : CountSpace part.size → Vec m → ℝ≥0∞ := fun a z =>
    loss W (WithLp.toLp 2 (fun i => ((T.mulVec a.val) i + z i) / Real.sqrt (1 + lam))) (J h)
  have hKm : Measurable (Function.uncurry K) := by
    have hc : Measurable (fun x : CountSpace part.size × Vec m => x.1.val) :=
      hEmb.measurable.comp measurable_fst
    unfold K Function.uncurry loss
    simp only
    change Measurable (fun x : CountSpace part.size × Vec m => ENNReal.ofReal
      (∑ i : Fin m, (((T.mulVec x.1.val) i + x.2 i) / Real.sqrt (1 + lam) - J h i) *
        (∑ j : Fin m, W i j * (((T.mulVec x.1.val) j + x.2 j) / Real.sqrt (1 + lam) - J h j))))
    have hci (r : Fin part.size) : Measurable (fun x : CountSpace part.size × Vec m => x.1.val r) :=
      (measurable_pi_apply r).comp hc
    have hzi (i : Fin m) : Measurable (fun x : CountSpace part.size × Vec m => x.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd
    have hTi (i : Fin m) : Measurable (fun x : CountSpace part.size × Vec m => (T.mulVec x.1.val) i) := by
      change Measurable (fun x : CountSpace part.size × Vec m => ∑ r, T i r * x.1.val r)
      fun_prop
    fun_prop
  change (∫⁻ a, ∫⁻ z, K a z ∂nu ∂(gaussianCount part s lam h)) = _
  rw [hLaw, lintegral_map hKm.lintegral_prod_right hL]
  let R : ((Fin part.size → ℝ) × Vec m) → Fin m → ℝ := fun x i =>
    (Real.sqrt lam * (T.mulVec x.1) i + x.2 i) / Real.sqrt (1 + lam)
  let H : ((Fin part.size → ℝ) × Vec m) → ℝ := fun x => ∑ i, ∑ j, W i j * R x i * R x j
  have hTH (u : Fin part.size → ℝ) : T.mulVec (F u) =
      Real.sqrt (1 + lam) • (fun i : Fin m => J h i) + Real.sqrt lam • T.mulVec u := by
    have he : F u = Real.sqrt (1 + lam) • cellShift part s h +
        Real.sqrt lam • (u - (∑ j, u j) • cellProb part) := by
      ext i
      change Real.sqrt (1 + lam) * cellShift part s h i + _ * (_ - cellProb part i * _) =
        Real.sqrt (1 + lam) * cellShift part s h i + _ * (_ - _ * cellProb part i)
      ring
    rw [he, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub,
      Matrix.mulVec_smul, hTδ, hTpi, smul_zero, sub_zero]
  have hs0 : Real.sqrt (1 + lam) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by linarith))
  have hK (u : Fin part.size → ℝ) (z : Vec m) : K (L u) z = ENNReal.ofReal (H (u, z)) := by
    have hr (i : Fin m) : ((T.mulVec (F u)) i + z i) / Real.sqrt (1 + lam) - J h i =
        R (u, z) i := by
      rw [hTH]
      change (Real.sqrt (1 + lam) * J h i + Real.sqrt lam * (T.mulVec u) i + z i) /
        Real.sqrt (1 + lam) - J h i = _
      unfold R
      field_simp
      ring
    unfold K loss H
    change ENNReal.ofReal (∑ i, (((T.mulVec (F u)) i + z i) / Real.sqrt (1 + lam) - J h i) *
      (∑ j, W i j * (((T.mulVec (F u)) j + z j) / Real.sqrt (1 + lam) - J h j))) = _
    simp only [hr, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [hK]
  have hHm : Measurable H := by
    have hzi (i : Fin m) : Measurable (fun x : (Fin part.size → ℝ) × Vec m => x.2 i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp measurable_snd
    have hTi (i : Fin m) : Measurable (fun x : (Fin part.size → ℝ) × Vec m => (T.mulVec x.1) i) := by
      change Measurable (fun x : (Fin part.size → ℝ) × Vec m => ∑ r, T i r * x.1 r)
      fun_prop
    unfold H R
    fun_prop
  rw [← lintegral_prod (fun x => ENNReal.ofReal (H x)) hHm.ennreal_ofReal.aemeasurable]
  letI (r : Fin part.size) : IsProbabilityMeasure (g r) := by
    dsimp [g]
    infer_instance
  letI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  have heval (r : Fin part.size) : MeasurePreserving (fun u : Fin part.size → ℝ => u r) μ (g r) :=
    measurePreserving_eval g r
  have huL2 (r : Fin part.size) : MemLp (fun u : Fin part.size → ℝ => u r) 2 μ := by
    have hg : MemLp (fun x : ℝ => x) 2 (g r) := by
      simpa [g] using (memLp_id_gaussianReal (μ := 0)
        (v := ⟨cellProb part r, le_of_lt (part.positive r)⟩) 2)
    exact hg.comp_measurePreserving (heval r)
  have hTuL2 (i : Fin m) : MemLp (fun u : Fin part.size → ℝ => (T.mulVec u) i) 2 μ := by
    change MemLp (fun u : Fin part.size → ℝ => ∑ r, T i r * u r) 2 μ
    exact memLp_finset_sum _ fun r _ => (huL2 r).const_mul (T i r)
  have hAL2 (i : Fin m) : MemLp (fun x : (Fin part.size → ℝ) × Vec m => (T.mulVec x.1) i) 2 (μ.prod nu) :=
    (hTuL2 i).comp_measurePreserving measurePreserving_fst
  have hBL2 (i : Fin m) : MemLp (fun x : (Fin part.size → ℝ) × Vec m => x.2 i) 2 (μ.prod nu) :=
    (hzL2 i).comp_measurePreserving measurePreserving_snd
  have hRL2 (i : Fin m) : MemLp (fun x => R x i) 2 (μ.prod nu) := by
    simp only [R, div_eq_mul_inv, mul_comm _ (Real.sqrt (1 + lam))⁻¹]
    exact (((hAL2 i).const_mul (Real.sqrt lam)).add (hBL2 i)).const_mul _
  have hHint : Integrable H (μ.prod nu) := by
    unfold H
    refine integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => ?_
    simpa only [mul_assoc] using ((hRL2 i).integrable_mul (hRL2 j)).const_mul (W i j)
  rw [← ofReal_integral_eq_lintegral_ofReal hHint (Filter.Eventually.of_forall fun x => hPos (R x))]
  congr 1
  have hMeanU (r : Fin part.size) : (∫ u : Fin part.size → ℝ, u r ∂μ) = 0 := by
    have hf : AEMeasurable (fun u : Fin part.size → ℝ => u r) μ := (heval r).measurable.aemeasurable
    have hg : AEStronglyMeasurable (fun x : ℝ => x) (Measure.map (fun u => u r) μ) :=
      continuous_id.aestronglyMeasurable
    rw [← integral_map hf hg, (heval r).map_eq]
    exact integral_id_gaussianReal
  have hMeanZ (i : Fin m) : (∫ z : Vec m, z i ∂nu) = 0 := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
      (hnuL2.integrable (by norm_num))
    rw [hnuMean, map_zero] at hc
    exact hc
  have hMeanT (i : Fin m) : (∫ u : Fin part.size → ℝ, (T.mulVec u) i ∂μ) = 0 := by
    change (∫ u : Fin part.size → ℝ, ∑ r, T i r * u r ∂μ) = 0
    rw [integral_finset_sum _ (fun r _ => ((huL2 r).integrable (by norm_num)).const_mul (T i r))]
    simp [integral_const_mul, hMeanU]
  have hInd : iIndepFun (fun (r : Fin part.size) (u : Fin part.size → ℝ) => u r) μ := by
    exact iIndepFun_pi (μ := g) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hUU (r t : Fin part.size) :
      (∫ u : Fin part.size → ℝ, u r * u t ∂μ) = if r = t then cellProb part r else 0 := by
    by_cases hrt : r = t
    · subst t
      have hf : AEMeasurable (fun u : Fin part.size → ℝ => u r) μ := (heval r).measurable.aemeasurable
      have hg : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (Measure.map (fun u => u r) μ) := by
        have hh : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
        exact hh.aestronglyMeasurable
      simp only [← pow_two]
      rw [← integral_map hf hg, (heval r).map_eq]
      have hv := variance_of_integral_eq_zero (μ := g r) (X := id) measurable_id.aemeasurable
        (show (∫ x : ℝ, id x ∂g r) = 0 from integral_id_gaussianReal)
      rw [variance_id_gaussianReal] at hv
      exact hv.symm
    · rw [if_neg hrt]
      have he := (hInd.indepFun hrt).integral_mul_eq_mul_integral (huL2 r).aestronglyMeasurable (huL2 t).aestronglyMeasurable
      simpa [hMeanU] using he
  have hTT (i j : Fin m) :
      (∫ u : Fin part.size → ℝ, (T.mulVec u) i * (T.mulVec u) j ∂μ) =
        ∑ r, T i r * T j r * cellProb part r := by
    have hI (r t : Fin part.size) : Integrable (fun u : Fin part.size → ℝ =>
        (T i r * T j t) * (u r * u t)) μ :=
      ((huL2 r).integrable_mul (huL2 t)).const_mul _
    have hExpand (u : Fin part.size → ℝ) : (T.mulVec u) i * (T.mulVec u) j =
        ∑ r, ∑ t, (T i r * T j t) * (u r * u t) := by
      change (∑ r, T i r * u r) * (∑ t, T j t * u t) = _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    simp only [hExpand]
    rw [integral_finset_sum _ (fun r _ => integrable_finset_sum _ (fun t _ => hI r t))]
    apply Finset.sum_congr rfl
    intro r _
    rw [integral_finset_sum _ (fun t _ => hI r t)]
    simp only [integral_const_mul, hUU, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let A : ((Fin part.size → ℝ) × Vec m) → Fin m → ℝ := fun x i => (T.mulVec x.1) i
  let B : ((Fin part.size → ℝ) × Vec m) → Fin m → ℝ := fun x i => x.2 i
  let a : ℝ := lam / (1 + lam)
  let b : ℝ := 1 / (1 + lam)
  let d : ℝ := Real.sqrt lam / (1 + lam)
  have hAA (i j : Fin m) : (∫ x, A x i * A x j ∂(μ.prod nu)) =
      ∑ r, T i r * T j r * cellProb part r := by
    let f : (Fin part.size → ℝ) → ℝ := fun u => (T.mulVec u) i * (T.mulVec u) j
    calc
      _ = ∫ x, f x.1 * (1 : ℝ) ∂(μ.prod nu) := by simp [A, f]
      _ = (∫ u, f u ∂μ) * (∫ _z : Vec m, (1 : ℝ) ∂nu) := integral_prod_mul f (fun _ => 1)
      _ = _ := by simpa [f] using hTT i j
  have hBB (i j : Fin m) : (∫ x, B x i * B x j ∂(μ.prod nu)) = ∫ z : Vec m, z i * z j ∂nu := by
    let f : Vec m → ℝ := fun z => z i * z j
    calc
      _ = ∫ x, (1 : ℝ) * f x.2 ∂(μ.prod nu) := by simp [B, f]
      _ = (∫ _u : Fin part.size → ℝ, (1 : ℝ) ∂μ) * (∫ z, f z ∂nu) := integral_prod_mul (fun _ => 1) f
      _ = _ := by simp [f]
  have hAB (i j : Fin m) : (∫ x, A x i * B x j ∂(μ.prod nu)) = 0 := by
    change (∫ x : (Fin part.size → ℝ) × Vec m, (T.mulVec x.1) i * x.2 j ∂(μ.prod nu)) = 0
    rw [integral_prod_mul (fun u => (T.mulVec u) i) (fun z : Vec m => z j), hMeanT, hMeanZ, mul_zero]
  have hPair (i j : Fin m) : (∫ x, R x i * R x j ∂(μ.prod nu)) =
      a * (∑ r, T i r * T j r * cellProb part r) + b * (∫ z : Vec m, z i * z j ∂nu) := by
    have he (x : (Fin part.size → ℝ) × Vec m) : R x i * R x j =
        a * (A x i * A x j) + d * (A x i * B x j) +
        d * (A x j * B x i) + b * (B x i * B x j) := by
      unfold R a d b
      rw [← mul_div_mul_comm, ← pow_two, Real.sq_sqrt (by linarith : 0 ≤ 1 + lam)]
      change ((Real.sqrt lam * A x i + B x i) * (Real.sqrt lam * A x j + B x j)) / (1 + lam) = _
      have hl : 1 + lam ≠ 0 := by linarith
      field_simp
      linear_combination (A x i * A x j) * Real.sq_sqrt hlam.le
    have ha : Integrable (fun x => a * (A x i * A x j)) (μ.prod nu) :=
      ((hAL2 i).integrable_mul (hAL2 j)).const_mul a
    have hd₁ : Integrable (fun x => d * (A x i * B x j)) (μ.prod nu) :=
      ((hAL2 i).integrable_mul (hBL2 j)).const_mul d
    have hd₂ : Integrable (fun x => d * (A x j * B x i)) (μ.prod nu) :=
      ((hAL2 j).integrable_mul (hBL2 i)).const_mul d
    have hb : Integrable (fun x => b * (B x i * B x j)) (μ.prod nu) :=
      ((hBL2 i).integrable_mul (hBL2 j)).const_mul b
    simp only [he]
    have had : Integrable (fun x => a * (A x i * A x j) + d * (A x i * B x j)) (μ.prod nu) := ha.add hd₁
    have hadd : Integrable (fun x => a * (A x i * A x j) + d * (A x i * B x j) +
        d * (A x j * B x i)) (μ.prod nu) := had.add hd₂
    rw [integral_add hadd hb, integral_add had hd₂, integral_add ha hd₁]
    simp only [integral_const_mul, hAA, hBB, hAB, mul_zero, add_zero]
  have hTrace : Matrix.trace (W * T * D * T.transpose) =
      ∑ i, ∑ j, W i j * ∑ r, T i r * T j r * cellProb part r := by
    change (∑ i, (W * T * D * T.transpose) i i) = _
    simp only [Matrix.mul_apply (M := W * T * D), D, Matrix.mul_diagonal,
      Matrix.mul_apply (M := W), Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hC : c = ∑ i, ∑ j, W i j * (∫ z : Vec m, z i * z j ∂nu) := by
    have hi (i j : Fin m) : Integrable (fun z : Vec m => W i j * (z i * z j)) nu :=
      ((hzL2 i).integrable_mul (hzL2 j)).const_mul _
    simp only [c, Q, mul_assoc]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp only [integral_const_mul]
  have hi (i j : Fin m) : Integrable (fun x => W i j * (R x i * R x j)) (μ.prod nu) :=
    ((hRL2 i).integrable_mul (hRL2 j)).const_mul _
  have hExpand : (∫ x, H x ∂(μ.prod nu)) = ∑ i, ∑ j,
      W i j * (a * (∑ r, T i r * T j r * cellProb part r) +
        b * (∫ z : Vec m, z i * z j ∂nu)) := by
    simp only [H, mul_assoc]
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hi i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    simp only [integral_const_mul, hPair, mul_assoc]
  change (∫ x, H x ∂(μ.prod nu)) = a * Matrix.trace (W * T * D * T.transpose) + c / (1 + lam)
  have hcdiv : c / (1 + lam) = b * c := by
    unfold b
    ring
  rw [hExpand, hTrace, hcdiv, hC]
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    rw [Finset.mul_sum] <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  /- @proof-region region.target-node.session.f810f6793fe9769e end -/

end Statlib.Imported

