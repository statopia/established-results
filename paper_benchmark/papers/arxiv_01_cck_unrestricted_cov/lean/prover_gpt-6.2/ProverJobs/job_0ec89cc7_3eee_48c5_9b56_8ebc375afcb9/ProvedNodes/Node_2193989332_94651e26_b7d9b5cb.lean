import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_1917796628_c4b1e46e_4240f1ba
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_1919032219_da70c52a_1b3aaf22
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_5caa7bb3a34242e4a2fb
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_4fbe5d1e9fb54847b292

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9


open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported
open PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem seeded_remainder_g2_transport_94651e26 : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
      ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (x : Fin n → Ω → Proposition1.Support r) (g : ΩG → Proposition1.Support r),
        0 < n → 0 < p → 0 < r → r ≤ p → 0 ≤ delta →
        (∀ j : Fin p, ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (Gamma j)‖ = 1) →
        Function.Injective (Matrix.mulVec Gamma) →
        (∀ i : Fin n, Measurable (x i)) → iIndepFun x P →
        (∀ i : Fin n, (∫ ω, x i ω ∂P) = 0) →
        (∀ i : Fin n, MemLp (x i) 2 P) →
        (∀ j k : Fin r,
          (∑ i : Fin n, ∫ ω, x i ω j * x i ω k ∂P) = if j = k then 1 else 0) →
        (∀ i : Fin n, ∀ᵐ ω ∂P,
          ‖Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ (x i ω))‖ ≤ delta) →
        Measurable g →
        Measure.map (fun (ω : ΩG) (j : Fin r) => g ω j) Q =
          _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r →
        ∀ (h : ℝ), 0 < h → A * delta ≤ h →
          let eps : ℝ := Proposition1.L p * h ^ (2 : ℕ)
          eps < 1 / 4 →
          ∀ (a : Fin (p + p) → ℝ) (t : ℝ), 0 < t → t < 1 →
            let m : ℝ := 2 * (p : ℝ)
            let v : ℝ := t + eps
            |Proposition1.seededRemainder P Q x g (Proposition1.smoother Gamma a h) eps t| ≤
              C * (m * (r : ℝ) * delta ^ (2 : ℕ) / v ^ ((3 : ℝ) / 2) +
                m ^ (2 : ℕ) * Real.sqrt (r : ℝ) * delta ^ (2 : ℕ) / (h * Real.sqrt v)) := by
  /- @proof-region region.target-node.session.c8843de3c297320f begin -/
  obtain ⟨A, C, hA, hC, hG2⟩ :=
    PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.paper_01e83d9fb8b74bec8195365f08afe244
  refine ⟨A, C, hA, hC, ?_⟩
  intro Ω ΩG _ _ P Q _ _ n p r delta Gamma x g hn hp hr hrp hd hrow hinj hx hxi hx0 hx2 hcov hbound hg hglaw h hh hAh eps heps a t ht ht1 m v
  let u : Fin p → Proposition1.Support r := fun j =>
    (EuclideanSpace.equiv (Fin r) ℝ).symm (Gamma j)
  have hdot (j : Fin p) (y : Proposition1.Support r) :
      PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2Dot (u j) y =
        Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ y) j := rfl
  have huinj : Function.Injective (fun (y : Proposition1.Support r) j =>
      PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2Dot (u j) y) := by
    intro y z hyz
    apply (EuclideanSpace.equiv (Fin r) ℝ).injective
    apply hinj
    funext j
    rw [← hdot, ← hdot]
    exact congrFun hyz j
  have hL : 0 ≤ Proposition1.L p := by
    unfold Proposition1.L
    apply Real.log_nonneg
    have hpp : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hex : (1 : ℝ) ≤ Real.exp 1 := by
      simpa using Real.exp_le_exp.mpr (show (0 : ℝ) ≤ 1 by norm_num)
    nlinarith
  have he0 : 0 ≤ eps := mul_nonneg hL (sq_nonneg h)
  have hscale : 0 < Real.sqrt (1 + eps) := Real.sqrt_pos.2 (by linarith)
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  let W := ((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)
  let B : Measure (Finset (Fin n)) := ∑ b : Finset (Fin n),
    ENNReal.ofReal (Proposition1.maskWeight t b) • Measure.dirac b
  let M : Measure W := ((P.prod Q).prod (P.prod P)).prod B
  let orig : Fin n → W → Proposition1.Support r := fun i w => x i w.1.1.1
  let copy : Fin n → W → Proposition1.Support r := fun i w => x i w.1.2.1
  let alt : Fin n → W → Proposition1.Support r := fun i w => x i w.1.2.2
  let G : W → Proposition1.Support r := fun w => g w.1.1.2
  let mask : Fin n → W → Bool := fun i w => decide (i ∈ w.2)
  obtain ⟨hprob, hP0, hP1, hP2, hQ0, hmask, hjoint, hpush⟩ :=
    independent_mask_copy_model_c4b1e46e P Q n r x g t hx hxi hg ht ht1
  letI : IsProbabilityMeasure M := hprob
  have hmOrig (i : Fin n) : Measurable (orig i) := (hx i).comp hP0.measurable
  have hmCopy (i : Fin n) : Measurable (copy i) := (hx i).comp hP1.measurable
  have hmAlt (i : Fin n) : Measurable (alt i) := (hx i).comp hP2.measurable
  have hmG : Measurable G := hg.comp hQ0.measurable
  have hcoord (j : Fin r) : Measurable (fun y : Proposition1.Support r => y j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable
  have hvec : Measurable (fun y : Proposition1.Support r => fun j : Fin r => y j) :=
    measurable_pi_lambda _ hcoord
  have hmap (f : Proposition1.Support r → ℝ) (hf : Measurable f) (i : Fin n) :
      (∫ w, f (orig i w) ∂M) = ∫ ω, f (x i ω) ∂P := by
    rw [← hP0.map_eq]
    exact (integral_map hP0.measurable.aemeasurable ((hf.comp (hx i)).aestronglyMeasurable)).symm
  have hid (i : Fin n) : IdentDistrib (copy i) (orig i) M M ∧
      IdentDistrib (alt i) (orig i) M M := by
    constructor
    · refine ⟨(hmCopy i).aemeasurable, (hmOrig i).aemeasurable, ?_⟩
      change Measure.map (x i ∘ _) M = Measure.map (x i ∘ _) M
      rw [← Measure.map_map (hx i) hP1.measurable, hP1.map_eq,
        ← Measure.map_map (hx i) hP0.measurable, hP0.map_eq]
    · refine ⟨(hmAlt i).aemeasurable, (hmOrig i).aemeasurable, ?_⟩
      change Measure.map (x i ∘ _) M = Measure.map (x i ∘ _) M
      rw [← Measure.map_map (hx i) hP2.measurable, hP2.map_eq,
        ← Measure.map_map (hx i) hP0.measurable, hP0.map_eq]
  have hM2 (i : Fin n) : MemLp (orig i) 2 M := (hx2 i).comp_measurePreserving hP0
  have hM0 (i : Fin n) : (∫ w, orig i w ∂M) = 0 := by
    calc
      _ = ∫ ω, x i ω ∂(Measure.map (fun w : W => w.1.1.1) M) :=
        (integral_map hP0.measurable.aemeasurable (hx i).aestronglyMeasurable).symm
      _ = 0 := by rw [hP0.map_eq, hx0 i]
  have hMcov (j k : Fin r) :
      (∑ i : Fin n, ∫ w, orig i w j * orig i w k ∂M) = if j = k then 1 else 0 := by
    rw [← hcov j k]
    apply Finset.sum_congr rfl
    intro i _
    exact hmap (fun y => y j * y k) ((hcoord j).mul (hcoord k)) i
  have hMG : Measure.map (fun (w : W) (j : Fin r) => G w j) M =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r := by
    change Measure.map ((fun ω j => g ω j) ∘ _) M = _
    have hgg : Measurable (fun ω j => g ω j) := hvec.comp hg
    rw [← Measure.map_map hgg hQ0.measurable, hQ0.map_eq, hglaw]
  have hmaskReal (i : Fin n) : M.real {w | mask i w = true} = (1 - t) / (1 + t) ^ (2 : ℕ) := by
    change (M {w | mask i w = true}).toReal = _
    have hq : 0 ≤ (1 - t) / (1 + t) ^ (2 : ℕ) := div_nonneg (sub_nonneg.mpr ht1.le) (sq_nonneg _)
    rw [(hmask i).2, ENNReal.toReal_ofReal hq]
  have hsign (j : Fin (p + p)) (k : Fin r) :
      (open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in
        (g2SignedNormals u j) k = Proposition1.signedNormal Gamma j k) := open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in by
    refine Fin.addCases (motive := fun j => (g2SignedNormals u j) k =
      Proposition1.signedNormal Gamma j k) (fun i => ?_) (fun i => ?_) j
    · simp only [g2SignedNormals, Proposition1.signedNormal, Fin.addCases_left]
      rfl
    · simp only [g2SignedNormals, Proposition1.signedNormal, Fin.addCases_right]
      rfl
  have hMbound (i : Fin n) : (open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in
      ∀ᵐ w ∂M, g2Envelope (g2SignedNormals u) (orig i w) ≤ delta) := open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in by
    have hb := hP0.quasiMeasurePreserving.tendsto_ae.eventually (hbound i)
    filter_upwards [hb] with w hw
    letI : NeZero (p + p) := ⟨by omega⟩
    unfold g2Envelope
    apply ciSup_le
    intro j
    refine Fin.addCases (motive := fun j => |g2Dot (g2SignedNormals u j) (orig i w)| ≤ delta)
      (fun k => ?_) (fun k => ?_) j
    · simp only [g2SignedNormals, Fin.addCases_left, hdot]
      exact (pi_norm_le_iff_of_nonneg hd).mp hw _
    · simp only [g2SignedNormals, Fin.addCases_right]
      have hhneg : g2Dot (-u k) (orig i w) = -g2Dot (u k) (orig i w) := by
        unfold g2Dot
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro d _
        change (-(u k) d) * (orig i w) d = -((u k) d * (orig i w) d)
        ring
      rw [hhneg, abs_neg, hdot]
      exact (pi_norm_le_iff_of_nonneg hd).mp hw _
  have hG2W := @hG2 W _ M _ n p r delta u orig copy alt G hn hp hr hrp hd hrow huinj
    (fun i => ⟨hmOrig i, hmCopy i, hmAlt i⟩) hid hM2 hM0 hMcov hMbound hmG hMG h hh hAh
    heps a t ht ht1 mask (fun i => (hmask i).1) hmaskReal hjoint
  have htotal := hG2W.2.2
  let E := Proposition1.Support r
  let F : E → ℝ := Proposition1.smoother Gamma a h
  let lam := Real.sqrt (1 + eps)
  let S : E →L[ℝ] E := lam⁻¹ • ContinuousLinearMap.id ℝ E
  have hS (y : E) : S y = lam⁻¹ • y := rfl
  have hF : ContDiff ℝ (4 : WithTop ℕ∞) F := by
    unfold F Proposition1.smoother
    apply ContDiff.inv
    · apply ContDiff.add contDiff_const
      apply ContDiff.sum
      intro j _
      apply ContDiff.exp
      apply ContDiff.div_const
      apply ContDiff.sub _ contDiff_const
      apply ContDiff.sum
      intro k _
      have hp' : ContDiff ℝ (4 : WithTop ℕ∞) (fun y : E => y k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
      exact contDiff_const.mul hp'
    · intro y
      positivity
  have hsmooth : (open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in
      g2Smoother (g2SignedNormals u) (fun j => lam * a j) (lam * h) = F ∘ S) := open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in by
    funext y
    unfold g2Smoother F Proposition1.smoother
    change (1 + ∑ j, g2FaceExp _ _ _ j y)⁻¹ = (1 + ∑ j, Real.exp _)⁻¹
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    unfold g2FaceExp g2Dot
    simp only [hsign, hS]
    congr 1
    change ((∑ k, Proposition1.signedNormal Gamma j k * y k) - lam * a j) / (lam * h) =
      ((∑ k, Proposition1.signedNormal Gamma j k * (lam⁻¹ * y k)) - a j) / h
    have hc' : (∑ k, Proposition1.signedNormal Gamma j k * (lam⁻¹ * y k)) =
        lam⁻¹ * ∑ k, Proposition1.signedNormal Gamma j k * y k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hc']
    have hlam : lam ≠ 0 := ne_of_gt hscale
    field_simp [hlam, ne_of_gt hh]
  have hscale4 : lam⁻¹ ^ (4 : ℕ) = ((1 + eps) ^ (2 : ℕ))⁻¹ := by
    have hlam2 : lam ^ (2 : ℕ) = 1 + eps := Real.sq_sqrt (by linarith)
    rw [inv_pow, show (4 : ℕ) = 2 * 2 by decide, pow_mul, hlam2]
  have hD4 (y : E) (d : Fin 4 → E) :
      (open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in
        iteratedFDeriv ℝ 4 (g2Smoother (g2SignedNormals u) (fun j => lam * a j) (lam * h)) y d =
          ((1 + eps) ^ (2 : ℕ))⁻¹ * iteratedFDeriv ℝ 4 F (S y) d) := by
    rw [hsmooth, S.iteratedFDeriv_comp_right hF y le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ 4 F (S y) (fun i => lam⁻¹ • d i) = _
    rw [ContinuousMultilinearMap.map_smul_univ _ (fun _ : Fin 4 => lam⁻¹) d]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hscale4, smul_eq_mul]
  obtain ⟨K, hK, hDK⟩ := proposition1_smoother_fourth_bounded_da70c52a p r Gamma a h hh
  let L0 : E →ₗ[ℝ] (Fin p → ℝ) :=
    { toFun := fun y => Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ y)
      map_add' := by
        intro y z
        change Gamma.mulVec ((EuclideanSpace.equiv (Fin r) ℝ y) + (EuclideanSpace.equiv (Fin r) ℝ z)) = _
        exact (Matrix.mulVecLin Gamma).map_add _ _
      map_smul' := by
        intro c y
        change Gamma.mulVec (c • EuclideanSpace.equiv (Fin r) ℝ y) = _
        exact (Matrix.mulVecLin Gamma).map_smul c _ }
  let Lc : E →L[ℝ] (Fin p → ℝ) := ⟨L0, L0.continuous_of_finiteDimensional⟩
  have hLi : Function.Injective Lc := fun _ _ hab =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (hinj hab)
  have hLc : IsClosed (Set.range Lc) := by
    change IsClosed (Set.range L0)
    rw [← L0.coe_range]
    exact L0.range.closed_of_finiteDimensional
  obtain ⟨J, hJ⟩ := Lc.antilipschitz_of_injective_of_isClosed_range hLi hLc
  let R : ℝ := (J : ℝ) * delta
  have hR : 0 ≤ R := mul_nonneg J.coe_nonneg hd
  have hxR (i : Fin n) : ∀ᵐ ω ∂P, ‖x i ω‖ ≤ R := by
    filter_upwards [hbound i] with ω hω
    have hj := hJ.le_mul_dist (x i ω) 0
    rw [map_zero, dist_zero_right, dist_zero_right] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left hω J.coe_nonneg)
  let mu (i : Fin n) : Measure E := Measure.map (x i) P
  letI (i : Fin n) : IsProbabilityMeasure (mu i) := Measure.isProbabilityMeasure_map (hx i).aemeasurable
  let X := (Ω × ΩG) × (E × E)
  let T (i : Fin n) : Measure X := (P.prod Q).prod ((mu i).prod (mu i))
  have hmuR (i : Fin n) : ∀ᵐ y ∂mu i, ‖y‖ ≤ R := by
    apply (ae_map_iff (hx i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
    exact hxR i
  have hTR (i : Fin n) : ∀ᵐ y : X ∂T i, ‖y.2.1‖ ≤ R ∧ ‖y.2.2‖ ≤ R := by
    have hp' : MeasurePreserving (Prod.snd : X → E × E) (T i) ((mu i).prod (mu i)) := measurePreserving_snd
    have h1' := (measurePreserving_fst.comp hp').quasiMeasurePreserving.tendsto_ae.eventually (hmuR i)
    have h2' := (measurePreserving_snd.comp hp').quasiMeasurePreserving.tendsto_ae.eventually (hmuR i)
    exact h1'.and h2'
  let ka : ℝ → ℝ := fun s => (1 + t) * (1 - s) ^ (2 : ℕ) * ((3 - t) * s - 2 * t) / 6
  let kb : ℝ → ℝ := fun s => (1 - t) * (1 - s) / 2
  let kc : ℝ → ℝ := fun _ => t * (1 - t) / (3 * (1 + t))
  let H (b : Finset (Fin n)) (i : Fin n) (z : Ω × ΩG) : E :=
    Proposition1.dropoutRaw x g eps t b z - (1 + t) • Proposition1.maskedSummand x b i z.1
  let Y (b : Finset (Fin n)) (i : Fin n) (s : ℝ) (y : X) : E :=
    H b i y.1 + (s * (1 + t)) • y.2.1
  let phi (b : Finset (Fin n)) (i : Fin n) (s : ℝ) (y : X) : ℝ :=
    Proposition1.fourthContract F (S (Y b i s y)) y.2.1 y.2.2 (ka s) (kb s) (kc s)
  let ev (i : Fin n) (w : W) : X := (w.1.1, (copy i w, alt i w))
  have hka : Continuous ka := by unfold ka; fun_prop
  have hkb : Continuous kb := by unfold kb; fun_prop
  have hkc : Continuous kc := continuous_const
  have hH (b : Finset (Fin n)) (i : Fin n) : Measurable (H b i) := by
    have hmasked (j : Fin n) : Measurable (fun z : Ω × ΩG => Proposition1.maskedSummand x b j z.1) := by
      by_cases hj : j ∈ b
      · simpa [Proposition1.maskedSummand, hj] using (hx j).comp (measurable_fst : Measurable (Prod.fst : Ω × ΩG → Ω))
      · simpa [Proposition1.maskedSummand, hj] using (measurable_const : Measurable (fun _ : Ω × ΩG => (0 : E)))
    unfold H Proposition1.dropoutRaw
    fun_prop
  have hDx : Continuous (fun y : E => iteratedFDeriv ℝ 4 F y) := hF.continuous_iteratedFDeriv'
  have hDjoint : Continuous (fun z : E × (Fin 4 → E) => iteratedFDeriv ℝ 4 F z.1 z.2) :=
    (hDx.comp continuous_fst).eval continuous_snd
  have hmPhi (b : Finset (Fin n)) (i : Fin n) : Measurable (Function.uncurry (phi b i)) := by
    let z₁ : ℝ × X → E := fun z => z.2.2.1
    let z₂ : ℝ × X → E := fun z => z.2.2.2
    have hm₁ : Measurable z₁ := (measurable_fst.comp measurable_snd).comp measurable_snd
    have hm₂ : Measurable z₂ := (measurable_snd.comp measurable_snd).comp measurable_snd
    have hy : Measurable (Function.uncurry (Y b i)) :=
      ((hH b i).comp (measurable_fst.comp measurable_snd)).add
        ((measurable_fst.mul measurable_const).smul hm₁)
    have hs : Measurable (fun z : ℝ × X => S (Y b i z.1 z.2)) := S.continuous.measurable.comp hy
    have hmD (f : ℝ × X → Fin 4 → E) (hf : Measurable f) :
        Measurable (fun z : ℝ × X => iteratedFDeriv ℝ 4 F (S (Y b i z.1 z.2)) (f z)) :=
      hDjoint.measurable.comp (hs.prodMk hf)
    have consM {l : ℕ} {f : ℝ × X → E} {d : ℝ × X → Fin l → E}
        (hf : Measurable f) (hd' : Measurable d) :
        Measurable (fun z => Matrix.vecCons (f z) (d z)) := by
      apply measurable_pi_lambda
      intro j
      refine Fin.cases ?_ (fun k => ?_) j
      · exact hf
      · exact hd'.eval (a := k)
    have nilM : Measurable (fun _ : ℝ × X => (![] : Fin 0 → E)) := measurable_const
    have hda := consM hm₁ (consM hm₁ (consM hm₁ (consM hm₁ nilM)))
    have hdb := consM hm₂ (consM hm₂ (consM hm₁ (consM hm₁ nilM)))
    have hdc := consM hm₂ (consM hm₂ (consM hm₂ (consM hm₁ nilM)))
    exact (((hka.measurable.comp measurable_fst).mul (hmD _ hda)).add
      ((hkb.measurable.comp measurable_fst).mul (hmD _ hdb))).add
      ((hkc.measurable.comp measurable_fst).mul (hmD _ hdc))
  have heval (s : ℝ) (i : Fin n) (w : W) :
      PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2EvalPoint orig copy mask G t eps s i w =
        Y w.2 i s (ev i w) := by
    unfold PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2EvalPoint
      PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2Path
      Y H ev Proposition1.dropoutRaw Proposition1.maskedSummand
    simp only [mask, orig, G, decide_eq_true_eq]
  have hOp (y : E) (d : Fin 4 → E) (hb : ∀ j, ‖d j‖ ≤ R) :
      ‖iteratedFDeriv ℝ 4 F y d‖ ≤ K * R ^ (4 : ℕ) := by
    refine ((iteratedFDeriv ℝ 4 F y).le_opNorm d).trans ?_
    have hprod : (∏ j : Fin 4, ‖d j‖) ≤ R ^ (4 : ℕ) := by
      calc
        _ ≤ ∏ _j : Fin 4, R := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j)
        _ = _ := by simp
    exact mul_le_mul (hDK y) hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) hK
  let ksum : ℝ → ℝ := fun s => ‖ka s‖ + ‖kb s‖ + ‖kc s‖
  have hks : Continuous ksum := (hka.norm.add hkb.norm).add hkc.norm
  have hks0 (s : ℝ) : 0 ≤ ksum s := by unfold ksum; positivity
  have hPhiBound (b : Finset (Fin n)) (i : Fin n) (s : ℝ) (y : X)
      (hy1 : ‖y.2.1‖ ≤ R) (hy2 : ‖y.2.2‖ ≤ R) :
      ‖phi b i s y‖ ≤ ksum s * (K * R ^ (4 : ℕ)) := by
    let D := iteratedFDeriv ℝ 4 F (S (Y b i s y))
    have consR {l : ℕ} {z : E} {d : Fin l → E} (hz : ‖z‖ ≤ R) (hb : ∀ j, ‖d j‖ ≤ R) :
        ∀ j, ‖Matrix.vecCons z d j‖ ≤ R := by
      intro j
      exact Fin.cases (motive := fun j => ‖Matrix.vecCons z d j‖ ≤ R) hz hb j
    have nilR (j : Fin 0) : ‖(![] : Fin 0 → E) j‖ ≤ R := j.elim0
    have hb0 := hOp (S (Y b i s y)) _ (consR hy1 (consR hy1 (consR hy1 (consR hy1 nilR))))
    have hb1 := hOp (S (Y b i s y)) _ (consR hy2 (consR hy2 (consR hy1 (consR hy1 nilR))))
    have hb2 := hOp (S (Y b i s y)) _ (consR hy2 (consR hy2 (consR hy2 (consR hy1 nilR))))
    let d0 : ℝ := D ![y.2.1, y.2.1, y.2.1, y.2.1]
    let d1 : ℝ := D ![y.2.2, y.2.2, y.2.1, y.2.1]
    let d2 : ℝ := D ![y.2.2, y.2.2, y.2.2, y.2.1]
    have hlin (α β γ a₀ a₁ a₂ c : ℝ) (h₀ : ‖a₀‖ ≤ c) (h₁ : ‖a₁‖ ≤ c) (h₂ : ‖a₂‖ ≤ c) :
        ‖α * a₀ + β * a₁ + γ * a₂‖ ≤ (‖α‖ + ‖β‖ + ‖γ‖) * c := by
      have ha : ‖α * a₀‖ ≤ ‖α‖ * c := (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))
      have hb : ‖β * a₁‖ ≤ ‖β‖ * c := (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
      have hc : ‖γ * a₂‖ ≤ ‖γ‖ * c := (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
      rw [add_mul, add_mul]
      exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)
    exact hlin (ka s) (kb s) (kc s) d0 d1 d2 _ hb0 hb1 hb2
  have hmPhiS (b : Finset (Fin n)) (i : Fin n) (s : ℝ) : Measurable (phi b i s) := by
    have hc : Measurable (fun _ : X => s) := measurable_const
    have hp' : Measurable (fun y : X => (s, y)) := hc.prodMk measurable_id
    exact (hmPhi b i).comp hp'
  let i₀ : Fin n := ⟨0, hn⟩
  have hproj : MeasurePreserving (Prod.snd : W → Finset (Fin n)) M B :=
    (measurePreserving_fst (μ := B) (ν := T i₀)).comp (hpush i₀)
  letI : IsProbabilityMeasure B := hproj.map_eq ▸ Measure.isProbabilityMeasure_map hproj.measurable.aemeasurable
  letI : MeasurableSingletonClass (Finset (Fin n)) := ⟨fun _ => by trivial⟩
  have hweight (b : Finset (Fin n)) : 0 ≤ Proposition1.maskWeight t b := by
    unfold Proposition1.maskWeight
    apply Finset.prod_nonneg
    intro j _
    have hq0 : 0 ≤ (1 - t) / (1 + t) ^ (2 : ℕ) := div_nonneg (sub_nonneg.mpr ht1.le) (sq_nonneg _)
    have hq1 : (1 - t) / (1 + t) ^ (2 : ℕ) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (1 + t) ^ (2 : ℕ))).2
      nlinarith [sq_nonneg t]
    split_ifs
    · exact hq0
    · exact sub_nonneg.mpr hq1
  let f (b : Finset (Fin n)) (i : Fin n) (s : ℝ) : ℝ := ∫ y, phi b i s y ∂T i
  have hfB (i : Fin n) (s : ℝ) : (∫ b, f b i s ∂B) = ∑ b, Proposition1.maskWeight t b * f b i s := by
    unfold B
    rw [integral_finset_sum_measure]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hweight b), smul_eq_mul]
    · intro b _
      exact (integrable_dirac (f := fun b' => f b' i s) (a := b) (by simp)).smul_measure ENNReal.ofReal_ne_top
  let psi (i : Fin n) (s : ℝ) (z : Finset (Fin n) × X) : ℝ := phi z.1 i s z.2
  have hpsi (i : Fin n) (s : ℝ) : Measurable (psi i s) := by
    intro d hd'
    have heq : psi i s ⁻¹' d = ⋃ b : Finset (Fin n), ({b} : Set (Finset (Fin n))) ×ˢ (phi b i s ⁻¹' d) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      change phi z.1 i s z.2 ∈ d ↔ _
      constructor
      · exact fun hz => ⟨z.1, rfl, hz⟩
      · rintro ⟨b, hb, hz⟩
        rwa [hb]
    rw [heq]
    apply MeasurableSet.iUnion
    intro b
    exact (MeasurableSet.singleton b).prod (hmPhiS b i s hd')
  have hInner (i : Fin n) (s : ℝ) :
      (∫ w, phi w.2 i s (ev i w) ∂M) = ∑ b, Proposition1.maskWeight t b * f b i s := by
    have hPsh : MeasurePreserving (fun w : W => (w.2, ev i w)) M (B.prod (T i)) := hpush i
    have hpb : MeasurePreserving (Prod.snd : Finset (Fin n) × X → X) (B.prod (T i)) (T i) := measurePreserving_snd
    have hi : Integrable (psi i s) (B.prod (T i)) := by
      refine Integrable.of_bound (hpsi i s).aestronglyMeasurable (ksum s * (K * R ^ (4 : ℕ))) ?_
      filter_upwards [hpb.quasiMeasurePreserving.tendsto_ae.eventually (hTR i)] with z hz
      exact hPhiBound z.1 i s z.2 hz.1 hz.2
    calc
      _ = ∫ z, psi i s z ∂Measure.map (fun w : W => (w.2, ev i w)) M :=
        (integral_map hPsh.measurable.aemeasurable (hpsi i s).aestronglyMeasurable).symm
      _ = ∫ z, psi i s z ∂B.prod (T i) := by rw [hPsh.map_eq]
      _ = ∫ b, f b i s ∂B := integral_prod (psi i s) hi
      _ = _ := hfB i s
  have hfI (b : Finset (Fin n)) (i : Fin n) : IntervalIntegrable (f b i) volume 0 1 := by
    obtain ⟨c, hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hks.continuousOn
    have hm : StronglyMeasurable (f b i) := (hmPhi b i).stronglyMeasurable.integral_prod_right
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).2
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; simp) hm.aestronglyMeasurable (c * (K * R ^ (4 : ℕ))) ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Set.Ioc (0 : ℝ) 1) measurableSet_Ioc] with s hs
    have hbd : ∀ᵐ y ∂T i, ‖phi b i s y‖ ≤ ksum s * (K * R ^ (4 : ℕ)) := by
      filter_upwards [hTR i] with y hy
      exact hPhiBound b i s y hy.1 hy.2
    have hi := norm_integral_le_of_norm_le_const hbd
    rw [probReal_univ, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hc _ (Set.Ioc_subset_Icc_self hs))) (by positivity))
  let cscale : ℝ := ((1 + eps) ^ (2 : ℕ))⁻¹
  have hstep (i : Fin n) (s : ℝ) (w : W) :
      (open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in
        (let D := g2TotalIntegrand (g2SignedNormals u) (fun j => lam * a j) (lam * h) (g2EvalPoint orig copy mask G t eps s i w)
         ka s * D (copy i w) (copy i w) (copy i w) + kb s * D (alt i w) (copy i w) (copy i w) +
           kc s * D (alt i w) (alt i w) (copy i w)) = cscale * phi w.2 i s (ev i w)) := by
    dsimp only [PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2TotalIntegrand]
    rw [heval, hD4, hD4, hD4]
    change ka s * (cscale * _) + kb s * (cscale * _) + kc s * (cscale * _) = _
    unfold phi Proposition1.fourthContract
    dsimp only [ev]
    ring
  have hAgree : (open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in
      g2Average M orig copy alt mask G t eps
        (g2TotalIntegrand (g2SignedNormals u) (fun j => lam * a j) (lam * h)) =
          Proposition1.seededRemainder P Q x g F eps t) := open PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported in by
    have hleft : g2Average M orig copy alt mask G t eps
        (g2TotalIntegrand (g2SignedNormals u) (fun j => lam * a j) (lam * h)) =
          ∑ i, cscale * ∫ s in (0 : ℝ)..1, ∑ b, Proposition1.maskWeight t b * f b i s := by
      unfold g2Average
      apply Finset.sum_congr rfl
      intro i _
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      change _ = cscale * ∑ b, Proposition1.maskWeight t b * f b i s
      rw [← hInner i s, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (hstep i s)
    rw [hleft]
    change (∑ i, cscale * ∫ s in (0 : ℝ)..1, ∑ b, Proposition1.maskWeight t b * f b i s) =
      cscale * ∑ b, Proposition1.maskWeight t b * ∑ i, ∫ s in (0 : ℝ)..1, f b i s
    have hswap (i : Fin n) : (∫ s in (0 : ℝ)..1, ∑ b, Proposition1.maskWeight t b * f b i s) =
        ∑ b, Proposition1.maskWeight t b * ∫ s in (0 : ℝ)..1, f b i s := by
      rw [intervalIntegral.integral_finset_sum (s := Finset.univ) (fun b _ => (hfI b i).const_mul (Proposition1.maskWeight t b))]
      simp only [intervalIntegral.integral_const_mul]
    simp only [hswap]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
  change |Proposition1.seededRemainder P Q x g F eps t| ≤ _
  rw [← hAgree]
  have hb' : C * m * (r : ℝ) * delta ^ (2 : ℕ) / v ^ ((3 : ℝ) / 2) +
      C * m ^ (2 : ℕ) * Real.sqrt (r : ℝ) * delta ^ (2 : ℕ) / (h * Real.sqrt v) =
        C * (m * (r : ℝ) * delta ^ (2 : ℕ) / v ^ ((3 : ℝ) / 2) +
          m ^ (2 : ℕ) * Real.sqrt (r : ℝ) * delta ^ (2 : ℕ) / (h * Real.sqrt v)) := by
    ring
  rw [← hb']
  exact htotal
  /- @proof-region region.target-node.session.c8843de3c297320f end -/

end Statlib.Imported

