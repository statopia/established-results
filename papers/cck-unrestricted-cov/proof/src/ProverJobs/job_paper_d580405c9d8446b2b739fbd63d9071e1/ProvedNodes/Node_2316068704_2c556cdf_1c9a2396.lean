import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_3840965667_480e6144_9f7e8c6e
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ExternalNodes.Node_d495b29104be40339950

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem dropout_base_shell_2c556cdf : ∃ C0 : ℝ, 0 < C0 ∧
      ∀ {Ω ΩG : Type} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (X : Fin n → Ω → Support r) (G : ΩG → Support r),
        0 < n → 0 < p → 0 < r → 0 ≤ delta →
        Gamma.rank = r → (∀ j : Fin p, (∑ k : Fin r, (Gamma j k)^2) = 1) →
        (∀ i : Fin n, Measurable (X i)) → iIndepFun X P →
        (∀ i : Fin n, (∫ omega, X i omega ∂P) = 0) →
        (∀ j k : Fin r,
          (∑ i : Fin n, ∫ omega,
            (EuclideanSpace.equiv (Fin r) ℝ (X i omega)) j *
            (EuclideanSpace.equiv (Fin r) ℝ (X i omega)) k ∂P) =
            (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        (∀ i : Fin n, ∀ᵐ omega ∂P,
          ‖Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ (X i omega))‖ ≤ delta) →
        Measurable G → IsGaussian (Measure.map G Q) → (∫ g, G g ∂Q) = 0 →
        (∀ j k : Fin r,
          covariance (fun g => (EuclideanSpace.equiv (Fin r) ℝ (G g)) j)
            (fun g => (EuclideanSpace.equiv (Fin r) ℝ (G g)) k) Q =
            (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        ∀ (t eps : ℝ), 0 < t → t < 1 → 0 ≤ eps → t + eps ≤ 2 →
          letI : MeasurableSpace (Finset (Fin n)) := ⊤
          let M : Measure (Finset (Fin n)) :=
            ∑ b : Finset (Fin n), ENNReal.ofReal (maskWeight t b) • Measure.dirac b
          let mu := (M.prod P).prod Q
          let V0 : ((Finset (Fin n) × Ω) × ΩG) → Support r := fun x =>
            (1 + t) • (∑ i : Fin n, maskedSummand X x.1.1 i x.1.2) +
              Real.sqrt ((t + eps) / 2) • G x.2
          let S : Ω → Support r := fun omega => ∑ i : Fin n, X i omega
          let kap := kappa P Q
            (fun omega => Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ (S omega)))
            (fun g => Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ (G g)))
          let A : (Fin (p + p) → ℝ) → ℝ → Set (Support r) := fun a w =>
            {x | ∀ j : Fin (p + p),
              (∑ k : Fin r, signedNormal Gamma j k * EuclideanSpace.equiv (Fin r) ℝ x k)
                ≤ a j + w}
          IsProbabilityMeasure M ∧ 1 ≤ kap ∧
            ∀ (a : Fin (p + p) → ℝ) (w : ℝ), 0 < w →
              mu.real {x | V0 x ∈ A a w \ A a (-w)} ≤ C0 * kap * (w + delta) := by
  /- @proof-region region.target-node.session.0f5829c1be2d9c1e begin -/
  obtain ⟨C, hC, hshell⟩ := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.paper_f343686b07f6487f805e7e9ce4f31aa1.{0}
  refine ⟨12 * (C + 1), by positivity, ?_⟩
  intro Ω ΩG _ _ P Q _ _ n p r delta Gamma X G hn hp hr hd hrank hrows hXm hXi hXc hXcov hXbd hGm hGg hGc hGcov t eps ht ht1 he hte M mu V0 S kap A
  have hL : 1 ≤ L p := by
    have hp' : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [L, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    have := Real.log_nonneg hp'
    linarith
  have hkap : 1 ≤ kap := by
    change 1 ≤ min (Real.sqrt (L p)) (1 + max _ _)
    apply le_min
    · simpa using Real.sqrt_le_sqrt hL
    · have hnon : 0 ≤ ∫ omega, ‖Matrix.mulVec Gamma (EuclideanSpace.equiv (Fin r) ℝ (S omega))‖ ∂P :=
        integral_nonneg fun _ => norm_nonneg _
      exact le_add_of_nonneg_right (hnon.trans (le_max_left _ _))
  classical
  let ρ : ℝ := (1 - t) / (1 + t)^2
  have hρ : 0 ≤ ρ := div_nonneg (sub_nonneg.mpr ht1.le) (sq_nonneg _)
  have hρ1 : ρ ≤ 1 := by
    dsimp [ρ]
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg t]
  have hweight (b : Finset (Fin n)) : 0 ≤ maskWeight t b := by
    change 0 ≤ ∏ i : Fin n, if i ∈ b then ρ else 1 - ρ
    exact Finset.prod_nonneg fun i _ => by split <;> linarith
  have hmass : ∑ b : Finset (Fin n), maskWeight t b = 1 := by
    have hprod := Finset.prod_add (fun _ : Fin n => ρ) (fun _ => 1 - ρ) Finset.univ
    simp only [add_sub_cancel, Finset.prod_const_one, Finset.powerset_univ] at hprod
    rw [hprod]
    apply Finset.sum_congr rfl
    intro b _
    change (∏ i : Fin n, if i ∈ b then ρ else 1 - ρ) = _
    rw [Finset.prod_ite]
    congr 1 <;> congr 1 <;> ext i <;> simp
  have hcast (s : Finset (Finset (Fin n))) :
      ENNReal.ofReal (∑ b ∈ s, maskWeight t b) = ∑ b ∈ s, ENNReal.ofReal (maskWeight t b) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.sum_insert hb, ENNReal.ofReal_add (hweight b)
        (Finset.sum_nonneg fun x _ => hweight x), ih]
  have hM : IsProbabilityMeasure M := by
    constructor
    dsimp only [M]
    rw [Measure.finset_sum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← hcast, hmass, ENNReal.ofReal_one]
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  letI : IsProbabilityMeasure M := hM
  have hinj : Function.Injective Gamma.mulVec := by
    apply (LinearMap.ker_eq_bot (f := Gamma.mulVecLin)).mp
    apply Submodule.finrank_eq_zero.mp
    have hh := LinearMap.finrank_range_add_finrank_ker Gamma.mulVecLin
    rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, hrank,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hh
    omega
  let E := EuclideanSpace.equiv (Fin r) ℝ
  let σ := Real.sqrt ((t + eps) / 2)
  let Y : Fin n → Finset (Fin n) × Ω → Fin r → ℝ := fun i z =>
    E ((1 + t) • maskedSummand X z.1 i z.2)
  let V : Finset (Fin n) × Ω → Fin r → ℝ := fun z => ∑ i, Y i z
  let H : ΩG → Fin r → ℝ := fun g => E (σ • G g)
  have hYm (i : Fin n) : Measurable (Y i) := by
    have hb : MeasurableSet {b : Finset (Fin n) | i ∈ b} := by trivial
    have hmasked : Measurable (fun z : Finset (Fin n) × Ω => maskedSummand X z.1 i z.2) :=
      Measurable.ite (measurable_fst hb) ((hXm i).comp measurable_snd) measurable_const
    exact E.continuous.measurable.comp (hmasked.const_smul (1 + t))
  have hVm : Measurable V := by
    dsimp only [V]
    fun_prop
  have hHm : Measurable H := E.continuous.measurable.comp (hGm.const_smul σ)
  obtain ⟨hYi, hYc, hYvar⟩ := masked_independent_face_moments_480e6144
    P n p r delta t Gamma X hn hp hr hd ht ht1 hinj hrows hXm hXi hXc hXcov hXbd hM
  have hV0 (z : (Finset (Fin n) × Ω) × ΩG) : E (V0 z) = V z.1 + H z.2 := by
    dsimp only [V0, V, H, Y]
    rw [map_add, Finset.smul_sum, map_sum]
  let F := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection Gamma
  let R := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleShiftedRegion Gamma
  let N := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceNorm Gamma
  let e : Fin (2*p) ≃ Fin (p+p) := (Fin.castOrderIso (two_mul p)).toEquiv
  have hF (j : Fin (2*p)) (x : Fin r → ℝ) : F j x = ∑ k, signedNormal Gamma (e j) k * x k := by
    change Fin.addCases (motive := fun _ : Fin (p+p) => ℝ) (fun j : Fin p => Gamma.mulVec x j)
      (fun j : Fin p => -(Gamma.mulVec x j)) (e j) = _
    generalize e j = j'
    induction j' using Fin.addCases with
    | left j' => simp [signedNormal, Matrix.mulVec, dotProduct]
    | right j' =>
      simp only [Fin.addCases_right, signedNormal, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rfl
  have hA (a : Fin (p+p) → ℝ) (w : ℝ) (x : Support r) :
      x ∈ A a w ↔ E x ∈ R (a ∘ e) w := by
    change (∀ j, _) ↔ ∀ j, F j (E x) ≤ (a ∘ e) j + w
    simp only [hF, Function.comp_apply]
    exact ⟨fun h j => h (e j), fun h j => by simpa using h (e.symm j)⟩
  let Z := (Finset (Fin n) × Ω) × ΩG
  let Y' : Fin n → Z → Fin r → ℝ := fun i z => Y i z.1
  let H' : Z → Fin r → ℝ := fun z => H z.2
  let V' : Z → Fin r → ℝ := fun z => V z.1
  have hfst : MeasurePreserving (Prod.fst : Z → _) mu (M.prod P) := measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Z → _) mu Q := measurePreserving_snd
  have hYm' (i : Fin n) : Measurable (Y' i) := (hYm i).comp measurable_fst
  have hHm' : Measurable H' := hHm.comp measurable_snd
  have hVm' : Measurable V' := hVm.comp measurable_fst
  have hHY : IndepFun H' (fun z i => Y' i z) mu :=
    (indepFun_prod (measurable_pi_lambda (fun z i => Y i z) hYm) hHm).symm
  have hVH : IndepFun V' H' mu := indepFun_prod hVm hHm
  have hYc' (i : Fin n) : (∫ z, Y' i z ∂mu) = 0 := by
    have hh := integral_map (μ := mu) hfst.measurable.aemeasurable (f := Y i) (hYm i).aestronglyMeasurable
    rw [hfst.map_eq] at hh
    exact hh.symm.trans (hYc i)
  have hFm (j : Fin (2*p)) : Measurable (F j) := by
    have hh : F j = fun x => ∑ k, signedNormal Gamma (e j) k * x k := funext (hF j)
    rw [hh]
    fun_prop
  have hYvar' (j : Fin (2*p)) : variance (fun z => F j (V' z)) mu = 1-t := by
    have hh := variance_map (μ := mu) (X := fun z => F j (V z))
      ((hFm j).comp hVm).aemeasurable hfst.measurable.aemeasurable
    rw [hfst.map_eq] at hh
    refine hh.symm.trans ?_
    simp only [hF, V, Finset.sum_apply]
    exact hYvar (e j)
  have hYi' : iIndepFun Y' mu := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hYi ⊢
    intro s sets hm
    have hm' (i) (hi : i ∈ s) : MeasurableSet (Y i ⁻¹' sets i) := hYm i (hm i hi)
    have heq : (⋂ i ∈ s, Y' i ⁻¹' sets i) = Prod.fst ⁻¹' (⋂ i ∈ s, Y i ⁻¹' sets i) := by
      ext z
      simp [Y']
    have hmeas : MeasurableSet (⋂ i ∈ s, Y i ⁻¹' sets i) :=
      MeasurableSet.biInter s.finite_toSet.countable (fun i hi => hm' i hi)
    have hmap (B : Set (Finset (Fin n) × Ω)) (hB : MeasurableSet B) :
        mu (Prod.fst ⁻¹' B) = (M.prod P) B := by
      rw [← Measure.map_apply (μ := mu) hfst.measurable hB, hfst.map_eq]
    rw [heq, hmap _ hmeas, hYi s hm]
    apply Finset.prod_congr rfl
    intro i hi
    exact (hmap _ (hm' i hi)).symm
  have hYbd' (i : Fin n) : ∀ᵐ z ∂mu, N (Y' i z) ≤ 2*delta := by
    have hpull : MeasurePreserving (fun z : Z => z.1.2) mu P :=
      (measurePreserving_snd (μ := M) (ν := P)).comp hfst
    have hh : ∀ᵐ ω ∂Measure.map (fun z : Z => z.1.2) mu,
        ‖Gamma.mulVec (E (X i ω))‖ ≤ delta := by rw [hpull.map_eq]; exact hXbd i
    filter_upwards [ae_of_ae_map hpull.measurable.aemeasurable hh] with z hz
    change ‖Gamma.mulVec (E ((1+t) • maskedSummand X z.1.1 i z.1.2))‖ ≤ 2*delta
    rw [map_smul, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    unfold maskedSummand
    split
    · exact (mul_le_mul_of_nonneg_left hz (by positivity)).trans (mul_le_mul_of_nonneg_right (by linarith) hd)
    · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd
  letI : IsGaussian (Measure.map G Q) := hGg
  have hGL2 : MemLp G 2 Q := by
    have hpG : MeasurePreserving G Q (Measure.map G Q) := ⟨hGm, rfl⟩
    exact (IsGaussian.memLp_id (Measure.map G Q) 2 (by norm_num)).comp_measurePreserving hpG
  let D : Support r →L[ℝ] (Fin r → ℝ) := σ • E.toContinuousLinearMap
  have hD (x : Support r) : D x = E (σ • x) := by simp [D]
  have hHg : IsGaussian (Measure.map H' mu) := by
    have hh := isGaussian_map (μ := Measure.map G Q) D
    rw [Measure.map_map D.continuous.measurable hGm] at hh
    have hcomp : (D ∘ G) = H := funext fun g => hD (G g)
    rw [hcomp] at hh
    have heq := Measure.map_map (μ := mu) hHm hsnd.measurable
    rw [hsnd.map_eq] at heq
    exact heq ▸ hh
  have hHc : (∫ z, H' z ∂mu) = 0 := by
    have hh := integral_map (μ := mu) hsnd.measurable.aemeasurable (f := H) hHm.aestronglyMeasurable
    rw [hsnd.map_eq] at hh
    refine hh.symm.trans ?_
    have hcomp : H = D ∘ G := (funext fun g => hD (G g)).symm
    rw [hcomp]
    change (∫ g, D (G g) ∂Q) = 0
    rw [D.integral_comp_comm (hGL2.integrable (by norm_num)), hGc, map_zero]
  have hGcoord (k : Fin r) : MemLp (fun g => E (G g) k) 2 Q := by
    let B : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    exact (B.comp E.toContinuousLinearMap).comp_memLp' hGL2
  have hHvar (j : Fin (2*p)) : variance (fun z => F j (H' z)) mu = (t+eps)/2 := by
    have hh := variance_map (μ := mu) (X := fun g => F j (H g))
      ((hFm j).comp hHm).aemeasurable hsnd.measurable.aemeasurable
    rw [hsnd.map_eq] at hh
    refine hh.symm.trans ?_
    let u := signedNormal Gamma (e j)
    let W : Fin r → ΩG → ℝ := fun k g => (σ * u k) * E (G g) k
    have hW (k : Fin r) : MemLp (W k) 2 Q := (hGcoord k).const_mul _
    have hWsum : MemLp (∑ k, W k) 2 Q := memLp_finset_sum' _ (fun k _ => hW k)
    have hFW : (fun g => F j (H g)) = ∑ k, W k := by
      funext g
      rw [hF, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp [H, W, u]
      ring
    have hu : ∑ k, (u k)^2 = 1 := by
      dsimp only [u]
      generalize e j = j'
      induction j' using Fin.addCases with
      | left i => simpa [signedNormal] using hrows i
      | right i =>
        simp only [signedNormal, Fin.addCases_right, Pi.neg_apply, neg_sq]
        exact hrows i
    rw [hFW, ← covariance_self hWsum.aemeasurable, covariance_sum_left hW hWsum]
    calc
      _ = ∑ k, ∑ l, (σ * u k) * ((σ * u l) * (1 : Matrix (Fin r) (Fin r) ℝ) k l) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [covariance_sum_right hW (hW k)]
        apply Finset.sum_congr rfl
        intro l _
        dsimp only [W]
        rw [covariance_const_mul_left, covariance_const_mul_right, hGcov]
      _ = σ^2 * ∑ k, (u k)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, if_true]
        ring
      _ = (t+eps)/2 := by rw [hu, mul_one, Real.sq_sqrt (by positivity : 0 ≤ (t+eps)/2)]
  have hset (a : Fin (p+p) → ℝ) (w : ℝ) :
      {z | V0 z ∈ A a w \ A a (-w)} = {z : Z | V' z + H' z ∈ R (a ∘ e) w \ R (a ∘ e) (-w)} := by
    ext z
    change (V0 z ∈ A a w ∧ V0 z ∉ A a (-w)) ↔ _
    rw [hA, hA, hV0]
    rfl
  let ES : ℝ := ∫ ω, ‖Gamma.mulVec (E (S ω))‖ ∂P
  let EG : ℝ := ∫ g, ‖Gamma.mulVec (E (G g))‖ ∂Q
  have hES : 0 ≤ ES := integral_nonneg fun _ => norm_nonneg _
  have hEG : 0 ≤ EG := integral_nonneg fun _ => norm_nonneg _
  have hHnorm : (∫ z, N (H' z) ∂mu) ≤ EG := by
    have hm : Measurable (fun g => ‖Gamma.mulVec (H g)‖) := by
      have hf (i : Fin p) : Measurable (fun g => Gamma.mulVec (H g) i) := by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop
      exact (measurable_pi_lambda _ hf).norm
    have hh := integral_map (μ := mu) hsnd.measurable.aemeasurable (f := fun g => N (H g)) hm.aestronglyMeasurable
    rw [hsnd.map_eq] at hh
    change _ ≤ EG
    refine hh.symm.le.trans ?_
    have hpt (g : ΩG) : N (H g) = σ * ‖Gamma.mulVec (E (G g))‖ := by
      change ‖Gamma.mulVec (E (σ • G g))‖ = _
      rw [map_smul, Matrix.mulVec_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    simp only [hpt, integral_const_mul]
    have hσ : σ ≤ 1 := by
      change Real.sqrt ((t+eps)/2) ≤ 1
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (t+eps)/2 ≤ 1 by linarith)
    exact mul_le_of_le_one_left hEG hσ
  let B : Support r →L[ℝ] (Fin p → ℝ) := Gamma.mulVecLin.toContinuousLinearMap.comp E.toContinuousLinearMap
  have hB (x : Support r) : B x = Gamma.mulVec (E x) := rfl
  let U : Fin n → Ω → Fin p → ℝ := fun i ω => B (X i ω)
  have hUm (i : Fin n) : Measurable (U i) := B.continuous.measurable.comp (hXm i)
  have hUi : iIndepFun U P := hXi.comp (fun _ => B) (fun _ => B.continuous.measurable)
  have hUint (i : Fin n) : Integrable (U i) P :=
    Integrable.of_bound (hUm i).aestronglyMeasurable delta (hXbd i)
  have hBinj : Function.Injective B := by
    intro x y hxy
    apply E.injective
    exact hinj hxy
  obtain ⟨J, hJ⟩ := LinearMap.exists_leftInverse_of_injective B.toLinearMap
    (LinearMap.ker_eq_bot.mpr hBinj)
  have hJapp (x : Support r) : J (B x) = x := DFunLike.congr_fun hJ x
  have hXint (i : Fin n) : Integrable (X i) P := by
    have hh := J.toContinuousLinearMap.integrable_comp (hUint i)
    change Integrable (fun ω => J (B (X i ω))) P at hh
    simpa only [hJapp] using hh
  have hUc (i : Fin n) : (∫ ω, U i ω ∂P) = 0 := by
    change (∫ ω, B (X i ω) ∂P) = 0
    rw [B.integral_comp_comm (hXint i), hXc, map_zero]
  let Ub (b : Finset (Fin n)) (ω : Ω) : Fin p → ℝ := ∑ i ∈ b, U i ω
  have hUbm (b : Finset (Fin n)) : Measurable (Ub b) := by
    dsimp [Ub]
    fun_prop
  have hUbint (b : Finset (Fin n)) : Integrable (Ub b) P :=
    integrable_finset_sum b (fun i _ => hUint i)
  have hUbc (b : Finset (Fin n)) : (∫ ω, Ub b ω ∂P) = 0 := by
    dsimp only [Ub]
    rw [integral_finset_sum b (fun i _ => hUint i)]
    simp only [hUc, Finset.sum_const_zero]
  have hUS (ω : Ω) : Ub Finset.univ ω = B (S ω) := by
    simp only [Ub, U, S, map_sum]
  have hUble (b : Finset (Fin n)) : (∫ ω, ‖Ub b ω‖ ∂P) ≤ ES := by
    let d := Finset.univ \ b
    let μb := Measure.map (Ub b) P
    let μd := Measure.map (Ub d) P
    have hi : IndepFun (Ub b) (Ub d) P := by
      have h' := iIndepFun.indepFun_finset b d Finset.disjoint_sdiff hUi hUm
      let sb (x : b → Fin p → ℝ) := ∑ i, x i
      let sd (x : d → Fin p → ℝ) := ∑ i, x i
      have hsb : Measurable sb := by dsimp [sb]; fun_prop
      have hsd : Measurable sd := by dsimp [sd]; fun_prop
      have hbeq : sb ∘ (fun ω i => U (i : b).val ω) = Ub b := by
        funext ω
        exact (Finset.sum_subtype b (fun _ => Iff.rfl) (fun i => U i ω)).symm
      have hdeq : sd ∘ (fun ω i => U (i : d).val ω) = Ub d := by
        funext ω
        exact (Finset.sum_subtype d (fun _ => Iff.rfl) (fun i => U i ω)).symm
      simpa only [hbeq, hdeq] using h'.comp hsb hsd
    have hj := (indepFun_iff_map_prod_eq_prod_map_map (hUbm b).aemeasurable (hUbm d).aemeasurable).mp hi
    have hpb : MeasurePreserving (Ub b) P μb := ⟨hUbm b, rfl⟩
    have hpd : MeasurePreserving (Ub d) P μd := ⟨hUbm d, rfl⟩
    have hpbd : MeasurePreserving (fun ω => (Ub b ω, Ub d ω)) P (μb.prod μd) :=
      ⟨(hUbm b).prodMk (hUbm d), hj⟩
    letI : IsProbabilityMeasure μb := ⟨by dsimp only [μb]; rw [Measure.map_apply (hUbm b) MeasurableSet.univ]; simp⟩
    letI : IsProbabilityMeasure μd := ⟨by dsimp only [μd]; rw [Measure.map_apply (hUbm d) MeasurableSet.univ]; simp⟩
    have hidb : Integrable id μb := (hpb.integrable_comp measurable_id.aestronglyMeasurable).mp (hUbint b)
    have hidd : Integrable id μd := (hpd.integrable_comp measurable_id.aestronglyMeasurable).mp (hUbint d)
    have hzero : ∫ y, y ∂μd = 0 := by
      exact (integral_map (μ := P) (hUbm d).aemeasurable (f := id)
        measurable_id.aestronglyMeasurable).trans (hUbc d)
    have hJensen (x : Fin p → ℝ) : ‖x‖ ≤ ∫ y, ‖x + y‖ ∂μd := by
      have hmean : (∫ y, x+y ∂μd) = x := by
        have hi' : Integrable (fun y : Fin p → ℝ => y) μd := hidd
        rw [integral_add (integrable_const x) hi', hzero, add_zero, integral_const]
        simp [Measure.real]
      simpa only [hmean] using (norm_integral_le_integral_norm (μ := μd) (fun y => x + y))
    have hnormint : Integrable (fun z : (Fin p → ℝ) × (Fin p → ℝ) => ‖z.1+z.2‖) (μb.prod μd) :=
      ((hidb.comp_fst μd).add (hidd.comp_snd μb)).norm
    have hmapb : (∫ x, ‖x‖ ∂μb) = ∫ ω, ‖Ub b ω‖ ∂P :=
      integral_map (μ := P) (hUbm b).aemeasurable (f := fun x => ‖x‖) continuous_norm.measurable.aestronglyMeasurable
    have hnormm : Measurable (fun z : (Fin p → ℝ) × (Fin p → ℝ) => ‖z.1+z.2‖) := by fun_prop
    have hmapbd := integral_map (μ := P) hpbd.measurable.aemeasurable hnormm.aestronglyMeasurable
    rw [hpbd.map_eq] at hmapbd
    rw [← hmapb]
    calc
      (∫ x, ‖x‖ ∂μb) ≤ ∫ x, ∫ y, ‖x + y‖ ∂μd ∂μb :=
        integral_mono hidb.norm hnormint.integral_prod_left hJensen
      _ = ∫ z, ‖z.1+z.2‖ ∂μb.prod μd := (integral_prod _ hnormint).symm
      _ = ES := by
        refine hmapbd.trans ?_
        have hsum (ω : Ω) : Ub b ω + Ub d ω = B (S ω) := by
          rw [← hUS ω, add_comm]
          exact Finset.sum_sdiff (Finset.subset_univ b)
        simp only [hsum, hB, ES]
  have hVnorm : (∫ z, N (V' z) ∂mu) ≤ 2 * ES := by
    let JΓ : (Fin r → ℝ) →L[ℝ] (Fin p → ℝ) := Gamma.mulVecLin.toContinuousLinearMap
    have hJΓ (x : Fin r → ℝ) : JΓ x = Gamma.mulVec x := rfl
    have hint (i : Fin n) : Integrable (fun z => JΓ (Y' i z)) mu :=
      Integrable.of_bound (JΓ.continuous.measurable.comp (hYm' i)).aestronglyMeasurable (2*delta) (hYbd' i)
    have hs : Integrable (fun z => JΓ (V' z)) mu := by
      have hh := integrable_finset_sum Finset.univ (fun i _ => hint i)
      simpa only [V', V, Y', map_sum] using hh
    have hm : Measurable (fun z => N (V z)) := (JΓ.continuous.measurable.comp hVm).norm
    have hprod : Integrable (fun z => N (V z)) (M.prod P) :=
      (hfst.integrable_comp hm.aestronglyMeasurable).mp hs.norm
    have heq : (∫ z, N (V z) ∂M.prod P) = ∫ z, N (V' z) ∂mu := by
      have hh := integral_map (μ := mu) hfst.measurable.aemeasurable hm.aestronglyMeasurable
      rw [hfst.map_eq] at hh
      exact hh
    have hpoint (b : Finset (Fin n)) (ω : Ω) : N (V (b, ω)) = (1+t) * ‖Ub b ω‖ := by
      have hvec : Gamma.mulVec (V (b, ω)) = (1+t) • Ub b ω := by
        dsimp only [V, Y, Ub]
        rw [Matrix.mulVec_sum, Finset.smul_sum]
        simp only [map_smul, Matrix.mulVec_smul]
        rw [← Finset.smul_sum, ← Finset.smul_sum]
        congr 1
        have hh : Finset.univ.filter (fun i => i ∈ b) = b := by ext i; simp
        conv_rhs => rw [← hh, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ b
        · rw [if_pos hi]
          change Gamma.mulVec (E (if i ∈ b then X i ω else 0)) = U i ω
          rw [if_pos hi]
          rfl
        · rw [if_neg hi]
          change Gamma.mulVec (E (if i ∈ b then X i ω else 0)) = 0
          rw [if_neg hi, map_zero]
          simp
      change ‖Gamma.mulVec (V (b, ω))‖ = _
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← heq, integral_prod _ hprod]
    calc
      _ ≤ ∫ _ : Finset (Fin n), 2 * ES ∂M := by
        apply integral_mono hprod.integral_prod_left (integrable_const _)
        intro b
        simp only [hpoint, integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hUble b) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hES)
      _ = 2 * ES := by simp [integral_const, Measure.real]
  have hmaxS : ES ≤ 1 + max ES EG := by linarith [le_max_left ES EG]
  have hmaxG : EG ≤ 1 + max ES EG := by linarith [le_max_right ES EG]
  have hmax : 0 ≤ 1 + max ES EG := hES.trans hmaxS
  have hsqrt (v : ℝ) (hv : 1/3 ≤ v) : Real.sqrt (L p / v) ≤ 2 * Real.sqrt (L p) := by
    have hv' : 0 < v := by linarith
    have hLp : 0 ≤ L p := by linarith
    calc
      Real.sqrt (L p / v) ≤ Real.sqrt (4 * L p) := by
        apply Real.sqrt_le_sqrt
        apply (div_le_iff₀ hv').2
        nlinarith [mul_nonneg hLp (show 0 ≤ 4*v-1 by linarith)]
      _ = 2 * Real.sqrt (L p) := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (4:ℝ))]; norm_num
  exact ⟨hM, hkap, by
    intro a w hw
    rw [hset]
    let T := mu.real {z : Z | V' z + H' z ∈ R (a ∘ e) w \ R (a ∘ e) (-w)}
    have hwd : 0 ≤ w + delta := by positivity
    have hwidth : w + 2*delta ≤ 2*(w+delta) := by linarith
    have hC0 : 0 ≤ 12*(C+1) := by positivity
    change T ≤ 12*(C+1) * min (Real.sqrt (L p)) (1 + max ES EG) * (w+delta)
    rw [mul_min_of_nonneg _ _ hC0, min_mul_of_nonneg _ _ hwd]
    apply le_min
    · by_cases ht' : t ≤ 2/3
      · have hb := (hshell mu p r Gamma hp hr hinj hrows).1 n Y' (2*delta) (1-t) hn hYm' hYi' hYc' hYbd' (by linarith) hYvar' H' hHm' hHY (a ∘ e) w hw
        have hb' : T ≤ C * ((w + 2*delta) * Real.sqrt (L p / (1-t))) :=
          hb.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hC.le)
        refine hb'.trans ?_
        have hh := mul_le_mul hwidth (hsqrt (1-t) (by linarith)) (Real.sqrt_nonneg _) (by positivity)
        have hh' := mul_le_mul_of_nonneg_left hh hC.le
        nlinarith [mul_nonneg (show 0 ≤ 8*C+12 by linarith) (mul_nonneg hwd (Real.sqrt_nonneg (L p)))]
      · have hv : 1/3 ≤ (t+eps)/2 := by linarith
        have hb := (hshell mu p r Gamma hp hr hinj hrows).2 H' ((t+eps)/2) hHm' hHg hHc (by linarith) hHvar V' hVm' hVH (a ∘ e) w hw
        have hb' : T ≤ C * (w * Real.sqrt (L p / ((t+eps)/2))) := by
          apply le_trans _ (hb.2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le))
          simpa only [add_comm] using hb.1
        refine hb'.trans ?_
        have hh := mul_le_mul (show w ≤ w+delta by linarith) (hsqrt _ hv) (Real.sqrt_nonneg _) hwd
        have hh' := mul_le_mul_of_nonneg_left hh hC.le
        nlinarith [mul_nonneg (show 0 ≤ 10*C+12 by linarith) (mul_nonneg hwd (Real.sqrt_nonneg (L p)))]
    · by_cases ht' : t ≤ 2/3
      · have hb := (hshell mu p r Gamma hp hr hinj hrows).1 n Y' (2*delta) (1-t) hn hYm' hYi' hYc' hYbd' (by linarith) hYvar' H' hHm' hHY (a ∘ e) w hw
        have hb' : T ≤ C * ((w + 2*delta) / (1-t) * (∫ z, N (V' z) ∂mu)) :=
          hb.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hC.le)
        have hdiv : (w+2*delta)/(1-t) ≤ 6*(w+delta) := by
          apply (div_le_iff₀ (by linarith)).2
          nlinarith [mul_nonneg hwd (show 0 ≤ 2-3*t by linarith)]
        refine hb'.trans ?_
        have hh := mul_le_mul hdiv (hVnorm.trans (mul_le_mul_of_nonneg_left hmaxS (by norm_num)))
          (integral_nonneg fun z => norm_nonneg (Gamma.mulVec (V' z))) (by positivity)
        have hh' := mul_le_mul_of_nonneg_left hh hC.le
        nlinarith [mul_nonneg hmax hwd]
      · have hv : 1/3 ≤ (t+eps)/2 := by linarith
        have hb := (hshell mu p r Gamma hp hr hinj hrows).2 H' ((t+eps)/2) hHm' hHg hHc (by linarith) hHvar V' hVm' hVH (a ∘ e) w hw
        have hb' : T ≤ (2*w)/((t+eps)/2) * (∫ z, N (H' z) ∂mu) := by
          have hh := hb.1.trans (min_le_right _ _)
          simpa only [add_comm] using hh
        have hdiv : (2*w)/((t+eps)/2) ≤ 6*(w+delta) := by
          apply (div_le_iff₀ (by linarith)).2
          nlinarith [mul_nonneg hwd (show 0 ≤ 3*(t+eps)-2 by linarith)]
        refine hb'.trans ?_
        have hh := mul_le_mul hdiv (hHnorm.trans hmaxG)
          (integral_nonneg fun z => norm_nonneg (Gamma.mulVec (H' z))) (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ 12*C+6 by linarith) (mul_nonneg hmax hwd)]⟩
  /- @proof-region region.target-node.session.0f5829c1be2d9c1e end -/

end

end Statlib.Imported

