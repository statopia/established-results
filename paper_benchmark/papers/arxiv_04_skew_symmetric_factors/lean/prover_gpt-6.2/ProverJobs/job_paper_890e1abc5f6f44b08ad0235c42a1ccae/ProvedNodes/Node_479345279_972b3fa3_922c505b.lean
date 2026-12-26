import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem fair_diagonal_completion_972b3fa3 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : (n : ℕ) → SkewSpikeNoiseIndexAt n → Ω → ℝ)
    (hMeasurable : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), Measurable (eps n p))
    (hIndependent : ∀ n : ℕ, iIndepFun (eps n) μ)
    (hIdentical : ∀ (n m : ℕ) (p : SkewSpikeNoiseIndexAt n)
      (q : SkewSpikeNoiseIndexAt m), IdentDistrib (eps n p) (eps m q) μ μ)
    (hMean : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), (∫ ω, eps n p ω ∂μ) = 0)
    (hVariance : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n), variance (eps n p) μ = 1)
    (hMoments : ∀ (n : ℕ) (p : SkewSpikeNoiseIndexAt n) (k : ℕ),
      Integrable (fun ω : Ω => |eps n p ω| ^ k) μ),
    let fair : Measure Bool := (PMF.bernoulli (1 / 2 : NNReal) (by norm_num)).toMeasure
    let ν : Measure (ℕ → Bool) :=
      Measure.infinitePi (X := fun _ : ℕ => Bool) (fun _ : ℕ => fair)
    let ρ : Measure (Ω × (ℕ → Bool)) := μ.prod ν
    let sign (s : ℕ → Bool) (i : ℕ) : ℂ := if s i then 1 else -1
    let W (n : ℕ) (ω : Ω) : Matrix (Fin n) (Fin n) ℂ :=
      fun i j => Complex.I * (skewSpikeNoiseAt n (eps n) ω i j : ℂ) /
        (Real.sqrt (n : ℝ) : ℂ)
    let B (n : ℕ) (a : Ω × (ℕ → Bool)) : Matrix (Fin n) (Fin n) ℂ :=
      W n a.1 + (Real.sqrt (n : ℝ) : ℂ)⁻¹ •
        Matrix.diagonal (fun i : Fin n => sign a.2 i.val)
    let upper (n : ℕ) (q : {ij : Fin n × Fin n // ij.1 ≤ ij.2})
        (a : Ω × (ℕ → Bool)) : ℂ := B n a q.val.1 q.val.2
    let second (n : ℕ) (i j : Fin n) : ℝ := ∫ a, ‖B n a i j‖ ^ (2 : ℕ) ∂ρ
    (∀ n : ℕ, 0 < n →
      (∀ i j : Fin n, Measurable (fun a : Ω × (ℕ → Bool) => B n a i j)) ∧
      (∀ a : Ω × (ℕ → Bool), (B n a).IsHermitian) ∧
      iIndepFun (upper n) ρ ∧
      (∀ q : {ij : Fin n × Fin n // ij.1 ≤ ij.2},
        Integrable (upper n q) ρ ∧ (∫ a, upper n q a ∂ρ) = 0) ∧
      (∀ i j : Fin n, Integrable (fun a : Ω × (ℕ → Bool) => ‖B n a i j‖ ^ (2 : ℕ)) ρ ∧
        second n i j = 1 / (n : ℝ)) ∧
      (∀ i j : Fin n, 1 / (n : ℝ) ≤ second n i j ∧ second n i j ≤ 1 / (n : ℝ)) ∧
      (∀ i : Fin n, (∑ j : Fin n, second n i j) = 1)) ∧
    (∀ p : ℕ, 0 < p → ∃ M : ℝ, ∀ (n : ℕ), 0 < n → ∀ i j : Fin n,
      Integrable (fun a : Ω × (ℕ → Bool) =>
        ‖(Real.sqrt (n : ℝ) : ℂ) * B n a i j‖ ^ p) ρ ∧
      (∫ a, ‖(Real.sqrt (n : ℝ) : ℂ) * B n a i j‖ ^ p ∂ρ) ≤ M) := by
  /- @proof-region region.target-node.session.28822de1cf3f50d5 begin -/
  classical
  intro Ω _ μ _ eps hMeasurable hIndependent hIdentical hMean hVariance hMoments
  intro fair ν ρ sign W B upper second
  letI : IsProbabilityMeasure fair := PMF.toMeasure.isProbabilityMeasure _
  letI : ∀ _ : ℕ, IsProbabilityMeasure fair := fun _ => inferInstance
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let r (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)
  let sg (b : Bool) : ℂ := if b then 1 else -1
  have hsg : Measurable sg := Measurable.of_discrete
  have hr (n : ℕ) (hn : 0 < n) : r n ≠ 0 := by
    have hs : 0 < Real.sqrt (n : ℝ) := by positivity
    simp [r, hs.ne']
  have hdiag (n : ℕ) (a : Ω × (ℕ → Bool)) (i : Fin n) :
      B n a i i = (r n)⁻¹ * sg (a.2 i.val) := by
    simp [B, W, skewSpikeNoiseAt, r, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, sign, sg]
  have hup (n : ℕ) (a : Ω × (ℕ → Bool)) (i j : Fin n) (h : i < j) :
      B n a i j = Complex.I * (eps n ⟨(i,j), h⟩ a.1 : ℂ) / r n := by
    simp [B, W, skewSpikeNoiseAt, r, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ h.ne, h]
  have hlow (n : ℕ) (a : Ω × (ℕ → Bool)) (i j : Fin n) (h : j < i) :
      B n a i j = -(Complex.I * (eps n ⟨(j,i), h⟩ a.1 : ℂ) / r n) := by
    simp [B, W, skewSpikeNoiseAt, r, Matrix.add_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ (Ne.symm h.ne), h, h.not_gt, neg_div]
  have hBmeas (n : ℕ) (i j : Fin n) :
      Measurable (fun a : Ω × (ℕ → Bool) => B n a i j) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [hup n _ i j h]
      exact (measurable_const.mul (Complex.measurable_ofReal.comp
        ((hMeasurable n _).comp measurable_fst))).div_const _
    · simp only [hdiag]
      exact measurable_const.mul (hsg.comp ((measurable_pi_apply i.val).comp measurable_snd))
    · simp only [hlow n _ i j h]
      exact ((measurable_const.mul (Complex.measurable_ofReal.comp
        ((hMeasurable n _).comp measurable_fst))).div_const _).neg
  have hvar (n : ℕ) (q : SkewSpikeNoiseIndexAt n) :
      (∫ a, |eps n q a| ^ (2 : ℕ) ∂μ) = 1 := by
    have hv := hVariance n q
    rw [variance_eq_integral (hMeasurable n q).aemeasurable, hMean n q] at hv
    simpa [sq_abs] using hv
  have hsignInd : iIndepFun (fun (i : ℕ) (s : ℕ → Bool) => sg (s i)) ν := by
    exact iIndepFun_infinitePi (P := fun _ : ℕ => fair) (fun _ => hsg)
  have hsignMean : (∫ b, sg b ∂fair) = 0 := by
    dsimp [fair]
    rw [PMF.integral_eq_sum]
    have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
    rw [hu]
    norm_num [PMF.bernoulli_apply, sg]
  have hfst : MeasurePreserving (Prod.fst : Ω × (ℕ → Bool) → Ω) ρ μ :=
    measurePreserving_fst
  have hsnd : MeasurePreserving (Prod.snd : Ω × (ℕ → Bool) → (ℕ → Bool)) ρ ν :=
    measurePreserving_snd
  have heval (i : ℕ) : MeasurePreserving (fun a : Ω × (ℕ → Bool) => a.2 i) ρ fair :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => fair) i).comp hsnd
  have hnoiseMoment (n : ℕ) (q : SkewSpikeNoiseIndexAt n) (p : ℕ) :
      Integrable (fun a : Ω × (ℕ → Bool) => |eps n q a.1| ^ p) ρ ∧
      (∫ a, |eps n q a.1| ^ p ∂ρ) = (∫ w, |eps n q w| ^ p ∂μ) := by
    refine ⟨(hfst.integrable_comp (hMoments n q p).aestronglyMeasurable).mpr (hMoments n q p), ?_⟩
    simpa [ρ] using (integral_fun_fst (μ := μ) (ν := ν) (fun w => |eps n q w| ^ p))
  have hsgNorm (b : Bool) : ‖sg b‖ = 1 := by cases b <;> simp [sg]
  have hscaledNorm (n : ℕ) (hn : 0 < n) (a : Ω × (ℕ → Bool)) (i j : Fin n) :
      ‖r n * B n a i j‖ =
        if h : i < j then |eps n ⟨(i,j), h⟩ a.1|
        else if h' : j < i then |eps n ⟨(j,i), h'⟩ a.1| else 1 := by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hup n a i j h, dif_pos h]
      have hc (z : ℂ) : r n * (z / r n) = z := by field_simp [hr n hn]
      rw [hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      rfl
    · rw [hdiag, dif_neg (lt_irrefl i), dif_neg (lt_irrefl i), ← mul_assoc]
      simp [hr n hn, hsgNorm]
    · rw [hlow n a i j h, dif_neg h.not_gt, dif_pos h, mul_neg, norm_neg]
      have hc (z : ℂ) : r n * (z / r n) = z := by field_simp [hr n hn]
      rw [hc, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      rfl
  have hscaledMoment (n : ℕ) (hn : 0 < n) (i j : Fin n) (p : ℕ) :
      Integrable (fun a => ‖r n * B n a i j‖ ^ p) ρ ∧
      (∫ a, ‖r n * B n a i j‖ ^ p ∂ρ) =
        if h : i < j then (∫ w, |eps n ⟨(i,j), h⟩ w| ^ p ∂μ)
        else if h' : j < i then (∫ w, |eps n ⟨(j,i), h'⟩ w| ^ p ∂μ) else 1 := by
    simp only [hscaledNorm n hn]
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [dif_pos h]
      exact hnoiseMoment n ⟨(i,j), h⟩ p
    · simp [integrable_const]
    · simp only [dif_neg h.not_gt, dif_pos h]
      exact hnoiseMoment n ⟨(j,i), h⟩ p
  have hscaledTwo (n : ℕ) (hn : 0 < n) (i j : Fin n) :
      (∫ a, ‖r n * B n a i j‖ ^ (2 : ℕ) ∂ρ) = 1 := by
    rw [(hscaledMoment n hn i j 2).2]
    split_ifs <;> first | exact hvar n _ | rfl
  have hsecond (n : ℕ) (hn : 0 < n) (i j : Fin n) :
      Integrable (fun a => ‖B n a i j‖ ^ (2 : ℕ)) ρ ∧ second n i j = 1 / (n : ℝ) := by
    have hrs : ‖r n‖ ^ (2 : ℕ) = (n : ℝ) := by
      rw [show ‖r n‖ = Real.sqrt (n : ℝ) by simp [r, Complex.norm_real, abs_of_nonneg]]
      exact Real.sq_sqrt (by positivity)
    have heq : (fun a => ‖B n a i j‖ ^ (2 : ℕ)) =
        fun a => (n : ℝ)⁻¹ * ‖r n * B n a i j‖ ^ (2 : ℕ) := by
      funext a
      rw [norm_mul, mul_pow, hrs, ← mul_assoc]
      rw [inv_mul_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_mul]
    refine ⟨?_, ?_⟩
    · rw [heq]
      exact (hscaledMoment n hn i j 2).1.const_mul _
    · change (∫ a, ‖B n a i j‖ ^ (2 : ℕ) ∂ρ) = _
      rw [heq, integral_const_mul, hscaledTwo n hn, mul_one, one_div]
  have huniform : ∀ p : ℕ, 0 < p → ∃ M : ℝ, ∀ (n : ℕ), 0 < n → ∀ i j : Fin n,
      Integrable (fun a => ‖r n * B n a i j‖ ^ p) ρ ∧
      (∫ a, ‖r n * B n a i j‖ ^ p ∂ρ) ≤ M := by
    intro p _
    let q₀ : SkewSpikeNoiseIndexAt 2 := ⟨(0,1), by decide⟩
    let m := ∫ w, |eps 2 q₀ w| ^ p ∂μ
    have hm (n : ℕ) (q : SkewSpikeNoiseIndexAt n) : (∫ w, |eps n q w| ^ p ∂μ) = m :=
      ((hIdentical n 2 q q₀).comp (u := fun x : ℝ => |x| ^ p) (by fun_prop)).integral_eq
    refine ⟨max 1 m, fun n hn i j => ⟨(hscaledMoment n hn i j p).1, ?_⟩⟩
    rw [(hscaledMoment n hn i j p).2]
    split_ifs <;> simp only [hm, le_max_right, le_max_left]
  refine ⟨?_, huniform⟩
  intro n hn
  refine ⟨hBmeas n, ?_, ?_, ?_, hsecond n hn, ?_, ?_⟩
  · intro a
    change (B n a).conjTranspose = B n a
    ext i j
    rw [Matrix.conjTranspose_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hlow n a j i h, hup n a i j h]
      simp [r, neg_div]
    · rw [hdiag]
      cases a.2 i.val <;> simp [r, sg]
    · rw [hup n a j i h, hlow n a i j h]
      simp [r, neg_div]
  · let X (q : SkewSpikeNoiseIndexAt n) (w : Ω) : ℂ :=
      Complex.I * (eps n q w : ℂ) / r n
    let Y (i : Fin n) (s : ℕ → Bool) : ℂ := (r n)⁻¹ * sg (s i.val)
    have hXm (q : SkewSpikeNoiseIndexAt n) : Measurable (X q) :=
      (measurable_const.mul (Complex.measurable_ofReal.comp (hMeasurable n q))).div_const _
    have hYm (i : Fin n) : Measurable (Y i) :=
      measurable_const.mul (hsg.comp (measurable_pi_apply i.val))
    have hX : iIndepFun X μ :=
      (hIndependent n).comp (fun _ (x : ℝ) => Complex.I * (x : ℂ) / r n)
        (fun _ => (measurable_const.mul Complex.measurable_ofReal).div_const _)
    have hY : iIndepFun Y ν :=
      (hsignInd.precomp (g := fun (i : Fin n) => i.val) Fin.val_injective).comp
        (fun _ (z : ℂ) => (r n)⁻¹ * z) (fun _ => measurable_const.mul measurable_id)
    let F (q : SkewSpikeNoiseIndexAt n ⊕ Fin n) : Ω × (ℕ → Bool) → ℂ :=
      Sum.elim (fun j a => X j a.1) (fun i a => Y i a.2) q
    have hF : iIndepFun F ρ := by
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro S sets hs
      obtain ⟨L, R, rfl⟩ : ∃ (L : Finset (SkewSpikeNoiseIndexAt n)) (R : Finset (Fin n)),
          L.disjSum R = S := ⟨S.toLeft, S.toRight, Finset.toLeft_disjSum_toRight⟩
      have hL (q : SkewSpikeNoiseIndexAt n) (hq : q ∈ L) : MeasurableSet (sets (Sum.inl q)) :=
        hs _ (Finset.mem_disjSum.mpr (Or.inl ⟨q, hq, rfl⟩))
      have hR (i : Fin n) (hi : i ∈ R) : MeasurableSet (sets (Sum.inr i)) :=
        hs _ (Finset.mem_disjSum.mpr (Or.inr ⟨i, hi, rfl⟩))
      have hrect : (⋂ q ∈ L.disjSum R, F q ⁻¹' sets q) =
          (⋂ q ∈ L, X q ⁻¹' sets (Sum.inl q)) ×ˢ (⋂ i ∈ R, Y i ⁻¹' sets (Sum.inr i)) := by
        ext a
        simp only [Set.mem_iInter, Set.mem_prod, Set.mem_preimage]
        constructor
        · intro ha
          exact ⟨fun q hq => ha _ (Finset.mem_disjSum.mpr (Or.inl ⟨q, hq, rfl⟩)),
            fun i hi => ha _ (Finset.mem_disjSum.mpr (Or.inr ⟨i, hi, rfl⟩))⟩
        · rintro ⟨ha, hb⟩ q hq
          rcases Finset.mem_disjSum.mp hq with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
          · exact ha j hj
          · exact hb i hi
      rw [hrect, show ρ = μ.prod ν from rfl, Measure.prod_prod,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hX) L hL,
        (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hY) R hR,
        ← Finset.prod_sumElim]
      apply Finset.prod_congr rfl
      intro q hq
      rcases Finset.mem_disjSum.mp hq with ⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩
      · exact (hfst.measure_preimage ((hL j hj).preimage (hXm j)).nullMeasurableSet).symm
      · exact (hsnd.measure_preimage ((hR i hi).preimage (hYm i)).nullMeasurableSet).symm
    let U := {ij : Fin n × Fin n // ij.1 ≤ ij.2}
    let g (q : U) : SkewSpikeNoiseIndexAt n ⊕ Fin n :=
      if h : q.val.1 < q.val.2 then Sum.inl ⟨q.val, h⟩ else Sum.inr q.val.1
    let e : SkewSpikeNoiseIndexAt n ⊕ Fin n → U :=
      Sum.elim (fun q => ⟨q.val, q.property.le⟩) (fun i => ⟨(i,i), le_rfl⟩)
    have hg (q : U) : e (g q) = q := by
      rcases q with ⟨⟨i,j⟩, hij⟩
      change i ≤ j at hij
      rcases lt_or_eq_of_le hij with h | rfl
      · simp [g, e, h]
      · simp [g, e]
    have hginj : Function.Injective g := by
      intro q q' h
      simpa only [hg] using congrArg e h
    have heq : upper n = fun q => F (g q) := by
      funext q a
      rcases q with ⟨⟨i,j⟩, hij⟩
      change i ≤ j at hij
      rcases lt_or_eq_of_le hij with h | rfl
      · simpa [g, F, X, upper, h] using hup n a i j h
      · simpa [g, F, Y, upper] using hdiag n a i
    rw [heq]
    exact hF.precomp hginj
  · intro q
    rcases q with ⟨⟨i,j⟩, hij⟩
    change i ≤ j at hij
    change Integrable (fun a => B n a i j) ρ ∧ (∫ a, B n a i j ∂ρ) = 0
    rcases lt_or_eq_of_le hij with h | rfl
    · simp only [hup n _ i j h, div_eq_mul_inv]
      let f : Ω → ℝ := eps n ⟨(i,j), h⟩
      change Integrable (fun a => Complex.I * (f a.1 : ℂ) * (r n)⁻¹) ρ ∧
        (∫ a, Complex.I * (f a.1 : ℂ) * (r n)⁻¹ ∂ρ) = 0
      have hf : Integrable f μ := by
        apply (hMoments n ⟨(i,j), h⟩ 1).mono ((hMeasurable n _).aestronglyMeasurable)
        exact Filter.Eventually.of_forall fun w => by simp
      have hfρ : Integrable (fun a : Ω × (ℕ → Bool) => (f a.1 : ℂ)) ρ :=
        (hfst.integrable_comp hf.aestronglyMeasurable).mpr hf |>.ofReal
      have hfm : (∫ a : Ω × (ℕ → Bool), (f a.1 : ℂ) ∂ρ) = 0 := by
        have hm : (∫ a : Ω × (ℕ → Bool), f a.1 ∂ρ) = 0 := by
          simpa [ρ, f, hMean] using (integral_fun_fst (μ := μ) (ν := ν) f)
        calc
          _ = Complex.ofReal (∫ a : Ω × (ℕ → Bool), f a.1 ∂ρ) :=
            integral_ofReal (𝕜 := ℂ) (μ := ρ) (f := fun a => f a.1)
          _ = 0 := by simp [hm]
      refine ⟨(hfρ.const_mul _).mul_const _, ?_⟩
      rw [integral_mul_const, integral_const_mul, hfm, mul_zero, zero_mul]
    · simp only [hdiag]
      have hsgρ : Integrable (fun a : Ω × (ℕ → Bool) => sg (a.2 i.val)) ρ := by
        apply Integrable.of_bound (hsg.comp (heval i.val).measurable).aestronglyMeasurable 1
        exact Filter.Eventually.of_forall fun a => by simp [hsgNorm]
      have hsm : (∫ a : Ω × (ℕ → Bool), sg (a.2 i.val) ∂ρ) = 0 := by
        have hm := integral_map (μ := ρ) (heval i.val).measurable.aemeasurable
          (f := sg) hsg.aestronglyMeasurable
        rw [(heval i.val).map_eq, hsignMean] at hm
        exact hm.symm
      exact ⟨hsgρ.const_mul _, by rw [integral_const_mul, hsm, mul_zero]⟩
  · intro i j
    rw [(hsecond n hn i j).2]
    exact ⟨le_rfl, le_rfl⟩
  · intro i
    simp only [(hsecond n hn i _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  /- @proof-region region.target-node.session.28822de1cf3f50d5 end -/

end Statlib.Imported

