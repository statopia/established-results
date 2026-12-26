import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.ProvedNodes.Node_502250944_eebf1e1c_5fef39b3
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.ProvedNodes.Node_805423454_10efdea3_c4491e61

namespace PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation
open GaussianSeedInterpolation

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianSeedInterpolation then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianSeedInterpolation))
open _root_.PaperProofTasks.job_paper_6301158a2c3c46ba91347a7aea3da575.Statlib.Imported.GaussianSeedInterpolation

set_option autoImplicit false in
theorem restoration_mixed_kernels_aefd3ca4 : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n r : ℕ) (Z : Fin n → Ω → Support r) (G : ΩG → Support r)
    (hZ : ∀ j : Fin n, Measurable (Z j)) (hIndep : iIndepFun Z P)
    (hZBound : ∀ j : Fin n, ∃ C : ℝ, ∀ᵐ omega ∂P, ‖Z j omega‖ ≤ C)
    (hG : Measurable G) (i : Fin n) (hCenter : (∫ omega, Z i omega ∂P) = 0)
    (t g sigma h : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hg : 0 < g)
    (hRho : (1 - t) / g ^ 2 ≤ 1)
    (f : Support r → ℝ) (hf : ContDiff ℝ 4 f)
    (hfBound : ∀ k : ℕ, 2 ≤ k → k ≤ 4 → ∃ C : ℝ,
      ∀ x : Support r, ‖iteratedFDeriv ℝ k f x‖ ≤ C),
    let rho : ℝ := (1 - t) / g ^ 2
    let lam : ℝ := -g * (1 - h) / 6
    let mu := Measure.map (Z i) P
    let Y (b : Finset (Fin n)) (x : Ω × ΩG) : Support r :=
      g • (∑ j : Fin n, maskedSummand Z b j x.1) + sigma • G x.2
    let H (b : Finset (Fin n)) (x : Ω × ΩG) : Support r :=
      Y b x - g • maskedSummand Z b i x.1
    maskAverage rho (fun b =>
      ∫ x, (let w := x.2
        (1 / 2 : ℝ) * (iteratedFDeriv ℝ 2 f (Y b x.1) ![w, w] -
          iteratedFDeriv ℝ 2 f (H b x.1) ![w, w]) +
        lam * (iteratedFDeriv ℝ 3 f (H b x.1) ![w, w, w] -
          iteratedFDeriv ℝ 3 f (Y b x.1) ![w, w, w])) ∂((P.prod Q).prod mu)) =
      ∫ s in (0 : ℝ)..1,
        maskAverage rho (fun b =>
          ∫ y, fourthContract f (H b y.1 + (s * g) • y.2.1) y.2.1 y.2.2
            0 (kernelB t s) ((1 - t) * (1 - h) / 6) ∂((P.prod Q).prod (mu.prod mu))) := by
  /- @proof-region region.target-node.session.cc450cccefcfd840 begin -/
  intro Ω ΩG _ _ P Q _ _ n r Z G hZ hIndep hZBound hG i hCenter t g sigma h ht hg hRho f hf hfBound
  intro rho lam mu Y H
  have hrho : rho ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.2.le) (sq_nonneg g), hRho⟩
  have hweight (b : Finset (Fin n)) : 0 ≤ maskWeight rho b := by
    unfold maskWeight
    apply Finset.prod_nonneg
    intro j hj
    split_ifs
    · exact hrho.1
    · exact sub_nonneg.mpr hrho.2
  have hmu : IsProbabilityMeasure mu := by
    constructor
    change Measure.map (Z i) P Set.univ = 1
    rw [Measure.map_apply (hZ i) MeasurableSet.univ]
    simp
  letI : IsProbabilityMeasure mu := hmu
  obtain ⟨C, hC⟩ := hZBound i
  let R := max C 0
  have hR : 0 ≤ R := le_max_right _ _
  have hz : ∀ᵐ z ∂mu, ‖z‖ ≤ R := by
    apply (ae_map_iff (hZ i).aemeasurable (measurableSet_le measurable_norm measurable_const)).2
    exact hC.mono fun x hx => hx.trans (le_max_left _ _)
  have hzm : (∫ z, z ∂mu) = 0 := by
    exact (integral_map (hZ i).aemeasurable
      (f := fun z : Support r => z) continuous_id.aestronglyMeasurable).trans hCenter
  have hHm (b : Finset (Fin n)) : Measurable (H b) := by
    unfold H Y
    have hm (j : Fin n) : Measurable (fun x : Ω × ΩG => maskedSummand Z b j x.1) := by
      by_cases hj : j ∈ b
      · simpa [maskedSummand, hj] using (hZ j).comp measurable_fst
      · simpa [maskedSummand, hj] using (measurable_const : Measurable (fun _ : Ω × ΩG => (0 : Support r)))
    fun_prop
  have hHe (b : Finset (Fin n)) (x : Ω × ΩG) :
      H b x = g • (∑ j ∈ Finset.univ.erase i, maskedSummand Z b j x.1) + sigma • G x.2 := by
    unfold H Y
    rw [← Finset.sum_erase_add Finset.univ (fun j => maskedSummand Z b j x.1) (Finset.mem_univ i), smul_add]
    abel
  have hYe (b : Finset (Fin n)) (x : Ω × ΩG) :
      Y b x = H b x + g • (if i ∈ b then Z i x.1 else 0) := by
    change Y b x = Y b x - g • maskedSummand Z b i x.1 + g • maskedSummand Z b i x.1
    abel
  have hrg : rho * g ^ 2 = 1 - t := by
    dsimp [rho]
    field_simp [ne_of_gt hg]
  let E := Support r
  let V := Ω × ΩG
  let B := Finset (Fin n)
  letI : MeasurableSpace B := ⊤
  let p : Measure V := P.prod Q
  let m : Measure B := ∑ b : B, ENNReal.ofReal (maskWeight rho b) • Measure.dirac b
  let jnt := m.prod p
  let HJ : B × V → E := fun x => H x.1 x.2
  let A : B × V → E × (Bool × E) := fun x => (HJ x, (decide (i ∈ x.1), Z i x.2.1))
  let θ := Measure.map HJ jnt
  let β : Measure Bool := ENNReal.ofReal rho • Measure.dirac true +
    ENNReal.ofReal (1-rho) • Measure.dirac false
  have hLaw : Measure.map A jnt = θ.prod (β.prod mu) := by
    have heq : HJ = fun x : B × V =>
      g • (∑ j ∈ Finset.univ.erase i, maskedSummand Z x.1 j x.2.1) + sigma • G x.2.2 :=
      funext fun x => hHe x.1 x.2
    dsimp only [A, θ]
    rw [heq]
    exact mask_deletion_law_10efdea3 P Q n r Z G hZ hIndep hG i g sigma rho hrho
  have hAB : Measurable (fun b : B => decide (i ∈ b)) := measurable_from_top
  have hD (k : ℕ) (hk : k ≤ 4) : Continuous (iteratedFDeriv ℝ k f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hk)
  have hEvalBound (k : ℕ) (hk₁ : 2 ≤ k) (hk₂ : k ≤ 4) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : E) (v : Fin k → E), (∀ l, ‖v l‖ ≤ R) →
        ‖iteratedFDeriv ℝ k f x v‖ ≤ K := by
    obtain ⟨D, hD'⟩ := hfBound k hk₁ hk₂
    refine ⟨max D 0 * (∏ _ : Fin k, R), mul_nonneg (le_max_right _ _) (Finset.prod_nonneg fun _ _ => hR), ?_⟩
    intro x v hv
    exact ((iteratedFDeriv ℝ k f x).le_opNorm v).trans
      (mul_le_mul ((hD' x).trans (le_max_left _ _))
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun l _ => hv l))
        (Finset.prod_nonneg fun _ _ => norm_nonneg _) (le_max_right _ _))
  have hHJ : Measurable HJ := by
    apply measurable_from_prod_countable_right
    exact hHm
  have hA : Measurable A :=
    hHJ.prodMk ((hAB.comp measurable_fst).prodMk ((hZ i).comp measurable_snd.fst))
  have hMaskInt {W : Type} [MeasurableSpace W] (ν : Measure W) [SFinite ν]
      (K : (B × V) × W → ℝ) (hKm : Measurable K)
      (hKi : ∀ b : B, Integrable (fun y : V × W => K ((b,y.1), y.2)) (p.prod ν)) :
      (∫ x, K x ∂jnt.prod ν) = maskAverage rho (fun b => ∫ y, K ((b,y.1), y.2) ∂p.prod ν) := by
    have hmk (b : B) : Measurable (Prod.mk b : V → B × V) := measurable_const.prodMk measurable_id
    have hmp (b : B) : ((Measure.dirac b).prod p).prod ν =
        Measure.map (Prod.map (Prod.mk b) id) (p.prod ν) := by
      rw [Measure.dirac_prod, ← Measure.map_prod_map p ν (hmk b) measurable_id, Measure.map_id]
    unfold jnt m maskAverage
    rw [← Measure.sum_fintype, Measure.prod_sum_left, Measure.prod_sum_left, Measure.sum_fintype]
    simp only [Measure.prod_smul_left, hmp]
    rw [integral_finset_sum_measure]
    · apply Finset.sum_congr rfl
      intro b _
      rw [integral_smul_measure, integral_map ((hmk b).prodMap measurable_id).aemeasurable
        hKm.aestronglyMeasurable, ENNReal.toReal_ofReal (hweight b), smul_eq_mul]
      rfl
    · intro b _
      apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
      exact (integrable_map_measure hKm.aestronglyMeasurable
        ((hmk b).prodMap measurable_id).aemeasurable).2 (hKi b)
  have hEvalCont (k : ℕ) (hk : k ≤ 4) : Continuous
      (fun xv : E × (Fin k → E) => iteratedFDeriv ℝ k f xv.1 xv.2) := by
    have hh : Continuous (fun xv : E × (Fin k → E) => iteratedFDeriv ℝ k f xv.1) :=
      (hD k hk).comp continuous_fst
    fun_prop
  let J : (E × E) × E → ℝ := fun u =>
    (1/2 : ℝ) * (iteratedFDeriv ℝ 2 f u.1.2 ![u.2,u.2] - iteratedFDeriv ℝ 2 f u.1.1 ![u.2,u.2]) +
      lam * (iteratedFDeriv ℝ 3 f u.1.1 ![u.2,u.2,u.2] - iteratedFDeriv ℝ 3 f u.1.2 ![u.2,u.2,u.2])
  have hEm (k : ℕ) (hk : k ≤ 4) {X : Type} [MeasurableSpace X]
      {x : X → E} {v : X → Fin k → E} (hx : Measurable x) (hv : Measurable v) :
      Measurable (fun a => iteratedFDeriv ℝ k f (x a) (v a)) :=
    (hEvalCont k hk).measurable.comp (hx.prodMk hv)
  have hJm : Measurable J := by
    have h2 (x : (E × E) × E → E) (hx : Measurable x) :=
      hEm 2 (by decide) hx (v := fun u => ![u.2,u.2]) (measurable_pi_iff.mpr (by intro l; fin_cases l <;> exact measurable_snd))
    have h3 (x : (E × E) × E → E) (hx : Measurable x) :=
      hEm 3 (by decide) hx (v := fun u => ![u.2,u.2,u.2]) (measurable_pi_iff.mpr (by intro l; fin_cases l <;> exact measurable_snd))
    exact (measurable_const.mul ((h2 _ measurable_fst.snd).sub (h2 _ measurable_fst.fst))).add
      (measurable_const.mul ((h3 _ measurable_fst.fst).sub (h3 _ measurable_fst.snd)))
  obtain ⟨K2, hK2, bK2⟩ := hEvalBound 2 (by decide) (by decide)
  obtain ⟨K3, hK3, bK3⟩ := hEvalBound 3 (by decide) (by decide)
  obtain ⟨K4, hK4, bK4⟩ := hEvalBound 4 (by decide) (by decide)
  have hJbound (x y w : E) (hw : ‖w‖ ≤ R) :
      ‖J ((x,y),w)‖ ≤ K2 + ‖lam‖ * (K3 + K3) := by
    have h2 (u : E) : ‖iteratedFDeriv ℝ 2 f u ![w,w]‖ ≤ K2 :=
      bK2 u _ (by intro l; fin_cases l <;> exact hw)
    have h3 (u : E) : ‖iteratedFDeriv ℝ 3 f u ![w,w,w]‖ ≤ K3 :=
      bK3 u _ (by intro l; fin_cases l <;> exact hw)
    dsimp only [J]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
    have hh2 := (norm_sub_le _ _).trans (add_le_add (h2 y) (h2 x))
    have hh3 := (norm_sub_le _ _).trans (add_le_add (h3 x) (h3 y))
    calc
      _ ≤ (1/2 : ℝ) * (K2 + K2) + ‖lam‖ * (K3 + K3) :=
        add_le_add (mul_le_mul_of_nonneg_left hh2 (by norm_num))
          (mul_le_mul_of_nonneg_left hh3 (norm_nonneg _))
      _ = _ := by ring
  let F : (E × (Bool × E)) × E → ℝ := fun u =>
    J ((u.1.1, u.1.1 + g • (if u.1.2.1 then u.1.2.2 else 0)), u.2)
  let I : E × (E × E) → ℝ := fun u => J ((u.1, u.1 + g • u.2.1), u.2.2)
  have hFm : Measurable F := by
    have hm : Measurable (fun u : (E × (Bool × E)) × E => if u.1.2.1 then u.1.2.2 else 0) := by
      apply Measurable.ite
      · exact measurable_fst.snd.fst (measurableSet_singleton true)
      · exact measurable_fst.snd.snd
      · exact measurable_const
    exact hJm.comp ((measurable_fst.fst.prodMk (measurable_fst.fst.add (measurable_const.smul hm))).prodMk measurable_snd)
  have hIm : Measurable I := by
    apply hJm.comp
    fun_prop
  have hYJ (b : B) : Measurable (Y b) := by
    rw [show Y b = fun x => H b x + g • (if i ∈ b then Z i x.1 else 0) from funext (hYe b)]
    by_cases hb : i ∈ b
    · simp only [if_pos hb]
      exact (hHm b).add (measurable_const.smul ((hZ i).comp measurable_fst))
    · simp only [if_neg hb]
      exact (hHm b).add measurable_const
  have hLeft :
      maskAverage rho (fun b => ∫ x : V × E, J ((H b x.1, Y b x.1), x.2) ∂p.prod mu) =
      ∫ u, F u ∂((θ.prod (β.prod mu)).prod mu) := by
    have hm : Measure.map (Prod.map A id) (jnt.prod mu) = (θ.prod (β.prod mu)).prod mu := by
      rw [← Measure.map_prod_map jnt mu hA measurable_id, Measure.map_id, hLaw]
    rw [← hm, integral_map (hA.prodMap measurable_id).aemeasurable hFm.aestronglyMeasurable]
    change _ = (∫ x, (F ∘ Prod.map A id) x ∂jnt.prod mu)
    rw [hMaskInt mu (F ∘ Prod.map A id) (hFm.comp (hA.prodMap measurable_id))]
    · apply Finset.sum_congr rfl
      intro b _
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [Function.comp_apply, Prod.map, A, F, HJ, id]
      rw [hYe]
      by_cases hb : i ∈ b <;> simp [hb]
    · intro b
      have hEq : (fun y : V × E => (F ∘ Prod.map A id) ((b,y.1), y.2)) =
          fun x => J ((H b x.1, Y b x.1), x.2) := by
        funext x
        dsimp only [Function.comp_apply, Prod.map, A, F, HJ, id]
        rw [hYe]
        by_cases hb : i ∈ b <;> simp [hb]
      rw [hEq]
      apply Integrable.of_bound (hJm.comp (((hHm b).comp measurable_fst).prodMk
        ((hYJ b).comp measurable_fst) |>.prodMk measurable_snd)).aestronglyMeasurable
        (K2 + ‖lam‖ * (K3 + K3))
      filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := p)).ae hz] with x hx
      exact hJbound _ _ _ hx
  letI : IsFiniteMeasure m := by
    constructor
    unfold m
    rw [Measure.finset_sum_apply, ENNReal.sum_lt_top]
    intro b _
    simpa [Measure.smul_apply]
  letI : IsFiniteMeasure jnt := by
    dsimp only [jnt]
    infer_instance
  letI : IsFiniteMeasure θ := Measure.isFiniteMeasure_map jnt HJ
  have hFiniteScale (a : ℝ) (e : Bool) : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac e) := by
    constructor
    simp [Measure.smul_apply]
  let β₁ : Measure Bool := ENNReal.ofReal rho • Measure.dirac true
  let β₀ : Measure Bool := ENNReal.ofReal (1-rho) • Measure.dirac false
  letI : IsFiniteMeasure β₁ := hFiniteScale rho true
  letI : IsFiniteMeasure β₀ := hFiniteScale (1-rho) false
  let π : Measure (E × (E × E)) := θ.prod (mu.prod mu)
  have hFint (ν : Measure (E × (Bool × E))) [IsFiniteMeasure ν] : Integrable F (ν.prod mu) := by
    apply Integrable.of_bound hFm.aestronglyMeasurable (K2 + ‖lam‖ * (K3 + K3))
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ν)).ae hz] with x hx
    exact hJbound _ _ _ hx
  have hBranch (e : Bool) : (∫ u, F u ∂((θ.prod ((Measure.dirac e).prod mu)).prod mu)) =
      ∫ u : (E × E) × E, F ((u.1.1, (e, u.1.2)), u.2) ∂((θ.prod mu).prod mu) := by
    have hm : Measurable (Prod.mk e : E → Bool × E) := measurable_const.prodMk measurable_id
    have hmap : (θ.prod ((Measure.dirac e).prod mu)).prod mu =
        Measure.map (Prod.map (Prod.map id (Prod.mk e)) id) ((θ.prod mu).prod mu) := by
      rw [← Measure.map_prod_map (θ.prod mu) mu (measurable_id.prodMap hm) measurable_id,
        ← Measure.map_prod_map θ mu measurable_id hm, Measure.map_id, Measure.map_id,
        Measure.dirac_prod]
    rw [hmap, integral_map ((measurable_id.prodMap hm).prodMap measurable_id).aemeasurable
      hFm.aestronglyMeasurable]
    rfl
  have hRetain : (∫ u, F u ∂((θ.prod (β.prod mu)).prod mu)) = rho * ∫ u, I u ∂π := by
    change (∫ u, F u ∂((θ.prod ((β₁ + β₀).prod mu)).prod mu)) = _
    rw [Measure.add_prod, Measure.prod_add, Measure.add_prod,
      integral_add_measure (hFint (θ.prod (β₁.prod mu))) (hFint (θ.prod (β₀.prod mu)))]
    simp only [β₁, β₀, Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
      ENNReal.toReal_ofReal hrho.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hrho.2), smul_eq_mul]
    rw [hBranch true, hBranch false]
    have hfalse (u : (E × E) × E) : F ((u.1.1, (false, u.1.2)), u.2) = 0 := by
      simp [F, J]
    have htrue (u : (E × E) × E) : F ((u.1.1, (true, u.1.2)), u.2) =
        I (MeasurableEquiv.prodAssoc u) := by
      rfl
    simp_rw [hfalse, htrue]
    rw [(measurePreserving_prodAssoc θ mu mu).integral_comp
      MeasurableEquiv.prodAssoc.measurableEmbedding I]
    have hzero : (∫ _ : (E × E) × E, (0 : ℝ) ∂((θ.prod mu).prod mu)) = 0 := by
      change integral ((θ.prod mu).prod mu) (0 : ((E × E) × E) → ℝ) = 0
      exact integral_zero _ _
    rw [hzero, mul_zero, add_zero]
  let X := E × (E × E)
  have hpair {U : Type} [MeasurableSpace U] (ν : Measure U) :
      ∀ᵐ u : U × (E × E) ∂ν.prod (mu.prod mu), ‖u.2.1‖ ≤ R ∧ ‖u.2.2‖ ≤ R := by
    have hpair' : ∀ᵐ q : E × E ∂mu.prod mu, ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R :=
      (Measure.quasiMeasurePreserving_fst.ae hz).and (Measure.quasiMeasurePreserving_snd.ae hz)
    exact Measure.quasiMeasurePreserving_snd.ae hpair'
  let L : X → ℝ := fun u => iteratedFDeriv ℝ 3 f u.1 ![u.2.2,u.2.2,u.2.1]
  have hLm : Measurable L := by
    apply hEm 3 (by decide) measurable_fst
    apply measurable_pi_iff.mpr
    intro l
    fin_cases l
    · exact measurable_snd.snd
    · exact measurable_snd.snd
    · exact measurable_snd.fst
  have hLbound (u : X) (hz' : ‖u.2.1‖ ≤ R) (hw' : ‖u.2.2‖ ≤ R) : ‖L u‖ ≤ K3 := by
    apply bK3
    intro l
    fin_cases l <;> assumption
  have hLi : Integrable L π := by
    apply Integrable.of_bound hLm.aestronglyMeasurable K3
    filter_upwards [hpair θ] with u hu
    exact hLbound u hu.1 hu.2
  have hLint : (∫ u, L u ∂π) = 0 := by
    rw [integral_prod L hLi]
    have hprim (x w : E) : (∫ z, L (x,(z,w)) ∂mu) = 0 := by
      let T : E →L[ℝ] ℝ := (iteratedFDeriv ℝ 3 f x).curryRight ![w,w]
      have he (z : E) : L (x,(z,w)) = T z := by
        dsimp only [T, L]
        rw [ContinuousMultilinearMap.curryRight_apply]
        congr 1
        funext l
        fin_cases l
        all_goals rfl
      simp_rw [he]
      have hi : Integrable (fun z : E => z) mu := Integrable.of_bound continuous_id.aestronglyMeasurable R hz
      rw [T.integral_comp_comm hi, hzm, map_zero]
    have hs (x : E) : (∫ q, L (x,q) ∂mu.prod mu) = 0 := by
      have hm : Measurable (fun q : E × E => L (x,q)) := hLm.comp (measurable_const.prodMk measurable_id)
      have hi : Integrable (fun q : E × E => L (x,q)) (mu.prod mu) := by
        apply Integrable.of_bound hm.aestronglyMeasurable K3
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae hz, Measure.quasiMeasurePreserving_snd.ae hz] with q hz' hw'
        exact hLbound (x,q) hz' hw'
      rw [integral_prod_symm _ hi]
      change (∫ w, (∫ z, L (x,(z,w)) ∂mu) ∂mu) = 0
      simp_rw [hprim]
      exact integral_zero _ _
    change (∫ x, (∫ q, L (x,q) ∂mu.prod mu) ∂θ) = 0
    simp_rw [hs]
    exact integral_zero _ _
  let A4 : ℝ × X → ℝ := fun v =>
    iteratedFDeriv ℝ 4 f (v.2.1 + (v.1*g) • v.2.2.1) ![v.2.2.2,v.2.2.2,v.2.2.1,v.2.2.1]
  let B4 : ℝ × X → ℝ := fun v =>
    iteratedFDeriv ℝ 4 f (v.2.1 + (v.1*g) • v.2.2.1) ![v.2.2.2,v.2.2.2,v.2.2.2,v.2.2.1]
  let c := (1-t)*(1-h)/6
  let K : ℝ × X → ℝ := fun v => kernelB t v.1 * A4 v + c * B4 v
  have hPoint : Continuous (fun v : ℝ × X => v.2.1 + (v.1*g) • v.2.2.1) :=
    continuous_snd.fst.add ((continuous_fst.mul continuous_const).smul continuous_snd.snd.fst)
  have hAc : Continuous A4 := by
    have hv : Continuous (fun v : ℝ × X => ![v.2.2.2,v.2.2.2,v.2.2.1,v.2.2.1]) := by
      apply continuous_pi
      intro l
      fin_cases l <;> first | exact continuous_snd.snd.fst | exact continuous_snd.snd.snd
    exact (hEvalCont 4 (by decide)).comp (hPoint.prodMk hv)
  have hBc : Continuous B4 := by
    have hv : Continuous (fun v : ℝ × X => ![v.2.2.2,v.2.2.2,v.2.2.2,v.2.2.1]) := by
      apply continuous_pi
      intro l
      fin_cases l <;> first | exact continuous_snd.snd.fst | exact continuous_snd.snd.snd
    exact (hEvalCont 4 (by decide)).comp (hPoint.prodMk hv)
  have hkC : Continuous (kernelB t) := by unfold kernelB; fun_prop
  have hKc : Continuous K := ((hkC.comp continuous_fst).mul hAc).add (continuous_const.mul hBc)
  have hKbound (s : ℝ) (u : X) (hz' : ‖u.2.1‖ ≤ R) (hw' : ‖u.2.2‖ ≤ R) :
      ‖K (s,u)‖ ≤ (‖kernelB t s‖ + ‖c‖) * K4 := by
    have ha : ‖A4 (s,u)‖ ≤ K4 := by apply bK4; intro l; fin_cases l <;> assumption
    have hb : ‖B4 (s,u)‖ ≤ K4 := by apply bK4; intro l; fin_cases l <;> assumption
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
  let v01 := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have hKall : Integrable (fun u : X × ℝ => K (u.2,u.1)) (π.prod v01) := by
    have hm : Measurable (fun u : X × ℝ => K (u.2,u.1)) :=
      hKc.measurable.comp (measurable_snd.prodMk measurable_fst)
    apply Integrable.of_bound hm.aestronglyMeasurable
      ((‖1-t‖ / 2 + ‖c‖) * K4)
    have hs : ∀ᵐ s ∂v01, s ∈ Set.Ioc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioc
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := v01)).ae (hpair θ),
      (Measure.quasiMeasurePreserving_snd (μ := π)).ae hs] with u hu hs'
    have hb : ‖kernelB t u.2‖ ≤ ‖1-t‖ / 2 := by
      rw [kernelB, norm_div, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr hs'.2), show ‖(2 : ℝ)‖ = 2 by norm_num]
      exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (1-t), hs'.1.le]) (by norm_num)
    exact (hKbound _ _ hu.1 hu.2).trans (mul_le_mul_of_nonneg_right (add_le_add hb le_rfl) hK4)
  have hPointwise (u : X) : rho * I u = (rho*g/2) * L u + ∫ s, K (s,u) ∂v01 := by
    have ha : Continuous (fun s : ℝ => (1-s) * A4 (s,u)) :=
      (continuous_const.sub continuous_id).mul (hAc.comp (continuous_id.prodMk continuous_const))
    have hb : Continuous (fun s : ℝ => B4 (s,u)) := hBc.comp (continuous_id.prodMk continuous_const)
    have hr : (∫ s, K (s,u) ∂v01) =
        ((1-t)/2) * (∫ s in (0:ℝ)..1, (1-s) * A4 (s,u)) +
        c * (∫ s in (0:ℝ)..1, B4 (s,u)) := by
      have hEq (s : ℝ) : K (s,u) = ((1-t)/2) * ((1-s) * A4 (s,u)) + c * B4 (s,u) := by
        dsimp only [K, kernelB]
        ring
      have hai : Integrable (fun s => (1-s) * A4 (s,u)) v01 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (ha.intervalIntegrable 0 1)
      have hbi : Integrable (fun s => B4 (s,u)) v01 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (hb.intervalIntegrable 0 1)
      simp_rw [hEq, intervalIntegral.integral_of_le zero_le_one]
      rw [integral_add (hai.const_mul _) (hbi.const_mul _), integral_const_mul, integral_const_mul]
    obtain ⟨ha', hb'⟩ := restoration_directional_integral_taylor_eebf1e1c r f hf u.1 u.2.1 u.2.2 g
    have hc : -rho * lam * g = c := by
      dsimp only [lam, c]
      calc
        _ = (rho * g^2) * (1-h)/6 := by ring
        _ = _ := by rw [hrg]
    rw [hr]
    dsimp only [I, J, L]
    rw [ha']
    rw [show (iteratedFDeriv ℝ 3 f u.1 ![u.2.2,u.2.2,u.2.2] -
      iteratedFDeriv ℝ 3 f (u.1 + g • u.2.1) ![u.2.2,u.2.2,u.2.2]) =
      - (g * (∫ s in (0:ℝ)..1, B4 (s,u))) by rw [← neg_sub, hb']]
    change rho * ((1/2) * (g * L u + g^2 * (∫ s in (0:ℝ)..1, (1-s) * A4 (s,u))) +
      lam * -(g * (∫ s in (0:ℝ)..1, B4 (s,u)))) = _
    rw [← hrg, ← hc]
    ring
  have hTaylorInt : rho * (∫ u, I u ∂π) = ∫ s, (∫ u, K (s,u) ∂π) ∂v01 := by
    rw [← integral_const_mul]
    simp_rw [hPointwise]
    have hki : Integrable (fun u : X => ∫ s, K (s,u) ∂v01) π := hKall.integral_prod_left
    rw [integral_add (hLi.const_mul _) hki, integral_const_mul, hLint, mul_zero, zero_add]
    exact integral_integral_swap hKall
  have hRight (s : ℝ) : (∫ u, K (s,u) ∂π) =
      maskAverage rho (fun b => ∫ y : V × (E × E),
        fourthContract f (H b y.1 + (s*g) • y.2.1) y.2.1 y.2.2 0 (kernelB t s) c ∂p.prod (mu.prod mu)) := by
    have hm : Measurable (fun u : X => K (s,u)) := hKc.measurable.comp (measurable_const.prodMk measurable_id)
    have hmap : π = Measure.map (Prod.map HJ id) (jnt.prod (mu.prod mu)) := by
      rw [← Measure.map_prod_map jnt (mu.prod mu) hHJ measurable_id, Measure.map_id]
    rw [hmap, integral_map (hHJ.prodMap measurable_id).aemeasurable hm.aestronglyMeasurable]
    let k' : (B × V) × (E × E) → ℝ := fun y => K (s, Prod.map HJ id y)
    change (∫ y, k' y ∂jnt.prod (mu.prod mu)) = _
    rw [hMaskInt (mu.prod mu) k' (hm.comp (hHJ.prodMap measurable_id))]
    · apply Finset.sum_congr rfl
      intro b _
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      simp [k', K, A4, B4, HJ, fourthContract]
    · intro b
      have hmk : Measurable (fun y : V × (E × E) => (H b y.1, y.2)) :=
        ((hHm b).comp measurable_fst).prodMk measurable_snd
      have hkm : Measurable (fun y : V × (E × E) => k' ((b,y.1),y.2)) := hm.comp hmk
      apply Integrable.of_bound hkm.aestronglyMeasurable ((‖kernelB t s‖ + ‖c‖) * K4)
      have hh : ∀ᵐ y : V × (E × E) ∂p.prod (mu.prod mu), ‖y.2.1‖ ≤ R ∧ ‖y.2.2‖ ≤ R := by
        have hh' : ∀ᵐ y : E × E ∂mu.prod mu, ‖y.1‖ ≤ R ∧ ‖y.2‖ ≤ R :=
          (Measure.quasiMeasurePreserving_fst.ae hz).and (Measure.quasiMeasurePreserving_snd.ae hz)
        exact (Measure.quasiMeasurePreserving_snd (μ := p)).ae hh'
      filter_upwards [hh] with y hy
      exact hKbound s (H b y.1, y.2) hy.1 hy.2
  change (maskAverage rho (fun b => ∫ x : V × E, J ((H b x.1, Y b x.1), x.2) ∂p.prod mu)) = _
  rw [hLeft, hRetain, hTaylorInt, intervalIntegral.integral_of_le zero_le_one]
  apply integral_congr_ae
  filter_upwards with s
  exact hRight s
  /- @proof-region region.target-node.session.cc450cccefcfd840 end -/

end

end Statlib.Imported

