import Lean
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Vocabulary
import ProverJobs.job_paper_6301158a2c3c46ba91347a7aea3da575.Base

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
theorem mask_deletion_law_10efdea3 : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n r : ℕ) (Z : Fin n → Ω → Support r) (G : ΩG → Support r)
    (hZ : ∀ j : Fin n, Measurable (Z j)) (hIndep : iIndepFun Z P)
    (hG : Measurable G) (i : Fin n) (alpha sigma rho : ℝ)
    (hRho : rho ∈ Set.Icc (0 : ℝ) 1),
    letI : MeasurableSpace (Finset (Fin n)) := ⊤
    let maskLaw : Measure (Finset (Fin n)) :=
      ∑ b : Finset (Fin n), ENNReal.ofReal (maskWeight rho b) • Measure.dirac b
    let joint := maskLaw.prod (P.prod Q)
    let H : Finset (Fin n) × (Ω × ΩG) → Support r := fun x =>
      alpha • (∑ j ∈ Finset.univ.erase i, maskedSummand Z x.1 j x.2.1) +
        sigma • G x.2.2
    let theta := Measure.map H joint
    let bernoulli : Measure Bool :=
      ENNReal.ofReal rho • Measure.dirac true +
        ENNReal.ofReal (1 - rho) • Measure.dirac false
    Measure.map (fun x : Finset (Fin n) × (Ω × ΩG) =>
      (H x, (decide (i ∈ x.1), Z i x.2.1))) joint =
      theta.prod (bernoulli.prod (Measure.map (Z i) P)) := by
  /- @proof-region region.target-node.session.05f9ffbb203a0a97 begin -/
  classical
  intro Ω ΩG mΩ mΩG P Q pP pQ n r Z G hZ hIndep hG i alpha sigma rho hRho
  intro maskLaw joint H theta bernoulli
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  letI : MeasurableSingletonClass (Finset (Fin n)) := by
    change @MeasurableSingletonClass _ ⊤
    infer_instance
  let S := Finset.univ.erase i
  let A : Finset (Fin n) → Ω → Support r := fun b w =>
    alpha • (∑ j ∈ S, maskedSummand Z b j w)
  have hA : ∀ b, Measurable (A b) := by
    intro b
    have hm : ∀ j ∈ S, Measurable (maskedSummand Z b j) := by
      intro j hj
      change Measurable (fun w => if j ∈ b then Z j w else 0)
      by_cases hb : j ∈ b
      · simpa only [if_pos hb] using hZ j
      · simp only [if_neg hb]
        exact measurable_const
    exact (Finset.measurable_sum S hm).const_smul alpha
  have hHb (b : Finset (Fin n)) :
      Measurable (fun y : Ω × ΩG => H (b, y)) := by
    change Measurable (fun y : Ω × ΩG => A b y.1 + sigma • G y.2)
    exact ((hA b).comp measurable_fst).add ((hG.comp measurable_snd).const_smul sigma)
  have hH : Measurable H := by
    exact measurable_from_prod_countable_right hHb
  have hbit : Measurable (fun b : Finset (Fin n) => decide (i ∈ b)) :=
    measurable_of_countable _
  let F : Finset (Fin n) × (Ω × ΩG) → Support r × (Bool × Support r) :=
    fun x => (H x, (decide (i ∈ x.1), Z i x.2.1))
  have hF : Measurable F :=
    hH.prodMk ((hbit.comp measurable_fst).prodMk
      ((hZ i).comp (measurable_fst.comp measurable_snd)))
  have hAZ (b : Finset (Fin n)) : IndepFun (A b) (Z i) P := by
    let T : Finset (Fin n) := {i}
    have hd : Disjoint S T := by simp [S, T]
    have hh := iIndepFun.indepFun_finset S T hd hIndep hZ
    let L : (S → Support r) → Support r := fun v =>
      alpha • (∑ j ∈ S.attach, if (j : Fin n) ∈ b then v j else 0)
    let ii : T := ⟨i, by simp [T]⟩
    have hL : Measurable L := by
      have hm : ∀ j ∈ S.attach, Measurable (fun v : S → Support r =>
          if (j : Fin n) ∈ b then v j else 0) := by
        intro j hj
        split_ifs
        · fun_prop
        · exact measurable_const
      exact (Finset.measurable_sum S.attach hm).const_smul alpha
    have hE : Measurable (fun v : T → Support r => v ii) := by fun_prop
    have hh' := hh.comp hL hE
    have heq : L ∘ (fun w (j : S) => Z j w) = A b := by
      funext w
      change alpha • (∑ j ∈ S.attach, maskedSummand Z b j w) =
        alpha • (∑ j ∈ S, maskedSummand Z b j w)
      exact congrArg (alpha • ·) (Finset.sum_attach S (fun j => maskedSummand Z b j w))
    rw [heq] at hh'
    exact hh'
  let R := P.prod Q
  let μ := Measure.map (Z i) P
  let K : Finset (Fin n) → Measure (Support r) := fun b =>
    Measure.map (fun y : Ω × ΩG => H (b, y)) R
  have hRect (b : Finset (Fin n)) (s u : Set (Support r))
      (hs : MeasurableSet s) (hu : MeasurableSet u) :
      R ((fun y : Ω × ΩG => (H (b, y), Z i y.1)) ⁻¹' (s ×ˢ u)) =
        K b s * μ u := by
    let B : Set (Ω × ΩG) := (fun y => H (b, y)) ⁻¹' s
    let D : Set (Ω × ΩG) := (fun y => (H (b, y), Z i y.1)) ⁻¹' (s ×ˢ u)
    have hB : MeasurableSet B := hs.preimage (hHb b)
    have hD : MeasurableSet D := (hs.prod hu).preimage
      ((hHb b).prodMk ((hZ i).comp measurable_fst))
    have hslice (g : ΩG) :
        P ((fun w => (w, g)) ⁻¹' D) = P ((fun w => (w, g)) ⁻¹' B) * μ u := by
      let C : Set (Support r) := (fun z => z + sigma • G g) ⁻¹' s
      have hC : MeasurableSet C := hs.preimage (by fun_prop)
      have he := (indepFun_iff_measure_inter_preimage_eq_mul.mp (hAZ b)) C u hC hu
      rw [← Measure.map_apply (hZ i) hu] at he
      exact he
    change R D = K b s * μ u
    rw [show K b s = R B from Measure.map_apply (hHb b) hs]
    change (P.prod Q) D = (P.prod Q) B * μ u
    rw [Measure.prod_apply_symm hD, Measure.prod_apply_symm hB]
    simp only [hslice]
    exact lintegral_mul_const' _ _ (by
      change Measure.map (Z i) P u ≠ ⊤
      exact measure_ne_top _ _)
  have hMix {E : Type} [MeasurableSpace E]
      (f : Finset (Fin n) × (Ω × ΩG) → E) (hf : Measurable f) (s : Set E) :
      Measure.map f joint s = ∑ b : Finset (Fin n),
        ENNReal.ofReal (maskWeight rho b) * Measure.map (fun y : Ω × ΩG => f (b, y)) R s := by
    have hj : joint = Measure.sum (fun b : Finset (Fin n) =>
        ENNReal.ofReal (maskWeight rho b) • Measure.map (Prod.mk b) R) := by
      change maskLaw.prod R = _
      simp only [maskLaw, ← Measure.sum_fintype, Measure.prod_sum_left,
        Measure.prod_smul_left, Measure.dirac_prod]
    rw [hj, Measure.map_sum hf.aemeasurable, Measure.sum_fintype, Measure.finset_sum_apply]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Measure.map_smul, Measure.map_map hf (by fun_prop)]
    rfl
  have hiS : i ∉ S := by simp [S]
  have hmem (b : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) :
      j ∈ insert i b ↔ j ∈ b := by
    have hne := (Finset.mem_erase.mp hj).1
    simp [Finset.mem_insert, hne]
  have hK (b : Finset (Fin n)) : K (insert i b) = K b := by
    have he : (fun y : Ω × ΩG => H (insert i b, y)) = fun y => H (b, y) := by
      funext y
      change A (insert i b) y.1 + sigma • G y.2 = A b y.1 + sigma • G y.2
      have ha : A (insert i b) y.1 = A b y.1 := by
        unfold A
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        simp only [maskedSummand, hmem b j hj]
      rw [ha]
    unfold K
    rw [he]
  let w : Finset (Fin n) → ENNReal := fun b => ENNReal.ofReal (maskWeight rho b)
  let W : Finset (Fin n) → ENNReal := fun b =>
    ENNReal.ofReal (∏ j ∈ S, if j ∈ b then rho else 1 - rho)
  let p : ENNReal := ENNReal.ofReal rho
  let q : ENNReal := ENNReal.ofReal (1 - rho)
  have hq0 : 0 ≤ 1 - rho := sub_nonneg.mpr hRho.2
  have hpq : p + q = 1 := by
    dsimp [p, q]
    rw [← ENNReal.ofReal_add hRho.1 hq0]
    simp
  have hW (b : Finset (Fin n)) : w b = (if i ∈ b then p else q) * W b := by
    have he := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun j => if j ∈ b then rho else 1 - rho) (Finset.mem_univ i)
    change (if i ∈ b then rho else 1 - rho) *
      (∏ j ∈ S, if j ∈ b then rho else 1 - rho) = maskWeight rho b at he
    have hn : 0 ≤ (if i ∈ b then rho else 1 - rho) := by
      split_ifs
      · exact hRho.1
      · exact hq0
    dsimp [w, W]
    rw [← he, ENNReal.ofReal_mul hn]
    split_ifs <;> rfl
  have hW' (b : Finset (Fin n)) : W (insert i b) = W b := by
    unfold W
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp only [hmem b j hj]
  have hsplit (f : Finset (Fin n) → ENNReal) : (∑ b, f b) =
      (∑ b ∈ S.powerset, f b) + ∑ b ∈ S.powerset, f (insert i b) := by
    calc
      (∑ b, f b) = ∑ b ∈ (insert i S).powerset, f b := by
        have he : insert i S = Finset.univ := Finset.insert_erase (Finset.mem_univ i)
        rw [he, Finset.powerset_univ]
      _ = _ := Finset.sum_powerset_insert hiS f
  have hMask (a : Finset (Fin n) → ENNReal) (ha : ∀ b, a (insert i b) = a b)
      (d : Bool → ENNReal) :
      (∑ b, w b * (a b * d (decide (i ∈ b)))) =
        (∑ b, w b * a b) * (p * d true + q * d false) := by
    rw [hsplit (fun b => w b * (a b * d (decide (i ∈ b)))),
      hsplit (fun b => w b * a b)]
    simp only [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : i ∉ b := fun hi => hiS (Finset.mem_powerset.mp hb hi)
    have hi' : i ∈ insert i b := by simp
    simp only [hW, hW', ha, hb', hi', if_false, if_true, decide_false, decide_true]
    have hm : q * W b * a b + p * W b * a b = W b * a b := by
      calc
        _ = (p + q) * (W b * a b) := by ring
        _ = _ := by rw [hpq, one_mul]
    rw [hm]
    ring
  have hBern (t : Set (Bool × Support r)) (ht : MeasurableSet t) :
      (bernoulli.prod μ) t = p * μ (Prod.mk true ⁻¹' t) + q * μ (Prod.mk false ⁻¹' t) := by
    change ((p • Measure.dirac true + q • Measure.dirac false).prod μ) t = _
    rw [Measure.add_prod, Measure.add_apply]
    simp only [Measure.prod_smul_left, Measure.dirac_prod, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (by fun_prop) ht, Measure.map_apply (by fun_prop) ht]
  haveI : IsFiniteMeasure maskLaw := by
    constructor
    dsimp [maskLaw]
    rw [Measure.finset_sum_apply]
    apply ENNReal.sum_lt_top.mpr
    intro b hb
    rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ b), mul_one]
    simp
  haveI : IsFiniteMeasure joint := by
    dsimp [joint]
    infer_instance
  change Measure.map F joint = theta.prod (bernoulli.prod μ)
  apply Measure.ext_prod
  intro s t hs ht
  rw [Measure.prod_prod, hBern t ht]
  change Measure.map F joint (s ×ˢ t) = Measure.map H joint s * _
  rw [hMix F hF, hMix H hH]
  calc
    _ = ∑ b, w b * (K b s * μ (Prod.mk (decide (i ∈ b)) ⁻¹' t)) := by
      apply Finset.sum_congr rfl
      intro b hb
      congr 1
      have hm : Measurable (fun y : Ω × ΩG => F (b, y)) := hF.comp (by fun_prop)
      rw [Measure.map_apply hm (hs.prod ht)]
      exact hRect b s (Prod.mk (decide (i ∈ b)) ⁻¹' t) hs (ht.preimage (by fun_prop))
    _ = _ := hMask (fun b => K b s) (fun b => congrArg (fun M : Measure (Support r) => M s) (hK b))
      (fun e => μ (Prod.mk e ⁻¹' t))
  /- @proof-region region.target-node.session.05f9ffbb203a0a97 end -/

end

end Statlib.Imported

