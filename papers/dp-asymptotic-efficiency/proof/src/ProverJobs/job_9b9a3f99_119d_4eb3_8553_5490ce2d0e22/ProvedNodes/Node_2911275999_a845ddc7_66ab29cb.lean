import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base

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
theorem additive_sample_mean_quadratic_risk_a845ddc7 : ∀ {X : Type*} [MeasurableSpace X] {n m : ℕ} (hn : 0 < n)
    (mu : Measure X) [IsProbabilityMeasure mu]
    (f : X → Vec m) (hf : Measurable f)
    (hfMoment : (∫⁻ x : X, ENNReal.ofReal (‖f x‖ ^ (2 : ℕ)) ∂mu) < ⊤)
    (nu : Measure (Vec m)) [IsProbabilityMeasure nu]
    (hnuMoment : (∫⁻ z : Vec m, ENNReal.ofReal (‖z‖ ^ (2 : ℕ)) ∂nu) < ⊤)
    (hnuMean : (∫ z : Vec m, z ∂nu) = (0 : Vec m))
    (b t : Vec m) (c : ℝ)
    (W : Matrix (Fin m) (Fin m) ℝ) (hW : W.PosDef)
    (K : Kernel (Fin n → X) (Vec m))
    (hK : ∀ x : Fin n → X, K x =
      Measure.map (fun z : Vec m => b + (n : ℝ)⁻¹ • (∑ i : Fin n, f (x i)) + c • z) nu),
    let e : Vec m := ∫ x : X, f x ∂mu
    let Q : Vec m → ℝ := fun u => ∑ i : Fin m, u i * (∑ j : Fin m, W i j * u j)
    (∫⁻ x : Fin n → X, ∫⁻ y : Vec m, Efficiency41.loss W y t ∂(K x)
      ∂(Measure.pi (fun _ : Fin n => mu))) ≤
      ENNReal.ofReal (Q (b + e - t) + (n : ℝ)⁻¹ * (∫ x : X, Q (f x) ∂mu) +
        c ^ (2 : ℕ) * (∫ z : Vec m, Q z ∂nu)) := by
  /- @proof-region region.target-node.session.cfa70eb2d4ae08e4 begin -/
  intro X _ n m hn mu _ f hf hfMoment nu _ hnuMoment hnuMean b t c W hW K hK e Q
  let P : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => mu)
  have hQnonneg (u : Vec m) : 0 ≤ Q u := by
    simpa [Q, dotProduct, Matrix.mulVec] using
      hW.posSemidef.dotProduct_mulVec_nonneg (fun i => u i)
  have hcoord (i : Fin m) : Continuous (fun u : Vec m => u i) := by
    fun_prop
  have hQ : Continuous Q := by
    dsimp [Q]
    fun_prop
  have hfLp : MemLp f 2 mu := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
    exact ⟨(hf.norm.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun a => sq_nonneg ‖f a‖)).2 hfMoment⟩
  have hzLp : MemLp (fun z : Vec m => z) 2 nu := by
    apply (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
    exact ⟨(continuous_id.norm.pow 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun z : Vec m => sq_nonneg ‖z‖)).2 hnuMoment⟩
  let S : (Fin n → X) × Vec m → Vec m := fun p =>
    b + (n : ℝ)⁻¹ • (∑ i : Fin n, f (p.1 i)) + c • p.2 - t
  have hS : Measurable S := by
    dsimp [S]
    fun_prop
  have hLoss (y : Vec m) : Efficiency41.loss W y t = ENNReal.ofReal (Q (y - t)) := rfl
  have hLossM : Measurable (fun y => Efficiency41.loss W y t) := by
    simp only [hLoss]
    exact (hQ.measurable.comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have hLHS : (∫⁻ x : Fin n → X, ∫⁻ y : Vec m, Efficiency41.loss W y t ∂(K x) ∂P) =
      ∫⁻ p, ENNReal.ofReal (Q (S p)) ∂(P.prod nu) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (Q (S p)))
      ((hQ.measurable.comp hS).ennreal_ofReal.aemeasurable)]
    apply lintegral_congr
    intro x
    rw [hK x, lintegral_map hLossM]
    · simp only [hLoss, S]
    · fun_prop
  change (∫⁻ x : Fin n → X, ∫⁻ y : Vec m, Efficiency41.loss W y t ∂(K x) ∂P) ≤ _
  rw [hLHS]
  let R := P.prod nu
  haveI : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  haveI : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  have fstMP : MeasurePreserving Prod.fst R P := measurePreserving_fst
  have sndMP : MeasurePreserving Prod.snd R nu := measurePreserving_snd
  have evMP (i : Fin n) : MeasurePreserving (fun x : Fin n → X => x i) P mu :=
    measurePreserving_eval (fun _ : Fin n => mu) i
  let g : X → Vec m := fun x => f x - e
  have hg : Measurable g := hf.sub measurable_const
  have hgLp : MemLp g 2 mu := hfLp.sub (memLp_const e)
  have hgmean : (∫ x, g x ∂mu) = 0 := by
    change (∫ x, f x - e ∂mu) = 0
    rw [integral_sub (hfLp.integrable (by norm_num)) ((memLp_const e).integrable (q := 2) (by norm_num))]
    simp [e]
  let L (i : Fin m) : Vec m →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin m => ℝ) i
  have hfC (i : Fin m) : MemLp (fun x => f x i) 2 mu := (L i).comp_memLp' hfLp
  have hgC (i : Fin m) : MemLp (fun x => g x i) 2 mu := (L i).comp_memLp' hgLp
  have hzC (i : Fin m) : MemLp (fun z : Vec m => z i) 2 nu := (L i).comp_memLp' hzLp
  have hfmean (i : Fin m) : (∫ x, f x i ∂mu) = e i :=
    (eval_integral_piLp (fun j => (hfC j).integrable (by norm_num)) i).symm
  have hgmeanC (i : Fin m) : (∫ x, g x i ∂mu) = 0 := by
    rw [← eval_integral_piLp (fun j => (hgC j).integrable (by norm_num)), hgmean]
    rfl
  have hzmeanC (i : Fin m) : (∫ z : Vec m, z i ∂nu) = 0 := by
    rw [← eval_integral_piLp (fun j => (hzC j).integrable (by norm_num)), hnuMean]
    rfl
  let U (i : Fin n) (x : Fin n → X) (j : Fin m) : ℝ := g (x i) j
  have hUM (i : Fin n) (j : Fin m) : Measurable (fun x => U i x j) :=
    (hcoord j).measurable.comp (hg.comp (evMP i).measurable)
  have hULp (i : Fin n) (j : Fin m) : MemLp (fun x => U i x j) 2 P :=
    (hgC j).comp_measurePreserving (evMP i)
  have hUmean (i : Fin n) (j : Fin m) : (∫ x, U i x j ∂P) = 0 := by
    calc
      _ = ∫ x, g x j ∂mu := by
        have hm := integral_map (μ := P) (evMP i).measurable.aemeasurable
          (f := fun x => g x j) ((hcoord j).measurable.comp hg).aestronglyMeasurable
        rw [(evMP i).map_eq] at hm
        exact hm.symm
      _ = 0 := hgmeanC j
  have hUU (i k : Fin n) (j l : Fin m) :
      (∫ x, U i x j * U k x l ∂P) = if i = k then ∫ x, g x j * g x l ∂mu else 0 := by
    split_ifs with hik
    · subst k
      have hm := integral_map (μ := P) (evMP i).measurable.aemeasurable
        (f := fun x => g x j * g x l)
        (((hcoord j).measurable.comp hg).mul ((hcoord l).measurable.comp hg)).aestronglyMeasurable
      rw [(evMP i).map_eq] at hm
      exact hm.symm
    · have hind : iIndepFun (fun (i : Fin n) (x : Fin n → X) => x i) P :=
        iIndepFun_pi (X := fun _ : Fin n => @id X) (fun _ => measurable_id.aemeasurable)
      have h := ((hind.indepFun hik).comp ((hcoord j).measurable.comp hg)
        ((hcoord l).measurable.comp hg)).integral_mul_eq_mul_integral
        (hUM i j).aestronglyMeasurable (hUM k l).aestronglyMeasurable
      change (∫ x, U i x j * U k x l ∂P) =
        (∫ x, U i x j ∂P) * (∫ x, U k x l ∂P) at h
      rw [h, hUmean, zero_mul]
  have hfst (F : (Fin n → X) → ℝ) (hF : Measurable F) :
      (∫ p : (Fin n → X) × Vec m, F p.1 ∂ R) = ∫ x, F x ∂P := by
    have hm := integral_map (μ := R) fstMP.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
    rw [fstMP.map_eq] at hm
    exact hm.symm
  have hsnd (F : Vec m → ℝ) (hF : Measurable F) :
      (∫ p : (Fin n → X) × Vec m, F p.2 ∂ R) = ∫ z, F z ∂nu := by
    have hm := integral_map (μ := R) sndMP.measurable.aemeasurable (f := F) hF.aestronglyMeasurable
    rw [sndMP.map_eq] at hm
    exact hm.symm
  let A (p : (Fin n → X) × Vec m) (j : Fin m) : ℝ := ∑ i : Fin n, U i p.1 j
  let Z (p : (Fin n → X) × Vec m) (j : Fin m) : ℝ := p.2 j
  let D := b + e - t
  let a : ℝ := (n : ℝ)⁻¹
  have hALp (j : Fin m) : MemLp (fun p => A p j) 2 R := by
    dsimp [A]
    have aux (s : Finset (Fin n)) : MemLp (fun p => ∑ i ∈ s, U i p.1 j) 2 R := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (memLp_const (μ := R) (p := 2) (0 : ℝ))
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hULp i j).comp_measurePreserving fstMP).add ih
    exact aux Finset.univ
  have hZLp (j : Fin m) : MemLp (fun p => Z p j) 2 R :=
    (hzC j).comp_measurePreserving sndMP
  have hAmean (j : Fin m) : (∫ p, A p j ∂ R) = 0 := by
    dsimp [A]
    rw [integral_finset_sum Finset.univ (μ := R) (f := fun i p => U i p.1 j)
      (fun i _ => ((hULp i j).comp_measurePreserving fstMP).integrable (by norm_num))]
    have h (i : Fin n) : (∫ p : (Fin n → X) × Vec m, U i p.1 j ∂ R) = 0 :=
      (hfst _ (hUM i j)).trans (hUmean i j)
    simp [h]
  have hZmean (j : Fin m) : (∫ p, Z p j ∂ R) = 0 :=
    (hsnd _ (hcoord j).measurable).trans (hzmeanC j)
  have hAZ (j l : Fin m) : (∫ p, A p j * Z p l ∂ R) = 0 := by
    change (∫ p : (Fin n → X) × Vec m, (∑ i : Fin n, U i p.1 j) * p.2 l ∂P.prod nu) = 0
    rw [integral_prod_mul (fun x => ∑ i : Fin n, U i x j) (fun z : Vec m => z l),
      hzmeanC, mul_zero]
  have hZZ (j l : Fin m) : (∫ p, Z p j * Z p l ∂ R) = ∫ z : Vec m, z j * z l ∂nu :=
    hsnd _ ((hcoord j).measurable.mul (hcoord l).measurable)
  have hAA (j l : Fin m) : (∫ p, A p j * A p l ∂ R) = (n : ℝ) * ∫ x, g x j * g x l ∂mu := by
    classical
    have hlp (i : Fin n) (k : Fin m) : MemLp (fun p => U i p.1 k) 2 R :=
      (hULp i k).comp_measurePreserving fstMP
    change (∫ p : (Fin n → X) × Vec m, (∑ i : Fin n, U i p.1 j) * (∑ k : Fin n, U k p.1 l) ∂ R) = _
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    have hi (i k : Fin n) : Integrable (fun p => U i p.1 j * U k p.1 l) R :=
      (hlp i j).integrable_mul (hlp k l)
    rw [integral_finset_sum Finset.univ (μ := R) (f := fun i p => ∑ k : Fin n, U i p.1 j * U k p.1 l)
      (fun i _ => integrable_finset_sum _ (fun k _ => hi i k))]
    have hinner (i : Fin n) :
        (∫ p : (Fin n → X) × Vec m, ∑ k : Fin n, U i p.1 j * U k p.1 l ∂ R) = ∫ x, g x j * g x l ∂mu := by
      rw [integral_finset_sum Finset.univ (μ := R) (f := fun k p => U i p.1 j * U k p.1 l)
        (fun k _ => hi i k)]
      have h (k : Fin n) : (∫ p : (Fin n → X) × Vec m, U i p.1 j * U k p.1 l ∂ R) =
          if i = k then ∫ x, g x j * g x l ∂mu else 0 :=
        (hfst _ ((hUM i j).mul (hUM k l))).trans (hUU i k j l)
      simp [h]
    simp [hinner, nsmul_eq_mul]
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have ha : a * (n : ℝ) = 1 := inv_mul_cancel₀ hnR
  have hsumcoord (x : Fin n → X) (j : Fin m) :
      (∑ i : Fin n, f (x i)) j = ∑ i : Fin n, f (x i) j :=
    map_sum (L j) _ _
  have hSco (p : (Fin n → X) × Vec m) (j : Fin m) :
      S p j = D j + a * A p j + c * Z p j := by
    change b j + a * (∑ i : Fin n, f (p.1 i)) j + c * p.2 j - t j = _
    rw [hsumcoord]
    change _ = b j + e j - t j + a * (∑ i : Fin n, (f (p.1 i) j - e j)) + c * p.2 j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, ha, one_mul]
    ring
  have hSlp (j : Fin m) : MemLp (fun p => S p j) 2 R := by
    simp only [hSco]
    exact ((memLp_const (D j)).add ((hALp j).const_smul a)).add ((hZLp j).const_smul c)
  have hfac : a ^ 2 * (n : ℝ) = a := by
    calc
      a ^ 2 * (n : ℝ) = a * (a * (n : ℝ)) := by ring
      _ = a := by rw [ha, mul_one]
  have quadForm (u : Vec m) : Q u = ∑ j : Fin m, ∑ l : Fin m, W j l * (u j * u l) := by
    dsimp [Q]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hQSint : Integrable (fun p => Q (S p)) R := by
    simp only [quadForm]
    exact integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ =>
      ((hSlp j).integrable_mul (hSlp l)).const_mul (W j l)
  change (∫⁻ p, ENNReal.ofReal (Q (S p)) ∂ R) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hQSint
    (Filter.Eventually.of_forall fun p => hQnonneg (S p))]
  apply ENNReal.ofReal_le_ofReal
  let J (F G : ((Fin n → X) × Vec m) → ℝ) : ℝ := ∫ p, F p * G p ∂ R
  have JaddL {F G H : ((Fin n → X) × Vec m) → ℝ}
      (hF : MemLp F 2 R) (hG : MemLp G 2 R) (hH : MemLp H 2 R) :
      J (F + G) H = J F H + J G H := by
    change (∫ p, (F p + G p) * H p ∂ R) = _
    simp only [add_mul]
    exact integral_add (hF.integrable_mul hH) (hG.integrable_mul hH)
  have JaddR {F G H : ((Fin n → X) × Vec m) → ℝ}
      (hF : MemLp F 2 R) (hG : MemLp G 2 R) (hH : MemLp H 2 R) :
      J F (G + H) = J F G + J F H := by
    change (∫ p, F p * (G p + H p) ∂ R) = _
    simp only [mul_add]
    exact integral_add (hF.integrable_mul hG) (hF.integrable_mul hH)
  have Jscale (r s : ℝ) (F G : ((Fin n → X) × Vec m) → ℝ) :
      J (fun p => r * F p) (fun p => s * G p) = (r * s) * J F G := by
    calc
      _ = ∫ p, (r * s) * (F p * G p) ∂ R := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun p => by dsimp [J]; ring
      _ = _ := integral_const_mul _ _
  let B (j : Fin m) (p : (Fin n → X) × Vec m) : ℝ := a * A p j
  let C (j : Fin m) (p : (Fin n → X) × Vec m) : ℝ := c * Z p j
  let T (j : Fin m) (_ : (Fin n → X) × Vec m) : ℝ := D j
  have hB (j : Fin m) : MemLp (B j) 2 R := (hALp j).const_smul a
  have hC (j : Fin m) : MemLp (C j) 2 R := (hZLp j).const_smul c
  have hT (j : Fin m) : MemLp (T j) 2 R := memLp_const (D j)
  have hBmean (j : Fin m) : (∫ p, B j p ∂ R) = 0 := by
    dsimp [B]
    rw [integral_const_mul, hAmean, mul_zero]
  have hCmean (j : Fin m) : (∫ p, C j p ∂ R) = 0 := by
    dsimp [C]
    rw [integral_const_mul, hZmean, mul_zero]
  have hTT (j l : Fin m) : J (T j) (T l) = D j * D l := by
    simp [J, T]
  have hTB (j l : Fin m) : J (T j) (B l) = 0 := by
    change (∫ p, D j * B l p ∂ R) = 0
    rw [integral_const_mul, hBmean, mul_zero]
  have hBT (j l : Fin m) : J (B j) (T l) = 0 := by
    change (∫ p, B j p * D l ∂ R) = 0
    rw [integral_mul_const, hBmean, zero_mul]
  have hTC (j l : Fin m) : J (T j) (C l) = 0 := by
    change (∫ p, D j * C l p ∂ R) = 0
    rw [integral_const_mul, hCmean, mul_zero]
  have hCT (j l : Fin m) : J (C j) (T l) = 0 := by
    change (∫ p, C j p * D l ∂ R) = 0
    rw [integral_mul_const, hCmean, zero_mul]
  have hBC (j l : Fin m) : J (B j) (C l) = 0 := by
    dsimp only [B, C]
    rw [Jscale]
    change (a * c) * (∫ p, A p j * Z p l ∂ R) = 0
    rw [hAZ, mul_zero]
  have hCB (j l : Fin m) : J (C j) (B l) = 0 := by
    calc
      _ = J (B l) (C j) := by simp only [J, mul_comm]
      _ = _ := hBC l j
  have hBB (j l : Fin m) : J (B j) (B l) = a * ∫ x, g x j * g x l ∂mu := by
    dsimp only [B]
    rw [Jscale]
    change (a * a) * (∫ p, A p j * A p l ∂ R) = _
    rw [hAA, ← mul_assoc, ← pow_two, hfac]
  have hCC (j l : Fin m) : J (C j) (C l) = c ^ 2 * ∫ z : Vec m, z j * z l ∂nu := by
    dsimp only [C]
    rw [Jscale]
    change (c * c) * (∫ p, Z p j * Z p l ∂ R) = _
    rw [hZZ, ← pow_two]
  have hSS (j l : Fin m) : (∫ p, S p j * S p l ∂ R) =
      D j * D l + a * (∫ x, g x j * g x l ∂mu) + c ^ 2 * (∫ z : Vec m, z j * z l ∂nu) := by
    simp only [hSco]
    change J (T j + B j + C j) (T l + B l + C l) = _
    simp (disch := solve | apply hT | apply hB | apply hC | exact (hT _).add (hB _) |
      exact ((hT _).add (hB _)).add (hC _)) only
      [JaddL, JaddR, hTT, hTB, hBT, hTC, hCT, hBC, hCB, hBB, hCC, zero_add, add_zero]
  let qsum (M : Fin m → Fin m → ℝ) : ℝ := ∑ j : Fin m, ∑ l : Fin m, W j l * M j l
  have qadd (M N : Fin m → Fin m → ℝ) :
      qsum (fun j l => M j l + N j l) = qsum M + qsum N := by
    simp only [qsum, mul_add, Finset.sum_add_distrib]
  have qsub (M N : Fin m → Fin m → ℝ) :
      qsum (fun j l => M j l - N j l) = qsum M - qsum N := by
    simp only [qsum, mul_sub, Finset.sum_sub_distrib]
  have qscale (r : ℝ) (M : Fin m → Fin m → ℝ) :
      qsum (fun j l => r * M j l) = r * qsum M := by
    simp only [qsum, Finset.mul_sum, mul_left_comm (W _ _) r]
  have qint {Y : Type _} [MeasurableSpace Y] (ρ : Measure Y) (F : Y → Vec m)
      (hF : ∀ j, MemLp (fun y => F y j) 2 ρ) :
      (∫ y, Q (F y) ∂ρ) = qsum (fun j l => ∫ y, F y j * F y l ∂ρ) := by
    simp only [quadForm, qsum]
    have hi (j l : Fin m) : Integrable (fun y => W j l * (F y j * F y l)) ρ :=
      ((hF j).integrable_mul (hF l)).const_mul (W j l)
    rw [integral_finset_sum Finset.univ (μ := ρ)
      (f := fun j y => ∑ l : Fin m, W j l * (F y j * F y l))
      (fun j _ => integrable_finset_sum _ (fun l _ => hi j l))]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_finset_sum Finset.univ (μ := ρ)
      (f := fun l y => W j l * (F y j * F y l)) (fun l _ => hi j l)]
    simp only [integral_const_mul]
  have hgg (j l : Fin m) : (∫ x, g x j * g x l ∂mu) =
      (∫ x, f x j * f x l ∂mu) - e j * e l := by
    change (∫ x, (f x j - e j) * (f x l - e l) ∂mu) = _
    have hp (x : X) : (f x j - e j) * (f x l - e l) =
        f x j * f x l - f x j * e l - e j * f x l + e j * e l := by ring
    simp only [hp]
    have h1 : Integrable (fun x => f x j * f x l) mu := (hfC j).integrable_mul (hfC l)
    have h2 : Integrable (fun x => f x j * e l) mu :=
      (hfC j).integrable_mul (memLp_const (p := 2) (e l))
    have h3 : Integrable (fun x => e j * f x l) mu :=
      (memLp_const (p := 2) (e j)).integrable_mul (hfC l)
    have h12 : Integrable (fun x => f x j * f x l - f x j * e l) mu := h1.sub h2
    have h123 : Integrable (fun x => f x j * f x l - f x j * e l - e j * f x l) mu :=
      h12.sub h3
    rw [integral_add h123 (integrable_const (e j * e l)),
      integral_sub h12 h3, integral_sub h1 h2, integral_mul_const,
      integral_const_mul, hfmean, hfmean]
    simp
  have hcenter : (∫ x, Q (g x) ∂mu) = (∫ x, Q (f x) ∂mu) - Q e := by
    rw [qint mu g hgC, qint mu f hfC]
    simp only [hgg, qsub]
    rw [quadForm e]
  have hnoise : qsum (fun j l => ∫ z : Vec m, z j * z l ∂nu) = ∫ z : Vec m, Q z ∂nu := by
    rw [← hsnd Q hQ.measurable, qint R Prod.snd hZLp]
    change _ = qsum (fun j l => ∫ p, Z p j * Z p l ∂ R)
    simp only [hZZ]
  calc
    (∫ p, Q (S p) ∂ R) = Q D + a * (∫ x, Q (g x) ∂mu) + c ^ 2 * (∫ z : Vec m, Q z ∂nu) := by
      rw [qint R S hSlp, qint mu g hgC, ← hnoise]
      simp only [hSS, qadd, qscale]
      rw [quadForm D]
    _ ≤ _ := by
      rw [hcenter]
      have ha0 : 0 ≤ a := inv_nonneg.mpr (Nat.cast_nonneg n)
      gcongr
      exact sub_le_self _ (hQnonneg e)
  /- @proof-region region.target-node.session.cfa70eb2d4ae08e4 end -/

end Statlib.Imported

