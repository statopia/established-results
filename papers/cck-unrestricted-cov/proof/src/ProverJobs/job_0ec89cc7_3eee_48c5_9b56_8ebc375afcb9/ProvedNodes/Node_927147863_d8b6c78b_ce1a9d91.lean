import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_2576084682_4157ae88_ca4aa974
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ProvedNodes.Node_3820430123_ad2d7e52_b5d5d938
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_6ec7e00eb74349998033

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9


open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported
open PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported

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
theorem logistic_endpoint_smoothing_d8b6c78b : ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
        (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
        (n p r : ℕ) (delta : ℝ) (Gamma : Matrix (Fin p) (Fin r) ℝ)
        (zeta : Fin n → Ω → Fin r → ℝ) (G : ΩG → Fin r → ℝ),
        0 < n → 0 < p → 0 < r → 0 ≤ delta →
        Function.Injective (Matrix.mulVec Gamma) → (∀ j : Fin p, (∑ k : Fin r, (Gamma j k)^2) = 1) →
        (∀ i : Fin n, Measurable (zeta i)) → iIndepFun zeta P →
        (∀ i : Fin n, (∫ w, zeta i w ∂P) = 0) →
        (∀ j k : Fin r,
          (∑ i : Fin n, ∫ w, zeta i w j * zeta i w k ∂P) =
            (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        Measurable G → IsGaussian (Measure.map G Q) →
        (∫ w, G w ∂Q) = 0 →
        (∀ j k : Fin r, covariance (fun w => G w j) (fun w => G w k) Q =
          (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
        (∀ i : Fin n, ∀ᵐ w ∂P, rectangleFaceNorm Gamma (zeta i w) ≤ delta) →
        ∀ (h : ℝ), 0 < h → delta ≤ h → ∀ (a : Fin (2 * p) → ℝ),
          let S : Ω → Fin r → ℝ := fun w => ∑ i : Fin n, zeta i w
          let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
          let kappa : ℝ := min (Real.sqrt L)
            (1 + max (∫ w, rectangleFaceNorm Gamma (S w) ∂P)
              (∫ w, rectangleFaceNorm Gamma (G w) ∂Q))
          let A : Set (Fin r → ℝ) := rectangleShiftedRegion Gamma a 0
          let F : (Fin r → ℝ) → ℝ :=
            fun x => (1 + ∑ alpha : Fin (2 * p),
              Real.exp ((rectangleFaceProjection Gamma alpha x - a alpha) / h))⁻¹
          |P.real (S ⁻¹' A) - Q.real (G ⁻¹' A)| ≤
            |(∫ w, F (S w) ∂P) - (∫ w, F (G w) ∂Q)| + C * h * kappa * L := by
  /- @proof-region region.target-node.session.72827ec3b0f32dbf begin -/
  obtain ⟨B, hB, shell⟩ :=
    PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.paper_f343686b07f6487f805e7e9ce4f31aa1.{u_1}
  obtain ⟨D, hD, shellG⟩ :=
    PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.paper_f343686b07f6487f805e7e9ce4f31aa1.{u_2}
  refine ⟨100 * max (max B D) 2, by positivity, ?_⟩
  intro Ω ΩG _ _ P Q _ _ n p r delta Gamma zeta G hn hp hr hd hinj hrow
    hz hind hzc hzCov hG hGauss hGc hGCov hbound h hh hdh a
  dsimp only
  let S : Ω → Fin r → ℝ := fun w => ∑ i : Fin n, zeta i w
  let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
  let M : ℝ := max (max B D) 2
  have hBM : B ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hDM : D ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hM : 0 ≤ M := le_trans (by norm_num : (0 : ℝ) ≤ 2) (le_max_right _ _)
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
    have := Real.log_nonneg hpR
    linarith
  let ES := ∫ w, rectangleFaceNorm Gamma (S w) ∂P
  let EG := ∫ w, rectangleFaceNorm Gamma (G w) ∂Q
  let K := min (Real.sqrt L) (1 + max ES EG)
  let A (s : ℝ) := rectangleShiftedRegion Gamma a s
  let F (x : Fin r → ℝ) := (1 + ∑ j : Fin (2 * p),
    Real.exp ((rectangleFaceProjection Gamma j x - a j) / h))⁻¹
  change |P.real (S ⁻¹' A 0) - Q.real (G ⁻¹' A 0)| ≤
    |(∫ w, F (S w) ∂P) - (∫ w, F (G w) ∂Q)| + (100 * M) * h * K * L
  have hSVar : ∀ j : Fin (2 * p),
      variance (fun w => rectangleFaceProjection Gamma j (S w)) P = 1 :=
    rectangle_sum_face_variance_4157ae88 P n p r delta Gamma zeta hn hp hr hd
      hinj hrow hz hind hzc hzCov hbound
  have hface (j : Fin (2 * p)) : ∃ c : Fin r → ℝ,
      (∑ k, (c k)^2) = 1 ∧ ∀ x, rectangleFaceProjection Gamma j x = ∑ k, c k * x k := by
    by_cases hj : j.val < p
    · refine ⟨Gamma ⟨j.val, hj⟩, hrow _, ?_⟩
      intro x
      have e : Fin.cast (by omega : 2 * p = p + p) j = Fin.castAdd p ⟨j.val, hj⟩ :=
        Fin.ext rfl
      unfold rectangleFaceProjection
      rw [e, Fin.addCases_left]
      rfl
    · refine ⟨fun k => -Gamma ⟨j.val - p, by omega⟩ k, ?_, ?_⟩
      · simpa using hrow ⟨j.val - p, by omega⟩
      · intro x
        have e : Fin.cast (by omega : 2 * p = p + p) j =
            Fin.natAdd p ⟨j.val - p, by omega⟩ := by
          apply Fin.ext
          change j.val = p + (j.val - p)
          omega
        unfold rectangleFaceProjection
        rw [e, Fin.addCases_right]
        simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hproj (j : Fin (2 * p)) : Continuous (rectangleFaceProjection Gamma j) := by
    obtain ⟨c, _, hc⟩ := hface j
    rw [show rectangleFaceProjection Gamma j = fun x => ∑ k, c k * x k from funext hc]
    fun_prop
  have hGVar : ∀ j : Fin (2 * p),
      variance (fun w => rectangleFaceProjection Gamma j (G w)) Q = 1 := by
    intro j
    obtain ⟨c, hc, hf⟩ := hface j
    let Y : Fin r → ΩG → ℝ := fun k w => c k * G w k
    have hY (k : Fin r) : MemLp (Y k) 2 Q := by
      let e : (Fin r → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
      exact ((IsGaussian.memLp_dual (Measure.map G Q) e 2 (by norm_num)).comp_of_map
        hG.aemeasurable).const_mul (c k)
    have hsum : MemLp (∑ k, Y k) 2 Q := by
      rw [show (∑ k, Y k) = fun w => ∑ k, Y k w from funext (fun w => Finset.sum_apply w _ _)]
      exact memLp_finset_sum (f := Y) Finset.univ (fun k _ => hY k)
    rw [show (fun w => rectangleFaceProjection Gamma j (G w)) = ∑ k, Y k by
      funext w
      simpa only [Finset.sum_apply] using hf (G w)]
    rw [← covariance_self hsum.aemeasurable, covariance_sum_left hY hsum]
    simp_rw [covariance_sum_right hY (hY _)]
    change (∑ k, ∑ l, covariance (fun w => c k * G w k) (fun w => c l * G w l) Q) = 1
    simp only [covariance_const_mul_left, covariance_const_mul_right, hGCov, Matrix.one_apply]
    simpa [pow_two] using hc
  have hnrm (x : Fin r → ℝ) : 0 ≤ rectangleFaceNorm Gamma x := by
    unfold rectangleFaceNorm
    positivity
  have hK : 0 ≤ K := by
    have hES : 0 ≤ ES := integral_nonneg (fun w => hnrm (S w))
    dsimp [K]
    exact le_min (Real.sqrt_nonneg _) (by linarith [le_max_left ES EG])
  have hSP : ∀ s : ℝ, 0 < s →
      P.real (S ⁻¹' (A s \ A (-s))) ≤ M * (s + delta) * K := by
    intro s hs
    have hb := (shell P p r Gamma hp hr hinj hrow).1 n zeta delta 1 hn hz hind hzc hbound
      (by norm_num) hSVar (fun _ => 0) measurable_const
      (indepFun_const_left 0 (fun w i => zeta i w)) a s hs
    have hb' : P.real (S ⁻¹' (A s \ A (-s))) ≤
        B * min 1 (min ((s + delta) * ES) ((s + delta) * Real.sqrt L)) := by
      simpa only [add_zero, div_one] using hb
    have hsd : 0 ≤ s + delta := by linarith
    calc
      _ ≤ _ := hb'
      _ ≤ B * ((s + delta) * K) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        refine (min_le_right _ _).trans ?_
        have e : (s + delta) * K =
            min ((s + delta) * Real.sqrt L) ((s + delta) * (1 + max ES EG)) := by
          dsimp [K]
          exact Monotone.map_min (fun _ _ hab => mul_le_mul_of_nonneg_left hab hsd)
        rw [e]
        refine le_min (min_le_right _ _) ((min_le_left _ _).trans ?_)
        exact mul_le_mul_of_nonneg_left (by linarith [le_max_left ES EG]) hsd
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hBM (mul_nonneg hsd hK)
  have hGQ : ∀ s : ℝ, 0 < s →
      Q.real (G ⁻¹' (A s \ A (-s))) ≤ M * (s + delta) * K := by
    intro s hs
    have hb := (shellG Q p r Gamma hp hr hinj hrow).2 G 1 hG hGauss hGc (by norm_num)
      hGVar (fun _ => 0) measurable_const (indepFun_const_left 0 G) a s hs
    have hh₁ : Q.real (G ⁻¹' (A s \ A (-s))) ≤ min 1 (2 * s * EG) := by
      simpa only [add_zero, div_one] using hb.1
    have hh₂ : min 1 (2 * s * EG) ≤ D * min 1 (s * Real.sqrt L) := by
      simpa only [div_one] using hb.2
    have hsd : 0 ≤ s + delta := by linarith
    rw [mul_assoc]
    have e : M * ((s + delta) * K) =
        min (M * ((s + delta) * Real.sqrt L)) (M * ((s + delta) * (1 + max ES EG))) := by
      dsimp [K]
      exact Monotone.map_min (fun _ _ hab =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab hsd) hM)
    rw [e]
    refine le_min ?_ ?_
    · refine (hh₁.trans hh₂).trans ((mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans ?_)
      exact mul_le_mul hDM (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
        (mul_nonneg hs.le (Real.sqrt_nonneg _)) hM
    · refine (hh₁.trans (min_le_right _ _)).trans ?_
      have hm : 0 ≤ 1 + max ES EG := by
        have := le_trans hK (min_le_right (Real.sqrt L) (1 + max ES EG))
        exact this
      calc
        2 * s * EG ≤ 2 * s * (1 + max ES EG) :=
          mul_le_mul_of_nonneg_left (by linarith [le_max_right ES EG]) (by positivity)
        _ = 2 * (s * (1 + max ES EG)) := by ring
        _ ≤ M * ((s + delta) * (1 + max ES EG)) :=
          mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_right (by linarith) hm)
            (mul_nonneg hs.le hm) hM
  have hmem (s : ℝ) (x : Fin r → ℝ) :
      x ∈ A s ↔ ∀ j, rectangleFaceProjection Gamma j x ≤ a j + s := Iff.rfl
  have hA (s : ℝ) : MeasurableSet (A s) := by
    have e : A s = ⋂ j : Fin (2 * p), {x | rectangleFaceProjection Gamma j x ≤ a j + s} := by
      ext x
      simpa only [Set.mem_iInter, Set.mem_setOf_eq] using hmem s x
    rw [e]
    exact MeasurableSet.iInter (fun j => measurableSet_le (hproj j).measurable measurable_const)
  have hnest {s t : ℝ} (hst : s ≤ t) : A s ⊆ A t := by
    intro x hx
    exact (hmem t x).2 (fun j => ((hmem s x).1 hx j).trans (by linarith))
  let U (x : Fin r → ℝ) := ∑ j : Fin (2 * p),
    Real.exp ((rectangleFaceProjection Gamma j x - a j) / h)
  have hU (x : Fin r → ℝ) : 0 ≤ U x := by
    dsimp [U]
    positivity
  have hF : Measurable F := by
    have hC : Continuous (fun x => 1 + U x) := by
      dsimp only [U]
      fun_prop
    exact (hC.inv₀ (fun x => by have := hU x; positivity)).measurable
  have hF₀ (x : Fin r → ℝ) : 0 ≤ F x := by
    change 0 ≤ (1 + U x)⁻¹
    have := hU x
    positivity
  have hF₁ (x : Fin r → ℝ) : F x ≤ 1 := by
    change (1 + U x)⁻¹ ≤ 1
    have := hU x
    have e := (inv_le_inv₀ (by positivity : 0 < 1 + U x) (by norm_num : (0 : ℝ) < 1)).2
      (by linarith : 1 ≤ 1 + U x)
    simpa using e
  let I : Set (Fin r → ℝ) → (Fin r → ℝ) → ℝ := fun E => E.indicator (fun _ => 1)
  let err (x : Fin r → ℝ) := |I (A 0) x - F x|
  have hI₀ (E : Set (Fin r → ℝ)) (x : Fin r → ℝ) : 0 ≤ I E x := by
    by_cases hx : x ∈ E <;> simp [I, hx]
  have hI₁ (E : Set (Fin r → ℝ)) (x : Fin r → ℝ) : I E x ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [I, hx]
  have herr (x : Fin r → ℝ) : err x ≤ 1 :=
    abs_le.mpr ⟨by linarith [hF₁ x, hI₀ (A 0) x], by linarith [hI₁ (A 0) x, hF₀ x]⟩
  let t (k : ℕ) := h * (L + k)
  let q : ℝ := 1 / 2
  let W (k : ℕ) := A (t k) \ A (-t k)
  have ht (k : ℕ) : 0 < t k := by
    dsimp [t]
    exact mul_pos hh (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hq (k : ℕ) : 0 ≤ q ^ k := by dsimp [q]; positivity
  have hq₁ (k : ℕ) : q ^ k ≤ 1 := by
    apply pow_le_one₀ <;> norm_num [q]
  have hexp : 2 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hLE : Real.exp L = Real.exp 1 * p :=
    Real.exp_log (by positivity)
  have hLE' : (2 : ℝ) * p ≤ Real.exp L := by
    rw [hLE]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  have hdec (k : ℕ) : Real.exp (-(k : ℝ)) ≤ q ^ k := by
    rw [show -(k : ℝ) = (k : ℝ) * (-1) by ring, Real.exp_nat_mul, Real.exp_neg]
    apply pow_le_pow_left₀ (by positivity)
    change (Real.exp 1)⁻¹ ≤ 1 / 2
    rw [one_div]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).2 hexp
  have htail (k : ℕ) (x : Fin r → ℝ) (hx : x ∉ W k) : err x ≤ q ^ k := by
    have he : t k / h = L + k := by
      dsimp [t]
      field_simp
    have hb : Real.exp (-(t k / h)) = (Real.exp L)⁻¹ * Real.exp (-(k : ℝ)) := by
      rw [he, neg_add_rev, Real.exp_add, Real.exp_neg L, mul_comm]
    have hb₁ : Real.exp (-(t k / h)) ≤ Real.exp (-(k : ℝ)) := by
      rw [hb]
      have hpos : 0 < Real.exp L := Real.exp_pos _
      have hinv : (Real.exp L)⁻¹ ≤ 1 := by
        simpa using (inv_le_inv₀ hpos (by norm_num : (0 : ℝ) < 1)).2
          (Real.one_le_exp (by linarith : 0 ≤ L))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    by_cases hdeep : x ∈ A (-t k)
    · have hI : I (A 0) x = 1 := by
        have hx₀ := hnest (s := -t k) (t := 0) (by linarith [ht k]) hdeep
        simp [I, hx₀]
      have hsum : U x ≤ (2 : ℝ) * p * Real.exp (-(t k / h)) := by
        calc
          U x ≤ ∑ _ : Fin (2 * p), Real.exp (-(t k / h)) := by
            apply Finset.sum_le_sum
            intro j _
            apply Real.exp_le_exp.mpr
            rw [← neg_div]
            exact div_le_div_of_nonneg_right (by linarith [(hmem _ _).1 hdeep j]) hh.le
          _ = _ := by simp
      have hsmall : U x ≤ Real.exp (-(k : ℝ)) := by
        refine hsum.trans ?_
        rw [hb]
        calc
          _ ≤ Real.exp L * ((Real.exp L)⁻¹ * Real.exp (-(k : ℝ))) :=
            mul_le_mul_of_nonneg_right hLE' (by positivity)
          _ = _ := by field_simp [(Real.exp_pos L).ne']
      calc
        err x = 1 - F x := by unfold err; rw [hI, abs_of_nonneg (sub_nonneg.mpr (hF₁ x))]
        _ ≤ U x := by
          change 1 - (1 + U x)⁻¹ ≤ U x
          have hz₀ : 0 < 1 + U x := by linarith [hU x]
          rw [← one_div]
          have hb' : 1 - U x ≤ 1 / (1 + U x) := by
            apply (le_div_iff₀ hz₀).2
            nlinarith [sq_nonneg (U x)]
          linarith
        _ ≤ q ^ k := hsmall.trans (hdec k)
    · have hout : x ∉ A (t k) := fun hxt => hx ⟨hxt, hdeep⟩
      have hI : I (A 0) x = 0 := by
        have hx₀ : x ∉ A 0 := fun hx₀ => hout (hnest (ht k).le hx₀)
        simp [I, hx₀]
      have hnot : ¬ ∀ j, rectangleFaceProjection Gamma j x ≤ a j + t k :=
        fun hall => hout ((hmem _ _).2 hall)
      push_neg at hnot
      obtain ⟨j, hj⟩ := hnot
      have hl : Real.exp (t k / h) ≤ 1 + U x := by
        calc
          _ ≤ Real.exp ((rectangleFaceProjection Gamma j x - a j) / h) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hh.le)
          _ ≤ U x := by
            unfold U
            exact Finset.single_le_sum (f := fun i : Fin (2 * p) =>
              Real.exp ((rectangleFaceProjection Gamma i x - a i) / h))
              (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ j)
          _ ≤ _ := by linarith
      have hsmall : F x ≤ Real.exp (-(t k / h)) := by
        rw [Real.exp_neg]
        change (1 + U x)⁻¹ ≤ (Real.exp (t k / h))⁻¹
        exact (inv_le_inv₀ (by linarith [hU x]) (Real.exp_pos _)).2 hl
      calc
        err x = F x := by unfold err; rw [hI, zero_sub, abs_neg, abs_of_nonneg (hF₀ x)]
        _ ≤ _ := hsmall.trans (hb₁.trans (hdec k))
  let f (j : ℕ) (x : Fin r → ℝ) := q ^ j * I (W (j + 1)) x
  have hf₀ (j : ℕ) (x : Fin r → ℝ) : 0 ≤ f j x := mul_nonneg (hq j) (hI₀ _ _)
  have hfSum (N : ℕ) (x : Fin r → ℝ) :
      err x ≤ (∑ j ∈ Finset.range N, f j x) + q ^ N := by
    induction N with
    | zero => simpa using herr x
    | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hw : x ∈ W (N + 1)
      · have e : f N x = q ^ N := by simp [f, I, hw]
        rw [e]
        linarith [hq (N + 1)]
      · have hsum : 0 ≤ (∑ j ∈ Finset.range N, f j x) :=
          Finset.sum_nonneg (fun j _ => hf₀ j x)
        linarith [htail (N + 1) x hw, hf₀ N x]
  let b (j : ℕ) : ℝ := (2 * L + 2 * (j : ℝ) + 6) * q ^ j
  have hb₀ (j : ℕ) : 0 ≤ b j := by
    have hj : 0 ≤ (j : ℝ) := by positivity
    exact mul_nonneg (by linarith) (hq j)
  have hbsub (j : ℕ) : b j - b (j + 1) = (L + (j : ℝ) + 2) * q ^ j := by
    simp only [b, Nat.cast_add, Nat.cast_one, pow_succ]
    dsimp [q]
    ring
  let c := M * h * K
  have hc₀ : 0 ≤ c := mul_nonneg (mul_nonneg hM hh.le) hK
  have hEndpoint (μ : Measure (Fin r → ℝ)) [IsProbabilityMeasure μ]
      (hμ : ∀ s : ℝ, 0 < s → μ.real (A s \ A (-s)) ≤ M * (s + delta) * K) :
      |μ.real (A 0) - (∫ x, F x ∂μ)| ≤ 50 * M * h * K * L := by
    have hIint (E : Set (Fin r → ℝ)) (hE : MeasurableSet E) : Integrable (I E) μ :=
      (integrable_const (1 : ℝ)).indicator hE
    have hW (j : ℕ) : MeasurableSet (W j) := (hA _).diff (hA _)
    have hFi : Integrable F μ := by
      apply Integrable.of_bound hF.aestronglyMeasurable 1
      exact Filter.Eventually.of_forall (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hF₀ x)]
        exact hF₁ x)
    have heInt : Integrable err μ := ((hIint _ (hA 0)).sub hFi).abs
    have hfInt (j : ℕ) : Integrable (f j) μ := (hIint _ (hW (j + 1))).const_mul _
    have hbInt (j : ℕ) : (∫ x, f j x ∂μ) ≤ c * (b j - b (j + 1)) := by
      have hs : t (j + 1) + delta ≤ h * (L + (j : ℝ) + 2) := by
        dsimp [t]
        push_cast
        linarith
      have hshell := hμ (t (j + 1)) (ht (j + 1))
      have hshape : M * (t (j + 1) + delta) * K ≤ c * (L + (j : ℝ) + 2) := by
        calc
          _ ≤ M * (h * (L + (j : ℝ) + 2)) * K :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hM) hK
          _ = _ := by dsimp [c]; ring
      have hIntEq : (∫ x, I (W (j + 1)) x ∂μ) = μ.real (W (j + 1)) :=
        integral_indicator_one (hW (j + 1))
      change (∫ x, q ^ j * I (W (j + 1)) x ∂μ) ≤ _
      rw [integral_const_mul, hIntEq, hbsub]
      calc
        _ ≤ q ^ j * (c * (L + (j : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (hshell.trans hshape) (hq j)
        _ = _ := by ring
    have hbSum (N : ℕ) : (∑ j ∈ Finset.range N, ∫ x, f j x ∂μ) ≤ c * (b 0 - b N) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ]
        linarith [hbInt N]
    have htrunc (N : ℕ) : (∫ x, err x ∂μ) ≤ c * b 0 + q ^ N := by
      have hBound : Integrable (fun x => (∑ j ∈ Finset.range N, f j x) + q ^ N) μ :=
        (integrable_finset_sum (Finset.range N) (fun j _ => hfInt j)).add (integrable_const _)
      calc
        _ ≤ ∫ x, (∑ j ∈ Finset.range N, f j x) + q ^ N ∂μ :=
          integral_mono heInt hBound (hfSum N)
        _ = (∑ j ∈ Finset.range N, ∫ x, f j x ∂μ) + q ^ N := by
          rw [integral_add (integrable_finset_sum (Finset.range N) (fun j _ => hfInt j))
            (integrable_const _), integral_finset_sum (Finset.range N) (fun j _ => hfInt j),
            integral_const, measureReal_univ_eq_one, one_smul]
        _ ≤ _ := by linarith [hbSum N, mul_nonneg hc₀ (hb₀ N)]
    have hlim : Filter.Tendsto (fun N : ℕ => c * b 0 + q ^ N) Filter.atTop (nhds (c * b 0)) := by
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (r := q) (by norm_num [q]) (by norm_num [q])
      simpa only [add_zero] using (tendsto_const_nhds (x := c * b 0) (f := Filter.atTop)).add htend
    have heBound : (∫ x, err x ∂μ) ≤ c * b 0 := by
      have hlim' : Filter.Tendsto (fun N : ℕ => -(c * b 0 + q ^ N)) Filter.atTop (nhds (-(c * b 0))) :=
        hlim.neg
      have := le_of_tendsto hlim' (Filter.Eventually.of_forall (fun N => neg_le_neg (htrunc N)))
      linarith
    have hIeq : (∫ x, I (A 0) x ∂μ) = μ.real (A 0) := integral_indicator_one (hA 0)
    calc
      _ = |∫ x, (I (A 0) x - F x) ∂μ| := by rw [integral_sub (hIint _ (hA 0)) hFi, hIeq]
      _ ≤ ∫ x, err x ∂μ := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := μ) (fun x => I (A 0) x - F x))
      _ ≤ c * b 0 := heBound
      _ ≤ 50 * M * h * K * L := by
        have hL' : b 0 ≤ 50 * L := by simp [b]; linarith
        calc
          _ ≤ c * (50 * L) := mul_le_mul_of_nonneg_left hL' hc₀
          _ = _ := by dsimp [c]; ring
  have hS : Measurable S := by dsimp only [S]; fun_prop
  have hEP : |P.real (S ⁻¹' A 0) - (∫ w, F (S w) ∂P)| ≤ 50 * M * h * K * L := by
    letI : IsProbabilityMeasure (Measure.map S P) := Measure.isProbabilityMeasure_map hS.aemeasurable
    have hEq (E : Set (Fin r → ℝ)) (hE : MeasurableSet E) :
        (Measure.map S P).real E = P.real (S ⁻¹' E) := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply hS hE]
    have hbS := hEndpoint (Measure.map S P) (fun s hs => by
      rw [hEq _ ((hA s).diff (hA (-s)))]
      exact hSP s hs)
    rwa [hEq _ (hA 0), integral_map hS.aemeasurable hF.aestronglyMeasurable] at hbS
  have hEQ : |Q.real (G ⁻¹' A 0) - (∫ w, F (G w) ∂Q)| ≤ 50 * M * h * K * L := by
    letI : IsProbabilityMeasure (Measure.map G Q) := Measure.isProbabilityMeasure_map hG.aemeasurable
    have hEq (E : Set (Fin r → ℝ)) (hE : MeasurableSet E) :
        (Measure.map G Q).real E = Q.real (G ⁻¹' E) := by
      rw [Measure.real_def, Measure.real_def, Measure.map_apply hG hE]
    have hbG := hEndpoint (Measure.map G Q) (fun s hs => by
      rw [hEq _ ((hA s).diff (hA (-s)))]
      exact hGQ s hs)
    rwa [hEq _ (hA 0), integral_map hG.aemeasurable hF.aestronglyMeasurable] at hbG
  let u := P.real (S ⁻¹' A 0)
  let v := Q.real (G ⁻¹' A 0)
  let x := ∫ w, F (S w) ∂P
  let y := ∫ w, F (G w) ∂Q
  calc
    |u - v| = |((u - x) + (x - y)) - (v - y)| := by ring_nf
    _ ≤ |(u - x) + (x - y)| + |v - y| := abs_sub _ _
    _ ≤ (|u - x| + |x - y|) + |v - y| :=
      add_le_add (abs_add_le _ _) (le_refl _)
    _ ≤ (50 * M * h * K * L + |x - y|) + 50 * M * h * K * L :=
      add_le_add (add_le_add hEP (le_refl _)) hEQ
    _ = |x - y| + 100 * M * h * K * L := by ring
  /- @proof-region region.target-node.session.72827ec3b0f32dbf end -/

end Statlib.Imported

