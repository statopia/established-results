import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_2440169103_34655137_c756f2d2

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem masked_pair_envelope_ef4e0d2d : ∀ {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (n p r : ℕ) (hp : 0 < p)
    (R : Matrix (Fin (p + p)) (Fin r) ℝ)
    (hunit : ∀ j : Fin (p + p), (∑ d : Fin r, (R j d) ^ (2 : ℕ)) = 1)
    (delta t : ℝ) (hdelta : 0 < delta) (ht : 0 < t) (ht_half : t ≤ (1 : ℝ) / 2)
    (eta : Fin n → S → Fin (p + p) → ℝ)
    (heta_meas : ∀ i : Fin n, Measurable (eta i))
    (heta_indep : iIndepFun eta P)
    (heta_center : ∀ i : Fin n, (∫ s : S, eta i s ∂P) = 0)
    (heta_bound : ∀ i : Fin n, ∀ᵐ s ∂P, ‖eta i s‖ ≤ delta)
    (heta_second : ∀ j k : Fin (p + p),
      (∑ i : Fin n, (∫ s : S, eta i s j * eta i s k ∂P)) = (R * R.transpose) j k)
    (B : Fin n → S → Bool)
    (hB_meas : ∀ i : Fin n, Measurable (B i))
    (hB_indep : iIndepFun B P)
    (htuples_indep : IndepFun (fun (s : S) (i : Fin n) => eta i s)
      (fun (s : S) (i : Fin n) => B i s) P)
    (hretention : ∀ i : Fin n,
      P.real {s : S | B i s = true} = (1 - t) / (1 + t) ^ (2 : ℕ))
    (I : Finset (Fin n)),
    let Omega := R * R.transpose
    let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
    let FI : MeasurableSpace S :=
      ⨆ idx : {i : Fin n // i ∈ I},
        MeasurableSpace.comap (fun s : S => (eta idx.val s, B idx.val s)) inferInstance
    let v : S → Fin (p + p) → ℝ := fun s j =>
      (1 + t) * ∑ i ∈ I, (if B i s = true then (1 : ℝ) else 0) * eta i s j
    let a : Fin (p + p) → Fin (p + p) → ℝ := fun j k =>
      Real.sqrt ((1 + Omega j k) / L) + 4 * delta
    let Z : S → ℝ := fun s =>
      ⨆ jk : Fin (p + p) × Fin (p + p), |v s jk.1 + v s jk.2| / a jk.1 jk.2
    (∀ s : S, 0 ≤ Z s) ∧
      @Measurable S ℝ FI inferInstance Z ∧
      Integrable Z P ∧
      (∫ s : S, Z s ∂P) ≤ 7 * L ∧
      (∀ (s : S) (j k : Fin (p + p)), |v s j + v s k| ≤ Z s * a j k) := by
  /- @proof-region region.target-node.session.84026fa7137dd316 begin -/
  classical
  intro S mS P hP n p r hp R hunit delta t hdelta ht ht_half eta heta_meas
    heta_indep heta_center heta_bound heta_second B hB_meas hB_indep htuples_indep hretention I
  dsimp only
  let J := Fin (p + p)
  let Omega := R * R.transpose
  let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
  let FI : MeasurableSpace S := ⨆ idx : {i : Fin n // i ∈ I},
    MeasurableSpace.comap (fun s : S => (eta idx.val s, B idx.val s)) inferInstance
  let v : S → J → ℝ := fun s j =>
    (1 + t) * ∑ i ∈ I, (if B i s = true then (1 : ℝ) else 0) * eta i s j
  let a : J → J → ℝ := fun j k => Real.sqrt ((1 + Omega j k) / L) + 4 * delta
  let Z : S → ℝ := fun s => ⨆ jk : J × J, |v s jk.1 + v s jk.2| / a jk.1 jk.2
  change (∀ s, 0 ≤ Z s) ∧ @Measurable S ℝ FI _ Z ∧ Integrable Z P ∧
    (∫ s, Z s ∂P) ≤ 7 * L ∧ ∀ s j k, |v s j + v s k| ≤ Z s * a j k
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL_id : L = 1 + Real.log (p : ℝ) := by
    dsimp [L]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hL : 1 ≤ L := by linarith [Real.log_nonneg hp1]
  have j0 : J := ⟨0, by omega⟩
  letI : Nonempty J := ⟨j0⟩
  have hOmega (j k : J) : Omega j k = ∑ d : Fin r, R j d * R k d := by
    rfl
  have hdiag (j : J) : Omega j j = 1 := by
    simpa only [hOmega, pow_two] using hunit j
  have hsym (j k : J) : Omega j k = Omega k j := by
    rw [hOmega, hOmega]
    apply Finset.sum_congr rfl
    intro d _
    ring
  have homega_pos (j k : J) : 0 ≤ 1 + Omega j k := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (R j) (R k)
    rw [hunit, hunit, mul_one, ← hOmega] at h
    nlinarith
  have ha4 (j k : J) : 4 * delta ≤ a j k := by
    dsimp [a]
    linarith [Real.sqrt_nonneg ((1 + Omega j k) / L)]
  have ha (j k : J) : 0 < a j k := by linarith [ha4 j k]
  have hleZ (s : S) (j k : J) : |v s j + v s k| / a j k ≤ Z s :=
    le_ciSup (Finite.bddAbove_range (fun jk : J × J => |v s jk.1 + v s jk.2| / a jk.1 jk.2)) (j, k)
  have hZnonneg (s : S) : 0 ≤ Z s :=
    (div_nonneg (abs_nonneg _) (ha j0 j0).le).trans (hleZ s j0 j0)
  have hpair (i : Fin n) (hi : i ∈ I) :
      @Measurable S ((J → ℝ) × Bool) FI _ (fun s => (eta i s, B i s)) := by
    apply Measurable.of_comap_le
    exact le_iSup (fun idx : {i : Fin n // i ∈ I} =>
      MeasurableSpace.comap (fun s : S => (eta idx.val s, B idx.val s)) inferInstance) ⟨i, hi⟩
  have hmask : Measurable (fun b : Bool => if b = true then (1 : ℝ) else 0) := by
    fun_prop
  have hv (j : J) : @Measurable S ℝ FI _ (fun s => v s j) := by
    change @Measurable S ℝ FI _ (fun s =>
      (1 + t) * ∑ i ∈ I, (if B i s = true then (1 : ℝ) else 0) * eta i s j)
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro i hi
    exact (hmask.comp (hpair i hi).snd).mul ((measurable_pi_apply j).comp (hpair i hi).fst)
  have hZF : @Measurable S ℝ FI _ Z := by
    apply Measurable.iSup
    intro jk
    exact ((hv jk.1).add (hv jk.2)).abs.div_const _
  have hFI : FI ≤ mS := by
    apply iSup_le
    intro idx
    exact measurable_iff_comap_le.mp ((heta_meas idx.val).prodMk (hB_meas idx.val))
  have hZm : @Measurable S ℝ mS _ Z := hZF.mono hFI le_rfl
  letI : MeasurableSpace S := mS
  let M : Fin n → S → ℝ := fun i s => if B i s = true then 1 else 0
  let Y : J → J → Fin n → S → ℝ := fun j k i s => eta i s j + eta i s k
  let X : J → J → Fin n → S → ℝ := fun j k i s =>
    (1 + t) * M i s * Y j k i s / a j k
  let U : J → J → S → ℝ := fun j k s => ∑ i ∈ I, X j k i s
  have hMm (i : Fin n) : Measurable (M i) := hmask.comp (hB_meas i)
  have hcoordm (i : Fin n) (j : J) : Measurable (fun s => eta i s j) :=
    (measurable_pi_apply j).comp (heta_meas i)
  have hYm (j k : J) (i : Fin n) : Measurable (Y j k i) := (hcoordm i j).add (hcoordm i k)
  have hXm (j k : J) (i : Fin n) : Measurable (X j k i) :=
    (((measurable_const.mul (hMm i)).mul (hYm j k i)).div_const _)
  have hUm (j k : J) : Measurable (U j k) := Finset.measurable_sum I (fun i _ => hXm j k i)
  have hmarked := i_indep_fun_marked_pairs_34655137 P eta B heta_meas hB_meas
    heta_indep hB_indep htuples_indep
  have hXind (j k : J) : iIndepFun (X j k) P := by
    let f : (J → ℝ) × Bool → ℝ := fun z =>
      (1 + t) * (if z.2 = true then 1 else 0) * (z.1 j + z.1 k) / a j k
    have hf : Measurable f := by
      unfold f
      exact ((measurable_const.mul (hmask.comp measurable_snd)).mul
        (((measurable_pi_apply j).comp measurable_fst).add
          ((measurable_pi_apply k).comp measurable_fst))).div_const _
    exact hmarked.comp (fun _ => f) (fun _ => hf)
  have hmask_le (i : Fin n) (s : S) : |M i s| ≤ 1 := by
    dsimp [M]
    split <;> norm_num
  have hcoordb (i : Fin n) : ∀ᵐ s ∂P, ∀ j : J, |eta i s j| ≤ delta := by
    filter_upwards [heta_bound i] with s hs j
    exact (norm_le_pi_norm (eta i s) j).trans hs
  have hXb (i : Fin n) : ∀ᵐ s ∂P, ∀ j k : J, |X j k i s| ≤ 1 := by
    filter_upwards [hcoordb i] with s hs j k
    have hYb : |Y j k i s| ≤ 2 * delta := by
      exact (abs_add_le _ _).trans (by linarith [hs j, hs k])
    have ht' : 0 ≤ 1 + t := by linarith
    dsimp only [X]
    rw [abs_div, abs_of_pos (ha j k), div_le_iff₀ (ha j k), one_mul,
      abs_mul, abs_mul, abs_of_nonneg ht']
    calc
      (1 + t) * |M i s| * |Y j k i s| ≤ (1 + t) * 1 * (2 * delta) := by
        gcongr
        exact hmask_le i s
      _ ≤ a j k := by nlinarith [ha4 j k, mul_nonneg (sub_nonneg.mpr ht_half) hdelta.le]
  have hU_id (j k : J) (s : S) : U j k s = (v s j + v s k) / a j k := by
    dsimp only [U, X, v, M, Y]
    rw [← Finset.sum_div]
    simp only [mul_add, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  have hUb : ∀ᵐ s ∂P, ∀ j k : J, |U j k s| ≤ (I.card : ℝ) := by
    have hall : ∀ᵐ s ∂P, ∀ i j k, |X j k i s| ≤ 1 := ae_all_iff.mpr hXb
    filter_upwards [hall] with s hs j k
    exact (Finset.abs_sum_le_sum_abs _ I).trans
      (by simpa using Finset.sum_le_sum (fun i (_ : i ∈ I) => hs i j k))
  have hZi : Integrable Z P := by
    apply Integrable.of_bound hZm.aestronglyMeasurable (I.card : ℝ)
    filter_upwards [hUb] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (hZnonneg s)]
    apply ciSup_le
    intro jk
    simpa only [hU_id, abs_div, abs_of_pos (ha jk.1 jk.2)] using hs jk.1 jk.2
  have heta_i (i : Fin n) : Integrable (eta i) P :=
    Integrable.of_bound (heta_meas i).aestronglyMeasurable delta (heta_bound i)
  have hcoord_i (i : Fin n) (j : J) : Integrable (fun s => eta i s j) P := by
    apply Integrable.of_bound (hcoordm i j).aestronglyMeasurable delta
    filter_upwards [hcoordb i] with s hs using hs j
  have hcoord_center (i : Fin n) (j : J) : (∫ s, eta i s j ∂P) = 0 := by
    let f : (J → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change (∫ s, f (eta i s) ∂P) = 0
    rw [f.integral_comp_comm (heta_i i), heta_center, map_zero]
  have hYcenter (j k : J) (i : Fin n) : (∫ s, Y j k i s ∂P) = 0 := by
    dsimp only [Y]
    rw [integral_add (hcoord_i i j) (hcoord_i i k), hcoord_center, hcoord_center, add_zero]
  have hYmask (j k : J) (i : Fin n) : IndepFun (M i) (Y j k i) P := by
    have hf : Measurable (fun f : Fin n → J → ℝ => f i j + f i k) := by
      fun_prop
    exact htuples_indep.symm.comp (hmask.comp (measurable_pi_apply i)) hf
  have hXcenter (j k : J) (i : Fin n) : (∫ s, X j k i s ∂P) = 0 := by
    dsimp only [X]
    simp only [mul_assoc]
    have he : (∫ s, M i s * Y j k i s ∂P) =
        (∫ s, M i s ∂P) * ∫ s, Y j k i s ∂P :=
      (hYmask j k i).integral_mul_eq_mul_integral (hMm i).aestronglyMeasurable
        (hYm j k i).aestronglyMeasurable
    rw [integral_div, integral_const_mul, he, hYcenter, mul_zero, mul_zero, zero_div]
  have hMint (i : Fin n) : (∫ s, M i s ∂P) = (1 - t) / (1 + t) ^ 2 := by
    have hm : M i = {s : S | B i s = true}.indicator (fun _ => (1 : ℝ)) := by
      funext s
      by_cases hb : B i s = true <;> simp [M, hb]
    have hs : MeasurableSet {s : S | B i s = true} :=
      (hB_meas i) (measurableSet_singleton true)
    rw [hm, integral_indicator hs, setIntegral_const]
    simpa using hretention i
  have hXsq (j k : J) (i : Fin n) :
      (∫ s, X j k i s ^ 2 ∂P) = ((1 - t) / a j k ^ 2) * ∫ s, Y j k i s ^ 2 ∂P := by
    have hind : IndepFun (M i) (fun s => Y j k i s ^ 2) P := by
      exact (hYmask j k i).comp measurable_id (by fun_prop : Measurable (fun x : ℝ => x ^ 2))
    have heq (s : S) : X j k i s ^ 2 =
        ((1 + t) ^ 2 / a j k ^ 2) * (M i s * Y j k i s ^ 2) := by
      have hm : M i s ^ 2 = M i s := by dsimp [M]; split <;> norm_num
      dsimp only [X]
      rw [div_pow, mul_pow, mul_pow, hm]
      ring
    simp only [heq]
    have he : (∫ s, M i s * Y j k i s ^ 2 ∂P) =
        (∫ s, M i s ∂P) * ∫ s, Y j k i s ^ 2 ∂P :=
      hind.integral_mul_eq_mul_integral (hMm i).aestronglyMeasurable
        ((hYm j k i).pow_const 2).aestronglyMeasurable
    rw [integral_const_mul, he, hMint]
    have ht' : 1 + t ≠ 0 := by linarith
    field_simp [ht', (ha j k).ne']
  have hProd_i (i : Fin n) (j k : J) : Integrable (fun s => eta i s j * eta i s k) P := by
    apply (hcoord_i i k).bdd_mul (hcoordm i j).aestronglyMeasurable
    filter_upwards [hcoordb i] with s hs using hs j
  have hYtotal (j k : J) : (∑ i : Fin n, ∫ s, Y j k i s ^ 2 ∂P) = 2 * (1 + Omega j k) := by
    have hexpand (i : Fin n) : (∫ s, Y j k i s ^ 2 ∂P) =
          ((∫ s, eta i s j * eta i s j ∂P) + 2 * (∫ s, eta i s j * eta i s k ∂P)) +
            (∫ s, eta i s k * eta i s k ∂P) := by
      have he (s : S) : Y j k i s ^ 2 =
          (eta i s j * eta i s j + 2 * (eta i s j * eta i s k)) + eta i s k * eta i s k := by
        dsimp only [Y]
        ring
      simp only [he]
      have hi : Integrable (fun s => eta i s j * eta i s j + 2 * (eta i s j * eta i s k)) P :=
        (hProd_i i j j).add ((hProd_i i j k).const_mul 2)
      rw [integral_add hi (hProd_i i k k),
        integral_add (hProd_i i j j) ((hProd_i i j k).const_mul 2), integral_const_mul]
    have hsecond (u w : J) : (∑ i : Fin n, ∫ s, eta i s u * eta i s w ∂P) = Omega u w :=
      heta_second u w
    simp only [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, hsecond, hdiag]
    ring
  have hV (j k : J) : (∑ i ∈ I, ∫ s, X j k i s ^ 2 ∂P) ≤ 2 * L := by
    have hls : 0 < L := by linarith
    have hroot : Real.sqrt ((1 + Omega j k) / L) ≤ a j k := by dsimp [a]; linarith
    have hroot2 : (1 + Omega j k) / L ≤ a j k ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg (homega_pos j k) hls.le)]
      gcongr
    have hn : 1 + Omega j k ≤ a j k ^ 2 * L := (div_le_iff₀ hls).mp hroot2
    have hnonneg : 0 ≤ (1 - t) / a j k ^ 2 := by
      apply div_nonneg (by linarith) (sq_nonneg _)
    simp only [hXsq, ← Finset.mul_sum]
    calc
      _ ≤ ((1 - t) / a j k ^ 2) * (∑ i : Fin n, ∫ s, Y j k i s ^ 2 ∂P) := by
        apply mul_le_mul_of_nonneg_left _ hnonneg
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
          (fun i _ _ => (show 0 ≤ ∫ s, Y j k i s ^ 2 ∂P from integral_nonneg (fun s => sq_nonneg (Y j k i s))))
      _ = ((1 - t) / a j k ^ 2) * (2 * (1 + Omega j k)) := by rw [hYtotal]
      _ ≤ (1 / a j k ^ 2) * (2 * (1 + Omega j k)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by norm_num) (homega_pos j k))
        exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ 2 * L := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (ha j k))]
        nlinarith
  have hexp_quad (x : ℝ) (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
    have h := Real.exp_bound hx (n := 2) (by decide)
    norm_num [Finset.sum_range_succ, sq_abs] at h
    linarith [(abs_le.mp h).2, sq_nonneg x]
  have hexp_int_bound (f : S → ℝ) (hf : Measurable f) (C : ℝ)
      (hb : ∀ᵐ s ∂P, |f s| ≤ C) : Integrable (fun s => Real.exp (f s)) P := by
    apply Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C)
    filter_upwards [hb] with s hs
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans hs)
  have hsingle (f : S → ℝ) (hf : Measurable f) (hb : ∀ᵐ s ∂P, |f s| ≤ 1)
      (hc : (∫ s, f s ∂P) = 0) : mgf f P 1 ≤ Real.exp (∫ s, f s ^ 2 ∂P) := by
    have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable 1 hb
    have hsq : Integrable (fun s => f s ^ 2) P := by
      simpa only [pow_two] using hfi.bdd_mul hf.aestronglyMeasurable hb
    have hlin : Integrable (fun s => 1 + f s) P := (integrable_const 1).add hfi
    have he : (∫ s, Real.exp (f s) ∂P) ≤ ∫ s, 1 + f s + f s ^ 2 ∂P := by
      apply integral_mono_ae (hexp_int_bound f hf 1 hb) (hlin.add hsq)
      filter_upwards [hb] with s hs using hexp_quad (f s) hs
    rw [integral_add hlin hsq, integral_add (integrable_const 1) hfi, hc] at he
    simp only [integral_const, probReal_univ, one_smul, add_zero] at he
    unfold mgf
    simp only [one_mul]
    exact he.trans (by simpa only [add_comm] using Real.add_one_le_exp (∫ s, f s ^ 2 ∂P))
  have hsum_mgf (f : Fin n → S → ℝ) (hm : ∀ i, Measurable (f i))
      (hind : iIndepFun f P) (hb : ∀ i, ∀ᵐ s ∂P, |f i s| ≤ 1)
      (hc : ∀ i, (∫ s, f i s ∂P) = 0)
      (hVf : (∑ i ∈ I, ∫ s, f i s ^ 2 ∂P) ≤ 2 * L) :
      (∫ s, Real.exp (∑ i ∈ I, f i s) ∂P) ≤ Real.exp (2 * L) := by
    have he : (∫ s, Real.exp (∑ i ∈ I, f i s) ∂P) = mgf (∑ i ∈ I, f i) P 1 := by
      simp only [mgf, one_mul, Finset.sum_apply]
    rw [he, hind.mgf_sum hm]
    calc
      _ ≤ ∏ i ∈ I, Real.exp (∫ s, f i s ^ 2 ∂P) := by
        apply Finset.prod_le_prod
        · intro i _
          exact integral_nonneg (fun s => (Real.exp_pos _).le)
        · intro i _
          exact hsingle (f i) (hm i) (hb i) (hc i)
      _ ≤ Real.exp (2 * L) := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hVf
  have hpos (j k : J) : (∫ s, Real.exp (U j k s) ∂P) ≤ Real.exp (2 * L) := by
    exact hsum_mgf (X j k) (hXm j k) (hXind j k)
      (fun i => (hXb i).mono (fun s hs => hs j k)) (hXcenter j k) (hV j k)
  have hneg (j k : J) : (∫ s, Real.exp (-U j k s) ∂P) ≤ Real.exp (2 * L) := by
    have hi : iIndepFun (fun i s => -X j k i s) P :=
      (hXind j k).comp (fun _ (x : ℝ) => -x) (fun _ => measurable_id.neg)
    have hh := hsum_mgf (fun i s => -X j k i s) (fun i => (hXm j k i).neg) hi
      (fun i => (hXb i).mono (fun s hs => by simpa using hs j k))
      (fun i => by rw [integral_neg, hXcenter, neg_zero])
      (by simpa only [neg_sq] using hV j k)
    simpa only [U, Finset.sum_neg_distrib] using hh
  let G : (J × J) → S → ℝ := fun jk s => Real.exp (U jk.1 jk.2 s) + Real.exp (-U jk.1 jk.2 s)
  have hGi (jk : J × J) : Integrable (G jk) P := by
    have hb : ∀ᵐ s ∂P, |U jk.1 jk.2 s| ≤ (I.card : ℝ) := hUb.mono (fun s hs => hs jk.1 jk.2)
    exact (hexp_int_bound _ (hUm jk.1 jk.2) _ hb).add
      (hexp_int_bound _ (hUm jk.1 jk.2).neg _ (by simpa only [abs_neg] using hb))
  have hG0 (s : S) (jk : J × J) : 0 ≤ G jk s := by
    dsimp [G]
    positivity
  have hGint (jk : J × J) : (∫ s, G jk s ∂P) ≤ 2 * Real.exp (2 * L) := by
    have hb : ∀ᵐ s ∂P, |U jk.1 jk.2 s| ≤ (I.card : ℝ) := hUb.mono (fun s hs => hs jk.1 jk.2)
    dsimp only [G]
    rw [integral_add (hexp_int_bound _ (hUm jk.1 jk.2) _ hb)
      (hexp_int_bound _ (hUm jk.1 jk.2).neg _ (by simpa only [abs_neg] using hb))]
    linarith [hpos jk.1 jk.2, hneg jk.1 jk.2]
  have hpoint (s : S) : Z s ≤ 6 * L + Real.exp (-6 * L) * ∑ jk : J × J, G jk s := by
    apply ciSup_le
    intro jk
    have heq : |v s jk.1 + v s jk.2| / a jk.1 jk.2 = |U jk.1 jk.2 s| := by
      rw [hU_id, abs_div, abs_of_pos (ha jk.1 jk.2)]
    rw [heq]
    have h := Real.add_one_le_exp (|U jk.1 jk.2 s| - 6 * L)
    have hE : Real.exp (|U jk.1 jk.2 s|) ≤ G jk s := by
      dsimp only [G]
      rcases le_total 0 (U jk.1 jk.2 s) with hn | hn
      · rw [abs_of_nonneg hn]; linarith [Real.exp_pos (-U jk.1 jk.2 s)]
      · rw [abs_of_nonpos hn]; linarith [Real.exp_pos (U jk.1 jk.2 s)]
    calc
      _ ≤ 6 * L + Real.exp (|U jk.1 jk.2 s| - 6 * L) := by linarith
      _ = 6 * L + Real.exp (-6 * L) * Real.exp (|U jk.1 jk.2 s|) := by
        rw [sub_eq_add_neg, Real.exp_add]; ring_nf
      _ ≤ _ := by
        apply add_le_add_right
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact hE.trans (Finset.single_le_sum (fun x _ => hG0 s x) (Finset.mem_univ jk))
  have hsumGi : Integrable (fun s => ∑ jk : J × J, G jk s) P :=
    integrable_finset_sum _ (fun jk _ => hGi jk)
  have hEbound : (∫ s, Z s ∂P) ≤ 6 * L + Real.exp (-6 * L) *
      ((p : ℝ) + p)^2 * (2 * Real.exp (2 * L)) := by
    have hmono : (∫ s, Z s ∂P) ≤ ∫ s, (6 * L + Real.exp (-6 * L) * ∑ jk : J × J, G jk s) ∂P :=
      integral_mono_ae hZi ((integrable_const _).add (hsumGi.const_mul _))
        (Filter.Eventually.of_forall hpoint)
    have hi : Integrable (fun s => Real.exp (-6 * L) * ∑ jk : J × J, G jk s) P :=
      hsumGi.const_mul _
    rw [integral_add (integrable_const (6 * L)) hi,
      integral_const_mul (Real.exp (-6 * L)) (fun s => ∑ jk : J × J, G jk s),
      integral_finset_sum Finset.univ (fun jk _ => hGi jk)] at hmono
    simp only [integral_const, probReal_univ, one_smul] at hmono
    apply hmono.trans
    have hs : (∑ jk : J × J, ∫ s, G jk s ∂P) ≤
        (((p : ℝ) + p)^2) * (2 * Real.exp (2 * L)) := by
      calc
        _ ≤ ∑ _jk : J × J, 2 * Real.exp (2 * L) := Finset.sum_le_sum (fun jk _ => hGint jk)
        _ = _ := by simp [J, Fintype.card_prod, Nat.cast_add, Nat.cast_mul, pow_two]
    calc
      _ ≤ 6 * L + Real.exp (-6 * L) * (((p : ℝ) + p)^2 * (2 * Real.exp (2 * L))) := by
        gcongr
      _ = _ := by ring
  have hp_pos : (0 : ℝ) < p := by linarith
  have hEL : Real.exp L = Real.exp 1 * (p : ℝ) := Real.exp_log (mul_pos (Real.exp_pos _) hp_pos)
  have he4 : 8 ≤ Real.exp (4 : ℝ) := by
    have he1 : 2 ≤ Real.exp (1 : ℝ) := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he' : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by
      simpa using Real.exp_nat_mul (1 : ℝ) 4
    rw [he']
    calc
      (8 : ℝ) ≤ 2 ^ 4 := by norm_num
      _ ≤ _ := by gcongr
  have hterm : Real.exp (-6 * L) * ((p : ℝ) + p)^2 * (2 * Real.exp (2 * L)) ≤ 1 := by
    have heq : Real.exp (-6 * L) * ((p : ℝ) + p)^2 * (2 * Real.exp (2 * L)) =
        8 * (p : ℝ)^2 * Real.exp (-(4 * L)) := by
      have he : Real.exp (-(4 * L)) = Real.exp (-6 * L) * Real.exp (2 * L) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [he]
      ring
    rw [heq, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), one_mul]
    have he : Real.exp (4 * L) = Real.exp (4 : ℝ) * (p : ℝ)^4 := by
      calc
        _ = Real.exp L ^ 4 := by simpa using Real.exp_nat_mul L 4
        _ = _ := by
          rw [hEL, mul_pow]
          congr 1
          simpa using (Real.exp_nat_mul (1 : ℝ) 4).symm
    rw [he]
    have hp2 : (1 : ℝ) ≤ (p : ℝ)^2 := by nlinarith
    have hp4 : (p : ℝ)^2 ≤ (p : ℝ)^4 := by nlinarith [sq_nonneg ((p : ℝ)^2 - 1)]
    exact mul_le_mul he4 hp4 (sq_nonneg _) (Real.exp_pos _).le
  exact ⟨hZnonneg, hZF, hZi, hEbound.trans (by linarith),
    fun s j k => (div_le_iff₀ (ha j k)).mp (hleZ s j k)⟩
  /- @proof-region region.target-node.session.84026fa7137dd316 end -/

end Statlib.Imported

