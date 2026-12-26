import Lean
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Vocabulary
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Base
import ProverJobs.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.ProvedNodes.Node_4215614517_a692dc75_6634928e

namespace PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403
open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_680368e7_aa2f_4e22_a6da_aae2f71a5403.Statlib.Imported

open scoped BigOperators NNReal
open Filter Topology MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem gaussian_column_elimination_056a3520 : ∀ (n : ℕ) (hn : 0 < n)
    (v r : ℝ≥0) (hv : 0 < v) (hr : 0 < r) (b : ℝ)
    (hb : b ^ 2 * (v : ℝ) ≤ (r : ℝ))
    (kappa ell w : ℝ) (hkappa : 0 < kappa) (hell : 0 < ell)
    (hwPos : 0 < w) (hwLt : w < 1)
    (f : LassoVec n → LassoVec n) (hf : Measurable f)
    (E : Set (LassoVec n)) (hE : MeasurableSet E)
    (hNorm : ∀ t : LassoVec n, t ∈ E →
      kappa ≤ Real.sqrt (∑ i : Fin n, (f t i) ^ 2)),
    let G (a : ℝ≥0) : Measure (LassoVec n) :=
      Measure.pi (fun _ : Fin n => gaussianReal 0 a)
    let rPrime : ℝ≥0 := r + Real.toNNReal (b ^ 2) * v
    let response (xz : LassoVec n × LassoVec n) : LassoVec n :=
      fun i => b * xz.1 i + xz.2 i
    let A : Set (LassoVec n × LassoVec n) :=
      {xz | let t := response xz
            let score := |∑ i : Fin n, xz.1 i * f t i|
            t ∈ E ∧ (1 - w) * ell ≤ score ∧ score ≤ ell}
    MeasurableSet A ∧
      ((G v).prod (G r)) A ≤
        ENNReal.ofReal (2 * ell * w / (kappa * Real.sqrt (Real.pi * (v : ℝ)))) *
          G rPrime E := by
  /- @proof-region region.target-node.session.f8a05b5259877e09 begin -/
  intro n hn v r hv hr b hb kappa ell w hkappa hell hwPos hwLt f hf E hE hNorm
  dsimp only
  let response : LassoVec n × LassoVec n → LassoVec n :=
    fun xz i => b * xz.1 i + xz.2 i
  let score : LassoVec n × LassoVec n → ℝ :=
    fun xz => |∑ i : Fin n, xz.1 i * f (response xz) i|
  let A : Set (LassoVec n × LassoVec n) :=
    {xz | response xz ∈ E ∧ (1 - w) * ell ≤ score xz ∧ score xz ≤ ell}
  change MeasurableSet A ∧ _
  have hresponse : Measurable response := by
    unfold response
    fun_prop
  have hscore : Measurable score := by
    unfold score
    fun_prop
  have hA : MeasurableSet A :=
    (hresponse hE).inter ((measurableSet_le measurable_const hscore).inter
      (measurableSet_le hscore measurable_const))
  refine ⟨hA, ?_⟩
  let G (s : ℝ≥0) : Measure (LassoVec n) :=
    Measure.pi (fun _ : Fin n => gaussianReal 0 s)
  let R : ℝ≥0 := r + Real.toNNReal (b ^ 2) * v
  let Q : ℝ≥0 := v * r / R
  let a : ℝ := b * (v : ℝ) / (R : ℝ)
  let H : ℝ := (1 - w) * ell
  let C : ENNReal := ENNReal.ofReal (2 * ell * w / (kappa * Real.sqrt (Real.pi * (v : ℝ))))
  change ((G v).prod (G r)) A ≤ C * G R E
  let transform : LassoVec n × LassoVec n → LassoVec n × LassoVec n :=
    fun xz => (fun i => xz.1 i - a * response xz i, response xz)
  let linearScore (tu : LassoVec n × LassoVec n) : ℝ :=
    ∑ i : Fin n, (tu.2 i + a * tu.1 i) * f tu.1 i
  let I : Set ℝ := {x | H ≤ |x| ∧ |x| ≤ ell}
  let B : Set (LassoVec n × LassoVec n) := {tu | tu.1 ∈ E ∧ linearScore tu ∈ I}
  have hI : MeasurableSet I :=
    (measurableSet_le measurable_const (by fun_prop : Measurable fun x : ℝ => |x|)).inter
      (measurableSet_le (by fun_prop : Measurable fun x : ℝ => |x|) measurable_const)
  have hlinear : Measurable linearScore := by
    unfold linearScore
    fun_prop
  have hB : MeasurableSet B := (measurable_fst hE).inter (hlinear hI)
  have htform : Measurable transform := by
    unfold transform
    fun_prop
  have htmap : Measure.map transform ((G v).prod (G r)) = (G Q).prod (G R) :=
    gaussian_residual_response_prod_map_a692dc75 n hn v r hv hr b
  have hpre : (Prod.swap ∘ transform) ⁻¹' B = A := by
    ext xz
    have heq : linearScore ((Prod.swap ∘ transform) xz) = ∑ i : Fin n, xz.1 i * f (response xz) i := by
      dsimp [linearScore, transform]
      congr 1
      funext i
      ring
    change (response xz ∈ E ∧ linearScore ((Prod.swap ∘ transform) xz) ∈ I) ↔ _
    rw [heq]
    rfl
  have hswap : (Prod.swap : LassoVec n × LassoVec n → _) ⁻¹' B |> MeasurableSet :=
    measurable_swap hB
  have hprod : ((G v).prod (G r)) A = ((G R).prod (G Q)) B := by
    rw [← Measure.prod_swap (μ := G Q) (ν := G R), Measure.map_apply measurable_swap hB,
      ← htmap, Measure.map_apply htform hswap, ← hpre]
    rfl
  rw [hprod, Measure.prod_apply hB]
  have hsection : ∀ t ∈ E, G Q ((fun u => linearScore (t,u)) ⁻¹' I) ≤ C := by
    intro t ht
    let c : LassoVec n := f t
    let L (u : LassoVec n) : ℝ := ∑ i : Fin n, u i * c i
    let m : ℝ := ∑ i : Fin n, (a * t i) * c i
    let W : ℝ≥0 := Q * ∑ i : Fin n, Real.toNNReal ((c i)^2)
    have hW : (W : ℝ) = (Q : ℝ) * ∑ i : Fin n, (c i)^2 := by
      simp [W, NNReal.coe_sum, sq_nonneg]
    have hL : Measurable L := by
      unfold L
      fun_prop
    have hcenter : Measure.map L (G Q) = gaussianReal 0 W := by
      letI : IsProbabilityMeasure (Measure.map L (G Q)) :=
        Measure.isProbabilityMeasure_map hL.aemeasurable
      apply Measure.ext_of_charFun
      funext s
      have hfac : ∀ u : LassoVec n,
          Complex.exp ((s : ℂ) * (L u : ℂ) * Complex.I) =
            ∏ i : Fin n, Complex.exp (((s * c i : ℝ) : ℂ) * (u i : ℂ) * Complex.I) := by
        intro u
        rw [← Complex.exp_sum]
        congr 1
        simp only [L, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      rw [charFun_apply_real, integral_map hL.aemeasurable (by fun_prop)]
      simp_rw [hfac]
      change (∫ u : LassoVec n, ∏ i : Fin n,
        Complex.exp (((s * c i : ℝ) : ℂ) * (u i : ℂ) * Complex.I)
        ∂Measure.pi (fun _ : Fin n => gaussianReal 0 Q)) = _
      rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) =>
        Complex.exp (((s * c i : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
      simp_rw [← charFun_apply_real, charFun_gaussianReal]
      rw [← Complex.exp_sum]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, hW, Complex.ofReal_mul,
        Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hshift : Measurable (fun x : ℝ => x + m) := by fun_prop
    have hmap : Measure.map (fun u => linearScore (t,u)) (G Q) = gaussianReal m W := by
      have hfun : (fun u => linearScore (t,u)) = (fun x : ℝ => x + m) ∘ L := by
        funext u
        simp only [linearScore, Function.comp_apply, L, m, c, add_mul, Finset.sum_add_distrib]
      rw [hfun, ← Measure.map_map hshift hL, hcenter, gaussianReal_map_add_const, zero_add]
    have hscore_t : Measurable (fun u => linearScore (t,u)) :=
      hlinear.comp (by fun_prop : Measurable (fun u : LassoVec n => (t,u)))
    rw [← Measure.map_apply hscore_t hI, hmap]
    have hvR : 0 < (v : ℝ) := by exact_mod_cast hv
    have hrR : 0 < (r : ℝ) := by exact_mod_cast hr
    have hRrepr : (R : ℝ) = (r : ℝ) + b^2 * (v : ℝ) := by
      simp [R, sq_nonneg]
    have hRpos : 0 < (R : ℝ) := by
      rw [hRrepr]
      positivity
    have hRle : (R : ℝ) ≤ 2 * (r : ℝ) := by linarith [hRrepr]
    have hQle : (v : ℝ) / 2 ≤ (Q : ℝ) := by
      simp only [Q, NNReal.coe_div, NNReal.coe_mul]
      apply (le_div_iff₀ hRpos).2
      calc
        (v : ℝ) / 2 * (R : ℝ) ≤ (v : ℝ) / 2 * (2 * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left hRle (by positivity)
        _ = (v : ℝ) * (r : ℝ) := by ring
    have hsum : 0 ≤ ∑ i : Fin n, (c i)^2 := by positivity
    have hnrm : kappa ≤ Real.sqrt (∑ i : Fin n, (c i)^2) := hNorm t ht
    have hsq : kappa^2 ≤ ∑ i : Fin n, (c i)^2 := by
      nlinarith [Real.sq_sqrt hsum, Real.sqrt_nonneg (∑ i : Fin n, (c i)^2)]
    have hWle : (v : ℝ) / 2 * kappa^2 ≤ (W : ℝ) := by
      rw [hW]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
        (mul_le_mul_of_nonneg_right hQle hsum)
    have hWpos : 0 < (W : ℝ) := lt_of_lt_of_le (by positivity) hWle
    have hWne : W ≠ 0 := by
      intro h
      simp [h] at hWpos
    let d : ℝ := kappa * Real.sqrt (Real.pi * (v : ℝ))
    have hd : 0 < d := by unfold d; positivity
    have hdle : d ≤ Real.sqrt (2 * Real.pi * (W : ℝ)) := by
      have harg : kappa^2 * (Real.pi * (v : ℝ)) ≤ 2 * Real.pi * (W : ℝ) := by
        calc
          kappa^2 * (Real.pi * (v : ℝ)) = 2 * Real.pi * ((v : ℝ) / 2 * kappa^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hWle (by positivity)
      have hs := Real.sqrt_le_sqrt harg
      rw [Real.sqrt_mul (sq_nonneg kappa), Real.sqrt_sq hkappa.le] at hs
      exact hs
    have hpdf : ∀ x, gaussianPDF m W x ≤ ENNReal.ofReal d⁻¹ := by
      intro x
      rw [gaussianPDF_def, gaussianPDFReal_def]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-(x - m)^2 / (2 * (W : ℝ))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [sq_nonneg (x - m)]) (by positivity))
      calc
        _ ≤ (Real.sqrt (2 * Real.pi * (W : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left he (by positivity)
        _ ≤ d⁻¹ := by simpa only [mul_one] using inv_anti₀ hd hdle
    have hinterval : ∀ x y : ℝ, gaussianReal m W (Set.Icc x y) ≤
        ENNReal.ofReal d⁻¹ * ENNReal.ofReal (y - x) := by
      intro x y
      rw [gaussianReal_apply m hWne]
      calc
        _ ≤ ∫⁻ _ in Set.Icc x y, ENNReal.ofReal d⁻¹ := lintegral_mono hpdf
        _ = _ := by rw [lintegral_const]; simp [Real.volume_Icc]
    have hsub : I ⊆ Set.Icc H ell ∪ Set.Icc (-ell) (-H) := by
      intro x hx
      change H ≤ |x| ∧ |x| ≤ ell at hx
      obtain ⟨hx1, hx2⟩ := abs_le.mp hx.2
      rcases le_abs.mp hx.1 with hp | hn
      · exact Or.inl ⟨hp, hx2⟩
      · exact Or.inr ⟨hx1, by linarith⟩
    have hwidth : ell - H = ell * w := by unfold H; ring
    have hwidth' : -H - -ell = ell * w := by linarith [hwidth]
    calc
      gaussianReal m W I ≤ gaussianReal m W (Set.Icc H ell ∪ Set.Icc (-ell) (-H)) :=
        measure_mono hsub
      _ ≤ gaussianReal m W (Set.Icc H ell) + gaussianReal m W (Set.Icc (-ell) (-H)) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal d⁻¹ * ENNReal.ofReal (ell - H) +
          ENNReal.ofReal d⁻¹ * ENNReal.ofReal (-H - -ell) :=
        add_le_add (hinterval H ell) (hinterval (-ell) (-H))
      _ = C := by
        rw [hwidth, hwidth', ← mul_add, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        unfold C d
        congr 1
        ring
  calc
    (∫⁻ t, G Q (Prod.mk t ⁻¹' B) ∂G R) ≤ ∫⁻ t, E.indicator (fun _ => C) t ∂G R := by
      apply lintegral_mono
      intro t
      change G Q (Prod.mk t ⁻¹' B) ≤ E.indicator (fun _ => C) t
      by_cases ht : t ∈ E
      · rw [Set.indicator_of_mem ht]
        have heq : Prod.mk t ⁻¹' B = (fun u => linearScore (t,u)) ⁻¹' I := by
          ext u
          change (t ∈ E ∧ _) ↔ _
          simp [ht]
        rw [heq]
        exact hsection t ht
      · rw [Set.indicator_of_notMem ht]
        have heq : Prod.mk t ⁻¹' B = ∅ := by
          ext u
          change (t ∈ E ∧ _) ↔ u ∈ (∅ : Set (LassoVec n))
          simp [ht]
        simp [heq]
    _ = C * G R E := by rw [lintegral_indicator hE, lintegral_const]; simp
  /- @proof-region region.target-node.session.f8a05b5259877e09 end -/

end

end Statlib.Imported

