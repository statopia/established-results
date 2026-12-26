import Lean
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Vocabulary
import ProverJobs.job_paper_d5a89b5e7d314643be300b43f4c1088d.Base

namespace PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d5a89b5e7d314643be300b43f4c1088d.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem strict_lattice_hoeffding_tail_4767d7e8 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (Y : Fin n → Ω → ℝ) (X : Fin n → Ω → Fin d → ℝ) (betaStar : Fin d → ℝ)
    (hY : ∀ i, Measurable (Y i)) (hX : ∀ i, Measurable (X i))
    (hiid : iIndepFun (fun i ω => (Y i ω, X i ω)) μ)
    (tau t : ℝ) (htau : 0 < tau) (ht : 0 < t),
    MeasurableSet {ω : Ω |
        (n : ℝ)⁻¹ * (∑ i : Fin n,
            (if |resid (Y i ω) (X i ω) betaStar| > tau / 2 then (1 : ℝ) else 0))
          > (n : ℝ)⁻¹ * (∑ i : Fin n,
              μ.real {ω' : Ω | |resid (Y i ω') (X i ω') betaStar| > tau / 2})
            + Real.sqrt (t / (2 * (n : ℝ)))} ∧
      μ.real {ω : Ω |
        (n : ℝ)⁻¹ * (∑ i : Fin n,
            (if |resid (Y i ω) (X i ω) betaStar| > tau / 2 then (1 : ℝ) else 0))
          > (n : ℝ)⁻¹ * (∑ i : Fin n,
              μ.real {ω' : Ω | |resid (Y i ω') (X i ω') betaStar| > tau / 2})
            + Real.sqrt (t / (2 * (n : ℝ)))} < Real.exp (-t) := by
  /- @proof-region region.target-node.session.210836542cfaa988 begin -/
  intro Ω _ μ _ n d hn hd Y X betaStar hY hX hiid tau t htau ht
  let eps : Fin n → Ω → ℝ :=
    fun i ω => resid (Y i ω) (X i ω) betaStar
  let Z : Fin n → Ω → ℝ :=
    fun i ω => if |eps i ω| > tau / 2 then (1 : ℝ) else 0
  let p : Fin n → ℝ :=
    fun i => μ.real {ω : Ω | |eps i ω| > tau / 2}
  let barp : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, p i
  let barZ : Ω → ℝ := fun ω => (n : ℝ)⁻¹ * ∑ i : Fin n, Z i ω
  let z : ℝ := Real.sqrt (t / (2 * (n : ℝ)))
  let T : Set Ω := {ω : Ω | barZ ω > barp + z}
  change MeasurableSet T ∧ μ.real T < Real.exp (-t)
  have hdot (i : Fin n) : Measurable (fun ω : Ω => dotProduct (X i ω) betaStar) := by
    unfold dotProduct
    exact Finset.measurable_sum Finset.univ
      (fun j _ => ((measurable_pi_apply j).comp (hX i)).mul_const (betaStar j))
  have heps (i : Fin n) : Measurable (eps i) := by
    simpa [eps, resid] using (hY i).sub (hdot i)
  have hAset (i : Fin n) : MeasurableSet {ω : Ω | |eps i ω| > tau / 2} :=
    measurableSet_lt measurable_const (heps i).abs
  have hZind (i : Fin n) :
      Z i = ({ω : Ω | |eps i ω| > tau / 2}).indicator (fun _ : Ω => (1 : ℝ)) := by
    funext ω
    simp [Z, Set.indicator]
  have hZmeas (i : Fin n) : Measurable (Z i) := by
    rw [hZind i]
    exact measurable_const.indicator (hAset i)
  have hsumZ : Measurable (fun ω : Ω => ∑ i : Fin n, Z i ω) :=
    Finset.measurable_sum Finset.univ (fun i _ => hZmeas i)
  have hbarZ : Measurable barZ := by
    unfold barZ
    exact measurable_const.mul hsumZ
  have hTmeas : MeasurableSet T := by
    simpa [T] using measurableSet_lt measurable_const hbarZ
  have hintZ (i : Fin n) : Integrable (Z i) μ := by
    rw [hZind i]
    exact (integrable_const (1 : ℝ)).indicator (hAset i)
  have hIntZ (i : Fin n) : ∫ ω, Z i ω ∂μ = p i := by
    rw [hZind i]
    rw [integral_indicator_const (1 : ℝ) (hAset i)]
    simp [p]
  let W : Fin n → Ω → ℝ := fun i ω => Z i ω - p i
  have hIntW (i : Fin n) : ∫ ω, W i ω ∂μ = 0 := by
    simp only [W]
    rw [integral_sub (hintZ i) (integrable_const (p i))]
    rw [hIntZ i, integral_const]
    simp
  let g : Fin n → ℝ × (Fin d → ℝ) → ℝ :=
    fun _ q => if |resid q.1 q.2 betaStar| > tau / 2 then (1 : ℝ) else 0
  have hgmeas (i : Fin n) : Measurable (g i) := by
    have hdot2 : Measurable (fun q : ℝ × (Fin d → ℝ) => dotProduct q.2 betaStar) := by
      unfold dotProduct
      refine Finset.measurable_sum Finset.univ ?_
      intro j _
      have hcoord : Measurable (fun q : ℝ × (Fin d → ℝ) => q.2 j) := by
        simpa [Function.comp] using (measurable_pi_apply j).comp measurable_snd
      exact hcoord.mul_const (betaStar j)
    have hres2 : Measurable (fun q : ℝ × (Fin d → ℝ) => resid q.1 q.2 betaStar) := by
      simpa [resid] using measurable_fst.sub hdot2
    have hset2 :
        MeasurableSet {q : ℝ × (Fin d → ℝ) | |resid q.1 q.2 betaStar| > tau / 2} :=
      measurableSet_lt measurable_const hres2.abs
    have hgind :
        g i = ({q : ℝ × (Fin d → ℝ) | |resid q.1 q.2 betaStar| > tau / 2}).indicator
          (fun _ : ℝ × (Fin d → ℝ) => (1 : ℝ)) := by
      funext q
      simp [g, Set.indicator]
    rw [hgind]
    exact measurable_const.indicator hset2
  have hZpair (i : Fin n) (ω : Ω) : Z i ω = g i (Y i ω, X i ω) := by
    simp [Z, g, eps]
  have hiidZ : iIndepFun Z μ := by
    have hcomp := hiid.comp g hgmeas
    simpa [Function.comp, hZpair] using hcomp
  let shift : Fin n → ℝ → ℝ := fun i x => x - p i
  have hshiftmeas (i : Fin n) : Measurable (shift i) := measurable_id.sub measurable_const
  have hiidW : iIndepFun W μ := by
    have hcomp := hiidZ.comp shift hshiftmeas
    simpa [Function.comp, W, shift] using hcomp
  have hbound (i : Fin n) :
      ∀ᵐ ω ∂μ, (-p i) ≤ W i ω ∧ W i ω ≤ 1 - p i := by
    filter_upwards with ω
    have hZ0 : 0 ≤ Z i ω := by
      by_cases h : |eps i ω| > tau / 2 <;> simp [Z, h]
    have hZ1 : Z i ω ≤ 1 := by
      by_cases h : |eps i ω| > tau / 2 <;> simp [Z, h]
    simp only [W]
    constructor <;> linarith
  have htail (w : ℝ) (hw : 0 < w) :
      μ.real {ω : Ω | w ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω} ≤
        Real.exp (-2 * (n : ℝ) * w ^ 2) := by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hnpos
    have hWmeas (i : Fin n) : Measurable (W i) := (hZmeas i).sub measurable_const
    have hH :=
      Statlib.StatFoundation.Concentration.ExponentialType.hoeffding_bounded_sum_meas_ge_le_exp
        μ n W (fun i => -p i) (fun i => 1 - p i) ((n : ℝ) * w)
        hiidW hWmeas hbound hIntW (mul_pos hnpos hw)
    have hden : (∑ i : Fin n, ((1 - p i) - (-p i)) ^ 2 : ℝ) = (n : ℝ) := by
      calc
        (∑ i : Fin n, ((1 - p i) - (-p i)) ^ 2 : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = (n : ℝ) := by simp
    have hexp :
        -(2 * ((n : ℝ) * w) ^ 2) / (n : ℝ) = -(2 * (n : ℝ) * w ^ 2) := by
      field_simp [hnne]
    have hevent :
        {ω : Ω | w ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω}
          = {ω : Ω | (n : ℝ) * w ≤ ∑ i : Fin n, W i ω} := by
      ext ω
      constructor
      · intro h
        calc
          (n : ℝ) * w ≤ (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, W i ω) :=
            mul_le_mul_of_nonneg_left h (le_of_lt hnpos)
          _ = ∑ i : Fin n, W i ω := by field_simp [hnne]
      · intro h
        calc
          w = (n : ℝ)⁻¹ * ((n : ℝ) * w) := by field_simp [hnne]
          _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω :=
            mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt hnpos))
    have hH' :
        μ {ω : Ω | w ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω} ≤
          ENNReal.ofReal (Real.exp (-(2 * (n : ℝ) * w ^ 2))) := by
      simpa [hevent, hden, hexp] using hH
    rw [MeasureTheory.measureReal_def]
    have hltop : μ {ω : Ω | w ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω} ≠ ⊤ :=
      measure_ne_top μ _
    have hreal :
        (μ {ω : Ω | w ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω}).toReal ≤
          (ENNReal.ofReal (Real.exp (-(2 * (n : ℝ) * w ^ 2)))).toReal :=
      (ENNReal.toReal_le_toReal hltop (by simp)).mpr hH'
    simpa [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))] using hreal
  let k : Ω → ℕ :=
    fun ω => ∑ i : Fin n, if |eps i ω| > tau / 2 then (1 : ℕ) else 0
  have hk_sum (ω : Ω) : (k ω : ℝ) = ∑ i : Fin n, Z i ω := by
    simp [k, Z, Nat.cast_sum]
  have hbarZ_eq (ω : Ω) : barZ ω = (k ω : ℝ) / (n : ℝ) := by
    simp only [barZ, div_eq_inv_mul]
    rw [← hk_sum ω]
  have hk_le (ω : Ω) : k ω ≤ n := by
    simp only [k]
    calc
      (∑ i : Fin n, if |eps i ω| > tau / 2 then (1 : ℕ) else 0)
          ≤ ∑ _ : Fin n, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> simp
      _ = n := by simp
  have hbarZ_le_one (ω : Ω) : barZ ω ≤ 1 := by
    have hkR : (k ω : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_le ω
    rw [hbarZ_eq ω]
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hnpos]
    simpa using hkR
  let kstar : ℤ := Int.floor ((n : ℝ) * (barp + z)) + 1
  let wstar : ℝ := (kstar : ℝ) / (n : ℝ) - barp
  have hkstar_gt : (n : ℝ) * (barp + z) < (kstar : ℝ) := by
    have h := Int.lt_floor_add_one ((n : ℝ) * (barp + z))
    simpa [kstar, Int.cast_add, Int.cast_one] using h
  have hz_pos : 0 < z := by
    simp only [z]
    exact Real.sqrt_pos.mpr (div_pos ht (mul_pos (by norm_num) (Nat.cast_pos.mpr hn)))
  have hwstar_gt_z : z < wstar := by
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hdiv : barp + z < (kstar : ℝ) / (n : ℝ) := by
      rw [lt_div_iff₀ hnpos]
      have hcomm : (barp + z) * (n : ℝ) = (n : ℝ) * (barp + z) := mul_comm _ _
      linarith
    simp only [wstar]
    linarith
  have hwstar_pos : 0 < wstar := lt_trans hz_pos hwstar_gt_z
  have hz_sq : 2 * (n : ℝ) * z ^ 2 = t := by
    simp only [z]
    rw [Real.sq_sqrt]
    · have hnne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      field_simp [hnne]
    · positivity
  have havgW (ω : Ω) :
      (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω = barZ ω - barp := by
    simp only [W, barZ, barp, Finset.sum_sub_distrib, mul_sub]
  have hmain : μ.real T < Real.exp (-t) := by
    by_cases hkcase : kstar ≤ (n : ℤ)
    · let E : Set Ω := {ω : Ω | wstar ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, W i ω}
      have hsub : T ⊆ E := by
        intro ω hω
        have hT' : barp + z < barZ ω := by simpa [T] using hω
        have hbarZk := hbarZ_eq ω
        rw [hbarZk] at hT'
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hk_gt : (n : ℝ) * (barp + z) < (k ω : ℝ) := by
          have h1 := (lt_div_iff₀ hnpos).mp hT'
          have hcomm : (barp + z) * (n : ℝ) = (n : ℝ) * (barp + z) := mul_comm _ _
          linarith
        have hfloor_lt : Int.floor ((n : ℝ) * (barp + z)) < (k ω : ℤ) :=
          (Int.floor_lt).mpr (by simpa using hk_gt)
        have hkge : kstar ≤ (k ω : ℤ) := by
          simp only [kstar]
          omega
        have hkgeR : (kstar : ℝ) ≤ (k ω : ℝ) := by exact_mod_cast hkge
        have hbarZ_ge : (kstar : ℝ) / (n : ℝ) ≤ barZ ω := by
          rw [hbarZk]
          exact div_le_div_of_nonneg_right hkgeR (le_of_lt hnpos)
        simp only [E, Set.mem_setOf_eq]
        rw [havgW ω]
        simp only [wstar]
        linarith
      have hμle : μ.real T ≤ μ.real E := measureReal_mono hsub
      have htailw := htail wstar hwstar_pos
      have hexp_lt : Real.exp (-2 * (n : ℝ) * wstar ^ 2) < Real.exp (-t) := by
        apply Real.exp_lt_exp.mpr
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsq : z ^ 2 < wstar ^ 2 := by nlinarith [hz_pos, hwstar_gt_z]
        have hmul : (n : ℝ) * z ^ 2 < (n : ℝ) * wstar ^ 2 :=
          mul_lt_mul_of_pos_left hsq hnpos
        nlinarith [hz_sq, hmul]
      exact lt_of_le_of_lt (le_trans hμle htailw) hexp_lt
    · have hnlt : (n : ℤ) < kstar := lt_of_not_ge hkcase
      have hfloor_ge : (n : ℤ) ≤ Int.floor ((n : ℝ) * (barp + z)) := by
        simp only [kstar] at hnlt
        omega
      have hr_ge_n : (n : ℝ) ≤ (n : ℝ) * (barp + z) := by
        have hcast : ((n : ℤ) : ℝ) ≤ (Int.floor ((n : ℝ) * (barp + z)) : ℝ) := by
          exact_mod_cast hfloor_ge
        have hfloorle : (Int.floor ((n : ℝ) * (barp + z)) : ℝ) ≤ (n : ℝ) * (barp + z) :=
          Int.floor_le _
        have h := le_trans hcast hfloorle
        simpa using h
      have hpz_ge_one : 1 ≤ barp + z := by
        have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hmul : (n : ℝ) * 1 ≤ (n : ℝ) * (barp + z) := by simpa using hr_ge_n
        exact (mul_le_mul_iff_of_pos_left hnpos).mp hmul
      have hTempty : T = ∅ := by
        ext ω
        simp only [T, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro _
        have h := hbarZ_le_one ω
        linarith
      have hzero : μ.real T = 0 := by
        rw [hTempty]
        simp
      rw [hzero]
      exact Real.exp_pos (-t)
  exact ⟨hTmeas, hmain⟩

  /- @proof-region region.target-node.session.210836542cfaa988 end -/

end Statlib.Imported

