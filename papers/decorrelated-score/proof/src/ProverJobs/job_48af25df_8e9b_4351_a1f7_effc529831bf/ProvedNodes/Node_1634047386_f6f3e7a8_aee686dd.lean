import Lean
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.Vocabulary
import ProverJobs.job_48af25df_8e9b_4351_a1f7_effc529831bf.Base

namespace PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScore314 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScore314))
open _root_.PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported.DecorrelatedScore314
open DecorrelatedScore314

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DecorrelatedScore314 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DecorrelatedScore314))
open _root_.PaperProofTasks.job_48af25df_8e9b_4351_a1f7_effc529831bf.Statlib.Imported.DecorrelatedScore314

set_option autoImplicit false in
theorem studentization_perturbation_f6f3e7a8 : ∀ {A : ℕ → Type*} [∀ n : ℕ, MeasurableSpace (A n)]
    (p s : ℕ → ℕ)
    (models : (n : ℕ) → Model n (p n) (A n))
    (hProb : ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n),
      IsProbabilityMeasure ((models n).jointLaw b.val))
    (hOracleMeas : ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n),
      Measurable ((models n).oracle b.val))
    (c : ℝ) (hc : 0 < c)
    (hInfoLower : ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n),
      c ≤ (models n).partialInfo b.val)
    (hCLT : UniformGaussian models s (fun n => (models n).oracle))
    (G : (n : ℕ) → (models n).Null (s n) → Set (Fin n → A n))
    (hG : ∀ eps : ℝ, 0 < eps → ∀ᶠ n : ℕ in atTop,
      ∀ b : (models n).Null (s n),
        (models n).jointLaw b.val (G n b)ᶜ ≤ ENNReal.ofReal eps)
    (r q : ℕ → ℝ≥0)
    (hr : Tendsto r atTop (𝓝 0)) (hq : Tendsto q atTop (𝓝 0))
    (hBounds : ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n),
      ∀ x : Fin n → A n, x ∈ G n b →
        |(models n).infoHat x - (models n).partialInfo b.val| ≤ (r n : ℝ) ∧
        |(models n).normalizedScore b.val x - (models n).oracle b.val x| ≤ (q n : ℝ)),
    ∃ delta : ℕ → ℝ, (∀ n : ℕ, 0 < delta n) ∧ Tendsto delta atTop (𝓝 0) ∧
      ∀ eps : ℝ, 0 < eps → ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n),
        (models n).jointLaw b.val
          {x : Fin n → A n | delta n ≤ |(models n).uHat x - (models n).normalizedScore b.val x|} ≤
            ENNReal.ofReal eps := by
  /- @proof-region region.target-node.session.bd57bd28f2515884 begin -/
  classical
  intro A hA p s models hProb hOracleMeas c hc hInfoLower hCLT G hBad r q hr hq hBounds
  let U := fun (n : ℕ) (b : (models n).Null (s n)) => (models n).normalizedScore b.val
  let Z := fun (n : ℕ) (b : (models n).Null (s n)) => (models n).oracle b.val
  let delta := fun n : ℕ => Real.sqrt (2 * (r n : ℝ) / c + 1 / ((n : ℝ) + 1))
  have harg : ∀ n : ℕ, 0 < 2 * (r n : ℝ) / c + 1 / ((n : ℝ) + 1) := by
    intro n
    positivity
  have hdpos : ∀ n, 0 < delta n := fun n => Real.sqrt_pos.2 (harg n)
  have hdsq (n : ℕ) : delta n ^ 2 = 2 * (r n : ℝ) / c + 1 / ((n : ℝ) + 1) :=
    Real.sq_sqrt (harg n).le
  have hr' : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    simpa using NNReal.continuous_coe.continuousAt.tendsto.comp hr
  have hq' : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 0) := by
    simpa using NNReal.continuous_coe.continuousAt.tendsto.comp hq
  have hdlim : Tendsto delta atTop (𝓝 0) := by
    have harglim : Tendsto (fun n : ℕ => 2 * (r n : ℝ) / c + 1 / ((n : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hr').div_const c).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [delta, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp harglim
  have hrsmall : ∀ᶠ n : ℕ in atTop, (r n : ℝ) < c / 2 :=
    hr'.eventually_lt tendsto_const_nhds (by positivity)
  have hqsmall : ∀ᶠ n : ℕ in atTop, (q n : ℝ) < 1 :=
    hq'.eventually_lt tendsto_const_nhds (by norm_num)
  have hperturb : ∀ᶠ n : ℕ in atTop, ∀ b : (models n).Null (s n),
      ∀ x ∈ G n b, |(models n).uHat x - U n b x| ≤ |U n b x| * (2 * (r n : ℝ) / c) := by
    filter_upwards [hrsmall, hInfoLower, hBounds] with n hn hJ hB
    intro b x hx
    let J := (models n).partialInfo b.val
    let H := (models n).infoHat x
    let a := Real.sqrt J
    let d := Real.sqrt H
    have hJc : c ≤ J := hJ b
    have hJpos : 0 < J := hc.trans_le hJc
    have herr : |H - J| ≤ (r n : ℝ) := (hB b x hx).1
    have hHc : c / 2 ≤ H := by
      linarith [(abs_le.mp herr).1]
    have hHpos : 0 < H := (by positivity : 0 < c / 2).trans_le hHc
    have ha : 0 < a := Real.sqrt_pos.2 hJpos
    have hd : 0 < d := Real.sqrt_pos.2 hHpos
    have ha2 : a ^ 2 = J := Real.sq_sqrt hJpos.le
    have hd2 : d ^ 2 = H := Real.sq_sqrt hHpos.le
    have hden : c / 2 ≤ (a + d) * d := by
      nlinarith [mul_nonneg ha.le hd.le]
    have heq : a / d - 1 = (J - H) / ((a + d) * d) := by
      have hapd : a + d ≠ 0 := (add_pos ha hd).ne'
      field_simp [hd.ne', hapd]
      nlinarith
    have hratio : |a / d - 1| ≤ 2 * (r n : ℝ) / c := by
      have hnum : |J - H| ≤ (r n : ℝ) := by simpa [abs_sub_comm] using herr
      calc
        |a / d - 1| = |J - H| / ((a + d) * d) := by
          rw [heq, abs_div, abs_of_pos (mul_pos (add_pos ha hd) hd)]
        _ ≤ |J - H| / (c / 2) := div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
        _ ≤ (r n : ℝ) / (c / 2) := by gcongr
        _ = 2 * (r n : ℝ) / c := by ring
    have hrepr : (models n).uHat x = U n b x * (a / d) := by
      change _ / d = _ / a * (a / d)
      field_simp [ha.ne', hd.ne']
    rw [hrepr, ← mul_sub_one, abs_mul]
    exact mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
  have hCDF (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop,
      ∀ (b : (models n).Null (s n)) (t : ℝ),
        |((models n).jointLaw b.val).real {x | Z n b x ≤ t} - normalCDF t| < e := by
    let err := fun (n : ℕ) (b : (models n).Null (s n)) (t : ℝ) =>
      |((models n).jointLaw b.val).real {x | Z n b x ≤ t} - normalCDF t|
    change Tendsto (fun n => ⨆ b, ⨆ t, err n b t) atTop (𝓝 0) at hCLT
    filter_upwards [hProb, hCLT.eventually_lt tendsto_const_nhds he] with n hp hn
    have hbnd (b : (models n).Null (s n)) (t : ℝ) : err n b t ≤ 1 := by
      letI := hp b
      have hP₀ : 0 ≤ ((models n).jointLaw b.val).real {x | Z n b x ≤ t} := measureReal_nonneg
      have hP₁ : ((models n).jointLaw b.val).real {x | Z n b x ≤ t} ≤ 1 := measureReal_le_one
      have hN₀ : 0 ≤ normalCDF t := cdf_nonneg _ _
      have hN₁ : normalCDF t ≤ 1 := cdf_le_one _ _
      apply abs_le.mpr
      constructor <;> linarith
    intro b t
    have ht : BddAbove (Set.range (err n b)) := ⟨1, by
      rintro _ ⟨u, rfl⟩
      exact hbnd b u⟩
    have hb : BddAbove (Set.range (fun b => ⨆ t, err n b t)) := ⟨1, by
      rintro _ ⟨b', rfl⟩
      exact ciSup_le (hbnd b')⟩
    exact ((le_ciSup ht t).trans (le_ciSup hb b)).trans_lt hn
  refine ⟨delta, hdpos, hdlim, ?_⟩
  intro eps heps
  let e := eps / 5
  have he : 0 < e := by dsimp [e]; positivity
  have hL : Tendsto normalCDF atBot (𝓝 0) := tendsto_cdf_atBot _
  have hR : Tendsto normalCDF atTop (𝓝 1) := tendsto_cdf_atTop _
  obtain ⟨L, hL⟩ := (hL.eventually_lt tendsto_const_nhds he).exists
  obtain ⟨R, hR⟩ := (tendsto_const_nhds.eventually_lt hR (show 1 - e < 1 by linarith)).exists
  let K : ℝ := |L| + |R| + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hdK : ∀ᶠ n : ℕ in atTop, delta n < 1 / K :=
    hdlim.eventually_lt tendsto_const_nhds (by positivity)
  filter_upwards [hBad e he, hProb, hOracleMeas, hBounds, hperturb, hqsmall, hdK, hCDF e he]
    with n hbad hprob hmeas hbnd hpert hq1 hdk hcdf
  intro b
  let μ := (models n).jointLaw b.val
  letI : IsProbabilityMeasure μ := hprob b
  let S : Set (Fin n → A n) := {x | Z n b x ≤ L}
  let T : Set (Fin n → A n) := {x | Z n b x ≤ R}ᶜ
  have hsub : {x | delta n ≤ |(models n).uHat x - U n b x|} ⊆ (G n b)ᶜ ∪ (S ∪ T) := by
    intro x hx
    by_contra hnot
    have hg : x ∈ G n b := by
      by_contra hg
      exact hnot (Or.inl hg)
    have hl : L < Z n b x := by
      by_contra! hl
      exact hnot (Or.inr (Or.inl hl))
    have hu : Z n b x ≤ R := by
      by_contra hu
      exact hnot (Or.inr (Or.inr hu))
    have hz : |Z n b x| ≤ |L| + |R| := by
      apply abs_le.mpr
      constructor <;> linarith [neg_abs_le L, le_abs_self R, abs_nonneg L, abs_nonneg R]
    have hU : |U n b x| ≤ K := calc
      _ = |(U n b x - Z n b x) + Z n b x| := by rw [sub_add_cancel]
      _ ≤ |U n b x - Z n b x| + |Z n b x| := abs_add_le _ _
      _ ≤ K := by linarith [(hbnd b x hg).2]
    have hKd : K * delta n < 1 := by
      have hh := (lt_div_iff₀ hK).mp hdk
      linarith only [hh]
    have hs : 2 * (r n : ℝ) / c < delta n ^ 2 := by
      rw [hdsq]
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hstrict : |(models n).uHat x - U n b x| < delta n := calc
      _ ≤ |U n b x| * (2 * (r n : ℝ) / c) := hpert b x hg
      _ ≤ K * (2 * (r n : ℝ) / c) := mul_le_mul_of_nonneg_right hU (by positivity)
      _ < K * delta n ^ 2 := mul_lt_mul_of_pos_left hs hK
      _ = (K * delta n) * delta n := by ring
      _ < 1 * delta n := mul_lt_mul_of_pos_right hKd (hdpos n)
      _ = delta n := one_mul _
    exact (not_lt_of_ge hx) hstrict
  have hS : μ.real S < 2 * e := by
    have hs := (abs_le.mp (hcdf b L).le).2
    change μ.real S - normalCDF L ≤ e at hs
    linarith
  have hT_eq : μ.real T = 1 - μ.real {x | Z n b x ≤ R} := by
    have hm : MeasurableSet {x | Z n b x ≤ R} := measurableSet_le (hmeas b) measurable_const
    change μ.real {x | Z n b x ≤ R}ᶜ = _
    rw [measureReal_compl hm, measureReal_univ_eq_one]
  have hT : μ.real T < 2 * e := by
    have ht := (abs_le.mp (hcdf b R).le).1
    change -e ≤ μ.real {x | Z n b x ≤ R} - normalCDF R at ht
    rw [hT_eq]
    linarith
  have hST : μ S + μ T ≤ ENNReal.ofReal (2 * e + 2 * e) := by
    rw [← ofReal_measureReal (measure_ne_top μ S), ← ofReal_measureReal (measure_ne_top μ T),
      ← ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (add_le_add hS.le hT.le)
  change μ {x | delta n ≤ |(models n).uHat x - U n b x|} ≤ ENNReal.ofReal eps
  calc
    _ ≤ μ ((G n b)ᶜ ∪ (S ∪ T)) := measure_mono hsub
    _ ≤ μ (G n b)ᶜ + μ (S ∪ T) := measure_union_le _ _
    _ ≤ μ (G n b)ᶜ + (μ S + μ T) := add_le_add le_rfl (measure_union_le S T)
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal (2 * e + 2 * e) := add_le_add (hbad b) hST
    _ = ENNReal.ofReal eps := by
      rw [← ENNReal.ofReal_add he.le (by positivity)]
      congr 1
      dsimp [e]
      ring
  /- @proof-region region.target-node.session.bd57bd28f2515884 end -/

end

end Statlib.Imported

