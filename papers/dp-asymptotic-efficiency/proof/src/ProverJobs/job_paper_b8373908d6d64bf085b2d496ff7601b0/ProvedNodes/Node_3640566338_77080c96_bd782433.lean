import Lean
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Vocabulary
import ProverJobs.job_paper_b8373908d6d64bf085b2d496ff7601b0.Base

namespace PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison
open FrozenComparison

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.FrozenComparison then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.FrozenComparison))
open _root_.PaperProofTasks.job_paper_b8373908d6d64bf085b2d496ff7601b0.Statlib.Imported.FrozenComparison

set_option autoImplicit false in
theorem product_tv_of_hellinger_77080c96 : ∀ {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (mu : Measure X) (a b : X → ℝ)
    (ha : FrozenComparison.HasDensity P mu a)
    (hb : FrozenComparison.HasDensity Q mu b),
    ∀ n : ℕ,
      FrozenComparison.totalVariation
        (Measure.pi (fun _ : Fin n => P))
        (Measure.pi (fun _ : Fin n => Q)) ≤
      Real.sqrt (n : ℝ) *
        (eLpNorm (fun x : X => Real.sqrt (a x) - Real.sqrt (b x)) 2 mu).toReal := by
  /- @proof-region region.target-node.session.5b461357b3659bab begin -/
  classical
  intro X m P Q hP hQ mu a b ha hb n
  obtain ⟨hma, hna, hPa⟩ := ha
  obtain ⟨hmb, hnb, hQb⟩ := hb
  have hpow : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 →
      ∀ k : ℕ, 1 - r ^ k ≤ (k : ℝ) * (1 - r) := by
    intro r hr hr' k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h₁ : r ^ k ≤ 1 := pow_le_one₀ hr hr'
      have h₂ := mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hr')
      nlinarith only [ih, h₂]
  let u : X → ℝ := fun x => Real.sqrt (a x)
  let v : X → ℝ := fun x => Real.sqrt (b x)
  have hmu : Measurable u := by dsimp [u]; fun_prop
  have hmv : Measurable v := by dsimp [v]; fun_prop
  have hu (x : X) : 0 ≤ u x := Real.sqrt_nonneg _
  have hv (x : X) : 0 ≤ v x := Real.sqrt_nonneg _
  have hPu : P = mu.withDensity (fun x => ENNReal.ofReal (u x ^ 2)) := by
    have h : (fun x => ENNReal.ofReal (u x ^ 2)) =ᵐ[mu]
        (fun x => ENNReal.ofReal (a x)) := by
      filter_upwards [hna] with x hx
      simp only [u, Real.sq_sqrt hx]
    rw [hPa]
    exact withDensity_congr_ae h.symm
  have hQv : Q = mu.withDensity (fun x => ENNReal.ofReal (v x ^ 2)) := by
    have h : (fun x => ENNReal.ofReal (v x ^ 2)) =ᵐ[mu]
        (fun x => ENNReal.ofReal (b x)) := by
      filter_upwards [hnb] with x hx
      simp only [v, Real.sq_sqrt hx]
    rw [hQb]
    exact withDensity_congr_ae h.symm
  have hunit (f : X → ℝ) (hm : Measurable f)
      (R : Measure X) [IsProbabilityMeasure R]
      (hR : R = mu.withDensity (fun x => ENNReal.ofReal (f x ^ 2))) :
      MemLp f 2 mu ∧ (∫ x, f x ^ 2 ∂mu) = 1 := by
    have hi : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂mu) = 1 := by
      have he := withDensity_apply (μ := mu) (fun x => ENNReal.ofReal (f x ^ 2))
        MeasurableSet.univ
      rw [← hR, measure_univ] at he
      simpa using he.symm
    have hm' : Measurable (fun x => f x ^ 2) := by fun_prop
    have hn' : 0 ≤ᶠ[ae mu] (fun x => f x ^ 2) :=
      Eventually.of_forall (fun x => sq_nonneg (f x))
    constructor
    · apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
      exact ⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn').2 (by simp [hi])⟩
    · rw [integral_eq_lintegral_of_nonneg_ae hn' hm'.aestronglyMeasurable, hi]
      simp
  obtain ⟨hlu, hiu⟩ := hunit u hmu P hPu
  obtain ⟨hlv, hiv⟩ := hunit v hmv Q hQv
  let w : X → ℝ := fun x => u x ^ 2 + v x ^ 2
  have hmw : Measurable w := by dsimp [w]; fun_prop
  have hiw : Integrable w mu :=
    ((memLp_two_iff_integrable_sq hmu.aestronglyMeasurable).1 hlu).add
      ((memLp_two_iff_integrable_sq hmv.aestronglyMeasurable).1 hlv)
  let S : Set X := {x | 0 < w x}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hmw
  have hzero {x : X} (hx : x ∉ S) : u x = 0 ∧ v x = 0 := by
    change ¬ 0 < w x at hx
    have hwx := le_of_not_gt hx
    dsimp [w] at hwx
    constructor <;> nlinarith [sq_nonneg (u x), sq_nonneg (v x), hu x, hv x]
  let nu := mu.restrict S
  haveI hnu : SigmaFinite nu := by
    let t : ℕ → Set X := fun k => {x | (1 : ℝ) / ((k : ℝ) + 1) ≤ w x}
    have hfin : ∀ k, nu (t k) < ⊤ := by
      intro k
      let e : ℝ := 1 / ((k : ℝ) + 1)
      have he : 0 < e := by dsimp [e]; positivity
      have hmt : MeasurableSet (t k) := measurableSet_le measurable_const hmw
      have hme : Measurable (fun x => ENNReal.ofReal (w x)) := by fun_prop
      have hf : (∫⁻ x, ENNReal.ofReal (w x) ∂mu) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x =>
          add_nonneg (sq_nonneg (u x)) (sq_nonneg (v x))))).1 hiw.2
      calc
        nu (t k) ≤ mu {x | ENNReal.ofReal e ≤ ENNReal.ofReal (w x)} := by
          rw [show nu = mu.restrict S from rfl, Measure.restrict_apply hmt]
          exact measure_mono (fun x hx => ENNReal.ofReal_le_ofReal hx.1)
        _ ≤ (∫⁻ x, ENNReal.ofReal (w x) ∂mu) / ENNReal.ofReal e :=
          meas_ge_le_lintegral_div hme.aemeasurable
            (ε := ENNReal.ofReal e) (by positivity) (by simp)
        _ < ⊤ := ENNReal.div_lt_top hf.ne (by positivity)
    apply Measure.sigmaFinite_of_countable (S := insert Sᶜ (Set.range t))
    · exact (Set.countable_range t).insert _
    · intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl | ⟨k, rfl⟩
      · simp [nu, Measure.restrict_apply hS.compl]
      · exact hfin k
    · ext x
      simp only [Set.mem_sUnion, Set.mem_insert_iff, Set.mem_range, Set.mem_univ, iff_true]
      by_cases hx : x ∈ S
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < w x from hx)
        exact ⟨t k, Or.inr ⟨k, rfl⟩, hk.le⟩
      · exact ⟨Sᶜ, Or.inl rfl, hx⟩
  have hkeep (g : X → ℝ) (hg : ∀ x ∉ S, g x = 0) :
      (∫ x, g x ∂nu) = ∫ x, g x ∂mu := by
    rw [show nu = mu.restrict S from rfl, ← integral_indicator hS]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ S <;> simp [hx, hg]
  have hreal {Y : Type _} [MeasurableSpace Y] {m' : Measure Y}
      {R : Measure Y} {f : Y → ℝ} (hm : Measurable f)
      (hR : R = m'.withDensity (fun x => ENNReal.ofReal (f x ^ 2)))
      {A : Set Y} (hA : MeasurableSet A) : R.real A = ∫ x in A, f x ^ 2 ∂m' := by
    have hm' : Measurable (fun x => f x ^ 2) := by fun_prop
    rw [measureReal_def, hR, withDensity_apply _ hA,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun x => sq_nonneg (f x))) hm'.aestronglyMeasurable]
  let nuN := Measure.pi (fun _ : Fin n => nu)
  have hproduct (f : X → ℝ) (hf : Measurable f) (hlf : MemLp f 2 mu)
      (hfzero : ∀ x ∉ S, f x = 0) (R : Measure X) [IsProbabilityMeasure R]
      (hR : R = mu.withDensity (fun x => ENNReal.ofReal (f x ^ 2))) :
      Measure.pi (fun _ : Fin n => R) =
        nuN.withDensity (fun x => ENNReal.ofReal ((∏ i : Fin n, f (x i)) ^ 2)) := by
    have hil : Integrable (fun x => f x ^ 2) nu :=
      (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1
        (hlf.mono_measure Measure.restrict_le_self)
    have hsq (x : Fin n → X) : (∏ i : Fin n, f (x i)) ^ 2 = ∏ i, f (x i) ^ 2 :=
      (Finset.prod_pow _ 2 _).symm
    have hip : Integrable (fun x => (∏ i : Fin n, f (x i)) ^ 2) nuN := by
      simp only [hsq]
      exact Integrable.fintype_prod (fun _ : Fin n => hil)
    refine Measure.pi_eq (fun A hA => ?_)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hA),
      ← ofReal_integral_eq_lintegral_ofReal hip.restrict
        (Eventually.of_forall (fun x => sq_nonneg (∏ i : Fin n, f (x i)))),
      ← ENNReal.ofReal_toReal (ENNReal.prod_ne_top (fun i _ => measure_ne_top R (A i))),
      ENNReal.toReal_prod]
    congr 1
    have hfactor (x : Fin n → X) :
        (Set.univ.pi A).indicator (fun y => (∏ i : Fin n, f (y i)) ^ 2) x =
          ∏ i : Fin n, (A i).indicator (fun y => f y ^ 2) (x i) := by
      by_cases hx : x ∈ Set.univ.pi A
      · have hx' : ∀ i, x i ∈ A i := by simpa using hx
        simp [hx, hx', hsq]
      · have hx' : ∃ i, x i ∉ A i := by simpa using hx
        obtain ⟨i, hi⟩ := hx'
        have hp : (∏ j : Fin n, (A j).indicator (fun y => f y ^ 2) (x j)) = 0 := by
          apply Finset.prod_eq_zero (i := i) (by simp)
          simp [hi]
        simp [hx, hp]
    calc
      (∫ x in Set.univ.pi A, (∏ i : Fin n, f (x i)) ^ 2 ∂nuN) =
          ∫ x, ∏ i : Fin n, (A i).indicator (fun y => f y ^ 2) (x i) ∂nuN := by
        rw [← integral_indicator (MeasurableSet.univ_pi hA)]
        exact integral_congr_ae (Eventually.of_forall hfactor)
      _ = ∏ i : Fin n, ∫ x, (A i).indicator (fun y => f y ^ 2) x ∂nu :=
        integral_fintype_prod_eq_prod (fun i => (A i).indicator (fun y => f y ^ 2))
      _ = ∏ i : Fin n, (R (A i)).toReal := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hkeep _ (fun x hx => by simp [hfzero x hx]), integral_indicator (hA i)]
        exact (hreal hf hR (hA i)).symm
  let U : (Fin n → X) → ℝ := fun x => ∏ i, u (x i)
  let V : (Fin n → X) → ℝ := fun x => ∏ i, v (x i)
  have hmU : Measurable U := Finset.measurable_prod _ (fun i _ => hmu.comp (measurable_pi_apply i))
  have hmV : Measurable V := Finset.measurable_prod _ (fun i _ => hmv.comp (measurable_pi_apply i))
  have hU (x) : 0 ≤ U x := Finset.prod_nonneg (fun i _ => hu (x i))
  have hV (x) : 0 ≤ V x := Finset.prod_nonneg (fun i _ => hv (x i))
  have hPn : Measure.pi (fun _ : Fin n => P) =
      nuN.withDensity (fun x => ENNReal.ofReal (U x ^ 2)) :=
    hproduct u hmu hlu (fun _ hx => (hzero hx).1) P hPu
  have hQn : Measure.pi (fun _ : Fin n => Q) =
      nuN.withDensity (fun x => ENNReal.ofReal (V x ^ 2)) :=
    hproduct v hmv hlv (fun _ hx => (hzero hx).2) Q hQv
  have hN (f : X → ℝ) (hm : Measurable f) (hl : MemLp f 2 mu)
      (hi : (∫ x, f x ^ 2 ∂mu) = 1) (hz : ∀ x ∉ S, f x = 0) :
      Integrable (fun x : Fin n → X => (∏ i, f (x i)) ^ 2) nuN ∧
      (∫ x : Fin n → X, (∏ i, f (x i)) ^ 2 ∂nuN) = 1 := by
    simp only [← Finset.prod_pow]
    constructor
    · have hf : Integrable (fun x => f x ^ 2) nu :=
        ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hl).restrict
      exact Integrable.fintype_prod (fun _ : Fin n => hf)
    · rw [integral_fintype_prod_eq_pow (fun x => f x ^ 2) (μ := nu),
        hkeep _ (fun x hx => by simp [hz x hx]), hi, one_pow]
  obtain ⟨hiUU, hiU⟩ := hN u hmu hlu hiu (fun _ hx => (hzero hx).1)
  obtain ⟨hiVV, hiV⟩ := hN v hmv hlv hiv (fun _ hx => (hzero hx).2)
  change Integrable (fun x => U x ^ 2) nuN at hiUU
  change Integrable (fun x => V x ^ 2) nuN at hiVV
  change (∫ x, U x ^ 2 ∂nuN) = 1 at hiU
  change (∫ x, V x ^ 2 ∂nuN) = 1 at hiV
  have hlU := (memLp_two_iff_integrable_sq hmU.aestronglyMeasurable).2 hiUU
  have hlV := (memLp_two_iff_integrable_sq hmV.aestronglyMeasurable).2 hiVV
  let rho := ∫ x, u x * v x ∂mu
  have hrho : (∫ x, U x * V x ∂nuN) = rho ^ n := by
    simp only [U, V, ← Finset.prod_mul_distrib]
    rw [integral_fintype_prod_eq_pow (fun x => u x * v x) (μ := nu), Fintype.card_fin]
    rw [hkeep _ (fun x hx => by simp [(hzero hx).1])]
  have hr0 : 0 ≤ rho := integral_nonneg (fun x => mul_nonneg (hu x) (hv x))
  have hquad {Y : Type _} [MeasurableSpace Y] {m' : Measure Y} {f g : Y → ℝ}
      (hmf : Measurable f) (hmg : Measurable g) (hf : MemLp f 2 m') (hg : MemLp g 2 m')
      (hf1 : (∫ x, f x ^ 2 ∂m') = 1) (hg1 : (∫ x, g x ^ 2 ∂m') = 1) :
      (∫ x, (f x - g x) ^ 2 ∂m') = 2 * (1 - ∫ x, f x * g x ∂m') ∧
      (∫ x, (f x + g x) ^ 2 ∂m') = 2 * (1 + ∫ x, f x * g x ∂m') := by
    have hif := (memLp_two_iff_integrable_sq hmf.aestronglyMeasurable).1 hf
    have hig := (memLp_two_iff_integrable_sq hmg.aestronglyMeasurable).1 hg
    have hfg : Integrable (fun x => f x * g x) m' := hf.integrable_mul hg
    have hfg2 : Integrable (fun x => 2 * (f x * g x)) m' := hfg.const_mul 2
    have hadd : Integrable (fun x => f x ^ 2 + g x ^ 2) m' := hif.add hig
    constructor
    · calc
        (∫ x, (f x - g x) ^ 2 ∂m') = ∫ x, (f x ^ 2 + g x ^ 2) - 2 * (f x * g x) ∂m' :=
          integral_congr_ae (Eventually.of_forall (fun x => by ring))
        _ = _ := by rw [integral_sub hadd hfg2, integral_add hif hig, integral_const_mul, hf1, hg1]; ring
    · calc
        (∫ x, (f x + g x) ^ 2 ∂m') = ∫ x, (f x ^ 2 + g x ^ 2) + 2 * (f x * g x) ∂m' :=
          integral_congr_ae (Eventually.of_forall (fun x => by ring))
        _ = _ := by rw [integral_add hadd hfg2, integral_add hif hig, integral_const_mul, hf1, hg1]; ring
  obtain ⟨hminus, _⟩ := hquad hmu hmv hlu hlv hiu hiv
  obtain ⟨hminusN, hplusN⟩ := hquad hmU hmV hlU hlV hiU hiV
  rw [hrho] at hminusN hplusN
  have hr1 : rho ≤ 1 := by
    have h := integral_nonneg (μ := mu) (f := fun x => (u x - v x) ^ 2)
      (fun x => sq_nonneg (u x - v x))
    change (∫ x, (u x - v x) ^ 2 ∂mu) = 2 * (1 - rho) at hminus
    linarith only [h, hminus]
  let g : (Fin n → X) → ℝ := fun x => U x ^ 2 - V x ^ 2
  have hig : Integrable g nuN := hiUU.sub hiVV
  have hg0 : (∫ x, g x ∂nuN) = 0 := by
    dsimp [g]
    rw [integral_sub hiUU hiVV, hiU, hiV, sub_self]
  have hsqNorm (z : ℝ) : ‖z‖ ^ (2 : ℝ) = z ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
  have hCS : (∫ x, |g x| ∂nuN) ≤
      Real.sqrt (∫ x, (U x - V x) ^ 2 ∂nuN) *
        Real.sqrt (∫ x, (U x + V x) ^ 2 ∂nuN) := by
    have hf (x : Fin n → X) : |g x| = ‖U x - V x‖ * ‖U x + V x‖ := by
      rw [show g x = (U x - V x) * (U x + V x) by dsimp [g]; ring,
        abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h : (∫ x, ‖U x - V x‖ * ‖U x + V x‖ ∂nuN) ≤
        (∫ x, ‖U x - V x‖ ^ (2 : ℝ) ∂nuN) ^ (1 / (2 : ℝ)) *
          (∫ x, ‖U x + V x‖ ^ (2 : ℝ) ∂nuN) ^ (1 / (2 : ℝ)) :=
      integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
        (by simpa using hlU.sub hlV) (by simpa using hlU.add hlV)
    rw [integral_congr_ae (Eventually.of_forall hf)]
    simpa only [hsqNorm, ← Real.sqrt_eq_rpow] using h
  have hplusBound : Real.sqrt (∫ x, (U x + V x) ^ 2 ∂nuN) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    have h := pow_le_one₀ hr0 hr1 (n := n)
    constructor
    · norm_num
    · rw [hplusN]
      linarith only [h]
  have htv : FrozenComparison.totalVariation (Measure.pi (fun _ : Fin n => P))
      (Measure.pi (fun _ : Fin n => Q)) ≤ Real.sqrt (∫ x, (U x - V x) ^ 2 ∂nuN) := by
    unfold FrozenComparison.totalVariation
    letI : Nonempty {A : Set (Fin n → X) // MeasurableSet A} :=
      ⟨⟨∅, MeasurableSet.empty⟩⟩
    apply ciSup_le
    intro A
    rcases A with ⟨A, hA⟩
    change |(Measure.pi (fun _ : Fin n => P)).real A -
      (Measure.pi (fun _ : Fin n => Q)).real A| ≤ _
    rw [hreal hmU hPn hA, hreal hmV hQn hA, ← integral_sub hiUU.restrict hiVV.restrict]
    change |∫ x in A, g x ∂nuN| ≤ _
    have hsplit := integral_add_compl hA hig
    rw [hg0] at hsplit
    have habs : |∫ x in Aᶜ, g x ∂nuN| = |∫ x in A, g x ∂nuN| := by
      rw [show (∫ x in Aᶜ, g x ∂nuN) = -(∫ x in A, g x ∂nuN) by linarith only [hsplit], abs_neg]
    have hleft := norm_integral_le_integral_norm (μ := nuN.restrict A) g
    have hright := norm_integral_le_integral_norm (μ := nuN.restrict Aᶜ) g
    simp only [Real.norm_eq_abs] at hleft hright
    rw [habs] at hright
    have hsplitAbs := integral_add_compl hA hig.abs
    have htwo := mul_le_mul_of_nonneg_left hplusBound
      (Real.sqrt_nonneg (∫ x, (U x - V x) ^ 2 ∂nuN))
    linarith only [hleft, hright, hsplitAbs, hCS, htwo]
  have hnorm : (eLpNorm (fun x => u x - v x) 2 mu).toReal =
      Real.sqrt (∫ x, (u x - v x) ^ 2 ∂mu) := by
    change (eLpNorm (u - v) 2 mu).toReal = _
    rw [(hlu.sub hlv).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [ht, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    simp only [hsqNorm]
    rfl
  calc
    _ ≤ Real.sqrt (∫ x, (U x - V x) ^ 2 ∂nuN) := htv
    _ ≤ Real.sqrt ((n : ℝ) * (∫ x, (u x - v x) ^ 2 ∂mu)) := by
      apply Real.sqrt_le_sqrt
      rw [hminusN, hminus]
      have hn := hpow rho hr0 hr1 n
      nlinarith only [hn]
    _ = _ := by
      rw [Real.sqrt_mul (by positivity), ← hnorm]
  /- @proof-region region.target-node.session.5b461357b3659bab end -/

end
end Statlib.Imported

