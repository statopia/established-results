import Lean
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Vocabulary
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Base
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ProvedNodes.Node_1294662258_872fd18e_fd87fd96
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ProvedNodes.Node_689015658_b958f31a_b3361579
import ProverJobs.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.ExternalNodes.Node_5e5505259c7c4902a707

namespace PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463



open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound
open CategoricalLowerBound
open PaperProofTasks.job_paper_7cfdf1f611e34dd5ac39c225b10f48bb.Statlib.Imported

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CategoricalLowerBound then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CategoricalLowerBound))
open _root_.PaperProofTasks.job_paper_32062f97ac0b476fa42a9d5b7bfcc463.Statlib.Imported.CategoricalLowerBound

set_option autoImplicit false in
theorem compactified_count_extraction_68f6d3ee : ∀ {k : ℕ} {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    (pi : Vec k) (hpi : ∀ i : Fin k, 0 < pi i) (hpiSum : (∑ i : Fin k, pi i) = 1)
    (n : ℕ → ℕ) (hnStrict : StrictMono n) (hnPos : ∀ ell : ℕ, 0 < n ell)
    (epsilon delta : ℕ → ℝ)
    (hnonneg : ∀ ell : ℕ, 0 ≤ epsilon ell ∧ 0 ≤ delta ell)
    (hgammaPos : ∀ ell : ℕ, 0 < CategoricalLowerBound.gamma (epsilon ell) (delta ell))
    (kappa : ℝ) (hkappa : kappa ∈ Set.Icc (0 : ℝ) 1)
    (hgamma : Tendsto (fun ell : ℕ => CategoricalLowerBound.gamma (epsilon ell) (delta ell))
      atTop (𝓝 0))
    (htau : Tendsto (fun ell : ℕ => (n ell : ℝ) *
      CategoricalLowerBound.gamma (epsilon ell) (delta ell)) atTop atTop)
    (hkappaLimit : Tendsto (CategoricalLowerBound.kappaSeq epsilon delta) atTop (𝓝 kappa))
    (Q : ∀ ell : ℕ, {a : Fin k → ℕ // (∑ i : Fin k, a i) = n ell} → ProbabilityMeasure Z)
    (hgroup : ∀ (ell : ℕ) (a b : {v : Fin k → ℕ // (∑ i : Fin k, v i) = n ell})
      (A : Set Z), MeasurableSet A →
      let r : ℕ := ∑ i : Fin k, (a.val i - b.val i)
      (Q ell a : Measure Z) A ≤
        ENNReal.ofReal (Real.exp ((r : ℝ) * epsilon ell)) * (Q ell b : Measure Z) A +
          ENNReal.ofReal (delta ell * ∑ j ∈ Finset.range r, Real.exp ((j : ℝ) * epsilon ell))),
    let x : ∀ ell : ℕ, {a : Fin k → ℕ // (∑ i : Fin k, a i) = n ell} → CountSpace k :=
      fun ell a => ⟨fun i : Fin k => CategoricalLowerBound.gamma (epsilon ell) (delta ell) *
        ((a.val i : ℝ) - (n ell : ℝ) * pi i), by
          have hsum : (∑ i : Fin k, (a.val i : ℝ)) = (n ell : ℝ) := by
            exact_mod_cast a.property
          simp only [← Finset.mul_sum, Finset.sum_sub_distrib, hsum, hpiSum,
            mul_one, sub_self, mul_zero]⟩
    ∃ (s : ℕ → ℕ) (K : {L : Kernel (CountSpace k) Z // IsMarkovKernel L}),
      letI : IsMarkovKernel K.val := K.property
      let law : CountSpace k → ProbabilityMeasure Z := fun u => ⟨K.val u, inferInstance⟩
      StrictMono s ∧
      (∀ u : CountSpace k, Tendsto (fun v : CountSpace k => TVModulus.distance (law v) (law u))
        (𝓝 u) (𝓝 (0 : ℝ))) ∧
      (∀ (u v : CountSpace k) (A : Set Z), MeasurableSet A →
        K.val u A ≤ ENNReal.ofReal (Real.exp (kappa * countDist u v)) * K.val v A +
          ENNReal.ofReal ((1 - kappa) * CategoricalLowerBound.phi kappa (countDist u v))) ∧
      (∀ (f : Z → ℝ), Continuous f → ∀ (C : Set (CountSpace k)), IsCompact C →
        ∀ (eta : ℝ), 0 < eta → ∀ᶠ j : ℕ in atTop,
          ∀ a : {v : Fin k → ℕ // (∑ i : Fin k, v i) = n (s j)}, x (s j) a ∈ C →
            |(∫ z, f z ∂(Q (s j) a : Measure Z)) - (∫ z, f z ∂(K.val (x (s j) a)))| < eta) := by
  /- @proof-region region.target-node.session.69b94eb6a8a8600a begin -/
  classical
  intro k Z _ _ _ _ _ _ pi hpi hpiSum n hnStrict hnPos epsilon delta hnonneg hgammaPos
    kappa hkappa hgamma htau hkappaLimit Q hgroup x
  let A (ell : ℕ) := {a : Fin k → ℕ // (∑ i, a i) = n ell}
  let g (ell : ℕ) := CategoricalLowerBound.gamma (epsilon ell) (delta ell)
  let r (ell : ℕ) (a b : A ell) : ℕ := ∑ i, (a.val i - b.val i)
  let c (ell m : ℕ) := Real.exp ((m : ℝ) * epsilon ell)
  let b (ell m : ℕ) := delta ell * ∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * epsilon ell)
  have hcoeff := lattice_group_coefficients_b958f31a epsilon delta hnonneg hgammaPos
    kappa hkappa hgamma hkappaLimit
  have hcb (ell m : ℕ) : 1 ≤ c ell m ∧ 0 ≤ b ell m := by
    constructor
    · change 1 ≤ Real.exp ((m : ℝ) * epsilon ell)
      exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) (hnonneg ell).1)
    · change 0 ≤ delta ell * ∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * epsilon ell)
      exact mul_nonneg (hnonneg ell).2 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hdist (ell : ℕ) (a a' : A ell) : countDist (x ell a) (x ell a') = (r ell a a' : ℝ) * g ell := by
    have hs (i : Fin k) : |(a.val i : ℝ) - (a'.val i : ℝ)| =
        2 * ((a.val i - a'.val i : ℕ) : ℝ) - ((a.val i : ℝ) - (a'.val i : ℝ)) := by
      rcases le_total (a'.val i) (a.val i) with h | h
      · rw [Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
        ring
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
          abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
        ring
    have ha : (∑ i, (a.val i : ℝ)) = (n ell : ℝ) := by exact_mod_cast a.property
    have ha' : (∑ i, (a'.val i : ℝ)) = (n ell : ℝ) := by exact_mod_cast a'.property
    have hcoord (i : Fin k) : (x ell a).val i - (x ell a').val i =
        g ell * ((a.val i : ℝ) - (a'.val i : ℝ)) := by
      change g ell * ((a.val i : ℝ) - (n ell : ℝ) * pi i) -
        g ell * ((a'.val i : ℝ) - (n ell : ℝ) * pi i) = _
      ring
    have hg : 0 < g ell := hgammaPos ell
    simp only [countDist, hcoord, abs_mul, abs_of_pos hg, ← Finset.mul_sum, hs,
      Finset.sum_sub_distrib, ha, ha', sub_self, sub_zero, r, Nat.cast_sum]
    ring
  have happrox : ∀ u : CountSpace k, ∃ a : ∀ ell, A ell,
      Tendsto (fun ell => x ell (a ell)) atTop (𝓝 u) := by
    intro u
    have hex : ∃ i : Fin k, True := by
      by_contra h
      haveI : IsEmpty (Fin k) := ⟨fun i => h ⟨i, trivial⟩⟩
      simpa using hpiSum
    obtain ⟨i₀, -⟩ := hex
    let t (ell : ℕ) (i : Fin k) : ℝ := (n ell : ℝ) * pi i + u.val i / g ell
    have hts (ell : ℕ) : ∑ i, t ell i = (n ell : ℝ) := by
      simp only [t, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        hpiSum, u.property, mul_one, zero_div, add_zero]
    have ht : ∀ᶠ ell in atTop, ∀ i, 0 ≤ t ell i := by
      have he (i : Fin k) : ∀ᶠ ell in atTop, 0 ≤ t ell i := by
        filter_upwards [htau.eventually_ge_atTop (-u.val i / pi i)] with ell hl
        have hh := (div_le_iff₀ (hpi i)).mp hl
        change 0 ≤ (n ell : ℝ) * pi i + u.val i / g ell
        have haux : -u.val i / g ell ≤ (n ell : ℝ) * pi i :=
          (div_le_iff₀ (show 0 < g ell from hgammaPos ell)).2 (by change -u.val i ≤ _ at hh; convert hh using 1 <;> unfold g <;> ring)
        rw [neg_div] at haux
        linarith
      simpa using (Finset.eventually_all (Finset.univ : Finset (Fin k))).2 (fun i _ => he i)
    let F (ell : ℕ) (i : Fin k) : ℕ := ⌊t ell i⌋₊
    have hF (ell : ℕ) (hl : ∀ i, 0 ≤ t ell i) : (∑ i, F ell i) ≤ n ell := by
      have hs : (∑ i, (F ell i : ℝ)) ≤ (n ell : ℝ) := by
        rw [← hts ell]
        exact Finset.sum_le_sum fun i _ => Nat.floor_le (hl i)
      exact_mod_cast hs
    let e (ell : ℕ) : ℕ := n ell - ∑ i, F ell i
    let a (ell : ℕ) : A ell := if hl : ∀ i, 0 ≤ t ell i then
      ⟨fun i => F ell i + if i = i₀ then e ell else 0, by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, e]
        have hle := hF ell hl
        omega⟩
      else ⟨fun i => if i = i₀ then n ell else 0, by simp [Finset.sum_ite_eq']⟩
    refine ⟨a, tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => ?_)⟩
    apply tendsto_iff_dist_tendsto_zero.2
    have hbound : ∀ᶠ ell in atTop, dist ((x ell (a ell)).val i) (u.val i) ≤
        ((k : ℝ) + 1) * g ell := by
      filter_upwards [ht] with ell hl
      have hg : 0 < g ell := hgammaPos ell
      have hcast : (e ell : ℝ) = ∑ j, (t ell j - (F ell j : ℝ)) := by
        change ((n ell - ∑ j, F ell j : ℕ) : ℝ) = _
        rw [Nat.cast_sub (hF ell hl), Nat.cast_sum, Finset.sum_sub_distrib, hts]
      have he : (e ell : ℝ) ≤ (k : ℝ) := calc
        (e ell : ℝ) = ∑ j, (t ell j - (F ell j : ℝ)) := hcast
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have hj : t ell j < (F ell j : ℝ) + 1 := Nat.lt_floor_add_one _
          linarith
        _ = (k : ℝ) := by simp
      have hdiff : (x ell (a ell)).val i - u.val i =
          g ell * ((F ell i : ℝ) - t ell i + (if i = i₀ then (e ell : ℝ) else 0)) := by
        change g ell * (((a ell).val i : ℝ) - (n ell : ℝ) * pi i) - u.val i = _
        simp only [a, dif_pos hl, Nat.cast_add, Nat.cast_ite, Nat.cast_zero, t]
        field_simp [hg.ne']
        <;> ring
      have hbase : |(F ell i : ℝ) - t ell i| ≤ 1 := by
        have h₁ : (F ell i : ℝ) ≤ t ell i := Nat.floor_le (hl i)
        have h₂ : t ell i < (F ell i : ℝ) + 1 := Nat.lt_floor_add_one _
        rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
        linarith
      have hlast : |(if i = i₀ then (e ell : ℝ) else 0)| ≤ (k : ℝ) := by
        split_ifs
        · rwa [abs_of_nonneg (Nat.cast_nonneg _)]
        · simp
      rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos hg, mul_comm ((k : ℝ) + 1)]
      apply mul_le_mul_of_nonneg_left _ hg.le
      linarith [abs_add_le ((F ell i : ℝ) - t ell i) (if i = i₀ then (e ell : ℝ) else 0)]
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound
      (by simpa only [mul_zero] using hgamma.const_mul ((k : ℝ) + 1))
  let V := PiLp (1 : ℝ≥0∞) (fun _ : Fin k => ℝ)
  let M : Submodule ℝ V :=
    { carrier := {v | ∑ i, (v.ofLp i) = 0}
      zero_mem' := by change (∑ _i : Fin k, (0 : ℝ)) = 0; simp
      add_mem' := by
        intro v w hv hw
        change ∑ i, v.ofLp i = 0 at hv
        change ∑ i, w.ofLp i = 0 at hw
        change ∑ i, (v.ofLp i + w.ofLp i) = 0
        rw [Finset.sum_add_distrib, hv, hw, add_zero]
      smul_mem' := by
        intro a v hv
        change ∑ i, v.ofLp i = 0 at hv
        change ∑ i, a * v.ofLp i = 0
        rw [← Finset.mul_sum, hv, mul_zero] }
  let E := ↥M
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let F (u : CountSpace k) : E := ⟨WithLp.toLp 1 (fun i => (1 / 2 : ℝ) * u.val i), by
    change ∑ i, (1 / 2 : ℝ) * u.val i = 0
    rw [← Finset.mul_sum, u.property, mul_zero]⟩
  have hF : Continuous F := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 1 (fun _ : Fin k => ℝ)).comp
      (continuous_pi fun i => continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  have hsurj : Function.Surjective F := by
    intro v
    have hv : ∑ i, v.val.ofLp i = 0 := v.property
    refine ⟨⟨fun i => 2 * v.val.ofLp i, by rw [← Finset.mul_sum, hv, mul_zero]⟩, ?_⟩
    apply Subtype.ext
    change WithLp.toLp 1 (fun i => (1 / 2 : ℝ) * (2 * v.val.ofLp i)) = v.val
    have he : (fun i => (1 / 2 : ℝ) * (2 * v.val.ofLp i)) = v.val.ofLp := by
      funext i
      ring
    rw [he]
  have hnorm (u v : CountSpace k) : ‖F u - F v‖ = countDist u v := by
    change ‖(F u).val - (F v).val‖ = countDist u v
    rw [PiLp.norm_eq_of_L1]
    change (∑ i, ‖(1 / 2 : ℝ) * u.val i - (1 / 2 : ℝ) * v.val i‖) = _
    simp only [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Finset.mul_sum, countDist]
  letI : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
  haveI : CompleteSpace Z := inferInstance
  haveI : PolishSpace Z := inferInstance
  haveI : TopologicalSpace.SeparableSpace E := inferInstance
  obtain ⟨D, hDcount, hD⟩ := TopologicalSpace.exists_countable_dense E
  have hdApprox (v : D) : ∃ a : ∀ ell, A ell,
      Tendsto (fun ell => F (x ell (a ell))) atTop (𝓝 v.val) := by
    obtain ⟨u, hu⟩ := hsurj v.val
    obtain ⟨a, ha⟩ := happrox u
    rw [← hu]
    exact ⟨a, (hF.tendsto u).comp ha⟩
  choose a ha using hdApprox
  letI : Countable D := hDcount.to_subtype
  letI : CompactSpace (ProbabilityMeasure Z) := instCompactSpaceProbabilityMeasure
  letI : TopologicalSpace.MetrizableSpace (ProbabilityMeasure Z) := instMetrizableSpaceProbabilityMeasure Z
  letI : SeqCompactSpace (D → ProbabilityMeasure Z) :=
    FirstCountableTopology.seq_compact_of_compact
  obtain ⟨nu, s, hs, hlim⟩ := SeqCompactSpace.tendsto_subseq
    (fun ell (v : D) => Q ell (a v ell))
  have hnu (v : D) : Tendsto (fun j => Q (s j) (a v (s j))) atTop (𝓝 (nu v)) :=
    tendsto_pi_nhds.1 hlim v
  let coeff (t : ℝ) := Real.exp (kappa * t)
  let bias (t : ℝ) := (1 - kappa) * CategoricalLowerBound.phi kappa t
  have hbias (t : ℝ) (ht : 0 ≤ t) : 0 ≤ bias t := by
    apply mul_nonneg (sub_nonneg.mpr hkappa.2)
    unfold CategoricalLowerBound.phi
    split_ifs with h
    · exact ht
    · exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hkappa.1 ht))) hkappa.1
  have hcoef (t : ℝ) (ht : 0 ≤ t) : 1 ≤ coeff t :=
    Real.one_le_exp (mul_nonneg hkappa.1 ht)
  have hreal (p q : ProbabilityMeasure Z) (S : Set Z) (C B : ℝ)
      (hc : 0 ≤ C) (hb : 0 ≤ B)
      (hh : (p : Measure Z) S ≤ ENNReal.ofReal C * (q : Measure Z) S + ENNReal.ofReal B) :
      (p : Measure Z).real S ≤ C * (q : Measure Z).real S + B := by
    have hprod := ENNReal.mul_ne_top (a := ENNReal.ofReal C) ENNReal.ofReal_ne_top
      (measure_ne_top (q : Measure Z) S)
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hprod, ENNReal.ofReal_ne_top⟩) hh
    simpa only [Measure.real, ENNReal.toReal_add hprod ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hb] using hr
  have henn (p q : ProbabilityMeasure Z) (S : Set Z) (C B : ℝ)
      (hc : 0 ≤ C) (hb : 0 ≤ B)
      (hh : (p : Measure Z).real S ≤ C * (q : Measure Z).real S + B) :
      (p : Measure Z) S ≤ ENNReal.ofReal C * (q : Measure Z) S + ENNReal.ofReal B := by
    have hr := ENNReal.ofReal_le_ofReal hh
    unfold Measure.real at hr
    rwa [ENNReal.ofReal_add (mul_nonneg hc ENNReal.toReal_nonneg) hb, ENNReal.ofReal_mul hc,
      ENNReal.ofReal_toReal (measure_ne_top (p : Measure Z) S),
      ENNReal.ofReal_toReal (measure_ne_top (q : Measure Z) S)] at hr
  have hWeakProfile (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
      (p q : ∀ j, A (m j)) (P R : ProbabilityMeasure Z)
      (hP : Tendsto (fun j => Q (m j) (p j)) atTop (𝓝 P))
      (hR : Tendsto (fun j => Q (m j) (q j)) atTop (𝓝 R))
      (u v : E) (hu : Tendsto (fun j => F (x (m j) (p j))) atTop (𝓝 u))
      (hv : Tendsto (fun j => F (x (m j) (q j))) atTop (𝓝 v))
      (S : Set Z) (hS : MeasurableSet S) :
      (P : Measure Z).real S ≤ coeff ‖u - v‖ * (R : Measure Z).real S + bias ‖u - v‖ := by
    have hd : Tendsto (fun j => (r (m j) (p j) (q j) : ℝ) * g (m j)) atTop (𝓝 ‖u - v‖) := by
      simpa only [hnorm, hdist] using (hu.sub hv).norm
    have hcl : Tendsto (fun j => (c (m j) (r (m j) (p j) (q j)),
        b (m j) (r (m j) (p j) (q j)))) atTop (𝓝 (coeff ‖u - v‖, bias ‖u - v‖)) :=
      (lattice_group_coefficients_b958f31a (epsilon ∘ m) (delta ∘ m)
      (fun j => hnonneg (m j)) (fun j => hgammaPos (m j)) kappa hkappa
      (hgamma.comp hm) (hkappaLimit.comp hm)).1
      (fun j => r (m j) (p j) (q j)) ‖u - v‖ (norm_nonneg _) hd
    exact PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported.paper_aa287005286d4281ab8cc578f24831df
      (fun j => Q (m j) (p j)) (fun j => Q (m j) (q j)) P R
      (fun j => c (m j) (r (m j) (p j) (q j))) (fun j => b (m j) (r (m j) (p j) (q j)))
      (coeff ‖u - v‖) (bias ‖u - v‖) hP hR
      (fun j => (hcb _ _).1) (fun j => (hcb _ _).2)
      (hcoef _ (norm_nonneg _)) (hbias _ (norm_nonneg _))
      ((continuous_fst.tendsto (coeff ‖u - v‖, bias ‖u - v‖)).comp hcl)
      ((continuous_snd.tendsto (coeff ‖u - v‖, bias ‖u - v‖)).comp hcl)
      (fun j T hT => hreal _ _ T _ _ (zero_le_one.trans (hcb _ _).1) (hcb _ _).2
        (hgroup (m j) (p j) (q j) T hT)) S hS
  have hbiasEq (t : ℝ) : TVModulus.delta kappa t = bias t := by
    rfl
  have hprofile (u v : D) (S : Set Z) (hS : MeasurableSet S) :
      (nu u : Measure Z) S ≤ ENNReal.ofReal (Real.exp (kappa * ‖u.val - v.val‖)) *
        (nu v : Measure Z) S + ENNReal.ofReal (TVModulus.delta kappa ‖u.val - v.val‖) := by
    rw [hbiasEq]
    exact henn _ _ S _ _ (zero_le_one.trans (hcoef _ (norm_nonneg _))) (hbias _ (norm_nonneg _))
      (hWeakProfile s hs.tendsto_atTop (fun j => a u (s j)) (fun j => a v (s j)) (nu u) (nu v)
        (hnu u) (hnu v) u.val v.val ((ha u).comp hs.tendsto_atTop) ((ha v).comp hs.tendsto_atTop) S hS)
  obtain ⟨L, hL, hLtv, hLpriv, hLmod, -⟩ := dense_profile_extension_872fd18e D hD kappa hkappa nu hprofile
  letI : IsMarkovKernel L.val := L.property
  let lawL (u : E) : ProbabilityMeasure Z := ⟨L.val u, inferInstance⟩
  have hLreal (u v : E) (S : Set Z) (hS : MeasurableSet S) :
      (lawL u : Measure Z).real S ≤ coeff ‖u - v‖ * (lawL v : Measure Z).real S + bias ‖u - v‖ :=
    hreal _ _ S _ _ (zero_le_one.trans (hcoef _ (norm_nonneg _))) (hbias _ (norm_nonneg _))
      (by simpa only [hbiasEq] using hLpriv u v S hS)
  have hcc : Continuous coeff := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hbc : Continuous bias := by
    unfold bias CategoricalLowerBound.phi
    split_ifs
    · exact continuous_const.mul continuous_id
    · exact continuous_const.mul ((hcc.sub continuous_const).div_const _)
  have hc0 : coeff 0 = 1 := by simp [coeff]
  have hb0 : bias 0 = 0 := by simp [bias, CategoricalLowerBound.phi]
  let err (t : ℝ) := coeff t - 1 + bias t
  have herr (p q : ProbabilityMeasure Z) (S : Set Z) (t : ℝ) (ht : 0 ≤ t)
      (hp : (p : Measure Z).real S ≤ coeff t * (q : Measure Z).real S + bias t)
      (hq : (q : Measure Z).real S ≤ coeff t * (p : Measure Z).real S + bias t) :
      |(p : Measure Z).real S - (q : Measure Z).real S| ≤ err t := by
    have h₁ := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := (p : Measure Z)) (s := S))
      (sub_nonneg.mpr (hcoef t ht))
    have h₂ := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := (q : Measure Z)) (s := S))
      (sub_nonneg.mpr (hcoef t ht))
    dsimp [err]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hidentify (P : ProbabilityMeasure Z) (u : E)
      (hP : ∀ v : D, ∀ S : Set Z, MeasurableSet S →
        (P : Measure Z).real S ≤ coeff ‖u - v.val‖ * (nu v : Measure Z).real S + bias ‖u - v.val‖ ∧
        (nu v : Measure Z).real S ≤ coeff ‖v.val - u‖ * (P : Measure Z).real S + bias ‖v.val - u‖) :
      P = lawL u := by
    obtain ⟨w, hw, hwu⟩ := mem_closure_iff_seq_limit.mp (hD u)
    let v (j : ℕ) : D := ⟨w j, hw j⟩
    have hd : Tendsto (fun j => ‖u - w j‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (tendsto_const_nhds.sub hwu).norm (f := fun j => u - w j)
    have he : Tendsto (fun j => 2 * err ‖u - w j‖) atTop (𝓝 0) := by
      have hc : Continuous err := (hcc.sub continuous_const).add hbc
      simpa only [err, hc0, hb0, sub_self, add_zero, mul_zero] using ((hc.tendsto 0).comp hd).const_mul (2 : ℝ)
    apply ProbabilityMeasure.toMeasure_injective
    apply Measure.ext
    intro S hS
    have hzero : |(P : Measure Z).real S - (lawL u : Measure Z).real S| ≤ 0 := by
      apply ge_of_tendsto he
      apply Eventually.of_forall
      intro j
      have hp := hP (v j) S hS
      have hq := hLreal u (w j) S hS
      have hq' := hLreal (w j) u S hS
      have hv : lawL (w j) = nu (v j) := hL (v j)
      rw [hv] at hq hq'
      rw [norm_sub_rev (w j) u] at hq'
      have hp' : (nu (v j) : Measure Z).real S ≤ coeff ‖u - w j‖ * (P : Measure Z).real S + bias ‖u - w j‖ := by
        simpa only [v, norm_sub_rev (w j) u] using hp.2
      have h₁ := herr P (nu (v j)) S ‖u - w j‖ (norm_nonneg _) hp.1 hp'
      have h₂ := herr (nu (v j)) (lawL u) S ‖u - w j‖ (norm_nonneg _) hq' hq
      have htri := abs_add_le ((P : Measure Z).real S - (nu (v j) : Measure Z).real S)
        ((nu (v j) : Measure Z).real S - (lawL u : Measure Z).real S)
      rw [show (P : Measure Z).real S - (nu (v j) : Measure Z).real S +
        ((nu (v j) : Measure Z).real S - (lawL u : Measure Z).real S) =
        (P : Measure Z).real S - (lawL u : Measure Z).real S by ring] at htri
      linarith
    have heq : (P : Measure Z).real S = (lawL u : Measure Z).real S :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _)))
    simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ S)] using congrArg ENNReal.ofReal heq
  let K₀ := L.val.comap F hF.measurable
  have hK₀ (u : CountSpace k) : K₀ u = L.val (F u) := Kernel.comap_apply L.val hF.measurable u
  haveI hKM : IsMarkovKernel K₀ := by
    constructor
    intro u
    rw [hK₀]
    infer_instance
  let K : {L : Kernel (CountSpace k) Z // IsMarkovKernel L} := ⟨K₀, hKM⟩
  let lawK (u : CountSpace k) : ProbabilityMeasure Z := ⟨K₀ u, inferInstance⟩
  have hKl (u : CountSpace k) : lawK u = lawL (F u) := ProbabilityMeasure.toMeasure_injective (hK₀ u)
  refine ⟨s, K, hs, ?_, ?_, ?_⟩
  · intro u
    change Tendsto (fun v => TVModulus.distance (lawK v) (lawK u)) (𝓝 u) (𝓝 0)
    simpa only [hKl] using (hLtv (F u)).comp (hF.tendsto u)
  · intro u v S hS
    change K₀ u S ≤ ENNReal.ofReal (Real.exp (kappa * countDist u v)) * K₀ v S +
      ENNReal.ofReal ((1 - kappa) * CategoricalLowerBound.phi kappa (countDist u v))
    simpa only [hK₀, ← hnorm, ← hbiasEq] using hLpriv (F u) (F v) S hS
  · intro f hf C hC eta heta
    let I (P : ProbabilityMeasure Z) : ℝ := ∫ z, f z ∂(P : Measure Z)
    have hI : Continuous I := ProbabilityMeasure.continuous_integral_continuousMap
      (⟨f, hf⟩ : C(Z, ℝ))
    change ∀ᶠ j in atTop, ∀ p : A (s j), x (s j) p ∈ C →
      |I (Q (s j) p) - I (lawK (x (s j) p))| < eta
    by_contra hbad
    have hfreq : ∃ᶠ j in atTop, ∃ p : A (s j), x (s j) p ∈ C ∧
        eta ≤ |I (Q (s j) p) - I (lawK (x (s j) p))| := by
      intro h
      apply hbad
      filter_upwards [h] with j hj p hp
      exact lt_of_not_ge fun he => hj ⟨p, hp, he⟩
    obtain ⟨t, ht, hbad'⟩ := extraction_of_frequently_atTop hfreq
    choose p hpC hpBad using hbad'
    let y (j : ℕ) := x (s (t j)) (p j)
    obtain ⟨u, huC, e, he, hye⟩ := hC.isSeqCompact.subseq_of_frequently_in
      (x := y) ((Eventually.of_forall hpC).frequently)
    letI : SeqCompactSpace (ProbabilityMeasure Z × ProbabilityMeasure Z) :=
      FirstCountableTopology.seq_compact_of_compact
    let seq (j : ℕ) : ProbabilityMeasure Z × ProbabilityMeasure Z :=
      (Q (s (t (e j))) (p (e j)), lawL (F (y (e j))))
    obtain ⟨lim, l, hl, hlim'⟩ := SeqCompactSpace.tendsto_subseq seq
    let m (j : ℕ) := s (t (e (l j)))
    let P (j : ℕ) : A (m j) := p (e (l j))
    let U (j : ℕ) := F (x (m j) (P j))
    have hm : Tendsto m atTop atTop := hs.tendsto_atTop.comp
      (ht.tendsto_atTop.comp (he.tendsto_atTop.comp hl.tendsto_atTop))
    have hU : Tendsto U atTop (𝓝 (F u)) := (hF.tendsto u).comp (hye.comp hl.tendsto_atTop)
    have hP : Tendsto (fun j => Q (m j) (P j)) atTop (𝓝 lim.1) :=
      (continuous_fst.tendsto lim).comp hlim'
    have hR : Tendsto (fun j => lawL (U j)) atTop (𝓝 lim.2) :=
      (continuous_snd.tendsto lim).comp hlim'
    have hPlim : lim.1 = lawL (F u) := by
      apply hidentify
      intro v S hS
      have hv : Tendsto (fun j => Q (m j) (a v (m j))) atTop (𝓝 (nu v)) :=
        (hnu v).comp (ht.tendsto_atTop.comp (he.tendsto_atTop.comp hl.tendsto_atTop))
      exact ⟨hWeakProfile m hm P (fun j => a v (m j)) lim.1 (nu v) hP hv
          (F u) v.val hU ((ha v).comp hm) S hS,
        hWeakProfile m hm (fun j => a v (m j)) P (nu v) lim.1 hv hP
          v.val (F u) ((ha v).comp hm) hU S hS⟩
    have hRlim : lim.2 = lawL (F u) := by
      let tdist (j : ℕ) := ‖U j - F u‖
      have htd : Tendsto tdist atTop (𝓝 0) := by
        have hconst : Tendsto (fun _ : ℕ => F u) atTop (𝓝 (F u)) := tendsto_const_nhds
        simpa only [sub_self, norm_zero] using (hU.sub hconst).norm
      have hct : Tendsto (fun j => coeff (tdist j)) atTop (𝓝 1) := by
        simpa only [hc0] using (hcc.tendsto 0).comp htd
      have hbt : Tendsto (fun j => bias (tdist j)) atTop (𝓝 0) := by
        simpa only [hb0] using (hbc.tendsto 0).comp htd
      have hpass := PaperProofTasks.job_paper_aa287005286d4281ab8cc578f24831df.Statlib.Imported.paper_aa287005286d4281ab8cc578f24831df
        (Z := Z)
      let B := lawL (F u)
      let R (j : ℕ) := lawL (U j)
      have hconst : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
      have h₁ := hpass R (fun _ => B) lim.2 B (fun j => coeff (tdist j))
        (fun j => bias (tdist j)) 1 0 hR hconst
        (fun j => hcoef _ (norm_nonneg _)) (fun j => hbias _ (norm_nonneg _)) le_rfl le_rfl hct hbt
        (fun j S hS => hLreal (U j) (F u) S hS)
      have h₂ := hpass (fun _ => B) R B lim.2 (fun j => coeff (tdist j))
        (fun j => bias (tdist j)) 1 0 hconst hR
        (fun j => hcoef _ (norm_nonneg _)) (fun j => hbias _ (norm_nonneg _)) le_rfl le_rfl hct hbt
        (fun j S hS => by simpa only [tdist, norm_sub_rev (F u) (U j)] using hLreal (F u) (U j) S hS)
      apply ProbabilityMeasure.toMeasure_injective
      apply Measure.ext
      intro S hS
      have hEq : (lim.2 : Measure Z).real S = (B : Measure Z).real S :=
        le_antisymm (by simpa only [one_mul, add_zero] using h₁ S hS)
          (by simpa only [one_mul, add_zero] using h₂ S hS)
      simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ S)] using congrArg ENNReal.ofReal hEq
    have hzero : Tendsto (fun j => |I (Q (m j) (P j)) - I (lawL (U j))|) atTop (𝓝 0) := by
      have h := (((hI.tendsto lim.1).comp hP).sub ((hI.tendsto lim.2).comp hR)).abs
      simpa only [hPlim, hRlim, sub_self, abs_zero] using h
    have hle : eta ≤ 0 := ge_of_tendsto hzero (Eventually.of_forall fun j => by
      simpa only [hKl] using hpBad (e (l j)))
    exact (not_le_of_gt heta) hle
  /- @proof-region region.target-node.session.69b94eb6a8a8600a end -/

end Statlib.Imported

