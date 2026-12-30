import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem t21_brownian_cell_oscillation_event_be0219e6 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega)
    (B : ℝ≥0 → Omega → ℝ) (hB : T21StandardBrownian (Q : Measure Omega) B)
    (u h : ℝ≥0) (hh : 0 < h) (x : ℝ) (hx : 0 < x),
    ∃ E : Set Omega,
      MeasurableSet E ∧
      (Q : Measure Omega) E ≤ ENNReal.ofReal (2 * Real.exp (-(x ^ (2 : ℕ)) / (2 * (h : ℝ)))) ∧
      (∀ w : Omega, w ∉ E → Continuous (fun v : ℝ≥0 => B v w) →
        ∀ v : ℝ≥0, v ∈ Set.Icc u (u + h) → |B v w - B u w| ≤ x) ∧
      E = {w : Omega | ∃ n i : ℕ, i ≤ (2 : ℕ) ^ n ∧
        x < |B (u + (i : ℝ≥0) * h / ((2 : ℝ≥0) ^ n)) w - B u w|} := by
  /- @proof-region region.target-node.session.fdcd63caf25585e2 begin -/
  classical
  intro Omega _ Q B hB u h hh x hx
  let t := fun (n i : ℕ) => u + (i : ℝ≥0) * h / (2 : ℝ≥0)^n
  let A := fun n => {w : Omega | ∃ i : ℕ, i ≤ 2^n ∧ x < |B (t n i) w - B u w|}
  have hA : ∀ n, MeasurableSet (A n) := by
    intro n
    have heq : A n = ⋃ i : ℕ, ⋃ (_ : i ≤ 2^n), {w | x < |B (t n i) w - B u w|} := by
      ext w
      simp [A]
    rw [heq]
    exact MeasurableSet.iUnion (fun i => MeasurableSet.iUnion (fun _ =>
      measurableSet_lt measurable_const ((hB.measurable_eval _).sub (hB.measurable_eval _)).abs))
  have hmono : Monotone A := by
    apply monotone_nat_of_le_succ
    intro n w hw
    obtain ⟨i, hi, hwi⟩ := hw
    have heq : t (n + 1) (i * 2) = t n i := by
      dsimp [t]
      push_cast
      rw [pow_succ]
      congr 1
      have hn : (2 : ℝ≥0)^n ≠ 0 := by positivity
      apply NNReal.coe_injective
      push_cast
      field_simp
    exact ⟨i * 2, by rw [pow_succ]; omega, by simpa only [heq] using hwi⟩
  have hgrid : ∀ n, (Q : Measure Omega) (A n) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ (2 : ℕ)) / (2 * (h : ℝ)))) := by
    intro n
    let μ : Measure Omega := Q
    let D := fun i w => B (t n i) w - B u w
    have ht0 : t n 0 = u := by simp [t]
    have hts : StrictMono (t n) := by
      intro a b hab
      dsimp [t]
      have hp : 0 < (2 : ℝ≥0)^n := by positivity
      have hab' : (a : ℝ≥0) < (b : ℝ≥0) := by exact_mod_cast hab
      gcongr
    have hmoment : ∀ (a b : ℝ≥0) (c : ℝ), a < b →
        (∫⁻ w, ENNReal.ofReal (Real.exp (c * (B b w - B a w))) ∂μ) =
          ENNReal.ofReal (Real.exp (((b - a : ℝ≥0) : ℝ) * c^2 / 2)) := by
      intro a b c hab
      have he : (∫ w, Real.exp (c * (B b w - B a w)) ∂μ) =
          Real.exp (((b - a : ℝ≥0) : ℝ) * c^2 / 2) := by
        simpa [mgf] using mgf_gaussianReal (hB.increment_law a b hab) c
      have hint : Integrable (fun w => Real.exp (c * (B b w - B a w))) μ := by
        by_contra hn
        rw [integral_undef hn] at he
        exact (Real.exp_ne_zero _) he.symm
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall (fun w => (Real.exp_pos _).le)), he]
    have hsign : ∀ (c y : ℝ), 0 < y → ∀ m : ℕ,
        ENNReal.ofReal (Real.exp y) * μ {w | ∃ j ≤ m, y < c * D j w} ≤
          ∫⁻ w, ENNReal.ofReal (Real.exp (c * D m w)) ∂μ := by
      intro c y hy
      let C := fun i => {w : Omega | ∃ j : ℕ, j ≤ i ∧ y < c * D j w}
      let F := fun i w => ENNReal.ofReal (Real.exp (c * D i w))
      have hC : ∀ i, MeasurableSet (C i) := by
        intro i
        have he : C i = ⋃ j : ℕ, ⋃ (_ : j ≤ i), {w | y < c * D j w} := by
          ext w
          simp [C]
        rw [he]
        exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ =>
          measurableSet_lt measurable_const (measurable_const.mul
            ((hB.measurable_eval _).sub (hB.measurable_eval _)))))
      have hstep : ∀ i : ℕ, (∫⁻ w in C i, F i w ∂μ) ≤ ∫⁻ w in C i, F (i+1) w ∂μ := by
        intro i
        let inc := fun (k : Fin (i+1)) w => B (t n (k.val + 1)) w - B (t n k.val) w
        have hind : iIndepFun inc μ := by
          simpa only [inc, Fin.val_succ, Fin.val_castSucc] using
            hB.independent_increments (i+1) (fun k => t n k.val) (fun _ _ hlt => hts hlt)
        have hinc : ∀ k, Measurable (inc k) := fun _ =>
          (hB.measurable_eval _).sub (hB.measurable_eval _)
        let S := Finset.univ.filter (fun k : Fin (i+1) => k.val < i)
        let T : Finset (Fin (i+1)) := {Fin.last i}
        have hST : Disjoint S T := by
          refine Finset.disjoint_left.mpr (fun k hk hkt => ?_)
          have he : k = Fin.last i := Finset.mem_singleton.mp hkt
          subst k
          simp [S] at hk
        let U := fun (w : Omega) (k : S) => inc k.val w
        let V := fun (w : Omega) (k : T) => inc k.val w
        let L := fun (j : ℕ) (p : S → ℝ) => ∑ k : Fin j,
          if hk : k.val < i then p ⟨⟨k.val, by omega⟩, by simp [S, hk]⟩ else 0
        have hL : ∀ j, Measurable (L j) := by
          intro j
          apply Finset.measurable_sum
          intro k _
          by_cases hk : k.val < i
          · simp only [dif_pos hk]
            exact measurable_pi_apply _
          · simp only [dif_neg hk]
            exact measurable_const
        have htel : ∀ j ≤ i, ∀ w, L j (U w) = D j w := by
          intro j hj w
          calc
            _ = ∑ k : Fin j, (B (t n (k.val + 1)) w - B (t n k.val) w) := by
              apply Finset.sum_congr rfl
              intro k _
              have hk : k.val < i := k.isLt.trans_le hj
              simp [U, inc, hk]
            _ = ∑ k ∈ Finset.range j, (B (t n (k+1)) w - B (t n k) w) :=
              Fin.sum_univ_eq_sum_range (fun k => B (t n (k+1)) w - B (t n k) w) j
            _ = D j w := by
              simpa only [D, ht0] using (Finset.sum_range_sub (fun k => B (t n k) w) j)
        let C' := {p : S → ℝ | ∃ j : ℕ, j ≤ i ∧ y < c * L j p}
        have hC' : MeasurableSet C' := by
          have he : C' = ⋃ j : ℕ, ⋃ (_ : j ≤ i), {p | y < c * L j p} := by
            ext p
            simp [C']
          rw [he]
          exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion (fun _ =>
            measurableSet_lt measurable_const (measurable_const.mul (hL j))))
        let φ := C'.indicator (fun p => ENNReal.ofReal (Real.exp (c * L i p)))
        have hφ : Measurable φ :=
          ((measurable_const.mul (hL i)).exp.ennreal_ofReal).indicator hC'
        let ψ := fun (p : T → ℝ) => ENNReal.ofReal (Real.exp (c * p ⟨Fin.last i, by simp [T]⟩))
        have hψ : Measurable ψ := (measurable_const.mul (measurable_pi_apply _)).exp.ennreal_ofReal
        let G := fun w => ENNReal.ofReal (Real.exp (c * (B (t n (i+1)) w - B (t n i) w)))
        have hφU : φ ∘ U = (C i).indicator (F i) := by
          funext w
          have he : U w ∈ C' ↔ w ∈ C i := by
            change (∃ j ≤ i, y < c * L j (U w)) ↔ (∃ j ≤ i, y < c * D j w)
            exact exists_congr (fun j => and_congr_right (fun hj => by rw [htel j hj]))
          by_cases hw : w ∈ C i
          · simp [φ, Set.indicator_of_mem (he.mpr hw), hw, F, htel i le_rfl]
          · simp [φ, Set.indicator_of_notMem (mt he.mp hw), hw]
        have hψV : ψ ∘ V = G := rfl
        have hU : Measurable U := measurable_pi_iff.mpr (fun k => hinc k.val)
        have hV : Measurable V := measurable_pi_iff.mpr (fun k => hinc k.val)
        have hfac := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
          (hφ.comp hU) (hψ.comp hV) ((iIndepFun.indepFun_finset S T hST hind hinc).comp hφ hψ)
        rw [hφU, hψV, lintegral_indicator (hC i)] at hfac
        have hprod : ∀ w, ((C i).indicator (F i) * G) w = (C i).indicator (F (i+1)) w := by
          intro w
          change (C i).indicator (F i) w * G w = (C i).indicator (F (i+1)) w
          by_cases hw : w ∈ C i
          · simp only [Set.indicator_of_mem hw, F, G, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← Real.exp_add]
            congr 2
            dsimp [D]
            ring
          · simp [hw]
        have hG : 1 ≤ ∫⁻ w, G w ∂μ := by
          dsimp [G]
          rw [hmoment _ _ _ (hts (Nat.lt_succ_self i)), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity))
        have heq := (lintegral_congr (μ := μ) hprod).trans (lintegral_indicator (hC i) _)
        rw [← heq, hfac]
        simpa using mul_le_mul_left' hG (∫⁻ w in C i, F i w ∂μ)
      have hprefix : ∀ i : ℕ,
          ENNReal.ofReal (Real.exp y) * μ (C i) ≤ ∫⁻ w in C i, F i w ∂μ := by
        intro i
        induction i with
        | zero =>
          have hz : C 0 = ∅ := by ext w; simp [C, D, ht0, hy.not_gt]
          simp [hz]
        | succ i ih =>
          let K := {w : Omega | y < c * D (i+1) w} \ C i
          have hK : MeasurableSet K := (measurableSet_lt measurable_const
            (measurable_const.mul ((hB.measurable_eval _).sub (hB.measurable_eval _)))).diff (hC i)
          have hdis : Disjoint (C i) K := by
            refine Set.disjoint_left.mpr (fun w hw hk => ?_)
            exact hk.2 hw
          have hsplit : C (i+1) = C i ∪ K := by
            ext w
            change (∃ j : ℕ, j ≤ i + 1 ∧ y < c * D j w) ↔
              (∃ j : ℕ, j ≤ i ∧ y < c * D j w) ∨ (y < c * D (i+1) w ∧ w ∉ C i)
            constructor
            · rintro ⟨j, hj, hwy⟩
              by_cases hw : w ∈ C i
              · exact Or.inl hw
              · right
                have hie : j = i + 1 := by
                  by_contra hne
                  exact hw ⟨j, by omega, hwy⟩
                exact ⟨hie ▸ hwy, hw⟩
            · rintro (⟨j, hj, hw⟩ | ⟨hw, _⟩)
              · exact ⟨j, by omega, hw⟩
              · exact ⟨i+1, le_rfl, hw⟩
          have hkint : ENNReal.ofReal (Real.exp y) * μ K ≤ ∫⁻ w in K, F (i+1) w ∂μ := by
            calc
              _ = ∫⁻ _ in K, ENNReal.ofReal (Real.exp y) ∂μ := by rw [lintegral_const]; simp
              _ ≤ _ := by
                apply lintegral_mono_ae
                filter_upwards [ae_restrict_mem hK] with w hw
                exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hw.1.le)
          rw [hsplit, measure_union hdis hK, mul_add, lintegral_union hK hdis]
          exact add_le_add (ih.trans (hstep i)) hkint
      intro m
      exact (hprefix m).trans (lintegral_mono' Measure.restrict_le_self le_rfl)
    let m := (2 : ℕ)^n
    have hm : t n m = u + h := by
      dsimp [t, m]
      push_cast
      exact congrArg (u + ·) (mul_div_cancel_left₀ h (by positivity))
    have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
    let lam := x / (h : ℝ)
    let y := lam * x
    let z := -(x^2) / (2 * (h : ℝ))
    have hl : 0 < lam := div_pos hx hh'
    have hy : 0 < y := mul_pos hl hx
    have hz : (h : ℝ) * lam^2 / 2 = y + z := by
      dsimp [lam, y, z]
      field_simp
      <;> ring
    have hbound : ∀ c : ℝ, c^2 = lam^2 →
        μ {w | ∃ j ≤ m, y < c * D j w} ≤ ENNReal.ofReal (Real.exp z) := by
      intro c hc
      have hb := hsign c y hy m
      dsimp [D] at hb
      rw [hm, hmoment _ _ _ (by simpa using hh), add_tsub_cancel_left, hc, hz,
        Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le] at hb
      exact (ENNReal.mul_le_mul_left (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top).mp hb
    let P := {w : Omega | ∃ j ≤ m, y < lam * D j w}
    let N := {w : Omega | ∃ j ≤ m, y < -lam * D j w}
    have hsub : A n ⊆ P ∪ N := by
      intro w hw
      obtain ⟨j, hj, hjw⟩ := hw
      change x < |D j w| at hjw
      rcases lt_abs.mp hjw with hpos | hneg
      · exact Or.inl ⟨j, hj, mul_lt_mul_of_pos_left hpos hl⟩
      · exact Or.inr ⟨j, hj, by simpa only [neg_mul, mul_neg] using
          mul_lt_mul_of_pos_left hneg hl⟩
    calc
      _ ≤ μ (P ∪ N) := measure_mono hsub
      _ ≤ μ P + μ N := measure_union_le P N
      _ ≤ ENNReal.ofReal (Real.exp z) + ENNReal.ofReal (Real.exp z) :=
        add_le_add (hbound lam rfl) (hbound (-lam) (by ring))
      _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, ← two_mul]
  have hdense : ∀ v ∈ Set.Icc u (u + h), ∀ ε : ℝ, 0 < ε →
      ∃ n i : ℕ, i ≤ 2^n ∧ dist (t n i) v < ε := by
    intro v hv ε hε
    have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
    have hu : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv.1
    have hv' : (v : ℝ) ≤ (u : ℝ) + (h : ℝ) := by exact_mod_cast hv.2
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hh')
      (show (1 / 2 : ℝ) < 1 by norm_num)
    have hp : 0 < (2 : ℝ)^n := by positivity
    rw [one_div_pow] at hn
    have hn' : (h : ℝ) / (2 : ℝ)^n < ε := by
      have h1 := (div_lt_iff₀ hp).mp hn
      apply (div_lt_iff₀ hp).mpr
      have h2 := mul_lt_mul_of_pos_right h1 hh'
      field_simp at h2
      nlinarith
    let a : ℝ := ((v : ℝ) - (u : ℝ)) * (2 : ℝ)^n / (h : ℝ)
    have ha : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr hu) hp.le) hh'.le
    let i := ⌊a⌋₊
    have hi : (i : ℝ) ≤ a := Nat.floor_le ha
    have hi' : a < (i : ℝ) + 1 := Nat.lt_floor_add_one a
    have hab : a ≤ (2 : ℝ)^n := by
      dsimp [a]
      apply (div_le_iff₀ hh').mpr
      nlinarith
    have hin : i ≤ (2 : ℕ)^n := by exact_mod_cast hi.trans hab
    refine ⟨n, i, hin, ?_⟩
    have hlow : (i : ℝ) * (h : ℝ) / (2 : ℝ)^n ≤ (v : ℝ) - (u : ℝ) := by
      apply (div_le_iff₀ hp).mpr
      exact (le_div_iff₀ hh').mp hi
    have hupp : (v : ℝ) - (u : ℝ) < ((i : ℝ) + 1) * (h : ℝ) / (2 : ℝ)^n := by
      apply (lt_div_iff₀ hp).mpr
      exact (div_lt_iff₀ hh').mp hi'
    rw [NNReal.dist_eq]
    dsimp [t]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    rw [add_mul, add_div, one_mul] at hupp
    linarith
  refine ⟨⋃ n, A n, MeasurableSet.iUnion hA, ?_, ?_, ?_⟩
  · rw [hmono.measure_iUnion]
    exact iSup_le hgrid
  · intro w hw hc v hv
    apply le_of_not_gt
    intro hbad
    have hopen : IsOpen {z : ℝ≥0 | x < |B z w - B u w|} :=
      isOpen_lt continuous_const (hc.sub continuous_const).abs
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen v hbad
    obtain ⟨n, i, hi, hd⟩ := hdense v hv ε hε
    apply hw
    exact Set.mem_iUnion.mpr ⟨n, i, hi, hball hd⟩
  · ext w
    simp [A, t]
  /- @proof-region region.target-node.session.fdcd63caf25585e2 end -/

end Statlib.Imported

