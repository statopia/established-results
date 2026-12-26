import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1613511500_c46a9a03_3012b05c
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_2131755380_2b5c1f9e_244ee624
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ExternalNodes.Node_f327bcdc69cc40a1aaf4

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
theorem variance_split_shell_e28ddced : ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (n p : ℕ) (hp : 1 ≤ p) (delta kappa : ℝ)
        (eta : Fin n → Ω → Fin (p + p) → ℝ)
        (heta_meas : ∀ i : Fin n, Measurable (eta i))
        (heta_indep : iIndepFun eta P)
        (heta_center : ∀ i : Fin n, (∫ ω : Ω, eta i ω ∂P) = 0)
        (heta_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, ‖eta i ω‖ ≤ delta),
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        let w0 : ℝ := ∫ ω : Ω, ‖∑ i : Fin n, eta i ω‖ ∂P
        let v : Fin n → Fin (p + p) → ℝ :=
          fun i j => ∫ ω : Ω, (eta i ω j) ^ (2 : ℕ) ∂P
        (∀ j : Fin (p + p), (∑ i : Fin n, v i j) = 1) →
        delta ^ (2 : ℕ) * L ≤ (1 : ℝ) / 36 →
        min (Real.sqrt L) w0 ≤ kappa →
        ∃ I : Bool → Finset (Fin n),
          Disjoint (I false) (I true) ∧ I false ∪ I true = Finset.univ ∧
          (∀ (k : Bool) (j : Fin (p + p)),
            (∑ i ∈ I k, v i j) ∈ Set.Icc ((1 : ℝ) / 3) (2 / 3)) ∧
          ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) (1 / 2) →
            ∀ {ΩB : Type*} [MeasurableSpace ΩB] (Q : Measure ΩB)
              [IsProbabilityMeasure Q] (B : Fin n → ΩB → Bool),
              (∀ i : Fin n, Measurable (B i)) → iIndepFun B Q →
              (∀ i : Fin n, Q.real {b : ΩB | B i b = true} =
                (1 - t) / (1 + t) ^ (2 : ℕ)) →
              let Mpart : Bool → Ω × ΩB → Fin (p + p) → ℝ :=
                fun k s j => (1 + t) * ∑ i ∈ I k, if B i s.2 then eta i s.1 j else 0
              
              let K : Bool → Ω × ΩB → Measure (Fin (p + p) → ℝ) :=
                fun k held => Measure.map
                  (fun other : Ω × ΩB => Mpart k held + Mpart (!k) other) (P.prod Q)
              ∀ (k : Bool) (held : Ω × ΩB) (z : Fin (p + p) → ℝ) (a w : ℝ),
                0 < w →
                (K k held).real {x : Fin (p + p) → ℝ |
                  (⨆ j : Fin (p + p), x j + z j) ∈ Set.Icc a (a + w)} ≤
                  C * kappa * (w + delta) := by
  /- @proof-region region.target-node.session.5d6a87917d8dc105 begin -/
  obtain ⟨C, hC, hShell⟩ :=
    PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.paper_f343686b07f6487f805e7e9ce4f31aa1
  refine ⟨36 * C, by positivity, ?_⟩
  intro Ω _ P _ n p hp delta kappa eta heta_meas heta_indep heta_center heta_bound L w0 v hv hsmall hkappa
  have hd : 0 ≤ delta := by
    have hn : Nonempty (Fin n) := by
      by_contra hn
      haveI : IsEmpty (Fin n) := not_nonempty_iff.mp hn
      have hj : 0 < p + p := by omega
      have hh := hv ⟨0, hj⟩
      simp at hh
    let i : Fin n := Classical.choice hn
    by_contra! hd
    have hf : ∀ᵐ ω ∂P, False := (heta_bound i).mono fun ω hω =>
      (not_le_of_gt hd) ((norm_nonneg (eta i ω)).trans hω)
    have hP : P = 0 := by simpa using hf
    have hmass : P Set.univ = 1 := by simp
    simpa [hP] using hmass
  have hvnonneg (i : Fin n) (j : Fin (p + p)) : 0 ≤ v i j := by
    exact integral_nonneg fun ω => sq_nonneg (eta i ω j)
  have hvle (i : Fin n) (j : Fin (p + p)) : v i j ≤ delta ^ 2 := by
    have hs : ∀ᵐ ω ∂P, (eta i ω j) ^ 2 ≤ delta ^ 2 :=
      (heta_bound i).mono fun ω hω => by
        have he : |eta i ω j| ≤ delta := (norm_le_pi_norm (eta i ω) j).trans hω
        nlinarith [sq_abs (eta i ω j), abs_nonneg (eta i ω j)]
    have hi : Integrable (fun ω => (eta i ω j) ^ 2) P :=
      Integrable.of_bound (((measurable_pi_apply j).comp (heta_meas i)).pow_const 2).aestronglyMeasurable _
        (hs.mono fun ω hω => by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (eta i ω j))] using hω)
    change (∫ ω, (eta i ω j) ^ 2 ∂P) ≤ delta ^ 2
    simpa using (integral_mono_ae hi (integrable_const (delta ^ 2)) hs)
  have hsplit : ∃ I : Bool → Finset (Fin n),
      Disjoint (I false) (I true) ∧ I false ∪ I true = Finset.univ ∧
      ∀ (k : Bool) (j : Fin (p + p)),
        (∑ i ∈ I k, v i j) ∈ Set.Icc ((1 : ℝ) / 3) (2 / 3) := by
    classical
    let μb : PMF Bool := PMF.bernoulli (1 / 2) (by norm_num)
    let D : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n => μb.toMeasure)
    haveI : IsProbabilityMeasure D := by dsimp [D]; infer_instance
    let sg : Bool → ℝ := fun b => if b then 1 else -1
    have hsg : Measurable sg := by fun_prop
    let σ : Fin n → (Fin n → Bool) → ℝ := fun i b => sg (b i)
    have hσm (i : Fin n) : Measurable (σ i) := hsg.comp (measurable_pi_apply i)
    have hσi : iIndepFun σ D := iIndepFun_pi (fun _ => hsg.aemeasurable)
    have hf (i : Fin n) (b : Bool) : D.real {s | s i = b} = 1 / 2 := by
      have hm : Measure.map (Function.eval i) D = μb.toMeasure := by
        dsimp only [D]
        rw [Measure.pi_map_eval]
        simp only [measure_univ, Finset.prod_const_one, one_smul]
      have he := congrArg (fun μ : Measure Bool => μ {b}) hm
      change Measure.map (fun s : Fin n → Bool => s i) D {b} = μb.toMeasure {b} at he
      rw [Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton b),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)] at he
      change (D ((Function.eval i) ⁻¹' {b})).toReal = _
      rw [he]
      cases b <;> norm_num [μb, PMF.bernoulli_apply]
    have hσf (i : Fin n) : D.real {s | σ i s = -1} = 1 / 2 ∧
        D.real {s | σ i s = 1} = 1 / 2 := by
      constructor
      · convert hf i false using 2
        ext s
        cases h : s i <;> norm_num [σ, sg, h]
      · convert hf i true using 2
        ext s
        cases h : s i <;> norm_num [σ, sg, h]
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have heP : 0 < Real.exp 1 * (p : ℝ) := by positivity
    have hL : 0 ≤ L := Real.log_nonneg (by
      have he := Real.exp_one_gt_d9
      nlinarith [mul_nonneg (sub_nonneg.mpr hpR) (show 0 ≤ Real.exp 1 by positivity)])
    let bad : Fin (p + p) → Set (Fin n → Bool) :=
      fun j => {s | (1 : ℝ) / 3 < |∑ i, σ i s * v i j|}
    have hbad (j : Fin (p + p)) : D.real (bad j) ≤ 2 * Real.exp (-2 * L) := by
      let d := ∑ i, (v i j) ^ 2
      have hdpos : 0 < d := by
        by_contra! hh
        have hz : (∑ i : Fin n, (v i j)^2) = 0 :=
          le_antisymm hh (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hzero i : v i j = 0 := by
          have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) =>
            sq_nonneg (v i j))).mp hz i (Finset.mem_univ i)
          nlinarith
        simpa [hzero] using hv j
      have hdle : d ≤ delta ^ 2 := calc
        d ≤ ∑ i, delta ^ 2 * v i j := Finset.sum_le_sum fun i _ => by
          simpa [pow_two] using mul_le_mul_of_nonneg_right (hvle i j) (hvnonneg i j)
        _ = delta ^ 2 := by rw [← Finset.mul_sum, hv, mul_one]
      have he : -( (1 : ℝ) / 3) ^ 2 / (2 * d) ≤ -2 * L := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * d)).2
        nlinarith [mul_le_mul_of_nonneg_right hdle hL]
      exact ((statopia_math_node_1613511500_c46a9a03 D σ (fun i => v i j)
        hσm hσi hσf (1 / 3) (by norm_num)).1 hdpos).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by norm_num))
    have htot : D.real (⋃ j, bad j) < 1 := calc
      _ ≤ ∑ j, D.real (bad j) := measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _j : Fin (p + p), 2 * Real.exp (-2 * L) :=
        Finset.sum_le_sum fun j _ => hbad j
      _ < 1 := by
        have he : Real.exp (-2 * L) = ((Real.exp 1 * (p : ℝ)) * (Real.exp 1 * (p : ℝ)))⁻¹ := by
          rw [show -2 * L = -(L + L) by ring, Real.exp_neg, Real.exp_add]
          change (Real.exp (Real.log _) * Real.exp (Real.log _))⁻¹ = _
          rw [Real.exp_log heP]
        rw [he]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add]
        rw [← mul_assoc, ← div_eq_mul_inv, div_lt_iff₀ (mul_pos heP heP)]
        have hs : 4 < Real.exp 1 * Real.exp 1 := by nlinarith [Real.exp_one_gt_d9]
        nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < (p : ℝ) by positivity),
          mul_nonneg (sub_nonneg.mpr hpR) (show 0 ≤ (Real.exp 1 * Real.exp 1) * (p : ℝ) by positivity)]
    have hgood : ∃ s : Fin n → Bool, s ∉ ⋃ j, bad j := by
      by_contra! hh
      have hu : (⋃ j, bad j) = Set.univ := Set.eq_univ_of_forall hh
      rw [hu] at htot
      simp at htot
    obtain ⟨s, hs⟩ := hgood
    let I : Bool → Finset (Fin n) := fun k => Finset.univ.filter fun i => s i = k
    have hdis : Disjoint (I false) (I true) := by
      refine Finset.disjoint_left.mpr fun i hi hi' => ?_
      have h := (Finset.mem_filter.mp hi).2
      have h' := (Finset.mem_filter.mp hi').2
      simp [h] at h'
    have hun : I false ∪ I true = Finset.univ := by
      ext i
      cases h : s i <;> simp [I, h]
    refine ⟨I, hdis, hun, fun k j => ?_⟩
    have htotal : (∑ i ∈ I false, v i j) + (∑ i ∈ I true, v i j) = 1 := by
      rw [← Finset.sum_union hdis, hun, hv]
    have hsum : (∑ i, σ i s * v i j) = (∑ i ∈ I true, v i j) - (∑ i ∈ I false, v i j) := by
      rw [show I true = Finset.univ.filter (fun i => s i = true) from rfl,
        show I false = Finset.univ.filter (fun i => s i = false) from rfl,
        Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      cases h : s i <;> simp [σ, sg, h]
    have hj : ¬ (1 : ℝ) / 3 < |∑ i, σ i s * v i j| := fun h =>
      hs (Set.mem_iUnion.mpr ⟨j, h⟩)
    rw [hsum, not_lt, abs_le] at hj
    cases k <;> exact ⟨by linarith [hj.1, hj.2], by linarith [hj.1, hj.2]⟩
  obtain ⟨I, hdisj, hunion, hshare⟩ := hsplit
  refine ⟨I, hdisj, hunion, hshare, ?_⟩
  intro t ht ΩB _ Q _ B hBmeas hBindep hBprob Mpart K k held z a w hw
  classical
  have hShell' := @hShell (Ω × ΩB) _ (P.prod Q) _
  let μ := P.prod Q
  let J := I (!k)
  let c : Fin n → ΩB → ℝ := fun i b => if B i b then 1 else 0
  have hc_m (i : Fin n) : Measurable (c i) := by
    let f : Bool → ℝ := fun b => if b then 1 else 0
    have hf : Measurable f := by fun_prop
    exact hf.comp (hBmeas i)
  have hc_bin (i : Fin n) (b : ΩB) : c i b = 0 ∨ c i b = 1 := by
    cases h : B i b <;> simp [c, h]
  let U : Ω × ΩB → Fin (p + p) → ℝ := fun s => ∑ i ∈ J, c i s.2 • eta i s.1
  have hUnorm : (∫ s, ‖U s‖ ∂μ) ≤ w0 :=
    masked_subset_expected_norm_le_2b5c1f9e P Q n (p + p) delta eta hd heta_meas heta_indep
      heta_center heta_bound J c hc_m hc_bin
  let q : Fin (p + p) → ℝ := fun j => (1 - t) * ∑ i ∈ J, v i j
  have hq (j : Fin (p + p)) : (1 : ℝ) / 6 ≤ q j := by
    have hj := (hshare (!k) j).1
    have ht' : (1 : ℝ) / 2 ≤ 1 - t := by linarith [ht.2]
    change _ ≤ (1 - t) * ∑ i ∈ I (!k), v i j
    calc
      (1 : ℝ) / 6 = (1 / 2) * (1 / 3) := by norm_num
      _ ≤ (1 - t) * ∑ i ∈ I (!k), v i j :=
        mul_le_mul ht' hj (by norm_num) (by linarith)
  let r : Fin (p + p) → ℝ := fun j => Real.sqrt (q j)
  have hr (j : Fin (p + p)) : (1 : ℝ) / 3 ≤ r j := by
    have hh : 0 ≤ q j := by linarith [hq j]
    have hs := Real.sq_sqrt hh
    have hnon := Real.sqrt_nonneg (q j)
    change _ ≤ Real.sqrt (q j)
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn.le) (show 0 ≤ Real.sqrt (q j) + 1 / 3 by positivity), hq j]
  have hrpos (j : Fin (p + p)) : 0 < r j := by linarith [hr j]
  let X : Fin n → Ω × ΩB → Fin (p + p) → ℝ :=
    fun i s j => if i ∈ J then ((1 + t) / r j) * (eta i s.1 j * c i s.2) else 0
  have hXm (i : Fin n) : Measurable (X i) := by
    apply measurable_pi_lambda _
    intro j
    by_cases hi : i ∈ J
    · simpa only [X, if_pos hi] using
        (measurable_const.mul ((((measurable_pi_apply j).comp (heta_meas i)).comp measurable_fst).mul
          ((hc_m i).comp measurable_snd)) :
          Measurable (fun s : Ω × ΩB => ((1 + t) / r j) * (eta i s.1 j * c i s.2)))
    · simpa [X, hi] using (measurable_const : Measurable (fun _ : Ω × ΩB => (0 : ℝ)))
  have htpos : 0 < 1 + t := by linarith [ht.1]
  have hfac (j : Fin (p + p)) : (1 + t) / r j ≤ 6 := by
    apply (div_le_iff₀ (hrpos j)).2
    linarith [ht.2, hr j]
  let V : Ω × ΩB → Fin (p + p) → ℝ := fun s => ∑ i, X i s
  have hV (s : Ω × ΩB) (j : Fin (p + p)) : V s j = ((1 + t) / r j) * U s j := by
    classical
    simp only [V, U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [← Finset.sum_filter]
    have hJ : Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [hJ]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hM (s : Ω × ΩB) (j : Fin (p + p)) : Mpart (!k) s j = r j * V s j := by
    have hU : U s j = ∑ i ∈ J, if B i s.2 then eta i s.1 j else 0 := by
      simp only [U, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      cases h : B i s.2 <;> simp [c, h]
    rw [hV, hU]
    change (1 + t) * (∑ i ∈ J, if B i s.2 then eta i s.1 j else 0) = _
    field_simp [ne_of_gt (hrpos j)]
  have hfac0 (j : Fin (p + p)) : 0 ≤ (1 + t) / r j := by positivity
  have hmeU : Measurable U := by dsimp [U]; fun_prop
  have hmeV : Measurable V := by dsimp [V]; fun_prop
  have hsize : 0 < p + p := by omega
  have hn : 0 < n := by
    by_contra! he
    have hz : n = 0 := by omega
    haveI : IsEmpty (Fin n) := by rw [hz]; infer_instance
    have hh := hv ⟨0, hsize⟩
    simp at hh
  let Γ : Matrix (Fin (p + p)) (Fin (p + p)) ℝ := 1
  have hΓi : Function.Injective Γ.mulVec := by
    intro x y h
    simpa [Γ, Matrix.one_mulVec] using h
  have hΓn (j : Fin (p + p)) : (∑ l, Γ j l ^ 2) = 1 := by
    simp [Γ, Matrix.one_apply, ite_pow]
  have hShell₁ := (hShell' (p + p) (p + p) Γ hsize hsize hΓi hΓn).1
  have heBound (i : Fin n) : ∀ᵐ s : Ω × ΩB ∂μ, ‖eta i s.1‖ ≤ delta :=
    (measurePreserving_fst (μ := P) (ν := Q)).quasiMeasurePreserving.ae (heta_bound i)
  have hXBound (i : Fin n) : ∀ᵐ s ∂μ, ‖X i s‖ ≤ 6 * delta := by
    filter_upwards [heBound i] with s hs
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    by_cases hi : i ∈ J
    · rcases hc_bin i s.2 with hc | hc
      · simp [X, hi, hc, hd]
      · simp only [X, hi, if_true, hc, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfac0 j)]
        exact mul_le_mul (hfac j) ((norm_le_pi_norm (eta i s.1) j).trans hs) (abs_nonneg _) (by norm_num)
    · simp [X, hi, hd]
  have hVUnorm (s : Ω × ΩB) : ‖V s‖ ≤ 6 * ‖U s‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    rw [hV, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hfac0 j)]
    exact mul_le_mul (hfac j) (norm_le_pi_norm (U s) j) (abs_nonneg _) (by norm_num)
  have heInt (i : Fin n) : Integrable (eta i) P :=
    Integrable.of_bound (heta_meas i).aestronglyMeasurable delta (heta_bound i)
  have hXInt (i : Fin n) : Integrable (X i) μ :=
    Integrable.of_bound (hXm i).aestronglyMeasurable _ (hXBound i)
  have hXcenter (i : Fin n) : (∫ s, X i s ∂μ) = 0 := by
    ext j
    let e : (Fin (p + p) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    have he : (∫ ω, eta i ω j ∂P) = 0 := by
      change (∫ ω, e (eta i ω) ∂P) = 0
      rw [e.integral_comp_comm (heInt i), heta_center, map_zero]
    change e (∫ s, X i s ∂μ) = 0
    rw [← e.integral_comp_comm (hXInt i)]
    by_cases hi : i ∈ J
    · change (∫ s : Ω × ΩB, (if i ∈ J then ((1 + t) / r j) * (eta i s.1 j * c i s.2) else 0) ∂μ) = 0
      simp only [if_pos hi]
      rw [integral_const_mul, integral_prod_mul (μ := P) (ν := Q) (fun ω => eta i ω j) (c i),
        he, zero_mul, mul_zero]
    · simp [e, X, hi]
  have hXi : iIndepFun X μ := by
    let Y : Fin n → Ω × ΩB → (Fin (p + p) → ℝ) × Bool :=
      fun i s => (eta i s.1, B i s.2)
    have hYm (i : Fin n) : Measurable (Y i) :=
      ((heta_meas i).comp measurable_fst).prodMk ((hBmeas i).comp measurable_snd)
    have hYi : iIndepFun Y μ := by
      let μ₁ (i : Fin n) := Measure.map (eta i) P
      let μ₂ (i : Fin n) := Measure.map (B i) Q
      haveI (i : Fin n) : IsProbabilityMeasure (μ₁ i) :=
        Measure.isProbabilityMeasure_map (heta_meas i).aemeasurable
      haveI (i : Fin n) : IsProbabilityMeasure (μ₂ i) :=
        Measure.isProbabilityMeasure_map (hBmeas i).aemeasurable
      let f : Ω → Fin n → Fin (p + p) → ℝ := fun ω i => eta i ω
      let g : ΩB → Fin n → Bool := fun b i => B i b
      have hf : Measurable f := measurable_pi_lambda _ heta_meas
      have hg : Measurable g := measurable_pi_lambda _ hBmeas
      let E := MeasurableEquiv.arrowProdEquivProdArrow (Fin (p + p) → ℝ) Bool (Fin n)
      have hE := MeasurePreserving.symm E
        (measurePreserving_arrowProdEquivProdArrow _ _ _ μ₁ μ₂)
      have h₁ : Measure.map f P = Measure.pi μ₁ :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun i => (heta_meas i).aemeasurable)).1 heta_indep
      have h₂ : Measure.map g Q = Measure.pi μ₂ :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hBmeas i).aemeasurable)).1 hBindep
      apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hYm i).aemeasurable)).2
      have hmap (i : Fin n) : Measure.map (Y i) μ = (μ₁ i).prod (μ₂ i) :=
        (Measure.map_prod_map P Q (heta_meas i) (hBmeas i)).symm
      simp only [hmap]
      change Measure.map (E.symm ∘ Prod.map f g) (P.prod Q) = _
      rw [← Measure.map_map E.symm.measurable (hf.prodMap hg), ← Measure.map_prod_map P Q hf hg,
        h₁, h₂]
      exact hE.map_eq
    let F : Fin n → ((Fin (p + p) → ℝ) × Bool) → Fin (p + p) → ℝ :=
      fun i y j => if i ∈ J then ((1 + t) / r j) * (y.1 j * (if y.2 then 1 else 0)) else 0
    have hF (i : Fin n) : Measurable (F i) := by
      apply measurable_pi_lambda _
      intro j
      let g : Bool → ℝ := fun b => if b then 1 else 0
      have hg : Measurable g := by fun_prop
      by_cases hi : i ∈ J
      · simpa only [F, if_pos hi] using (measurable_const.mul
          (((measurable_pi_apply j).comp measurable_fst).mul (hg.comp measurable_snd)) :
            Measurable (fun y : (Fin (p + p) → ℝ) × Bool => ((1 + t) / r j) * (y.1 j * g y.2)))
      · simp [F, hi]
    exact hYi.comp F hF
  have hc2 (i : Fin n) : (∫ b, c i b ^ 2 ∂Q) = (1 - t) / (1 + t) ^ 2 := by
    let S : Set ΩB := {b | B i b = true}
    have hS : MeasurableSet S := (hBmeas i) (measurableSet_singleton true)
    have he : (fun b => c i b ^ 2) = S.indicator (1 : ΩB → ℝ) := by
      funext b
      cases h : B i b <;> simp [S, c, h]
    rw [he, integral_indicator_one hS]
    exact hBprob i
  have hvar (j : Fin (p + p)) : variance (fun s => V s j) μ = 1 := by
    let Y : Fin n → Ω × ΩB → ℝ := fun i s => X i s j
    have hY (i : Fin n) : Measurable (Y i) := (measurable_pi_apply j).comp (hXm i)
    have hYi : iIndepFun Y μ := hXi.comp (fun _ x => x j) (fun _ => measurable_pi_apply j)
    have hYlp (i : Fin n) : MemLp (Y i) 2 μ :=
      MemLp.of_bound (hY i).aestronglyMeasurable _ ((hXBound i).mono fun s hs =>
        (norm_le_pi_norm (X i s) j).trans hs)
    have hsum : (fun s => V s j) = ∑ i, Y i := by
      funext s
      simp only [V, Finset.sum_apply, Y]
    have hvars (i : Fin n) : variance (Y i) μ = if i ∈ J then ((1 - t) / q j) * v i j else 0 := by
      rw [variance_eq_sub (hYlp i)]
      let e : (Fin (p + p) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
      have he : (∫ s, Y i s ∂μ) = 0 := by
        change (∫ s, e (X i s) ∂μ) = 0
        rw [e.integral_comp_comm (hXInt i), hXcenter, map_zero]
      simp only [he, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
      by_cases hi : i ∈ J
      · simp only [if_pos hi]
        have heq : (Y i)^2 = fun s : Ω × ΩB =>
            (((1 + t) / r j)^2) * ((eta i s.1 j)^2 * (c i s.2)^2) := by
          funext s
          simp [Y, X, hi, mul_pow, mul_assoc]
        rw [heq, integral_const_mul, integral_prod_mul (μ := P) (ν := Q)
          (fun ω => (eta i ω j)^2) (fun b => (c i b)^2), hc2]
        change ((1 + t) / r j)^2 * (v i j * ((1 - t) / (1 + t)^2)) = _
        have hrsq : (r j)^2 = q j := Real.sq_sqrt (by linarith [hq j])
        simp only [div_pow, hrsq]
        field_simp [ne_of_gt htpos, show q j ≠ 0 by linarith [hq j]]
      · simp [Y, X, hi]
    rw [hsum, IndepFun.variance_sum (s := Finset.univ) (fun i _ => hYlp i)
      (fun i _ j _ hij => hYi.indepFun hij)]
    simp only [hvars]
    rw [← Finset.sum_filter]
    have hJ : Finset.univ.filter (fun i => i ∈ J) = J := by ext i; simp
    rw [hJ, ← Finset.mul_sum]
    have hqj : q j ≠ 0 := by linarith [hq j]
    rw [div_mul_eq_mul_div]
    change q j / q j = 1
    exact div_self hqj
  let pr := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection Γ
  let fn := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceNorm Γ
  let reg := PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleShiftedRegion Γ
  have hpr (j : Fin (2 * (p + p))) (x : Fin (p + p) → ℝ) :
      pr j x = if h : j.val < p + p then x ⟨j.val, h⟩ else -x ⟨j.val - (p + p), by omega⟩ := by
    dsimp only [pr, PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceProjection]
    simp only [Γ, Matrix.one_mulVec]
    by_cases hj : j.val < p + p
    · rw [dif_pos hj]
      have he : Fin.cast (by omega : 2 * (p + p) = (p + p) + (p + p)) j =
          Fin.castAdd (p + p) (⟨j.val, hj⟩ : Fin (p + p)) := Fin.ext rfl
      rw [he, Fin.addCases_left]
    · rw [dif_neg hj]
      have he : Fin.cast (by omega : 2 * (p + p) = (p + p) + (p + p)) j =
          Fin.natAdd (p + p) (⟨j.val - (p + p), by omega⟩ : Fin (p + p)) := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd]
        omega
      rw [he, Fin.addCases_right]
  have hreg (b : Fin (2 * (p + p)) → ℝ) (s : ℝ) (x : Fin (p + p) → ℝ) :
      x ∈ reg b s ↔ ∀ j, pr j x ≤ b j + s := by
    rfl
  haveI : Nonempty (Fin (p + p)) := ⟨⟨0, hsize⟩⟩
  haveI : Nonempty (Fin (2 * (p + p))) := ⟨⟨0, by omega⟩⟩
  let ip (j : Fin (p + p)) : Fin (2 * (p + p)) := ⟨j.val, by have := j.isLt; omega⟩
  have hprp (j : Fin (p + p)) (x : Fin (p + p) → ℝ) : pr (ip j) x = x j := by
    rw [hpr, dif_pos j.isLt]
  have hfn (x : Fin (p + p) → ℝ) : fn x = ‖x‖ := by
    dsimp only [fn, PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported.rectangleFaceNorm]
    rw [show Γ = 1 from rfl, Matrix.one_mulVec]
  have hvarpr (j : Fin (2 * (p + p))) : variance (fun s => pr j (V s)) μ = 1 := by
    by_cases hj : j.val < p + p
    · simpa only [hpr, dif_pos hj] using hvar ⟨j.val, hj⟩
    · have hE : (fun s => pr j (V s)) = -(fun s => V s ⟨j.val - (p + p), by omega⟩) := by
        funext s
        rw [hpr, dif_neg hj]
        rfl
      rw [hE, variance_neg, hvar]
  have hVBound : ∀ᵐ s ∂μ, ‖V s‖ ≤ (n : ℝ) * (6 * delta) := by
    filter_upwards [Filter.eventually_all.mpr hXBound] with s hs
    calc
      _ ≤ ∑ i : Fin n, ‖X i s‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, 6 * delta := Finset.sum_le_sum fun i _ => hs i
      _ = _ := by simp
  have hUint : Integrable U μ := by
    apply integrable_finset_sum
    intro i _
    apply Integrable.of_bound (((hc_m i).comp measurable_snd).smul
      ((heta_meas i).comp measurable_fst)).aestronglyMeasurable delta
    filter_upwards [heBound i] with s hs
    rcases hc_bin i s.2 with h | h <;> simpa [h, hd, zero_smul, one_smul] using hs
  have hVint : Integrable V μ := integrable_finset_sum Finset.univ (fun i _ => hXInt i)
  have hVnorm : (∫ s, fn (V s) ∂μ) ≤ 6 * w0 := calc
    _ = ∫ s, ‖V s‖ ∂μ := by simp only [hfn]
    _ ≤ ∫ s, (6 : ℝ) * ‖U s‖ ∂μ :=
      integral_mono_ae hVint.norm (hUint.norm.const_mul _) (Filter.Eventually.of_forall hVUnorm)
    _ = 6 * (∫ s, ‖U s‖ ∂μ) := integral_const_mul _ _
    _ ≤ 6 * w0 := mul_le_mul_of_nonneg_left hUnorm (by norm_num)
  let F : Ω × ΩB → (Fin (p + p) → ℝ) := fun s => Mpart k held + Mpart (!k) s
  let D : Set (Fin (p + p) → ℝ) := {x | (⨆ j, x j + z j) ∈ Set.Icc a (a + w)}
  let off : Fin (p + p) → ℝ := fun j => Mpart k held j + z j
  have hF (s : Ω × ΩB) (j : Fin (p + p)) : F s j + z j = r j * V s j + off j := by
    change Mpart k held j + Mpart (!k) s j + z j = _
    rw [hM]
    ring
  have hmF : Measurable F := by
    apply measurable_pi_lambda _
    intro j
    have hm := (measurable_pi_apply j).comp hmeV
    have hf : (fun s => F s j) = fun s => Mpart k held j + r j * V s j := by
      funext s
      change Mpart k held j + Mpart (!k) s j = _
      rw [hM]
    rw [hf]
    exact measurable_const.add (measurable_const.mul hm)
  have hmD : MeasurableSet D :=
    (Measurable.iSup fun j => (measurable_pi_apply j).add measurable_const) measurableSet_Icc
  have hmap : (K k held).real D = μ.real (F ⁻¹' D) := by
    change (Measure.map F μ).real D = _
    simp only [Measure.real_def, Measure.map_apply hmF hmD]
  let b : Fin (2 * (p + p)) → ℝ :=
    fun j => if h : j.val < p + p then (a - off ⟨j.val, h⟩) / r ⟨j.val, h⟩
      else (n : ℝ) * (6 * delta)
  let s0 : ℝ := 3 * w
  have hs0 : 0 < s0 := by dsimp [s0]; positivity
  let T : Set (Ω × ΩB) := {s | V s ∈ reg b s0 \ reg b (-s0)}
  let A : Set (Ω × ΩB) := {s | ‖V s‖ ≤ (n : ℝ) * (6 * delta)}
  have hAE : (fun s : Ω × ΩB => s ∈ F ⁻¹' D) =ᶠ[ae μ]
      (fun s => s ∈ (F ⁻¹' D) ∩ A) := by
    filter_upwards [hVBound] with s hs
    have hA : s ∈ A := hs
    simp [hA]
  have hsub : (F ⁻¹' D) ∩ A ⊆ T := by
    rintro s ⟨hs, hsA⟩
    have ha : a ≤ ⨆ j, F s j + z j := hs.1
    have hz : (⨆ j, F s j + z j) ≤ a + w := hs.2
    have hl (j : Fin (p + p)) : w ≤ r j * s0 := by
      dsimp only [s0]
      nlinarith [mul_nonneg (sub_nonneg.mpr (hr j)) hw.le]
    refine ⟨(hreg _ _ _).2 fun j => ?_, fun hin => ?_⟩
    · rw [hpr]
      by_cases hj : j.val < p + p
      · rw [dif_pos hj]
        simp only [b, dif_pos hj]
        let j' : Fin (p + p) := ⟨j.val, hj⟩
        change V s j' ≤ (a - off j') / r j' + s0
        have h := (le_ciSup (Set.finite_range (fun l => F s l + z l)).bddAbove j').trans hz
        rw [hF] at h
        have hh : ((a - off j') / r j') * r j' = a - off j' := by
          field_simp [ne_of_gt (hrpos j')]
        have hm : V s j' * r j' ≤ ((a - off j') / r j' + s0) * r j' := by
          rw [add_mul, hh]
          linarith [hl j']
        apply (le_div_iff₀ (hrpos j')).2 at hm
        rwa [mul_div_cancel_right₀ _ (ne_of_gt (hrpos j'))] at hm
      · rw [dif_neg hj]
        simp only [b, dif_neg hj]
        have h := (norm_le_pi_norm (V s) ⟨j.val - (p + p), by omega⟩).trans hsA
        rw [Real.norm_eq_abs] at h
        linarith [(abs_le.mp h).1, hs0.le]
    · have hb := (hreg _ _ _).1 hin
      have hu : (⨆ j, F s j + z j) ≤ a - w := by
        apply ciSup_le
        intro j
        have h := hb (ip j)
        rw [hprp] at h
        change V s j ≤ (if h : (ip j).val < p + p then
          (a - off ⟨(ip j).val, h⟩) / r ⟨(ip j).val, h⟩ else _) + -s0 at h
        rw [dif_pos j.isLt] at h
        change V s j ≤ (a - off j) / r j + -s0 at h
        have he : ((a - off j) / r j) * r j = a - off j := by
          field_simp [ne_of_gt (hrpos j)]
        have hh := mul_le_mul_of_nonneg_right h (hrpos j).le
        rw [add_mul, he, neg_mul] at hh
        rw [hF]
        linarith [hl j]
      linarith
  have hshell := hShell₁ n X (6 * delta) 1 hn hXm hXi hXcenter
    (fun i => (hXBound i).mono fun s hs => by simpa only [← hfn (X i s)] using hs)
    (by norm_num) hvarpr (fun _ => 0) measurable_const
    (indepFun_const_left 0 (fun s i => X i s)) b s0 hs0
  have hprob : μ.real (F ⁻¹' D) ≤ μ.real T :=
    (measureReal_congr hAE).le.trans (measureReal_mono hsub)
  let L₂ : ℝ := Real.log (Real.exp 1 * ((p + p : ℕ) : ℝ))
  let W : ℝ := ∫ s, fn (V s) ∂μ
  simp only [div_one, add_zero] at hshell
  have hShellBound : μ.real T ≤ C * min 1 (min ((s0 + 6 * delta) * W)
      ((s0 + 6 * delta) * Real.sqrt L₂)) := hshell
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hL1 : (1 : ℝ) ≤ L := by
    change 1 ≤ Real.log (Real.exp 1 * (p : ℝ))
    rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hp0), Real.log_exp]
    linarith [Real.log_nonneg hpR]
  have hL₂ : L₂ = L + Real.log 2 := by
    change Real.log (Real.exp 1 * ((p + p : ℕ) : ℝ)) = Real.log (Real.exp 1 * (p : ℝ)) + _
    rw [Nat.cast_add, show Real.exp 1 * ((p : ℝ) + (p : ℝ)) = (Real.exp 1 * (p : ℝ)) * 2 by ring,
      Real.log_mul (ne_of_gt (by positivity)) (by norm_num)]
  have hsqrt : Real.sqrt L₂ ≤ 6 * Real.sqrt L := calc
    _ ≤ Real.sqrt (36 * L) := Real.sqrt_le_sqrt (by rw [hL₂]; linarith [Real.log_two_lt_d9])
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36), show Real.sqrt 36 = 6 by norm_num]
  have hkap : 0 ≤ kappa := (le_min (Real.sqrt_nonneg L)
    (integral_nonneg fun _ => norm_nonneg _)).trans hkappa
  have hlen0 : 0 ≤ s0 + 6 * delta := by positivity
  have hlen : s0 + 6 * delta ≤ 6 * (w + delta) := by dsimp [s0]; linarith
  have hminimum : min W (Real.sqrt L₂) ≤ 6 * kappa := by
    rcases le_total (Real.sqrt L) w0 with h | h
    · have hk : Real.sqrt L ≤ kappa := by rwa [min_eq_left h] at hkappa
      exact (min_le_right _ _).trans (hsqrt.trans (mul_le_mul_of_nonneg_left hk (by norm_num)))
    · have hk : w0 ≤ kappa := by rwa [min_eq_right h] at hkappa
      exact (min_le_left _ _).trans (hVnorm.trans (mul_le_mul_of_nonneg_left hk (by norm_num)))
  have hfactor : min ((s0 + 6 * delta) * W) ((s0 + 6 * delta) * Real.sqrt L₂) =
      (s0 + 6 * delta) * min W (Real.sqrt L₂) := by
    rcases le_total W (Real.sqrt L₂) with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h hlen0)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h hlen0)]
  change (K k held).real D ≤ _
  calc
    _ = μ.real (F ⁻¹' D) := hmap
    _ ≤ μ.real T := hprob
    _ ≤ C * min 1 (min ((s0 + 6 * delta) * W) ((s0 + 6 * delta) * Real.sqrt L₂)) := hShellBound
    _ ≤ C * ((s0 + 6 * delta) * min W (Real.sqrt L₂)) := by
      rw [← hfactor]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    _ ≤ C * ((6 * (w + delta)) * (6 * kappa)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact (mul_le_mul_of_nonneg_left hminimum hlen0).trans
        (mul_le_mul_of_nonneg_right hlen (by positivity))
    _ = _ := by ring
  /- @proof-region region.target-node.session.5d6a87917d8dc105 end -/

end Statlib.Imported

