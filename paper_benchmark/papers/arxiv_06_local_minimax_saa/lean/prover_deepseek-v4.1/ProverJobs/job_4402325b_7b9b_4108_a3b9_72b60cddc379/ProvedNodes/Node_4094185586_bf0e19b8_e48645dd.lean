import Lean
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Vocabulary
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Base
import ProverJobs.job_4402325b_7b9b_4108_a3b9_72b60cddc379.ProvedNodes.Node_213567025_0039809e_9211c83a

namespace PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_4402325b_7b9b_4108_a3b9_72b60cddc379.Statlib.Imported

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Matrix
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem uniform_policy_net_approximation_bf0e19b8 : ∀ {T : Type*} [MetricSpace T] [CompactSpace T] [Nonempty T]
    [MeasurableSpace T] [BorelSpace T]
    (d N : ℕ)
    (Ω : Set (Vec d))
    (hΩ_nonempty : Ω.Nonempty)
    (hΩ_compact : IsCompact Ω)
    (hΩ_convex : Convex ℝ Ω)
    (θ : T → Vec d) (hθ : Continuous θ)
    (ν : T → Measure (Vec N))
    (hν_prob : ∀ t : T, IsProbabilityMeasure (ν t))
    (hν_cont : ∀ t : T,
      Tendsto
        (fun s : T =>
          sSup { y : ℝ |
            ∃ A : Set (Vec N), MeasurableSet A ∧
              y = |(ν s).real A - (ν t).real A| })
        (𝓝 t) (𝓝 (0 : ℝ))),
    (∀ (π : Vec N → Vec d), Measurable π → (∀ x : Vec N, π x ∈ Ω) →
      (∀ t : T, Integrable (fun x : Vec N => eucDot (π x) (θ t)) (ν t)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : T,
        |supportFunction Ω (θ t) -
          ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| ≤ C)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s t : T, dist s t < ρ →
        ∀ (π : Vec N → Vec d), Measurable π → (∀ x : Vec N, π x ∈ Ω) →
          |(supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| ≤ ε) ∧
    (∀ ε : ℝ, 0 < ε → ∃ F : Finset T, F.Nonempty ∧
      ∀ (π : Vec N → Vec d), Measurable π → (∀ x : Vec N, π x ∈ Ω) →
        ∀ t : T, ∃ s ∈ F,
          |(supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)) -
            (supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s))| ≤ ε) := by
  /- @proof-region region.target-node.session.dbf73d572cb26c22 begin -/
  intro T _ _ _ _ _ d N Ω hΩ_nonempty hΩ_compact hΩ_convex θ hθ ν hν_prob hν_cont
  let l1 : Vec d → ℝ := fun x => ∑ i : Fin d, |x i|
  have hl1_cont : Continuous l1 := by
    dsimp [l1]
    fun_prop
  have hl1_nonneg : ∀ x : Vec d, 0 ≤ l1 x := by
    intro x
    dsimp [l1]
    exact Finset.sum_nonneg fun i _ => abs_nonneg (x i)
  have hl1_coord_le : ∀ (x : Vec d) (i : Fin d), |x i| ≤ l1 x := by
    intro x i
    dsimp [l1]
    exact Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
  obtain ⟨wmax, hwmax_mem, hwmax⟩ :=
    hΩ_compact.exists_isMaxOn hΩ_nonempty hl1_cont.continuousOn
  let CΩ : ℝ := l1 wmax
  have hCΩ_nonneg : 0 ≤ CΩ := hl1_nonneg wmax
  have hCΩ_bound : ∀ w ∈ Ω, l1 w ≤ CΩ := by
    intro w hw
    exact hwmax hw
  obtain ⟨tmax, _, htmax⟩ :=
    isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (Set.univ : Set T).Nonempty)
      (hl1_cont.comp hθ).continuousOn
  let Cθ : ℝ := l1 (θ tmax)
  have hCθ_nonneg : 0 ≤ Cθ := hl1_nonneg (θ tmax)
  have hCθ_bound : ∀ t : T, l1 (θ t) ≤ Cθ := by
    intro t
    exact htmax (Set.mem_univ t)
  have hdot_bound : ∀ (w z : Vec d), w ∈ Ω → |eucDot w z| ≤ CΩ * l1 z := by
    intro w z hw
    have hwcoord : ∀ i : Fin d, |w i| ≤ CΩ := fun i =>
      le_trans (hl1_coord_le w i) (hCΩ_bound w hw)
    calc
      |eucDot w z| = |∑ i : Fin d, w i * z i| := rfl
      _ ≤ ∑ i : Fin d, |w i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, |w i| * |z i| := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [abs_mul]
      _ ≤ ∑ i : Fin d, CΩ * |z i| := by
        refine Finset.sum_le_sum ?_
        intro i _
        exact mul_le_mul_of_nonneg_right (hwcoord i) (abs_nonneg (z i))
      _ = CΩ * l1 z := by
        dsimp [l1]
        rw [Finset.mul_sum]
  obtain ⟨w0, hw0⟩ := hΩ_nonempty
  haveI : Nonempty Ω := ⟨w0, hw0⟩
  have hsupport_upper : ∀ z : Vec d, supportFunction Ω z ≤ CΩ * l1 z := by
    intro z
    dsimp [supportFunction]
    exact ciSup_le fun w : Ω =>
      (abs_le.mp (hdot_bound (w : Vec d) z w.2)).2
  have hsupport_lower : ∀ z : Vec d, -(CΩ * l1 z) ≤ supportFunction Ω z := by
    intro z
    have hbdd : BddAbove (Set.range fun w : Ω => eucDot (w : Vec d) z) := by
      refine ⟨CΩ * l1 z, ?_⟩
      rintro _ ⟨w, rfl⟩
      exact (abs_le.mp (hdot_bound (w : Vec d) z w.2)).2
    have hle : eucDot w0 z ≤ supportFunction Ω z := by
      dsimp [supportFunction]
      exact le_ciSup hbdd ⟨w0, hw0⟩
    have hlow : -(CΩ * l1 z) ≤ eucDot w0 z :=
      (abs_le.mp (hdot_bound w0 z hw0)).1
    linarith
  have hsupport_abs : ∀ z : Vec d, |supportFunction Ω z| ≤ CΩ * l1 z := by
    intro z
    exact abs_le.mpr ⟨hsupport_lower z, hsupport_upper z⟩
  have hsupport_ge : ∀ (w : Vec d), w ∈ Ω → ∀ z : Vec d,
      eucDot w z ≤ supportFunction Ω z := by
    intro w hw z
    have hbdd : BddAbove (Set.range fun v : Ω => eucDot (v : Vec d) z) := by
      refine ⟨CΩ * l1 z, ?_⟩
      rintro _ ⟨v, rfl⟩
      exact (abs_le.mp (hdot_bound (v : Vec d) z v.2)).2
    dsimp [supportFunction]
    exact le_ciSup hbdd ⟨w, hw⟩
  have heucDot_sub_right : ∀ (w z y : Vec d),
      eucDot w (z - y) = eucDot w z - eucDot w y := by
    intro w z y
    dsimp [eucDot]
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  have hl1_neg : ∀ x : Vec d, l1 (-x) = l1 x := by
    intro x
    dsimp [l1]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp
  have hsupport_lipschitz : ∀ z y : Vec d,
      |supportFunction Ω z - supportFunction Ω y| ≤ CΩ * l1 (z - y) := by
    intro z y
    have hzy : supportFunction Ω z ≤ supportFunction Ω y + CΩ * l1 (z - y) := by
      change (⨆ w : Ω, eucDot (w : Vec d) z) ≤
        supportFunction Ω y + CΩ * l1 (z - y)
      refine ciSup_le fun w : Ω => ?_
      have hw_y : eucDot (w : Vec d) y ≤ supportFunction Ω y :=
        hsupport_ge (w : Vec d) w.2 y
      have hw_diff_abs : |eucDot (w : Vec d) (z - y)| ≤ CΩ * l1 (z - y) :=
        hdot_bound (w : Vec d) (z - y) w.2
      have hw_diff : eucDot (w : Vec d) (z - y) ≤ CΩ * l1 (z - y) :=
        le_trans (le_abs_self _) hw_diff_abs
      have hlin := heucDot_sub_right (w : Vec d) z y
      linarith
    have hyz : supportFunction Ω y ≤ supportFunction Ω z + CΩ * l1 (y - z) := by
      change (⨆ w : Ω, eucDot (w : Vec d) y) ≤
        supportFunction Ω z + CΩ * l1 (y - z)
      refine ciSup_le fun w : Ω => ?_
      have hw_z : eucDot (w : Vec d) z ≤ supportFunction Ω z :=
        hsupport_ge (w : Vec d) w.2 z
      have hw_diff_abs : |eucDot (w : Vec d) (y - z)| ≤ CΩ * l1 (y - z) :=
        hdot_bound (w : Vec d) (y - z) w.2
      have hw_diff : eucDot (w : Vec d) (y - z) ≤ CΩ * l1 (y - z) :=
        le_trans (le_abs_self _) hw_diff_abs
      have hlin := heucDot_sub_right (w : Vec d) y z
      linarith
    have hnegvec : y - z = -(z - y) := by abel
    have hys : supportFunction Ω y ≤ supportFunction Ω z + CΩ * l1 (z - y) := by
      rw [hnegvec, hl1_neg] at hyz
      exact hyz
    rw [abs_le]
    constructor <;> linarith
  have hintegral_abs_le : ∀ (t : T) (f : Vec N → ℝ), Measurable f →
      ∀ (B : ℝ), 0 ≤ B → (∀ x : Vec N, |f x| ≤ B) →
      |∫ x : Vec N, f x ∂(ν t)| ≤ B := by
    intro t f hf B hB hfB
    haveI := hν_prob t
    have hf_int : Integrable f (ν t) :=
      Integrable.of_bound hf.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun x => by
          simpa [Real.norm_eq_abs] using hfB x)
    have hfabs_int : Integrable (fun x : Vec N => |f x|) (ν t) := hf_int.abs
    have hconst_int : Integrable (fun _ : Vec N => B) (ν t) :=
      Integrable.of_bound measurable_const.aestronglyMeasurable B
        (Filter.Eventually.of_forall fun _ => by
          rw [Real.norm_eq_abs, abs_of_nonneg hB])
    have hmono : (∫ x : Vec N, |f x| ∂(ν t)) ≤ ∫ _ : Vec N, B ∂(ν t) :=
      MeasureTheory.integral_mono hfabs_int hconst_int (fun x => hfB x)
    have hconst_eq : (∫ _ : Vec N, B ∂(ν t)) = B := by
      rw [MeasureTheory.integral_const]
      simp
    calc
      |∫ x : Vec N, f x ∂(ν t)| ≤ ∫ x : Vec N, |f x| ∂(ν t) :=
        MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ _ : Vec N, B ∂(ν t) := hmono
      _ = B := hconst_eq
  let M : ℝ := CΩ * Cθ
  have hM_nonneg : 0 ≤ M := mul_nonneg hCΩ_nonneg hCθ_nonneg
  let δ : T → T → ℝ := fun s t =>
    sSup { y : ℝ | ∃ A : Set (Vec N), MeasurableSet A ∧
      y = |(ν s).real A - (ν t).real A| }
  have h1 : ∀ (π : Vec N → Vec d), Measurable π →
      (∀ x : Vec N, π x ∈ Ω) →
      (∀ t : T, Integrable (fun x : Vec N => eucDot (π x) (θ t)) (ν t)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : T,
        |supportFunction Ω (θ t) -
          ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| ≤ C) := by
    intro π hπ hπΩ
    have hdot_cont : ∀ z : Vec d, Continuous (fun w : Vec d => eucDot w z) := by
      intro z
      dsimp [eucDot]
      fun_prop
    have hint : ∀ t : T, Integrable (fun x : Vec N => eucDot (π x) (θ t)) (ν t) := by
      intro t
      have hmeas : Measurable (fun x : Vec N => eucDot (π x) (θ t)) :=
        (hdot_cont (θ t)).measurable.comp hπ
      refine Integrable.of_bound hmeas.aestronglyMeasurable (CΩ * l1 (θ t)) ?_
      refine Filter.Eventually.of_forall ?_
      intro x
      simpa [Real.norm_eq_abs] using hdot_bound (π x) (θ t) (hπΩ x)
    refine ⟨hint, ?_⟩
    refine ⟨2 * M, ?_, ?_⟩
    · linarith
    · intro t
      have hspM : |supportFunction Ω (θ t)| ≤ M := by
        have h := hsupport_abs (θ t)
        have h2 := hCθ_bound t
        exact le_trans h (mul_le_mul_of_nonneg_left h2 hCΩ_nonneg)
      have hmeas : Measurable (fun x : Vec N => eucDot (π x) (θ t)) :=
        (hdot_cont (θ t)).measurable.comp hπ
      have hfbound : ∀ x : Vec N, |eucDot (π x) (θ t)| ≤ M := by
        intro x
        have h1 := hdot_bound (π x) (θ t) (hπΩ x)
        have h2 := hCθ_bound t
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hCΩ_nonneg)
      have hintM : |∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| ≤ M :=
        hintegral_abs_le t (fun x : Vec N => eucDot (π x) (θ t)) hmeas M hM_nonneg hfbound
      have htri : |supportFunction Ω (θ t) -
            ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)|
          ≤ |supportFunction Ω (θ t)| +
            |∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)| := by
        have := abs_add_le (supportFunction Ω (θ t))
          (-(∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)))
        simpa [sub_eq_add_neg] using this
      linarith
  have h2 : ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧
      ∀ s t : T, dist s t < ρ →
        ∀ (π : Vec N → Vec d), Measurable π → (∀ x : Vec N, π x ∈ Ω) →
          |(supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| ≤ ε := by
    have hq_bound : ∀ (s t : T) (π : Vec N → Vec d), Measurable π →
        (∀ x : Vec N, π x ∈ Ω) →
        |(supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| ≤
          2 * CΩ * l1 (θ s - θ t) + 2 * M * δ s t := by
      intro s t π hπ hπΩ
      let fs : Vec N → ℝ := fun x => eucDot (π x) (θ s)
      let ft : Vec N → ℝ := fun x => eucDot (π x) (θ t)
      let fst : Vec N → ℝ := fun x => eucDot (π x) (θ s - θ t)
      have hdot_cont : ∀ z : Vec d, Continuous (fun w : Vec d => eucDot w z) := by
        intro z
        dsimp [eucDot]
        fun_prop
      have hmeas : ∀ z : Vec d, Measurable (fun x : Vec N => eucDot (π x) z) := by
        intro z
        exact (hdot_cont z).measurable.comp hπ
      have hint_on : ∀ (u : T) (z : Vec d),
          Integrable (fun x : Vec N => eucDot (π x) z) (ν u) := by
        intro u z
        haveI := hν_prob u
        refine Integrable.of_bound (hmeas z).aestronglyMeasurable (CΩ * l1 z) ?_
        refine Filter.Eventually.of_forall ?_
        intro x
        simpa [Real.norm_eq_abs] using hdot_bound (π x) z (hπΩ x)
      haveI hsprob := hν_prob s
      haveI htprob := hν_prob t
      have hδ_bdd : BddAbove { y : ℝ | ∃ A : Set (Vec N), MeasurableSet A ∧
          y = |(ν s).real A - (ν t).real A| } := by
        refine ⟨1, ?_⟩
        rintro y ⟨A, hA, rfl⟩
        have hs_nonneg : 0 ≤ (ν s).real A := MeasureTheory.measureReal_nonneg
        have ht_nonneg : 0 ≤ (ν t).real A := MeasureTheory.measureReal_nonneg
        have hs_le_one : (ν s).real A ≤ 1 := by
          have hm := MeasureTheory.measureReal_mono (μ := ν s)
            (s₁ := A) (s₂ := Set.univ) (Set.subset_univ A)
          simpa using hm
        have ht_le_one : (ν t).real A ≤ 1 := by
          have hm := MeasureTheory.measureReal_mono (μ := ν t)
            (s₁ := A) (s₂ := Set.univ) (Set.subset_univ A)
          simpa using hm
        rw [abs_le]
        constructor <;> linarith
      have hδ_nonneg : 0 ≤ δ s t := by
        have hmem0 : (0 : ℝ) ∈ { y : ℝ | ∃ A : Set (Vec N), MeasurableSet A ∧
            y = |(ν s).real A - (ν t).real A| } := by
          refine ⟨∅, MeasurableSet.empty, ?_⟩
          simp
        dsimp [δ]
        exact le_csSup hδ_bdd hmem0
      have hδ_bound : ∀ A : Set (Vec N), MeasurableSet A →
          |(ν s).real A - (ν t).real A| ≤ δ s t := by
        intro A hA
        dsimp [δ]
        exact le_csSup hδ_bdd ⟨A, hA, rfl⟩
      have hsub_s : (∫ x : Vec N, fs x - ft x ∂(ν s)) =
          (∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν s)) :=
        MeasureTheory.integral_sub (hint_on s (θ s)) (hint_on s (θ t))
      have hcongr : (∫ x : Vec N, fs x - ft x ∂(ν s)) =
          ∫ x : Vec N, fst x ∂(ν s) := by
        apply MeasureTheory.integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          dsimp [fs, ft, fst]
          exact (heucDot_sub_right (π x) (θ s) (θ t)).symm
      have hsplit :
          (∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t)) =
            (∫ x : Vec N, fst x ∂(ν s)) +
              ((∫ x : Vec N, ft x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))) := by
        calc
          (∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t)) =
              ((∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν s))) +
                ((∫ x : Vec N, ft x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))) := by
            ring
          _ = (∫ x : Vec N, fs x - ft x ∂(ν s)) +
                ((∫ x : Vec N, ft x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))) := by
            rw [← hsub_s]
          _ = (∫ x : Vec N, fst x ∂(ν s)) +
                ((∫ x : Vec N, ft x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))) := by
            rw [hcongr]
      have hfst_meas : Measurable fst := by
        dsimp [fst]
        exact hmeas (θ s - θ t)
      have hfst_bound : ∀ x : Vec N, |fst x| ≤ CΩ * l1 (θ s - θ t) := by
        intro x
        dsimp [fst]
        exact hdot_bound (π x) (θ s - θ t) (hπΩ x)
      have h1_bound : |∫ x : Vec N, fst x ∂(ν s)| ≤ CΩ * l1 (θ s - θ t) :=
        hintegral_abs_le s fst hfst_meas (CΩ * l1 (θ s - θ t))
          (mul_nonneg hCΩ_nonneg (hl1_nonneg _)) hfst_bound
      have hft_meas : Measurable ft := by
        dsimp [ft]
        exact hmeas (θ t)
      have hft_bound_M : ∀ x : Vec N, |ft x| ≤ M := by
        intro x
        dsimp [ft]
        have h1 := hdot_bound (π x) (θ t) (hπΩ x)
        have h2 := hCθ_bound t
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hCΩ_nonneg)
      have h2_bound :
          |(∫ x : Vec N, ft x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))| ≤
            2 * M * δ s t :=
        integral_tv_set_sup_bound_0039809e (ν s) (ν t) M (δ s t)
          hM_nonneg hδ_nonneg hδ_bound ft hft_meas hft_bound_M
      have hI_bound :
          |(∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))| ≤
            CΩ * l1 (θ s - θ t) + 2 * M * δ s t := by
        rw [hsplit]
        calc
          |(∫ x : Vec N, fst x ∂(ν s)) +
              ((∫ x : Vec N, ft x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t)))|
              ≤ |∫ x : Vec N, fst x ∂(ν s)| +
                |(∫ x : Vec N, ft x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))| :=
            abs_add_le _ _
          _ ≤ CΩ * l1 (θ s - θ t) + 2 * M * δ s t := by
            linarith
      have hqeq :
          (supportFunction Ω (θ s) - ∫ x : Vec N, fs x ∂(ν s)) -
            (supportFunction Ω (θ t) - ∫ x : Vec N, ft x ∂(ν t)) =
          (supportFunction Ω (θ s) - supportFunction Ω (θ t)) -
            ((∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))) := by
        ring
      rw [hqeq]
      calc
        |(supportFunction Ω (θ s) - supportFunction Ω (θ t)) -
            ((∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t)))|
            = |(supportFunction Ω (θ s) - supportFunction Ω (θ t)) +
                (-((∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))))| := by
          rw [sub_eq_add_neg]
        _ ≤ |supportFunction Ω (θ s) - supportFunction Ω (θ t)| +
              |(∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))| := by
          have hle := abs_add_le
            (supportFunction Ω (θ s) - supportFunction Ω (θ t))
            (-((∫ x : Vec N, fs x ∂(ν s)) - (∫ x : Vec N, ft x ∂(ν t))))
          rw [abs_neg] at hle
          exact hle
        _ ≤ 2 * CΩ * l1 (θ s - θ t) + 2 * M * δ s t := by
          have hsup := hsupport_lipschitz (θ s) (θ t)
          linarith
    intro ε hε
    let η : ℝ := ε / 2
    have hηpos : 0 < η := by
      dsimp [η]
      linarith
    have hpoint : ∀ t0 : T, ∃ r : ℝ, 0 < r ∧
        ∀ s : T, dist s t0 < r → ∀ (π : Vec N → Vec d), Measurable π →
          (∀ x : Vec N, π x ∈ Ω) →
          |(supportFunction Ω (θ s) -
                ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
              (supportFunction Ω (θ t0) -
                ∫ x : Vec N, eucDot (π x) (θ t0) ∂(ν t0))| ≤ η := by
      intro t0
      let F : T → ℝ := fun s =>
        2 * CΩ * l1 (θ s - θ t0) + 2 * M * δ s t0
      have hcont_l1 : Tendsto (fun s : T => l1 (θ s - θ t0)) (𝓝 t0) (𝓝 0) := by
        have hc : Continuous (fun s : T => l1 (θ s - θ t0)) :=
          hl1_cont.comp (hθ.sub continuous_const)
        simpa [l1] using hc.tendsto t0
      have hterm1 : Tendsto (fun s : T => (2 * CΩ) * l1 (θ s - θ t0))
          (𝓝 t0) (𝓝 0) := by
        simpa using hcont_l1.const_mul (2 * CΩ)
      have hδt : Tendsto (fun s : T => δ s t0) (𝓝 t0) (𝓝 0) := by
        simpa [δ] using hν_cont t0
      have hterm2 : Tendsto (fun s : T => (2 * M) * δ s t0)
          (𝓝 t0) (𝓝 0) := by
        simpa using hδt.const_mul (2 * M)
      have he1 : ∀ᶠ s in 𝓝 t0, (2 * CΩ) * l1 (θ s - θ t0) < η / 2 :=
        hterm1.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 2))
      have he2 : ∀ᶠ s in 𝓝 t0, (2 * M) * δ s t0 < η / 2 :=
        hterm2.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < η / 2))
      have hmem : {s : T | F s < η} ∈ 𝓝 t0 := by
        exact (he1.and he2).mono fun s hs => by
          dsimp [F]
          linarith [hs.1, hs.2]
      obtain ⟨r0, hr0pos, hr0sub⟩ := Metric.mem_nhds_iff.mp hmem
      refine ⟨r0, hr0pos, ?_⟩
      intro s hs π hπ hπΩ
      have hFs : F s < η := hr0sub (Metric.mem_ball.mpr hs)
      have hq := hq_bound s t0 π hπ hπΩ
      linarith
    let r : T → ℝ := fun t0 => Classical.choose (hpoint t0)
    have hr : ∀ t0 : T, 0 < r t0 ∧
        ∀ s : T, dist s t0 < r t0 → ∀ (π : Vec N → Vec d), Measurable π →
          (∀ x : Vec N, π x ∈ Ω) →
          |(supportFunction Ω (θ s) -
                ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
              (supportFunction Ω (θ t0) -
                ∫ x : Vec N, eucDot (π x) (θ t0) ∂(ν t0))| ≤ η :=
      fun t0 => Classical.choose_spec (hpoint t0)
    have hcover : (Set.univ : Set T) ⊆
        ⋃ t0 : T, Metric.ball t0 (r t0 / 2) := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      exact Metric.mem_ball_self (half_pos (hr x).1)
    obtain ⟨S, hScover⟩ := isCompact_univ.elim_finite_subcover
      (fun t0 : T => Metric.ball t0 (r t0 / 2))
      (fun _ => Metric.isOpen_ball) hcover
    have hSne : S.Nonempty := by
      let t0 : T := Classical.arbitrary T
      have hmem := hScover (Set.mem_univ t0)
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨i, hiS, -⟩ := hmem
      exact ⟨i, hiS⟩
    let D : Finset ℝ := S.image (fun i => r i / 2)
    have hDne : D.Nonempty := Finset.image_nonempty.mpr hSne
    let ρ : ℝ := D.min' hDne
    have hρpos : 0 < ρ := by
      have hmem := Finset.min'_mem D hDne
      obtain ⟨i, _, hi_eq⟩ := Finset.mem_image.mp hmem
      dsimp [ρ]
      rw [show D.min' hDne = r i / 2 from hi_eq.symm]
      exact half_pos (hr i).1
    have hρle : ∀ i ∈ S, ρ ≤ r i / 2 := by
      intro i hi
      dsimp [ρ]
      exact Finset.min'_le D (r i / 2) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    refine ⟨ρ, hρpos, ?_⟩
    intro s t hst π hπ hπΩ
    have hsmem := hScover (Set.mem_univ s)
    simp only [Set.mem_iUnion] at hsmem
    obtain ⟨i, hiS, hsball⟩ := hsmem
    have hsi_half : dist s i < r i / 2 := Metric.mem_ball.mp hsball
    have hts_half : dist t s < r i / 2 := by
      rw [dist_comm]
      exact lt_of_lt_of_le hst (hρle i hiS)
    have hsi_r : dist s i < r i := by
      have hpos := (hr i).1
      linarith
    have hti_r : dist t i < r i := by
      have htri := dist_triangle t s i
      have hpos := (hr i).1
      linarith
    have hs_bound := (hr i).2 s hsi_r π hπ hπΩ
    have ht_bound := (hr i).2 t hti_r π hπ hπΩ
    have hqi_t_abs : |(supportFunction Ω (θ i) -
          ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i)) -
        (supportFunction Ω (θ t) -
          ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| =
        |(supportFunction Ω (θ t) -
            ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)) -
          (supportFunction Ω (θ i) -
            ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i))| := by
      exact abs_sub_comm _ _
    have htri_q :
        |(supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| ≤
          |(supportFunction Ω (θ s) -
                ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
              (supportFunction Ω (θ i) -
                ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i))| +
            |(supportFunction Ω (θ i) -
                ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i)) -
              (supportFunction Ω (θ t) -
                ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| := by
      have h := abs_add_le
        ((supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
            (supportFunction Ω (θ i) -
              ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i)))
        ((supportFunction Ω (θ i) -
              ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i)) -
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)))
      have heq :
          ((supportFunction Ω (θ s) -
                ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
              (supportFunction Ω (θ i) -
                ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i))) +
            ((supportFunction Ω (θ i) -
                ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i)) -
              (supportFunction Ω (θ t) -
                ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))) =
          (supportFunction Ω (θ s) -
                ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
              (supportFunction Ω (θ t) -
                ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)) := by
        ring
      rwa [heq] at h
    have hqi_t_le :
        |(supportFunction Ω (θ i) -
              ∫ x : Vec N, eucDot (π x) (θ i) ∂(ν i)) -
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| ≤ η := by
      rw [hqi_t_abs]
      exact ht_bound
    have hfinal_le :
        |(supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s)) -
            (supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t))| ≤ η + η :=
      by linarith [htri_q, hs_bound, hqi_t_le]
    have hsum : η + η = ε := by
      dsimp [η]
      ring
    linarith
  have h3 : ∀ ε : ℝ, 0 < ε → ∃ F : Finset T, F.Nonempty ∧
      ∀ (π : Vec N → Vec d), Measurable π → (∀ x : Vec N, π x ∈ Ω) →
        ∀ t : T, ∃ s ∈ F,
          |(supportFunction Ω (θ t) -
              ∫ x : Vec N, eucDot (π x) (θ t) ∂(ν t)) -
            (supportFunction Ω (θ s) -
              ∫ x : Vec N, eucDot (π x) (θ s) ∂(ν s))| ≤ ε := by
    intro ε hε
    obtain ⟨ρ, hρpos, hρbound⟩ := h2 ε hε
    have hcover : (Set.univ : Set T) ⊆
        ⋃ t0 : T, Metric.ball t0 (ρ / 2) := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨x, ?_⟩
      exact Metric.mem_ball_self (half_pos hρpos)
    obtain ⟨F, hFcover⟩ := isCompact_univ.elim_finite_subcover
      (fun t0 : T => Metric.ball t0 (ρ / 2))
      (fun _ => Metric.isOpen_ball) hcover
    have hFne : F.Nonempty := by
      let t0 : T := Classical.arbitrary T
      have hmem := hFcover (Set.mem_univ t0)
      simp only [Set.mem_iUnion] at hmem
      obtain ⟨s, hsF, -⟩ := hmem
      exact ⟨s, hsF⟩
    refine ⟨F, hFne, ?_⟩
    intro π hπ hπΩ t
    have htmem := hFcover (Set.mem_univ t)
    simp only [Set.mem_iUnion] at htmem
    obtain ⟨s, hsF, tsball⟩ := htmem
    refine ⟨s, hsF, ?_⟩
    have hdist : dist t s < ρ := by
      have hlt := Metric.mem_ball.mp tsball
      linarith
    exact hρbound t s hdist π hπ hπΩ
  exact ⟨h1, h2, h3⟩
  /- @proof-region region.target-node.session.dbf73d572cb26c22 end -/

end Statlib.Imported

