import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base

namespace PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Statlib.Imported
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

set_option autoImplicit false in
theorem independent_column_difference_sign_invariance_61d2c90c : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i : Fin n, Measurable (fun (ω : Ω) (a : Fin m) => A ω a i))
    (hAI : iIndepFun (fun (i : Fin n) (ω : Ω) (a : Fin m) => A ω a i) P)
    (C : ℝ) (hC : 0 ≤ C)
    (hAll : ∀ᵐ ω ∂P, ∀ (a : Fin m) (i : Fin n), |A ω a i| ≤ C)
    (L : Measure (Fin n → Bool))
    (hL : L = (PMF.uniformOfFintype (Fin n → Bool)).toMeasure)
    (chi : Bool → ℝ) (hchi : ∀ b : Bool, chi b = -1 ∨ chi b = 1),
    (∫ x : Ω × Ω,
      (⨆ a : Fin m, |∑ i : Fin n, (A x.1 a i - A x.2 a i)|) ∂(P.prod P)) =
    (∫ y : (Ω × Ω) × (Fin n → Bool),
      (⨆ a : Fin m, |∑ i : Fin n, chi (y.2 i) * (A y.1.1 a i - A y.1.2 a i)|)
      ∂((P.prod P).prod L)) := by
  /- @proof-region region.target-node.session.f0993c6b3333e8bf begin -/
  intro Ω _ P _ m n hm hn A hA hAI C hC hAll L hL chi hchi
  classical
  let X := Fin m → ℝ
  let U : Ω → Fin n → X := fun ω i a => A ω a i
  let μ : Fin n → Measure X := fun i => Measure.map (fun ω => U ω i) P
  have hU : Measurable U := measurable_pi_lambda _ hA
  have hμ : Measure.map U P = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hA i).aemeasurable)).mp hAI
  let Y : Ω × Ω → Fin n → X × X := fun x i => (U x.1 i, U x.2 i)
  have hY : Measurable Y := measurable_pi_lambda _ fun i =>
    ((hA i).comp measurable_fst).prodMk ((hA i).comp measurable_snd)
  let ν : Fin n → Measure (X × X) := fun i => (μ i).prod (μ i)
  letI (i : Fin n) : IsProbabilityMeasure (μ i) := ⟨by
    change (Measure.map (fun ω => U ω i) P) Set.univ = 1
    rw [Measure.map_apply (hA i) MeasurableSet.univ]
    simp⟩
  have hRect (E F : Fin n → Set X) (hE : ∀ i, MeasurableSet (E i))
      (hF : ∀ i, MeasurableSet (F i)) :
      (Measure.map Y (P.prod P)) (Set.univ.pi fun i => E i ×ˢ F i) =
        ∏ i, ν i (E i ×ˢ F i) := by
    have hbox (G : Fin n → Set X) (hG : ∀ i, MeasurableSet (G i)) :
        P (U ⁻¹' (Set.univ.pi G)) = ∏ i, μ i (G i) := by
      rw [← Measure.map_apply hU (MeasurableSet.pi Set.countable_univ fun i _ => hG i),
        hμ, Measure.pi_pi]
    rw [Measure.map_apply hY (MeasurableSet.pi Set.countable_univ fun i _ =>
      (hE i).prod (hF i))]
    have hpre : Y ⁻¹' (Set.univ.pi fun i => E i ×ˢ F i) =
        (U ⁻¹' (Set.univ.pi E)) ×ˢ (U ⁻¹' (Set.univ.pi F)) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod, Y]
      exact forall_and
    rw [hpre, Measure.prod_prod, hbox E hE, hbox F hF, ← Finset.prod_mul_distrib]
    simp only [ν, Measure.prod_prod]
  have hYlaw : Measure.map Y (P.prod P) = Measure.pi ν := by
    let R : Set (Set (X × X)) :=
      Set.image2 (fun e f => e ×ˢ f) {s | MeasurableSet s} {t | MeasurableSet t}
    have hspan (i : Fin n) : (ν i).FiniteSpanningSetsIn R := by
      refine ⟨fun _ => Set.univ, fun _ => ?_, fun _ => ?_, ?_⟩
      · exact Set.mem_image2.mpr ⟨Set.univ, by change MeasurableSet (Set.univ : Set X); exact MeasurableSet.univ,
          Set.univ, by change MeasurableSet (Set.univ : Set X); exact MeasurableSet.univ, by simp⟩
      · change ((μ i).prod (μ i)) Set.univ < ⊤
        simp
      · ext x
        simp
    symm
    refine Measure.pi_eq_generateFrom (fun _ => generateFrom_prod)
      (fun _ => isPiSystem_prod) hspan ?_
    intro s hs
    have hex (i : Fin n) : ∃ e : Set X, MeasurableSet e ∧
        ∃ f : Set X, MeasurableSet f ∧ e ×ˢ f = s i :=
      Set.mem_image2.mp (hs i)
    choose E hE F hF heq using hex
    have hs' : s = fun i => E i ×ˢ F i := funext fun i => (heq i).symm
    rw [hs']
    exact hRect E F hE hF
  let S : (Fin n → Bool) → (Fin n → X × X) → Fin n → X × X :=
    fun s z i => if chi (s i) = -1 then (z i).swap else z i
  have hS (s : Fin n → Bool) : MeasurePreserving (S s) (Measure.pi ν) (Measure.pi ν) := by
    refine measurePreserving_pi ν ν
      (f := fun i (p : X × X) => if chi (s i) = -1 then p.swap else p) ?_
    intro i
    by_cases hi : chi (s i) = -1
    · simpa [hi, ν] using (Measure.measurePreserving_swap (μ := μ i) (ν := μ i))
    · simpa [hi] using (MeasurePreserving.id (ν i))
  let D : (Fin n → X × X) → ℝ := fun z => ⨆ a : Fin m, |∑ i, ((z i).1 a - (z i).2 a)|
  let T : (Ω × Ω) × (Fin n → Bool) → ℝ := fun y =>
    ⨆ a : Fin m, |∑ i, chi (y.2 i) * (A y.1.1 a i - A y.1.2 a i)|
  have hD : Measurable D := by
    apply Measurable.iSup
    intro a
    fun_prop
  have hSign (s : Fin n → Bool) (x : Ω × Ω) : T (x, s) = D (S s (Y x)) := by
    have hterm (a : Fin m) (i : Fin n) :
        chi (s i) * (A x.1 a i - A x.2 a i) =
          (S s (Y x) i).1 a - (S s (Y x) i).2 a := by
      rcases hchi (s i) with hi | hi
      · simp [S, Y, U, hi]
      · have hne : (1 : ℝ) ≠ -1 := by norm_num
        simp [S, Y, U, hi, hne]
    simp only [T, D, hterm]
  have hFixed (s : Fin n → Bool) :
      (∫ x, T (x, s) ∂(P.prod P)) = ∫ x, D (Y x) ∂(P.prod P) := by
    rcases hS s with ⟨hSm, hSmap⟩
    calc
      (∫ x, T (x, s) ∂(P.prod P)) = ∫ x, D (S s (Y x)) ∂(P.prod P) := by
        simp only [hSign]
      _ = ∫ z, D (S s z) ∂(Measure.pi ν) := by
        rw [← hYlaw]
        exact (integral_map hY.aemeasurable (hD.comp hSm).aestronglyMeasurable).symm
      _ = ∫ z, D z ∂(Measure.pi ν) := by
        have h := integral_map (μ := Measure.pi ν) hSm.aemeasurable hD.aestronglyMeasurable
        rw [hSmap] at h
        exact h.symm
      _ = ∫ x, D (Y x) ∂(P.prod P) := by
        rw [← hYlaw]
        exact integral_map hY.aemeasurable hD.aestronglyMeasurable
  letI : IsProbabilityMeasure L := hL ▸ inferInstance
  have hAm (a : Fin m) (i : Fin n) : Measurable (fun ω => A ω a i) :=
    (measurable_pi_apply a).comp (hA i)
  have hchim : Measurable chi := Measurable.of_discrete
  have hTm : Measurable T := by
    apply Measurable.iSup
    intro a
    fun_prop
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hBound₁ := (Measure.quasiMeasurePreserving_fst (ν := P)).ae hAll
  have hBound₂ := (Measure.quasiMeasurePreserving_snd (μ := P)).ae hAll
  have hBound : ∀ᵐ y : (Ω × Ω) × (Fin n → Bool) ∂((P.prod P).prod L),
      (∀ a i, |A y.1.1 a i| ≤ C) ∧ (∀ a i, |A y.1.2 a i| ≤ C) :=
    Measure.quasiMeasurePreserving_fst.ae (hBound₁.and hBound₂)
  have hTint : Integrable T ((P.prod P).prod L) := by
    refine (integrable_const ((n : ℝ) * (C + C))).mono' hTm.aestronglyMeasurable ?_
    filter_upwards [hBound] with y hy
    let f : Fin m → ℝ := fun a => |∑ i : Fin n, chi (y.2 i) * (A y.1.1 a i - A y.1.2 a i)|
    change ‖⨆ a, f a‖ ≤ (n : ℝ) * (C + C)
    have hnonneg : 0 ≤ ⨆ a, f a :=
      (abs_nonneg _).trans (le_ciSup (Finite.bddAbove_range f) ⟨0, hm⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    apply ciSup_le
    intro a
    calc
      f a ≤ ∑ i : Fin n, |chi (y.2 i) * (A y.1.1 a i - A y.1.2 a i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, (C + C) := by
        apply Finset.sum_le_sum
        intro i _
        have hunit : |chi (y.2 i)| = 1 := by
          rcases hchi (y.2 i) with hi | hi <;> simp [hi]
        rw [abs_mul, hunit, one_mul]
        exact (abs_sub _ _).trans (add_le_add (hy.1 a i) (hy.2 a i))
      _ = (n : ℝ) * (C + C) := by simp [mul_add]
  change (∫ x, D (Y x) ∂(P.prod P)) = ∫ y, T y ∂((P.prod P).prod L)
  rw [integral_prod_symm T hTint]
  simp only [hFixed]
  simp
  /- @proof-region region.target-node.session.f0993c6b3333e8bf end -/

end Statlib.Imported

