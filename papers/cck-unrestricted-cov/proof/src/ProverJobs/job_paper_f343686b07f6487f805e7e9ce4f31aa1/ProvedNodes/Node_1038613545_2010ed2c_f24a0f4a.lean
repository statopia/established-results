import Lean
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Vocabulary
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.Base
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_806506917_61d2c90c_3cfb3f89
import ProverJobs.job_paper_f343686b07f6487f805e7e9ce4f31aa1.ProvedNodes.Node_902525090_db549d05_4a8cd440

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
theorem conditional_face_energy_tail_2010ed2c : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (eta : ℝ) (heta : 0 ≤ eta)
    (B : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hMeas : ∀ i : Fin n, Measurable (fun (ω : Ω) (alpha : Fin m) => B ω alpha i))
    (hIndep : iIndepFun (fun (i : Fin n) (ω : Ω) (alpha : Fin m) => B ω alpha i) P)
    (hBound : ∀ (alpha : Fin m) (i : Fin n), ∀ᵐ ω ∂P, |B ω alpha i| ≤ eta)
    (hEnergy : ∀ alpha : Fin m, (∫ ω, (∑ i : Fin n, (B ω alpha i) ^ 2) ∂P) = (1 : ℝ) / 2),
    let signLaw : Measure (Fin n → Bool) := (PMF.uniformOfFintype (Fin n → Bool)).toMeasure
    let eps : (Fin n → Bool) → Fin n → ℝ :=
      fun signs i => Statlib.StatFoundation.Vocabulary.rademacherSign (signs i)
    P.real {ω | ∃ alpha : Fin m, (∑ i : Fin n, (B ω alpha i) ^ 2) < (1 : ℝ) / 4} ≤
      32 * eta * (∫ x : Ω × (Fin n → Bool),
        (⨆ alpha : Fin m, |∑ i : Fin n, eps x.2 i * B x.1 alpha i|) ∂(P.prod signLaw)) := by
  /- @proof-region region.target-node.session.f5ee05a04f9a3f74 begin -/
  intro Ω _ P _ m n hm hn eta heta B hMeas hIndep hBound hEnergy
  let S := Fin n → Bool
  let L : Measure S := (PMF.uniformOfFintype S).toMeasure
  let e : S → Fin n → ℝ := fun s i => Statlib.StatFoundation.Vocabulary.rademacherSign (s i)
  change P.real {ω | ∃ a : Fin m, (∑ i : Fin n, (B ω a i) ^ 2) < (1 : ℝ) / 4} ≤
    32 * eta * (∫ x : Ω × S, (⨆ a : Fin m, |∑ i : Fin n, e x.2 i * B x.1 a i|) ∂(P.prod L))
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  letI : IsProbabilityMeasure L := PMF.toMeasure.isProbabilityMeasure _
  have hEntry (a : Fin m) (i : Fin n) : Measurable (fun ω => B ω a i) :=
    (measurable_pi_apply a).comp (hMeas i)
  let A : Ω → Fin m → Fin n → ℝ := fun ω a i => (B ω a i)^2
  have hA (i : Fin n) : Measurable (fun ω a => A ω a i) := by
    apply measurable_pi_lambda
    intro a
    exact (hEntry a i).pow_const 2
  have hAI : iIndepFun (fun i ω a => A ω a i) P := by
    exact hIndep.comp (fun _ (v : Fin m → ℝ) a => (v a)^2)
      (fun _ => measurable_pi_lambda _ fun a => (measurable_pi_apply a).pow_const 2)
  have hAll : ∀ᵐ ω ∂P, ∀ a i, |B ω a i| ≤ eta := by
    simpa only [Filter.eventually_all] using hBound
  have hSq (x : ℝ) (hx : |x| ≤ eta) : |x ^ 2| ≤ eta ^ 2 := by
    rw [abs_pow]
    gcongr
  let D : Ω × Ω → ℝ := fun x => ⨆ a : Fin m, |∑ i : Fin n, (A x.1 a i - A x.2 a i)|
  let R : (Ω × Ω) × S → ℝ := fun x =>
    ⨆ a : Fin m, |∑ i : Fin n, e x.2 i * (A x.1.1 a i - A x.1.2 a i)|
  have hChi (b : Bool) : Statlib.StatFoundation.Vocabulary.rademacherSign b = -1 ∨
      Statlib.StatFoundation.Vocabulary.rademacherSign b = 1 := by
    cases b <;> norm_num [Statlib.StatFoundation.Vocabulary.rademacherSign]
  have hAbsE (s : S) (i : Fin n) : |e s i| = 1 := by
    rcases hChi (s i) with h | h <;> norm_num [e, h]
  have hAllA : ∀ᵐ ω ∂P, ∀ a i, |A ω a i| ≤ eta ^ 2 :=
    hAll.mono fun ω h a i => hSq _ (h a i)
  have hRandomize : (∫ x, D x ∂(P.prod P)) = (∫ x, R x ∂((P.prod P).prod L)) :=
    independent_column_difference_sign_invariance_61d2c90c P m n hm hn A hA hAI
      (eta ^ 2) (sq_nonneg _) hAllA L rfl _ hChi
  have hSumBound (v : Fin n → ℝ) (c : ℝ) (hv : ∀ i, |v i| ≤ c) :
      |∑ i, v i| ≤ (n : ℝ) * c := by
    calc
      |∑ i, v i| ≤ ∑ i, |v i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, c := Finset.sum_le_sum fun i _ => hv i
      _ = _ := by simp
  let U := (fun {T : Sort _} (_ : T) => T) Ω
  have hIntMax {X : U} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
      (v : Fin m → X → ℝ) (c : ℝ) (hv : ∀ a, Measurable (v a))
      (hb : ∀ᵐ x ∂μ, ∀ a, |v a x| ≤ c) : Integrable (fun x => ⨆ a, |v a x|) μ := by
    apply Integrable.of_bound (Measurable.iSup fun a => (hv a).abs).aestronglyMeasurable c
    filter_upwards [hb] with x hx
    have hpos : 0 ≤ ⨆ a, |v a x| :=
      (abs_nonneg (v ⟨0, hm⟩ x)).trans
        (le_ciSup (Finite.bddAbove_range (fun a => |v a x|)) ⟨0, hm⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact ciSup_le hx
  let Q : Fin m → Ω → ℝ := fun a ω => ∑ i, A ω a i
  have hMQ (a : Fin m) : Measurable (Q a) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply a).comp (hA i)
  have hBQ : ∀ᵐ ω ∂P, ∀ a, |Q a ω| ≤ (n : ℝ) * eta^2 :=
    hAllA.mono fun ω h a => hSumBound (A ω a) _ (h a)
  have hIQ (a : Fin m) : Integrable (Q a) P := by
    apply Integrable.of_bound (hMQ a).aestronglyMeasurable ((n : ℝ) * eta^2)
    simpa only [Real.norm_eq_abs] using hBQ.mono fun ω h => h a
  let Z : Ω → ℝ := fun ω => ⨆ a, |Q a ω - 1/2|
  have hIZ : Integrable Z P := by
    apply hIntMax P (fun a ω => Q a ω - 1/2) ((n : ℝ) * eta^2 + 1/2)
    · exact fun a => (hMQ a).sub measurable_const
    · filter_upwards [hBQ] with ω hω a
      exact (abs_sub _ _).trans (by rw [show |(1 : ℝ) / 2| = 1/2 by norm_num]; linarith [hω a])
  have hID : Integrable D (P.prod P) := by
    have hD (x : Ω × Ω) (a : Fin m) :
        (∑ i, (A x.1 a i - A x.2 a i)) = Q a x.1 - Q a x.2 := Finset.sum_sub_distrib _ _
    simp only [D, hD]
    apply hIntMax (P.prod P) (fun a x => Q a x.1 - Q a x.2) ((n : ℝ) * eta^2 + (n : ℝ) * eta^2)
    · exact fun a => ((hMQ a).comp measurable_fst).sub ((hMQ a).comp measurable_snd)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBQ,
        Measure.quasiMeasurePreserving_snd.ae hBQ] with x h₁ h₂ a
      exact (abs_sub _ _).trans (add_le_add (h₁ a) (h₂ a))
  have hCenter : (∫ ω, Z ω ∂P) ≤ ∫ x, D x ∂(P.prod P) := by
    rw [integral_prod D hID]
    apply integral_mono_ae hIZ hID.integral_prod_left
    filter_upwards [((integrable_prod_iff hID.aestronglyMeasurable).mp hID).1] with ω hω
    apply ciSup_le
    intro a
    have hInt : Integrable (fun ω' => Q a ω - Q a ω') P := (integrable_const _).sub (hIQ a)
    have hMean : (∫ ω', Q a ω - Q a ω' ∂P) = Q a ω - 1/2 := by
      have hQa : (∫ ω', Q a ω' ∂P) = 1/2 := hEnergy a
      rw [integral_sub (integrable_const _) (hIQ a), hQa]
      simp
    rw [← hMean]
    calc
      |∫ ω', Q a ω - Q a ω' ∂P| ≤ ∫ ω', |Q a ω - Q a ω'| ∂P := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := P) (fun ω' => Q a ω - Q a ω')
      _ ≤ ∫ ω', D (ω, ω') ∂P := by
        apply integral_mono (by simpa only [Real.norm_eq_abs] using hInt.norm) hω
        intro ω'
        unfold D
        simp only [Finset.sum_sub_distrib]
        exact le_ciSup (Finite.bddAbove_range (fun a => |Q a ω - Q a ω'|)) a
  let F (C : Ω → Fin m → Fin n → ℝ) : Ω × S → ℝ :=
    fun x => ⨆ a : Fin m, |∑ i : Fin n, e x.2 i * C x.1 a i|
  have hME (i : Fin n) : Measurable (fun s => e s i) := measurable_of_finite _
  have hMF (C : Ω → Fin m → Fin n → ℝ)
      (hC : ∀ a i, Measurable (fun ω => C ω a i)) : Measurable (F C) := by
    apply Measurable.iSup
    intro a
    apply Measurable.abs
    exact Finset.measurable_sum _ fun i _ => ((hME i).comp measurable_snd).mul ((hC a i).comp measurable_fst)
  have hIF (C : Ω → Fin m → Fin n → ℝ) (c : ℝ)
      (hC : ∀ a i, Measurable (fun ω => C ω a i))
      (hBC : ∀ᵐ ω ∂P, ∀ a i, |C ω a i| ≤ c) : Integrable (F C) (P.prod L) := by
    apply hIntMax (P.prod L) (fun a x => ∑ i, e x.2 i * C x.1 a i) ((n : ℝ) * c)
    · intro a
      exact Finset.measurable_sum _ fun i _ => ((hME i).comp measurable_snd).mul ((hC a i).comp measurable_fst)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hBC] with x hx a
      apply hSumBound _ c
      intro i
      simpa only [abs_mul, hAbsE, one_mul] using hx a i
  have hMA (a : Fin m) (i : Fin n) : Measurable (fun ω => A ω a i) :=
    (measurable_pi_apply a).comp (hA i)
  have hIFA : Integrable (F A) (P.prod L) := hIF A _ hMA hAllA
  have hIFB : Integrable (F B) (P.prod L) := hIF B _ hEntry hAll
  have hContract : (∫ x, F A x ∂(P.prod L)) ≤ 4 * eta * ∫ x, F B x ∂(P.prod L) := by
    rw [integral_prod (F A) hIFA, integral_prod (F B) hIFB, ← integral_const_mul]
    apply integral_mono_ae hIFA.integral_prod_left (hIFB.integral_prod_left.const_mul _)
    filter_upwards [hAll] with ω hω
    exact signed_square_contraction_db549d05 n m hn hm eta heta (B ω) hω
  let M := (P.prod P).prod L
  let p₁ : (Ω × Ω) × S → Ω × S := Prod.map Prod.fst id
  let p₂ : (Ω × Ω) × S → Ω × S := Prod.map Prod.snd id
  have hp₁ : MeasurePreserving p₁ M (P.prod L) := measurePreserving_fst.prod (MeasurePreserving.id L)
  have hp₂ : MeasurePreserving p₂ M (P.prod L) := measurePreserving_snd.prod (MeasurePreserving.id L)
  have hIR : Integrable R M := by
    apply hIntMax M (fun a x => ∑ i, e x.2 i * (A x.1.1 a i - A x.1.2 a i))
      ((n : ℝ) * (eta^2 + eta^2))
    · intro a
      apply Finset.measurable_sum
      intro i _
      exact ((hME i).comp measurable_snd).mul
        (((hMA a i).comp (measurable_fst.comp measurable_fst)).sub
          ((hMA a i).comp (measurable_snd.comp measurable_fst)))
    · have h₁ : ∀ᵐ x ∂M, ∀ a i, |A x.1.1 a i| ≤ eta^2 :=
        Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hAllA)
      have h₂ : ∀ᵐ x ∂M, ∀ a i, |A x.1.2 a i| ≤ eta^2 :=
        Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hAllA)
      filter_upwards [h₁, h₂] with x hx hy a
      apply hSumBound
      intro i
      rw [abs_mul, hAbsE, one_mul]
      exact (abs_sub _ _).trans (add_le_add (hx a i) (hy a i))
  have hTriangle : (∫ x, R x ∂M) ≤ 2 * ∫ x, F A x ∂(P.prod L) := by
    have hInt (p : (Ω × Ω) × S → Ω × S) (hp : MeasurePreserving p M (P.prod L)) :
        Integrable (fun x => F A (p x)) M :=
      (hp.integrable_comp hIFA.aestronglyMeasurable).mpr hIFA
    have hEq (p : (Ω × Ω) × S → Ω × S) (hp : MeasurePreserving p M (P.prod L)) :
        (∫ x, F A (p x) ∂M) = ∫ x, F A x ∂(P.prod L) := by
      have hmap := integral_map (μ := M) hp.measurable.aemeasurable (hMF A hMA).aestronglyMeasurable
      rw [hp.map_eq] at hmap
      exact hmap.symm
    calc
      (∫ x, R x ∂M) ≤ ∫ x, (F A (p₁ x) + F A (p₂ x)) ∂M := by
        apply integral_mono hIR ((hInt p₁ hp₁).add (hInt p₂ hp₂))
        intro x
        apply ciSup_le
        intro a
        simp only [mul_sub, Finset.sum_sub_distrib]
        apply (abs_sub _ _).trans
        exact add_le_add
          (le_ciSup (Finite.bddAbove_range (fun a => |∑ i, e x.2 i * A x.1.1 a i|)) a)
          (le_ciSup (Finite.bddAbove_range (fun a => |∑ i, e x.2 i * A x.1.2 a i|)) a)
      _ = _ := by rw [integral_add (hInt p₁ hp₁) (hInt p₂ hp₂), hEq p₁ hp₁, hEq p₂ hp₂]; ring
  let E : Set Ω := {ω | ∃ a : Fin m, Q a ω < (1 : ℝ) / 4}
  have hMEv : MeasurableSet E := by
    have hE : E = ⋃ a : Fin m, {ω | Q a ω < (1 : ℝ) / 4} := by
      ext ω
      exact (Set.mem_iUnion (x := ω) (s := fun a : Fin m => {u | Q a u < (1 : ℝ) / 4})).symm
    rw [hE]
    exact MeasurableSet.iUnion fun a => measurableSet_lt (hMQ a) measurable_const
  have hMarkov : P.real E ≤ 4 * ∫ ω, Z ω ∂P := by
    have hI : Integrable (E.indicator (fun _ => (1 : ℝ) / 4)) P :=
      (integrable_const _).indicator hMEv
    have hLower : (∫ ω, E.indicator (fun _ => (1 : ℝ) / 4) ω ∂P) ≤ ∫ ω, Z ω ∂P := by
      apply integral_mono hI hIZ
      intro ω
      classical
      by_cases hω : ω ∈ E
      · have hmem : ∃ a : Fin m, Q a ω < (1 : ℝ) / 4 := hω
        obtain ⟨a, ha⟩ := hmem
        have hle : |Q a ω - 1/2| ≤ Z ω :=
          le_ciSup (Finite.bddAbove_range (fun a => |Q a ω - 1/2|)) a
        simp [Set.indicator, hω]
        rw [abs_of_neg (by linarith)] at hle
        linarith
      · simp [Set.indicator, hω]
        exact (abs_nonneg (Q ⟨0, hm⟩ ω - 1/2)).trans
          (le_ciSup (Finite.bddAbove_range (fun a => |Q a ω - 1/2|)) ⟨0, hm⟩)
    rw [integral_indicator_const _ hMEv] at hLower
    change P.real E * (1/4 : ℝ) ≤ _ at hLower
    linarith
  change P.real E ≤ 32 * eta * ∫ x, F B x ∂(P.prod L)
  calc
    P.real E ≤ 4 * ∫ ω, Z ω ∂P := hMarkov
    _ ≤ 4 * ∫ x, D x ∂(P.prod P) := mul_le_mul_of_nonneg_left hCenter (by norm_num)
    _ = 4 * ∫ x, R x ∂M := congrArg (fun t : ℝ => 4 * t) hRandomize
    _ ≤ 4 * (2 * ∫ x, F A x ∂(P.prod L)) := mul_le_mul_of_nonneg_left hTriangle (by norm_num)
    _ ≤ 4 * (2 * (4 * eta * ∫ x, F B x ∂(P.prod L))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hContract (by norm_num)) (by norm_num)
    _ = _ := by ring
  /- @proof-region region.target-node.session.f5ee05a04f9a3f74 end -/

end Statlib.Imported

