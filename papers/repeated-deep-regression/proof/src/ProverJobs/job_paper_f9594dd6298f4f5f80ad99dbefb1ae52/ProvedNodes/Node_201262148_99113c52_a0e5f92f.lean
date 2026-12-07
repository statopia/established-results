import Lean
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Vocabulary
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Base
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3009055916_2b9d53bd_f8eaaf78
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3764955129_a13e48fb_a77f9827
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_3946401163_c16b7c13_5ed9ebe1
import ProverJobs.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.ProvedNodes.Node_508169132_0126fbb9_fd9a00ad

namespace PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
open _root_.PaperProofTasks.job_paper_f9594dd6298f4f5f80ad99dbefb1ae52.Statlib
open _root_.Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_201262148_99113c52 : ∀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Type*} [Fintype J] [Nonempty J]
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (a : Ω → ι → ℝ) (c : Ω → ι → J → ℝ)
    (ha0 : ∀ p : ι, Measurable (fun ω => a ω p))
    (ha1 : iIndepFun (fun p : ι => fun ω => a ω p) P)
    (ha2 : IndepFun (fun ω => fun p : ι => a ω p)
      (fun ω => fun p : ι => fun j : J => c ω p j) P)
    (ha3 : ∀ p : ι, ∫ ω, a ω p ∂P = 0)
    (ha4 : ∀ p : ι, ∀ ω, |a ω p| ≤ M)
    (ha5 : ∀ p : ι, ∀ j : J, Measurable (fun ω => c ω p j))
    (ha6 : ∀ p : ι, ∀ j : J, ∀ ω, |c ω p j| ≤ K),
    ∫ ω, (⨆ j : J, |∑ p : ι, a ω p * c ω p j|) ∂P
      ≤ 2 * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
          ∑ σ : ι → Bool, ⨆ j : J,
            |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * a ω p * c ω p j|) ∂P := by
  /- @proof-region region.target-node.session.e8a4bbd1116d76dd begin -/
  intro ι _ _ J _ _ Ω _ P _ M K hM hK a c ha0 ha1 ha2 ha3 ha4 ha5 ha6
  classical
  set X : Ω → ι → ℝ := fun ω p => a ω p with hX
  set Y : Ω → ι → J → ℝ := fun ω p j => c ω p j with hY
  set F : (ι → ℝ) → (ι → J → ℝ) → ℝ := fun x y => ⨆ j : J, |∑ p : ι, x p * y p j| with hF
  have hGmeas : ∀ y : ι → J → ℝ, Measurable (fun x : ι → ℝ => F x y) := by
    intro y
    have h1 : (fun x : ι → ℝ => F x y) =
        Finset.univ.sup' (Finset.univ_nonempty (α := J))
          (fun j => fun x : ι → ℝ => |∑ p : ι, x p * y p j|) := by
      funext x
      simp [hF, Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
    rw [h1]
    refine Finset.measurable_sup' _ (fun j _ => ?_)
    measurability
  have hbnd : ∀ ω'' : Ω, ∃ C : ℝ, ∀ (σ : ι → Bool) (z : Ω × Ω),
      |F (fun p => repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p)) (Y ω'')| ≤ C := by
    intro ω''
    refine ⟨(Fintype.card ι : ℝ) * (2 * M) * K, ?_⟩
    have h2M : (0 : ℝ) ≤ 2 * M := by linarith
    have hCnn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * (2 * M) * K :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h2M) hK
    intro σ z
    have hx : ∀ p : ι, |repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p)| ≤ 2 * M := by
      intro p
      have hs : |repeatedMeasuresRademacherSign (σ p)| = 1 := by
        cases hb : σ p <;> simp [repeatedMeasuresRademacherSign]
      rw [abs_mul, hs, one_mul]
      have h1 : |a z.1 p| ≤ M := ha4 p z.1
      have h2 : |a z.2 p| ≤ M := ha4 p z.2
      calc |a z.1 p - a z.2 p| ≤ |a z.1 p| + |a z.2 p| := by
            simpa using abs_add_le (a z.1 p) (-(a z.2 p))
        _ ≤ 2 * M := by linarith
    have hsum : ∀ j : J,
        |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p) * Y ω'' p j|
          ≤ (Fintype.card ι : ℝ) * (2 * M) * K := by
      intro j
      have hterm : ∀ p : ι,
          |repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p) * Y ω'' p j| ≤
            (2 * M) * K := by
        intro p
        rw [abs_mul]
        exact mul_le_mul (hx p) (ha6 p j ω'') (abs_nonneg _) h2M
      calc |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p) * Y ω'' p j|
          ≤ ∑ p : ι,
              |repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p) * Y ω'' p j| := by
            simpa using Finset.abs_sum_le_sum_abs
              (fun p : ι =>
                repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p) * Y ω'' p j)
              (Finset.univ : Finset ι)
        _ ≤ ∑ p : ι, (2 * M) * K := Finset.sum_le_sum (fun p _ => hterm p)
        _ = (Fintype.card ι : ℝ) * (2 * M) * K := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hFval : F (fun p => repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p)) (Y ω'')
        = ⨆ j : J,
            |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * (a z.1 p - a z.2 p) *
              Y ω'' p j| := by
      simp [hF]
    rw [hFval, abs_of_nonneg (Real.iSup_nonneg (fun j : J => abs_nonneg _))]
    exact Real.iSup_le hsum hCnn


  have hsign : ∀ (σ : ι → Bool) (p : ι), |repeatedMeasuresRademacherSign (σ p)| = 1 := by
    intro σ p
    cases h : σ p <;> simp [repeatedMeasuresRademacherSign]
  have hbdd : ∀ (x : Ω → ι → ℝ) (y : Ω → ι → J → ℝ),
      (∀ p ω, |x ω p| ≤ M) → (∀ p j ω, |y ω p j| ≤ K) →
      ∀ ω, |F (x ω) (y ω)| ≤ (Fintype.card ι : ℝ) * M * K := by
    intro x y hx hy ω
    have hCnn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * M * K :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) hK
    have hsum : ∀ j : J, |∑ p : ι, x ω p * y ω p j| ≤ (Fintype.card ι : ℝ) * M * K := by
      intro j
      have hterm : ∀ p : ι, |x ω p * y ω p j| ≤ M * K := by
        intro p
        rw [abs_mul]
        exact mul_le_mul (hx p ω) (hy p j ω) (abs_nonneg _) hM
      calc |∑ p : ι, x ω p * y ω p j| ≤ ∑ p : ι, |x ω p * y ω p j| := by
            simpa using Finset.abs_sum_le_sum_abs
              (fun p : ι => x ω p * y ω p j) (Finset.univ : Finset ι)
        _ ≤ ∑ p : ι, M * K := Finset.sum_le_sum (fun p _ => hterm p)
        _ = (Fintype.card ι : ℝ) * M * K := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    have hFval : F (x ω) (y ω) = ⨆ j : J, |∑ p : ι, x ω p * y ω p j| := by simp [hF]
    rw [hFval, abs_of_nonneg (Real.iSup_nonneg (fun j : J => abs_nonneg _))]
    exact Real.iSup_le hsum hCnn
  have hmeasF : ∀ (x : Ω → ι → ℝ) (y : Ω → ι → J → ℝ),
      (∀ p, Measurable (fun ω => x ω p)) → (∀ p j, Measurable (fun ω => y ω p j)) →
      Measurable (fun ω => F (x ω) (y ω)) := by
    intro x y hx hy
    have h1 : (fun ω : Ω => F (x ω) (y ω)) =
        Finset.univ.sup' (Finset.univ_nonempty (α := J))
          (fun j => fun ω : Ω => |∑ p : ι, x ω p * y ω p j|) := by
      funext ω
      simp [hF, Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
    rw [h1]
    refine Finset.measurable_sup' _ (fun j _ => ?_)
    measurability
  have hIntL : Integrable (fun ω => F (X ω) (Y ω)) P :=
    Integrable.of_bound
      (hmeasF X Y (fun p => ha0 p) (fun p j => ha5 p j)).aestronglyMeasurable _
      (Filter.Eventually.of_forall (hbdd X Y (fun p ω => ha4 p ω) (fun p j ω => ha6 p j ω)))
  have hIntS : ∀ σ : ι → Bool,
      Integrable (fun ω => F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω)) P := by
    intro σ
    exact Integrable.of_bound
      (hmeasF (fun ω p => repeatedMeasuresRademacherSign (σ p) * X ω p) Y
        (fun p => (ha0 p).const_mul _) (fun p j => ha5 p j)).aestronglyMeasurable _
      (Filter.Eventually.of_forall (hbdd _ Y
        (fun p ω => by
          rw [abs_mul, hsign σ p, one_mul]
          exact ha4 p ω)
        (fun p j ω => ha6 p j ω)))
  have hswap : ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool,
          F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω)) ∂P
      = (Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool,
          ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P := by
    rw [integral_const_mul, integral_finset_sum Finset.univ (fun σ _ => hIntS σ)]
  have hbdd2 : ∀ (x : Ω → ι → ℝ) (y : Ω → ι → J → ℝ),
      (∀ p ω, |x ω p| ≤ M) → (∀ p j ω, |y ω p j| ≤ K) →
      ∀ ω ω', |F (x ω) (y ω')| ≤ (Fintype.card ι : ℝ) * M * K := by
    intro x y hx hy ω ω'
    exact hbdd x (fun _ => y ω') hx (fun p j _ => hy p j ω') ω
  have hdec : ∀ (x : Ω → ι → ℝ) (y : Ω → ι → J → ℝ),
      (∀ p, Measurable (fun ω => x ω p)) → (∀ p j, Measurable (fun ω => y ω p j)) →
      IndepFun (fun ω => x ω) (fun ω => y ω) P →
      (∀ p ω, |x ω p| ≤ M) → (∀ p j ω, |y ω p j| ≤ K) →
      ∫ ω, F (x ω) (y ω) ∂P = ∫ ω, ∫ ω'', F (x ω) (y ω'') ∂P ∂P := by
    intro x y hx hy hind hbx hby
    have hxm : Measurable x := measurable_pi_iff.mpr hx
    have hym : Measurable y := measurable_pi_iff.mpr (fun p => measurable_pi_iff.mpr (fun j => hy p j))
    have hH : Measurable (fun q : (ι → ℝ) × (ι → J → ℝ) => F q.1 q.2) := by
      have h1 : (fun q : (ι → ℝ) × (ι → J → ℝ) => F q.1 q.2) =
          Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j => fun q : (ι → ℝ) × (ι → J → ℝ) => |∑ p : ι, q.1 p * q.2 p j|) := by
        funext q
        simp [hF, Finset.sup'_apply, Finset.sup'_univ_eq_ciSup]
      rw [h1]
      refine Finset.measurable_sup' _ (fun j _ => ?_)
      measurability
    refine statopia_math_node_3009055916_2b9d53bd P x y hxm hym hind
      (fun x' y' => F x' y') hH ⟨(Fintype.card ι : ℝ) * M * K, fun ω ω' => ?_⟩
    exact hbdd2 x y hbx hby ω ω'
  have hA : ∫ ω, F (X ω) (Y ω) ∂P ≤
      ∫ ω'', ∫ ω, ∫ ω', F (fun p => X ω p - X ω' p) (Y ω'') ∂P ∂P ∂P := by
    rw [hdec X Y (fun p => ha0 p) (fun p j => ha5 p j) ha2 (fun p ω => ha4 p ω)
      (fun p j ω => ha6 p j ω)]
    simpa [hX, hY, hF] using
      statopia_math_node_508169132_0126fbb9 P M K hM hK a c ha0 ha3 ha4 ha5 ha6
  have hB : ∀ σ : ι → Bool,
      ∫ ω'', ∫ ω, ∫ ω', F (fun p => X ω p - X ω' p) (Y ω'') ∂P ∂P ∂P =
      ∫ ω'', ∫ ω, ∫ ω',
        F (fun p => repeatedMeasuresRademacherSign (σ p) * (X ω p - X ω' p)) (Y ω'')
          ∂P ∂P ∂P := by
    intro σ
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω'' => ?_)
    exact statopia_math_node_3946401163_c16b7c13 P (fun p ω => X ω p) (fun p => ha0 p) ha1
      (fun x => F x (Y ω'')) (hGmeas (Y ω'')) (hbnd ω'') σ
  have hC : ∀ σ : ι → Bool,
      ∫ ω'', ∫ ω, ∫ ω',
        F (fun p => repeatedMeasuresRademacherSign (σ p) * (X ω p - X ω' p)) (Y ω'')
          ∂P ∂P ∂P ≤
      2 * ∫ ω, (F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω)) ∂P := by
    intro σ
    have hind : IndepFun (fun ω => fun p : ι => repeatedMeasuresRademacherSign (σ p) * X ω p)
        (fun ω => fun p : ι => fun j : J => Y ω p j) P := by
      have hφ : Measurable
          (fun x : ι → ℝ => fun p : ι => repeatedMeasuresRademacherSign (σ p) * x p) := by
        refine measurable_pi_iff.mpr (fun p => ?_)
        exact (measurable_pi_apply p).const_mul _
      have h2 := ha2.comp hφ measurable_id
      simpa [Function.comp] using h2
    have hg : ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P
        = ∫ ω, ∫ ω'', F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω'')
            ∂P ∂P :=
      hdec (fun ω p => repeatedMeasuresRademacherSign (σ p) * X ω p) Y
        (fun p => (ha0 p).const_mul _) (fun p j => ha5 p j) hind
        (fun p ω => by
          rw [abs_mul, hsign σ p, one_mul]
          exact ha4 p ω)
        (fun p j ω => ha6 p j ω)
    rw [hg]
    have htri : ∀ (ω'' ω ω' : Ω),
        F (fun p => repeatedMeasuresRademacherSign (σ p) * (X ω p - X ω' p)) (Y ω'') ≤
        F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω'') +
          F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω' p) (Y ω'') := by
      intro ω'' ω ω'
      have hFu : ∀ u : ι → ℝ, F u (Y ω'') = Finset.univ.sup' (Finset.univ_nonempty (α := J))
          (fun j : J => |∑ p : ι, u p * Y ω'' p j|) := by
        intro u
        rw [hF]
        simp [Finset.sup'_univ_eq_ciSup]
      simp only [hFu]
      refine (Finset.sup'_le_iff _ _).mpr (fun j _ => ?_)
      have h1 : |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω p * Y ω'' p j| ≤
          Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι,
              (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) p * Y ω'' p j|) :=
        Finset.le_sup' (fun j : J => |∑ p : ι,
          (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) p * Y ω'' p j|) (Finset.mem_univ j)
      have h2 : |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω' p * Y ω'' p j| ≤
          Finset.univ.sup' (Finset.univ_nonempty (α := J))
            (fun j : J => |∑ p : ι,
              (fun p => repeatedMeasuresRademacherSign (σ p) * X ω' p) p * Y ω'' p j|) :=
        Finset.le_sup' (fun j : J => |∑ p : ι,
          (fun p => repeatedMeasuresRademacherSign (σ p) * X ω' p) p * Y ω'' p j|)
          (Finset.mem_univ j)
      calc |∑ p : ι,
            (fun p => repeatedMeasuresRademacherSign (σ p) * (X ω p - X ω' p)) p * Y ω'' p j|
          = |(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω p * Y ω'' p j) -
              ∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω' p * Y ω'' p j| := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl (fun p _ => by ring)
        _ ≤ |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω p * Y ω'' p j| +
              |∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω' p * Y ω'' p j| := by
            simpa using abs_add_le
              (∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω p * Y ω'' p j)
              (-(∑ p : ι, repeatedMeasuresRademacherSign (σ p) * X ω' p * Y ω'' p j))
        _ ≤ Finset.univ.sup' (Finset.univ_nonempty (α := J))
              (fun j : J => |∑ p : ι,
                (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) p * Y ω'' p j|) +
              Finset.univ.sup' (Finset.univ_nonempty (α := J))
              (fun j : J => |∑ p : ι,
                (fun p => repeatedMeasuresRademacherSign (σ p) * X ω' p) p * Y ω'' p j|) :=
            add_le_add h1 h2
    simpa [hX, hY, hF] using
      statopia_math_node_3764955129_a13e48fb P M K hM hK X Y
        (fun p => ha0 p) (fun p ω => ha4 p ω) (fun p j => ha5 p j)
        (fun p j ω => ha6 p j ω) σ

  have hD : ∫ ω, F (X ω) (Y ω) ∂P ≤
      2 * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
        ∑ σ : ι → Bool,
          F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω)) ∂P := by
    have hcardpos : (0 : ℝ) < (Fintype.card (ι → Bool) : ℝ) := by
      haveI : Nonempty (ι → Bool) := ⟨fun _ => true⟩
      exact_mod_cast Fintype.card_pos
    have hstep : ∀ σ : ι → Bool,
        ∫ ω, F (X ω) (Y ω) ∂P ≤
          2 * ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P :=
      fun σ => le_trans hA (le_trans (hB σ).le (hC σ))
    have hsumconst : ∑ _σ : ι → Bool, ∫ ω, F (X ω) (Y ω) ∂P
        = (Fintype.card (ι → Bool) : ℝ) * ∫ ω, F (X ω) (Y ω) ∂P := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsum2 : ∑ σ : ι → Bool,
          2 * ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P
        = 2 * ∑ σ : ι → Bool,
          ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P := by
      rw [Finset.mul_sum]
    calc ∫ ω, F (X ω) (Y ω) ∂P
        = (Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ∑ _σ : ι → Bool, ∫ ω, F (X ω) (Y ω) ∂P := by
          rw [hsumconst, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hcardpos), one_mul]
      _ ≤ (Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ∑ σ : ι → Bool,
              2 * ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (inv_pos.mpr hcardpos))
          exact Finset.sum_le_sum (fun σ _ => hstep σ)
      _ = (Fintype.card (ι → Bool) : ℝ)⁻¹ *
            (2 * ∑ σ : ι → Bool,
              ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P) := by
          rw [hsum2]
      _ = 2 * ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ∑ σ : ι → Bool,
              ∫ ω, F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω) ∂P) := by
          ring
      _ = 2 * ∫ ω, ((Fintype.card (ι → Bool) : ℝ)⁻¹ *
            ∑ σ : ι → Bool,
              F (fun p => repeatedMeasuresRademacherSign (σ p) * X ω p) (Y ω)) ∂P := by
          rw [hswap]
  simpa [hX, hY, hF] using hD
  /- @proof-region region.target-node.session.e8a4bbd1116d76dd end -/

end
end Statlib.Imported

