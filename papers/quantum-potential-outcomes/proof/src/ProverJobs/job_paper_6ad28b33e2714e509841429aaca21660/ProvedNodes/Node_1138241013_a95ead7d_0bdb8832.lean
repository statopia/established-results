import Lean
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Vocabulary
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.Base
import ProverJobs.job_paper_6ad28b33e2714e509841429aaca21660.ProvedNodes.Node_445053525_cefde677_b8b35c93

namespace PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.CLTTrial then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.CLTTrial))
open _root_.PaperProofTasks.job_paper_6ad28b33e2714e509841429aaca21660.Statlib.Imported.CLTTrial

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem bounded_arm_sample_moment_a95ead7d : ∀ {S R : Type*} [DecidableEq S] [DecidableEq R]
    (arms : Finset (S × R)) (n : ℕ) (hn : 2 ≤ n)
    (size : CLTArm arms → ℕ)
    (hsizePos : ∀ h : CLTArm arms, 0 < size h)
    (hsizeSum : (∑ h : CLTArm arms, size h) = n)
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (alloc : Ω → Fin n → CLTArm arms)
    (halloc : @Measurable Ω (Fin n → CLTArm arms) _ ⊤ alloc)
    (hcomplete : by
      classical
      let valid : (Fin n → CLTArm arms) → Prop :=
        fun gamma => ∀ h : CLTArm arms, (assigned gamma h).card = size h
      exact ∀ gamma : Fin n → CLTArm arms,
        P.toMeasure.real {ω : Ω | alloc ω = gamma} =
          if valid gamma then ((Finset.univ.filter valid).card : ℝ)⁻¹ else 0)
    (Y : Ω → Fin n → ℝ) (hY : Measurable Y)
    (L : Fin n → CLTArm arms → ProbabilityMeasure ℝ)
    (B : ℝ) (hB : 0 < B)
    (hbounded : ∀ (i : Fin n) (h : CLTArm arms),
      (L i h).toMeasure (Icc (-B) B) = 1)
    (hproduct : ∀ gamma : Fin n → CLTArm arms,
      0 < P.toMeasure.real {ω : Ω | alloc ω = gamma} →
      Measure.map Y (ProbabilityTheory.cond P.toMeasure {ω : Ω | alloc ω = gamma}) =
        Measure.pi (fun i : Fin n => (L i (gamma i)).toMeasure))
    (g : CLTArm arms) (f : ℝ → ℝ) (hf : Measurable f)
    (A : ℝ) (hA : 0 < A) (hfBound : ∀ x : ℝ, x ∈ Icc (-B) B → |f x| ≤ A),
    let X := fun ω : Ω => (∑ i ∈ assigned (alloc ω) g, f (Y ω i)) / (size g : ℝ)
    let mu_f := fun i : Fin n => ∫ x : ℝ, f x ∂(L i g).toMeasure
    let theta_f := cltPopMean mu_f
    (∀ᵐ ω ∂P.toMeasure, |X ω| ≤ A) ∧
      |theta_f| ≤ A ∧
      ∀ ε : ℝ, 0 < ε →
        P.toMeasure.real {ω : Ω | ε < |X ω - theta_f|} ≤
          9 * A ^ (2 : ℕ) / ((size g : ℝ) * ε ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.184587fe5695c835 begin -/
  classical
  intro S R _ _ arms n hn size hsizePos hsizeSum Ω _ P alloc halloc hcomplete Y hY
    L B hB hbounded hproduct g f hf A hA hfBound X mu_f theta_f
  let Z : Ω → Fin n → ℝ := fun ω i => f (Y ω i)
  let K : Fin n → CLTArm arms → ProbabilityMeasure ℝ :=
    fun i h => (L i h).map hf.aemeasurable
  have hK (i : Fin n) (h : CLTArm arms) :
      (K i h).toMeasure = Measure.map f (L i h).toMeasure :=
    ProbabilityMeasure.toMeasure_map _ _
  have hZ : Measurable Z := measurable_pi_lambda _ (fun i => hf.comp (hY.eval (a := i)))
  have hKbounded (i : Fin n) (h : CLTArm arms) :
      (K i h).toMeasure (Icc (-A) A) = 1 := by
    rw [hK, Measure.map_apply hf measurableSet_Icc]
    apply le_antisymm
    · exact hbounded i h ▸ (calc
        (L i h).toMeasure (f ⁻¹' Icc (-A) A) ≤ (L i h).toMeasure univ := measure_mono (subset_univ _)
        _ = (L i h).toMeasure (Icc (-B) B) := by simp [hbounded i h])
    · rw [← hbounded i h]
      exact measure_mono (fun x hx => abs_le.mp (hfBound x hx))
  have hKproduct (gamma : Fin n → CLTArm arms)
      (hp : 0 < P.toMeasure.real {ω : Ω | alloc ω = gamma}) :
      Measure.map Z (ProbabilityTheory.cond P.toMeasure {ω : Ω | alloc ω = gamma}) =
        Measure.pi (fun i : Fin n => (K i (gamma i)).toMeasure) := by
    let F : (Fin n → ℝ) → (Fin n → ℝ) := fun y i => f (y i)
    have hF : Measurable F := measurable_pi_lambda _ (fun i => hf.comp (measurable_id.eval (a := i)))
    change Measure.map (F ∘ Y) _ = _
    rw [← Measure.map_map hF hY, hproduct gamma hp]
    haveI (i : Fin n) : SigmaFinite (Measure.map f (L i (gamma i)).toMeasure) :=
      hK i (gamma i) ▸ inferInstance
    simpa only [hK] using (Measure.pi_map_pi
      (μ := fun i : Fin n => (L i (gamma i)).toMeasure)
      (f := fun _ : Fin n => f) (fun _ => hf.aemeasurable))
  have hmu (i : Fin n) (h : CLTArm arms) :
      (∫ x : ℝ, x ∂(K i h).toMeasure) = ∫ x : ℝ, f x ∂(L i h).toMeasure := by
    rw [hK]
    exact integral_map hf.aemeasurable measurable_id.aestronglyMeasurable
  let c : CLTArm arms → ℝ := fun h => if h = g then 1 else 0
  let v : Fin n → ℝ := fun i => ProbabilityTheory.variance (fun x : ℝ => x) (K i g).toMeasure
  have hEX : (∫ ω, X ω ∂P.toMeasure) = theta_f := by
    have H := (exact_contrast_variance_cefde677 arms n hn size hsizePos hsizeSum P alloc
      halloc hcomplete Z hZ K A hA hKbounded hKproduct c).2.2.2.2.2.2.1
    simpa [c, Z, X, theta_f, mu_f, hmu] using H
  have hVar : ProbabilityTheory.variance X P.toMeasure =
      cltPopCov mu_f mu_f / (size g : ℝ) - cltPopCov mu_f mu_f / (n : ℝ) +
        cltPopMean v / (size g : ℝ) := by
    have H := (exact_contrast_variance_cefde677 arms n hn size hsizePos hsizeSum P alloc
      halloc hcomplete Z hZ K A hA hKbounded hKproduct c).2.2.2.2.2.2.2.1
    simpa [c, Z, X, mu_f, v, hmu, div_eq_inv_mul] using H
  have hKid (i : Fin n) (h : CLTArm arms) :
      ∀ᵐ x ∂(K i h).toMeasure, |x| ≤ A := by
    rw [ae_iff]
    have heq : {x : ℝ | ¬ |x| ≤ A} = (Icc (-A) A)ᶜ := by
      ext x
      change (¬ |x| ≤ A) ↔ ¬ (-A ≤ x ∧ x ≤ A)
      exact not_congr abs_le
    rw [heq, measure_compl measurableSet_Icc (measure_ne_top _ _), hKbounded]
    simp
  have hmuBound (i : Fin n) : |mu_f i| ≤ A := by
    change |∫ x : ℝ, f x ∂(L i g).toMeasure| ≤ A
    rw [← hmu i g]
    have H := norm_integral_le_of_norm_le_const (f := fun x : ℝ => x)
      (by simpa only [Real.norm_eq_abs] using hKid i g)
    simpa [Real.norm_eq_abs, measureReal_def] using H
  have hm : 0 < (size g : ℝ) := by exact_mod_cast hsizePos g
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have havg (x : Fin n → ℝ) (C : ℝ) (hx : ∀ i, x i ≤ C) : cltPopMean x ≤ C := by
    apply (div_le_iff₀ hn0).2
    calc
      ∑ i, x i ≤ ∑ _i : Fin n, C := Finset.sum_le_sum (fun i _ => hx i)
      _ = C * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htheta : |theta_f| ≤ A := by
    change |(∑ i, mu_f i) / (n : ℝ)| ≤ A
    rw [abs_div, abs_of_pos hn0]
    exact (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hn0.le).trans
      (havg (fun i => |mu_f i|) A hmuBound)
  have hcov0 : 0 ≤ cltPopCov mu_f mu_f := by
    apply div_nonneg _ (by linarith)
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (mu_f i - theta_f))
  have hcov : cltPopCov mu_f mu_f ≤ 8 * A ^ 2 := by
    apply (div_le_iff₀ (show 0 < (n : ℝ) - 1 by linarith)).2
    calc
      (∑ i, (mu_f i - theta_f) * (mu_f i - theta_f)) ≤ ∑ _i : Fin n, 4 * A ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi := abs_le.mp (hmuBound i)
        have ht := abs_le.mp htheta
        have hlow : -(2 * A) ≤ mu_f i - theta_f := by linarith
        have hhigh : mu_f i - theta_f ≤ 2 * A := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hhigh) (show 0 ≤ 2 * A + (mu_f i - theta_f) by linarith)]
      _ = (n : ℝ) * (4 * A ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 8 * A ^ 2 * ((n : ℝ) - 1) := by
        nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) (sq_nonneg A)]
  have hv (i : Fin n) : v i ≤ A ^ 2 := by
    have hlp : MemLp (fun x : ℝ => x) 2 (K i g).toMeasure :=
      MemLp.of_bound measurable_id.aestronglyMeasurable A
        (by simpa only [Real.norm_eq_abs] using hKid i g)
    change ProbabilityTheory.variance (fun x : ℝ => x) (K i g).toMeasure ≤ A ^ 2
    rw [variance_eq_sub hlp]
    have H : |∫ x : ℝ, x ^ 2 ∂(K i g).toMeasure| ≤ A ^ 2 := by
      have HK : ∀ᵐ x ∂(K i g).toMeasure, ‖x ^ (2 : ℕ)‖ ≤ A ^ 2 := by
        filter_upwards [hKid i g] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
        obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
        nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (show 0 ≤ A + x by linarith)]
      simpa [Real.norm_eq_abs, measureReal_def] using norm_integral_le_of_norm_le_const HK
    change (∫ x : ℝ, x ^ 2 ∂(K i g).toMeasure) - (∫ x : ℝ, x ∂(K i g).toMeasure) ^ 2 ≤ A ^ 2
    exact (sub_le_self _ (sq_nonneg _)).trans ((le_abs_self _).trans H)
  have hVarBd : ProbabilityTheory.variance X P.toMeasure ≤ 9 * A ^ 2 / (size g : ℝ) := by
    rw [hVar]
    calc
      _ ≤ cltPopCov mu_f mu_f / (size g : ℝ) + cltPopMean v / (size g : ℝ) := by
        linarith [div_nonneg hcov0 hn0.le]
      _ ≤ 8 * A ^ 2 / (size g : ℝ) + A ^ 2 / (size g : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right hcov hm.le)
          (div_le_div_of_nonneg_right (havg v (A ^ 2) hv) hm.le)
      _ = _ := by rw [← add_div]; ring
  let E : (Fin n → CLTArm arms) → Set Ω := fun gamma => {ω | alloc ω = gamma}
  have hE (gamma : Fin n → CLTArm arms) : MeasurableSet (E gamma) :=
    halloc (t := {gamma}) MeasurableSpace.measurableSet_top
  have hXmeas : Measurable X := by
    let W : Fin n → Ω → ℝ := fun i => {ω | alloc ω i = g}.indicator (fun ω => Z ω i)
    have hW (i : Fin n) : Measurable (W i) := by
      apply (hZ.eval (a := i)).indicator
      exact halloc (t := {gamma : Fin n → CLTArm arms | gamma i = g})
        MeasurableSpace.measurableSet_top
    have heq : X = fun ω => (∑ i, W i ω) / (size g : ℝ) := by
      funext ω
      simp only [X, W, Z, assigned, Finset.sum_filter, Set.indicator, mem_setOf_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : alloc ω i = g <;> simp [hi]
    rw [heq]
    exact (Finset.measurable_sum _ (fun i _ => hW i)).div_const _
  let T : Set (Fin n → ℝ) := univ.pi (fun _ => Icc (-A) A)
  have hT : MeasurableSet T := MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Icc)
  have hXbd : ∀ᵐ ω ∂P.toMeasure, |X ω| ≤ A := by
    rw [ae_iff]
    have hnull (gamma : Fin n → CLTArm arms) :
        P.toMeasure (E gamma ∩ {ω | ¬ |X ω| ≤ A}) = 0 := by
      by_cases hp : 0 < P.toMeasure.real (E gamma)
      · have hvalid : ∀ h : CLTArm arms, (assigned gamma h).card = size h := by
          by_contra hv'
          have H := hcomplete gamma
          rw [if_neg hv'] at H
          exact hp.ne' H
        have ht : (Measure.pi (fun i : Fin n => (K i (gamma i)).toMeasure)) T = 1 := by
          rw [show T = univ.pi (fun _ : Fin n => Icc (-A) A) from rfl, Measure.pi_pi]
          simp [hKbounded]
        have ht' : (Measure.pi (fun i : Fin n => (K i (gamma i)).toMeasure)) Tᶜ = 0 := by
          rw [measure_compl hT (measure_ne_top _ _), ht]
          simp
        rw [← hKproduct gamma hp, Measure.map_apply hZ hT.compl,
          cond_apply (hE gamma)] at ht'
        have hinter : P.toMeasure (E gamma ∩ Z ⁻¹' Tᶜ) = 0 :=
          (mul_eq_zero.mp ht').resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
        refine le_antisymm ((measure_mono ?_).trans_eq hinter) bot_le
        rintro ω ⟨hω, hbad⟩
        refine ⟨hω, ?_⟩
        intro hscore
        apply hbad
        change alloc ω = gamma at hω
        change |(∑ i ∈ assigned (alloc ω) g, Z ω i) / (size g : ℝ)| ≤ A
        rw [hω, abs_div, abs_of_pos hm]
        apply (div_le_iff₀ hm).2
        calc
          |∑ i ∈ assigned gamma g, Z ω i| ≤ ∑ i ∈ assigned gamma g, |Z ω i| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i ∈ assigned gamma g, A := Finset.sum_le_sum (fun i _ =>
            abs_le.mpr (hscore i (mem_univ i)))
          _ = A * (size g : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, hvalid, mul_comm]
      · have hz : P.toMeasure (E gamma) = 0 :=
          (measureReal_eq_zero_iff (μ := P.toMeasure) (s := E gamma)).mp
            (le_antisymm (le_of_not_gt hp) measureReal_nonneg)
        exact le_antisymm ((measure_mono (fun _ h => h.1)).trans_eq hz) bot_le
    have heq : {ω | ¬ |X ω| ≤ A} = ⋃ gamma, E gamma ∩ {ω | ¬ |X ω| ≤ A} := by
      ext ω
      simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun h => ⟨alloc ω, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    rw [heq, measure_iUnion_null_iff]
    exact hnull
  refine ⟨hXbd, htheta, ?_⟩
  intro ε hε
  have hLp : MemLp X 2 P.toMeasure := MemLp.of_bound hXmeas.aestronglyMeasurable A
    (by simpa only [Real.norm_eq_abs] using hXbd)
  have htail := meas_ge_le_variance_div_sq hLp hε
  rw [hEX] at htail
  have hrel : P.toMeasure {ω | ε < |X ω - theta_f|} ≤
      ENNReal.ofReal (ProbabilityTheory.variance X P.toMeasure / ε ^ 2) :=
    (measure_mono (μ := P.toMeasure) (show {ω | ε < |X ω - theta_f|} ⊆
      {ω | ε ≤ |X ω - theta_f|} from by
        intro ω hω
        change ε < |X ω - theta_f| at hω
        change ε ≤ |X ω - theta_f|
        exact hω.le)).trans htail
  calc
    _ ≤ ProbabilityTheory.variance X P.toMeasure / ε ^ 2 :=
      ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hrel
    _ ≤ (9 * A ^ 2 / (size g : ℝ)) / ε ^ 2 :=
      div_le_div_of_nonneg_right hVarBd (sq_nonneg _)
    _ = _ := div_div _ _ _
  /- @proof-region region.target-node.session.184587fe5695c835 end -/

end

end Statlib.Imported

