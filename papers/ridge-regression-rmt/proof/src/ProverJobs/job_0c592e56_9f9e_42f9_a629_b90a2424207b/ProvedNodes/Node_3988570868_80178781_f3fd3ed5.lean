import Lean
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Vocabulary
import ProverJobs.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Base

namespace PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0c592e56_9f9e_42f9_a629_b90a2424207b.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem ridge_feature_product_moments_80178781 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n p : ℕ) (hn : 0 < n) (hp : 0 < p) (a : ℝ)
    (Sigma : Matrix (Fin p) (Fin p) ℝ)
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) (w x : Ω → Fin p → ℝ)
    (e : Ω → Option (Fin n) → ℝ)
    (hXmeas : Measurable X) (hwmeas : Measurable w)
    (hxmeas : Measurable x) (hemeas : Measurable e)
    (hwInd : IndepFun w X μ)
    (hxInd : IndepFun x (fun ω => (X ω, w ω)) μ)
    (heInd : IndepFun e (fun ω => (X ω, w ω, x ω)) μ)
    (heCoordInd : iIndepFun (fun (r : Option (Fin n)) (ω : Ω) => e ω r) μ)
    (hwMom : ∀ j l : Fin p,
      Integrable (fun ω => w ω j * w ω l) μ ∧
        (∫ ω, w ω j * w ω l ∂μ) = (if j = l then a else 0))
    (hxMom : ∀ i k : Fin p,
      Integrable (fun ω => x ω i * x ω k) μ ∧
        (∫ ω, x ω i * x ω k ∂μ) = Sigma i k)
    (heMom : ∀ r : Option (Fin n),
      Integrable (fun ω => e ω r ^ (2 : ℕ)) μ ∧
        (∫ ω, e ω r ∂μ) = 0 ∧ (∫ ω, e ω r ^ (2 : ℕ) ∂μ) = 1),
    let J := Fin p ⊕ Fin n
    let I := Option (Fin p × J)
    let u : J → Ω → ℝ := fun
      | Sum.inl j, ω => w ω j
      | Sum.inr j, ω => e ω (some j)
    let z : I → Ω → ℝ := fun
      | none, ω => e ω none
      | some (i, j), ω => x ω i * u j ω
    let C : J → J → ℝ := fun
      | Sum.inl j, Sum.inl l => if j = l then a else 0
      | Sum.inr j, Sum.inr l => if j = l then 1 else 0
      | Sum.inl _, Sum.inr _ => 0
      | Sum.inr _, Sum.inl _ => 0
    ∀ s t : I,
      Integrable (fun ω => z s ω * z t ω) μ ∧
        IndepFun (fun ω => z s ω * z t ω) X μ ∧
        (∫ ω, z s ω * z t ω ∂μ) =
          (match s, t with
          | none, none => 1
          | none, some _ => 0
          | some _, none => 0
          | some (i, j), some (k, l) => Sigma i k * C j l) := by
  /- @proof-region region.target-node.session.cc564181f82c1fca begin -/
  intro Ω mΩ μ hμ n p hn hp a Sigma X w x e hXmeas hwmeas hxmeas hemeas
    hwInd hxInd heInd heCoordInd hwMom hxMom heMom
  dsimp only
  have hwm : ∀ j : Fin p, Measurable (fun ω => w ω j) := by
    intro j
    fun_prop
  have hxm : ∀ i : Fin p, Measurable (fun ω => x ω i) := by
    intro i
    fun_prop
  have hem : ∀ r : Option (Fin n), Measurable (fun ω => e ω r) := by
    intro r
    fun_prop
  have coordInt (f : Ω → ℝ) (hf : Measurable f)
      (h : Integrable (fun ω => f ω * f ω) μ) : Integrable f μ := by
    have h₂ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
      (by simpa only [pow_two] using h)
    exact h₂.integrable (by norm_num)
  have hwi (j : Fin p) : Integrable (fun ω => w ω j) μ :=
    coordInt _ (hwm j) (hwMom j j).1
  have hxi (i : Fin p) : Integrable (fun ω => x ω i) μ :=
    coordInt _ (hxm i) (hxMom i i).1
  have hei (r : Option (Fin n)) : Integrable (fun ω => e ω r) μ :=
    coordInt _ (hem r) (by simpa only [pow_two] using (heMom r).1)
  have mulMom (f g : Ω → ℝ) (hi : IndepFun f g μ)
      (hf : Integrable f μ) (hg : Integrable g μ) :
      Integrable (fun ω => f ω * g ω) μ ∧
        (∫ ω, f ω * g ω ∂μ) = (∫ ω, f ω ∂μ) * (∫ ω, g ω ∂μ) :=
    ⟨hi.integrable_mul hf hg,
      hi.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable⟩
  have ePair (r t : Option (Fin n)) :
      Integrable (fun ω => e ω r * e ω t) μ ∧
      (∫ ω, e ω r * e ω t ∂μ) = (if r = t then 1 else 0) := by
    by_cases h : r = t
    · subst t
      simpa only [if_pos rfl, pow_two] using And.intro (heMom r).1 (heMom r).2.2
    · obtain ⟨hi, hm⟩ := mulMom _ _ (heCoordInd.indepFun h) (hei r) (hei t)
      exact ⟨hi, by rw [hm, (heMom r).2.1, zero_mul, if_neg h]⟩
  have regroup {A B D : Type} [MeasurableSpace A] [MeasurableSpace B]
      [MeasurableSpace D] (f : Ω → A) (g : Ω → B) (h : Ω → D)
      (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
      (hfg : IndepFun f g μ) (hfh : IndepFun (fun ω => (f ω, g ω)) h μ) :
      IndepFun f (fun ω => (g ω, h ω)) μ := by
    have hgh : IndepFun g h μ := hfh.comp measurable_snd measurable_id
    haveI := Measure.isProbabilityMeasure_map (μ := μ) hg.aemeasurable
    haveI := Measure.isProbabilityMeasure_map (μ := μ) hh.aemeasurable
    have h₁ := (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).mp hfg
    have h₂ := (indepFun_iff_map_prod_eq_prod_map_map (hf.prodMk hg).aemeasurable
      hh.aemeasurable).mp hfh
    have h₃ := (indepFun_iff_map_prod_eq_prod_map_map hg.aemeasurable hh.aemeasurable).mp hgh
    apply (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable
      (hg.prodMk hh).aemeasurable).mpr
    rw [h₃]
    calc
      Measure.map (fun ω => (f ω, g ω, h ω)) μ =
          Measure.map (MeasurableEquiv.prodAssoc : (A × B) × D ≃ᵐ A × B × D)
            (Measure.map (fun ω => ((f ω, g ω), h ω)) μ) := by
              rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable
                ((hf.prodMk hg).prodMk hh)]
              rfl
      _ = _ := by
        rw [h₂, h₁]
        exact (measurePreserving_prodAssoc (Measure.map f μ) (Measure.map g μ)
          (Measure.map h μ)).map_eq
  have hwxInd : IndepFun X (fun ω => (w ω, x ω)) μ :=
    regroup X w x hXmeas hwmeas hxmeas hwInd.symm hxInd.symm
  have hBlock : IndepFun (fun ω => ((w ω, x ω), e ω)) X μ :=
    (regroup X (fun ω => (w ω, x ω)) e hXmeas (hwmeas.prodMk hxmeas) hemeas
      hwxInd heInd.symm).symm
  have blockMom (f g : (Fin p → ℝ) → ℝ) (h : (Option (Fin n) → ℝ) → ℝ)
      (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
      (b c d : ℝ)
      (fMom : Integrable (fun ω => f (w ω)) μ ∧ (∫ ω, f (w ω) ∂μ) = b)
      (gMom : Integrable (fun ω => g (x ω)) μ ∧ (∫ ω, g (x ω) ∂μ) = c)
      (hMom : Integrable (fun ω => h (e ω)) μ ∧ (∫ ω, h (e ω) ∂μ) = d) :
      Integrable (fun ω => (f (w ω) * g (x ω)) * h (e ω)) μ ∧
      IndepFun (fun ω => (f (w ω) * g (x ω)) * h (e ω)) X μ ∧
      (∫ ω, (f (w ω) * g (x ω)) * h (e ω) ∂μ) = b * c * d := by
    have hfg : IndepFun (fun ω => f (w ω)) (fun ω => g (x ω)) μ :=
      hxInd.symm.comp (hf.comp measurable_snd) hg
    have hfgh : IndepFun (fun ω => f (w ω) * g (x ω)) (fun ω => h (e ω)) μ :=
      heInd.symm.comp ((hf.comp measurable_snd.fst).mul (hg.comp measurable_snd.snd)) hh
    obtain ⟨hi, hm⟩ := mulMom _ _ hfg fMom.1 gMom.1
    obtain ⟨hi', hm'⟩ := mulMom _ _ hfgh hi hMom.1
    refine ⟨hi', ?_, by rw [hm', hm, fMom.2, gMom.2, hMom.2]⟩
    exact hBlock.comp
      (((hf.comp measurable_fst.fst).mul (hg.comp measurable_fst.snd)).mul
        (hh.comp measurable_snd)) measurable_id
  have oneMom : Integrable (fun _ : Ω => (1 : ℝ)) μ ∧ (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 :=
    ⟨integrable_const 1, by simp [integral_const]⟩
  have wSingle (j : Fin p) :
      Integrable (fun ω => w ω j) μ ∧ (∫ ω, w ω j ∂μ) = (∫ ω, w ω j ∂μ) :=
    ⟨hwi j, rfl⟩
  have xSingle (i : Fin p) :
      Integrable (fun ω => x ω i) μ ∧ (∫ ω, x ω i ∂μ) = (∫ ω, x ω i ∂μ) :=
    ⟨hxi i, rfl⟩
  have eSingle (r : Option (Fin n)) :
      Integrable (fun ω => e ω r) μ ∧ (∫ ω, e ω r ∂μ) = 0 :=
    ⟨hei r, (heMom r).2.1⟩
  have freshTrain (j : Fin n) :
      Integrable (fun ω => e ω none * e ω (some j)) μ ∧
      (∫ ω, e ω none * e ω (some j) ∂μ) = 0 := by
    simpa using ePair none (some j)
  have trainPair (j l : Fin n) :
      Integrable (fun ω => e ω (some j) * e ω (some l)) μ ∧
      (∫ ω, e ω (some j) * e ω (some l) ∂μ) = (if j = l then 1 else 0) := by
    simpa using ePair (some j) (some l)
  have noneSome (i : Fin p) (j : Fin p ⊕ Fin n) :
      let F : Ω → ℝ := fun ω => e ω none * (x ω i *
        (match j with | Sum.inl l => w ω l | Sum.inr l => e ω (some l)))
      Integrable F μ ∧ IndepFun F X μ ∧ (∫ ω, F ω ∂μ) = 0 := by
    cases j with
    | inl j =>
      simpa only [mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] using
        blockMom (fun v => v j) (fun v => v i) (fun v => v none)
          (measurable_pi_apply j) (measurable_pi_apply i) (measurable_pi_apply none)
          _ _ 0 (wSingle j) (xSingle i) (eSingle none)
    | inr j =>
      simpa only [one_mul, mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] using
        blockMom (fun _ => 1) (fun v => v i) (fun v => v none * v (some j))
          measurable_const (measurable_pi_apply i)
          ((measurable_pi_apply none).mul (measurable_pi_apply (some j)))
          1 _ 0 oneMom (xSingle i) (freshTrain j)
  intro s t
  rcases s with _ | ⟨i, j⟩ <;> rcases t with _ | ⟨k, l⟩
  · have hm := ePair none none
    simpa only [if_pos rfl, one_mul, mul_one] using
      blockMom (fun _ => 1) (fun _ => 1) (fun v => v none * v none)
        measurable_const measurable_const ((measurable_pi_apply none).mul (measurable_pi_apply none))
        1 1 1 oneMom oneMom (by simpa only [if_pos rfl] using hm)
  · cases l with
    | inl l => exact noneSome k (Sum.inl l)
    | inr l => exact noneSome k (Sum.inr l)
  · cases j with
    | inl j => simpa only [mul_comm] using noneSome i (Sum.inl j)
    | inr j => simpa only [mul_comm] using noneSome i (Sum.inr j)
  · cases j with
    | inl j =>
      cases l with
      | inl l =>
        simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using
          blockMom (fun v => v j * v l) (fun v => v i * v k) (fun _ => 1)
            ((measurable_pi_apply j).mul (measurable_pi_apply l))
            ((measurable_pi_apply i).mul (measurable_pi_apply k)) measurable_const
            _ _ 1 (hwMom j l) (hxMom i k) oneMom
      | inr l =>
        simpa only [mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] using
          blockMom (fun v => v j) (fun v => v i * v k) (fun v => v (some l))
            (measurable_pi_apply j) ((measurable_pi_apply i).mul (measurable_pi_apply k))
            (measurable_pi_apply (some l)) _ _ 0 (wSingle j) (hxMom i k) (eSingle (some l))
    | inr j =>
      cases l with
      | inl l =>
        simpa only [mul_zero, zero_mul, mul_assoc, mul_left_comm, mul_comm] using
          blockMom (fun v => v l) (fun v => v i * v k) (fun v => v (some j))
            (measurable_pi_apply l) ((measurable_pi_apply i).mul (measurable_pi_apply k))
            (measurable_pi_apply (some j)) _ _ 0 (wSingle l) (hxMom i k) (eSingle (some j))
      | inr l =>
        simpa only [one_mul, mul_one, mul_assoc, mul_left_comm, mul_comm] using
          blockMom (fun _ => 1) (fun v => v i * v k) (fun v => v (some j) * v (some l))
            measurable_const ((measurable_pi_apply i).mul (measurable_pi_apply k))
            ((measurable_pi_apply (some j)).mul (measurable_pi_apply (some l)))
            1 _ _ oneMom (hxMom i k) (trainPair j l)
  /- @proof-region region.target-node.session.cc564181f82c1fca end -/

end Statlib.Imported

