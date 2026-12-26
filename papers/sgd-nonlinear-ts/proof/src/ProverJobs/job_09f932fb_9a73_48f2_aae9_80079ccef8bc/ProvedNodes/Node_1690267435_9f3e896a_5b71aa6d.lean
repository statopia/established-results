import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem synchronous_moment_iteration_9f3e896a : ∀ {Omega : Type*} [MeasurableSpace Omega] {d : ℕ}
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Pi : Measure ℝ) [IsProbabilityMeasure Pi]
    (F : SGDState d × ℝ → SGDState d) (hF : Measurable F)
    (p r : ℝ) (hp : 1 < p) (hr_nonneg : 0 ≤ r) (hr_lt_one : r < 1)
    (hStep : ∀ a b : SGDState d,
      Integrable (fun v : ℝ => ‖F (a, v) - F (b, v)‖ ^ p) Pi ∧
        (∫ v, ‖F (a, v) - F (b, v)‖ ^ p ∂Pi) ≤ r ^ p * ‖a - b‖ ^ p)
    (V : ℕ → Omega → ℝ) (hV : ∀ j : ℕ, Measurable (V j))
    (hIndep : iIndepFun V P)
    (hIdent : ∀ j : ℕ, IdentDistrib (V j) (V 0) P P)
    (hLaw : Measure.map (V 0) P = Pi)
    (init : Omega → SGDState d × SGDState d) (hInit : Measurable init)
    (hInitIndep : IndepFun init (fun w : Omega => fun j : ℕ => V j w) P)
    (hInitMoment : Integrable (fun w : Omega => ‖(init w).1 - (init w).2‖ ^ p) P),
    let pairAt : ℕ → Omega → SGDState d × SGDState d :=
      Nat.rec (motive := fun _ => Omega → SGDState d × SGDState d) init
        (fun j prev w => (F ((prev w).1, V j w), F ((prev w).2, V j w)))
    let diffPower := fun (n : ℕ) (w : Omega) => ‖(pairAt n w).1 - (pairAt n w).2‖ ^ p
    ∀ n : ℕ, Integrable (diffPower n) P ∧
      (∫ w, diffPower n w ∂P) ≤ (r ^ p) ^ n * (∫ w, diffPower 0 w ∂P) := by
  /- @proof-region region.target-node.session.8f4f472c541696b8 begin -/
  intro Ω mΩ d P hP Pi hPi F hF p r hp hr_nonneg hr_lt_one hStep
    V hV hIndep hIdent hLaw init hInit hInitIndep hInitMoment pairAt diffPower n
  have hpair : ∀ j, Measurable (pairAt j) := by
    intro j
    induction j with
    | zero => exact hInit
    | succ j hj =>
      exact (hF.comp (hj.fst.prodMk (hV j))).prodMk
        (hF.comp (hj.snd.prodMk (hV j)))
  have hVlaw (j : ℕ) : Measure.map (V j) P = Pi :=
    (hIdent j).map_eq.trans hLaw
  have hcurrent (j : ℕ) : IndepFun (pairAt j) (V j) P := by
    let A := SGDState d × SGDState d
    let B := ↥(Finset.range j) → ℝ
    let H : Ω → B := fun w i => V i.val w
    let X : Ω → A × B := fun w => (init w, H w)
    have hH : Measurable H := measurable_pi_lambda _ (fun i => hV i.val)
    have hX : Measurable X := hInit.prodMk hH
    have hHV : IndepFun H (V j) P := by
      have hd : Disjoint (Finset.range j) ({j} : Finset ℕ) := by simp
      have hi := iIndepFun.indepFun_finset (Finset.range j) {j} hd hIndep hV
      exact hi.comp (measurable_id (α := B))
        (measurable_pi_apply (⟨j, by simp⟩ : ↥({j} : Finset ℕ)))
    have hIV : IndepFun init (fun w => (H w, V j w)) P := by
      exact hInitIndep.comp measurable_id
        ((measurable_pi_lambda (fun (b : ℕ → ℝ) (i : ↥(Finset.range j)) => b i.val)
          (fun i => measurable_pi_apply i.val)).prodMk (measurable_pi_apply j))
    have hIH : IndepFun init H P :=
      hInitIndep.comp measurable_id
        (measurable_pi_lambda _ (fun (i : ↥(Finset.range j)) => measurable_pi_apply i.val))
    have hXV : IndepFun X (V j) P := by
      let e : (A × B) × ℝ ≃ᵐ A × B × ℝ := MeasurableEquiv.prodAssoc
      have hZ : Measurable (fun w => (X w, V j w)) := hX.prodMk (hV j)
      have he : Measure.map e (Measure.map (fun w => (X w, V j w)) P) =
          Measure.map e ((Measure.map X P).prod (Measure.map (V j) P)) := by
        rw [Measure.map_map e.measurable hZ]
        change Measure.map (fun w => (init w, (H w, V j w))) P = _
        rw [(indepFun_iff_map_prod_eq_prod_map_map hInit.aemeasurable
          (hH.prodMk (hV j)).aemeasurable).mp hIV,
          (indepFun_iff_map_prod_eq_prod_map_map hH.aemeasurable (hV j).aemeasurable).mp hHV]
        have hXlaw : Measure.map X P = (Measure.map init P).prod (Measure.map H P) :=
          (indepFun_iff_map_prod_eq_prod_map_map hInit.aemeasurable hH.aemeasurable).mp hIH
        haveI : IsProbabilityMeasure (Measure.map init P) :=
          Measure.isProbabilityMeasure_map hInit.aemeasurable
        haveI : IsProbabilityMeasure (Measure.map H P) :=
          Measure.isProbabilityMeasure_map hH.aemeasurable
        haveI : IsProbabilityMeasure (Measure.map (V j) P) := by
          rw [hVlaw j]
          infer_instance
        rw [hXlaw]
        exact Measure.prodAssoc_prod.symm
      apply (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable (hV j).aemeasurable).mpr
      have hh := congrArg (Measure.map e.symm) he
      rw [Measure.map_map e.symm.measurable e.measurable,
        Measure.map_map e.symm.measurable e.measurable] at hh
      have heid : (e.symm : A × B × ℝ → (A × B) × ℝ) ∘ e = id := by
        funext x
        exact e.symm_apply_apply x
      simpa only [heid, Measure.map_id] using hh
    have hfactor : ∀ k ≤ j, ∃ G : A × B → A, Measurable G ∧ pairAt k = G ∘ X := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨Prod.fst, measurable_fst, rfl⟩
      | succ k ih =>
        intro hk
        have hkj : k < j := hk
        obtain ⟨G, hG, hEq⟩ := ih (Nat.le_of_lt hkj)
        let i : ↥(Finset.range j) := ⟨k, Finset.mem_range.mpr hkj⟩
        let W : A × B → ℝ := fun x => x.2 i
        have hW : Measurable W := (measurable_pi_apply i).comp measurable_snd
        refine ⟨fun x => (F ((G x).1, W x), F ((G x).2, W x)),
          (hF.comp (hG.fst.prodMk hW)).prodMk (hF.comp (hG.snd.prodMk hW)), ?_⟩
        funext w
        change (F ((pairAt k w).1, V k w), F ((pairAt k w).2, V k w)) = _
        rw [hEq]
        rfl
    obtain ⟨G, hG, hEq⟩ := hfactor j le_rfl
    rw [hEq]
    exact hXV.comp hG measurable_id
  have hone (j : ℕ) (hj : Integrable (diffPower j) P) :
      Integrable (diffPower (j + 1)) P ∧
        (∫ w, diffPower (j + 1) w ∂P) ≤ r ^ p * (∫ w, diffPower j w ∂P) := by
    let A := SGDState d × SGDState d
    let μ := Measure.map (pairAt j) P
    haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (hpair j).aemeasurable
    let Z : Ω → A × ℝ := fun w => (pairAt j w, V j w)
    have hZ : Measurable Z := (hpair j).prodMk (hV j)
    have hZlaw : Measure.map Z P = μ.prod Pi := by
      rw [← hVlaw j]
      exact (indepFun_iff_map_prod_eq_prod_map_map (hpair j).aemeasurable
        (hV j).aemeasurable).mp (hcurrent j)
    let D : A → ℝ := fun a => ‖a.1 - a.2‖ ^ p
    let K : A × ℝ → ℝ := fun z => ‖F (z.1.1, z.2) - F (z.1.2, z.2)‖ ^ p
    have hD : Measurable D := (measurable_fst.sub measurable_snd).norm.pow measurable_const
    have hK : Measurable K :=
      ((hF.comp (measurable_fst.fst.prodMk measurable_snd)).sub
        (hF.comp (measurable_fst.snd.prodMk measurable_snd))).norm.pow measurable_const
    have hDint : Integrable D μ :=
      (integrable_map_measure hD.aestronglyMeasurable (hpair j).aemeasurable).mpr hj
    let M : A → ℝ := fun a => ∫ v, K (a, v) ∂Pi
    have hM : StronglyMeasurable M :=
      StronglyMeasurable.integral_prod_right' hK.stronglyMeasurable
    have hKnonneg (z : A × ℝ) : 0 ≤ K z := by
      dsimp [K]
      positivity
    have hMnonneg (a : A) : 0 ≤ M a :=
      integral_nonneg (fun v => hKnonneg (a, v))
    have hMle (a : A) : M a ≤ r ^ p * D a := (hStep a.1 a.2).2
    have hRnonneg (a : A) : 0 ≤ r ^ p * D a := by
      dsimp [D]
      positivity
    have hRint : Integrable (fun a => r ^ p * D a) μ := hDint.const_mul _
    have hMint : Integrable M μ := by
      apply hRint.mono hM.aestronglyMeasurable
      exact Filter.Eventually.of_forall (fun a => by
        rw [Real.norm_of_nonneg (hMnonneg a), Real.norm_of_nonneg (hRnonneg a)]
        exact hMle a)
    have hKint : Integrable K (μ.prod Pi) := by
      apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
      refine ⟨Filter.Eventually.of_forall (fun a => (hStep a.1 a.2).1), ?_⟩
      have heq : (fun a : A => ∫ v, ‖K (a, v)‖ ∂Pi) = M := by
        funext a
        exact integral_congr_ae (Filter.Eventually.of_forall
          (fun v => Real.norm_of_nonneg (hKnonneg (a, v))))
      rw [heq]
      exact hMint
    have hnextInt : Integrable (diffPower (j + 1)) P := by
      apply (integrable_map_measure hK.aestronglyMeasurable hZ.aemeasurable).mp
      rwa [hZlaw]
    refine ⟨hnextInt, ?_⟩
    calc
      (∫ w, diffPower (j + 1) w ∂P) = ∫ z, K z ∂(μ.prod Pi) := by
        rw [← hZlaw]
        exact (integral_map hZ.aemeasurable hK.aestronglyMeasurable).symm
      _ = ∫ a, M a ∂μ := integral_prod K hKint
      _ ≤ ∫ a, r ^ p * D a ∂μ := integral_mono hMint hRint hMle
      _ = r ^ p * (∫ w, diffPower j w ∂P) := by
        have hdmap : (∫ a, D a ∂μ) = ∫ w, diffPower j w ∂P :=
          integral_map (hpair j).aemeasurable hD.aestronglyMeasurable
        rw [integral_const_mul, hdmap]
  induction n with
  | zero => exact ⟨hInitMoment, by simp⟩
  | succ n ih =>
    obtain ⟨hint, hle⟩ := hone n ih.1
    refine ⟨hint, hle.trans ?_⟩
    calc
      r ^ p * (∫ w, diffPower n w ∂P) ≤
          r ^ p * ((r ^ p) ^ n * (∫ w, diffPower 0 w ∂P)) :=
        mul_le_mul_of_nonneg_left ih.2 (by positivity)
      _ = (r ^ p) ^ (n + 1) * (∫ w, diffPower 0 w ∂P) := by
        rw [pow_succ]
        ring
  /- @proof-region region.target-node.session.8f4f472c541696b8 end -/

end Statlib.Imported

