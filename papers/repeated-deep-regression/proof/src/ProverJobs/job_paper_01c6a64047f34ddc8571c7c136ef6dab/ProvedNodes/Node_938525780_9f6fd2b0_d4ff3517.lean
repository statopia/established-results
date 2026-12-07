import Statlib.Nonparametric.Vocabulary.Loss
import Lean
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Vocabulary
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Base
import ProverJobs.job_paper_01c6a64047f34ddc8571c7c136ef6dab.ProvedNodes.Node_4110840354_27b06e4f_0455dfd4

namespace PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01c6a64047f34ddc8571c7c136ef6dab.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open Statlib.Nonparametric.Vocabulary
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_938525780_9f6fd2b0 : ∀ {Ωs : Type*} [MeasurableSpace Ωs]
    {Ωp : Type*} [MeasurableSpace Ωp]
    (μ : Measure Ωp) [IsProbabilityMeasure μ]
    (Px : Measure Ωs) [IsProbabilityMeasure Px]
    (n m : ℕ) (X : Ωp → Fin n → Fin m → Ωs)
    (hX_meas : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω => X ω i j))
    (hX_indep : iIndepFun (fun q : Fin n × Fin m => fun ω => X ω q.1 q.2) μ)
    (hX_law : ∀ q : Fin n × Fin m, μ.map (fun ω => X ω q.1 q.2) = Px),
    
    iIndepFun
        (fun q : Fin n × Fin m => fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2))
        (μ.prod μ) ∧
      
      (∀ q : Fin n × Fin m,
        (μ.prod μ).map (fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2)) =
          Px.prod Px) ∧
      
      
      (∀ σ : Fin n → Fin m → Bool,
        Measurable (fun p : Ωp × Ωp => fun q : Fin n × Fin m =>
            if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2)
            else (X p.2 q.1 q.2, X p.1 q.1 q.2)) ∧
          (μ.prod μ).map (fun p : Ωp × Ωp => fun q : Fin n × Fin m =>
              if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2)
              else (X p.2 q.1 q.2, X p.1 q.1 q.2)) =
            Measure.pi (fun _ : Fin n × Fin m => Px.prod Px)) ∧
      
      (∀ σ : Fin n → Fin m → Bool,
        (μ.prod μ).map (fun p : Ωp × Ωp => fun q : Fin n × Fin m =>
            if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2)
            else (X p.2 q.1 q.2, X p.1 q.1 q.2)) =
          (μ.prod μ).map (fun p : Ωp × Ωp => fun q : Fin n × Fin m =>
            (X p.1 q.1 q.2, X p.2 q.1 q.2))) := by
  /- @proof-region region.target-node.session.e2fafc7536c38788 begin -/
  intro Ωs instΩs Ωp instΩp μ instμ Px instPx n m X hX_meas hX_indep hX_law
  have hYmeas : ∀ q : Fin n × Fin m, Measurable (fun ω : Ωp => X ω q.1 q.2) :=
    fun q => hX_meas q.1 q.2
  have hA : Measurable (fun ω : Ωp => fun q : Fin n × Fin m => X ω q.1 q.2) :=
    measurable_pi_iff.mpr hYmeas
  have hν : Measure.map (fun ω : Ωp => fun q : Fin n × Fin m => X ω q.1 q.2) μ =
      Measure.pi (fun _ : Fin n × Fin m => Px) := by
    have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun q ω => X ω q.1 q.2)
      (fun q => (hYmeas q).aemeasurable)).mp hX_indep
    rw [show (fun q : Fin n × Fin m => Measure.map (fun ω : Ωp => X ω q.1 q.2) μ) = (fun _ => Px)
      from funext (fun q => hX_law q)] at h
    simpa using h
  obtain hev : ∀ q : Fin n × Fin m, Measurable (fun f : Fin n × Fin m → Ωs => f q) :=
    fun q => measurable_pi_iff.mp measurable_id q
  have hpair : Measurable (fun (ab : ((Fin n × Fin m) → Ωs) × ((Fin n × Fin m) → Ωs)) (q : Fin n × Fin m) => (ab.1 q, ab.2 q)) := by
    refine measurable_pi_iff.mpr (fun q => ?_)
    exact ((hev q).comp measurable_fst).prodMk ((hev q).comp measurable_snd)
  have hAA_meas : Measurable (fun p : Ωp × Ωp => ((fun ω => fun q : Fin n × Fin m => X ω q.1 q.2) p.1, (fun ω => fun q : Fin n × Fin m => X ω q.1 q.2) p.2)) :=
    (hA.comp measurable_fst).prodMk (hA.comp measurable_snd)
  have hcore : Measure.map (fun (ab : ((Fin n × Fin m) → Ωs) × ((Fin n × Fin m) → Ωs)) (q : Fin n × Fin m) => (ab.1 q, ab.2 q))
      ((Measure.pi (fun _ : Fin n × Fin m => Px)).prod (Measure.pi (fun _ : Fin n × Fin m => Px))) =
      Measure.pi (fun _ : Fin n × Fin m => Px.prod Px) :=
    statopia_math_node_4110840354_27b06e4f (ι := Fin n × Fin m) (α := Ωs) (ν := Px)
  have hAA : Measure.map (fun p : Ωp × Ωp => ((fun ω => fun q : Fin n × Fin m => X ω q.1 q.2) p.1, (fun ω => fun q : Fin n × Fin m => X ω q.1 q.2) p.2)) (μ.prod μ) =
      (Measure.pi (fun _ : Fin n × Fin m => Px)).prod (Measure.pi (fun _ : Fin n × Fin m => Px)) := by
    have h := (Measure.map_prod_map μ μ hA hA).symm
    rw [hν] at h
    simpa [Prod.map] using h
  have harray : Measure.map (fun p : Ωp × Ωp => fun q : Fin n × Fin m => (X p.1 q.1 q.2, X p.2 q.1 q.2)) (μ.prod μ) =
      Measure.pi (fun _ : Fin n × Fin m => Px.prod Px) := by
    have hcomp : (fun p : Ωp × Ωp => fun q : Fin n × Fin m => (X p.1 q.1 q.2, X p.2 q.1 q.2))
        = (fun (ab : ((Fin n × Fin m) → Ωs) × ((Fin n × Fin m) → Ωs)) (q : Fin n × Fin m) => (ab.1 q, ab.2 q))
          ∘ (fun p : Ωp × Ωp => ((fun ω => fun q : Fin n × Fin m => X ω q.1 q.2) p.1, (fun ω => fun q : Fin n × Fin m => X ω q.1 q.2) p.2)) := by
      funext p q; rfl
    rw [hcomp, ← Measure.map_map hpair hAA_meas, hAA, hcore]
  have hB : ∀ q : Fin n × Fin m, Measure.map (fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2)) (μ.prod μ) = Px.prod Px := by
    intro q
    have h := (Measure.map_prod_map μ μ (hYmeas q) (hYmeas q)).symm
    rw [hX_law q] at h
    simpa [Prod.map] using h
  have hpairq_meas : ∀ q : Fin n × Fin m, Measurable (fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2)) := by
    intro q
    exact ((hYmeas q).comp measurable_fst).prodMk ((hYmeas q).comp measurable_snd)
  have hpairq_swap : ∀ q : Fin n × Fin m, Measurable (fun p : Ωp × Ωp => (X p.2 q.1 q.2, X p.1 q.1 q.2)) := by
    intro q
    exact ((hYmeas q).comp measurable_snd).prodMk ((hYmeas q).comp measurable_fst)
  have hswap : Measurable (Prod.swap : Ωs × Ωs → Ωs × Ωs) :=
    measurable_snd.prodMk measurable_fst
  have hif_p : ∀ (c : Bool) {f g : Ωp × Ωp → Ωs × Ωs},
      Measurable f → Measurable g → Measurable (fun x => if c then f x else g x) := by
    intro c f g hf hg
    by_cases hc : c = true
    · rw [show (fun x : Ωp × Ωp => if c then f x else g x) = f from by funext x; rw [if_pos hc]]
      exact hf
    · rw [show (fun x : Ωp × Ωp => if c then f x else g x) = g from by funext x; rw [if_neg hc]]
      exact hg
  have hif_s : ∀ (c : Bool) {f g : Ωs × Ωs → Ωs × Ωs},
      Measurable f → Measurable g → Measurable (fun x => if c then f x else g x) := by
    intro c f g hf hg
    by_cases hc : c = true
    · rw [show (fun x : Ωs × Ωs => if c then f x else g x) = f from by funext x; rw [if_pos hc]]
      exact hf
    · rw [show (fun x : Ωs × Ωs => if c then f x else g x) = g from by funext x; rw [if_neg hc]]
      exact hg
  have hA_indep : iIndepFun (fun (q : Fin n × Fin m) (p : Ωp × Ωp) => (X p.1 q.1 q.2, X p.2 q.1 q.2)) (μ.prod μ) := by
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun (q : Fin n × Fin m) (p : Ωp × Ωp) => (X p.1 q.1 q.2, X p.2 q.1 q.2)) (fun q => (hpairq_meas q).aemeasurable)).mpr ?_
    show Measure.map (fun p : Ωp × Ωp => fun q : Fin n × Fin m => (X p.1 q.1 q.2, X p.2 q.1 q.2)) (μ.prod μ)
        = Measure.pi (fun q : Fin n × Fin m => Measure.map (fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2)) (μ.prod μ))
    rw [show (fun q : Fin n × Fin m => Measure.map (fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2)) (μ.prod μ)) = (fun _ => Px.prod Px) from funext hB, harray]
  have hC_meas : ∀ σ : Fin n → Fin m → Bool, Measurable (fun p : Ωp × Ωp => fun q : Fin n × Fin m => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) := by
    intro σ
    refine measurable_pi_iff.mpr (fun q => ?_)
    exact hif_p (σ q.1 q.2) (hpairq_meas q) (hpairq_swap q)
  have hC_law : ∀ σ : Fin n → Fin m → Bool, Measure.map (fun p : Ωp × Ωp => fun q : Fin n × Fin m => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) (μ.prod μ) = Measure.pi (fun _ : Fin n × Fin m => Px.prod Px) := by
    intro σ
    have hCq_meas : ∀ q : Fin n × Fin m, Measurable (fun p : Ωp × Ωp => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) :=
      fun q => hif_p (σ q.1 q.2) (hpairq_meas q) (hpairq_swap q)
    have hg_meas : ∀ q : Fin n × Fin m, Measurable (fun x : Ωs × Ωs => if σ q.1 q.2 then x else Prod.swap x) := by
      intro q
      simpa using hif_s (σ q.1 q.2) measurable_id hswap
    have hg_q_law : ∀ q : Fin n × Fin m, Measure.map (fun x : Ωs × Ωs => if σ q.1 q.2 then x else Prod.swap x) (Px.prod Px) = Px.prod Px := by
      intro q
      by_cases hc : σ q.1 q.2 = true
      · rw [show (fun x : Ωs × Ωs => if σ q.1 q.2 then x else Prod.swap x) = id from by funext x; simp [if_pos hc]]
        exact Measure.map_id
      · rw [show (fun x : Ωs × Ωs => if σ q.1 q.2 then x else Prod.swap x) = Prod.swap from by funext x; rw [if_neg hc]]
        exact Measure.prod_swap (μ := Px) (ν := Px)
    have hCq_law : ∀ q : Fin n × Fin m, Measure.map (fun p : Ωp × Ωp => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) (μ.prod μ) = Px.prod Px := by
      intro q
      have hgf : Measure.map ((fun x : Ωs × Ωs => if σ q.1 q.2 then x else Prod.swap x) ∘ (fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2))) (μ.prod μ) = Px.prod Px := by
        rw [← Measure.map_map (hg_meas q) (hpairq_meas q), hB q, hg_q_law q]
      rw [show (fun p : Ωp × Ωp => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) = ((fun x : Ωs × Ωs => if σ q.1 q.2 then x else Prod.swap x) ∘ (fun p : Ωp × Ωp => (X p.1 q.1 q.2, X p.2 q.1 q.2))) from by
        funext p; simp [Function.comp_apply, Prod.swap]]
      exact hgf
    have hindep : iIndepFun (fun (q : Fin n × Fin m) (p : Ωp × Ωp) => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) (μ.prod μ) :=
      hA_indep.comp (fun (q : Fin n × Fin m) (x : Ωs × Ωs) => if σ q.1 q.2 then x else Prod.swap x) hg_meas
    have hlaw := (iIndepFun_iff_map_fun_eq_pi_map (f := fun (q : Fin n × Fin m) (p : Ωp × Ωp) => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) (fun q => (hCq_meas q).aemeasurable)).mp hindep
    show Measure.map (fun p : Ωp × Ωp => fun q : Fin n × Fin m => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) (μ.prod μ) = Measure.pi (fun _ : Fin n × Fin m => Px.prod Px)
    rw [hlaw, show (fun q : Fin n × Fin m => Measure.map (fun p : Ωp × Ωp => if σ q.1 q.2 then (X p.1 q.1 q.2, X p.2 q.1 q.2) else (X p.2 q.1 q.2, X p.1 q.1 q.2)) (μ.prod μ)) = (fun _ => Px.prod Px) from funext hCq_law]
  exact ⟨hA_indep, hB, (fun σ => ⟨hC_meas σ, hC_law σ⟩), (fun σ => (hC_law σ).trans harray.symm)⟩
  /- @proof-region region.target-node.session.e2fafc7536c38788 end -/

end
end Statlib.Imported

