import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem dropout_split_gaussian_integral_7d0239f5 : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n r : ℕ) (X : Fin n → Ω → Support r) (G : ΩG → Support r) (t eps : ℝ)
    (hX : ∀ i : Fin n, Measurable (X i)) (hG : Measurable G)
    (hGaussian : IsGaussian (Measure.map G Q))
    (hCenter : (∫ g, G g ∂Q) = 0)
    (ht0 : 0 < t) (ht1 : t < 1) (hSeed : 0 < t + eps),
    let D := Finset (Fin n)
    letI : MeasurableSpace D := ⊤
    let H := Support r
    let E := Fin n → H
    let U : Ω → E := fun omega i => X i omega
    let P0 : Measure E := Measure.map U P
    let Q0 : Measure H := Measure.map G Q
    let w : D → ℝ := maskWeight t
    let M : Measure D := ∑ b : D, ENNReal.ofReal (w b) • Measure.dirac b
    let B := (D × E) × H
    let W := (B × (E × E)) × H
    let PW : Measure W := (((M.prod P0).prod Q0).prod (P0.prod P0)).prod Q0
    let sigma := Real.sqrt ((t + eps) / 2)
    let raw : W → H := fun x =>
      (1 + t) • (∑ k ∈ x.1.1.1.1, x.1.1.1.2 k) + sigma • x.1.1.2 + sigma • x.2
    let J : Fin n → W → B × (H × H) := fun i x =>
      ((x.1.1.1, raw x), (x.1.2.1 i, x.1.2.2 i))
    let Jsingle : D → ((Ω × ΩG) × (H × H)) → B × (H × H) := fun b x =>
      (((b, U x.1.1), dropoutRaw X G eps t b x.1), x.2)
    IsProbabilityMeasure M →
      (∀ b : D, 0 ≤ w b) ∧
        ∀ i : Fin n,
          let mu : Measure H := Measure.map (X i) P
          Measure.map (J i) PW =
            ∑ b : D, ENNReal.ofReal (w b) •
              Measure.map (Jsingle b) ((P.prod Q).prod (mu.prod mu)) := by
  /- @proof-region region.target-node.session.97cae6c03b7dac31 begin -/
  classical
  intro Ω ΩG mΩ mΩG P Q hP hQ n r X G t eps hX hG hGaussian hCenter ht0 ht1 hSeed
  intro D H E U P0 Q0 w M B W PW sigma raw J Jsingle hM
  letI : MeasurableSpace D := ⊤
  letI : DiscreteMeasurableSpace D := ⟨fun _ => trivial⟩
  letI : IsProbabilityMeasure M := hM
  letI : IsGaussian Q0 := hGaussian
  have hU : Measurable U := measurable_pi_lambda _ hX
  letI : IsProbabilityMeasure P0 := Measure.isProbabilityMeasure_map hU.aemeasurable
  constructor
  · intro b
    have hd : 0 < (1 + t)^2 := by positivity
    have ha : 0 ≤ (1 - t) / (1 + t)^2 := div_nonneg (by linarith) hd.le
    have hb : (1 - t) / (1 + t)^2 ≤ 1 := by
      apply (div_le_iff₀ hd).2
      nlinarith [sq_nonneg t]
    change 0 ≤ maskWeight t b
    unfold maskWeight
    exact Finset.prod_nonneg fun j _ => by split <;> linarith
  · intro i mu
    have hsplit : Measure.map (fun z : H × H => sigma • z.1 + sigma • z.2) (Q0.prod Q0) =
        Measure.map (fun g : ΩG => Real.sqrt (t + eps) • G g) Q := by
      have hc : (∫ z : H, id z ∂Q0) = 0 := by
        change (∫ z : H, id z ∂(Measure.map G Q)) = 0
        rw [integral_map hG.aemeasurable]
        · exact hCenter
        · exact measurable_id.aestronglyMeasurable
      have hd : ∀ L : StrongDual ℝ H, (∫ z : H, L z ∂Q0) = 0 := by
        intro L
        have h := L.integral_comp_comm (μ := Q0) IsGaussian.integrable_id
        simpa only [hc, map_zero] using h
      let R := ContinuousLinearMap.rotation (E := H) (Real.pi / 4)
      have hR : Measure.map R (Q0.prod Q0) = Q0.prod Q0 :=
        IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero hd _
      let S : H → H := fun z => Real.sqrt (t + eps) • z
      have hS : Measurable S := by
        exact (continuous_const.smul (continuous_id : Continuous (id : H → H))).measurable
      have hF : Measure.map (Prod.fst : H × H → H) (Q0.prod Q0) = Q0 :=
        measurePreserving_fst.map_eq
      have hk : Real.sqrt (t + eps) * (Real.sqrt 2 / 2) = sigma := by
        dsimp [sigma]
        have he : Real.sqrt (2 : ℝ) / 2 = Real.sqrt (1 / 2) := by
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1)]
          rw [Real.sqrt_one, div_eq_div_iff (by norm_num) (by positivity)]
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        rw [he, ← Real.sqrt_mul hSeed.le]
        congr 1
        ring
      have heq : S ∘ Prod.fst ∘ (R : H × H → H × H) =
          (fun z : H × H => sigma • z.1 + sigma • z.2) := by
        funext z
        simp only [Function.comp_apply, R, S, ContinuousLinearMap.rotation_apply,
          Real.cos_pi_div_four, Real.sin_pi_div_four, smul_add, smul_smul, hk]
      calc
        _ = Measure.map (S ∘ Prod.fst) (Measure.map R (Q0.prod Q0)) := by
          rw [Measure.map_map (hS.comp measurable_fst) R.continuous.measurable, Function.comp_assoc, heq]
        _ = Measure.map S Q0 := by
          rw [hR, ← Measure.map_map hS measurable_fst, hF]
        _ = _ := Measure.map_map hS hG
    let A := M.prod P0
    let C := P0.prod P0
    have hswap : MeasurePreserving (Prod.swap : (E × E) × H → H × (E × E))
        (C.prod Q0) (Q0.prod C) :=
      ⟨measurable_snd.prodMk measurable_fst, Measure.prod_swap⟩
    have hrev : MeasurePreserving ((MeasurableEquiv.prodAssoc :
        ((D × E) × (H × H)) × (E × E) ≃ᵐ (D × E) × ((H × H) × (E × E))).symm)
        (A.prod ((Q0.prod Q0).prod C)) ((A.prod (Q0.prod Q0)).prod C) := by
      have h := (MeasurableEquiv.prodAssoc :
        ((D × E) × (H × H)) × (E × E) ≃ᵐ (D × E) × ((H × H) × (E × E))).measurePreserving_symm
          ((A.prod (Q0.prod Q0)).prod C)
      rw [(measurePreserving_prodAssoc A (Q0.prod Q0) C).map_eq] at h
      exact h
    have hrev' : MeasurePreserving ((MeasurableEquiv.prodAssoc :
        (H × H) × (E × E) ≃ᵐ H × (H × (E × E))).symm)
        (Q0.prod (Q0.prod C)) ((Q0.prod Q0).prod C) := by
      have h := (MeasurableEquiv.prodAssoc :
        (H × H) × (E × E) ≃ᵐ H × (H × (E × E))).measurePreserving_symm ((Q0.prod Q0).prod C)
      rw [(measurePreserving_prodAssoc Q0 Q0 C).map_eq] at h
      exact h
    let reord : W → ((D × E) × (H × H)) × (E × E) := fun x =>
      ((x.1.1.1, (x.1.1.2, x.2)), x.1.2)
    have hreord : MeasurePreserving reord PW ((A.prod (Q0.prod Q0)).prod C) := by
      exact hrev.comp (((MeasurePreserving.id A).prod hrev').comp
        ((measurePreserving_prodAssoc A Q0 (Q0.prod C)).comp
          (((MeasurePreserving.id (A.prod Q0)).prod hswap).comp
            (measurePreserving_prodAssoc (A.prod Q0) C Q0))))
    let eval : E → H := fun x => x i
    have heval : Measurable eval := measurable_pi_apply i
    have hEval : MeasurePreserving eval P0 mu := by
      refine ⟨heval, ?_⟩
      change Measure.map eval (Measure.map U P) = _
      rw [Measure.map_map heval hU]
      rfl
    let split : H × H → H := fun z => sigma • z.1 + sigma • z.2
    let seed : ΩG → H := fun g => Real.sqrt (t + eps) • G g
    let L : Measure H := Measure.map seed Q
    have hseed : Measurable seed := by fun_prop
    letI : IsProbabilityMeasure L := Measure.isProbabilityMeasure_map hseed.aemeasurable
    have hSplit : MeasurePreserving split (Q0.prod Q0) L := by
      refine ⟨?_, hsplit⟩
      dsimp [split]
      fun_prop
    let reduce : W → B × (H × H) := fun x =>
      ((x.1.1.1, split (x.1.1.2, x.2)), (eval x.1.2.1, eval x.1.2.2))
    have hreduce : MeasurePreserving reduce PW ((A.prod L).prod (mu.prod mu)) :=
      (((MeasurePreserving.id A).prod hSplit).prod (hEval.prod hEval)).comp hreord
    let base : D × E → H := fun x => ∑ k ∈ x.1, x.2 k
    have hfilter (b : D) : (Finset.univ.filter (fun k : Fin n => k ∈ b)) = b := by
      ext k
      simp
    have hbase : Measurable base := by
      have hf (x : D × E) : ∑ k ∈ x.1, x.2 k =
          ∑ k : Fin n, if k ∈ x.1 then x.2 k else 0 := by
        simpa only [hfilter] using
          (Finset.sum_filter (s := Finset.univ) (fun k => k ∈ x.1) (fun k => x.2 k))
      simp only [base, hf]
      apply Finset.measurable_sum
      intro k _
      exact ((measurable_pi_apply k).comp measurable_snd).ite
        (measurable_fst (MeasurableSet.of_discrete (s := {b : D | k ∈ b}))) measurable_const
    let combine : B × (H × H) → B × (H × H) := fun x =>
      ((x.1.1, (1 + t) • base x.1.1 + x.1.2), x.2)
    have hcombine : Measurable combine := by
      have h1 : Measurable (fun x : B × (H × H) => base x.1.1) :=
        hbase.comp (measurable_fst.comp measurable_fst)
      have h2 : Measurable (fun x : B × (H × H) => (1 + t) • base x.1.1 + x.1.2) :=
        (h1.const_smul (1 + t)).add (measurable_snd.comp measurable_fst)
      exact ((measurable_fst.comp measurable_fst).prodMk h2).prodMk measurable_snd
    have hJ : combine ∘ reduce = J i := by
      funext x
      simp only [Function.comp_apply, combine, reduce, split, eval, base, J, raw, add_assoc]
    let mb : D → Measure D := fun b => ENNReal.ofReal (w b) • Measure.dirac b
    have hMsum : M = Measure.sum mb := (Measure.sum_fintype mb).symm
    letI : IsProbabilityMeasure mu := Measure.isProbabilityMeasure_map (hX i).aemeasurable
    calc
      Measure.map (J i) PW = Measure.map combine ((A.prod L).prod (mu.prod mu)) := by
        rw [← hreduce.map_eq, Measure.map_map hcombine hreduce.measurable, hJ]
      _ = _ := by
        change Measure.map combine (((M.prod P0).prod L).prod (mu.prod mu)) = _
        rw [hMsum, Measure.prod_sum_left, Measure.prod_sum_left, Measure.prod_sum_left,
          Measure.map_sum hcombine.aemeasurable, Measure.sum_fintype]
        apply Finset.sum_congr rfl
        intro b _
        simp only [mb, Measure.prod_smul_left, Measure.map_smul]
        congr 1
        let emb : Ω → D × E := fun x => (b, U x)
        have hEmb : MeasurePreserving emb P ((Measure.dirac b).prod P0) := by
          have hm : Measurable (Prod.mk b : E → D × E) := measurable_const.prodMk measurable_id
          refine ⟨hm.comp hU, ?_⟩
          rw [Measure.dirac_prod]
          exact (Measure.map_map hm hU).symm
        have hPush := (hEmb.prod (show MeasurePreserving seed Q L from ⟨hseed, rfl⟩)).prod
          (MeasurePreserving.id (mu.prod mu))
        rw [← hPush.map_eq, Measure.map_map hcombine hPush.measurable]
        congr 1
        funext x
        have hsum : (∑ k ∈ b, U x.1.1 k) = ∑ k : Fin n, maskedSummand X b k x.1.1 := by
          simpa only [hfilter, U, maskedSummand] using
            (Finset.sum_filter (s := Finset.univ) (fun k => k ∈ b) (fun k => X k x.1.1))
        simp only [Function.comp_apply, Prod.map, combine, emb, base, seed, id, Jsingle,
          dropoutRaw, hsum]
  /- @proof-region region.target-node.session.97cae6c03b7dac31 end -/

end

end Statlib.Imported

