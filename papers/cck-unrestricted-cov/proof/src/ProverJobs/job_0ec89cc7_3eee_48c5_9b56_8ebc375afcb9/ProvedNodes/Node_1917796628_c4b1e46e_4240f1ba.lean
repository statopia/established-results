import Lean
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Vocabulary
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Base
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_5caa7bb3a34242e4a2fb
import ProverJobs.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.ExternalNodes.Node_4fbe5d1e9fb54847b292

namespace PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9


open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_0ec89cc7_3eee_48c5_9b56_8ebc375afcb9.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
universe u v

set_option autoImplicit false in
theorem independent_mask_copy_model_c4b1e46e : ∀ {Ω : Type*} {ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    (P : Measure Ω) (Q : Measure ΩG) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (n r : ℕ) (x : Fin n → Ω → EuclideanSpace ℝ (Fin r))
    (g : ΩG → EuclideanSpace ℝ (Fin r)) (t : ℝ)
    (hx : ∀ i : Fin n, Measurable (x i)) (hxIndep : iIndepFun x P)
    (hg : Measurable g) (htPos : 0 < t) (htLt : t < 1),
    let q : ℝ := (1 - t) / (1 + t)^2
    letI : MeasurableSpace (Finset (Fin n)) := ⊤
    let B : Measure (Finset (Fin n)) := ∑ b : Finset (Fin n),
      ENNReal.ofReal
        (PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.maskWeight t b) •
        Measure.dirac b
    let M : Measure (((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)) :=
      ((P.prod Q).prod (P.prod P)).prod B
    let orig : Fin n → (((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)) → EuclideanSpace ℝ (Fin r) :=
      fun i w => x i w.1.1.1
    let copy : Fin n → (((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)) → EuclideanSpace ℝ (Fin r) :=
      fun i w => x i w.1.2.1
    let copyAlt : Fin n → (((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)) → EuclideanSpace ℝ (Fin r) :=
      fun i w => x i w.1.2.2
    let G : (((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)) → EuclideanSpace ℝ (Fin r) :=
      fun w => g w.1.1.2
    let mask : Fin n → (((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)) → Bool :=
      fun i w => decide (i ∈ w.2)
    IsProbabilityMeasure M ∧
      MeasurePreserving (fun w => w.1.1.1) M P ∧
      MeasurePreserving (fun w => w.1.2.1) M P ∧
      MeasurePreserving (fun w => w.1.2.2) M P ∧
      MeasurePreserving (fun w => w.1.1.2) M Q ∧
      (∀ i : Fin n, Measurable (mask i) ∧
        M {w | mask i w = true} = ENNReal.ofReal q) ∧
      PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2JointlyIndependent
        M orig copy copyAlt mask G ∧
      (∀ i : Fin n,
        let mu : Measure (EuclideanSpace ℝ (Fin r)) := Measure.map (x i) P
        MeasurePreserving (fun w => (w.2, (w.1.1, (copy i w, copyAlt i w))))
          M (B.prod ((P.prod Q).prod (mu.prod mu)))) := by
  /- @proof-region region.target-node.session.8f4c36ad99635d29 begin -/
  classical
  intro Ω ΩG mΩ mΩG P Q pP pQ n r x g t hx hxIndep hg htPos htLt
  intro q B M orig copy copyAlt G mask
  letI : MeasurableSpace (Finset (Fin n)) := ⊤
  have hq0 : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (sub_nonneg.mpr htLt.le) (sq_nonneg _)
  have hq1 : q ≤ 1 := by
    dsimp [q]
    apply (div_le_one (by positivity)).2
    nlinarith
  let d : Fin n → Measure Bool := fun _ =>
    ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false
  let mkMask : (Fin n → Bool) → Finset (Fin n) := fun a => Finset.univ.filter fun i => a i = true
  let readMask : Finset (Fin n) → Fin n → Bool := fun b i => decide (i ∈ b)
  have hmMk : Measurable mkMask := by
    intro s hs
    exact MeasurableSet.of_discrete
  have hmRead (i : Fin n) : Measurable (fun b => readMask b i) := by
    intro s hs
    trivial
  have hread (a : Fin n → Bool) (i : Fin n) : readMask (mkMask a) i = a i := by
    cases h : a i <;> simp [readMask, mkMask, h]
  have hmk (b : Finset (Fin n)) : mkMask (readMask b) = b := by
    ext i
    simp [mkMask, readMask]
  have hd (i : Fin n) : IsProbabilityMeasure (d i) := by
    constructor
    simp [d, ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1)]
  letI : ∀ i, IsProbabilityMeasure (d i) := hd
  have hdSigma : ∀ i, SigmaFinite (d i) := fun i => by
    letI := hd i
    infer_instance
  have hmass (i : Fin n) (b : Bool) : d i {b} =
      ENNReal.ofReal (if b then q else 1 - q) := by
    cases b <;> simp [d]
  have hBMap : Measure.map mkMask (Measure.pi d) = B := by
    apply Measure.ext_of_singleton
    intro b
    have hpre : mkMask ⁻¹' {b} = {readMask b} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext i
        rw [← h, hread]
      · rintro rfl
        exact hmk b
    rw [Measure.map_apply hmMk (by trivial), hpre, @Measure.pi_singleton _ _ _ _ d hdSigma]
    simp only [hmass]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by split <;> linarith)]
    dsimp [B]
    rw [Measure.finset_sum_apply, Finset.sum_eq_single b]
    · simp [PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1.maskWeight,
        readMask, q, Measure.dirac_apply' b (by trivial)]
    · intro a _ ha
      simp [Measure.dirac_apply' a (by trivial : MeasurableSet ({b} : Set (Finset (Fin n)))), ha]
    · simp
  have hB : IsProbabilityMeasure B := by
    constructor
    rw [← hBMap, Measure.map_apply hmMk MeasurableSet.univ, Set.preimage_univ, @Measure.pi_univ _ _ _ _ d hdSigma]
    simp only [(hd _).measure_univ, Finset.prod_const_one]
  letI : IsProbabilityMeasure B := hB
  letI : IsProbabilityMeasure M := by
    dsimp [M]
    infer_instance
  have hf : MeasurePreserving Prod.fst M ((P.prod Q).prod (P.prod P)) :=
    measurePreserving_fst
  have hs : MeasurePreserving Prod.snd M B := measurePreserving_snd
  have hf₁ : MeasurePreserving Prod.fst ((P.prod Q).prod (P.prod P)) (P.prod Q) :=
    measurePreserving_fst
  have hf₂ : MeasurePreserving Prod.snd ((P.prod Q).prod (P.prod P)) (P.prod P) :=
    measurePreserving_snd
  refine ⟨inferInstance, measurePreserving_fst.comp (hf₁.comp hf),
    measurePreserving_fst.comp (hf₂.comp hf), measurePreserving_snd.comp (hf₂.comp hf),
    measurePreserving_snd.comp (hf₁.comp hf), ?_, ?_, ?_⟩
  · intro i
    have hpre : {w | mask i w = true} = Prod.snd ⁻¹' ((fun b => readMask b i) ⁻¹' {true}) := rfl
    refine ⟨(hmRead i).comp measurable_snd, ?_⟩
    rw [hpre, hs.measure_preimage ((hmRead i) (MeasurableSet.singleton true)).nullMeasurableSet,
      ← hBMap, Measure.map_apply hmMk ((hmRead i) (MeasurableSet.singleton true))]
    have he : mkMask ⁻¹' ((fun b => readMask b i) ⁻¹' {true}) =
        (fun a : Fin n → Bool => a i) ⁻¹' {true} := by
      ext a
      simp [hread]
    rw [he, (@measurePreserving_eval _ (fun _ => Bool) _ _ d hd i).measure_preimage
      (MeasurableSet.singleton true).nullMeasurableSet, hmass i true]
    rfl
  · unfold PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported.g2JointlyIndependent
    rw [iIndep_iff]
    intro J A hA
    let W := ((Ω × ΩG) × (Ω × Ω)) × Finset (Fin n)
    let I := Fin n ⊕ (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Unit)))
    let C : I → Set W := fun j => if j ∈ J then A j else Set.univ
    have hC (j : I) : MeasurableSet[(Sum.elim (fun i => MeasurableSpace.comap (orig i) inferInstance)
        (Sum.elim (fun i => MeasurableSpace.comap (copy i) inferInstance)
          (Sum.elim (fun i => MeasurableSpace.comap (copyAlt i) inferInstance)
            (Sum.elim (fun i => MeasurableSpace.comap (mask i) inferInstance)
              (fun _ => MeasurableSpace.comap G inferInstance))))) j] (C j) := by
      by_cases h : j ∈ J
      · simpa only [C, if_pos h] using hA j h
      · simp only [C, if_neg h]
        exact MeasurableSet.univ
    have hInt : (⋂ j ∈ J, A j) = ⋂ j, C j := by
      ext w
      simp only [Set.mem_iInter]
      constructor
      · intro h j
        by_cases hj : j ∈ J
        · simpa only [C, if_pos hj] using h j hj
        · simp [C, hj]
      · intro h j hj
        simpa only [C, if_pos hj] using h j
    have hProd : (∏ j ∈ J, M (A j)) = ∏ j : I, M (C j) := by
      have h (j : I) : M (C j) = if j ∈ J then M (A j) else 1 := by
        by_cases hj : j ∈ J <;> simp [C, hj]
      have hfilter : (Finset.univ.filter fun j => j ∈ J) = J := by
        ext j
        simp
      calc
        (∏ j ∈ J, M (A j)) = ∏ j : I, if j ∈ J then M (A j) else 1 := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilter]
        _ = ∏ j : I, M (C j) := by
          exact Finset.prod_congr rfl (fun j _ => (h j).symm)
    rw [hInt, hProd]
    have h₀ (i : Fin n) : ∃ s, MeasurableSet s ∧ orig i ⁻¹' s = C (Sum.inl i) :=
      MeasurableSpace.measurableSet_comap.mp (hC (Sum.inl i))
    have h₁ (i : Fin n) : ∃ s, MeasurableSet s ∧ copy i ⁻¹' s = C (Sum.inr (Sum.inl i)) :=
      MeasurableSpace.measurableSet_comap.mp (hC (Sum.inr (Sum.inl i)))
    have h₂ (i : Fin n) : ∃ s, MeasurableSet s ∧ copyAlt i ⁻¹' s = C (Sum.inr (Sum.inr (Sum.inl i))) :=
      MeasurableSpace.measurableSet_comap.mp (hC (Sum.inr (Sum.inr (Sum.inl i))))
    have hb (i : Fin n) : ∃ s, MeasurableSet s ∧ mask i ⁻¹' s = C (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) :=
      MeasurableSpace.measurableSet_comap.mp (hC (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))
    have hg' : ∃ s, MeasurableSet s ∧ G ⁻¹' s = C (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) :=
      MeasurableSpace.measurableSet_comap.mp (hC (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))))
    choose s₀ ms₀ es₀ using h₀
    choose s₁ ms₁ es₁ using h₁
    choose s₂ ms₂ es₂ using h₂
    choose sb msb esb using hb
    obtain ⟨sg, msg, esg⟩ := hg'
    let E₀ (i : Fin n) := x i ⁻¹' s₀ i
    let E₁ (i : Fin n) := x i ⁻¹' s₁ i
    let E₂ (i : Fin n) := x i ⁻¹' s₂ i
    let D (i : Fin n) := (fun b => readMask b i) ⁻¹' sb i
    let H := g ⁻¹' sg
    have mE₀ (i : Fin n) : MeasurableSet (E₀ i) := hx i (ms₀ i)
    have mE₁ (i : Fin n) : MeasurableSet (E₁ i) := hx i (ms₁ i)
    have mE₂ (i : Fin n) : MeasurableSet (E₂ i) := hx i (ms₂ i)
    have mD (i : Fin n) : MeasurableSet (D i) := hmRead i (msb i)
    have mH : MeasurableSet H := hg msg
    have hind (s : Fin n → Set (EuclideanSpace ℝ (Fin r))) (hm : ∀ i, MeasurableSet (s i)) :
        P (⋂ i, x i ⁻¹' s i) = ∏ i, P (x i ⁻¹' s i) := by
      simpa using (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hxIndep) Finset.univ
        (sets := s) (fun i _ => hm i)
    have hDb (i : Fin n) : B (D i) = d i (sb i) := by
      rw [← hBMap, Measure.map_apply hmMk (mD i)]
      have hpre : mkMask ⁻¹' D i = (fun a : Fin n → Bool => a i) ⁻¹' sb i := by
        ext a
        simp [D, hread]
      rw [hpre, (@measurePreserving_eval _ (fun _ => Bool) _ _ d hd i).measure_preimage
        (msb i).nullMeasurableSet]
    have hD : B (⋂ i, D i) = ∏ i, B (D i) := by
      conv_lhs => rw [← hBMap, Measure.map_apply hmMk (MeasurableSet.iInter mD)]
      have hpre : mkMask ⁻¹' (⋂ i, D i) = Set.univ.pi sb := by
        ext a
        simp [D, hread, Set.mem_pi]
      rw [hpre, @Measure.pi_pi _ _ _ _ d hdSigma]
      exact Finset.prod_congr rfl (fun i _ => (hDb i).symm)
    have hrect : (⋂ j, C j) =
        (((⋂ i, E₀ i) ×ˢ H) ×ˢ ((⋂ i, E₁ i) ×ˢ (⋂ i, E₂ i))) ×ˢ (⋂ i, D i) := by
      rw [Set.iInter_sum, Set.iInter_sum, Set.iInter_sum, Set.iInter_sum]
      ext w
      simp only [Set.mem_inter_iff, Set.mem_iInter, ← es₀, ← es₁, ← es₂, ← esb]
      have hunit : (∀ u : Unit, w ∈ C (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))) ↔ w.1.1.2 ∈ H := by
        constructor
        · intro hh
          have he := hh ()
          rw [← esg] at he
          exact he
        · rintro hh ⟨⟩
          rw [← esg]
          exact hh
      rw [hunit]
      change ((∀ i, w.1.1.1 ∈ E₀ i) ∧ (∀ i, w.1.2.1 ∈ E₁ i) ∧
        (∀ i, w.1.2.2 ∈ E₂ i) ∧ (∀ i, w.2 ∈ D i) ∧ w.1.1.2 ∈ H) ↔
        ((w.1.1.1 ∈ (⋂ i, E₀ i) ∧ w.1.1.2 ∈ H) ∧
          (w.1.2.1 ∈ (⋂ i, E₁ i) ∧ w.1.2.2 ∈ (⋂ i, E₂ i))) ∧ w.2 ∈ (⋂ i, D i)
      simp only [Set.mem_iInter]
      tauto
    have proj₀ : MeasurePreserving (fun w : W => w.1.1.1) M P :=
      measurePreserving_fst.comp (hf₁.comp hf)
    have proj₁ : MeasurePreserving (fun w : W => w.1.2.1) M P :=
      measurePreserving_fst.comp (hf₂.comp hf)
    have proj₂ : MeasurePreserving (fun w : W => w.1.2.2) M P :=
      measurePreserving_snd.comp (hf₂.comp hf)
    have projg : MeasurePreserving (fun w : W => w.1.1.2) M Q :=
      measurePreserving_snd.comp (hf₁.comp hf)
    have he₀ (i : Fin n) : M (C (Sum.inl i)) = P (E₀ i) := by
      rw [← es₀]
      exact proj₀.measure_preimage (mE₀ i).nullMeasurableSet
    have he₁ (i : Fin n) : M (C (Sum.inr (Sum.inl i))) = P (E₁ i) := by
      rw [← es₁]
      exact proj₁.measure_preimage (mE₁ i).nullMeasurableSet
    have he₂ (i : Fin n) : M (C (Sum.inr (Sum.inr (Sum.inl i)))) = P (E₂ i) := by
      rw [← es₂]
      exact proj₂.measure_preimage (mE₂ i).nullMeasurableSet
    have heb (i : Fin n) : M (C (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) = B (D i) := by
      rw [← esb]
      exact hs.measure_preimage (mD i).nullMeasurableSet
    have heg : M (C (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) ) = Q H := by
      rw [← esg]
      exact projg.measure_preimage mH.nullMeasurableSet
    have h₀prod : P (⋂ i, E₀ i) = ∏ i, P (E₀ i) := hind s₀ ms₀
    have h₁prod : P (⋂ i, E₁ i) = ∏ i, P (E₁ i) := hind s₁ ms₁
    have h₂prod : P (⋂ i, E₂ i) = ∏ i, P (E₂ i) := hind s₂ ms₂
    rw [hrect]
    change ((((P.prod Q).prod (P.prod P)).prod B)
      ((((⋂ i, E₀ i) ×ˢ H) ×ˢ ((⋂ i, E₁ i) ×ˢ (⋂ i, E₂ i))) ×ˢ (⋂ i, D i))) = _
    simp only [Measure.prod_prod, h₀prod, h₁prod, h₂prod, hD]
    change _ = ∏ j : Fin n ⊕ (Fin n ⊕ (Fin n ⊕ (Fin n ⊕ Unit))), M (C j)
    rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    change _ = (∏ i, M (C (Sum.inl i))) *
      ((∏ i, M (C (Sum.inr (Sum.inl i)))) *
        ((∏ i, M (C (Sum.inr (Sum.inr (Sum.inl i))))) *
          ((∏ i, M (C (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) *
            M (C (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))))
    simp only [he₀, he₁, he₂, heb, heg]
    ac_rfl
  · intro i
    dsimp
    have hc : Measurable (Prod.map (x i) (x i)) :=
      ((hx i).comp measurable_fst).prodMk ((hx i).comp measurable_snd)
    have hmap : MeasurePreserving (Prod.map (x i) (x i)) (P.prod P)
        ((Measure.map (x i) P).prod (Measure.map (x i) P)) :=
      ⟨hc, (Measure.map_prod_map P P (hx i) (hx i)).symm⟩
    have hmid : MeasurePreserving (Prod.map id (Prod.map (x i) (x i)))
        ((P.prod Q).prod (P.prod P))
        ((P.prod Q).prod ((Measure.map (x i) P).prod (Measure.map (x i) P))) := by
      refine ⟨measurable_fst.prodMk (hc.comp measurable_snd), ?_⟩
      rw [← Measure.map_prod_map (P.prod Q) (P.prod P) measurable_id hc, hmap.map_eq]
      simp
    have hout : MeasurePreserving (Prod.map id (Prod.map id (Prod.map (x i) (x i))))
        (B.prod ((P.prod Q).prod (P.prod P)))
        (B.prod ((P.prod Q).prod ((Measure.map (x i) P).prod (Measure.map (x i) P)))) := by
      refine ⟨measurable_fst.prodMk (hmid.measurable.comp measurable_snd), ?_⟩
      rw [← Measure.map_prod_map B _ measurable_id hmid.measurable, hmid.map_eq]
      simp
    exact hout.comp Measure.measurePreserving_swap
  /- @proof-region region.target-node.session.8f4c36ad99635d29 end -/

end Statlib.Imported

