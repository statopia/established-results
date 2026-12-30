import Lean
import ProverJobs.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Vocabulary
import ProverJobs.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Base

namespace PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4

open MeasureTheory ProbabilityTheory
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_dc9d6285b4f9460abe55e5ced7d0b4b4.Statlib.Imported

open MeasureTheory ProbabilityTheory
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem adjacent_reconstruction_coupling_f978b5e3 : ∀ {X : Type*} [MeasurableSpace X] [StandardBorelSpace X] {n : ℕ}
    (P0 : ProbabilityMeasure X) (part : PositivePartition (P0 : Measure X))
    (hcell : ∀ j : Fin part.size, IsProbabilityMeasure (referenceCellLaw part j))
    (a b : Fin n → Fin part.size) (hab : Adjacent a b),
    ∃ gamma : Measure ((Fin n → X) × (Fin n → X)),
      IsProbabilityMeasure gamma ∧
      Measure.map Prod.fst gamma = reconstructionKernel part n a ∧
      Measure.map Prod.snd gamma = reconstructionKernel part n b ∧
      (∀ᵐ xy ∂gamma, Adjacent xy.1 xy.2) := by
  /- @proof-region region.target-node.session.33637c4cff5e5540 begin -/
  classical
  intro X _ _ n P0 part hcell a b hab
  letI (j : Fin part.size) : IsProbabilityMeasure (referenceCellLaw part j) := hcell j
  let qa : Fin n → Measure X := fun i => referenceCellLaw part (a i)
  let qb : Fin n → Measure X := fun i => referenceCellLaw part (b i)
  letI (i : Fin n) : IsProbabilityMeasure (qa i) := hcell (a i)
  letI (i : Fin n) : IsProbabilityMeasure (qb i) := hcell (b i)
  let μ := (Measure.pi qa).prod (Measure.pi qb)
  let w : ((Fin n → X) × (Fin n → X)) → (Fin n → X) :=
    fun uv i => if a i = b i then uv.1 i else uv.2 i
  let f : ((Fin n → X) × (Fin n → X)) → ((Fin n → X) × (Fin n → X)) :=
    fun uv => (uv.1, w uv)
  have hw : Measurable w := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : a i = b i
    · simpa [w, hi] using (measurable_pi_apply i).comp
        (measurable_fst : Measurable (Prod.fst : ((Fin n → X) × (Fin n → X)) → _))
    · simpa [w, hi] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : ((Fin n → X) × (Fin n → X)) → _))
  have hf : Measurable f := measurable_fst.prodMk hw
  have hpoint (uv : (Fin n → X) × (Fin n → X)) : Adjacent uv.1 (w uv) := by
    intro i j hi hj
    apply hab i j
    · intro hij
      exact hi (by simp [w, hij])
    · intro hjj
      exact hj (by simp [w, hjj])
  refine ⟨Measure.map f μ, Measure.isProbabilityMeasure_map hf.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hf]
    change Measure.map Prod.fst ((Measure.pi qa).prod (Measure.pi qb)) = Measure.pi qa
    rw [Measure.map_fst_prod]
    simp
  · rw [Measure.map_map measurable_snd hf]
    change Measure.map w μ = Measure.pi qb
    symm
    apply Measure.pi_eq
    intro s hs
    let sa : Fin n → Set X := fun i => if a i = b i then s i else Set.univ
    let sb : Fin n → Set X := fun i => if a i = b i then Set.univ else s i
    have hpre : w ⁻¹' (Set.univ.pi s) = (Set.univ.pi sa) ×ˢ (Set.univ.pi sb) := by
      ext uv
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h
        constructor
        · intro i
          by_cases hi : a i = b i
          · simpa [w, sa, hi] using h i
          · simp [sa, hi]
        · intro i
          by_cases hi : a i = b i
          · simp [sb, hi]
          · simpa [w, sb, hi] using h i
      · rintro ⟨ha, hb⟩ i
        by_cases hi : a i = b i
        · simpa [w, sa, hi] using ha i
        · simpa [w, sb, hi] using hb i
    rw [Measure.map_apply hw (MeasurableSet.pi (by exact Set.to_countable _) (fun i _ => hs i)), hpre]
    change ((Measure.pi qa).prod (Measure.pi qb)) ((Set.univ.pi sa) ×ˢ (Set.univ.pi sb)) = _
    rw [Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : a i = b i
    · have he : qa i = qb i := by simp [qa, qb, hi]
      simp [sa, sb, hi, he]
    · simp [sa, sb, hi]
  · haveI : MeasurableEq X := by
      obtain ⟨t, ht, hp⟩ := StandardBorelSpace.polish (α := X)
      letI : TopologicalSpace X := t
      letI : BorelSpace X := ht
      letI : PolishSpace X := hp
      infer_instance
    let E (i : Fin n) : Set ((Fin n → X) × (Fin n → X)) := {xy | xy.1 i = xy.2 i}
    have hE (i : Fin n) : MeasurableSet (E i) :=
      measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply i).comp measurable_snd)
    let S (i j : Fin n) : Set ((Fin n → X) × (Fin n → X)) :=
      if i = j then Set.univ else E i ∪ E j
    have hS (i j : Fin n) : MeasurableSet (S i j) := by
      by_cases hij : i = j
      · simp [S, hij]
      · simpa [S, hij] using (hE i).union (hE j)
    have hm : MeasurableSet {xy : (Fin n → X) × (Fin n → X) | Adjacent xy.1 xy.2} := by
      have he : {xy : (Fin n → X) × (Fin n → X) | Adjacent xy.1 xy.2} =
          ⋂ i, ⋂ j, S i j := by
        ext xy
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        constructor
        · intro h i j
          by_cases hij : i = j
          · simp [S, hij]
          · have h' : xy.1 i = xy.2 i ∨ xy.1 j = xy.2 j := by
              by_cases hi : xy.1 i = xy.2 i
              · exact Or.inl hi
              · exact Or.inr (by by_contra hj; exact hij (h i j hi hj))
            simpa [S, hij, E] using h'
        · intro h i j hi hj
          by_contra hij
          have h' : xy.1 i = xy.2 i ∨ xy.1 j = xy.2 j := by
            simpa [S, hij, E] using h i j
          exact h'.elim hi hj
      rw [he]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (hS i))
    exact (ae_map_iff hf.aemeasurable hm).2 (ae_of_all μ hpoint)
  /- @proof-region region.target-node.session.33637c4cff5e5540 end -/

end Statlib.Imported

