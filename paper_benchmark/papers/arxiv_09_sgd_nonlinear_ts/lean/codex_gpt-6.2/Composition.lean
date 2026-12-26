import Iteration

open scoped ENNReal NNReal
open MeasureTheory

noncomputable section
namespace SGD

universe u v
variable {A : Type u} {E : Type v} [MeasurableSpace A] [MeasurableSpace E]

-- A finite block of iid observations, ordered from earliest to latest.
def DrawBlock (A : Type u) : ℕ → Type u
  | 0 => PUnit.{u+1}
  | n+1 => DrawBlock A n × A

instance drawBlockMeasurable : (n : ℕ) → MeasurableSpace (DrawBlock A n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n+1 =>
    @Prod.instMeasurableSpace (DrawBlock A n) A (drawBlockMeasurable n) inferInstance

def drawLaw (ν : ProbabilityMeasure A) : (n : ℕ) → ProbabilityMeasure (DrawBlock A n)
  | 0 => pointLaw PUnit.unit
  | n+1 =>
    by
      let prev := drawLaw ν n
      haveI : IsProbabilityMeasure (prev : Measure (DrawBlock A n)) := prev.property
      exact ⟨(prev : Measure (DrawBlock A n)).prod (ν : Measure A), Measure.prod.instIsProbabilityMeasure (prev : Measure (DrawBlock A n)) (ν : Measure A)⟩

-- Both the forward composition of X₁,…,Xₙ and the backward composition
-- of X₁₋ₙ,…,X₀ are this map under the same iid product law.
def composedUpdate (F : E × A → E) (x : E) : (n : ℕ) → DrawBlock A n → E
  | 0, _ => x
  | n+1, w => F (composedUpdate F x n w.1,w.2)

theorem measurable_composedUpdate {F : E × A → E} (hF : Measurable F)
    (x : E) : (n : ℕ) → Measurable (composedUpdate F x n)
  | 0 => measurable_const
  | n+1 =>
    hF.comp (((measurable_composedUpdate hF x n).comp measurable_fst).prodMk measurable_snd)

def compositionLaw (ν : ProbabilityMeasure A) (F : E × A → E) (hF : Measurable F)
    (x : E) (n : ℕ) : ProbabilityMeasure E :=
  (drawLaw ν n).map (measurable_composedUpdate hF x n).aemeasurable

-- (53)–(54): identifying finite compositions with the recursively defined
-- iterate laws establishes the distributional equality of both orderings.
theorem compositionLaw_eq_iterateLaw (ν : ProbabilityMeasure A)
    (F : E × A → E) (hF : Measurable F) (x : E) (n : ℕ) :
    compositionLaw ν F hF x n = iterateLaw ν F hF n (pointLaw x) := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (compositionLaw ν F hF x 0 : Measure E) = Measure.dirac x
    unfold compositionLaw
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map (fun _ : DrawBlock A 0 => x) (drawLaw ν 0 : Measure (DrawBlock A 0)) = _
    simp [Measure.map_const]
  | succ n ih =>
    apply Subtype.ext
    change (compositionLaw ν F hF x (n+1) : Measure E) =
      (iterateLaw ν F hF (n+1) (pointLaw x) : Measure E)
    rw [iterateLaw, ← ih]
    change (compositionLaw ν F hF x (n+1) : Measure E) = Measure.map F ((compositionLaw ν F hF x n : Measure E).prod (ν : Measure A))
    unfold compositionLaw
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    change Measure.map (composedUpdate F x (n+1))
      ((drawLaw ν n : Measure (DrawBlock A n)).prod (ν : Measure A)) =
      Measure.map F ((Measure.map (composedUpdate F x n) (drawLaw ν n : Measure (DrawBlock A n))).prod (ν : Measure A))
    have h := Measure.map_prod_map (drawLaw ν n : Measure (DrawBlock A n)) (ν : Measure A)
      (measurable_composedUpdate hF x n) (measurable_id : Measurable (id : A → A))
    rw [Measure.map_id] at h
    rw [h, Measure.map_map hF ((measurable_composedUpdate hF x n).prodMap measurable_id)]
    rfl

end SGD
