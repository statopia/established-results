import Lean
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Vocabulary
import ProverJobs.job_paper_8134fe64ce9945b48037b4910070d116.Base

namespace PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
open _root_.PaperProofTasks.job_paper_8134fe64ce9945b48037b4910070d116.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_37b44542_f9ca_474d_9e69_46bf1ff752ba.Statlib.Imported
noncomputable section

set_option autoImplicit false in
theorem conditional_score_moments_50c17259 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Set Ω) (hA : MeasurableSet A) (hmass : 0 < P.real A)
    {n : ℕ} {T U : Type*} [Finite T] [Fintype U]
    (J : Finset (Fin n)) (R : Fin n → Ω → T) (B : T → ℝ)
    (e : U → T) (he : Function.Injective e)
    (hatom : ∀ (i : Fin n) (t : T), MeasurableSet {ω : Ω | R i ω = t})
    (hfactor :
      let a : ℝ := P.real A
      let Q : Measure Ω := P.restrict A
      let c : Fin n → T → ℝ := fun i t => Q.real {ω : Ω | R i ω = t} / a
      ∀ t : Fin n → T,
        Q.real {ω : Ω | ∀ k : Fin n, R k ω = t k} / a =
          ∏ k : Fin n, c k (t k))
    (himage : ∀ (i : Fin n), i ∈ J → ∀ (ω : Ω), ω ∈ A → R i ω ∈ Set.range e),
    let a : ℝ := P.real A
    let Q : Measure Ω := P.restrict A
    let c : Fin n → T → ℝ := fun i t => Q.real {ω : Ω | R i ω = t} / a
    let X : Fin n → Ω → ℝ := fun i ω => B (R i ω)
    let p : Fin n → U → ℝ := fun i y => c i (e y)
    let b : U → ℝ := fun y => B (e y)
    let mu : Fin n → ℝ := fun i => ateWeightedMean (p i) b
    (∀ (i : Fin n), i ∈ J → ∀ (f : ℝ → ℝ),
      Integrable (fun ω : Ω => f (X i ω)) Q ∧
        (∫ ω, f (X i ω) ∂Q) = a * (∑ y : U, p i y * f (b y))) ∧
    (∀ (i j : Fin n), i ∈ J → j ∈ J → i ≠ j →
      Integrable (fun ω : Ω => X i ω * X j ω) Q ∧
        (∫ ω, X i ω * X j ω ∂Q) = a * mu i * mu j) := by
  /- @proof-region region.target-node.session.2e5ae6aac5bf5fb5 begin -/
  classical
  intro Ω _ P _ A hA hmass n T U _ _ J R B e he hatom hfactor himage
  dsimp only at hfactor ⊢
  let a := P.real A
  let Q := P.restrict A
  let c (i : Fin n) (t : T) := Q.real {ω : Ω | R i ω = t} / a
  let r (ω : Ω) : Fin n → T := fun i => R i ω
  letI : Fintype T := Fintype.ofFinite T
  have hfinite (V : Type _) [Fintype V] (S : Ω → V)
      (hS : ∀ v, MeasurableSet {ω | S ω = v}) (g : V → ℝ) :
      Integrable (fun ω => g (S ω)) Q ∧
        (∫ ω, g (S ω) ∂Q) = ∑ v : V, Q.real {ω | S ω = v} * g v := by
    let F (v : V) : Ω → ℝ := {ω | S ω = v}.indicator (fun _ => g v)
    have hF (v : V) : Integrable (F v) Q := (integrable_const (g v)).indicator (hS v)
    have hdecomp : (fun ω => g (S ω)) = fun ω => ∑ v : V, F v ω := by
      funext ω
      symm
      calc
        (∑ v : V, F v ω) = F (S ω) ω := by
          apply Finset.sum_eq_single (S ω)
          · intro v _ hv
            have hn : ω ∉ {ω | S ω = v} := fun h => hv h.symm
            simp [F, hn]
          · simp
        _ = g (S ω) := by simp [F]
    rw [hdecomp]
    refine ⟨integrable_finset_sum _ (fun v _ => hF v), ?_⟩
    rw [integral_finset_sum _ (fun v _ => hF v)]
    apply Finset.sum_congr rfl
    intro v _
    rw [show F v = {ω | S ω = v}.indicator (fun _ => g v) from rfl,
      integral_indicator (hS v), setIntegral_const]
    rfl
  have hmass_atom (i : Fin n) (t : T) : Q.real {ω | R i ω = t} = a * c i t := by
    change Q.real {ω | R i ω = t} = a * (Q.real {ω | R i ω = t} / a)
    rw [mul_comm a, div_mul_cancel₀ _ (ne_of_gt hmass)]
  have hsum (i : Fin n) : ∑ t : T, c i t = 1 := by
    have h := (hfinite T (R i) (hatom i) (fun _ => 1)).2
    have hQa : Q.real Set.univ = a := by
      simp [Q, a, measureReal_restrict_apply MeasurableSet.univ]
    simp only [mul_one] at h
    rw [integral_const, hQa, smul_eq_mul, mul_one] at h
    simp_rw [hmass_atom i] at h
    rw [← Finset.mul_sum] at h
    exact (mul_left_cancel₀ (ne_of_gt hmass)) (h.symm.trans (mul_one a).symm)
  have hout (i : Fin n) (hi : i ∈ J) (t : T) (ht : t ∉ Set.range e) : c i t = 0 := by
    have hd : {ω | R i ω = t} ∩ A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω hω
      have hh : R i ω = t := hω.1
      exact ht (hh ▸ himage i hi ω hω.2)
    simp [c, Q, measureReal_restrict_apply (hatom i t), hd]
  have hreindex (i : Fin n) (hi : i ∈ J) (g : T → ℝ) :
      (∑ t : T, c i t * g t) = ∑ y : U, c i (e y) * g (e y) := by
    calc
      (∑ t : T, c i t * g t) = ∑ t ∈ Finset.univ.image e, c i t * g t := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro t _ ht
        have ht' : t ∉ Set.range e := by
          rintro ⟨y, rfl⟩
          exact ht (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
        rw [hout i hi t ht', zero_mul]
      _ = _ := Finset.sum_image he.injOn
  constructor
  · intro i hi f
    have h := hfinite T (R i) (hatom i) (fun t => f (B t))
    refine ⟨h.1, ?_⟩
    change (∫ ω, f (B (R i ω)) ∂Q) = a * ∑ y : U, c i (e y) * f (B (e y))
    rw [h.2, ← hreindex i hi (fun t => f (B t)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [hmass_atom, mul_assoc]
  · intro i j hi hj hij
    have hr (t : Fin n → T) : MeasurableSet {ω | r ω = t} := by
      rw [show {ω | r ω = t} = ⋂ k : Fin n, {ω | R k ω = t k} by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
        exact ⟨fun h k => congrFun h k, fun h => funext h⟩]
      exact MeasurableSet.iInter (fun k => hatom k (t k))
    have h := hfinite (Fin n → T) r hr (fun t => B (t i) * B (t j))
    refine ⟨h.1, ?_⟩
    change (∫ ω, B (R i ω) * B (R j ω) ∂Q) =
      a * ateWeightedMean (fun y => c i (e y)) (fun y => B (e y)) *
        ateWeightedMean (fun y => c j (e y)) (fun y => B (e y))
    rw [show (fun ω => B (R i ω) * B (R j ω)) = (fun ω => B (r ω i) * B (r ω j)) from rfl, h.2]
    have hfull (t : Fin n → T) : Q.real {ω | r ω = t} = a * ∏ k : Fin n, c k (t k) := by
      have ht := hfactor t
      change Q.real {ω | ∀ k, R k ω = t k} / a = ∏ k : Fin n, c k (t k) at ht
      rw [show {ω | r ω = t} = {ω | ∀ k, R k ω = t k} by
        ext ω
        exact ⟨fun h k => congrFun h k, fun h => funext h⟩]
      exact ((div_eq_iff (ne_of_gt hmass)).mp ht).trans (mul_comm _ _)
    let d (s k : Fin n) (t : T) : ℝ := if k = s then B t else 1
    let w (k : Fin n) (t : T) : ℝ := c k t * (d i k t * d j k t)
    have hprod_d (s : Fin n) (t : Fin n → T) : (∏ k : Fin n, d s k (t k)) = B (t s) := by
      simp [d, Finset.prod_ite_eq']
    have hprod_w (t : Fin n → T) :
        (∏ k : Fin n, w k (t k)) = (∏ k : Fin n, c k (t k)) * (B (t i) * B (t j)) := by
      simp only [w, Finset.prod_mul_distrib, hprod_d]
    calc
      (∑ t : Fin n → T, Q.real {ω | r ω = t} * (B (t i) * B (t j)))
          = a * ∑ t : Fin n → T, ∏ k : Fin n, w k (t k) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            rw [hfull, hprod_w, mul_assoc]
      _ = a * ∏ k : Fin n, ∑ t : T, w k t := by
        rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
      _ = _ := by
        let m (k : Fin n) := ateWeightedMean (fun y => c k (e y)) (fun y => B (e y))
        have hm (k : Fin n) (hk : k ∈ J) : (∑ t : T, c k t * B t) = m k := by
          rw [hreindex k hk B]
          unfold m ateWeightedMean
          apply Finset.sum_congr rfl
          intro y _
          exact mul_comm _ _
        have hs (k : Fin n) : (∑ t : T, w k t) =
            (if k = i then m k else 1) * (if k = j then m k else 1) := by
          by_cases hki : k = i
          · subst k
            simpa [w, d, hij] using hm i hi
          · by_cases hkj : k = j
            · subst k
              simpa [w, d, hki] using hm j hj
            · simpa [w, d, hki, hkj] using hsum k
        simp_rw [hs]
        rw [Finset.prod_mul_distrib]
        simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]
        exact (mul_assoc a (m i) (m j)).symm
  /- @proof-region region.target-node.session.2e5ae6aac5bf5fb5 end -/

end

end Statlib.Imported

