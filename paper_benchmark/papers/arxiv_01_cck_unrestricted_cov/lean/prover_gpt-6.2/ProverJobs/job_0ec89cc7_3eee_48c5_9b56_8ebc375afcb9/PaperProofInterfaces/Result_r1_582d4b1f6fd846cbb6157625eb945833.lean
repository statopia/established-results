import Lean
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Vocabulary
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.ProvedNodes
import ProverJobs.job_paper_33dfce6398b44bebb59676e6705fdbb9.Base

namespace PaperProofTasks.job_paper_33dfce6398b44bebb59676e6705fdbb9

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators

theorem paper_33dfce6398b44bebb59676e6705fdbb9
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (eps : Ω → Fin n → ℝ) (heps : Measurable eps)
    (hLaw : Measure.map eps P =
      uniformOn {x : Fin n → ℝ | ∀ i : Fin n, x i = -1 ∨ x i = 1})
    (B : Fin m → Fin n → ℝ) (sigmaSq b : ℝ) (hSigma : 0 < sigmaSq)
    (hLower : ∀ alpha : Fin m, sigmaSq ≤ ∑ i : Fin n, (B alpha i) ^ 2)
    (hCoord : ∀ (alpha : Fin m) (i : Fin n), |B alpha i| ≤ b)
    (a : Fin m → ℝ) :
    let L : Fin m → (Fin n → ℝ) → ℝ := fun alpha x => ∑ i : Fin n, B alpha i * x i
    let F : (Fin n → ℝ) → ℝ := fun x => ⨆ alpha : Fin m, (L alpha x - a alpha)
    let M : ℝ := ∫ ω, max 0 (⨆ alpha : Fin m, L alpha (eps ω)) ∂P
    (∀ (t h : ℝ), 0 ≤ h →
      P.real {ω : Ω | t ≤ F (eps ω) ∧ F (eps ω) ≤ t + h} ≤
        ((h + 8 * b) / sigmaSq) * M) ∧
    ((∀ alpha : Fin m, (∑ i : Fin n, (B alpha i) ^ 2) ≤ 1) →
      M ≤ Real.sqrt (2 * Real.log ((m : ℝ) + 1)))
:= by
  /- @proof-region region.root.3ffdc093deb9 begin -/
  classical
  intro L F M
  let X := Fin n → Bool
  let s : X → Fin n → ℝ := fun x i => 2 * (if x i then (1 : ℝ) else 0) - 1
  let C : Set (Fin n → ℝ) := {x | ∀ i, x i = -1 ∨ x i = 1}
  let avg : (X → ℝ) → ℝ := fun G => (Fintype.card X : ℝ)⁻¹ * ∑ x : X, G x
  let Z : (Fin n → ℝ) → ℝ := fun y => max 0 (⨆ alpha, L alpha y)
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hs : Function.Injective s := by
    intro x y hxy
    funext i
    have hi : s x i = s y i := congrFun hxy i
    cases hx : x i <;> cases hy : y i <;> first | rfl | norm_num [s, hx, hy] at hi
  have hC : C = Set.range s := by
    ext y
    constructor
    · intro hy
      refine ⟨fun i => if y i = 1 then true else false, ?_⟩
      funext i
      rcases hy i with hi | hi <;> norm_num [s, hi]
    · rintro ⟨x, rfl⟩ i
      cases hx : x i <;> norm_num [s, hx]
  have hLmeas (alpha : Fin m) : Measurable (L alpha) := by
    dsimp [L]
    fun_prop
  have hFmeas : Measurable F :=
    Measurable.iSup fun alpha => (hLmeas alpha).sub measurable_const
  have hZmeas : Measurable Z :=
    measurable_const.max (Measurable.iSup hLmeas)
  have hAvg (G : (Fin n → ℝ) → ℝ) (hG : Measurable G) :
      (∫ ω, G (eps ω) ∂P) = avg (fun x => G (s x)) := by
    rw [← integral_map heps.aemeasurable hG.aestronglyMeasurable, hLaw]
    change (∫ y, G y ∂uniformOn C) = _
    have hcard (u : Finset X) : Measure.count (↑(u.image s) : Set (Fin n → ℝ)) = u.card := by
      rw [Measure.count_apply_finset, Finset.card_image_of_injective u hs]
    have hCcard : Measure.count C = (Fintype.card X : ENNReal) := by
      have hu : C = ↑((Finset.univ : Finset X).image s) := by
        rw [hC, Finset.coe_image]
        simp
      rw [hu, hcard]
      rfl
    have hcount : Measure.count.restrict C = ∑ x : X, Measure.dirac (s x) := by
      ext A hA
      rw [Measure.restrict_apply hA, Measure.finset_sum_apply]
      let u : Finset X := Finset.univ.filter (fun x => s x ∈ A)
      have hu : A ∩ C = ↑(u.image s) := by
        rw [hC]
        ext y
        simp [u, and_comm]
        aesop
      rw [hu, hcard]
      simp only [Measure.dirac_apply, Set.indicator, Pi.one_apply]
      exact (Finset.sum_boole (R := ENNReal) (fun x : X => s x ∈ A) Finset.univ).symm
    unfold uniformOn ProbabilityTheory.cond
    rw [hCcard, hcount, integral_smul_measure, integral_finset_sum_measure]
    · simp [avg, ENNReal.toReal_inv, integral_dirac]
    · intro x _
      exact integrable_dirac (by simp)
  have hM : M = avg (fun x => Z (s x)) := hAvg Z hZmeas
  refine ⟨?_, ?_⟩
  · intro t h hh
    have hEvent : P.real {ω : Ω | t ≤ F (eps ω) ∧ F (eps ω) ≤ t + h} =
        avg (fun x => if t ≤ F (s x) ∧ F (s x) ≤ t + h then 1 else 0) := by
      let E : Set (Fin n → ℝ) := F ⁻¹' Set.Icc t (t + h)
      have hE : MeasurableSet E := hFmeas measurableSet_Icc
      change P.real (eps ⁻¹' E) = _
      rw [← integral_indicator_one (μ := P) (hE.preimage heps)]
      calc
        _ = ∫ ω, E.indicator (1 : (Fin n → ℝ) → ℝ) (eps ω) ∂P := rfl
        _ = avg (fun x => E.indicator (1 : (Fin n → ℝ) → ℝ) (s x)) :=
          hAvg _ (measurable_const.indicator hE)
        _ = _ := by
          congr 1
          funext x
          by_cases hx : t ≤ F (s x) ∧ F (s x) ≤ t + h <;> simp [Set.indicator, E, hx]
    rw [hEvent, hM]
    let p : ℝ := avg (fun x => if t ≤ F (s x) ∧ F (s x) ≤ t + h then 1 else 0)
    let z : ℝ := avg (fun x => Z (s x))
    change p ≤ ((h + 8 * b) / sigmaSq) * z
    have hz : 0 ≤ z := by
      change 0 ≤ (Fintype.card X : ℝ)⁻¹ * ∑ x : X, Z (s x)
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => le_max_left _ _)
    let alpha0 : Fin m := ⟨0, hm⟩
    have hb0 : 0 ≤ b := (abs_nonneg _).trans (hCoord alpha0 ⟨0, hn⟩)
    have hb : 0 < b := by
      by_contra! h
      have hb' : b = 0 := le_antisymm h hb0
      have hB (i : Fin n) : B alpha0 i = 0 := by
        have hi := hCoord alpha0 i
        rw [hb'] at hi
        have he := le_antisymm hi (abs_nonneg (B alpha0 i))
        simpa using he
      have hlo := hLower alpha0
      simp [hB] at hlo
      exact (not_le_of_gt hSigma) hlo
    let v : Fin m → X → ℝ := fun alpha x => L alpha (s x)
    have hpert (rho : ℝ) (hrho : 0 < rho) : sigmaSq * p ≤ (h + 2 * rho + 8 * b) * z := by
      obtain ⟨a', ha', hinj⟩ := perturb_thresholds_7e54783f m hm v a rho hrho
      let F' : X → ℝ := fun x => ⨆ alpha : Fin m, v alpha x - a' alpha
      have hw (x : X) : ∃ alpha : Fin m, ∀ beta : Fin m,
          beta ≠ alpha → v beta x - a' beta < v alpha x - a' alpha := by
        obtain ⟨alpha, hα⟩ := Finite.exists_max (fun beta : Fin m => v beta x - a' beta)
        exact ⟨alpha, fun beta hβ => lt_of_le_of_ne (hα beta) (fun he => hβ (hinj x he))⟩
      have hlo (x : X) : F (s x) ≤ F' x + rho := by
        apply ciSup_le
        intro alpha
        have hα := Finite.le_ciSup (fun beta : Fin m => v beta x - a' beta) alpha
        have hd := (abs_lt.mp (ha' alpha)).2
        change v alpha x - a alpha ≤ _
        change v alpha x - a' alpha ≤ F' x at hα
        linarith
      have hhi (x : X) : F' x ≤ F (s x) + rho := by
        apply ciSup_le
        intro alpha
        have hα := Finite.le_ciSup (fun beta : Fin m => v beta x - a beta) alpha
        have hd := (abs_lt.mp (ha' alpha)).1
        change v alpha x - a alpha ≤ F (s x) at hα
        linarith
      let q : X → ℝ := fun x =>
        if t - rho ≤ F' x ∧ F' x ≤ t - rho + (h + 2 * rho) then 1 else 0
      have hpq : p ≤ avg q := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum
        intro x _
        by_cases hx : t ≤ F (s x) ∧ F (s x) ≤ t + h
        · have hqx : t - rho ≤ F' x ∧ F' x ≤ t - rho + (h + 2 * rho) := by
            constructor <;> linarith [hx.1, hx.2, hlo x, hhi x]
          dsimp only [q]
          rw [if_pos hx, if_pos hqx]
        · simp [hx, q]
          split <;> norm_num
      have hBound : sigmaSq * avg q ≤ (h + 2 * rho + 8 * b) * z :=
        unique_cube_bound_45d9d0a9 n m hn hm B a' sigmaSq b hSigma hb hLower hCoord
          hw (t - rho) (h + 2 * rho) (by linarith)
      exact (mul_le_mul_of_nonneg_left hpq hSigma.le).trans hBound
    have hfinal : sigmaSq * p ≤ (h + 8 * b) * z := by
      apply le_of_forall_pos_le_add
      intro δ hδ
      let rho : ℝ := δ / (2 * (z + 1))
      have hrho : 0 < rho := by dsimp [rho]; positivity
      have heq : rho * (2 * (z + 1)) = δ := by
        dsimp [rho]
        field_simp
      nlinarith [hpert rho hrho]
    rw [div_mul_eq_mul_div, le_div_iff₀ hSigma, mul_comm p]
    exact hfinal
  · intro hNorm
    rw [hM]
    have hMoment := sign_max_moment_12cc8fa6 n m hn hm B hNorm
    change (∑ x : X, Z (s x)) / (Fintype.card X : ℝ) ≤ _ at hMoment
    simpa only [avg, div_eq_mul_inv, mul_comm] using hMoment
  /- @proof-region region.root.3ffdc093deb9 end -/

end Statlib.Imported

