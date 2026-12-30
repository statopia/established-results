import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base

namespace PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem brownian_finite_block_increments_a389bf8b : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : ProbabilityMeasure Omega)
    (B : ℝ≥0 → Omega → ℝ)
    (hB : T21StandardBrownian (P : Measure Omega) B)
    (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : StrictMono t)
    (J : Fin n → Type*) (hJ : ∀ k : Fin n, Finite (J k))
    (u : (k : Fin n) → J k → ℝ≥0)
    (hu : ∀ (k : Fin n) (j : J k), u k j ∈ Set.Icc (t k.castSucc) (t k.succ)),
    iIndepFun
      ((fun (k : Fin n) (w : Omega) (j : J k) => B (u k j) w - B (t k.castSucc) w) :
        (k : Fin n) → Omega → (J k → ℝ))
      (P : Measure Omega) := by
  /- @proof-region region.target-node.session.b6a461989cb1c6ef begin -/
  intro Omega _ P B hB n t ht J hJ u hu
  classical
  letI (k : Fin n) : Fintype (J k) := @Fintype.ofFinite (J k) (hJ k)
  let S : Finset ℝ≥0 := Finset.univ.image t ∪
    (Finset.univ : Finset (Sigma J)).image (fun x => u x.1 x.2)
  have htS (i : Fin (n + 1)) : t i ∈ S := by
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem t (Finset.mem_univ i))
  have huS (k : Fin n) (j : J k) : u k j ∈ S := by
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x : Sigma J => u x.1 x.2)
      (Finset.mem_univ ⟨k, j⟩))
  let m := S.card - 1
  have hm : S.card = m + 1 := by
    have hp := Finset.card_pos.mpr (show S.Nonempty from ⟨t 0, htS 0⟩)
    dsimp [m]
    omega
  let g := S.orderEmbOfFin hm
  have hg (x : ℝ≥0) (hx : x ∈ S) : ∃ i, g i = x := by
    change x ∈ Set.range g
    rw [Finset.range_orderEmbOfFin S hm]
    exact hx
  let a (i : Fin (n + 1)) := Classical.choose (hg (t i) (htS i))
  let c (k : Fin n) (j : J k) := Classical.choose (hg (u k j) (huS k j))
  have ha (i : Fin (n + 1)) : g (a i) = t i := Classical.choose_spec (hg _ (htS i))
  have hc (k : Fin n) (j : J k) : g (c k j) = u k j := Classical.choose_spec (hg _ (huS k j))
  have haMono : StrictMono a := by
    intro i j hij
    by_contra! h
    have hh := g.monotone h
    rw [ha, ha] at hh
    exact (not_le_of_gt (ht hij)) hh
  have hac (k : Fin n) (j : J k) : a k.castSucc ≤ c k j ∧ c k j ≤ a k.succ := by
    constructor
    · by_contra! h
      have hh := g.strictMono h
      rw [hc, ha] at hh
      exact (not_lt_of_ge (hu k j).1) hh
    · by_contra! h
      have hh := g.strictMono h
      rw [ha, hc] at hh
      exact (not_lt_of_ge (hu k j).2) hh
  let D (r : Fin m) (w : Omega) := B (g r.succ) w - B (g r.castSucc) w
  have hD : iIndepFun D (P : Measure Omega) := hB.independent_increments m g g.strictMono
  have hDm (r : Fin m) : Measurable (D r) :=
    (hB.measurable_eval _).sub (hB.measurable_eval _)
  let I (k : Fin n) := {r : Fin m // (a k.castSucc).val ≤ r.val ∧ r.val < (a k.succ).val}
  let e (x : Sigma I) : Fin m := x.2.1
  have he : Function.Injective e := by
    rintro ⟨k, r⟩ ⟨l, s⟩ hrs
    have hr := r.property
    have hs := s.property
    have hrs' : r.val.val = s.val.val := congrArg Fin.val hrs
    by_cases hkl : k = l
    · subst l
      have h : r = s := Subtype.ext hrs
      rw [h]
    · exfalso
      rcases lt_or_gt_of_ne hkl with h | h
      · have hh : k.succ ≤ l.castSucc := by
          change k.val + 1 ≤ l.val
          change k.val < l.val at h
          omega
        have hh' : (a k.succ).val ≤ (a l.castSucc).val := haMono.monotone hh
        omega
      · have hh : l.succ ≤ k.castSucc := by
          change l.val + 1 ≤ k.val
          change l.val < k.val at h
          omega
        have hh' : (a l.succ).val ≤ (a k.castSucc).val := haMono.monotone hh
        omega
  let F (k : Fin n) (x : I k → ℝ) (j : J k) :=
    ∑ r ∈ (Finset.univ : Finset (I k)).filter (fun r => r.val.val < (c k j).val), x r
  have hFX (k : Fin n) (w : Omega) (j : J k) :
      F k (fun r => D r.val w) j = B (u k j) w - B (t k.castSucc) w := by
    let f (v : ℕ) := if hv : v < m + 1 then B (g ⟨v, hv⟩) w else 0
    have hlo : (a k.castSucc).val ≤ (c k j).val := (hac k j).1
    have hhi : (c k j).val ≤ (a k.succ).val := (hac k j).2
    have hcm : (c k j).val < m + 1 := (c k j).isLt
    have ham : (a k.castSucc).val < m + 1 := (a k.castSucc).isLt
    calc
      _ = ∑ v ∈ Finset.Ico (a k.castSucc).val (c k j).val, (f (v + 1) - f v) := by
        dsimp only [F]
        refine Finset.sum_bij (fun r _ => r.val.val) ?_ ?_ ?_ ?_
        · intro r hr
          exact Finset.mem_Ico.mpr ⟨r.property.1, (Finset.mem_filter.mp hr).2⟩
        · intro r _ s _ h
          exact Subtype.ext (Fin.ext h)
        · intro v hv
          obtain ⟨hv₁, hv₂⟩ := Finset.mem_Ico.mp hv
          have hsm : (a k.succ).val < m + 1 := (a k.succ).isLt
          have hvm : v < m := by omega
          let r : I k := ⟨⟨v, hvm⟩, hv₁, lt_of_lt_of_le hv₂ hhi⟩
          exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩, rfl⟩
        · intro r hr
          have hrm : r.val.val < m := r.val.isLt
          have h₁ : r.val.val + 1 < m + 1 := by omega
          have h₂ : r.val.val < m + 1 := by omega
          simp only [f, dif_pos h₁, dif_pos h₂]
          rfl
      _ = f (c k j).val - f (a k.castSucc).val := Finset.sum_Ico_sub f hlo
      _ = _ := by
        simp only [f, dif_pos hcm, dif_pos ham]
        rw [show (⟨(c k j).val, hcm⟩ : Fin (m + 1)) = c k j from Fin.ext rfl,
            show (⟨(a k.castSucc).val, ham⟩ : Fin (m + 1)) = a k.castSucc from Fin.ext rfl,
            hc, ha]
  let G (k : Fin n) (w : Omega) (r : I k) := D r.val w
  have hGm (k : Fin n) : Measurable (G k) :=
    measurable_pi_lambda _ (fun r => hDm r.val)
  let Y (w : Omega) (s : Sigma I) := D (e s) w
  have hYm : Measurable Y := measurable_pi_lambda _ (fun s => hDm (e s))
  let ν (k : Fin n) (r : I k) := Measure.map (D r.val) (P : Measure Omega)
  letI (k : Fin n) (r : I k) : IsProbabilityMeasure (ν k r) :=
    Measure.isProbabilityMeasure_map (hDm r.val).aemeasurable
  have hYlaw : Measure.map Y (P : Measure Omega) =
      Measure.pi (fun s : Sigma I => ν s.1 s.2) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun s : Sigma I => (hDm (e s)).aemeasurable)).mp
      (iIndepFun.precomp he hD)
  have hGlaw (k : Fin n) : Measure.map (G k) (P : Measure Omega) = Measure.pi (ν k) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun r : I k => (hDm r.val).aemeasurable)).mp
      (iIndepFun.precomp (fun _ _ h => Subtype.ext h) hD)
  let C := MeasurableEquiv.piCurry (fun (k : Fin n) (_ : I k) => ℝ)
  have hC : Measure.map C (Measure.pi (fun s : Sigma I => ν s.1 s.2)) =
      Measure.pi (fun k => Measure.pi (ν k)) := by
    simpa only [Measure.infinitePi_eq_pi] using Measure.infinitePi_map_piCurry ν
  have hG : iIndepFun G (P : Measure Omega) := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hGm k).aemeasurable)).mpr
    simp only [hGlaw]
    change Measure.map (C ∘ Y) (P : Measure Omega) = _
    rw [← Measure.map_map C.measurable hYm, hYlaw, hC]
  have hFm (k : Fin n) : Measurable (F k) := by
    apply measurable_pi_lambda
    intro j
    exact Finset.measurable_sum _ (fun r _ => measurable_pi_apply r)
  have hXF : (fun (k : Fin n) (w : Omega) (j : J k) =>
      B (u k j) w - B (t k.castSucc) w) = (fun k => F k ∘ G k) := by
    funext k w j
    exact (hFX k w j).symm
  rw [hXF]
  exact hG.comp F hFm
  /- @proof-region region.target-node.session.b6a461989cb1c6ef end -/

end Statlib.Imported

