import Lean
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Vocabulary
import ProverJobs.job_paper_8667a531399f48ca9eb1f4447c47faff.Base

namespace PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_8667a531399f48ca9eb1f4447c47faff.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
variable {Ω : Type*} [MeasurableSpace Ω]

set_option autoImplicit false in
theorem permutation_transposition_ecaf4975 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (X Y : Fin n → Ω → Fin d → ℝ)
    (hXmeas : ∀ a : Fin n, Measurable (X a))
    (hYmeas : ∀ a : Fin n, Measurable (Y a))
    (hIndep : iIndepFun (fun (a : Fin n) (ω : Ω) => (X a ω, Y a ω)) μ),
    letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let P (r a : Fin n) := { perm : Equiv.Perm (Fin n) // perm r = a }
    let joint (r a : Fin n) : Measure (Ω × P r a) :=
      μ.prod ((Nat.card (P r a) : ℝ≥0∞)⁻¹ • Measure.count)
    let W (r : Fin n) (perm : Equiv.Perm (Fin n)) (ω : Ω) : Fin d → ℝ :=
      (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r), X (perm s) ω) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s), Y (perm s) ω)
    ∀ i j : Fin n, i ≠ j →
      let B (r : Fin n) (perm : P r i) (ω : Ω) : Fin d → ℝ :=
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => s < r ∧ perm.val s ≠ j),
          X (perm.val s) ω) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin n => r < s ∧ perm.val s ≠ j),
          Y (perm.val s) ω)
      let UV (r : Fin n) (perm : P r i) (ω : Ω) : (Fin d → ℝ) × (Fin d → ℝ) :=
        if perm.val.symm j < r then (X i ω, X j ω) else (Y i ω, Y j ω)
      (∀ r : Fin n,
        (∀ (perm : P r i) (ω : Ω), B r perm ω + (UV r perm ω).2 = W r perm.val ω) ∧
        IdentDistrib
          (fun z : Ω × P r i => B r z.2 z.1 + (UV r z.2 z.1).1)
          (fun z : Ω × P r j => W r z.2.val z.1)
          (joint r i) (joint r j) ∧
        (∀ perm : P r i, IndepFun (B r perm) (UV r perm) μ)) ∧
      (∀ phi : (Fin d → ℝ) → ℝ, Measurable phi →
        Integrable (fun ω : Ω => phi (X i ω)) μ →
        Integrable (fun ω : Ω => phi (X j ω)) μ →
        Integrable (fun ω : Ω => phi (Y i ω)) μ →
        Integrable (fun ω : Ω => phi (Y j ω)) μ →
        (1 / (n : ℝ)) * ∑ r : Fin n,
          (∫ z : Ω × P r i, phi (UV r z.2 z.1).1 + phi (UV r z.2 z.1).2 ∂(joint r i))
        = (1 / 2 : ℝ) *
          (∫ ω : Ω, phi (X i ω) + phi (Y i ω) + phi (X j ω) + phi (Y j ω) ∂μ)) := by
  /- @proof-region region.target-node.session.34586facca16a1d8 begin -/
  classical
  intro Ω mΩ μ hμ n d hn hd X Y hXmeas hYmeas hIndep P joint W i j hij B UV
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  letI (r a : Fin n) : MeasurableSpace (P r a) := by
    change MeasurableSpace {p : Equiv.Perm (Fin n) // p r = a}
    infer_instance
  letI (r a : Fin n) : Fintype (P r a) := by
    change Fintype {p : Equiv.Perm (Fin n) // p r = a}
    infer_instance
  letI (r a : Fin n) : MeasurableSingletonClass (P r a) := by
    change MeasurableSingletonClass {p : Equiv.Perm (Fin n) // p r = a}
    infer_instance
  have hsplit (A : Finset (Fin n)) (f : Fin n → Fin d → ℝ) (k : Fin n) :
      (∑ s ∈ A.filter (fun s => s ≠ k), f s) + (if k ∈ A then f k else 0) =
        ∑ s ∈ A, f s := by
    have he : A.filter (fun s => s ≠ k) = A.erase k := by
      ext s
      simp [and_comm]
    rw [he]
    split_ifs with h
    · exact Finset.sum_erase_add _ _ h
    · simp [h]
  let swapFiber (r : Fin n) : P r i ≃ P r j :=
    { toFun := fun p => ⟨p.val.trans (Equiv.swap i j), by
        change Equiv.swap i j (p.val r) = j
        rw [p.property, Equiv.swap_apply_left]⟩
      invFun := fun p => ⟨p.val.trans (Equiv.swap i j), by
        change Equiv.swap i j (p.val r) = i
        rw [p.property, Equiv.swap_apply_right]⟩
      left_inv := by
        intro p
        apply Subtype.ext
        apply Equiv.ext
        intro s
        change Equiv.swap i j (Equiv.swap i j (p.val s)) = p.val s
        simp
      right_inv := by
        intro p
        apply Subtype.ext
        apply Equiv.ext
        intro s
        change Equiv.swap i j (Equiv.swap i j (p.val s)) = p.val s
        simp }
  have hpoint (r : Fin n) (p : P r i) (ω : Ω) :
      B r p ω + (UV r p ω).2 = W r p.val ω ∧
      B r p ω + (UV r p ω).1 = W r (swapFiber r p).val ω := by
    let k := p.val.symm j
    have hk : p.val k = j := p.val.apply_symm_apply j
    have hkr : k ≠ r := by
      intro e
      rw [e, p.property] at hk
      exact hij hk
    have hj (s : Fin n) : p.val s ≠ j ↔ s ≠ k := by
      rw [← hk]
      exact not_congr p.val.injective.eq_iff
    have hswap (s : Fin n) (hs : s ≠ r) :
        (swapFiber r p).val s = if s = k then i else p.val s := by
      change Equiv.swap i j (p.val s) = _
      by_cases h : s = k
      · simp [h, hk, Equiv.swap_apply_right]
      · rw [if_neg h, Equiv.swap_apply_of_ne_of_ne _ ((hj s).2 h)]
        intro e
        exact hs (p.val.injective (e.trans p.property.symm))
    let L := Finset.univ.filter (fun s : Fin n => s < r)
    let R := Finset.univ.filter (fun s : Fin n => r < s)
    have hB : B r p ω = (∑ s ∈ L.filter (fun s => s ≠ k), X (p.val s) ω) +
        (∑ s ∈ R.filter (fun s => s ≠ k), Y (p.val s) ω) := by
      simp [B, L, R, Finset.filter_filter, hj]
    have hL : k ∈ L ↔ k < r := by simp [L]
    have hR : k ∈ R ↔ r < k := by simp [R]
    have haux (Z : Fin n → Ω → Fin d → ℝ) (A : Finset (Fin n))
        (hA : ∀ s ∈ A, s ≠ r) :
        (∑ s ∈ A.filter (fun s => s ≠ k), Z (p.val s) ω) +
          (if k ∈ A then Z i ω else 0) = ∑ s ∈ A, Z ((swapFiber r p).val s) ω := by
      have he : (∑ s ∈ A, Z ((swapFiber r p).val s) ω) =
          ∑ s ∈ A, Z (if s = k then i else p.val s) ω := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [hswap s (hA s hs)]
      rw [he, ← hsplit A (fun s => Z (if s = k then i else p.val s) ω) k]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        rw [if_neg (Finset.mem_filter.mp hs).2]
      · simp
    have hXL := hsplit L (fun s => X (p.val s) ω) k
    have hYR := hsplit R (fun s => Y (p.val s) ω) k
    have hXL' := haux X L (fun s hs => ne_of_lt (Finset.mem_filter.mp hs).2)
    have hYR' := haux Y R (fun s hs => ne_of_gt (Finset.mem_filter.mp hs).2)
    change (_ = (∑ s ∈ L, X (p.val s) ω) + ∑ s ∈ R, Y (p.val s) ω) ∧
      (_ = (∑ s ∈ L, X ((swapFiber r p).val s) ω) + ∑ s ∈ R, Y ((swapFiber r p).val s) ω)
    rw [hB, ← hXL, ← hYR, ← hXL', ← hYR']
    by_cases h : k < r
    · simp [UV, ← show k = p.val.symm j from rfl, hL, hR, h, not_lt_of_gt h, hk]
      constructor <;> abel
    · have h' : r < k := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hkr)
      simp [UV, ← show k = p.val.symm j from rfl, hL, hR, h, h', hk, add_assoc]
  constructor
  · intro r
    refine ⟨fun p ω => (hpoint r p ω).1, ?_, ?_⟩
    · let e := swapFiber r
      have he : Measurable (e : P r i → P r j) := Measurable.of_discrete
      have hc : Measure.map e (Measure.count : Measure (P r i)) = Measure.count := by
        apply Measure.ext_of_singleton
        intro a
        rw [Measure.map_apply he (MeasurableSet.singleton a)]
        have hs : e ⁻¹' ({a} : Set (P r j)) = {e.symm a} := by
          ext x
          change e x ∈ ({a} : Set (P r j)) ↔ x ∈ ({e.symm a} : Set (P r i))
          simp only [Set.mem_singleton_iff]
          constructor
          · intro hx
            exact e.injective (hx.trans (e.apply_symm_apply a).symm)
          · rintro rfl
            exact e.apply_symm_apply a
        rw [hs, Measure.count_apply (MeasurableSet.singleton _),
          Measure.count_apply (MeasurableSet.singleton _)]
        simp
      let E : Ω × P r i → Ω × P r j := Prod.map id e
      have hE : Measurable E := measurable_fst.prodMk (he.comp measurable_snd)
      have hm : Measure.map E (joint r i) = joint r j := by
        change Measure.map (Prod.map id e) (μ.prod ((Nat.card (P r i) : ℝ≥0∞)⁻¹ • Measure.count)) = _
        rw [← Measure.map_prod_map _ _ measurable_id he, Measure.map_id, Measure.map_smul, hc,
          Nat.card_congr e]
      have hw : Measurable (fun z : Ω × P r j => W r z.2.val z.1) := by
        apply measurable_from_prod_countable_left
        intro p
        exact (Finset.measurable_sum _ (fun s _ => hXmeas (p.val s))).add
          (Finset.measurable_sum _ (fun s _ => hYmeas (p.val s)))
      have hf : (fun z : Ω × P r i => B r z.2 z.1 + (UV r z.2 z.1).1) =
          (fun z : Ω × P r j => W r z.2.val z.1) ∘ E := by
        funext z
        exact (hpoint r z.2 z.1).2
      rw [hf]
      refine ⟨(hw.comp hE).aemeasurable, hw.aemeasurable, ?_⟩
      rw [← Measure.map_map hw hE, hm]
    · intro p
      let S := Finset.univ.filter (fun a : Fin n => a ≠ i ∧ a ≠ j)
      let T : Finset (Fin n) := {i, j}
      have hST : Disjoint S T := by
        rw [Finset.disjoint_left]
        intro a ha hb
        have ha' := (Finset.mem_filter.mp ha).2
        simp [T] at hb
        exact hb.elim ha'.1 ha'.2
      let L := Finset.univ.filter (fun s : Fin n => s < r ∧ p.val s ≠ j)
      let R := Finset.univ.filter (fun s : Fin n => r < s ∧ p.val s ≠ j)
      have hlabel (s : Fin n) (hr : s ≠ r) (hj : p.val s ≠ j) : p.val s ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hj⟩
        intro e
        exact hr (p.val.injective (e.trans p.property.symm))
      let f : (S → (Fin d → ℝ) × (Fin d → ℝ)) → Fin d → ℝ := fun v =>
        (∑ s ∈ L.attach, (v ⟨p.val s.val, hlabel s.val
          (ne_of_lt (Finset.mem_filter.mp s.property).2.1) (Finset.mem_filter.mp s.property).2.2⟩).1) +
        (∑ s ∈ R.attach, (v ⟨p.val s.val, hlabel s.val
          (ne_of_gt (Finset.mem_filter.mp s.property).2.1) (Finset.mem_filter.mp s.property).2.2⟩).2)
      let ti : T := ⟨i, by simp [T]⟩
      let tj : T := ⟨j, by simp [T]⟩
      let g : (T → (Fin d → ℝ) × (Fin d → ℝ)) → (Fin d → ℝ) × (Fin d → ℝ) := fun v =>
        if p.val.symm j < r then ((v ti).1, (v tj).1) else ((v ti).2, (v tj).2)
      have hf : Measurable f := by
        apply Measurable.add
        · exact Finset.measurable_sum _ (fun _ _ => measurable_fst.comp (measurable_pi_apply _))
        · exact Finset.measurable_sum _ (fun _ _ => measurable_snd.comp (measurable_pi_apply _))
      have hg : Measurable g := by
        unfold g
        split_ifs
        · exact (measurable_fst.comp (measurable_pi_apply _)).prodMk
            (measurable_fst.comp (measurable_pi_apply _))
        · exact (measurable_snd.comp (measurable_pi_apply _)).prodMk
            (measurable_snd.comp (measurable_pi_apply _))
      have h := iIndepFun.indepFun_finset S T hST hIndep (fun a => (hXmeas a).prodMk (hYmeas a))
      have hf' : (fun ω => f (fun a : S => (X a.val ω, Y a.val ω))) = B r p := by
        funext ω
        change (∑ s ∈ L.attach, X (p.val s.val) ω) + (∑ s ∈ R.attach, Y (p.val s.val) ω) = _
        rw [Finset.sum_attach L (fun s => X (p.val s) ω),
          Finset.sum_attach R (fun s => Y (p.val s) ω)]
      have h' := h.comp hf hg
      change (fun ω => f (fun a : S => (X a.val ω, Y a.val ω))) ⟂ᵢ[μ] UV r p at h'
      rwa [hf'] at h'
  · intro phi hphi hXi hXj hYi hYj
    let FX : Ω → ℝ := fun ω => phi (X i ω) + phi (X j ω)
    let FY : Ω → ℝ := fun ω => phi (Y i ω) + phi (Y j ω)
    let a := ∫ ω, FX ω ∂μ
    let b := ∫ ω, FY ω ∂μ
    have hFX : Integrable FX μ := hXi.add hXj
    have hFY : Integrable FY μ := hYi.add hYj
    let H (r : Fin n) (p : P r i) : ℝ := if p.val.symm j < r then a else b
    let G (r : Fin n) (z : Ω × P r i) : ℝ :=
      phi (UV r z.2 z.1).1 + phi (UV r z.2 z.1).2
    have hG (r : Fin n) (p : P r i) : (fun ω => G r (ω, p)) =
        if p.val.symm j < r then FX else FY := by
      by_cases h : p.val.symm j < r <;> simp [G, UV, FX, FY, h]
    have hcard (r : Fin n) : 0 < Nat.card (P r i) := by
      letI : Nonempty (P r i) := ⟨⟨Equiv.swap r i, Equiv.swap_apply_left r i⟩⟩
      exact Nat.card_pos
    have hInt (r : Fin n) : (∫ z, G r z ∂joint r i) =
        ((Nat.card (P r i) : ℝ)⁻¹) * ∑ p : P r i, H r p := by
      let ν : Measure (P r i) := (Nat.card (P r i) : ℝ≥0∞)⁻¹ • Measure.count
      letI : IsFiniteMeasure ν := by
        constructor
        change ((Nat.card (P r i) : ℝ≥0∞)⁻¹ • (Measure.count : Measure (P r i))) Set.univ < ⊤
        rw [Measure.smul_apply]
        have hc : (Measure.count : Measure (P r i)) Set.univ ≠ ⊤ := by
          rw [← show (↑(Finset.univ : Finset (P r i)) : Set (P r i)) = Set.univ from by simp,
            Measure.count_apply_finset]
          simp
        exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.mpr (by exact_mod_cast (ne_of_gt (hcard r)))) hc)
      have hm : Measurable (G r) := by
        apply measurable_from_prod_countable_left
        intro p
        rw [hG]
        split_ifs
        · exact (hphi.comp (hXmeas i)).add (hphi.comp (hXmeas j))
        · exact (hphi.comp (hYmeas i)).add (hphi.comp (hYmeas j))
      have hi : Integrable (G r) (μ.prod ν) := by
        apply (integrable_prod_iff' hm.aestronglyMeasurable).2
        refine ⟨Filter.Eventually.of_forall (fun p => ?_), Integrable.of_finite⟩
        rw [hG]
        split_ifs <;> assumption
      have hh (p : P r i) : (∫ ω, G r (ω, p) ∂μ) = H r p := by
        change (∫ ω, (fun x => G r (x, p)) ω ∂μ) = _
        simp only [hG, H]
        split_ifs <;> rfl
      change (∫ z, G r z ∂μ.prod ν) = _
      rw [integral_prod_symm _ hi]
      simp_rw [hh]
      unfold ν
      rw [integral_smul_measure, integral_count, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rfl
    have hRHS : (∫ ω : Ω, phi (X i ω) + phi (Y i ω) + phi (X j ω) + phi (Y j ω) ∂μ) = a + b := by
      change _ = (∫ ω, FX ω ∂μ) + ∫ ω, FY ω ∂μ
      rw [← integral_add hFX hFY]
      congr 1
      funext ω
      dsimp [FX, FY]
      ring
    change (1 / (n : ℝ)) * ∑ r, (∫ z, G r z ∂joint r i) = _
    simp_rw [hInt]
    rw [hRHS]
    let revFiber (r : Fin n) : P r i ≃ P r.rev i :=
      { toFun := fun p => ⟨Fin.revPerm.trans p.val, by
          change p.val r.rev.rev = i
          rw [Fin.rev_rev, p.property]⟩
        invFun := fun p => ⟨Fin.revPerm.trans p.val, p.property⟩
        left_inv := by
          intro p
          apply Subtype.ext
          apply Equiv.ext
          intro s
          change p.val s.rev.rev = p.val s
          rw [Fin.rev_rev]
        right_inv := by
          intro p
          apply Subtype.ext
          apply Equiv.ext
          intro s
          change p.val s.rev.rev = p.val s
          rw [Fin.rev_rev] }
    let A (r : Fin n) := ((Nat.card (P r i) : ℝ)⁻¹) * ∑ p : P r i, H r p
    have hpair (r : Fin n) (p : P r i) : H r p + H r.rev (revFiber r p) = a + b := by
      have hk : p.val.symm j ≠ r := by
        intro he
        exact hij ((p.property.symm.trans ((Equiv.symm_apply_eq p.val).mp he).symm))
      have he : ((revFiber r p).val.symm j < r.rev) ↔ r < p.val.symm j := by
        change Fin.revPerm.symm (p.val.symm j) < r.rev ↔ _
        rw [Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_lt_rev]
      by_cases h : p.val.symm j < r
      · simp [H, h, he, not_lt_of_gt h]
      · have h' : r < p.val.symm j := lt_of_le_of_ne (le_of_not_gt h) hk.symm
        simp [H, h, he, h', add_comm]
    have hA (r : Fin n) : A r + A r.rev = a + b := by
      have he := Nat.card_congr (revFiber r)
      have hs := (revFiber r).sum_comp (H r.rev)
      have hc : (Nat.card (P r i) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (hcard r))
      unfold A
      rw [← he, ← hs, ← mul_add, ← Finset.sum_add_distrib]
      simp_rw [hpair]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      field_simp
    have hsum : (∑ r, A r) + (∑ r, A r) = (n : ℝ) * (a + b) := by
      nth_rw 2 [← Equiv.sum_comp (Fin.revPerm (n := n)) A]
      rw [← Finset.sum_add_distrib]
      simp_rw [Fin.revPerm_apply, hA]
      simp [nsmul_eq_mul, mul_add]
    change (1 / (n : ℝ)) * (∑ r, A r) = _
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hn)
    field_simp
    linarith
  /- @proof-region region.target-node.session.34586facca16a1d8 end -/

end Statlib.Imported

