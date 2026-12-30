import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ExternalNodes.Node_4e38c0b212aeaf238af1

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
theorem brownian_rational_blocks_5dadccb4 : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (Q : ProbabilityMeasure Omega)
    (B : ℝ≥0 → Omega → ℝ) (hB : T21StandardBrownian (Q : Measure Omega) B)
    (b : ℕ) (hb : 1 ≤ b)
    (a : Fin (b + 1) → ℝ)
    (ha_zero : a 0 = 0) (ha_last : a (Fin.last b) = 1)
    (ha_strict : StrictMono a),
    let L : Fin b → ℝ≥0 := fun k => (a k.succ - a k.castSucc).toNNReal
    let W : Fin b → ℝ≥0 → Omega → ℝ := fun k u w =>
      (B ((a k.castSucc).toNNReal + L k * u) w - B (a k.castSucc).toNNReal w) /
        Real.sqrt (L k : ℝ)
    let D : Type := ↥(Set.Icc (0 : ℚ) 1)
    let time : D → ℝ≥0 := fun u => ((u.val : ℚ) : ℝ).toNNReal
    let V : Fin b → Omega → D → ℝ := fun k w u => W k (time u) w
    (∀ k : Fin b, T21StandardBrownian (Q : Measure Omega) (W k)) ∧
      iIndepFun V (Q : Measure Omega) ∧
      (∀ k : Fin b,
        IdentDistrib (V k) (fun (w : Omega) (u : D) => B (time u) w)
          (Q : Measure Omega) (Q : Measure Omega)) := by
  /- @proof-region region.target-node.session.8594b1a6fc333642 begin -/
  classical
  intro Omega mOmega Q B hB b hb a ha_zero ha_last ha_strict
  dsimp only
  let L : Fin b → ℝ≥0 := fun k => (a k.succ - a k.castSucc).toNNReal
  let A : Fin (b + 1) → ℝ≥0 := fun k => (a k).toNNReal
  let W : Fin b → ℝ≥0 → Omega → ℝ := fun k u w =>
    (B (A k.castSucc + L k * u) w - B (A k.castSucc) w) / Real.sqrt (L k : ℝ)
  let D := ↥(Set.Icc (0 : ℚ) 1)
  let time : D → ℝ≥0 := fun u => ((u.val : ℚ) : ℝ).toNNReal
  let V : Fin b → Omega → D → ℝ := fun k w u => W k (time u) w
  change (∀ k, T21StandardBrownian (Q : Measure Omega) (W k)) ∧
    iIndepFun V (Q : Measure Omega) ∧
    (∀ k, IdentDistrib (V k) (fun w u => B (time u) w) (Q : Measure Omega) (Q : Measure Omega))
  have hL (k : Fin b) : 0 < L k :=
    Real.toNNReal_pos.mpr (sub_pos.mpr (ha_strict Fin.castSucc_lt_succ))
  have ht (u : D) : time u ≤ 1 := by
    have hu : (u.val : ℝ) ≤ 1 := by exact_mod_cast u.property.2
    simpa only [time, Real.toNNReal_one] using Real.toNNReal_le_toNNReal hu
  let r : D → Set.Icc (0 : ℝ≥0) 1 := fun u => ⟨time u, zero_le _, ht u⟩
  have hscale := fun (k : Fin b) =>
    ext_brownian_scaling_4e38c0b2 (Q : Measure Omega) B hB (A k.castSucc) (L k) (hL k)
  refine ⟨fun k => (hscale k).1, ?_, ?_⟩
  · have ha_nonneg (i : Fin (b + 1)) : 0 ≤ a i := by
      rw [← ha_zero]
      exact ha_strict.monotone (show (0 : Fin (b + 1)).val ≤ i.val from Nat.zero_le _)
    have hA : Monotone A := fun _ _ h => Real.toNNReal_le_toNNReal (ha_strict.monotone h)
    have hAL (k : Fin b) : A k.castSucc + L k = A k.succ := by
      apply NNReal.eq
      change ((a k.castSucc).toNNReal : ℝ) + ((a k.succ - a k.castSucc).toNNReal : ℝ) =
        ((a k.succ).toNNReal : ℝ)
      rw [Real.coe_toNNReal _ (ha_nonneg _), Real.coe_toNNReal _ (sub_nonneg.mpr
        (ha_strict.monotone Fin.castSucc_lt_succ.le)), Real.coe_toNNReal _ (ha_nonneg _)]
      ring
    let T : Fin b → D → ℝ≥0 := fun k u => A k.castSucc + L k * time u
    have hT (k : Fin b) (u : D) : A k.castSucc ≤ T k u ∧ T k u ≤ A k.succ := by
      constructor
      · dsimp [T]
        exact le_add_of_nonneg_right (zero_le _)
      · calc
          T k u ≤ A k.castSucc + L k * 1 := add_le_add_right (mul_le_mul_right (ht u) (L k)) (A k.castSucc)
          _ = A k.succ := by rw [mul_one, hAL]
    have hSep {k l : Fin b} (h : k < l) : A k.succ ≤ A l.castSucc := by
      apply hA
      change k.val + 1 ≤ l.val
      omega
    have hV (k : Fin b) : Measurable (V k) := measurable_pi_lambda _ fun u =>
      (hscale k).1.measurable_eval (time u)
    let C : Set (Set (D → ℝ)) := measurableCylinders (fun _ : D => ℝ)
    let E : Fin b → Set (Set Omega) := fun k => Set.preimage (V k) '' C
    have hFin (F : Fin b → Finset D) :
        iIndepFun (fun k w => (F k).restrict (V k w)) (Q : Measure Omega) := by
      let G : Finset ℝ≥0 := insert 0 (Finset.univ.biUnion fun k : Fin b =>
        insert (A k.castSucc) ((F k).image (T k)))
      have hG : 0 < G.card := Finset.card_pos.mpr ⟨0, by simp [G]⟩
      let m := G.card - 1
      have hcard : G.card = m + 1 := by dsimp [m]; omega
      let e := G.orderIsoOfFin hcard
      let t : Fin (m + 1) → ℝ≥0 := fun i => (e i).val
      have ht' : StrictMono t := fun _ _ h => e.strictMono h
      let X : Fin m → Omega → ℝ := fun i w => B (t i.succ) w - B (t i.castSucc) w
      have hX : iIndepFun X (Q : Measure Omega) := hB.independent_increments m t ht'
      have hmX (i : Fin m) : Measurable (X i) :=
        (hB.measurable_eval _).sub (hB.measurable_eval _)
      let p (k : Fin b) : Fin (m + 1) := e.symm ⟨A k.castSucc, by
        apply Finset.mem_insert_of_mem
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_self _ _⟩⟩
      let q (k : Fin b) (u : F k) : Fin (m + 1) := e.symm ⟨T k u, by
        apply Finset.mem_insert_of_mem
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_insert_of_mem ?_⟩
        exact Finset.mem_image.mpr ⟨u, u.property, rfl⟩⟩
      have hp (k : Fin b) : t (p k) = A k.castSucc := congrArg Subtype.val (e.apply_symm_apply _)
      have hq (k : Fin b) (u : F k) : t (q k u) = T k u :=
        congrArg Subtype.val (e.apply_symm_apply _)
      have hpq (k : Fin b) (u : F k) : p k ≤ q k u := by
        apply ht'.le_iff_le.mp
        rw [hp, hq]
        exact (hT k u).1
      let J (k : Fin b) := {i : Fin m // A k.castSucc ≤ t i.castSucc ∧ t i.succ ≤ A k.succ}
      have hJinj : Function.Injective (fun z : Sigma J => z.2.val) := by
        intro x y h
        rcases x with ⟨k, i, hi⟩
        rcases y with ⟨l, j, hj⟩
        change i = j at h
        subst j
        have hn {k l : Fin b} (hkl : k < l)
            (hi' : t i.succ ≤ A k.succ) (hj' : A l.castSucc ≤ t i.castSucc) : False :=
          (not_lt_of_ge (hi'.trans ((hSep hkl).trans hj'))) (ht' Fin.castSucc_lt_succ)
        rcases lt_trichotomy k l with hkl | rfl | hlk
        · exact (hn hkl hi.2 hj.1).elim
        · rfl
        · exact (hn hlk hj.2 hi.1).elim
      let Y (k : Fin b) (w : Omega) (i : J k) := X i.val w
      have hmY (k : Fin b) : Measurable (Y k) :=
        measurable_pi_lambda _ fun i => hmX i.val
      let μ (k : Fin b) (i : J k) := Measure.map (X i.val) (Q : Measure Omega)
      letI (k : Fin b) (i : J k) : IsProbabilityMeasure (μ k i) :=
        Measure.isProbabilityMeasure_map (hmX i.val).aemeasurable
      have hrow (k : Fin b) : Measure.map (Y k) (Q : Measure Omega) = Measure.pi (μ k) :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun i : J k => (hmX i.val).aemeasurable)).mp
          (hX.precomp (g := fun i : J k => i.val) Subtype.val_injective)
      let Z (j : Sigma J) (w : Omega) := X j.2.val w
      have hmZ : Measurable (fun w j => Z j w) :=
        measurable_pi_lambda _ fun j => hmX j.2.val
      have hflat : Measure.map (fun w j => Z j w) (Q : Measure Omega) =
          Measure.pi (fun j : Sigma J => μ j.1 j.2) :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun j : Sigma J => (hmX j.2.val).aemeasurable)).mp
          (hX.precomp hJinj)
      have hY : iIndepFun Y (Q : Measure Omega) := by
        apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hmY k).aemeasurable)).mpr
        simp only [hrow]
        let U := MeasurableEquiv.piCurry (fun (k : Fin b) (_ : J k) => ℝ)
        have hU : Measure.map U.symm (Measure.pi fun k => Measure.pi (μ k)) =
            Measure.pi (fun j : Sigma J => μ j.1 j.2) := by
          symm
          apply Measure.pi_eq
          intro R hR
          rw [Measure.map_apply U.symm.measurable (MeasurableSet.pi Set.countable_univ
            (fun j _ => hR j))]
          have hrect : U.symm ⁻¹' Set.univ.pi R =
              Set.univ.pi (fun k => Set.univ.pi fun i => R ⟨k, i⟩) := by
            ext v
            simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
            constructor
            · exact fun hv k i => hv ⟨k, i⟩
            · exact fun hv j => hv j.1 j.2
          rw [hrect, Measure.pi_pi, Fintype.prod_sigma]
          simp only [Measure.pi_pi]
        have hcomp : (U ∘ U.symm) = id := funext U.apply_symm_apply
        calc
          Measure.map (fun w k => Y k w) (Q : Measure Omega) =
              Measure.map U (Measure.map (fun w j => Z j w) (Q : Measure Omega)) := by
                rw [Measure.map_map U.measurable hmZ]
                rfl
          _ = Measure.pi (fun k => Measure.pi (μ k)) := by
            rw [hflat, ← hU, Measure.map_map U.measurable U.symm.measurable, hcomp, Measure.map_id]
      let I (k : Fin b) (u : F k) : Finset (J k) :=
        Finset.univ.filter fun i => (p k).val ≤ i.val.val ∧ i.val.val < (q k u).val
      let H (k : Fin b) (v : J k → ℝ) (u : F k) :=
        (∑ i ∈ I k u, v i) / Real.sqrt (L k : ℝ)
      have hmH (k : Fin b) : Measurable (H k) := measurable_pi_lambda _ fun u =>
        (Finset.measurable_sum (I k u) fun i _ => measurable_pi_apply i).div_const _
      have htel (k : Fin b) (u : F k) (w : Omega) :
          ∑ i ∈ I k u, Y k w i = B (T k u) w - B (A k.castSucc) w := by
        let v (n : ℕ) : ℝ := if h : n < m + 1 then B (t ⟨n, h⟩) w else 0
        have hv (i : Fin (m + 1)) : v i.val = B (t i) w := by
          simp only [v, dif_pos i.isLt]
        have hi (n : ℕ) (hn : n ∈ Finset.Ico (p k).val (q k u).val) : n < m := by
          have h := (Finset.mem_Ico.mp hn).2
          have hq' := (q k u).isLt
          omega
        let emb (n : ℕ) (hn : n ∈ Finset.Ico (p k).val (q k u).val) : J k :=
          ⟨⟨n, hi n hn⟩, by
            have hn' := Finset.mem_Ico.mp hn
            constructor
            · rw [← hp k]
              exact ht'.monotone hn'.1
            · calc
                t (Fin.succ ⟨n, hi n hn⟩) ≤ t (q k u) :=
                  ht'.monotone (show n + 1 ≤ (q k u).val by omega)
                _ ≤ A k.succ := by rw [hq]; exact (hT k u).2⟩
        calc
          ∑ i ∈ I k u, Y k w i =
              ∑ n ∈ Finset.Ico (p k).val (q k u).val, (v (n + 1) - v n) := by
                symm
                apply Finset.sum_bij emb
                · intro n hn
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hn⟩
                · intro n hn n' hn' hh
                  exact congrArg (fun i : J k => i.val.val) hh
                · intro i hi'
                  refine ⟨i.val.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hi').2, ?_⟩
                  apply Subtype.ext
                  apply Fin.ext
                  rfl
                · intro n hn
                  let j : Fin m := ⟨n, hi n hn⟩
                  change v (j.succ).val - v (j.castSucc).val = B (t j.succ) w - B (t j.castSucc) w
                  rw [hv, hv]
          _ = v (q k u).val - v (p k).val := Finset.sum_Ico_sub v (hpq k u)
          _ = B (T k u) w - B (A k.castSucc) w := by rw [hv, hv, hq, hp]
      have hEq : (fun k => H k ∘ Y k) = (fun k w => (F k).restrict (V k w)) := by
        funext k w u
        change (∑ i ∈ I k u, Y k w i) / Real.sqrt (L k : ℝ) =
          (B (T k u) w - B (A k.castSucc) w) / Real.sqrt (L k : ℝ)
        rw [htel]
      rw [← hEq]
      exact hY.comp H hmH
    have hE : iIndepSets E (Q : Measure Omega) := by
      rw [iIndepSets_iff]
      intro s f hf
      have hex (k : Fin b) : ∃ (F : Finset D) (G : Set (F → ℝ)), MeasurableSet G ∧
          (k ∈ s → f k = V k ⁻¹' cylinder F G) := by
        by_cases hk : k ∈ s
        · obtain ⟨U, hU, heq⟩ := hf k hk
          obtain ⟨F, G, hG, rfl⟩ := (mem_measurableCylinders U).mp hU
          exact ⟨F, G, hG, fun _ => heq.symm⟩
        · exact ⟨∅, ∅, MeasurableSet.empty, fun h => (hk h).elim⟩
      choose F G hG heq using hex
      refine (hFin F).iIndep.meas_biInter (S := s) (s := f) fun k hk => ?_
      rw [heq k hk]
      exact ⟨G k, hG k, rfl⟩
    exact hE.iIndep (fun k => (hV k).comap_le) E
      (fun k => isPiSystem_measurableCylinders.comap (V k))
      (fun k => by
        change MeasurableSpace.comap (V k) MeasurableSpace.pi = MeasurableSpace.generateFrom (E k)
        rw [← generateFrom_measurableCylinders, MeasurableSpace.comap_generateFrom])
  · intro k
    let restrict : (Set.Icc (0 : ℝ≥0) 1 → ℝ) → D → ℝ := fun f u => f (r u)
    have hm : Measurable restrict := measurable_pi_lambda _ fun u => measurable_pi_apply (r u)
    exact (hscale k).2.comp hm
  /- @proof-region region.target-node.session.8594b1a6fc333642 end -/

end Statlib.Imported

