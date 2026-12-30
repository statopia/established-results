import Lean
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Vocabulary
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.Base
import ProverJobs.job_03b223d3_c7c4_4ec5_bf44_579e01f65288.ProvedNodes.Node_122062315_5b4c1517_838b4db2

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
theorem iid_prefix_maximal_fourth_moment_e9b3904a : ∀ {Omega : Type*} [MeasurableSpace Omega]
    (P : ProbabilityMeasure Omega) (h : ℕ) (Y : Fin h → Omega → ℝ)
    (hMeas : ∀ i : Fin h, Measurable (Y i))
    (hIndep : iIndepFun Y (P : Measure Omega))
    (F : Measure ℝ) [IsProbabilityMeasure F]
    (hLaw : ∀ i : Fin h, Measure.map (Y i) (P : Measure Omega) = F)
    (hMean : (∫ x : ℝ, x ∂F) = 0)
    (hSecond : (∫ x : ℝ, x ^ (2 : ℕ) ∂F) = 1)
    (hFourth : Integrable (fun x : ℝ => |x| ^ (4 : ℕ)) F)
    (C t : ℝ) (hC : 3 ≤ C)
    (hFourthBound : (∫ x : ℝ, |x| ^ (4 : ℕ) ∂F) ≤ C)
    (ht : 0 < t),
    let S : ℕ → Omega → ℝ := fun l w =>
      (Finset.univ.filter (fun i : Fin h => i.val < l)).sum (fun i => Y i w)
    let G : Set Omega := {w : Omega | ∃ l : ℕ, l ≤ h ∧ t < |S l w|}
    (P : Measure Omega) G ≤ ENNReal.ofReal (C * (h : ℝ) ^ (2 : ℕ) / t ^ (4 : ℕ)) ∧
      MeasurableSet G ∧ (h = 0 → G = ∅) := by
  /- @proof-region region.target-node.session.9826d0026dcf79c7 begin -/
  classical
  intro Omega m P h Y hMeas hIndep F instF hLaw hMean hSecond hFourth C t hC hFourthBound ht
  dsimp only
  let S : ℕ → Omega → ℝ := fun l w =>
    (Finset.univ.filter (fun i : Fin h => i.val < l)).sum (fun i => Y i w)
  let G : Set Omega := {w | ∃ l : ℕ, l ≤ h ∧ t < |S l w|}
  change (P : Measure Omega) G ≤ ENNReal.ofReal (C * (h : ℝ) ^ 2 / t ^ 4) ∧
    MeasurableSet G ∧ (h = 0 → G = ∅)
  have hS : ∀ l, Measurable (S l) := fun l =>
    Finset.measurable_sum _ (fun i _ => hMeas i)
  have hSzero : ∀ w, S 0 w = 0 := by
    intro w
    simp [S]
  have hG : MeasurableSet G := by
    have heq : G = ⋃ l : {l : ℕ // l ≤ h}, {w | t < |S l.val w|} := by
      ext w
      simp only [G, Set.mem_setOf_eq, Set.mem_iUnion]
      exact ⟨fun ⟨l, hl, hw⟩ => ⟨⟨l, hl⟩, hw⟩, fun ⟨l, hw⟩ => ⟨l.val, l.property, hw⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion (fun l => measurableSet_lt measurable_const (hS l.val).abs)
  refine ⟨?_, hG, ?_⟩
  · have hTerminal := iid_terminal_sum_fourth_moment_5b4c1517 (P : Measure Omega) h Y F
      hMeas hIndep hLaw hMean hSecond hFourth C hC hFourthBound
    have hfull (w : Omega) : S h w = ∑ i : Fin h, Y i w := by
      have hf : Finset.univ.filter (fun i : Fin h => i.val < h) = Finset.univ := by
        ext i
        simp [i.isLt]
      simp only [S, hf]
    have hT : Integrable (fun w => S h w ^ 4) (P : Measure Omega) ∧
        (∫ w, S h w ^ 4 ∂(P : Measure Omega)) ≤ C * (h : ℝ) ^ 2 := by
      simpa only [hfull] using hTerminal
    let A : Fin (h + 1) → Set Omega := fun l =>
      {w | t < |S l.val w| ∧ ∀ j : ℕ, j < l.val → |S j w| ≤ t}
    have hA : ∀ l, MeasurableSet (A l) := by
      intro l
      have he : A l = {w | t < |S l.val w|} ∩
          ⋂ j : {j : ℕ // j < l.val}, {w | |S j.val w| ≤ t} := by
        ext w
        simp only [A, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact and_congr_right (fun _ => ⟨fun H j => H j.val j.property,
          fun H j hj => H ⟨j, hj⟩⟩)
      rw [he]
      exact (measurableSet_lt measurable_const (hS l.val).abs).inter
        (MeasurableSet.iInter (fun j => measurableSet_le (hS j.val).abs measurable_const))
    have hAd : Pairwise (Function.onFun Disjoint A) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro w hi hj
      change t < |S i.val w| ∧ (∀ k : ℕ, k < i.val → |S k w| ≤ t) at hi
      change t < |S j.val w| ∧ (∀ k : ℕ, k < j.val → |S k w| ≤ t) at hj
      have hn : i.val ≠ j.val := fun he => hij (Fin.ext he)
      rcases lt_or_gt_of_ne hn with hlt | hgt
      · exact (not_lt_of_ge (hj.2 i.val hlt)) hi.1
      · exact (not_lt_of_ge (hi.2 j.val hgt)) hj.1
    have hAG : G = ⋃ l, A l := by
      ext w
      simp only [Set.mem_iUnion]
      constructor
      · intro hw
        have hex : ∃ l : ℕ, l ≤ h ∧ t < |S l w| := hw
        have hn := Nat.find_spec hex
        refine ⟨⟨Nat.find hex, by omega⟩, hn.2, ?_⟩
        intro j hj
        apply le_of_not_gt
        intro hcross
        exact Nat.find_min hex hj ⟨by omega, hcross⟩
      · rintro ⟨l, hl⟩
        exact ⟨l.val, by omega, hl.1⟩
    have hYfourAbs : ∀ i, Integrable (fun w => |Y i w| ^ 4) (P : Measure Omega) := by
      intro i
      have hm : Measurable (fun x : ℝ => |x| ^ 4) := by fun_prop
      apply (integrable_map_measure hm.aestronglyMeasurable (hMeas i).aemeasurable).1
      rwa [hLaw]
    have hYmean : ∀ i, (∫ w, Y i w ∂(P : Measure Omega)) = 0 := by
      intro i
      have hi := integral_map (μ := (P : Measure Omega)) (hMeas i).aemeasurable
        (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
      rw [hLaw, hMean] at hi
      exact hi.symm
    let I : ℕ → Finset (Fin h) := fun l => Finset.univ.filter (fun i => i.val < l)
    let J : ℕ → Finset (Fin h) := fun l => Finset.univ.filter (fun i => l ≤ i.val)
    let R : ℕ → Omega → ℝ := fun l w => ∑ i ∈ J l, Y i w
    have hIJ (l : ℕ) : Disjoint (I l) (J l) := by
      apply Finset.disjoint_left.mpr
      intro i hi hj
      simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      omega
    have hR (l : ℕ) : Measurable (R l) := Finset.measurable_sum _ (fun i _ => hMeas i)
    have hsplit (l : ℕ) (w : Omega) : S h w = S l w + R l w := by
      rw [hfull]
      change ∑ i : Fin h, Y i w = (∑ i ∈ I l, Y i w) + ∑ i ∈ J l, Y i w
      have hu : I l ∪ J l = Finset.univ := by
        ext i
        simp only [I, J, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        omega
      rw [← Finset.sum_union (hIJ l), hu]
    have hYlp (i : Fin h) : MemLp (Y i) (4 : ℝ≥0∞) (P : Measure Omega) := by
      apply (integrable_norm_rpow_iff (hMeas i).aestronglyMeasurable (by norm_num) (by simp)).1
      have he : (4 : ℝ≥0∞).toReal = (↑(4 : ℕ) : ℝ) := by norm_num
      rw [he]
      simpa only [Real.rpow_natCast, Real.norm_eq_abs] using hYfourAbs i
    have hSlp (l : ℕ) : MemLp (S l) (4 : ℝ≥0∞) (P : Measure Omega) :=
      memLp_finset_sum (I l) (fun i _ => hYlp i)
    have hRi (l : ℕ) : Integrable (R l) (P : Measure Omega) := by
      have hlp : MemLp (R l) (4 : ℝ≥0∞) (P : Measure Omega) :=
        memLp_finset_sum (J l) (fun i _ => hYlp i)
      exact hlp.integrable (by norm_num)
    have hRzero (l : ℕ) : (∫ w, R l w ∂(P : Measure Omega)) = 0 := by
      change (∫ w, ∑ i ∈ J l, Y i w ∂(P : Measure Omega)) = 0
      rw [integral_finset_sum (J l) (fun i _ => (hYlp i).integrable (by norm_num))]
      simp only [hYmean, Finset.sum_const_zero]
    have hlocal : ∀ l, (∫ w in A l, t ^ 4 ∂(P : Measure Omega)) ≤
        ∫ w in A l, S h w ^ 4 ∂(P : Measure Omega) := by
      intro l
      let X : Omega → ℝ := (A l).indicator (fun w => S l.val w ^ 3)
      have hX : Measurable X := ((hS l.val).pow_const (3 : ℕ)).indicator (hA l)
      have hXint : Integrable X (P : Measure Omega) := by
        have hp : MemLp (S l.val) (↑(3 : ℕ)) (P : Measure Omega) :=
          (hSlp l.val).mono_exponent (by norm_num)
        have hi := hp.integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)
        apply Integrable.indicator _ (hA l)
        apply hi.mono (((hS l.val).pow_const (3 : ℕ)).aestronglyMeasurable)
        filter_upwards [] with w
        simp [Real.norm_eq_abs, abs_pow]
      have hXR : IndepFun X (R l.val) (P : Measure Omega) := by
        let U := (I l.val).attach
        let V := (J l.val).attach
        let L : ℕ → (↥(I l.val) → ℝ) → ℝ := fun j z =>
          ∑ i ∈ U.filter (fun i => i.val.val < j), z i
        let B : Set (↥(I l.val) → ℝ) :=
          {z | t < |L l.val z| ∧ ∀ j : ℕ, j < l.val → |L j z| ≤ t}
        have hL (j : ℕ) : Measurable (L j) :=
          Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
        have hB : MeasurableSet B := by
          have he : B = {z | t < |L l.val z|} ∩
              ⋂ j : {j : ℕ // j < l.val}, {z | |L j.val z| ≤ t} := by
            ext z
            simp only [B, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
            exact and_congr_right (fun _ => ⟨fun H j => H j.val j.property,
              fun H j hj => H ⟨j, hj⟩⟩)
          rw [he]
          exact (measurableSet_lt measurable_const (hL l.val).abs).inter
            (MeasurableSet.iInter (fun j => measurableSet_le (hL j.val).abs measurable_const))
        let f : (↥(I l.val) → ℝ) → ℝ := B.indicator (fun z => L l.val z ^ 3)
        let g : (↥(J l.val) → ℝ) → ℝ := fun z => ∑ i ∈ V, z i
        have hf : Measurable f := ((hL l.val).pow_const (3 : ℕ)).indicator hB
        have hg : Measurable g := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
        have hLi (j : ℕ) (hj : j ≤ l.val) (w : Omega) :
            L j (fun i => Y i.val w) = S j w := by
          change (∑ i ∈ U.filter (fun i => i.val.val < j), Y i.val w) =
            ∑ i ∈ I j, Y i w
          calc
            (∑ i ∈ U.filter (fun i => i.val.val < j), Y i.val w) =
                ∑ i ∈ U, if i.val.val < j then Y i.val w else 0 := by
              rw [Finset.sum_filter]
            _ = ∑ i ∈ I l.val, if i.val < j then Y i w else 0 :=
              Finset.sum_attach (I l.val) (fun i => if i.val < j then Y i w else 0)
            _ = ∑ i ∈ I j, Y i w := by
              rw [← Finset.sum_filter]
              congr 1
              ext i
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
              omega
        have hfx : f ∘ (fun (w : Omega) (i : ↥(I l.val)) => Y i.val w) = X := by
          funext w
          have hb : (fun i : ↥(I l.val) => Y i.val w) ∈ B ↔ w ∈ A l := by
            change (t < |L l.val (fun i => Y i.val w)| ∧
                ∀ j : ℕ, j < l.val → |L j (fun i => Y i.val w)| ≤ t) ↔
              (t < |S l.val w| ∧ ∀ j : ℕ, j < l.val → |S j w| ≤ t)
            rw [hLi l.val le_rfl w]
            apply and_congr_right
            intro _
            constructor <;> intro H j hj
            · simpa only [hLi j hj.le w] using H j hj
            · simpa only [hLi j hj.le w] using H j hj
          by_cases hw : w ∈ A l
          · have hw' := hb.mpr hw
            simp [f, X, Function.comp_def, Set.indicator, hw, hw', hLi l.val le_rfl w]
          · have hw' : (fun i : ↥(I l.val) => Y i.val w) ∉ B := fun hh => hw (hb.mp hh)
            simp [f, X, Function.comp_def, Set.indicator, hw, hw']
        have hgr : g ∘ (fun (w : Omega) (i : ↥(J l.val)) => Y i.val w) = R l.val := by
          funext w
          exact Finset.sum_attach (J l.val) (fun i => Y i w)
        have hvec := iIndepFun.indepFun_finset (I l.val) (J l.val) (hIJ l.val) hIndep hMeas
        simpa only [hfx, hgr] using hvec.comp hf hg
      have hprod : Integrable (fun w => X w * R l.val w) (P : Measure Omega) :=
        hXR.integrable_mul hXint (hRi l.val)
      have hz : (∫ w, X w * R l.val w ∂(P : Measure Omega)) = 0 := by
        have he := hXR.integral_mul hX.aestronglyMeasurable (hR l.val).aestronglyMeasurable
        change (∫ w, X w * R l.val w ∂(P : Measure Omega)) = _ at he
        simpa only [hRzero, mul_zero] using he
      let K : Omega → ℝ := (A l).indicator (fun _ => t ^ 4)
      let H : Omega → ℝ := (A l).indicator (fun w => S h w ^ 4)
      have hK : Integrable K (P : Measure Omega) :=
        (by fun_prop : Integrable (fun _ : Omega => t ^ 4) (P : Measure Omega)).indicator (hA l)
      have hH : Integrable H (P : Measure Omega) := hT.1.indicator (hA l)
      have hmono : (fun w => K w + 4 * (X w * R l.val w)) ≤ H := by
        intro w
        by_cases hw : w ∈ A l
        · have hcross : t < |S l.val w| := hw.1
          have hs4 : t ^ 4 ≤ S l.val w ^ 4 := by
            simpa only [(by decide : Even (4 : ℕ)).pow_abs] using
              (pow_le_pow_left₀ ht.le hcross.le 4)
          have hpoly (x y : ℝ) : x ^ 4 + 4 * (x ^ 3 * y) ≤ (x + y) ^ 4 := by
            have hp : 0 ≤ y ^ 2 * ((y + 2 * x) ^ 2 + 2 * x ^ 2) := by positivity
            calc
              x ^ 4 + 4 * (x ^ 3 * y) ≤
                  x ^ 4 + 4 * (x ^ 3 * y) + y ^ 2 * ((y + 2 * x) ^ 2 + 2 * x ^ 2) := by linarith
              _ = (x + y) ^ 4 := by ring
          change K w + 4 * (X w * R l.val w) ≤ H w
          simp only [K, H, X, Set.indicator, if_pos hw, hsplit l.val w]
          exact (add_le_add_left hs4 _).trans (hpoly _ _)
        · change K w + 4 * (X w * R l.val w) ≤ H w
          simp [K, X, H, Set.indicator, hw]
      have hi := integral_mono (hK.add (hprod.const_mul 4)) hH hmono
      change (∫ w, K w + 4 * (X w * R l.val w) ∂(P : Measure Omega)) ≤
        (∫ w, H w ∂(P : Measure Omega)) at hi
      rw [integral_add hK (hprod.const_mul 4), integral_const_mul, hz, mul_zero, add_zero] at hi
      simpa only [K, H, integral_indicator (hA l)] using hi
    have hsum : (∫ w in G, t ^ 4 ∂(P : Measure Omega)) ≤
        ∫ w in G, S h w ^ 4 ∂(P : Measure Omega) := by
      rw [hAG, integral_iUnion_fintype hA hAd, integral_iUnion_fintype hA hAd]
      · exact Finset.sum_le_sum (fun i _ => hlocal i)
      · exact fun _ => hT.1.integrableOn
      · exact fun _ => (by fun_prop : Integrable (fun _ : Omega => t ^ 4) (P : Measure Omega)).integrableOn
    have hbound := hsum.trans ((setIntegral_le_integral hT.1
      (Filter.Eventually.of_forall (fun w => by positivity : ∀ w : Omega, 0 ≤ S h w ^ 4))).trans hT.2)
    rw [setIntegral_const] at hbound
    change (P : Measure Omega).real G * t ^ 4 ≤ C * (h : ℝ) ^ 2 at hbound
    rw [← ENNReal.ofReal_toReal (measure_lt_top (P : Measure Omega) G).ne]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ (pow_pos ht 4)).2 hbound)
  · intro hh
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro w ⟨l, hl, hw⟩
    have he : l = 0 := by omega
    rw [he, hSzero, abs_zero] at hw
    exact (not_lt_of_ge ht.le) hw
  /- @proof-region region.target-node.session.9826d0026dcf79c7 end -/

end Statlib.Imported

