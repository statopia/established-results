import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc
open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Statlib.Imported

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_3264083413_7dfc0e4d : ∀ {Omega E : Type*} [MeasurableSpace Omega] [MeasurableSpace E] {d : ℕ}
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Pi : Measure E) [IsProbabilityMeasure Pi]
    (X : ℤ → Omega → E) (F : SGDState d × E → SGDState d)
    (hX : ∀ j : ℤ, Measurable (X j))
    (hIndep : iIndepFun X P)
    (hIdent : ∀ j : ℤ, IdentDistrib (X j) (X 0) P P)
    (hLaw : Measure.map (X 0) P = Pi)
    (hF : Measurable F) (a : SGDState d) (p r : ℝ)
    (hp : 1 < p) (hrNonneg : 0 ≤ r) (hrLt : r < 1)
    (hDisplacement : MemLp (fun w => F (a, X 0 w) - a) (ENNReal.ofReal p) P)
    (hContract :
      let A := fun (n : ℕ) (u : SGDState d) (w : Omega) =>
        (List.range n).foldl (fun z j => F (z, X ((j : ℤ) + 1) w)) u
      ∀ (u v : SGDState d) (n : ℕ), 1 ≤ n →
        Integrable (fun w => ‖A n u w - A n v w‖ ^ p) P ∧
        (∫ w, ‖A n u w - A n v w‖ ^ p ∂P) ≤ r ^ (p * (n : ℝ)) * ‖u - v‖ ^ p),
    let B := fun (n : ℕ) (u : SGDState d) (w : Omega) =>
      (List.range n).foldr (fun j z => F (z, X (-(j : ℤ)) w)) u
    let D := sgdMomentNorm p P (fun w => F (a, X 0 w) - a)
    ∃ BInf : Omega → SGDState d,
      @Measurable Omega (SGDState d)
        (⨆ j : {j : ℤ // j ≤ 0}, MeasurableSpace.comap (X j.val) inferInstance)
        inferInstance BInf ∧
      MemLp BInf (ENNReal.ofReal p) P ∧
      sgdMomentNorm p P (fun w => BInf w - a) ≤ D / (1 - r) ∧
      ∀ u : SGDState d,
        (∀ᵐ w ∂P, Tendsto (fun n : ℕ => B n u w) atTop (𝓝 (BInf w))) ∧
        (∀ n : ℕ, MemLp (B n u) (ENNReal.ofReal p) P) ∧
        Tendsto (fun n : ℕ => sgdMomentNorm p P (fun w => B n u w - BInf w)) atTop (𝓝 0) ∧
        ∀ n : ℕ, 1 ≤ n →
          sgdMomentNorm p P (fun w => B n u w - BInf w) ≤
            r ^ n * (‖u - a‖ + D / (1 - r)) := by
  /- @proof-region region.external.19c3578cc9bf4e184bceadb8fc5f73a4 begin -/
  intro Omega E mOmega mE d P hP Pi hPi X F hX hIndep hIdent hLaw hF a p r hp hrNonneg hrLt hDisplacement hContract
  dsimp only
  let C (k n : ℕ) (u : SGDState d) (w : Omega) :=
    (List.range n).foldr (fun (j : ℕ) z => F (z, X (-((k : ℤ) + (j : ℤ))) w)) u
  have C_zero (k : ℕ) (u : SGDState d) (w : Omega) : C k 0 u w = u := rfl
  have C_succ (k n : ℕ) (u : SGDState d) (w : Omega) :
      C k (n + 1) u w = F (C (k + 1) n u w, X (-(k : ℤ)) w) := by
    simp only [C, List.range_succ_eq_map, List.foldr_cons, List.foldr_map,
      Nat.cast_succ, Nat.cast_zero, add_zero]
    have h (j : ℕ) : (k : ℤ) + ((j : ℤ) + 1) = (k : ℤ) + 1 + (j : ℤ) := by ring
    simp only [h]
  have C_meas (m : MeasurableSpace Omega)
      (hm : ∀ k : ℕ, @Measurable Omega E m mE (X (-(k : ℤ)))) :
      ∀ n k u, @Measurable Omega (SGDState d) m inferInstance (C k n u) := by
    letI : MeasurableSpace Omega := m
    intro n
    induction n with
    | zero => intro k u; exact measurable_const
    | succ n ih =>
        intro k u
        rw [show C k (n + 1) u = fun w => F (C (k + 1) n u w, X (-(k : ℤ)) w) from
          funext (C_succ k n u)]
        exact hF.comp ((ih (k + 1) u).prodMk (hm k))
  let past : MeasurableSpace Omega :=
    ⨆ j : {j : ℤ // j ≤ 0}, MeasurableSpace.comap (X j.val) mE
  have C_past (n k : ℕ) (u : SGDState d) :
      @Measurable Omega (SGDState d) past inferInstance (C k n u) := by
    apply C_meas
    intro i
    apply measurable_iff_comap_le.mpr
    exact le_iSup (fun j : {j : ℤ // j ≤ 0} => MeasurableSpace.comap (X j.val) mE)
      ⟨-(i : ℤ), by omega⟩
  have C_measurable (n k : ℕ) (u : SGDState d) :
      @Measurable Omega (SGDState d) mOmega inferInstance (C k n u) :=
    C_meas mOmega (fun i => hX (-(i : ℤ))) n k u
  have hp0 : 0 < p := by linarith
  let tail (k : ℕ) : MeasurableSpace Omega :=
    ⨆ j : ℤ, ⨆ (_ : j ≤ -(k : ℤ)), MeasurableSpace.comap (X j) mE
  have C_tail (n k : ℕ) : ∀ l ≥ k, ∀ u : SGDState d,
      @Measurable Omega (SGDState d) (tail k) inferInstance (C l n u) := by
    induction n with
    | zero => intro l hl u; exact measurable_const
    | succ n ih =>
        intro l hl u
        have hx : @Measurable Omega E (tail k) mE (X (-(l : ℤ))) :=
          measurable_iff_comap_le.mpr (le_iSup_of_le (-(l : ℤ)) (le_iSup_of_le (by omega) le_rfl))
        rw [show C l (n + 1) u = fun w => F (C (l + 1) n u w, X (-(l : ℤ)) w) from
          funext (C_succ l n u)]
        exact hF.comp ((ih (l + 1) (by omega) u).prodMk hx)
  letI : MeasurableSpace Omega := mOmega
  have X_law (j : ℤ) : Measure.map (X j) P = Pi := (hIdent j).map_eq.trans hLaw
  have one_contract (u v : SGDState d) :
      Integrable (fun x => ‖F (u, x) - F (v, x)‖ ^ p) Pi ∧
      (∫ x, ‖F (u, x) - F (v, x)‖ ^ p ∂Pi) ≤ r ^ p * ‖u - v‖ ^ p := by
    have hg : Measurable (fun x : E => ‖F (u, x) - F (v, x)‖ ^ p) := by fun_prop
    have h := hContract u v 1 (by omega)
    change Integrable (fun w => ‖F (u, X 1 w) - F (v, X 1 w)‖ ^ p) P ∧
      (∫ w, ‖F (u, X 1 w) - F (v, X 1 w)‖ ^ p ∂P) ≤ r ^ (p * (↑(1 : ℕ) : ℝ)) * ‖u - v‖ ^ p at h
    rw [← X_law 1]
    refine ⟨(integrable_map_measure hg.aestronglyMeasurable (hX 1).aemeasurable).2 h.1, ?_⟩
    rw [integral_map (hX 1).aemeasurable hg.aestronglyMeasurable]
    simpa using h.2
  have tail_indep (k : ℕ) {Z : Omega → SGDState d × SGDState d}
      (hZ : @Measurable Omega (SGDState d × SGDState d) (tail (k + 1)) inferInstance Z) :
      IndepFun Z (X (-(k : ℤ))) P := by
    let m (j : ℤ) := MeasurableSpace.comap (X j) mE
    have hi : iIndep m P := (iIndepFun_iff_iIndep (fun _ : ℤ => mE) X P).1 hIndep
    have hd : Disjoint {j : ℤ | j ≤ -((k + 1 : ℕ) : ℤ)} ({-(k : ℤ)} : Set ℤ) := by
      refine Set.disjoint_left.mpr ?_
      intro j hj hj'
      change j ≤ -((k + 1 : ℕ) : ℤ) at hj
      have h : j = -(k : ℤ) := hj'
      omega
    have hi' := indep_iSup_of_disjoint (fun j => measurable_iff_comap_le.mp (hX j)) hi hd
    have hi'' : Indep (tail (k + 1)) (m (-(k : ℤ))) P := by
      simpa [tail, m] using hi'
    exact (IndepFun_iff_Indep Z (X (-(k : ℤ))) P).2
      (indep_of_indep_of_le_left hi'' (measurable_iff_comap_le.1 hZ))
  have hpne : ENNReal.ofReal p ≠ 0 := by positivity
  have hptop : ENNReal.ofReal p ≠ ⊤ := by simp
  have integrable_moment (f : Omega → SGDState d) (hf : Measurable f) :
      Integrable (fun w => ‖f w‖ ^ p) P ↔ MemLp f (ENNReal.ofReal p) P := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      (integrable_norm_rpow_iff (p := ENNReal.ofReal p) hf.aestronglyMeasurable hpne hptop)
  have random_contract (k : ℕ) {Z : Omega → SGDState d × SGDState d}
      (hZ : Measurable Z)
      (hi : IndepFun Z (X (-(k : ℤ))) P)
      (hL : MemLp (fun w => (Z w).1 - (Z w).2) (ENNReal.ofReal p) P) :
      let f := fun w => F ((Z w).1, X (-(k : ℤ)) w) - F ((Z w).2, X (-(k : ℤ)) w)
      MemLp f (ENNReal.ofReal p) P ∧
        sgdMomentNorm p P f ≤ r * sgdMomentNorm p P (fun w => (Z w).1 - (Z w).2) := by
    dsimp only
    let H (z : (SGDState d × SGDState d) × E) :=
      ENNReal.ofReal (‖F (z.1.1, z.2) - F (z.1.2, z.2)‖ ^ p)
    let G (z : SGDState d × SGDState d) := ENNReal.ofReal (‖z.1 - z.2‖ ^ p)
    let Y (w : Omega) := (Z w, X (-(k : ℤ)) w)
    have hH : Measurable H := by dsimp [H]; fun_prop
    have hG : Measurable G := by dsimp [G]; fun_prop
    have hY : Measurable Y := hZ.prodMk (hX _)
    have hmap : Measure.map Y P = (Measure.map Z P).prod Pi := by
      rw [← X_law (-(k : ℤ))]
      exact (indepFun_iff_map_prod_eq_prod_map_map hZ.aemeasurable (hX _).aemeasurable).1 hi
    have hsection (z : SGDState d × SGDState d) :
        (∫⁻ x, H (z, x) ∂Pi) ≤ ENNReal.ofReal (r ^ p) * G z := by
      dsimp [H, G]
      rw [← ofReal_integral_eq_lintegral_ofReal (one_contract z.1 z.2).1
        (Filter.Eventually.of_forall (fun _ => by positivity)), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (one_contract z.1 z.2).2
    have hbound : (∫⁻ w, H (Y w) ∂P) ≤ ENNReal.ofReal (r ^ p) * (∫⁻ w, G (Z w) ∂P) := by
      rw [← lintegral_map hH hY, hmap, lintegral_prod H hH.aemeasurable, ← lintegral_map hG hZ,
        ← lintegral_const_mul _ hG]
      exact lintegral_mono hsection
    have hgm : (∫⁻ w, G (Z w) ∂P) = ENNReal.ofReal (∫ w, ‖(Z w).1 - (Z w).2‖ ^ p ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal ((integrable_moment _ (by fun_prop)).2 hL)
        (Filter.Eventually.of_forall (fun _ => by positivity))).symm
    have hfin : (∫⁻ w, H (Y w) ∂P) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt hbound (by rw [hgm, ← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_lt_top))
    have hint : Integrable (fun w => ‖F ((Z w).1, X (-(k : ℤ)) w) - F ((Z w).2, X (-(k : ℤ)) w)‖ ^ p) P := by
      have hh := (integrable_toReal_iff (hH.comp hY).aemeasurable
        (Filter.Eventually.of_forall (fun w => show H (Y w) ≠ ⊤ by simp [H]))).2 hfin
      simpa only [H, Y, Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hh
    refine ⟨(integrable_moment _ (by fun_prop)).1 hint, ?_⟩
    have hhm : (∫⁻ w, H (Y w) ∂P) =
        ENNReal.ofReal (∫ w, ‖F ((Z w).1, X (-(k : ℤ)) w) - F ((Z w).2, X (-(k : ℤ)) w)‖ ^ p ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun _ => by positivity))).symm
    rw [hhm, hgm, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff] at hbound
    · unfold sgdMomentNorm
      calc
        _ ≤ (r ^ p * (∫ w, ‖(Z w).1 - (Z w).2‖ ^ p ∂P)) ^ (1 / p) :=
          Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hbound (by positivity)
        _ = _ := by
          rw [Real.mul_rpow (by positivity) (integral_nonneg (fun _ => by positivity)),
            ← Real.rpow_mul hrNonneg, mul_one_div_cancel hp0.ne']
          simp
    · exact mul_nonneg (by positivity) (integral_nonneg (fun _ => by positivity))
  let M := sgdMomentNorm p P (d := d)
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := by
    simpa [q] using (ENNReal.ofReal_le_ofReal hp.le)
  have M_nonneg (f : Omega → SGDState d) : 0 ≤ M f := by
    exact Real.rpow_nonneg (integral_nonneg (fun _ => by positivity)) _
  have M_eq {f : Omega → SGDState d} (hf : MemLp f q P) :
      eLpNorm f q P = ENNReal.ofReal (M f) := by
    simpa only [q, ENNReal.toReal_ofReal hp0.le, one_div, M, sgdMomentNorm] using
      hf.eLpNorm_eq_integral_rpow_norm hpne hptop
  have M_const (u : SGDState d) : M (fun _ => u) = ‖u‖ := by
    dsimp [M, sgdMomentNorm]
    rw [integral_const, probReal_univ, one_smul, ← Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  have M_add {f g : Omega → SGDState d} (hf : MemLp f q P) (hg : MemLp g q P) :
      M (f + g) ≤ M f + M g := by
    have h := eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hq
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h
    rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h'
    simpa only [M_eq (hf.add hg), M_eq hf, M_eq hg, ENNReal.toReal_ofReal (M_nonneg _)] using h'
  let Δ (k n : ℕ) (w : Omega) := C k (n + 1) a w - C k n a w
  let D := M (fun w => F (a, X 0 w) - a)
  have Δ_zero (k : ℕ) : MemLp (Δ k 0) q P ∧ M (Δ k 0) = D := by
    let g (x : E) := ‖F (a, x) - a‖ ^ p
    have hg : Measurable g := by dsimp [g]; fun_prop
    have hΔ : Δ k 0 = fun w => F (a, X (-(k : ℤ)) w) - a := by
      funext w
      simp only [Δ, C_succ, C_zero]
    have h0 : Integrable (g ∘ X 0) P := (integrable_moment _ (by fun_prop)).2 hDisplacement
    have hi : Integrable g Pi := by
      rw [← X_law 0]
      exact (integrable_map_measure hg.aestronglyMeasurable (hX 0).aemeasurable).2 h0
    rw [hΔ]
    refine ⟨(integrable_moment _ (by fun_prop)).1 ?_, ?_⟩
    · rw [← X_law (-(k : ℤ))] at hi
      exact (integrable_map_measure hg.aestronglyMeasurable (hX _).aemeasurable).1 hi
    · change (∫ w, g (X (-(k : ℤ)) w) ∂P) ^ (1 / p) = (∫ w, g (X 0 w) ∂P) ^ (1 / p)
      rw [← integral_map (hX _).aemeasurable hg.aestronglyMeasurable, X_law,
        ← integral_map (hX _).aemeasurable hg.aestronglyMeasurable, X_law]
  have Δ_bound : ∀ n k, MemLp (Δ k n) q P ∧ M (Δ k n) ≤ r ^ n * D := by
    intro n
    induction n with
    | zero => intro k; exact ⟨(Δ_zero k).1, by simp [(Δ_zero k).2]⟩
    | succ n ih =>
        intro k
        let Z (w : Omega) := (C (k + 1) (n + 1) a w, C (k + 1) n a w)
        have hz : Measurable Z := (C_measurable _ _ _).prodMk (C_measurable _ _ _)
        have ht : @Measurable Omega (SGDState d × SGDState d) (tail (k + 1)) inferInstance Z :=
          (C_tail _ _ _ le_rfl _).prodMk (C_tail _ _ _ le_rfl _)
        have hc := random_contract k hz (tail_indep k ht) (ih (k + 1)).1
        change MemLp _ q P ∧ M _ ≤ r * M (Δ (k + 1) n) at hc
        have he : Δ k (n + 1) = fun w =>
            F ((Z w).1, X (-(k : ℤ)) w) - F ((Z w).2, X (-(k : ℤ)) w) := by
          funext w
          simp only [Δ, C_succ (k := k), Z]
        refine ⟨he ▸ hc.1, ?_⟩
        rw [he]
        calc
          _ ≤ r * M (Δ (k + 1) n) := hc.2
          _ ≤ r ^ (n + 1) * D := by
            rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih (k + 1)).2 hrNonneg
  have C_pair (u v : SGDState d) : ∀ n k,
      MemLp (fun w => C k n u w - C k n v w) q P ∧
      M (fun w => C k n u w - C k n v w) ≤ r ^ n * ‖u - v‖ := by
    intro n
    induction n with
    | zero =>
        intro k
        simp only [C_zero, pow_zero, one_mul, M_const]
        exact ⟨memLp_const _, le_rfl⟩
    | succ n ih =>
        intro k
        let Z (w : Omega) := (C (k + 1) n u w, C (k + 1) n v w)
        have hz : Measurable Z := (C_measurable _ _ _).prodMk (C_measurable _ _ _)
        have ht : @Measurable Omega (SGDState d × SGDState d) (tail (k + 1)) inferInstance Z :=
          (C_tail _ _ _ le_rfl _).prodMk (C_tail _ _ _ le_rfl _)
        have hc := random_contract k hz (tail_indep k ht) (ih (k + 1)).1
        dsimp only at hc
        simp only [C_succ]
        refine ⟨hc.1, hc.2.trans ?_⟩
        rw [pow_succ', mul_assoc]
        exact mul_le_mul_of_nonneg_left (ih (k + 1)).2 hrNonneg
  have C_Lp (n : ℕ) : ∀ u : SGDState d, MemLp (C 0 n u) q P := by
    suffices h : MemLp (C 0 n a) q P by
      intro u
      convert (C_pair u a n 0).1.add h using 1
      funext w
      change C 0 n u w = C 0 n u w - C 0 n a w + C 0 n a w
      abel
    induction n with
    | zero => exact memLp_const a
    | succ n ih =>
        convert (Δ_bound n 0).1.add ih using 1
        funext w
        change C 0 (n + 1) a w = C 0 (n + 1) a w - C 0 n a w + C 0 n a w
        abel
  have C_finite (n : ℕ) : ∀ m, M (fun w => C 0 (n + m) a w - C 0 n a w) ≤
      r ^ n * (D / (1 - r)) := by
    have hD : 0 ≤ D := M_nonneg _
    have strong : ∀ m, M (fun w => C 0 (n + m) a w - C 0 n a w) ≤
        (r ^ n - r ^ (n + m)) * (D / (1 - r)) := by
      intro m
      induction m with
      | zero =>
          simp only [Nat.add_zero, sub_self, zero_mul]
          simpa only [M_const, norm_zero] using (le_rfl : (0 : ℝ) ≤ 0)
      | succ m ih =>
          have hh : (fun w => C 0 (n + m.succ) a w - C 0 n a w) =
              Δ 0 (n + m) + (fun w => C 0 (n + m) a w - C 0 n a w) := by
            funext w
            change _ = (C 0 (n + m + 1) a w - C 0 (n + m) a w) + (C 0 (n + m) a w - C 0 n a w)
            abel
          rw [hh]
          calc
            _ ≤ M (Δ 0 (n + m)) + M (fun w => C 0 (n + m) a w - C 0 n a w) :=
              M_add (Δ_bound _ _).1 ((C_Lp _ _).sub (C_Lp _ _))
            _ ≤ r ^ (n + m) * D + (r ^ n - r ^ (n + m)) * (D / (1 - r)) :=
              add_le_add (Δ_bound _ _).2 ih
            _ = _ := by
              rw [show n + m.succ = (n + m) + 1 from rfl, pow_succ]
              field_simp [sub_ne_zero.mpr (ne_of_gt hrLt)]
              ring
    intro m
    exact (strong m).trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
      (div_nonneg hD (sub_nonneg.mpr hrLt.le)))
  have hr_summable : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_nonneg hrNonneg] using hrLt)
  have ae_summable (f : ℕ → Omega → SGDState d) (hf : ∀ n, MemLp (f n) q P)
      (L : ℝ) (hb : ∀ n, M (f n) ≤ r ^ n * L) :
      ∀ᵐ w ∂P, Summable (fun n => ‖f n w‖) := by
    have hmeas (n : ℕ) : AEMeasurable (fun w => ENNReal.ofReal ‖f n w‖) P := by
      have := (hf n).aestronglyMeasurable.aemeasurable
      fun_prop
    have he (n : ℕ) : (∫⁻ w, ENNReal.ofReal ‖f n w‖ ∂P) = eLpNorm (f n) 1 P := by
      simp only [eLpNorm_one_eq_lintegral_enorm, ofReal_norm]
    have hfin : (∫⁻ w, ∑' n, ENNReal.ofReal ‖f n w‖ ∂P) ≠ ⊤ := by
      rw [lintegral_tsum hmeas]
      refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum ?_) (hr_summable.mul_right L).tsum_ofReal_lt_top)
      intro n
      rw [he]
      exact (eLpNorm_le_eLpNorm_of_exponent_le hq (hf n).aestronglyMeasurable).trans
        (by rw [M_eq (hf n)]; exact ENNReal.ofReal_le_ofReal (hb n))
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hmeas) hfin] with w hw
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal (ne_of_lt hw)
  let BInf (w : Omega) := limUnder atTop (fun n : ℕ => C 0 n a w)
  have BInf_past : @Measurable Omega (SGDState d) past inferInstance BInf := by
    letI : MeasurableSpace Omega := past
    exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (C_past n 0 a).stronglyMeasurable)).measurable
  have BInf_ae : ∀ᵐ w ∂P, Tendsto (fun n : ℕ => C 0 n a w) atTop (𝓝 (BInf w)) := by
    filter_upwards [ae_summable (Δ 0) (fun n => (Δ_bound n 0).1) D (fun n => (Δ_bound n 0).2)] with w hw
    have hc : CauchySeq (fun n => C 0 n a w) := by
      apply cauchySeq_of_summable_dist
      have he (n : ℕ) : dist (C 0 n a w) (C 0 n.succ a w) = ‖Δ 0 n w‖ := by
        rw [dist_comm (C 0 n a w) (C 0 n.succ a w), dist_eq_norm]
      simpa only [he] using hw
    exact hc.tendsto_limUnder
  have BInf_meas : Measurable BInf := by
    refine BInf_past.mono ?_ le_rfl
    exact iSup_le (fun j => measurable_iff_comap_le.mp (hX j.val))
  have M_fatou (f : ℕ → Omega → SGDState d) (g : Omega → SGDState d)
      (hf : ∀ n, Measurable (f n)) (hg : Measurable g) (hLp : ∀ n, MemLp (f n) q P)
      (ht : ∀ᵐ w ∂P, Tendsto (fun n => f n w) atTop (𝓝 (g w)))
      (L : ℝ) (hL : 0 ≤ L) (hb : ∀ n, M (f n) ≤ L) : MemLp g q P ∧ M g ≤ L := by
    let H (z : SGDState d) := ENNReal.ofReal (‖z‖ ^ p)
    have hhc : Continuous H := ENNReal.continuous_ofReal.comp ((Real.continuous_rpow_const hp0.le).comp continuous_norm)
    have hl (n : ℕ) : (∫⁻ w, H (f n w) ∂P) ≤ ENNReal.ofReal (L ^ p) := by
      let I := ∫ w, ‖f n w‖ ^ p ∂P
      have hI : 0 ≤ I := integral_nonneg (fun _ => by positivity)
      have hi : I ≤ L ^ p := by
        have hh := Real.rpow_le_rpow (M_nonneg (f n)) (hb n) hp0.le
        change (I ^ (1 / p)) ^ p ≤ L ^ p at hh
        rwa [← Real.rpow_mul hI, one_div_mul_cancel hp0.ne', Real.rpow_one] at hh
      have he : (∫⁻ w, H (f n w) ∂P) = ENNReal.ofReal I :=
        (ofReal_integral_eq_lintegral_ofReal ((integrable_moment _ (hf n)).2 (hLp n))
          (Filter.Eventually.of_forall (fun _ => by positivity))).symm
      rw [he]
      exact ENNReal.ofReal_le_ofReal hi
    have ha : (fun w => liminf (fun n => H (f n w)) atTop) =ᶠ[ae P] fun w => H (g w) := by
      filter_upwards [ht] with w hw
      exact ((hhc.tendsto (g w)).comp hw).liminf_eq
    have hlim : liminf (fun n => ∫⁻ w, H (f n w) ∂P) atTop ≤ ENNReal.ofReal (L ^ p) := by
      refine liminf_le_of_le (show IsBoundedUnder (· ≥ ·) atTop (fun n => ∫⁻ w, H (f n w) ∂P) from
        ⟨0, Filter.Eventually.of_forall (fun _ => bot_le)⟩) ?_
      intro b hb'
      obtain ⟨n, hn⟩ := hb'.exists
      exact hn.trans (hl n)
    have hgi : (∫⁻ w, H (g w) ∂P) ≤ ENNReal.ofReal (L ^ p) := by
      rw [← lintegral_congr_ae ha]
      exact (lintegral_liminf_le (fun n => hhc.measurable.comp (hf n))).trans hlim
    have hint : Integrable (fun w => ‖g w‖ ^ p) P := by
      have hh := (integrable_toReal_iff (hhc.measurable.comp hg).aemeasurable
        (Filter.Eventually.of_forall (fun w => show H (g w) ≠ ⊤ by simp [H]))).2
          (ne_of_lt (lt_of_le_of_lt hgi ENNReal.ofReal_lt_top))
      simpa only [H, Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hh
    refine ⟨(integrable_moment _ hg).1 hint, ?_⟩
    have he : (∫⁻ w, H (g w) ∂P) = ENNReal.ofReal (∫ w, ‖g w‖ ^ p ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall (fun _ => by positivity))).symm
    rw [he, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hL _)] at hgi
    calc
      M g ≤ (L ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg (fun _ => by positivity)) hgi (by positivity)
      _ = L := by rw [← Real.rpow_mul hL, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hD : 0 ≤ D := M_nonneg _
  have hgeom : 0 ≤ D / (1 - r) := div_nonneg hD (sub_nonneg.mpr hrLt.le)
  have C_limit (n : ℕ) : MemLp (fun w => BInf w - C 0 n a w) q P ∧
      M (fun w => BInf w - C 0 n a w) ≤ r ^ n * (D / (1 - r)) := by
    refine M_fatou (fun m w => C 0 (n + m) a w - C 0 n a w) _
      (fun m => (C_measurable (n + m) 0 a).sub (C_measurable n 0 a))
      (BInf_meas.sub (C_measurable n 0 a)) (fun m => (C_Lp (n + m) a).sub (C_Lp n a))
      ?_ _ (mul_nonneg (pow_nonneg hrNonneg n) hgeom) (C_finite n)
    filter_upwards [BInf_ae] with w hw
    have ht : Tendsto (fun m : ℕ => n + m) atTop atTop := by
      simpa only [Nat.add_comm n] using Filter.tendsto_add_atTop_nat n
    exact (hw.comp ht).sub_const (C 0 n a w)
  have hcenter : MemLp (fun w => BInf w - a) q P ∧ M (fun w => BInf w - a) ≤ D / (1 - r) := by
    simpa only [C_zero, pow_zero, one_mul] using C_limit 0
  have hBInfLp : MemLp BInf q P := by
    convert hcenter.1.add (memLp_const a) using 1
    funext w
    change BInf w = BInf w - a + a
    abel
  have B_bound (u : SGDState d) (n : ℕ) : M (fun w => C 0 n u w - BInf w) ≤
      r ^ n * (‖u - a‖ + D / (1 - r)) := by
    have he : (fun w => C 0 n u w - BInf w) =
        (fun w => C 0 n u w - C 0 n a w) + (fun w => C 0 n a w - BInf w) := by
      funext w
      change _ = (C 0 n u w - C 0 n a w) + (C 0 n a w - BInf w)
      abel
    have hs : M (fun w => C 0 n a w - BInf w) = M (fun w => BInf w - C 0 n a w) := by
      simp only [M, sgdMomentNorm, norm_sub_rev (C 0 n a _) (BInf _)]
    rw [he]
    calc
      _ ≤ M (fun w => C 0 n u w - C 0 n a w) + M (fun w => C 0 n a w - BInf w) :=
        M_add (C_pair u a n 0).1 ((C_Lp n a).sub hBInfLp)
      _ ≤ r ^ n * ‖u - a‖ + r ^ n * (D / (1 - r)) := by
        rw [hs]
        exact add_le_add (C_pair u a n 0).2 (C_limit n).2
      _ = _ := by rw [mul_add]
  have B_ae (u : SGDState d) : ∀ᵐ w ∂P, Tendsto (fun n => C 0 n u w) atTop (𝓝 (BInf w)) := by
    filter_upwards [BInf_ae, ae_summable (fun n w => C 0 n u w - C 0 n a w)
      (fun n => (C_pair u a n 0).1) ‖u - a‖ (fun n => (C_pair u a n 0).2)] with w hw hs
    have hz := (tendsto_zero_iff_norm_tendsto_zero).2 hs.tendsto_atTop_zero
    have ht := hz.add hw
    rw [zero_add] at ht
    convert ht using 1
    funext n
    exact (sub_add_cancel (C 0 n u w) (C 0 n a w)).symm
  have B_moment (u : SGDState d) : Tendsto (fun n => M (fun w => C 0 n u w - BInf w)) atTop (𝓝 0) := by
    have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one hrNonneg hrLt).mul_const (‖u - a‖ + D / (1 - r))
    rw [zero_mul] at hr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
      (fun n => M_nonneg _) (B_bound u)
  have hB (n : ℕ) (u : SGDState d) (w : Omega) :
      (List.range n).foldr (fun j z => F (z, X (-(j : ℤ)) w)) u = C 0 n u w := by
    have haux (l : List ℕ) :
        (l.flatMap (fun j : ℕ => [(j : ℤ)])).foldr (fun j z => F (z, X (-j) w)) u =
          l.foldr (fun j z => F (z, X (-(j : ℤ)) w)) u (α := ℤ) := by
      rfl
    change ((List.range n).flatMap (fun j : ℕ => [(j : ℤ)])).foldr
      (fun j z => F (z, X (-j) w)) u = C 0 n u w
    simp only [C, Nat.cast_zero, zero_add]
    generalize List.range n = l
    induction l with
    | nil => rfl
    | cons j l ih =>
        change F (List.foldr (fun i z => F (z, X (-i) w)) u
          (l.flatMap (fun i : ℕ => [(i : ℤ)])), X (-(j : ℤ)) w) =
          F (l.foldr (fun (i : ℕ) z => F (z, X (-(i : ℤ)) w)) u, X (-(j : ℤ)) w)
        rw [ih]
  refine ⟨BInf, BInf_past, hBInfLp, hcenter.2, ?_⟩
  intro u
  simp only [hB]
  exact ⟨B_ae u, fun n => C_Lp n u, B_moment u, fun n _ => B_bound u n⟩
  /- @proof-region region.external.19c3578cc9bf4e184bceadb8fc5f73a4 end -/

end Statlib.Imported

