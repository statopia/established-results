import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base

namespace PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
universe u v

set_option autoImplicit false in
theorem logistic_expectation_from_shell_68762163 : ∀ {T : Type*} [MeasurableSpace T] (Q : Measure T) [IsProbabilityMeasure Q]
    (m : ℕ) (hm : 0 < m) (ell : ℝ) (hell : 0 < ell)
    (A : T → Fin m → ℝ) (hA : Measurable A),
    let M : (Fin m → ℝ) → ℝ := fun x => ⨆ j : Fin m, x j
    let F : (Fin m → ℝ) → ℝ := fun x => (1 + ∑ j : Fin m, Real.exp (x j / ell))⁻¹
    let w : (Fin m → ℝ) → ℝ := fun x =>
      ∑ j : Fin m, F x ^ (2 : ℕ) * Real.exp (x j / ell) / ell
    (∀ x : Fin m → ℝ, F x = Q.real {u : T | M (x - A u) ≤ 0}) →
    (∀ (mu : Measure (Fin m → ℝ)) [IsProbabilityMeasure mu] (D : ℝ),
      0 ≤ D →
      (∀ (z : Fin m → ℝ) (lo hi : ℝ), lo ≤ hi →
        mu.real {x : Fin m → ℝ | M (x + z) ∈ Set.Icc lo hi} ≤ D * (hi - lo)) →
      ∀ z : Fin m → ℝ, (∫ x, w (x + z) ∂mu) ≤ 2 * D) ∧
    (∀ {S : Type*} [MeasurableSpace S] (nu : Measure S) [IsProbabilityMeasure nu]
        (X Y : S → Fin m → ℝ) (a D : ℝ),
      Measurable X → Measurable Y → 0 ≤ a → 0 ≤ D →
      (∀ᵐ s ∂nu, ‖Y s - X s‖ ≤ a) →
      (∀ z : Fin m → ℝ, nu.real {s : S | M (X s + z) ∈ Set.Icc (-a) a} ≤ D) →
      ∀ z : Fin m → ℝ, (∫ s, |F (Y s + z) - F (X s + z)| ∂nu) ≤ D) := by
  /- @proof-region region.target-node.session.451b48a91ddcc21d begin -/
  intro T _ Q _ m hm ell hell A hA M F w hrepr
  let E := Fin m → ℝ
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hM : Measurable M := Measurable.iSup fun j => measurable_pi_apply j
  have hMle (x : E) (c : ℝ) : M x ≤ c ↔ ∀ j, x j ≤ c := by
    exact ⟨fun h j => (Finite.le_ciSup x j).trans h, ciSup_le⟩
  have hcompare (x y : E) (b : ℝ) (h : ∀ j, y j ≤ x j + b) : M y ≤ M x + b := by
    apply (hMle y _).2
    intro j
    have hj : x j ≤ M x := Finite.le_ciSup x j
    linarith [h j]
  let ind (P : Set T) : T → ℝ := P.indicator (fun _ => 1)
  have hind (P : Set T) (x : T) : ‖ind P x‖ ≤ 1 := by
    by_cases hx : x ∈ P <;> simp [ind, hx]
  have hint (P : Set T) (hP : MeasurableSet P) : Integrable (ind P) Q :=
    Integrable.of_bound (measurable_const.indicator hP).aestronglyMeasurable 1
      (Filter.Eventually.of_forall (hind P))
  let event (x : E) : Set T := {u | M (x - A u) ≤ 0}
  have hevent (x : E) : MeasurableSet (event x) :=
    measurableSet_le (hM.comp (measurable_const.sub hA)) measurable_const
  have hFrepr (x : E) : F x = ∫ u, ind (event x) u ∂Q := by
    simpa [ind, integral_indicator_const (1 : ℝ) (hevent x)] using hrepr x
  have hpoint (x y : E) (lo hi : ℝ)
      (h : ∀ u, (u ∈ event y ↔ u ∈ event x) ∨ M (x - A u) ∈ Set.Icc lo hi) :
      |F y - F x| ≤ ∫ u, ind {v | M (x - A v) ∈ Set.Icc lo hi} u ∂Q := by
    let P : Set T := {v | M (x - A v) ∈ Set.Icc lo hi}
    have hP : MeasurableSet P := (hM.comp (measurable_const.sub hA)) measurableSet_Icc
    rw [hFrepr y, hFrepr x, ← integral_sub (hint _ (hevent y)) (hint _ (hevent x)),
      ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono ((hint _ (hevent y)).sub (hint _ (hevent x))).norm (hint P hP)
    intro u
    change ‖ind (event y) u - ind (event x) u‖ ≤ ind P u
    have hnon : 0 ≤ ind P u := by
      by_cases hu : u ∈ P <;> simp [ind, hu]
    rcases h u with hu | hu
    · by_cases hx : u ∈ event x
      · simp [ind, hx, hu.mpr hx, hnon]
      · have hy : u ∉ event y := fun h' => hx (hu.mp h')
        simp [ind, hx, hy, hnon]
    · change u ∈ P at hu
      by_cases hx : u ∈ event x <;> by_cases hy : u ∈ event y <;>
        norm_num [ind, hx, hy, hu]
  let Z (x : E) : ℝ := ∑ j : Fin m, Real.exp (x j / ell)
  have hZ : Measurable Z := Finset.measurable_sum _ fun j _ =>
    (((measurable_pi_apply j) : Measurable (fun x : E => x j)).div_const ell).exp
  have hZnon (x : E) : 0 ≤ Z x := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hF : Measurable F := (measurable_const.add hZ).inv
  have hFbounds (x : E) : 0 ≤ F x ∧ F x ≤ 1 := by
    change 0 ≤ (1 + Z x)⁻¹ ∧ (1 + Z x)⁻¹ ≤ 1
    have hx := hZnon x
    have hp : 0 < 1 + Z x := by linarith
    exact ⟨by positivity, (inv_le_one₀ hp).2 (by linarith)⟩
  have hwform (x : E) : w x = F x ^ 2 * Z x / ell := by
    change (∑ j : Fin m, F x ^ 2 * Real.exp (x j / ell) / ell) = _
    rw [← Finset.sum_div, ← Finset.mul_sum]
  have hw : Measurable w := by
    rw [show w = (fun x => F x ^ 2 * Z x / ell) from funext hwform]
    exact ((hF.pow_const 2).mul hZ).div_const ell
  have hwbounds (x : E) : 0 ≤ w x ∧ w x ≤ ell⁻¹ := by
    have hx := hZnon x
    have hp : 0 < 1 + Z x := by linarith
    rw [hwform]
    refine ⟨by positivity, ?_⟩
    rw [← one_div, div_le_div_iff_of_pos_right hell]
    change ((1 + Z x)⁻¹) ^ 2 * Z x ≤ 1
    rw [← one_div, div_pow, one_pow, div_mul_eq_mul_div, one_mul,
      div_le_one (by positivity : 0 < (1 + Z x) ^ 2)]
    nlinarith [sq_nonneg (Z x)]
  let shift : E := fun _ => ell
  have hstep (x : E) : ell / 2 * w x ≤ F x - F (x + shift) := by
    let k := Real.exp 1
    let B := Z x
    have hk : 2 ≤ k := by norm_num [k] at ⊢; linarith [Real.add_one_le_exp 1]
    have hkpos : 0 < k := Real.exp_pos _
    have hB : 0 ≤ B := hZnon x
    have hb : 0 < 1 + B := by positivity
    have hkb : 0 < 1 + k * B := by positivity
    have hshift : Z (x + shift) = k * B := by
      change (∑ j : Fin m, Real.exp ((x j + ell) / ell)) = k * B
      change _ = k * ∑ j : Fin m, Real.exp (x j / ell)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [add_div, div_self hell.ne', Real.exp_add]
      exact mul_comm _ _
    rw [hwform]
    change ell / 2 * (((1 + B)⁻¹) ^ 2 * B / ell) ≤
      (1 + B)⁻¹ - (1 + Z (x + shift))⁻¹
    rw [hshift]
    have hleft : ell / 2 * (((1 + B)⁻¹) ^ 2 * B / ell) = B / (2 * (1 + B) ^ 2) := by
      field_simp [hell.ne', hb.ne']
    have hright : (1 + B)⁻¹ - (1 + k * B)⁻¹ = (k - 1) * B / ((1 + B) * (1 + k * B)) := by
      field_simp [hb.ne', hkb.ne']
      ring
    rw [hleft, hright, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk2 : 0 ≤ k - 2 := sub_nonneg.mpr hk
    have hprod : 0 ≤ B * (1 + B) * ((k - 2) * (2 + B) + 1) := by positivity
    linarith only [show (k - 1) * B * (2 * (1 + B) ^ 2) - B * ((1 + B) * (1 + k * B)) =
        B * (1 + B) * ((k - 2) * (2 + B) + 1) by ring, hprod]
  have hagree (x y : E) (u : T) (lo hi : ℝ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi)
      (h₁ : M (y - A u) ≤ M (x - A u) - lo)
      (h₂ : M (x - A u) ≤ M (y - A u) + hi) :
      (u ∈ event y ↔ u ∈ event x) ∨ M (x - A u) ∈ Set.Icc lo hi := by
    by_cases hmem : M (x - A u) ∈ Set.Icc lo hi
    · exact Or.inr hmem
    · left
      change (M (y - A u) ≤ 0 ↔ M (x - A u) ≤ 0)
      change ¬ (lo ≤ M (x - A u) ∧ M (x - A u) ≤ hi) at hmem
      constructor
      · intro hy
        by_contra! hx
        exact hmem ⟨by linarith, by linarith⟩
      · intro hx
        by_contra! hy
        exact hmem ⟨by linarith, by linarith⟩
  constructor
  case' left =>
    intro rho _ D _ hshell z
    let S := E
    let V : S → E := fun x => x + z
    let lo := -ell
    let hi : ℝ := 0
    let C := D * ell
    have hV : Measurable V := measurable_id.add measurable_const
    have hsections (u : T) : rho.real {s | M (V s - A u) ∈ Set.Icc lo hi} ≤ C := by
      simpa only [V, lo, hi, C, zero_sub, neg_neg, sub_eq_add_neg, add_assoc, zero_add] using
        hshell (z - A u) (-ell) 0 (by linarith)
    suffices hKout :
        Integrable (fun s => ∫ u, ind {v | M (V s - A v) ∈ Set.Icc lo hi} u ∂Q) rho ∧
        (∫ s, ∫ u, ind {v | M (V s - A v) ∈ Set.Icc lo hi} u ∂Q ∂rho) ≤ C by
      have hwi : Integrable (fun s => w (V s)) rho := by
        apply Integrable.of_bound (hw.comp hV).aestronglyMeasurable ell⁻¹
        apply Filter.Eventually.of_forall
        intro s
        change ‖w (V s)‖ ≤ ell⁻¹
        rw [Real.norm_eq_abs, abs_of_nonneg (hwbounds (V s)).1]
        exact (hwbounds (V s)).2
      have hscaled : (ell / 2) * (∫ s, w (V s) ∂rho) ≤ C := by
        rw [← integral_const_mul]
        refine (integral_mono (hwi.const_mul _) hKout.1 ?_).trans hKout.2
        intro s
        refine (hstep (V s)).trans ((le_abs_self _).trans ?_)
        rw [abs_sub_comm]
        apply hpoint (V s) (V s + shift) lo hi
        intro u
        apply hagree _ _ _ _ _ (show lo ≤ 0 by dsimp [lo]; linarith) (show 0 ≤ hi by rfl)
        · have hs : M (V s + shift - A u) ≤ M (V s - A u) + ell := by
            apply hcompare
            intro j
            change V s j + ell - A u j ≤ V s j - A u j + ell
            linarith
          simpa [lo] using hs
        · have hs : M (V s - A u) ≤ M (V s + shift - A u) + 0 := by
            apply hcompare
            intro j
            change V s j - A u j ≤ V s j + ell - A u j + 0
            linarith
          exact hs
      apply le_of_mul_le_mul_left _ (show 0 < ell / 2 by positivity)
      change ell / 2 * (∫ s, w (V s) ∂rho) ≤ ell / 2 * (2 * D)
      calc
        _ ≤ C := hscaled
        _ = _ := by dsimp [C]; ring
  case' right =>
    intro S _ rho _ X Y a D hX hY ha _ hXY hshell z
    let V : S → E := fun s => X s + z
    let W : S → E := fun s => Y s + z
    let lo := -a
    let hi := a
    let C := D
    have hV : Measurable V := hX.add measurable_const
    have hW : Measurable W := hY.add measurable_const
    have hsections (u : T) : rho.real {s | M (V s - A u) ∈ Set.Icc lo hi} ≤ C := by
      simpa only [V, lo, hi, C, sub_eq_add_neg, add_assoc] using hshell (z - A u)
    suffices hKout :
        Integrable (fun s => ∫ u, ind {v | M (V s - A v) ∈ Set.Icc lo hi} u ∂Q) rho ∧
        (∫ s, ∫ u, ind {v | M (V s - A v) ∈ Set.Icc lo hi} u ∂Q ∂rho) ≤ C by
      have hdist : Integrable (fun s => |F (W s) - F (V s)|) rho := by
        apply Integrable.of_bound (((hF.comp hW).sub (hF.comp hV)).abs.aestronglyMeasurable) 1
        apply Filter.Eventually.of_forall
        intro s
        change ‖|F (W s) - F (V s)|‖ ≤ 1
        rw [Real.norm_eq_abs, abs_abs, abs_le]
        constructor <;> linarith [(hFbounds (W s)).1, (hFbounds (W s)).2,
          (hFbounds (V s)).1, (hFbounds (V s)).2]
      refine (integral_mono_ae hdist hKout.1 ?_).trans hKout.2
      filter_upwards [hXY] with s hs
      change |F (W s) - F (V s)| ≤ _
      apply hpoint (V s) (W s) lo hi
      intro u
      have hcoord := (pi_norm_le_iff_of_nonneg ha).1 hs
      have hc (j : Fin m) : -a ≤ Y s j - X s j ∧ Y s j - X s j ≤ a := by
        apply abs_le.mp
        simpa only [Real.norm_eq_abs] using hcoord j
      apply hagree _ _ _ _ _ (show lo ≤ 0 by dsimp [lo]; linarith) ha
      · rw [show lo = -a from rfl, sub_neg_eq_add]
        apply hcompare
        intro j
        change Y s j + z j - A u j ≤ X s j + z j - A u j + a
        linarith [(hc j).2]
      · apply hcompare
        intro j
        change X s j + z j - A u j ≤ Y s j + z j - A u j + a
        linarith [(hc j).1]
  all_goals
    let P : Set (S × T) := {p | M (V p.1 - A p.2) ∈ Set.Icc lo hi}
    let K := P.indicator (fun _ => (1 : ℝ))
    have hP : MeasurableSet P :=
      (hM.comp ((hV.comp measurable_fst).sub (hA.comp measurable_snd))) measurableSet_Icc
    have hK : Integrable K (rho.prod Q) := by
      apply Integrable.of_bound (measurable_const.indicator hP).aestronglyMeasurable 1
      apply Filter.Eventually.of_forall
      intro p
      by_cases hp : p ∈ P <;> simp [hp]
    refine ⟨hK.integral_prod_left, ?_⟩
    calc
      (∫ s, ∫ u, K (s, u) ∂Q ∂rho) = ∫ u, ∫ s, K (s, u) ∂rho ∂Q := integral_integral_swap hK
      _ ≤ ∫ _u, C ∂Q := by
        apply integral_mono hK.integral_prod_right (integrable_const _)
        intro u
        have hmemb : MeasurableSet {s | M (V s - A u) ∈ Set.Icc lo hi} :=
          (hM.comp (hV.sub measurable_const)) measurableSet_Icc
        change (∫ s, Set.indicator {s | M (V s - A u) ∈ Set.Icc lo hi}
          (fun _ => (1 : ℝ)) s ∂rho) ≤ C
        rw [integral_indicator_const (1 : ℝ) hmemb]
        simpa using hsections u
      _ = C := by simp [integral_const]
  /- @proof-region region.target-node.session.451b48a91ddcc21d end -/

end Statlib.Imported

