import Lean
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Vocabulary
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.Base
import ProverJobs.job_paper_d580405c9d8446b2b739fbd63d9071e1.ProvedNodes.Node_1963753416_3dad54b6_c3f34cf4

namespace PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1
open Proposition1

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Proposition1 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Proposition1))
open _root_.PaperProofTasks.job_paper_d580405c9d8446b2b739fbd63d9071e1.Statlib.Imported.Proposition1

set_option autoImplicit false in
theorem logistic_shell_average_7863b466 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m r : ℕ) (hm : 0 < m) (u : Fin m → Fin r → ℝ)
    (hu : ∀ j : Fin m, ‖(EuclideanSpace.equiv (Fin r) ℝ).symm (u j)‖ = 1)
    (V : Ω → Support r) (hV : Measurable V)
    (delta kap C0 : ℝ) (hdelta : 0 ≤ delta) (hkap : 1 ≤ kap) (hC0 : 0 < C0)
    (hShell :
      let A : (Fin m → ℝ) → ℝ → Set (Support r) :=
        fun b w => {x | ∀ j : Fin m,
          (∑ k : Fin r, u j k * EuclideanSpace.equiv (Fin r) ℝ x k) ≤ b j + w}
      ∀ (b : Fin m → ℝ) (w : ℝ), 0 < w →
        P.real {omega : Ω | V omega ∈ A b w \ A b (-w)} ≤ C0 * kap * (w + delta))
    (a : Fin m → ℝ) (h : ℝ) (hh : 0 < h) (hdh : delta ≤ h),
    let F : Support r → ℝ := fun x =>
      (1 + ∑ j : Fin m,
        Real.exp (((∑ k : Fin r, u j k * EuclideanSpace.equiv (Fin r) ℝ x k) - a j) / h))⁻¹
    (∫ omega, F (V omega) * (1 - F (V omega)) ∂P) ≤ Real.exp 1 * C0 * kap * h := by
  /- @proof-region region.target-node.session.c993785ef9dcb732 begin -/
  classical
  intro Ω _ P _ m r hm u hu V hV delta kap C0 hdelta hkap hC0 hShell a h hh hdh
  let L (j : Fin m) (x : Support r) : ℝ :=
    ∑ k : Fin r, u j k * EuclideanSpace.equiv (Fin r) ℝ x k
  let G (w : ℝ) (x : Support r) : ℝ :=
    (1 + ∑ j : Fin m, Real.exp ((L j x - a j - w) / h))⁻¹
  have hL (j : Fin m) : Measurable (L j) := by
    apply Finset.measurable_sum
    intro k _
    exact measurable_const.mul ((continuous_apply k).comp
      (EuclideanSpace.equiv (Fin r) ℝ).continuous).measurable
  have hG (w : ℝ) : Measurable (G w) := by
    apply Measurable.inv
    refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
    exact Real.measurable_exp.comp (((hL j).sub_const _).sub_const _ |>.div_const _)
  have hGrange (w : ℝ) (x : Support r) : G w x ∈ Set.Icc (0 : ℝ) 1 := by
    have ht : 0 ≤ ∑ j : Fin m, Real.exp ((L j x - a j - w) / h) := by positivity
    have hb : 1 ≤ 1 + ∑ j : Fin m, Real.exp ((L j x - a j - w) / h) := by linarith
    exact ⟨by unfold G; positivity, by unfold G; exact inv_le_one_of_one_le₀ hb⟩
  have hfold (x : Support r) :
      G 0 x * (1 - G 0 x) ≤ (Real.exp 1 / 2) * (G h x - G (-h) x) := by
    let t : ℝ := ∑ j : Fin m, Real.exp ((L j x - a j) / h)
    let e : ℝ := Real.exp 1
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have he : 2 ≤ e := by
      dsimp [e]
      linarith [Real.add_one_le_exp 1]
    have he0 : 0 < e := by linarith
    have hz : G 0 x = (1 + t)⁻¹ := by simp [G, t]
    have hp : G h x = e / (e + t) := by
      have hex (j : Fin m) : (L j x - a j - h) / h = (L j x - a j) / h + (-1) := by
        field_simp [ne_of_gt hh]
        <;> ring
      simp only [G, hex, Real.exp_add, Real.exp_neg, ← Finset.sum_mul]
      change (1 + t * e⁻¹)⁻¹ = e / (e + t)
      have h1 : 0 < 1 + t * e⁻¹ := by positivity
      have h2 : 0 < e + t := by positivity
      field_simp [ne_of_gt he0, ne_of_gt h1, ne_of_gt h2] <;> ring
    have hn : G (-h) x = (1 + e * t)⁻¹ := by
      have hex (j : Fin m) : (L j x - a j - -h) / h = 1 + (L j x - a j) / h := by
        field_simp [ne_of_gt hh]
        <;> ring
      simp only [G, hex, Real.exp_add, Finset.mul_sum, e, t]
    have hb : (e + t) * (1 + e * t) ≤ (e ^ 2 - 1) * (1 + t)^2 := by
      have h₀ : e ≤ e ^ 2 - 1 := by nlinarith [sq_nonneg (e - 2)]
      have h₁ : 1 + e ^ 2 ≤ 2 * (e ^ 2 - 1) := by nlinarith [sq_nonneg (e - 2)]
      calc
        _ = e + (1 + e ^ 2) * t + e * t^2 := by ring
        _ ≤ (e ^ 2 - 1) + (2 * (e ^ 2 - 1)) * t + (e ^ 2 - 1) * t^2 :=
          add_le_add (add_le_add h₀ (mul_le_mul_of_nonneg_right h₁ ht))
            (mul_le_mul_of_nonneg_right h₀ (sq_nonneg t))
        _ = _ := by ring
    have hA : 0 < 1 + t := by positivity
    have hB : 0 < e + t := by positivity
    have hD : 0 < 1 + e * t := by positivity
    have hl : (1 + t)⁻¹ * (1 - (1 + t)⁻¹) = t / (1 + t)^2 := by
      field_simp [ne_of_gt hA] <;> ring
    have hr : e / (e + t) - (1 + e * t)⁻¹ =
        ((e^2 - 1) * t) / ((e + t) * (1 + e*t)) := by
      field_simp [ne_of_gt hB, ne_of_gt hD] <;> ring
    have hw : 0 ≤ ((e^2 - 1) * t) / ((e + t) * (1 + e*t)) := by
      have : 0 ≤ e^2 - 1 := by nlinarith [sq_nonneg (e - 2)]
      positivity
    rw [hz, hp, hn, hl, hr]
    calc
      _ ≤ ((e^2 - 1) * t) / ((e + t) * (1 + e*t)) := by
        apply (div_le_div_iff₀ (by positivity) (mul_pos hB hD)).mpr
        calc
          _ ≤ t * ((e ^ 2 - 1) * (1 + t)^2) := mul_le_mul_of_nonneg_left hb ht
          _ = _ := by ring
      _ ≤ (Real.exp 1 / 2) * _ := by
        have hhalf : 1 ≤ Real.exp 1 / 2 := by change 1 ≤ e / 2; linarith
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hhalf hw
  have hdiff : (∫ ω, G h (V ω) - G (-h) (V ω) ∂P) ≤ C0 * kap * (h + delta) := by
    let T := Fin (m + 1) → ℝ
    let μ : Measure ℝ := expMeasure 1
    letI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure (by norm_num)
    let Q : Measure T := Measure.pi (fun _ : Fin (m + 1) => μ)
    letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
    let shock (j : Fin (m + 1)) (s : T) : ℝ := s j
    have hshock (j : Fin (m + 1)) : Measurable (shock j) := measurable_pi_apply j
    have hmap (j : Fin (m + 1)) : Measure.map (shock j) Q = expMeasure 1 := by
      change Measure.map (Function.eval j) (Measure.pi (fun _ : Fin (m + 1) => μ)) = μ
      rw [Measure.pi_map_eval]
      simp
    have hind : iIndepFun shock Q := by
      apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hshock j).aemeasurable)).mpr
      simp only [hmap]
      change Measure.map id Q = Q
      simp
    let b (s : T) (j : Fin m) : ℝ := a j + h * (Real.log (shock j.succ s) - Real.log (shock 0 s))
    have hb (j : Fin m) : Measurable (fun s => b s j) :=
      measurable_const.add (measurable_const.mul
        ((Real.measurable_log.comp (hshock j.succ)).sub (Real.measurable_log.comp (hshock 0))))
    let A (w : ℝ) : Set (Ω × T) := {z | ∀ j, L j (V z.1) ≤ b z.2 j + w}
    have hA (w : ℝ) : MeasurableSet (A w) := by
      change MeasurableSet {z : Ω × T | ∀ j : Fin m, L j (V z.1) ≤ b z.2 j + w}
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        ((hL j).comp (hV.comp measurable_fst)) (((hb j).comp measurable_snd).add_const w)
    have hrepr (w : ℝ) (ω : Ω) : G w (V ω) = Q.real (Prod.mk ω ⁻¹' A w) := by
      let score : Fin (m+1) → ℝ := Fin.cases 0 (fun j => (L j (V ω) - a j - w) / h)
      have hscore0 : score 0 = 0 := rfl
      have hscores (j : Fin m) : score j.succ = (L j (V ω) - a j - w) / h := by
        simp [score]
      have hsoft := (statopia_math_node_1963753416_3dad54b6 Q).1 m hm score shock hshock hind hmap 0
      rw [Fin.sum_univ_succ] at hsoft
      simp only [hscore0, Real.exp_zero, hscores, one_div] at hsoft
      unfold G
      rw [← hsoft]
      congr 1
      ext s
      change (∀ j : Fin (m+1), score j - Real.log (shock j s) ≤ 0 - Real.log (shock 0 s)) ↔
        (∀ j : Fin m, L j (V ω) ≤ b s j + w)
      constructor
      · intro hs j
        specialize hs j.succ
        rw [hscores] at hs
        have hle : (L j (V ω) - a j - w) / h ≤ Real.log (shock j.succ s) - Real.log (shock 0 s) := by
          linarith
        have hh' := (div_le_iff₀ hh).mp hle
        dsimp [b]
        linarith
      · intro hs i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [hscore0]
        · rw [hscores]
          have hs' := hs j
          dsimp [b] at hs'
          have hle : (L j (V ω) - a j - w) / h ≤ Real.log (shock j.succ s) - Real.log (shock 0 s) := by
            apply (div_le_iff₀ hh).mpr
            linarith
          linarith
    let D : Set (Ω × T) := A h \ A (-h)
    have hD : MeasurableSet D := (hA h).diff (hA (-h))
    have hsub : A (-h) ⊆ A h := by
      intro z hz
      change ∀ j, L j (V z.1) ≤ b z.2 j + h
      change ∀ j, L j (V z.1) ≤ b z.2 j + -h at hz
      intro j
      exact (hz j).trans (by linarith)
    let I : (Ω × T) → ℝ := D.indicator (fun _ => 1)
    have hI : Integrable I (P.prod Q) := (integrable_const (1 : ℝ)).indicator hD
    have hleft (ω : Ω) : (∫ s, I (ω, s) ∂Q) = G h (V ω) - G (-h) (V ω) := by
      let S (w : ℝ) : Set T := Prod.mk ω ⁻¹' A w
      have hS (w : ℝ) : MeasurableSet (S w) := (hA w).preimage measurable_prodMk_left
      let J (w : ℝ) : T → ℝ := (S w).indicator (fun _ => 1)
      have hJ (w : ℝ) : Integrable (J w) Q := (integrable_const (1 : ℝ)).indicator (hS w)
      have heq (s : T) : I (ω, s) = J h s - J (-h) s := by
        by_cases hs : (ω, s) ∈ A h <;> by_cases ht : (ω, s) ∈ A (-h)
        · simp [I, D, J, S, hs, ht]
        · simp [I, D, J, S, hs, ht]
        · exact (hs (hsub ht)).elim
        · simp [I, D, J, S, hs, ht]
      simp only [heq]
      rw [integral_sub (hJ h) (hJ (-h))]
      have hInt (w : ℝ) : (∫ s, J w s ∂Q) = G w (V ω) := by
        change (∫ s, (S w).indicator (fun _ => (1 : ℝ)) s ∂Q) = _
        rw [integral_indicator (hS w), setIntegral_const, hrepr w ω]
        simp [S]
      rw [hInt h, hInt (-h)]
    have hright (s : T) : (∫ ω, I (ω, s) ∂P) ≤ C0 * kap * (h + delta) := by
      let S : Set Ω := (fun ω => (ω, s)) ⁻¹' D
      have hS : MeasurableSet S := hD.preimage measurable_prodMk_right
      have heq (ω : Ω) : I (ω, s) = S.indicator (fun _ => (1 : ℝ)) ω := by
        by_cases hs : (ω, s) ∈ D <;> simp [I, S, hs]
      simp only [heq]
      rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]
      exact hShell (b s) h hh
    calc
      _ = ∫ ω, ∫ s, I (ω, s) ∂Q ∂P := by simp only [hleft]
      _ = ∫ z, I z ∂(P.prod Q) := (integral_prod I hI).symm
      _ = ∫ s, ∫ ω, I (ω, s) ∂P ∂Q := integral_prod_symm I hI
      _ ≤ ∫ _s, C0 * kap * (h + delta) ∂Q :=
        integral_mono hI.integral_prod_right (integrable_const _) hright
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  have hIF (w : ℝ) : Integrable (fun ω => G w (V ω)) P := by
    have hb : ∀ᵐ ω ∂P, ‖G w (V ω)‖ ≤ (1 : ℝ) :=
      Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hGrange w (V ω)).1]
        exact (hGrange w (V ω)).2
    simpa only [mul_one] using (integrable_const (μ := P) (1 : ℝ)).bdd_mul'
      ((hG w).comp hV).aestronglyMeasurable hb
  have hIG : Integrable (fun ω => G 0 (V ω) * (1 - G 0 (V ω))) P := by
    refine ((integrable_const (μ := P) (1 : ℝ)).sub (hIF 0)).bdd_mul' (c := 1)
      ((hG 0).comp hV).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hGrange 0 (V ω)).1]
      exact (hGrange 0 (V ω)).2
  have hmono := integral_mono_ae hIG (((hIF h).sub (hIF (-h))).const_mul (Real.exp 1 / 2))
    (Filter.Eventually.of_forall fun ω => hfold (V ω))
  simp only [integral_const_mul] at hmono
  have hlast : (Real.exp 1 / 2) * (C0 * kap * (h + delta)) ≤ Real.exp 1 * C0 * kap * h := by
    have hK : 0 ≤ Real.exp 1 * C0 * kap := by positivity
    calc
      _ = (Real.exp 1 * C0 * kap) * ((h + delta) / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hK
  have hfin := hmono.trans ((mul_le_mul_of_nonneg_left hdiff (by positivity)).trans hlast)
  simpa only [G, L, sub_zero] using hfin
  /- @proof-region region.target-node.session.c993785ef9dcb732 end -/

end

end Statlib.Imported

