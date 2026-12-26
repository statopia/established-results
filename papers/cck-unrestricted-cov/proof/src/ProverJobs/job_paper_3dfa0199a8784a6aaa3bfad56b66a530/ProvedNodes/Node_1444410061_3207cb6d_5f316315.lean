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
theorem bounded_sum_maximum_shell_3207cb6d : ∀ {S : Type*} [MeasurableSpace S] (mu : Measure S) [IsProbabilityMeasure mu]
    {n d : ℕ} (hd : 0 < d) (X : Fin n → S → Fin d → ℝ)
    (a v : ℝ) (ha : 0 ≤ a) (hv : 0 < v)
    (hMeas : ∀ i : Fin n, Measurable (X i))
    (hIndep : iIndepFun X mu)
    (hCenter : ∀ i : Fin n, (∫ w : S, X i w ∂mu) = 0)
    (hBound : ∀ i : Fin n, ∀ᵐ w ∂mu, ‖X i w‖ ≤ a)
    (hMoment : ∀ j : Fin d, v ≤ ∑ i : Fin n, (∫ w : S, (X i w j) ^ (2 : ℕ) ∂mu))
    (z : Fin d → ℝ) (lo hi : ℝ) (hInterval : lo ≤ hi),
    let V : S → Fin d → ℝ := fun w => ∑ i : Fin n, X i w
    mu.real {w : S | (⨆ j : Fin d, V w j + z j) ∈ Set.Icc lo hi} ≤
      (2 / v) * (hi - lo + 4 * a) * (∫ w : S, ‖V w‖ ∂mu) := by
  /- @proof-region region.target-node.session.34d6f74bddef5395 begin -/
  classical
  intro S mS mu hprob n d hd X a v ha hv hMeas hIndep hCenter hBound hMoment z lo hi hInterval
  dsimp only
  let V : S → Fin d → ℝ := fun w => ∑ i, X i w
  let f : (Fin d → ℝ) → ℝ := fun x => ⨆ j, x j + z j
  change mu.real {w | f (V w) ∈ Set.Icc lo hi} ≤ _ * (∫ w, ‖V w‖ ∂mu)
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hle (x : Fin d → ℝ) (j : Fin d) : x j + z j ≤ f x := by
    exact le_ciSup (f := fun k : Fin d => x k + z k) (Set.finite_range _).bddAbove j
  have hfMeas : Measurable f := by
    apply Measurable.iSup
    intro j
    fun_prop
  have hex (x : Fin d → ℝ) : ∃ j : Fin d, x j + z j = f x := by
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun k => x k + z k) (by simp)
    exact ⟨j, le_antisymm (hle x j) (ciSup_le fun k => hj k (by simp))⟩
  let α := lo - 2 * a
  let L := hi - lo + 4 * a
  have hL : 0 ≤ L := by dsimp [L]; linarith
  let g : ℝ → ℝ := fun t => min L (max 0 (t - α))
  let ψ : ℝ → ℝ := fun t => g t * (t - α) - (g t)^2 / 2
  have hg₀ (t : ℝ) : 0 ≤ g t := by dsimp [g]; positivity
  have hg₁ (t : ℝ) : g t ≤ L := min_le_left _ _
  have hgMeas : Measurable g := by dsimp [g]; fun_prop
  have hψMeas : Measurable ψ := by dsimp [ψ]; fun_prop
  have hgmid (t : ℝ) (ht₀ : α ≤ t) (ht₁ : t ≤ α + L) : g t = t - α := by
    dsimp [g]
    rw [max_eq_right (by linarith : 0 ≤ t - α), min_eq_right (by linarith : t - α ≤ L)]
  have hψquad (s t : ℝ) (hs₀ : α ≤ s) (hs₁ : s ≤ α + L)
      (ht₀ : α ≤ t) (ht₁ : t ≤ α + L) :
      ψ t - ψ s - g s * (t - s) = (t - s)^2 / 2 := by
    dsimp [ψ]
    rw [hgmid s hs₀ hs₁, hgmid t ht₀ ht₁]
    ring
  have htangent (s t : ℝ) : 0 ≤ ψ t - ψ s - g s * (t - s) := by
    have hb : 0 ≤ (g t - g s) * ((t - α) - g t) := by
      by_cases ht₀ : t ≤ α
      · have hgt : g t = 0 := by
          dsimp [g]; rw [max_eq_left (by linarith : t - α ≤ 0), min_eq_right hL]
        rw [hgt]
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hg₀ s]) (by linarith)
      · by_cases ht₁ : t ≤ α + L
        · rw [hgmid t (le_of_lt (lt_of_not_ge ht₀)) ht₁, sub_self, mul_zero]
        · have hgt : g t = L := by
            dsimp [g]; rw [min_eq_left]; exact le_trans (by linarith) (le_max_right _ _)
          rw [hgt]
          exact mul_nonneg (sub_nonneg.mpr (hg₁ s)) (by linarith)
    dsimp [ψ]
    nlinarith only [hb, sq_nonneg (g t - g s)]
  have hmono : Monotone ψ := by
    intro s t hst
    linarith [htangent s t, mul_nonneg (hg₀ s) (sub_nonneg.mpr hst)]
  let A (x : Fin d → ℝ) := Finset.univ.filter (fun j => x j + z j = f x)
  have hA (x : Fin d → ℝ) : (A x).Nonempty := by
    obtain ⟨j, hj⟩ := hex x
    exact ⟨j, by simp [A, hj]⟩
  let J (x : Fin d → ℝ) := (A x).min' (hA x)
  have hJ (x : Fin d → ℝ) : x (J x) + z (J x) = f x := by
    have hm := Finset.min'_mem (A x) (hA x)
    simpa [A, ← show (A x).min' (hA x) = J x from rfl] using hm
  have hJMeas : Measurable J := by
    apply measurable_to_countable'
    intro j
    have hh (k : Fin d) : MeasurableSet {x : Fin d → ℝ | x k + z k = f x} :=
      measurableSet_eq_fun (by fun_prop) hfMeas
    have he : J ⁻¹' {j} = {x | x j + z j = f x} ∩
        ⋂ k : {k : Fin d // k < j}, {x | ¬ x k.val + z k.val = f x} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq,
        Set.mem_iInter]
      constructor
      · intro h
        subst j
        refine ⟨hJ x, ?_⟩
        intro ⟨k, hk⟩ hkm
        have hmem : k ∈ A x := by simp [A, hkm]
        exact (not_le_of_gt hk) (Finset.min'_le (A x) k hmem)
      · rintro ⟨hj, hlt⟩
        have hmem : j ∈ A x := by simp [A, hj]
        apply le_antisymm (Finset.min'_le (A x) j hmem)
        exact le_of_not_gt (fun hk => hlt ⟨J x, hk⟩ (hJ x))
    rw [he]
    exact (hh j).inter (MeasurableSet.iInter fun k => (hh k.val).compl)
  have hEval : Measurable (fun p : (Fin d → ℝ) × Fin d => p.1 p.2) := by
    let e (j : Fin d) (p : (Fin d → ℝ) × Fin d) := if p.2 = j then p.1 j else 0
    have he (j : Fin d) : Measurable (e j) := by
      apply Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      all_goals fun_prop
    have hsum : Measurable (fun p => ∑ j, e j p) := by fun_prop
    convert hsum using 1
    funext p
    simp [e]
  have hB (x y : Fin d → ℝ) :
      0 ≤ ψ (f y) - ψ (f x) - g (f x) * (y (J x) - x (J x)) := by
    have hle' : f x + (y (J x) - x (J x)) ≤ f y := by
      rw [← hJ x]
      linarith [hle y (J x)]
    have ht := htangent (f x) (f x + (y (J x) - x (J x)))
    linarith [hmono hle']
  have hBquad (x y : Fin d → ℝ) (hx : f x ∈ Set.Icc lo hi)
      (hxy : |y (J x) - x (J x)| ≤ 2 * a) :
      (y (J x) - x (J x))^2 / 2 ≤
        ψ (f y) - ψ (f x) - g (f x) * (y (J x) - x (J x)) := by
    obtain ⟨hlo, hhi⟩ := hx
    obtain ⟨hl, hh⟩ := abs_le.mp hxy
    have hle' : f x + (y (J x) - x (J x)) ≤ f y := by
      rw [← hJ x]
      linarith [hle y (J x)]
    have ht := hψquad (f x) (f x + (y (J x) - x (J x)))
      (by dsimp [α]; linarith) (by dsimp [α, L]; linarith)
      (by dsimp [α]; linarith) (by dsimp [α, L]; linarith)
    simp only [add_sub_cancel_left] at ht
    linarith [hmono hle']
  let W (i : Fin n) (w : S) : Fin d → ℝ := ∑ k ∈ Finset.univ.erase i, X k w
  have hVW (i : Fin n) (w : S) : W i w + X i w = V w :=
    Finset.sum_erase_add Finset.univ (fun k => X k w) (Finset.mem_univ i)
  have hVm : Measurable V := by dsimp [V]; fun_prop
  have hWm (i : Fin n) : Measurable (W i) := by dsimp [W]; fun_prop
  have hXint (i : Fin n) : Integrable (X i) mu :=
    Integrable.of_bound (hMeas i).aestronglyMeasurable a (hBound i)
  have hXm (i : Fin n) (j : Fin d) : Measurable (fun w => X i w j) := by fun_prop
  have hXc (i : Fin n) (j : Fin d) : (∫ w, X i w j ∂mu) = 0 := by
    have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).integral_comp_comm (hXint i)
    rw [hCenter i] at h
    exact h
  let Y (i : Fin n) (p : S × S) := W i p.1 + X i p.2
  have hYm (i : Fin n) : Measurable (Y i) := by dsimp [Y]; fun_prop
  have hReplace (i : Fin n) :
      (∫ p, ψ (f (Y i p)) ∂mu.prod mu) = ∫ w, ψ (f (V w)) ∂mu := by
    let s := (Finset.univ : Finset (Fin n)).erase i
    let t : Finset (Fin n) := {i}
    have hst : Disjoint s t := Finset.disjoint_singleton_right.mpr (by simp [s])
    have hF : Measurable (fun (x : s → Fin d → ℝ) => ∑ k : s, x k) := by fun_prop
    have hG : Measurable (fun (x : t → Fin d → ℝ) => x ⟨i, by simp [t]⟩) := by fun_prop
    have hiWX : IndepFun (W i) (X i) mu := by
      have hh := (hIndep.indepFun_finset s t hst hMeas).comp hF hG
      have heq : (fun w : S => ∑ k : s, X k.val w) = W i := by
        funext w
        exact Finset.sum_coe_sort s (fun k => X k w)
      simpa only [Function.comp_def, heq] using hh
    let H : (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun p => ψ (f (p.1 + p.2))
    have hH : Measurable H := hψMeas.comp (hfMeas.comp (by fun_prop))
    have h1 := integral_map ((hWm i).prodMk (hMeas i)).aemeasurable
      (μ := mu) (f := H) hH.aestronglyMeasurable
    have h2 := integral_map ((hWm i).prodMap (hMeas i)).aemeasurable
      (μ := mu.prod mu) (f := H) hH.aestronglyMeasurable
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hWm i).aemeasurable (hMeas i).aemeasurable).mp hiWX,
      Measure.map_prod_map mu mu (hWm i) (hMeas i)] at h1
    simpa only [H, Y, Prod.map, hVW] using h2.symm.trans h1
  have hAll : ∀ᵐ w ∂mu, ∀ i, ‖X i w‖ ≤ a := ae_all_iff.mpr hBound
  have hSumBound (s : Finset (Fin n)) (w : S) (hw : ∀ i, ‖X i w‖ ≤ a) :
      ‖∑ i ∈ s, X i w‖ ≤ (n : ℝ) * a := by
    calc
      ‖∑ i ∈ s, X i w‖ ≤ ∑ i ∈ s, ‖X i w‖ := norm_sum_le s _
      _ ≤ ∑ _i ∈ s, a := Finset.sum_le_sum (fun i _ => hw i)
      _ ≤ (n : ℝ) * a := by
        have hcard : s.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ s)
        simpa using mul_le_mul_of_nonneg_right (show (s.card : ℝ) ≤ n by exact_mod_cast hcard) ha
  have hPair (i : Fin n) : ∀ᵐ p : S × S ∂mu.prod mu,
      (∀ k, ‖X k p.1‖ ≤ a) ∧ ‖X i p.2‖ ≤ a := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · filter_upwards [hAll] with w hw
      filter_upwards [hBound i] with b hb
      exact ⟨hw, hb⟩
    · have hh (k : Fin n) : MeasurableSet {p : S × S | ‖X k p.1‖ ≤ a} :=
        measurableSet_le (by fun_prop) (by fun_prop)
      have hh' : MeasurableSet {p : S × S | ‖X i p.2‖ ≤ a} :=
        measurableSet_le (by fun_prop) (by fun_prop)
      have he : {p : S × S | (∀ k, ‖X k p.1‖ ≤ a) ∧ ‖X i p.2‖ ≤ a} =
          (⋂ k, {p : S × S | ‖X k p.1‖ ≤ a}) ∩ {p : S × S | ‖X i p.2‖ ≤ a} := by
        ext p
        simp
      rw [he]
      exact (MeasurableSet.iInter hh).inter hh'
  have hcoord (i : Fin n) (w : S) (j : Fin d) (hw : ‖X i w‖ ≤ a) : |X i w j| ≤ a :=
    (norm_le_pi_norm (X i w) j).trans hw
  have hXi (i : Fin n) (j : Fin d) : Integrable (fun w => X i w j) mu := by
    refine Integrable.of_bound (hXm i j).aestronglyMeasurable a ?_
    filter_upwards [hBound i] with w hw
    exact hcoord i w j hw
  have hX2 (i : Fin n) (j : Fin d) : Integrable (fun w => (X i w j)^2) mu := by
    refine Integrable.of_bound ((hXm i j).pow_const 2).aestronglyMeasurable (a^2) ?_
    filter_upwards [hBound i] with w hw
    have h := hcoord i w j hw
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_abs (X i w j), mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ a + |X i w j| by positivity)]
  let K := (n : ℝ) * a + a
  have hΨint {T : Type _} [MeasurableSpace T] (ν : Measure T) [IsFiniteMeasure ν]
      (Z : T → Fin d → ℝ) (hZm : Measurable Z) (hZ : ∀ᵐ w ∂ν, ‖Z w‖ ≤ K) :
      Integrable (fun w => ψ (f (Z w))) ν := by
    refine Integrable.of_bound (hψMeas.comp (hfMeas.comp hZm)).aestronglyMeasurable
      (L * (K + ‖z‖ + |α|) + L^2 / 2) ?_
    filter_upwards [hZ] with w hw
    let t := f (Z w)
    have ht : |t| ≤ K + ‖z‖ := by
      dsimp only [t]
      rw [← hJ (Z w)]
      exact (abs_add_le _ _).trans (add_le_add ((norm_le_pi_norm (Z w) _).trans hw) (norm_le_pi_norm z _))
    have htα : |t - α| ≤ K + ‖z‖ + |α| := (abs_sub _ _).trans (add_le_add ht le_rfl)
    change |ψ t| ≤ _
    dsimp only [ψ]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (hg₀ t), abs_of_nonneg (by positivity : 0 ≤ g t ^ 2 / 2)]
    gcongr <;> exact hg₁ t
  have hVbound : ∀ᵐ w ∂mu, ‖V w‖ ≤ (n : ℝ) * a := by
    filter_upwards [hAll] with w hw using hSumBound Finset.univ w hw
  have hVint : Integrable V mu := Integrable.of_bound hVm.aestronglyMeasurable _ hVbound
  have hψV : Integrable (fun w => ψ (f (V w))) mu := by
    refine hΨint mu V hVm ?_
    filter_upwards [hVbound] with w hw
    dsimp [K]
    linarith
  have hψY (i : Fin n) : Integrable (fun p => ψ (f (Y i p))) (mu.prod mu) := by
    refine hΨint (mu.prod mu) (Y i) (hYm i) ?_
    filter_upwards [hPair i] with p hp
    exact (norm_add_le _ _).trans (add_le_add (hSumBound _ _ hp.1) hp.2)
  let j (w : S) := J (V w)
  let G (w : S) := g (f (V w))
  let U (i : Fin n) (w : S) := X i w (j w)
  let D (i : Fin n) (p : S × S) := X i p.2 (j p.1) - U i p.1
  let B (i : Fin n) (p : S × S) := ψ (f (Y i p)) - ψ (f (V p.1)) - G p.1 * D i p
  have hjm : Measurable j := hJMeas.comp hVm
  have hGm : Measurable G := hgMeas.comp (hfMeas.comp hVm)
  have hUm (i : Fin n) : Measurable (U i) := hEval.comp ((hMeas i).prodMk hjm)
  have hDm (i : Fin n) : Measurable (D i) := by
    have hh : Measurable (fun p : S × S => X i p.2 (j p.1)) :=
      hEval.comp (((hMeas i).comp measurable_snd).prodMk (hjm.comp measurable_fst))
    exact hh.sub ((hUm i).comp measurable_fst)
  have hDi (i : Fin n) : Integrable (fun p => G p.1 * D i p) (mu.prod mu) := by
    have hm : Measurable (fun p => G p.1 * D i p) := (hGm.comp measurable_fst).mul (hDm i)
    refine Integrable.of_bound hm.aestronglyMeasurable (L * (2 * a)) ?_
    filter_upwards [hPair i] with p hp
    change |G p.1 * D i p| ≤ _
    rw [abs_mul, abs_of_nonneg (hg₀ _)]
    apply mul_le_mul (hg₁ _) _ (abs_nonneg _) hL
    have hl := hcoord i p.2 (j p.1) hp.2
    have hr : |U i p.1| ≤ a := hcoord i p.1 (j p.1) (hp.1 i)
    exact (abs_sub _ _).trans (by linarith)
  have hBi (i : Fin n) : Integrable (B i) (mu.prod mu) :=
    ((hψY i).sub (hψV.comp_fst mu)).sub (hDi i)
  have hUi (i : Fin n) : Integrable (fun w => G w * U i w) mu := by
    refine Integrable.of_bound (hGm.mul (hUm i)).aestronglyMeasurable (L * a) ?_
    filter_upwards [hBound i] with w hw
    change |G w * U i w| ≤ _
    rw [abs_mul, abs_of_nonneg (hg₀ _)]
    exact mul_le_mul (hg₁ _) (hcoord i w (j w) hw) (abs_nonneg _) hL
  have hDc (i : Fin n) (w : S) : (∫ b, G w * D i (w,b) ∂mu) = -(G w * U i w) := by
    change (∫ b, G w * (X i b (j w) - U i w) ∂mu) = _
    rw [integral_const_mul, integral_sub (hXi i (j w)) (integrable_const _), hXc]
    simp [integral_const]
  have hBExp (i : Fin n) : (∫ w, ∫ b, B i (w,b) ∂mu ∂mu) = ∫ w, G w * U i w ∂mu := by
    rw [← integral_prod _ (hBi i)]
    dsimp only [B]
    have hsub : Integrable (fun p => ψ (f (Y i p)) - ψ (f (V p.1))) (mu.prod mu) :=
      (hψY i).sub (hψV.comp_fst mu)
    rw [integral_sub hsub (hDi i), integral_sub (hψY i) (hψV.comp_fst mu), hReplace,
      integral_prod _ (hψV.comp_fst mu), integral_prod _ (hDi i)]
    simp [integral_const, hDc, integral_neg]
  let C := {w : S | f (V w) ∈ Set.Icc lo hi}
  have hCm : MeasurableSet C := measurableSet_Icc.preimage (hfMeas.comp hVm)
  let m (i : Fin n) (k : Fin d) := ∫ w, (X i w k)^2 ∂mu
  have hDdiff (i : Fin n) (p : S × S) : Y i p (j p.1) - V p.1 (j p.1) = D i p := by
    rw [← hVW i p.1]
    change W i p.1 (j p.1) + X i p.2 (j p.1) -
      (W i p.1 (j p.1) + X i p.1 (j p.1)) = X i p.2 (j p.1) - X i p.1 (j p.1)
    ring
  have hBnonneg (i : Fin n) (p : S × S) : 0 ≤ B i p := by
    have hh := hB (V p.1) (Y i p)
    change 0 ≤ ψ (f (Y i p)) - ψ (f (V p.1)) - G p.1 *
      (Y i p (j p.1) - V p.1 (j p.1)) at hh
    rwa [hDdiff] at hh
  have hD2 (i : Fin n) (w : S) : Integrable (fun b => (D i (w,b))^2 / 2) mu ∧
      (∫ b, (D i (w,b))^2 / 2 ∂mu) = (m i (j w) + (U i w)^2) / 2 := by
    let c := U i w
    let k := j w
    have he : (fun b => (D i (w,b))^2) =
        (fun b => ((X i b k)^2 - (2*c) * X i b k) + c^2) := by
      funext b
      change (X i b k - c)^2 = _
      ring
    have hlin := (hXi i k).const_mul (2*c)
    have hs : Integrable (fun b => (X i b k)^2 - (2*c) * X i b k) mu := (hX2 i k).sub hlin
    have hc : Integrable (fun _ : S => c^2) mu := integrable_const _
    constructor
    · change Integrable (fun b => (fun y => (D i (w,y))^2) b / 2) mu
      rw [he]
      exact (show Integrable (fun b => ((X i b k)^2 - (2*c) * X i b k) + c^2) mu from
        hs.add hc).mul_const (2 : ℝ)⁻¹
    · rw [integral_div, he, integral_add hs hc, integral_sub (hX2 i k) hlin, integral_const_mul, hXc]
      simp [integral_const, m, c, k]
  have hBlower (i : Fin n) : ∀ᵐ w ∂mu,
      C.indicator (fun w => m i (j w) / 2) w ≤ ∫ b, B i (w,b) ∂mu := by
    filter_upwards [hBound i, (hBi i).prod_right_ae] with w hw hslice
    by_cases hwin : w ∈ C
    · rw [Set.indicator_of_mem hwin]
      apply le_trans _ (integral_mono_ae (hD2 i w).1 hslice ?_)
      · rw [(hD2 i w).2]
        linarith [sq_nonneg (U i w)]
      · filter_upwards [hBound i] with b hb
        have hdiff : |D i (w,b)| ≤ 2 * a := by
          have h1 := hcoord i b (j w) hb
          have h2 : |U i w| ≤ a := hcoord i w (j w) hw
          exact (abs_sub _ _).trans (by linarith)
        have hh := hBquad (V w) (Y i (w,b)) hwin
        have he : Y i (w,b) (j w) - V w (j w) = D i (w,b) := hDdiff i (w,b)
        change |Y i (w,b) (j w) - V w (j w)| ≤ 2 * a →
          (Y i (w,b) (j w) - V w (j w))^2 / 2 ≤
            ψ (f (Y i (w,b))) - ψ (f (V w)) - G w *
              (Y i (w,b) (j w) - V w (j w)) at hh
        rw [he] at hh
        exact hh hdiff
    · rw [Set.indicator_of_notMem hwin]
      exact integral_nonneg (fun b => hBnonneg i (w,b))
  let P (i : Fin n) := C.indicator (fun w => m i (j w) / 2)
  have hPi (i : Fin n) : Integrable (P i) mu := by
    let M : Fin d → ℝ := fun k => m i k / 2
    have hMm : Measurable M := measurable_of_countable _
    apply Integrable.indicator _ hCm
    refine Integrable.of_bound (hMm.comp hjm).aestronglyMeasurable (∑ k, ‖M k‖) ?_
    exact Filter.Eventually.of_forall (fun w =>
      Finset.single_le_sum (fun k _ => norm_nonneg (M k)) (Finset.mem_univ (j w)))
  have hlow : (v / 2) * mu.real C ≤ ∑ i, ∫ w, G w * U i w ∂mu := by
    have hpoint (w : S) : C.indicator (fun _ => v / 2) w ≤ ∑ i, P i w := by
      by_cases hw : w ∈ C
      · simp only [P, Set.indicator_of_mem hw]
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (hMoment (j w)) (by norm_num)
      · simp [P, Set.indicator_of_notMem hw]
    calc
      (v / 2) * mu.real C = ∫ w, C.indicator (fun _ => v / 2) w ∂mu := by
        rw [integral_indicator hCm, setIntegral_const]
        change (v / 2) * mu.real C = mu.real C * (v / 2)
        exact mul_comm _ _
      _ ≤ ∫ w, ∑ i, P i w ∂mu :=
        integral_mono_ae ((integrable_const _).indicator hCm)
          (integrable_finset_sum Finset.univ (fun i _ => hPi i)) (Filter.Eventually.of_forall hpoint)
      _ = ∑ i, ∫ w, P i w ∂mu := integral_finset_sum Finset.univ (fun i _ => hPi i)
      _ ≤ ∑ i, ∫ w, G w * U i w ∂mu := by
        apply Finset.sum_le_sum
        intro i _
        rw [← hBExp i]
        exact integral_mono_ae (hPi i) (hBi i).integral_prod_left (hBlower i)
  have hupp : (∑ i, ∫ w, G w * U i w ∂mu) ≤ L * (∫ w, ‖V w‖ ∂mu) := by
    have heq (w : S) : (∑ i, G w * U i w) = G w * V w (j w) := by
      rw [← Finset.mul_sum]
      exact congrArg (G w * ·) (Finset.sum_apply (j w) Finset.univ (fun i => X i w)).symm
    rw [← integral_finset_sum Finset.univ (fun i _ => hUi i), ← integral_const_mul]
    apply integral_mono_ae (integrable_finset_sum Finset.univ (fun i _ => hUi i))
      (hVint.norm.const_mul L)
    apply Filter.Eventually.of_forall
    intro w
    change (∑ i, G w * U i w) ≤ L * ‖V w‖
    rw [heq]
    have hh : V w (j w) ≤ ‖V w‖ := (le_abs_self _).trans (norm_le_pi_norm (V w) (j w))
    exact (mul_le_mul_of_nonneg_left hh (hg₀ _)).trans
      (mul_le_mul_of_nonneg_right (hg₁ _) (norm_nonneg _))
  change mu.real C ≤ (2 / v) * L * (∫ w, ‖V w‖ ∂mu)
  have h := hlow.trans hupp
  have he : (2 / v) * L * (∫ w, ‖V w‖ ∂mu) =
      (L * (∫ w, ‖V w‖ ∂mu)) / (v / 2) := by
    field_simp
  rw [he, le_div_iff₀ (by positivity : 0 < v / 2)]
  simpa only [mul_comm (mu.real C)] using h
  /- @proof-region region.target-node.session.34d6f74bddef5395 end -/

end Statlib.Imported

