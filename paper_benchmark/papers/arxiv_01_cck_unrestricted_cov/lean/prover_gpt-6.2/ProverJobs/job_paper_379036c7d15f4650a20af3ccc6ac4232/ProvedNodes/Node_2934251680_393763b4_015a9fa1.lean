import Lean
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Vocabulary
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.Base
import ProverJobs.job_paper_379036c7d15f4650a20af3ccc6ac4232.ProvedNodes.Node_3859693779_60dd0e85_7ff3e00c

namespace PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported
open MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold
open GaussianThreshold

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
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.GaussianThreshold then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.GaussianThreshold))
open _root_.PaperProofTasks.job_paper_379036c7d15f4650a20af3ccc6ac4232.Statlib.Imported.GaussianThreshold

set_option autoImplicit false in
theorem gaussian_projection_radius_moments_393763b4 : ∃ M : ℝ, 0 < M ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (p r : ℕ) (u : Fin (p + p) → Support r) (W : Ω → Support r),
        0 < p → 0 < r →
        (∀ j : Fin (p + p), ‖u j‖ = 1) → LinearIndependent ℝ u →
        Measurable W → Measure.map W P = standardLaw r →
        let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
        let R : Support r → ℝ := fun g =>
          1 + max (⨆ j : Fin (p + p), |Inner.inner ℝ (u j) g|)
            (⨆ jl : {q : Fin (p + p) × Fin (p + p) // q.1 < q.2},
              ‖(Submodule.span ℝ {u jl.val.1, u jl.val.2}).starProjection g‖)
        Integrable (fun ω : Ω => R (W ω) ^ (2 : ℕ)) P ∧
        Integrable (fun ω : Ω => R (W ω) ^ (3 : ℕ)) P ∧
        (∫ ω : Ω, R (W ω) ^ (2 : ℕ) ∂P) ≤ M * L ∧
        (∫ ω : Ω, R (W ω) ^ (3 : ℕ) ∂P) ≤ M * L ^ ((3 : ℝ) / 2) := by
  /- @proof-region region.target-node.session.32afd61d553d8301 begin -/
  let M : ℝ := 126 * Real.exp 9
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro Ω _ P _ p r u W hp hr hu hli hW hLaw
  dsimp only
  let L : ℝ := Real.log (Real.exp 1 * (p : ℝ))
  let J := {q : Fin (p + p) × Fin (p + p) // q.1 < q.2}
  let R : Support r → ℝ := fun g =>
    1 + max (⨆ j : Fin (p + p), |Inner.inner ℝ (u j) g|)
      (⨆ jl : J, ‖(Submodule.span ℝ {u jl.val.1, u jl.val.2}).starProjection g‖)
  change Integrable (fun ω => R (W ω) ^ 2) P ∧
    Integrable (fun ω => R (W ω) ^ 3) P ∧
    (∫ ω, R (W ω) ^ 2 ∂P) ≤ M * L ∧
    (∫ ω, R (W ω) ^ 3 ∂P) ≤ M * L ^ ((3 : ℝ) / 2)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ L := by
    dsimp [L]
    rw [Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    have := Real.log_nonneg hp1
    linarith
  classical
  have hm : 1 < p + p := by omega
  let j0 : Fin (p + p) := ⟨0, by omega⟩
  let j1 : Fin (p + p) := ⟨1, hm⟩
  letI : Nonempty (Fin (p + p)) := ⟨j0⟩
  letI : Nonempty J := ⟨⟨(j0, j1), by change (0 : ℕ) < 1; omega⟩⟩
  have hpair (jl : J) : ∃ v : Fin 2 → Support r,
      (∀ i, ‖v i‖ ≤ 1) ∧ ∀ g,
      ‖(Submodule.span ℝ {u jl.val.1, u jl.val.2}).starProjection g‖ ≤
        |Inner.inner ℝ (v 0) g| + |Inner.inner ℝ (v 1) g| := by
    apply pair_projection_abs_inner_bound_60dd0e85 r _ _ (hu _)
    have hne : jl.val.2 ≠ jl.val.1 := ne_of_gt jl.property
    simpa only [Set.image_singleton] using
      hli.notMem_span_image (s := {jl.val.1}) (x := jl.val.2) (by simpa using hne)
  choose v hv hproj using hpair
  let I := Fin (p + p) ⊕ (J × Fin 2)
  let b : I → Support r := Sum.elim u (fun q => v q.1 q.2)
  letI : Nonempty I := ⟨Sum.inl j0⟩
  have hb (i : I) : ‖b i‖ ≤ 1 := by
    cases i with
    | inl j => exact (hu j).le
    | inr q => exact hv q.1 q.2
  let A (g : Support r) : ℝ := ⨆ i : I, |Inner.inner ℝ (b i) g|
  have hleA (i : I) (g : Support r) : |Inner.inner ℝ (b i) g| ≤ A g :=
    Finite.le_ciSup (fun k : I => |Inner.inner ℝ (b k) g|) i
  have hA0 (g : Support r) : 0 ≤ A g := (abs_nonneg _).trans (hleA (Sum.inl j0) g)
  have hR (g : Support r) : R g ≤ 1 + 2 * A g := by
    unfold R
    apply add_le_add_right
    apply max_le
    · apply ciSup_le
      intro j
      have := hleA (Sum.inl j) g
      change |Inner.inner ℝ (u j) g| ≤ A g at this
      linarith [hA0 g]
    · apply ciSup_le
      intro jl
      have h0 := hleA (Sum.inr (jl, 0)) g
      have h1 := hleA (Sum.inr (jl, 1)) g
      change |Inner.inner ℝ (v jl 0) g| ≤ A g at h0
      change |Inner.inner ℝ (v jl 1) g| ≤ A g at h1
      linarith [hproj jl g]
  have hR0 (g : Support r) : 0 ≤ R g := by
    have h0 : 0 ≤ ⨆ j : Fin (p + p), |Inner.inner ℝ (u j) g| :=
      (abs_nonneg _).trans (Finite.le_ciSup (fun j => |Inner.inner ℝ (u j) g|) j0)
    unfold R
    linarith [h0.trans (le_max_left _ (⨆ jl : J,
      ‖(Submodule.span ℝ {u jl.val.1, u jl.val.2}).starProjection g‖))]
  have hRm : Measurable R := by
    unfold R
    apply measurable_const.add
    apply Measurable.max
    · apply Measurable.iSup
      intro i
      exact (continuous_const.inner continuous_id).measurable.abs
    · apply Measurable.iSup
      intro i
      exact (Submodule.span ℝ {u i.val.1, u i.val.2}).starProjection.continuous.norm.measurable
  let X (i : I) (ω : Ω) : ℝ := Inner.inner ℝ (b i) (W ω)
  have hXm (i : I) : Measurable (X i) :=
    (continuous_const.inner continuous_id).measurable.comp hW
  have hmg (i : I) (t : ℝ) : Integrable (fun ω => Real.exp (t * X i ω)) P ∧
      (∫ ω, Real.exp (t * X i ω) ∂P) ≤ Real.exp (t ^ 2 / 2) := by
    let c : Fin r → ℝ := (b i).ofLp
    let f (g : Support r) : ℝ := Inner.inner ℝ (b i) g
    let V : NNReal := ∑ j, ⟨c j ^ 2, sq_nonneg _⟩
    have hf : Measurable f := (continuous_const.inner continuous_id).measurable
    have he : f ∘ (EuclideanSpace.equiv (Fin r) ℝ).symm = fun z => ∑ j, c j * z j := by
      funext z
      change Inner.inner ℝ (b i) ((EuclideanSpace.equiv (Fin r) ℝ).symm z) = _
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change (∑ j, z j * star (c j)) = _
      simp [mul_comm]
    have hmap : Measure.map (X i) P = gaussianReal 0 V := by
      change Measure.map (f ∘ W) P = _
      rw [← Measure.map_map hf hW, hLaw, standardLaw,
        Measure.map_map hf (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable, he]
      exact Statlib.StatFoundation.RandomVariable.Gaussian.standardPi_projection_gaussian r hr c
    have hV : (V : ℝ) = ‖b i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [V, c, NNReal.coe_sum, Real.norm_eq_abs]
    have hV1 : (V : ℝ) ≤ 1 := by
      rw [hV]
      nlinarith [hb i, norm_nonneg (b i)]
    constructor
    · have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := V) t
      rw [← hmap] at hi
      exact (integrable_map_measure (by fun_prop) (hXm i).aemeasurable).mp hi
    · change mgf (X i) P t ≤ _
      rw [mgf_gaussianReal hmap]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hV1) (sq_nonneg t)]
  let S : ℝ := Real.sqrt L
  have hLpos : 0 < L := by linarith
  have hS1 : 1 ≤ S := by simpa [S] using Real.sqrt_le_sqrt hL
  have hSpos : 0 < S := by linarith
  have hS2 : S ^ 2 = L := Real.sq_sqrt hLpos.le
  let G (ω : Ω) : ℝ := ∑ i : I,
    (Real.exp ((2 * S) * X i ω) + Real.exp (-(2 * S) * X i ω))
  have hGi (i : I) : Integrable (fun ω =>
      Real.exp ((2 * S) * X i ω) + Real.exp (-(2 * S) * X i ω)) P :=
    (hmg i (2 * S)).1.add (hmg i (-(2 * S))).1
  have hGint : Integrable G P := integrable_finset_sum _ (fun i _ => hGi i)
  have hG0 (ω : Ω) : 0 ≤ G ω := Finset.sum_nonneg (fun _ _ => by positivity)
  have hcardJ : Fintype.card J ≤ (p + p) * (p + p) := by
    simpa [J, Fintype.card_prod] using
      (Fintype.card_subtype_le (fun q : Fin (p + p) × Fin (p + p) => q.1 < q.2))
  have hcard : Fintype.card I ≤ 10 * p ^ 2 := by
    have hp_sq : p ≤ p * p := by
      simpa using Nat.mul_le_mul_left p (show 1 ≤ p from hp)
    simp [I, Fintype.card_sum, Fintype.card_prod]
    nlinarith
  have hpexp : (p : ℝ) ≤ Real.exp L := by
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have hpp : 0 < (p : ℝ) := by positivity
    dsimp [L]
    rw [Real.exp_log (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr he1) hpp.le]
  have hGbound : (∫ ω, G ω ∂P) ≤ 20 * Real.exp (4 * L) := by
    have ht1 : (2 * S) ^ 2 / 2 = 2 * L := by nlinarith [hS2]
    have ht2 : (-(2 * S)) ^ 2 / 2 = 2 * L := by nlinarith [hS2]
    have hcard' : (Fintype.card I : ℝ) ≤ 10 * (p : ℝ) ^ 2 := by exact_mod_cast hcard
    unfold G
    rw [integral_finset_sum _ (fun i _ => hGi i)]
    calc
      _ ≤ ∑ _i : I, (2 * Real.exp (2 * L)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_add (hmg i (2 * S)).1 (hmg i (-(2 * S))).1]
        have h1 := (hmg i (2 * S)).2
        have h2 := (hmg i (-(2 * S))).2
        rw [ht1] at h1
        rw [ht2] at h2
        linarith
      _ = (Fintype.card I : ℝ) * (2 * Real.exp (2 * L)) := by simp
      _ ≤ (10 * (Real.exp L) ^ 2) * (2 * Real.exp (2 * L)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact hcard'.trans (by gcongr)
      _ = 20 * Real.exp (4 * L) := by
        rw [pow_two, ← Real.exp_add, show L + L = 2 * L by ring]
        calc
          _ = 20 * (Real.exp (2 * L) * Real.exp (2 * L)) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf
  have hGA (ω : Ω) : Real.exp ((2 * S) * A (W ω)) ≤ G ω := by
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset I)
      (fun i => |X i ω|) Finset.univ_nonempty
    have hAi : A (W ω) ≤ |X i ω| := by
      apply ciSup_le
      intro j
      exact hmax j (Finset.mem_univ j)
    calc
      _ ≤ Real.exp ((2 * S) * |X i ω|) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAi (by positivity))
      _ ≤ Real.exp ((2 * S) * X i ω) + Real.exp (-(2 * S) * X i ω) := by
        by_cases hs : 0 ≤ X i ω
        · rw [abs_of_nonneg hs]
          linarith only [Real.exp_pos (-(2 * S) * X i ω)]
        · rw [abs_of_neg (lt_of_not_ge hs)]
          have heq : (2 * S) * (-X i ω) = -(2 * S) * X i ω := by ring
          rw [heq]
          linarith only [Real.exp_pos ((2 * S) * X i ω)]
      _ ≤ G ω := by
        unfold G
        exact Finset.single_le_sum (f := fun j =>
          Real.exp ((2 * S) * X j ω) + Real.exp (-(2 * S) * X j ω)) (fun _ _ => by positivity) hi
  let D (ω : Ω) : ℝ := Real.exp 9 * (1 + Real.exp (-8 * L) * G ω)
  have hDint : Integrable D P :=
    ((integrable_const (1 : ℝ)).add (hGint.const_mul _)).const_mul _
  have hDb : (∫ ω, D ω ∂P) ≤ 21 * Real.exp 9 := by
    unfold D
    rw [integral_const_mul, integral_add (integrable_const _) (hGint.const_mul _),
      integral_const_mul]
    have hscale : Real.exp (-8 * L) * (∫ ω, G ω ∂P) ≤ 20 := calc
      _ ≤ Real.exp (-8 * L) * (20 * Real.exp (4 * L)) :=
        mul_le_mul_of_nonneg_left hGbound (Real.exp_pos _).le
      _ = 20 * Real.exp (-8 * L + 4 * L) := by rw [Real.exp_add]; ring
      _ ≤ 20 := by
        have he := Real.exp_le_one_iff.mpr (show -8 * L + 4 * L ≤ 0 by linarith)
        linarith
    simp only [integral_const, probReal_univ, one_smul]
    calc
      _ ≤ Real.exp 9 * (1 + 20) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by ring
  have hDdom (ω : Ω) : Real.exp (R (W ω) / S) ≤ D ω := by
    have hz : R (W ω) / S ≤ 1 + 2 * (A (W ω) / S) := by
      apply (div_le_iff₀ hSpos).mpr
      have ha : A (W ω) / S * S = A (W ω) := div_mul_cancel₀ _ hSpos.ne'
      calc
        _ ≤ 1 + 2 * A (W ω) := hR _
        _ ≤ (1 + 2 * (A (W ω) / S)) * S := by nlinarith only [hS1, ha]
    by_cases ha : A (W ω) / S ≤ 4
    · calc
        _ ≤ Real.exp 9 := Real.exp_le_exp.mpr (by linarith only [hz, ha])
        _ ≤ D ω := by
          have hG := hG0 ω
          unfold D
          have h := mul_nonneg (Real.exp_pos (-8 * L)).le hG
          nlinarith only [mul_nonneg (Real.exp_pos 9).le h]
    · have heq : (A (W ω) / S - 4) * L = S * A (W ω) - 4 * L := by
        rw [← hS2]
        field_simp
      have hshift : A (W ω) / S - 4 ≤ S * A (W ω) - 4 * L := by
        rw [← heq]
        have hn : 0 ≤ A (W ω) / S - 4 := by linarith [lt_of_not_ge ha]
        nlinarith only [mul_nonneg hn (sub_nonneg.mpr hL)]
      calc
        _ ≤ Real.exp (9 + (-8 * L + (2 * S) * A (W ω))) :=
          Real.exp_le_exp.mpr (by linarith only [hz, hshift])
        _ = Real.exp 9 * (Real.exp (-8 * L) * Real.exp ((2 * S) * A (W ω))) := by
          rw [Real.exp_add, Real.exp_add]
        _ ≤ D ω := by
          unfold D
          have hg := mul_le_mul_of_nonneg_left (hGA ω) (Real.exp_pos (-8 * L)).le
          exact mul_le_mul_of_nonneg_left (by linarith only [hg]) (Real.exp_pos _).le
  have hmom (k : ℕ) (hk : (k.factorial : ℝ) ≤ 6) :
      Integrable (fun ω => R (W ω) ^ k) P ∧
        (∫ ω, R (W ω) ^ k ∂P) ≤ M * S ^ k := by
    have hpoint (ω : Ω) : R (W ω) ^ k ≤ (6 * S ^ k) * D ω := by
      have hk0 : 0 ≤ (k.factorial : ℝ) := by positivity
      have hz0 : 0 ≤ R (W ω) / S := div_nonneg (hR0 _) hSpos.le
      have hpow := Real.pow_div_factorial_le_exp _ hz0 k
      have hkpos : 0 < (k.factorial : ℝ) := by positivity
      have hfactor := (div_le_iff₀ hkpos).mp (hpow.trans (hDdom ω))
      have hD0 : 0 ≤ D ω := (Real.exp_pos _).le.trans (hDdom ω)
      calc
        _ = (R (W ω) / S) ^ k * S ^ k := by
          rw [← mul_pow, div_mul_cancel₀ _ hSpos.ne']
        _ ≤ (D ω * 6) * S ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact hfactor.trans (mul_le_mul_of_nonneg_left hk hD0)
        _ = _ := by ring
    have hboundInt := hDint.const_mul (6 * S ^ k)
    have hInt : Integrable (fun ω => R (W ω) ^ k) P :=
      hboundInt.mono' ((hRm.comp hW).pow_const k).aestronglyMeasurable
        (ae_of_all P (fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hR0 _) _)]
          exact hpoint ω))
    refine ⟨hInt, ?_⟩
    calc
      _ ≤ ∫ ω, (6 * S ^ k) * D ω ∂P := integral_mono hInt hboundInt hpoint
      _ = (6 * S ^ k) * (∫ ω, D ω ∂P) := integral_const_mul _ _
      _ ≤ (6 * S ^ k) * (21 * Real.exp 9) := mul_le_mul_of_nonneg_left hDb (by positivity)
      _ = M * S ^ k := by unfold M; ring
  have hm2 := hmom 2 (by norm_num)
  have hm3 := hmom 3 (by norm_num)
  have hS3 : S ^ 3 = L ^ ((3 : ℝ) / 2) := by
    calc
      S ^ 3 = S ^ 2 * S := by ring
      _ = L * L ^ ((1 : ℝ) / 2) := by rw [hS2]; exact congrArg (L * ·) (Real.sqrt_eq_rpow L)
      _ = _ := by
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
  exact ⟨hm2.1, hm3.1, hS2 ▸ hm2.2, hS3 ▸ hm3.2⟩
  /- @proof-region region.target-node.session.32afd61d553d8301 end -/

end

end Statlib.Imported

