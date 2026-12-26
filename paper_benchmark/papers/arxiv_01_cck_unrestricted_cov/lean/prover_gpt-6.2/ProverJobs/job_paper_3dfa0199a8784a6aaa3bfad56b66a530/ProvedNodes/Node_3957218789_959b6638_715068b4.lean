import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_315984764_e7f2ea40_6763695b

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
theorem gaussian_deterministic_ridge_tube_comparison_959b6638 : ∃ Cs : ℝ, 0 < Cs ∧
      ∀ (p r : ℕ), 0 < p → 0 < r →
        let J := Fin (p + p)
        let E := EuclideanSpace ℝ (Fin r)
        ∀ (rows : J → Fin r → ℝ),
          let u : J → E := fun i => WithLp.toLp 2 (rows i)
          (∀ i : J, ‖u i‖ = 1) →
          let pairs : Finset (J × J) := Finset.univ.filter (fun jk : J × J => jk.1 < jk.2)
          let proj : J → J → E → E := fun j k z =>
            (Submodule.span ℝ ({u j, u k} : Set E)).starProjection z
          let radius : E → ℝ := fun z =>
            1 + max (⨆ i : J, |inner ℝ (u i) z|)
              (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 z‖)
          let rho : J → J → ℝ := fun j k => inner ℝ (u j) (u k)
          let weight : J → J → ℝ := fun j k => (1 - rho j k) * Real.sqrt (1 + rho j k)
          ∀ (M delta : ℝ), 1 ≤ M → 0 < delta →
            ∃ eps0 : ℝ, 0 < eps0 ∧
              ∀ {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
                (G : Ω → Fin r → ℝ),
                Measurable G → IsGaussian (Measure.map G Q) →
                (∫ ω : Ω, G ω ∂Q) = 0 →
                (∀ j k : Fin r, covariance (fun ω : Ω => G ω j) (fun ω : Ω => G ω k) Q =
                  (1 : Matrix (Fin r) (Fin r) ℝ) j k) →
                let X : J → Ω → ℝ := fun i ω => inner ℝ (u i) (WithLp.toLp 2 (G ω) : E)
                let radG : Ω → ℝ := fun ω => radius (WithLp.toLp 2 (G ω))
                ∀ (eps : ℝ), 0 < eps → eps < eps0 → ∀ (b : J → ℝ),
                  let T : Ω → ℝ := fun ω => ⨆ i : J, X i ω - b i
                  let D : J → J → Set Ω := fun j k => {ω : Ω |
                    radG ω ≤ M ∧
                    0 < X j ω - b j ∧ X j ω - b j ≤ eps ∧
                    0 < X k ω - b k ∧ X k ω - b k ≤ eps ∧
                    (∀ i : J, i ≠ j → i ≠ k → X i ω - b i ≤ -delta)}
                  (∑ jk ∈ pairs, weight jk.1 jk.2 * Q.real (D jk.1 jk.2)) ≤
                    Cs * eps ^ (2 : ℕ) *
                      (∫ ω in {ω : Ω | 0 < T ω ∧ T ω ≤ 1 / radG ω},
                        radG ω ^ (2 : ℕ) ∂Q) := by
  /- @proof-region region.target-node.session.ebd50cbaf35bd720 begin -/
  classical
  refine ⟨65536, by norm_num, ?_⟩
  intro p r hp hr J E rows u hu pairs proj radius rho weight M delta hM hdelta
  have hinner : ∀ i : J, ∀ z : E, |inner ℝ (u i) z| ≤ ‖z‖ := by
    intro i z
    simpa [Real.norm_eq_abs, hu i] using (norm_inner_le_norm (𝕜 := ℝ) (u i) z)
  have hrho : ∀ j k : J, |rho j k| ≤ 1 := by
    intro j k
    simpa [rho, hu k] using hinner j (u k)
  have hweight : ∀ j k : J, 0 ≤ weight j k := by
    intro j k
    exact mul_nonneg (sub_nonneg.mpr (abs_le.mp (hrho j k)).2) (Real.sqrt_nonneg _)
  have hproj : ∀ j k : J, ∀ z : E, ‖proj j k z‖ ≤ ‖z‖ := by
    intro j k z
    let V := Submodule.span ℝ ({u j, u k} : Set E)
    change ‖V.starProjection z‖ ≤ ‖z‖
    calc
      _ ≤ ‖V.starProjection‖ * ‖z‖ := V.starProjection.le_opNorm z
      _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right V.starProjection_norm_le (norm_nonneg _)
      _ = _ := one_mul _
  letI : Nonempty J := ⟨⟨0, by omega⟩⟩
  have hrad1 (z : E) : 1 ≤ radius z := by
    change 1 ≤ 1 + max (⨆ i : J, |inner ℝ (u i) z|) _
    have hn : 0 ≤ ⨆ i : J, |inner ℝ (u i) z| := Real.iSup_nonneg fun _ => abs_nonneg _
    linarith [le_max_left (⨆ i : J, |inner ℝ (u i) z|) (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 z‖)]
  have hrad (x y : E) : radius x ≤ radius y + ‖x - y‖ := by
    let U : E → ℝ := fun z => ⨆ i : J, |inner ℝ (u i) z|
    let V : E → ℝ := fun z => ⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 z‖
    change 1 + max (U x) (V x) ≤ (1 + max (U y) (V y)) + ‖x - y‖
    have hU : U x ≤ max (U y) (V y) + ‖x - y‖ := by
      apply ciSup_le
      intro i
      have ha := abs_sub_abs_le_abs_sub (inner ℝ (u i) x) (inner ℝ (u i) y)
      rw [← inner_sub_right] at ha
      have hb := (Finite.le_ciSup (fun i : J => |inner ℝ (u i) y|) i).trans
        (le_max_left (U y) (V y))
      linarith [hinner i (x - y)]
    have hV : V x ≤ max (U y) (V y) + ‖x - y‖ := by
      by_cases h : Nonempty ↥pairs
      · letI := h
        apply ciSup_le
        intro jk
        have ha := norm_sub_norm_le (proj jk.val.1 jk.val.2 x) (proj jk.val.1 jk.val.2 y)
        have he : proj jk.val.1 jk.val.2 (x - y) = proj jk.val.1 jk.val.2 x - proj jk.val.1 jk.val.2 y := by
          simp only [proj, map_sub]
        rw [← he] at ha
        have hb := (Finite.le_ciSup (fun jk : ↥pairs => ‖proj jk.val.1 jk.val.2 y‖) jk).trans
          (le_max_right (U y) (V y))
        linarith [hproj jk.val.1 jk.val.2 (x - y)]
      · letI : IsEmpty ↥pairs := ⟨fun jk => h ⟨jk⟩⟩
        have hy : 0 ≤ U y := Real.iSup_nonneg fun _ => abs_nonneg _
        have h0 : V x = 0 := by simp [V]
        linarith [le_max_left (U y) (V y), norm_nonneg (x - y)]
    linarith [max_le hU hV]
  have hrad_upper (z : E) : radius z ≤ 1 + ‖z‖ := by
    have hz : radius 0 = 1 := by
      simp only [radius, proj, map_zero, norm_zero, inner_zero_right, abs_zero]
      by_cases h : Nonempty ↥pairs
      · letI := h
        simp
      · letI : IsEmpty ↥pairs := ⟨fun jk => h ⟨jk⟩⟩
        simp
    simpa [hz] using hrad z 0
  have hradproj (z : E) (jk : ↥pairs) : ‖proj jk.val.1 jk.val.2 z‖ ≤ radius z := by
    have hp' := Finite.le_ciSup (fun jk : ↥pairs => ‖proj jk.val.1 jk.val.2 z‖) jk
    dsimp only [radius]
    linarith [le_max_right (⨆ i : J, |inner ℝ (u i) z|)
      (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 z‖)]
  have hradm : Measurable radius := by
    change Measurable (fun z : E => 1 + max (⨆ i : J, |inner ℝ (u i) z|)
      (⨆ jk : ↥pairs, ‖proj jk.val.1 jk.val.2 z‖))
    apply measurable_const.add
    apply Measurable.max
    · exact Measurable.iSup fun i => (by fun_prop : Continuous fun z : E => |inner ℝ (u i) z|).measurable
    · apply Measurable.iSup
      intro jk
      dsimp only [proj]
      exact (by fun_prop : Continuous fun z : E =>
        ‖(Submodule.span ℝ ({u jk.val.1, u jk.val.2} : Set E)).starProjection z‖).measurable
  let A (j k : J) := ‖u j + u k‖ / 2
  let B (j k : J) := ‖u j - u k‖ / 2
  have hAB (j k : J) : 2 * A j k ^ 2 = 1 + rho j k ∧ 2 * B j k ^ 2 = 1 - rho j k := by
    have hs (i : J) : inner ℝ (u i) (u i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hu]; norm_num
    constructor
    · have h := real_inner_self_eq_norm_sq (u j + u k)
      rw [inner_add_left, inner_add_right, inner_add_right, hs, hs, real_inner_comm (u j) (u k)] at h
      dsimp [A, rho]
      nlinarith
    · have h := real_inner_self_eq_norm_sq (u j - u k)
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hs, hs, real_inner_comm (u j) (u k)] at h
      dsimp [B, rho]
      nlinarith
  have hdeg (j k : J) (h : ¬ (0 < A j k ∧ 0 < B j k)) : weight j k = 0 := by
    have ha : 0 ≤ A j k := by dsimp [A]; positivity
    have hb : 0 ≤ B j k := by dsimp [B]; positivity
    rcases hAB j k with ⟨h1,h2⟩
    by_cases hp' : 0 < A j k
    · have hz : B j k = 0 := le_antisymm (le_of_not_gt fun hp'' => h ⟨hp', hp''⟩) hb
      have he : 1 - rho j k = 0 := by simpa [hz] using h2.symm
      simp [weight, he]
    · have hz : A j k = 0 := le_antisymm (le_of_not_gt hp') ha
      have he : 1 + rho j k = 0 := by simpa [hz] using h1.symm
      simp [weight, he]
  let K (j k : J) : ℝ := 1 / A j k + 1 / B j k
  let Kmax : ℝ := 1 + ⨆ jk : J × J, K jk.1 jk.2
  have hK (j k : J) : K j k ≤ Kmax := by
    have h := Finite.le_ciSup (fun jk : J × J => K jk.1 jk.2) (j,k)
    dsimp only [Kmax]
    linarith
  have hKpos : 0 < Kmax := by
    dsimp only [Kmax]
    have h : 0 ≤ ⨆ jk : J × J, K jk.1 jk.2 := Real.iSup_nonneg fun _ => by dsimp [K, A, B]; positivity
    linarith
  let η : ℝ := min (delta / 2) (1 / (4 * (M + 1)))
  have hη : 0 < η := by
    have hM' : 0 < M + 1 := by linarith
    exact lt_min (by positivity) (by positivity)
  refine ⟨η / Kmax, div_pos hη hKpos, ?_⟩
  intro Ω mΩ Q hQ G hG hGaussian hMean hCov X radG eps heps heps0 b T D
  have hsmall (j k : J) : eps * K j k < η := by
    calc
      _ ≤ eps * Kmax := mul_le_mul_of_nonneg_left (hK j k) heps.le
      _ < η := by have h := (lt_div_iff₀ hKpos).mp heps0; linarith
  let F (i : J) (z : E) := inner ℝ (u i) z - b i
  let top (z : E) := ⨆ i : J, F i z
  let Shell : Set E := {z | 0 < top z ∧ top z ≤ 1 / radius z}
  let Ridge (j k : J) (x : E) : Prop :=
    F j x = 0 ∧ F k x = 0 ∧ ∀ i, i ≠ j → i ≠ k → F i x < 0
  let Patch (j k : J) : Set E := {q | ∃ x : E, Ridge j k x ∧
    ∃ sj sk : ℝ, 0 < sj ∧ 0 < sk ∧ q - x = sj • u j + sk • u k ∧
      0 < ‖q - x‖ ∧ ‖q - x‖ ≤ 1 / (2 * radius x)}
  have hF (i : J) (x y : E) : F i x - F i y = inner ℝ (u i) (x - y) := by
    rw [inner_sub_right]; dsimp [F]; ring
  have hmF (i : J) : Measurable (F i) := by
    dsimp [F]
    exact (by fun_prop : Continuous fun z : E => inner ℝ (u i) z - b i).measurable
  have hmShell : MeasurableSet Shell := by
    have hmTop : Measurable top := Measurable.iSup hmF
    exact (measurableSet_lt measurable_const hmTop).inter
      (measurableSet_le hmTop (measurable_const.div hradm))
  have hfeas {j k : J} {x : E} (hx : Ridge j k x) (i : J) : F i x ≤ 0 := by
    by_cases hj : i = j
    · exact hj ▸ hx.1.le
    by_cases hk : i = k
    · exact hk ▸ hx.2.1.le
    exact (hx.2.2 i hj hk).le
  have hnormal {j k : J} {q x y : E} (hx : Ridge j k x) (hy : ∀ i, F i y ≤ 0)
      {sj sk : ℝ} (hj : 0 ≤ sj) (hk : 0 ≤ sk) (he : q - x = sj • u j + sk • u k) :
      inner ℝ (q - x) (y - x) ≤ 0 := by
    rw [he, inner_add_left, real_inner_smul_left, real_inner_smul_left, ← hF, ← hF, hx.1, hx.2.1]
    simpa only [sub_zero] using add_nonpos (mul_nonpos_of_nonneg_of_nonpos hj (hy j))
      (mul_nonpos_of_nonneg_of_nonpos hk (hy k))
  have hpatchShell (j k : J) : Patch j k ⊆ Shell := by
    intro q hq
    obtain ⟨x, hx, sj, sk, hj, hk, he, hv, hsmall'⟩ := hq
    have htop (i : J) : F i q ≤ top q := Finite.le_ciSup (fun i : J => F i q) i
    have hpos : 0 < top q := by
      by_contra! ht
      have hp' := hnormal hx (fun i => (htop i).trans ht) hj.le hk.le he
      rw [real_inner_self_eq_norm_sq] at hp'
      nlinarith
    have hupper : top q ≤ ‖q - x‖ := by
      apply ciSup_le
      intro i
      have h := (abs_le.mp (hinner i (q - x))).2
      rw [← hF] at h
      linarith [hfeas hx i]
    have hRx : 0 < radius x := by linarith [hrad1 x]
    have hRq : 0 < radius q := by linarith [hrad1 q]
    have hmul : ‖q - x‖ * radius x ≤ 1 / 2 := by
      have hh := (le_div_iff₀ (show 0 < 2 * radius x by positivity)).mp hsmall'
      linarith only [hh]
    have hhalf : ‖q - x‖ ≤ 1 / 2 := by
      have hh := mul_le_mul_of_nonneg_left (hrad1 x) hv.le
      linarith
    have hsq : ‖q - x‖ * ‖q - x‖ ≤ 1 / 4 := by nlinarith [mul_le_mul hhalf hhalf hv.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ⟨hpos, hupper.trans ?_⟩
    apply (le_div_iff₀ hRq).mpr
    calc
      _ ≤ ‖q - x‖ * (radius x + ‖q - x‖) := mul_le_mul_of_nonneg_left (hrad q x) hv.le
      _ ≤ 1 := by rw [mul_add]; linarith only [hmul, hsq]
  have hpatchDisj (jk lm : ↥pairs) (hne : jk ≠ lm) :
      Disjoint (Patch jk.val.1 jk.val.2) (Patch lm.val.1 lm.val.2) := by
    rw [Set.disjoint_left]
    intro q hq hq'
    obtain ⟨x, hx, sj, sk, hj, hk, he, _, _⟩ := hq
    obtain ⟨y, hy, sl, sm, hl, hm, he', _, _⟩ := hq'
    have hxy := hnormal hx (hfeas hy) hj.le hk.le he
    have hyx := hnormal hy (hfeas hx) hl.le hm.le he'
    have hz : x = y := by
      have hid : inner ℝ (y - x) (y - x) =
          inner ℝ (q - x) (y - x) + inner ℝ (q - y) (x - y) := by
        conv_rhs => rw [← neg_sub y x, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
        rw [show (q - x) - (q - y) = y - x by abel]
      rw [real_inner_self_eq_norm_sq] at hid
      have hh : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
      exact (sub_eq_zero.mp (norm_eq_zero.mp hh)).symm
    subst y
    have hact (i : J) {j k : J} (hh : Ridge j k x) : F i x = 0 → i = j ∨ i = k := by
      intro hi
      by_contra! hn
      exact (hh.2.2 i hn.1 hn.2).ne hi
    have h1 := hact jk.val.1 hy hx.1
    have h2 := hact jk.val.2 hy hx.2.1
    have hjk : jk.val.1 < jk.val.2 := (Finset.mem_filter.mp jk.property).2
    have hlm : lm.val.1 < lm.val.2 := (Finset.mem_filter.mp lm.property).2
    apply hne
    apply Subtype.ext
    apply Prod.ext <;> rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> first | assumption | (exfalso; order)
  let Z : Ω → E := fun ω => (EuclideanSpace.equiv (Fin r) ℝ).symm (G ω)
  have hmZ : Measurable Z := (EuclideanSpace.equiv (Fin r) ℝ).symm.continuous.measurable.comp hG
  let Tube (j k : J) : Set E := {z | radius z ≤ M ∧
    0 < F j z ∧ F j z ≤ eps ∧ 0 < F k z ∧ F k z ≤ eps ∧
      (∀ i : J, i ≠ j → i ≠ k → F i z ≤ -delta)}
  have hmTube (j k : J) : MeasurableSet (Tube j k) := by
    have ho : MeasurableSet {z : E | ∀ i : J, i ≠ j → i ≠ k → F i z ≤ -delta} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_le (hmF i) measurable_const
    exact (measurableSet_le hradm measurable_const).inter
      ((measurableSet_lt measurable_const (hmF j)).inter ((measurableSet_le (hmF j) measurable_const).inter
        ((measurableSet_lt measurable_const (hmF k)).inter ((measurableSet_le (hmF k) measurable_const).inter ho))))
  let gamma : Measure ℝ := gaussianReal 0 1
  let φ (t : ℝ) : ℝ := gaussianPDFReal 0 1 t
  have hφ (t : ℝ) : φ t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := by
    norm_num [φ, gaussianPDFReal]
  have hφ0 (t : ℝ) : 0 ≤ φ t := by rw [hφ]; positivity
  have hφcompare (R x y : ℝ) (hR : 1 ≤ R) (hy : |y| ≤ R) (hx : |x - y| ≤ 1 / (2 * R)) :
      φ y / 3 ≤ φ x ∧ φ x ≤ 3 * φ y := by
    have hp : 0 < 2 * R := by linarith
    have hm := (le_div_iff₀ hp).mp hx
    have hm' : |x - y| * R ≤ 1 / 2 := by linarith only [hm]
    have h1 : |x - y| ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hR (abs_nonneg (x - y))
      linarith
    have h2 : |y * (x - y)| ≤ 1 / 2 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hy (abs_nonneg _)).trans (by linarith only [hm'])
    have h3 : (x - y) ^ 2 ≤ 1 / 4 := by
      calc
        _ = |x - y| * |x - y| := by rw [← abs_mul, ← pow_two, abs_of_nonneg (sq_nonneg _) ]
        _ ≤ 1 / 2 * (1 / 2) := mul_le_mul h1 h1 (abs_nonneg _) (by norm_num)
        _ = _ := by norm_num
    have hexp : |-(x ^ 2) / 2 - (-(y ^ 2) / 2)| ≤ 1 := by
      have hh := abs_le.mp h2
      apply abs_le.mpr
      constructor <;> nlinarith only [hh.1, hh.2, h3, sq_nonneg (x-y)]
    let d := -(x ^ 2) / 2 - (-(y ^ 2) / 2)
    have hde : φ x = φ y * Real.exp d := by
      rw [hφ, hφ]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [d]
      ring
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hde3 : Real.exp d ≤ 3 := (Real.exp_le_exp.mpr (abs_le.mp hexp).2).trans he3
    have hd3 : 1 / 3 ≤ Real.exp d := by
      have hn : Real.exp (-d) ≤ 3 := (Real.exp_le_exp.mpr (by have := (abs_le.mp hexp).1; change -1 ≤ d at this; linarith)).trans he3
      rw [Real.exp_neg, inv_eq_one_div] at hn
      have := (div_le_iff₀ (Real.exp_pos d)).mp hn
      linarith
    rw [hde]
    constructor
    · calc
        φ y / 3 = φ y * (1 / 3) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hd3 (hφ0 y)
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left hde3 (hφ0 y)
  have hinterval (y R l u' : ℝ) (hR : 1 ≤ R) (hy : |y| ≤ R)
      (hd : ∀ x ∈ Set.Icc l u', |x - y| ≤ 1 / (2 * R)) :
      gamma (Set.Icc l u') ≤ ENNReal.ofReal ((3 * φ y) * (u' - l)) ∧
      ENNReal.ofReal ((φ y / 3) * (u' - l)) ≤ gamma (Set.Ioc l u') := by
    have hu' : 0 ≤ 3 * φ y := by linarith [hφ0 y]
    have hl' : 0 ≤ φ y / 3 := by linarith [hφ0 y]
    have hupper (x : ℝ) (hx : x ∈ Set.Icc l u') : gaussianPDF 0 1 x ≤ ENNReal.ofReal (3 * φ y) :=
      ENNReal.ofReal_le_ofReal (hφcompare R x y hR hy (hd x hx)).2
    have hlower (x : ℝ) (hx : x ∈ Set.Ioc l u') : ENNReal.ofReal (φ y / 3) ≤ gaussianPDF 0 1 x :=
      ENNReal.ofReal_le_ofReal (hφcompare R x y hR hy (hd x ⟨hx.1.le, hx.2⟩)).1
    constructor
    · dsimp only [gamma]
      rw [gaussianReal_apply 0 (by norm_num), ENNReal.ofReal_mul hu', ← Real.volume_Icc, ← setLIntegral_const]
      exact setLIntegral_mono measurable_const hupper
    · dsimp only [gamma]
      rw [gaussianReal_apply 0 (by norm_num), ENNReal.ofReal_mul hl', ← Real.volume_Ioc, ← setLIntegral_const]
      exact setLIntegral_mono (by fun_prop) hlower
  have hpair (jk : ↥pairs) : ∃ S : Set E, MeasurableSet S ∧ S ⊆ Patch jk.val.1 jk.val.2 ∧
      ENNReal.ofReal (weight jk.val.1 jk.val.2) * Q (D jk.val.1 jk.val.2) ≤
        ENNReal.ofReal (65536 * eps ^ 2) *
          ∫⁻ ω, (Z ⁻¹' S).indicator (fun ω => ENNReal.ofReal (radius (Z ω) ^ 2)) ω ∂Q := by
    let j := jk.val.1
    let k := jk.val.2
    by_cases h : 0 < A j k ∧ 0 < B j k
    swap
    · exact ⟨∅, MeasurableSet.empty, Set.empty_subset _, by change ENNReal.ofReal (weight j k) * _ ≤ _; simp [hdeg j k h]⟩
    rcases h with ⟨hA,hB⟩
    let a : E := ‖u j + u k‖⁻¹ • (u j + u k)
    let c : E := ‖u j - u k‖⁻¹ • (u j - u k)
    have hsum : 0 < ‖u j + u k‖ := by dsimp [A] at hA; linarith
    have hdif : 0 < ‖u j - u k‖ := by dsimp [B] at hB; linarith
    have ha : ‖a‖ = 1 := by dsimp [a]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsum]; exact inv_mul_cancel₀ hsum.ne'
    have hc : ‖c‖ = 1 := by dsimp [c]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hdif]; exact inv_mul_cancel₀ hdif.ne'
    have haa : inner ℝ a a = 1 := by rw [real_inner_self_eq_norm_sq, ha]; norm_num
    have hcc : inner ℝ c c = 1 := by rw [real_inner_self_eq_norm_sq, hc]; norm_num
    have hac : inner ℝ a c = 0 := by
      have hs (i : J) : inner ℝ (u i) (u i) = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
      have hz : inner ℝ (u j + u k) (u j - u k) = 0 := by
        rw [inner_add_left, inner_sub_right, inner_sub_right, hs, hs, real_inner_comm (u j) (u k)]
        ring
      simp only [a, c, real_inner_smul_left, real_inner_smul_right, hz, mul_zero]
    have hca : inner ℝ c a = 0 := (real_inner_comm a c).trans hac
    have hAa : A j k • a = (1 / 2 : ℝ) • (u j + u k) := by
      dsimp [A, a]; rw [smul_smul]; congr 1; field_simp
    have hBc : B j k • c = (1 / 2 : ℝ) • (u j - u k) := by
      dsimp [B, c]; rw [smul_smul]; congr 1; field_simp
    have huj : A j k • a + B j k • c = u j := by rw [hAa,hBc]; module
    have huk : A j k • a - B j k • c = u k := by rw [hAa,hBc]; module
    have hABle : A j k ≤ 1 ∧ B j k ≤ 1 := by
      have h1 := norm_add_le (u j) (u k)
      have h2 := norm_sub_le (u j) (u k)
      rw [hu, hu] at h1 h2
      constructor <;> dsimp [A, B] <;> linarith
    let t0 : ℝ := (b j + b k) / (2 * A j k)
    let s0 : ℝ := (b j - b k) / (2 * B j k)
    let v0 : E := t0 • a + s0 • c
    let V := Submodule.span ℝ ({u j, u k} : Set E)
    have haj : a ∈ V := by
      apply V.smul_mem
      exact V.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have hcj : c ∈ V := by
      apply V.smul_mem
      exact V.sub_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
    have hvV : v0 ∈ V := V.add_mem (V.smul_mem t0 haj) (V.smul_mem s0 hcj)
    have hcoords (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) (t s : ℝ) :
        inner ℝ a (h + t • a + s • c) = t ∧ inner ℝ c (h + t • a + s • c) = s := by
      constructor <;> simp [inner_add_right, real_inner_smul_right, hh1, hh2, ha,hc,hac,hca]
    have hproj_x (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) :
        proj j k (h + v0) = v0 := by
      apply Submodule.eq_starProjection_of_mem_orthogonal hvV
      rw [add_sub_cancel_right]
      apply (Submodule.mem_orthogonal V h).mpr
      let W : Submodule ℝ E := {
        carrier := {w | inner ℝ w h = 0}
        zero_mem' := inner_zero_left _
        add_mem' := by intro x y hx hy; change inner ℝ (x + y) h = 0; rw [inner_add_left, show inner ℝ x h = 0 from hx, show inner ℝ y h = 0 from hy, add_zero]
        smul_mem' := by intro l x hx; change inner ℝ (l • x) h = 0; rw [real_inner_smul_left, show inner ℝ x h = 0 from hx, mul_zero] }
      have hsub : V ≤ W := by
        apply Submodule.span_le.mpr
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        change inner ℝ w h = 0
        rcases hw with rfl | rfl
        · rw [← huj, inner_add_left, real_inner_smul_left a h, real_inner_smul_left c h, hh1, hh2]; ring
        · rw [← huk, inner_sub_left, real_inner_smul_left a h, real_inner_smul_left c h, hh1, hh2]; ring
      exact fun w hw => hsub hw
    have ht0 : A j k * t0 = (b j + b k) / 2 := by dsimp [t0]; field_simp
    have hs0 : B j k * s0 = (b j - b k) / 2 := by dsimp [s0]; field_simp
    let P (z : E) := z - inner ℝ a z • a - inner ℝ c z • c
    let Y (h : E) (t s : ℝ) : E := h + t • a + s • c
    let C (h : E) := h + v0
    let L (h : E) := radius (C h)
    have hL (h : E) : 0 < L h := by have := hrad1 (C h); change 0 < radius (C h); linarith
    have hL1 (h : E) : 1 ≤ L h := hrad1 _
    have hCY (h : E) : C h = Y h t0 s0 := by dsimp [C, v0, Y]; abel
    have hCYsub (h : E) (t s : ℝ) : Y h t s - C h = (t - t0) • a + (s - s0) • c := by
      dsimp [Y, C, v0]; module
    have hdiff (h : E) (t s : ℝ) : ‖Y h t s - C h‖ ≤ |t - t0| + |s - s0| := by
      rw [hCYsub]
      exact (norm_add_le _ _).trans_eq (by rw [norm_smul (t - t0) a, norm_smul (s - s0) c, ha, hc, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs])
    have hFcoords (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) (t s : ℝ) :
        F j (Y h t s) = A j k * (t - t0) + B j k * (s - s0) ∧
        F k (Y h t s) = A j k * (t - t0) - B j k * (s - s0) := by
      rcases hcoords h hh1 hh2 t s with ⟨ht, hs⟩
      constructor <;> dsimp only [F, Y]
      · rw [← huj, inner_add_left, real_inner_smul_left a, real_inner_smul_left c, ht, hs, mul_sub, mul_sub, ht0, hs0]; ring
      · rw [← huk, inner_sub_left, real_inner_smul_left a, real_inner_smul_left c, ht, hs, mul_sub, mul_sub, ht0, hs0]; ring
    have hcenter (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) :
        F j (C h) = 0 ∧ F k (C h) = 0 := by
      rw [hCY]
      simpa using hFcoords h hh1 hh2 t0 s0
    have hbase (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) : |t0| ≤ L h ∧ |s0| ≤ L h := by
      have hv := hradproj (C h) jk
      change ‖proj j k (h + v0)‖ ≤ L h at hv
      rw [hproj_x h hh1 hh2] at hv
      have hta : inner ℝ a v0 = t0 := by simpa only [zero_add, v0] using (hcoords 0 (inner_zero_right _) (inner_zero_right _) t0 s0).1
      have hsc : inner ℝ c v0 = s0 := by simpa only [zero_add, v0] using (hcoords 0 (inner_zero_right _) (inner_zero_right _) t0 s0).2
      constructor
      · simpa [Real.norm_eq_abs, ha, hta] using (norm_inner_le_norm (𝕜 := ℝ) a v0).trans (by simpa [ha] using hv)
      · simpa [Real.norm_eq_abs, hc, hsc] using (norm_inner_le_norm (𝕜 := ℝ) c v0).trans (by simpa [hc] using hv)
    let It := Set.Icc t0 (t0 + eps / A j k)
    let Is := Set.Icc (s0 - eps / (2 * B j k)) (s0 + eps / (2 * B j k))
    have htubeRect (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) (t s : ℝ)
        (hz : Y h t s ∈ Tube j k) : t ∈ It ∧ s ∈ Is := by
      rcases hFcoords h hh1 hh2 t s with ⟨hj, hk⟩
      obtain ⟨_, h1,h2,h3,h4,_⟩ := hz
      rw [hj] at h1 h2
      rw [hk] at h3 h4
      have h5 : t - t0 ≤ eps / A j k := (le_div_iff₀ hA).mpr (by linarith)
      have h6 : 0 ≤ t - t0 := nonneg_of_mul_nonneg_right (show A j k * (t - t0) ≥ 0 by linarith) hA
      have h7 : s - s0 ≤ eps / (2 * B j k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h8 : s0 - s ≤ eps / (2 * B j k) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hrectDiff (h : E) (t s : ℝ) (ht : t ∈ It) (hs : s ∈ Is) :
        |t - t0| + |s - s0| ≤ eps * K j k := by
      obtain ⟨ht1, ht2⟩ := ht
      obtain ⟨hs1, hs2⟩ := hs
      have ht' : |t - t0| ≤ eps / A j k := by rw [abs_of_nonneg (sub_nonneg.mpr ht1)]; linarith
      have hs' : |s - s0| ≤ eps / (2 * B j k) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hh : eps / (2 * B j k) ≤ eps / B j k := by
        apply div_le_div_of_nonneg_left heps.le hB
        linarith
      dsimp [K]
      rw [mul_add, ← div_eq_mul_one_div, ← div_eq_mul_one_div]
      linarith
    have hTubeCenter (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) (t s : ℝ)
        (hz : Y h t s ∈ Tube j k) : Ridge j k (C h) ∧ L h ≤ M + 1 := by
      have hh := htubeRect h hh1 hh2 t s hz
      have hd := (hdiff h t s).trans (hrectDiff h t s hh.1 hh.2)
      obtain ⟨hcut,_,_,_,_,ho⟩ := hz
      have hd' : ‖Y h t s - C h‖ < delta / 2 := hd.trans_lt ((hsmall j k).trans_le (min_le_left _ _))
      have hd'' : ‖Y h t s - C h‖ < 1 := by
        refine hd.trans_lt ((hsmall j k).trans_le ((min_le_right _ _).trans ?_))
        have hp' : 0 < 4 * (M + 1) := by linarith
        apply (div_le_iff₀ hp').mpr
        linarith
      rcases hcenter h hh1 hh2 with ⟨hj,hk⟩
      refine ⟨⟨hj,hk,?_⟩,?_⟩
      · intro i hij hik
        have hv := (abs_le.mp (hinner i (Y h t s - C h))).1
        rw [← hF] at hv
        linarith [ho i hij hik]
      · have hl := hrad (C h) (Y h t s)
        rw [norm_sub_rev] at hl
        change radius (C h) ≤ M + 1
        linarith
    have hP (h : E) (hh1 : inner ℝ a h = 0) (hh2 : inner ℝ c h = 0) (t s : ℝ) : P (Y h t s) = h := by
      rcases hcoords h hh1 hh2 t s with ⟨ht, hs⟩
      dsimp only [P]
      rw [ht, hs]
      dsimp [Y]
      abel
    have hPY (z : E) : Y (P z) (inner ℝ a z) (inner ℝ c z) = z := by dsimp [Y, P]; abel
    let Rt (h : E) := Set.Ioc (t0 + 1 / (8 * L h)) (t0 + 1 / (4 * L h))
    let Rs (h : E) := Set.Ioc (s0 - B j k / (8 * L h)) (s0 + B j k / (8 * L h))
    let S : Set E := {z | Ridge j k (C (P z)) ∧ inner ℝ a z ∈ Rt (P z) ∧ inner ℝ c z ∈ Rs (P z)}
    have hmP : Continuous P := by dsimp [P]; fun_prop
    have hmC : Continuous C := by dsimp [C]; fun_prop
    have hmLP : Measurable (fun z => L (P z)) := hradm.comp (hmC.comp hmP).measurable
    have hmS : MeasurableSet S := by
      have hmCP := (hmC.comp hmP).measurable
      have hm1 : Measurable (fun z => inner ℝ a z) := (by fun_prop : Continuous fun z : E => inner ℝ a z).measurable
      have hm2 : Measurable (fun z => inner ℝ c z) := (by fun_prop : Continuous fun z : E => inner ℝ c z).measurable
      have hmR : MeasurableSet {z : E | Ridge j k (C (P z))} := by
        have ho : MeasurableSet {z : E | ∀ i : J, i ≠ j → i ≠ k → F i (C (P z)) < 0} := by
          simp only [Set.setOf_forall]
          exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
            MeasurableSet.iInter fun _ => measurableSet_lt ((hmF i).comp hmCP) measurable_const
        have he (i : J) : MeasurableSet {z : E | F i (C (P z)) = 0} :=
          ((hmF i).comp hmCP) (measurableSet_eq (a := (0 : ℝ)))
        exact (he j).inter ((he k).inter ho)
      have hmdiv (x y : ℝ) : Measurable (fun z => x / (y * L (P z))) :=
        measurable_const.div (measurable_const.mul hmLP)
      exact hmR.inter (((measurableSet_lt (measurable_const.add (hmdiv 1 8)) hm1).inter
        (measurableSet_le hm1 (measurable_const.add (hmdiv 1 4)))).inter
        ((measurableSet_lt (measurable_const.sub (hmdiv (B j k) 8)) hm2).inter
        (measurableSet_le hm2 (measurable_const.add (hmdiv (B j k) 8)))))
    have hpDiff (h : E) (t s : ℝ) (ht : t ∈ Rt h) (hs : s ∈ Rs h) :
        |t - t0| + |s - s0| ≤ 1 / (2 * L h) := by
      obtain ⟨ht1,ht2⟩ := ht
      obtain ⟨hs1,hs2⟩ := hs
      have h8 : 0 < 8 * L h := by have := hL h; positivity
      have htpos : 0 < t - t0 := by linarith [div_pos (by norm_num : (0 : ℝ) < 1) h8]
      have hs' : |s - s0| ≤ B j k / (8 * L h) := abs_le.mpr ⟨by linarith, by linarith⟩
      have hs'' := div_le_div_of_nonneg_right hABle.2 h8.le
      have hid : 1 / (4 * L h) + 1 / (8 * L h) ≤ 1 / (2 * L h) := by
        have hp := hL h
        field_simp
        linarith
      rw [abs_of_pos htpos]
      linarith
    have hpRadius (h : E) (t s : ℝ) (ht : t ∈ Rt h) (hs : s ∈ Rs h) : L h / 2 ≤ radius (Y h t s) := by
      have hd := (hdiff h t s).trans (hpDiff h t s ht hs)
      have hh := hrad (C h) (Y h t s)
      rw [norm_sub_rev] at hh
      change L h ≤ radius (Y h t s) + ‖Y h t s - C h‖ at hh
      have hhalf : 1 / (2 * L h) ≤ 1 / 2 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        linarith [hL1 h]
      linarith [hL1 h]
    have hSsub : S ⊆ Patch j k := by
      intro z hz
      let h := P z
      let t := inner ℝ a z
      let s := inner ℝ c z
      obtain ⟨hR, ht, hs⟩ : Ridge j k (C h) ∧ t ∈ Rt h ∧ s ∈ Rs h := hz
      have he : Y h t s = z := hPY z
      let al := (t - t0) / A j k
      let be := (s - s0) / B j k
      have hp : 0 < 8 * L h := by have := hL h; positivity
      have ht' : 1 / (8 * L h) < t - t0 := by have := ht.1; linarith
      have hpos : 0 < t - t0 := (div_pos (by norm_num) hp).trans ht'
      have hal : t - t0 ≤ al := by
        dsimp only [al]
        apply (le_div_iff₀ hA).mpr
        simpa using mul_le_mul_of_nonneg_left hABle.1 hpos.le
      have hs' : |s - s0| ≤ B j k / (8 * L h) := abs_le.mpr ⟨by have := hs.1; linarith, by have := hs.2; linarith⟩
      have hbe : |be| ≤ 1 / (8 * L h) := by
        rw [show be = (s - s0) / B j k from rfl, abs_div, abs_of_pos hB]
        apply (div_le_iff₀ hB).mpr
        simpa only [div_mul_eq_mul_div, one_mul] using hs'
      have hbel := abs_le.mp hbe
      have hAe : al * A j k = t - t0 := div_mul_cancel₀ _ hA.ne'
      have hBe : be * B j k = s - s0 := div_mul_cancel₀ _ hB.ne'
      have hx : z - C h = (t - t0) • a + (s - s0) • c := he ▸ hCYsub h t s
      have hx' : z - C h = ((al + be) / 2) • u j + ((al - be) / 2) • u k := by
        rw [hx, ← huj, ← huk, ← hAe, ← hBe]
        module
      refine ⟨C h, hR, (al + be) / 2, (al - be) / 2, by linarith, by linarith, hx', ?_, ?_⟩
      · apply norm_pos_iff.mpr
        intro hz0
        have hi : inner ℝ a (z - C h) = t - t0 := by
          rw [hx, inner_add_right, real_inner_smul_right a a, real_inner_smul_right a c, haa, hac]
          ring
        rw [hz0, inner_zero_right] at hi
        linarith
      · rw [← he]
        exact (hdiff h t s).trans (hpDiff h t s ht hs)
    have hg := standard_euclidean_gaussian_pair_coordinates_e7f2ea40 Q r hr G hG hGaussian hMean hCov a c ha hc hac
    refine ⟨S, hmS, hSsub, ?_⟩
    let Wt : E → ENNReal := (Tube j k).indicator 1
    let Ws : E → ENNReal := S.indicator (fun z => ENNReal.ofReal (radius z ^ 2))
    have hmWt : Measurable Wt := measurable_const.indicator (hmTube j k)
    have hmWs : Measurable Ws := (hradm.pow_const 2).ennreal_ofReal.indicator hmS
    have hstep (w : E → ENNReal) (hw : Measurable w) (h : E) (t : ℝ) :
        Measurable (fun s => w (Y h t s)) := by
      apply hw.comp
      dsimp only [Y]
      exact (by fun_prop : Continuous fun s : ℝ => h + t • a + s • c).measurable
    have hstep₂ (w : E → ENNReal) (hw : Measurable w) (h : E) :
        Measurable (fun t => ∫⁻ s, w (Y h t s) ∂gamma) := by
      exact (hw.comp (by fun_prop : Continuous fun q : ℝ × ℝ => h + q.1 • a + q.2 • c).measurable).lintegral_prod_right' (ν := gamma)
    have hstep₃ (w : E → ENNReal) (hw : Measurable w) :
        Measurable (fun h => ∫⁻ t, ∫⁻ s, w (Y h t s) ∂gamma ∂gamma) := by
      have hm : Measurable (fun q : E × ℝ => ∫⁻ s, w (Y q.1 q.2 s) ∂gamma) := by
        exact (hw.comp (by fun_prop : Continuous fun q : (E × ℝ) × ℝ => q.1.1 + q.1.2 • a + q.2 • c).measurable).lintegral_prod_right' (ν := gamma)
      exact hm.lintegral_prod_right' (ν := gamma)
    let H : Measure E := Measure.map (P ∘ Z) Q
    have hmPZ : Measurable (P ∘ Z) := hmP.measurable.comp hmZ
    have hH : H Set.univ = 1 := by
      dsimp only [H]; rw [Measure.map_apply hmPZ MeasurableSet.univ]; simp [IsProbabilityMeasure.measure_univ]
    have horth : ∀ᵐ h ∂H, inner ℝ a h = 0 ∧ inner ℝ c h = 0 := by
      let O : Set E := {h | inner ℝ a h = 0 ∧ inner ℝ c h = 0}
      have hmO : MeasurableSet O := by
        have hm (v : E) : MeasurableSet {h : E | inner ℝ v h = 0} :=
          (by fun_prop : Continuous fun h : E => inner ℝ v h).measurable (measurableSet_eq (a := (0 : ℝ)))
        exact (hm a).inter (hm c)
      have hO : H O = 1 := hg.2.1
      rw [ae_iff]
      change H Oᶜ = 0
      rw [measure_compl hmO (by rw [hO]; simp), hH, hO, tsub_self]
    have hmapT : Q (D j k) = ∫⁻ h, ∫⁻ t, ∫⁻ s, Wt (Y h t s) ∂gamma ∂gamma ∂H := by
      calc
        _ = ∫⁻ ω, Wt (Z ω) ∂Q := (lintegral_indicator_one (hmZ (hmTube j k))).symm
        _ = _ := hg.2.2 Wt hmWt
    have hmapS : (∫⁻ ω, (Z ⁻¹' S).indicator (fun ω => ENNReal.ofReal (radius (Z ω) ^ 2)) ω ∂Q) =
        ∫⁻ h, ∫⁻ t, ∫⁻ s, Ws (Y h t s) ∂gamma ∂gamma ∂H := by
      refine Eq.trans (lintegral_congr fun ω => ?_) (hg.2.2 Ws hmWs)
      change (Z ⁻¹' S).indicator (fun ω => ENNReal.ofReal (radius (Z ω) ^ 2)) ω = S.indicator (fun z => ENNReal.ofReal (radius z ^ 2)) (Z ω)
      by_cases hz : Z ω ∈ S
      · rw [Set.indicator_of_mem (show ω ∈ Z ⁻¹' S from hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (show ω ∉ Z ⁻¹' S from hz), Set.indicator_of_notMem hz]
    rw [hmapT, hmapS, ← lintegral_const_mul _ (hstep₃ Wt hmWt), ← lintegral_const_mul _ (hstep₃ Ws hmWs)]
    apply lintegral_mono_ae
    filter_upwards [horth] with h hh
    rcases hh with ⟨hh1,hh2⟩
    change ENNReal.ofReal (weight j k) * (∫⁻ t, ∫⁻ s, Wt (Y h t s) ∂gamma ∂gamma) ≤
      ENNReal.ofReal (65536 * eps ^ 2) * (∫⁻ t, ∫⁻ s, Ws (Y h t s) ∂gamma ∂gamma)
    by_cases hsome : ∃ t s, Y h t s ∈ Tube j k
    swap
    · push_neg at hsome
      simp [Wt, Set.indicator_of_notMem (hsome _ _)]
    obtain ⟨tw, sw, hw⟩ := hsome
    obtain ⟨hRidge, hcut⟩ := hTubeCenter h hh1 hh2 tw sw hw
    obtain ⟨hbt,hbs⟩ := hbase h hh1 hh2
    have htiny : eps * K j k ≤ 1 / (2 * L h) := by
      apply (hsmall j k).le.trans ((min_le_right _ _).trans _)
      apply div_le_div_of_nonneg_left (by norm_num) (by have := hL h; positivity)
      linarith
    have htd (t : ℝ) (ht : t ∈ It) : |t - t0| ≤ 1 / (2 * L h) := by
      have hp : 0 ≤ eps / (2 * B j k) := by positivity
      have hs : s0 ∈ Is := ⟨by linarith, by linarith⟩
      have hh := hrectDiff h t s0 ht hs
      linarith [htiny, abs_nonneg (s0 - s0)]
    have hsd (s : ℝ) (hs : s ∈ Is) : |s - s0| ≤ 1 / (2 * L h) := by
      have hp : 0 ≤ eps / A j k := by positivity
      have ht : t0 ∈ It := ⟨le_rfl, by linarith⟩
      have hh := hrectDiff h t0 s ht hs
      linarith [htiny, abs_nonneg (t0 - t0)]
    have htPatch (t : ℝ) (ht : t ∈ Set.Icc (t0 + 1 / (8 * L h)) (t0 + 1 / (4 * L h))) : |t - t0| ≤ 1 / (2 * L h) := by
      have hp := hL h
      have h1 : 0 ≤ t - t0 := by linarith [ht.1, show 0 ≤ 1 / (8 * L h) by positivity]
      rw [abs_of_nonneg h1]
      have hh : 1 / (4 * L h) ≤ 1 / (2 * L h) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith
      linarith [ht.2]
    have hsPatch (s : ℝ) (hs : s ∈ Set.Icc (s0 - B j k / (8 * L h)) (s0 + B j k / (8 * L h))) : |s - s0| ≤ 1 / (2 * L h) := by
      have hp := hL h
      have hh : B j k / (8 * L h) ≤ 1 / (2 * L h) :=
        (div_le_div_of_nonneg_right hABle.2 (by positivity)).trans (by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith)
      exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hrect (I₁ I₂ : Set ℝ) (hm₁ : MeasurableSet I₁) (hm₂ : MeasurableSet I₂) (d : ENNReal) :
        (∫⁻ t, ∫⁻ s, I₁.indicator (fun _ => I₂.indicator (fun _ => d) s) t ∂gamma ∂gamma) =
          d * (gamma I₁ * gamma I₂) := by
      simp only [Set.indicator_apply]
      have hinner' (t : ℝ) : (∫⁻ s, if t ∈ I₁ then if s ∈ I₂ then d else 0 else 0 ∂gamma) =
          I₁.indicator (fun _ => d * gamma I₂) t := by
        by_cases ht : t ∈ I₁
        · simp only [ht, if_true, Set.indicator_of_mem ht]
          change (∫⁻ s, I₂.indicator (fun _ => d) s ∂gamma) = _
          rw [lintegral_indicator hm₂, setLIntegral_const]
        · simp [ht, Set.indicator_of_notMem ht]
      simp only [hinner']
      rw [lintegral_indicator hm₁, setLIntegral_const]
      ac_rfl
    have hUp : (∫⁻ t, ∫⁻ s, Wt (Y h t s) ∂gamma ∂gamma) ≤ gamma It * gamma Is := by
      rw [← one_mul (gamma It * gamma Is), ← hrect It Is measurableSet_Icc measurableSet_Icc 1]
      apply lintegral_mono
      intro t
      apply lintegral_mono
      intro s
      by_cases hz : Y h t s ∈ Tube j k
      · obtain ⟨ht, hs⟩ := htubeRect h hh1 hh2 t s hz
        change (Tube j k).indicator (fun _ => (1 : ENNReal)) (Y h t s) ≤
          It.indicator (fun _ => Is.indicator (fun _ => (1 : ENNReal)) s) t
        rw [Set.indicator_of_mem hz, Set.indicator_of_mem ht, Set.indicator_of_mem hs]
      · change (Tube j k).indicator (fun _ => (1 : ENNReal)) (Y h t s) ≤ _
        rw [Set.indicator_of_notMem hz]
        exact zero_le _
    have hLow : ENNReal.ofReal ((L h / 2) ^ 2) * (gamma (Rt h) * gamma (Rs h)) ≤
        ∫⁻ t, ∫⁻ s, Ws (Y h t s) ∂gamma ∂gamma := by
      rw [← hrect (Rt h) (Rs h) measurableSet_Ioc measurableSet_Ioc]
      apply lintegral_mono
      intro t
      apply lintegral_mono
      intro s
      by_cases ht : t ∈ Rt h
      · by_cases hs : s ∈ Rs h
        · have hz : Y h t s ∈ S := by
            change Ridge j k (C (P (Y h t s))) ∧ inner ℝ a (Y h t s) ∈ Rt (P (Y h t s)) ∧ inner ℝ c (Y h t s) ∈ Rs (P (Y h t s))
            rw [hP h hh1 hh2, (hcoords h hh1 hh2 t s).1, (hcoords h hh1 hh2 t s).2]
            exact ⟨hRidge, ht, hs⟩
          simp only [Ws, Set.indicator_of_mem hz, Set.indicator_of_mem ht, Set.indicator_of_mem hs]
          apply ENNReal.ofReal_le_ofReal
          have hh := hpRadius h t s ht hs
          have hp := hL h
          gcongr
        · simp only [Set.indicator_of_mem ht, Set.indicator_of_notMem hs, zero_le]
      · simp only [Set.indicator_of_notMem ht, zero_le]
    let UT := (3 * φ t0) * (eps / A j k)
    let US := (3 * φ s0) * (eps / B j k)
    let LT := (φ t0 / 3) * (1 / (8 * L h))
    let LS := (φ s0 / 3) * (B j k / (4 * L h))
    have gUT : gamma It ≤ ENNReal.ofReal UT := by
      have hh := (hinterval t0 (L h) t0 (t0 + eps / A j k) (hL1 h) hbt htd).1
      rwa [show t0 + eps / A j k - t0 = eps / A j k by ring] at hh
    have gUS : gamma Is ≤ ENNReal.ofReal US := by
      have hh := (hinterval s0 (L h) _ _ (hL1 h) hbs hsd).1
      have he : s0 + eps / (2 * B j k) - (s0 - eps / (2 * B j k)) = eps / B j k := by ring
      rwa [he] at hh
    have gLT : ENNReal.ofReal LT ≤ gamma (Rt h) := by
      have hh := (hinterval t0 (L h) _ _ (hL1 h) hbt htPatch).2
      have he : t0 + 1 / (4 * L h) - (t0 + 1 / (8 * L h)) = 1 / (8 * L h) := by ring
      rwa [he] at hh
    have gLS : ENNReal.ofReal LS ≤ gamma (Rs h) := by
      have hh := (hinterval s0 (L h) _ _ (hL1 h) hbs hsPatch).2
      have he : s0 + B j k / (8 * L h) - (s0 - B j k / (8 * L h)) = B j k / (4 * L h) := by ring
      rwa [he] at hh
    have hw' : weight j k ≤ 3 * A j k * B j k ^ 2 := by
      rcases hAB j k with ⟨hα,hβ⟩
      have hs : Real.sqrt (1 + rho j k) ≤ (3 / 2) * A j k := by
        rw [← hα, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hA.le]
        have hh : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
        exact mul_le_mul_of_nonneg_right hh hA.le
      calc
        weight j k = (1 - rho j k) * Real.sqrt (1 + rho j k) := rfl
        _ ≤ (1 - rho j k) * ((3 / 2) * A j k) := mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr (abs_le.mp (hrho j k)).2)
        _ = _ := by rw [← hβ]; ring
    have hφt := hφ0 t0
    have hφs := hφ0 s0
    have hp := hL h
    have hUT : 0 ≤ UT := by dsimp [UT]; positivity
    have hUS : 0 ≤ US := by dsimp [US]; positivity
    have hLT : 0 ≤ LT := by dsimp [LT]; positivity
    have hLS : 0 ≤ LS := by dsimp [LS]; positivity
    have hnum : weight j k * (UT * US) ≤ (65536 * eps ^ 2) * ((L h / 2) ^ 2 * (LT * LS)) := by
      calc
        _ ≤ (3 * A j k * B j k ^ 2) * (UT * US) := mul_le_mul_of_nonneg_right hw' (mul_nonneg hUT hUS)
        _ = 27 * (eps ^ 2 * φ t0 * φ s0 * B j k) := by dsimp [UT, US]; field_simp; ring
        _ ≤ (512 / 9) * (eps ^ 2 * φ t0 * φ s0 * B j k) := by
          gcongr <;> norm_num
        _ = _ := by dsimp [LT, LS]; field_simp; ring
    calc
      _ ≤ ENNReal.ofReal (weight j k) * (gamma It * gamma Is) := mul_le_mul_left' hUp _
      _ ≤ ENNReal.ofReal (weight j k) * (ENNReal.ofReal UT * ENNReal.ofReal US) :=
        mul_le_mul_left' (mul_le_mul' gUT gUS) _
      _ ≤ ENNReal.ofReal (65536 * eps ^ 2) * (ENNReal.ofReal ((L h / 2) ^ 2) * (ENNReal.ofReal LT * ENNReal.ofReal LS)) := by
        rw [← ENNReal.ofReal_mul hUT, ← ENNReal.ofReal_mul (hweight j k),
          ← ENNReal.ofReal_mul hLT, ← ENNReal.ofReal_mul (sq_nonneg (L h / 2)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (65536 : ℝ) * eps ^ 2)]
        exact ENNReal.ofReal_le_ofReal hnum
      _ ≤ ENNReal.ofReal (65536 * eps ^ 2) * (ENNReal.ofReal ((L h / 2) ^ 2) * (gamma (Rt h) * gamma (Rs h))) := by
        exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul' gLT gLS) _) _
      _ ≤ _ := mul_le_mul_left' hLow _
  choose S hmS hsubS hcomp using hpair
  let shellΩ : Set Ω := Z ⁻¹' Shell
  let R : Ω → ℝ := fun ω => radius (Z ω) ^ 2
  let W : Ω → ENNReal := fun ω => ENNReal.ofReal (R ω)
  have hmR : Measurable R := (hradm.comp hmZ).pow_const 2
  have hmW : Measurable W := hmR.ennreal_ofReal
  have hnon : ∀ ω, 0 ≤ R ω := fun _ => sq_nonneg _
  have hSΩ (jk : ↥pairs) : Z ⁻¹' S jk ⊆ shellΩ := fun _ hw =>
    hpatchShell jk.val.1 jk.val.2 (hsubS jk hw)
  have hsumW (ω : Ω) : (∑ jk : ↥pairs, (Z ⁻¹' S jk).indicator W ω) ≤ shellΩ.indicator W ω := by
    by_cases hex : ∃ jk : ↥pairs, ω ∈ Z ⁻¹' S jk
    · obtain ⟨jk, hjk⟩ := hex
      rw [Finset.sum_eq_single jk, Set.indicator_of_mem hjk, Set.indicator_of_mem (hSΩ jk hjk)]
      · intro lm _ hne
        apply Set.indicator_of_notMem
        intro hlm
        exact Set.disjoint_left.mp (hpatchDisj lm jk hne) (hsubS lm hlm) (hsubS jk hjk)
      · simp
    · push_neg at hex
      simp only [Set.indicator_of_notMem (hex _), Finset.sum_const_zero, zero_le]
  let κ : ENNReal := ENNReal.ofReal (65536 * eps ^ 2)
  have hsum : (∑ jk : ↥pairs, ENNReal.ofReal (weight jk.val.1 jk.val.2) * Q (D jk.val.1 jk.val.2)) ≤
      κ * ∫⁻ ω, shellΩ.indicator W ω ∂Q := by
    calc
      _ ≤ ∑ jk : ↥pairs, κ * ∫⁻ ω, (Z ⁻¹' S jk).indicator W ω ∂Q :=
        Finset.sum_le_sum fun jk _ => hcomp jk
      _ = κ * (∫⁻ ω, ∑ jk : ↥pairs, (Z ⁻¹' S jk).indicator W ω ∂Q) := by
        rw [lintegral_finset_sum _ (fun jk _ => hmW.indicator (hmZ (hmS jk))), Finset.mul_sum]
      _ ≤ _ := mul_le_mul_left' (lintegral_mono hsumW) κ
  have hgaussZ : IsGaussian (Measure.map Z Q) := by
    let L := (EuclideanSpace.equiv (Fin r) ℝ).symm.toContinuousLinearMap
    have h := isGaussian_map (μ := Measure.map G Q) L
    rw [Measure.map_map L.continuous.measurable hG] at h
    exact h
  have hLp : MemLp Z 2 Q := by
    exact (memLp_map_measure_iff (g := id) continuous_id.aestronglyMeasurable hmZ.aemeasurable).mp
      (IsGaussian.memLp_two_id (μ := Measure.map Z Q))
  have hnorm2 : Integrable (fun ω => ‖Z ω‖ ^ 2) Q := hLp.norm.integrable_sq
  have hiR : Integrable R Q := by
    refine ((integrable_const (2 : ℝ)).add (hnorm2.const_mul 2)).mono' hmR.aestronglyMeasurable ?_
    filter_upwards [] with ω
    have h := hrad_upper (Z ω)
    have hp := hrad1 (Z ω)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon ω)]
    change radius (Z ω) ^ 2 ≤ 2 + 2 * ‖Z ω‖ ^ 2
    have hs : radius (Z ω) ^ 2 ≤ (1 + ‖Z ω‖) ^ 2 := by gcongr <;> linarith
    nlinarith [sq_nonneg (‖Z ω‖ - 1)]
  have hfin : (∫⁻ ω, W ω ∂Q) < ⊤ := (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hnon)).mp hiR.hasFiniteIntegral
  have hfinS : (∫⁻ ω, shellΩ.indicator W ω ∂Q) ≠ ⊤ := by
    apply ne_of_lt ((lintegral_mono ?_).trans_lt hfin)
    intro ω
    by_cases h : ω ∈ shellΩ
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]; exact zero_le _
  have hmShellΩ : MeasurableSet shellΩ := hmZ hmShell
  have hrealS : (∫⁻ ω, shellΩ.indicator W ω ∂Q).toReal = ∫ ω in shellΩ, R ω ∂Q := by
    rw [lintegral_indicator hmShellΩ]
    exact (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hnon) hmR.aestronglyMeasurable).symm
  have hκfin : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hκfin hfinS) hsum
  rw [ENNReal.toReal_sum (fun jk _ => ENNReal.mul_ne_top (by simp) (measure_ne_top Q _)), ENNReal.toReal_mul, hrealS] at hreal
  have heκ : κ.toReal = 65536 * eps ^ 2 := ENNReal.toReal_ofReal (by positivity)
  rw [heκ] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hweight _ _)] at hreal
  have hatt : pairs.attach = (Finset.univ : Finset ↥pairs) := by ext; simp
  rw [← hatt] at hreal
  rw [Finset.sum_attach pairs (fun jk => weight jk.1 jk.2 * (Q (D jk.1 jk.2)).toReal)] at hreal
  exact hreal
  /- @proof-region region.target-node.session.ebd50cbaf35bd720 end -/

end Statlib.Imported

