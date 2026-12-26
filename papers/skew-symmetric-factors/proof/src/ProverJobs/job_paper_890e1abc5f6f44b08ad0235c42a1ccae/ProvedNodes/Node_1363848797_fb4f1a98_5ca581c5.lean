import Lean
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Vocabulary
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Base
import ProverJobs.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.ExternalNodes.Node_f9016d0889b0c03e9436

namespace PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_890e1abc5f6f44b08ad0235c42a1ccae.Statlib.Imported
open scoped Matrix.Norms.L2Operator

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem sizewise_skew_noise_edge_tail_tendsto_zero_fb4f1a98 : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (eps : (m : ℕ) → SkewSpikeNoiseIndexAt m → Ω → ℝ)
    (hMeasurable : ∀ (m : ℕ) (p : SkewSpikeNoiseIndexAt m), Measurable (eps m p))
    (hIndependent : ∀ m : ℕ, iIndepFun (eps m) μ)
    (hIdentical : ∀ (m l : ℕ) (p : SkewSpikeNoiseIndexAt m)
      (q : SkewSpikeNoiseIndexAt l), IdentDistrib (eps m p) (eps l q) μ μ)
    (hMean : ∀ (m : ℕ) (p : SkewSpikeNoiseIndexAt m), (∫ ω, eps m p ω ∂μ) = 0)
    (hVariance : ∀ (m : ℕ) (p : SkewSpikeNoiseIndexAt m), variance (eps m p) μ = 1)
    (hMoments : ∀ (m : ℕ) (p : SkewSpikeNoiseIndexAt m) (k : ℕ),
      Integrable (fun ω : Ω => |eps m p ω| ^ k) μ)
    (d : ℝ) (hd : 0 < d),
    let W (m : ℕ) (ω : Ω) : Matrix (Fin m) (Fin m) ℂ :=
      fun a b => Complex.I * (skewSpikeNoiseAt m (eps m) ω a b : ℂ) /
        (Real.sqrt (m : ℝ) : ℂ)
    Tendsto (fun n : ℕ => μ {ω : Ω | 2 + d < ‖W (n + 2) ω‖})
      atTop (𝓝 0) := by
  /- @proof-region region.target-node.session.bd306c216fda70ad begin -/
  intro Ω _ μ _ eps hMeasurable hIndependent hIdentical hMean hVariance hMoments d hd W
  classical
  let p₀ : SkewSpikeNoiseIndexAt 2 := ⟨(0, 1), by decide⟩
  let ν : Measure ℝ := Measure.map (eps 2 p₀) μ
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (hMeasurable 2 p₀).aemeasurable
  let J := {p : ℕ × ℕ // p.1 ≤ p.2}
  let Q : Measure (J → ℝ) := Measure.infinitePi (fun _ : J => ν)
  letI : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  let g : ℝ → ℂ := fun x => Complex.I * (x : ℂ)
  have hg : Measurable g := measurable_const.mul Complex.measurable_ofReal
  have hEval (j : J) : IdentDistrib (fun z : J → ℝ => z j) (eps 2 p₀) Q μ :=
    ⟨(measurable_pi_apply j).aemeasurable, (hMeasurable 2 p₀).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : J => ν) j⟩
  have hProj : iIndepFun (fun (j : J) (z : J → ℝ) => z j) Q :=
    iIndepFun_infinitePi (P := fun _ : J => ν) (X := fun _ : J => id) (fun _ => measurable_id)
  let X (a b : ℕ) (z : J → ℝ) : ℂ :=
    if h : a < b then g (z ⟨(a, b), h.le⟩)
    else if h' : b < a then -g (z ⟨(b, a), h'.le⟩) else 0
  have hXlt (a b : ℕ) (h : a < b) (z : J → ℝ) :
      X a b z = g (z ⟨(a, b), h.le⟩) := by simp [X, h]
  have hXgt (a b : ℕ) (h : b < a) (z : J → ℝ) :
      X a b z = -g (z ⟨(b, a), h.le⟩) := by simp [X, h, not_lt_of_ge h.le]
  have hXdiag (a : ℕ) : X a a = fun _ => 0 := by funext z; simp [X]
  have hXmeas (a b : ℕ) : Measurable (X a b) := by
    rcases lt_trichotomy a b with h | rfl | h
    · have hm : Measurable (fun z : J → ℝ => z ⟨(a, b), h.le⟩) := measurable_pi_apply _
      change Measurable (fun z => X a b z)
      simpa only [hXlt a b h, Function.comp_def] using hg.comp hm
    · rw [hXdiag]; exact measurable_const
    · have hm : Measurable (fun z : J → ℝ => z ⟨(b, a), h.le⟩) := measurable_pi_apply _
      change Measurable (fun z => X a b z)
      simpa only [hXgt a b h, Function.comp_def] using (hg.comp hm).neg
  have hXindep : iIndepFun (fun p : J => X p.val.1 p.val.2) Q := by
    let f (p : J) (x : ℝ) : ℂ := if p.val.1 < p.val.2 then g x else 0
    have hf (p : J) : Measurable (f p) := by
      by_cases hp : p.val.1 < p.val.2 <;> simp [f, hp, hg, measurable_const]
    convert hProj.comp f hf using 1
    funext p z
    by_cases hp : p.val.1 < p.val.2
    · rw [hXlt _ _ hp]; simp [f, hp]
    · have heq : p.val.1 = p.val.2 := le_antisymm p.property (not_lt.mp hp)
      rw [← heq, hXdiag]; simp [f, hp]
  have hConj (a b : ℕ) (z : J → ℝ) : X b a z = star (X a b z) := by
    rcases lt_trichotomy a b with h | rfl | h
    · rw [hXlt _ _ h, hXgt _ _ h]
      simp [g]
    · simp [hXdiag]
    · rw [hXlt _ _ h, hXgt _ _ h]
      simp [g]
  have hDiag (a : ℕ) : IdentDistrib (X a a) (X 0 0) Q Q := by
    simp only [hXdiag]
    exact ⟨measurable_const.aemeasurable, measurable_const.aemeasurable, rfl⟩
  have hG (a b : ℕ) (h : a < b) :
      IdentDistrib (X a b) (fun ω => g (eps 2 p₀ ω)) Q μ := by
    have hh := (hEval ⟨(a, b), h.le⟩).comp hg
    change IdentDistrib (fun z => X a b z) _ _ _
    simpa only [hXlt a b h, Function.comp_def] using hh
  have hUpper (a b : ℕ) (h : a < b) : IdentDistrib (X a b) (X 0 1) Q Q :=
    (hG a b h).trans (hG 0 1 (by decide)).symm
  let A (n : ℕ) (z : J → ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun a b => X a.val b.val z / (Real.sqrt ((n : ℝ) + 1) : ℂ)
  have hScale (n : ℕ) (z : J → ℝ) (a b : Fin (n + 1)) :
      (Real.sqrt ((n : ℝ) + 1) : ℂ) * A n z a b = X a.val b.val z := by
    have hn : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
    have hh : (Real.sqrt ((n : ℝ) + 1) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [A]
    field_simp
  have hHerm (n : ℕ) (z : J → ℝ) : (A n z).IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro a b
    simp only [A, Complex.star_def, map_div₀, Complex.conj_ofReal]
    rw [← Complex.star_def, ← hConj]
  have hNormG (x : ℝ) : ‖g x‖ = |x| := by
    simp [g]
  have hMeanX : (∫ z, X 0 1 z ∂Q) = 0 := by
    rw [(hG 0 1 (by decide)).integral_eq]
    have h : (∫ ω, (eps 2 p₀ ω : ℂ) ∂μ) = 0 := by
      have hh := integral_ofReal (μ := μ) (𝕜 := ℂ) (f := eps 2 p₀)
      rw [show (∫ ω, eps 2 p₀ ω ∂μ) = 0 from hMean 2 p₀] at hh
      simpa using hh
    simp [g, integral_const_mul, h]
  have hSecondX : (∫ z, ‖X 0 1 z‖ ^ 2 ∂Q) = (1 : ℝ) ^ 2 := by
    have h := ((hG 0 1 (by decide)).comp (measurable_id.norm.pow_const (2 : ℕ))).integral_eq
    change (∫ z, ‖X 0 1 z‖ ^ 2 ∂Q) = (∫ ω, ‖g (eps 2 p₀ ω)‖ ^ 2 ∂μ) at h
    rw [h]
    simp only [hNormG, sq_abs, one_pow]
    rw [← variance_of_integral_eq_zero (hMeasurable 2 p₀).aemeasurable (hMean 2 p₀)]
    exact hVariance 2 p₀
  have hFourthX : Integrable (fun z => ‖X 0 1 z‖ ^ 4) Q := by
    apply ((hG 0 1 (by decide)).comp (measurable_id.norm.pow_const (4 : ℕ))).integrable_iff.mpr
    change Integrable (fun ω => ‖g (eps 2 p₀ ω)‖ ^ 4) μ
    simpa only [hNormG] using hMoments 2 p₀ 4
  have hEdge := (ext_bai_and_silverstein_2010_theorem_5_2_f9016d08 Q X hConj hXmeas
    hXindep hDiag hUpper A hScale hHerm 2 (-2)).mpr
    ⟨by simp [hXdiag], hMeanX, 1, by norm_num, hSecondX, hFourthX, by norm_num, by norm_num⟩
  let j (m : ℕ) (p : SkewSpikeNoiseIndexAt m) : J :=
    ⟨(p.val.1.val, p.val.2.val), p.property.le⟩
  have hj (m : ℕ) : Function.Injective (j m) := by
    intro p q hpq
    have h := congrArg Subtype.val hpq
    apply Subtype.ext
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  let Y (m : ℕ) (p : SkewSpikeNoiseIndexAt m) (z : J → ℝ) : ℝ := z (j m p)
  have hYmeas (m : ℕ) (p : SkewSpikeNoiseIndexAt m) : Measurable (Y m p) := measurable_pi_apply _
  have hJoint (m : ℕ) :
      IdentDistrib (fun z p => Y m p z) (fun ω p => eps m p ω) Q μ := by
    refine ⟨(measurable_pi_lambda _ (hYmeas m)).aemeasurable,
      (measurable_pi_lambda _ (hMeasurable m)).aemeasurable, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (hYmeas m)).mp (hProj.precomp (hj m)),
      (iIndepFun_iff_map_fun_eq_infinitePi_map (hMeasurable m)).mp (hIndependent m)]
    congr 1
    funext p
    exact ((hEval (j m p)).trans (hIdentical 2 m p₀ p)).map_eq
  let F (m : ℕ) (v : SkewSpikeNoiseIndexAt m → ℝ) : Matrix (Fin m) (Fin m) ℂ :=
    fun a b => Complex.I * (skewSpikeNoiseAt m (fun p (_ : Unit) => v p) () a b : ℂ) /
      (Real.sqrt (m : ℝ) : ℂ)
  have hFcont (m : ℕ) : Continuous (F m) := by
    apply continuous_pi
    intro a
    apply continuous_pi
    intro b
    have hS : Continuous (fun v : SkewSpikeNoiseIndexAt m → ℝ =>
        skewSpikeNoiseAt m (fun p (_ : Unit) => v p) () a b) := by
      by_cases hab : a < b
      · simpa [skewSpikeNoiseAt, hab] using
          (show Continuous (fun v : SkewSpikeNoiseIndexAt m → ℝ => v ⟨(a,b), hab⟩) by fun_prop)
      · by_cases hba : b < a
        · simpa [skewSpikeNoiseAt, hab, hba] using
            (show Continuous (fun v : SkewSpikeNoiseIndexAt m → ℝ => -v ⟨(b,a), hba⟩) by fun_prop)
        · simpa only [skewSpikeNoiseAt, hab, hba, dite_false] using
            (show Continuous (fun _ : SkewSpikeNoiseIndexAt m → ℝ => (0 : ℝ)) by fun_prop)
    change Continuous (fun v : SkewSpikeNoiseIndexAt m → ℝ => Complex.I *
      (skewSpikeNoiseAt m (fun p (_ : Unit) => v p) () a b : ℂ) / (Real.sqrt (m : ℝ) : ℂ))
    fun_prop
  have hFnorm (m : ℕ) : Measurable (fun v => ‖F m v‖) := (hFcont m).norm.measurable
  have hAY (n : ℕ) (z : J → ℝ) : A n z = F (n + 1) (fun p => Y (n + 1) p z) := by
    ext a b : 1
    have hs : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    change X a.val b.val z / (Real.sqrt ((n : ℝ) + 1) : ℂ) = _
    unfold F
    rw [hs]
    by_cases hab : a < b
    · have ht : a.val < b.val := hab
      simp [hXlt _ _ ht, skewSpikeNoiseAt, hab, g, Y, j]
    · by_cases hba : b < a
      · have ht : b.val < a.val := hba
        simp [hXgt _ _ ht, skewSpikeNoiseAt, hab, hba, g, Y, j]
      · have heq : a = b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
        subst b
        simp [hXdiag, skewSpikeNoiseAt]
  have hTransfer (n : ℕ) : Q {z | 2 + d < ‖A (n + 1) z‖} =
      μ {ω | 2 + d < ‖W (n + 2) ω‖} := by
    have hm := hFnorm (n + 2)
    have hh := ((hJoint (n + 2)).comp hm).map_eq
    have hY' : Measurable (fun z => ‖F (n + 2) (fun p => Y (n + 2) p z)‖) :=
      hm.comp (measurable_pi_lambda _ (hYmeas _))
    have hW' : Measurable (fun ω => ‖F (n + 2) (fun p => eps (n + 2) p ω)‖) :=
      hm.comp (measurable_pi_lambda _ (hMeasurable _))
    change Measure.map (fun z => ‖F (n + 2) (fun p => Y (n + 2) p z)‖) Q =
      Measure.map (fun ω => ‖F (n + 2) (fun p => eps (n + 2) p ω)‖) μ at hh
    have he := congrArg (fun P : Measure ℝ => P (Set.Ioi (2 + d))) hh
    dsimp only at he
    rw [Measure.map_apply hY' measurableSet_Ioi, Measure.map_apply hW' measurableSet_Ioi] at he
    change Q {z | 2 + d < ‖F (n + 2) (fun p => Y (n + 2) p z)‖} =
      μ {ω | 2 + d < ‖W (n + 2) ω‖} at he
    simpa only [hAY] using he
  have hBound (n : ℕ) (z : J → ℝ) (r : ℝ) (hr : 0 ≤ r)
      (he : ∀ i, |(hHerm n z).eigenvalues i| ≤ r) : ‖A n z‖ ≤ r := by
    let U := (hHerm n z).eigenvectorUnitary
    let v : Fin (n + 1) → ℂ := RCLike.ofReal ∘ (hHerm n z).eigenvalues
    have hspec : A n z = (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        Matrix.diagonal v * star (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
      simpa only [Unitary.conjStarAlgAut_apply] using (hHerm n z).spectral_theorem
    have hU : ‖(U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)‖ = 1 := CStarRing.norm_coe_unitary U
    have hV : ‖v‖ ≤ r := (pi_norm_le_iff_of_nonneg hr).mpr (fun i => by
      change ‖((hHerm n z).eigenvalues i : ℂ)‖ ≤ r
      simpa using he i)
    rw [hspec]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star, hU, mul_one]
    refine (norm_mul_le _ _).trans ?_
    rwa [hU, one_mul, Matrix.l2_opNorm_diagonal]
  let E (n : ℕ) : Set (J → ℝ) := {z | 2 + d < ‖A (n + 1) z‖}
  have hEmeas (n : ℕ) : MeasurableSet (E n) := by
    have h : Measurable (fun z => ‖A (n + 1) z‖) := by
      simp only [hAY]
      exact (hFnorm (n + 2)).comp (measurable_pi_lambda _ (hYmeas _))
    exact measurableSet_lt measurable_const h
  have hEnot : ∀ᵐ z ∂Q, ∀ᶠ n in atTop, z ∉ E n := by
    filter_upwards [hEdge] with z hz
    have hhi := hz.1.eventually_lt_const (show (2 : ℝ) < 2 + d by linarith)
    have hlo := hz.2.eventually_const_lt (show - (2 + d) < (-2 : ℝ) by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hhi.and hlo)
    apply eventually_atTop.mpr
    refine ⟨N, fun n hn => ?_⟩
    have h := hN (n + 1) (by omega)
    change ¬ 2 + d < ‖A (n + 1) z‖
    apply not_lt.mpr
    apply hBound _ _ _ (by linarith)
    intro i
    rw [abs_le]
    exact ⟨h.2.le.trans (ciInf_le (Finite.bddBelow_range _) i),
      (le_ciSup (Finite.bddAbove_range _) i).trans h.1.le⟩
  let B (n : ℕ) : Set (J → ℝ) := ⋃ k : ℕ, if n ≤ k then E k else ∅
  have hBmem (n : ℕ) (z : J → ℝ) : z ∈ B n ↔ ∃ k ≥ n, z ∈ E k := by
    simp only [B, Set.mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      by_cases h : n ≤ k
      · exact ⟨k, h, by simpa [h] using hk⟩
      · simp [h] at hk
    · rintro ⟨k, h, hk⟩
      exact ⟨k, by simpa [h] using hk⟩
  have hBanti : Antitone B := by
    intro n m hnm z hz
    obtain ⟨k, hk, hzk⟩ := (hBmem m z).mp hz
    exact (hBmem n z).mpr ⟨k, hnm.trans hk, hzk⟩
  have hBmeas (n : ℕ) : MeasurableSet (B n) := by
    apply MeasurableSet.iUnion
    intro k
    by_cases h : n ≤ k <;> simp [h, hEmeas]
  have hNull : Q (⋂ n, B n) = 0 := by
    have h : ∀ᵐ z ∂Q, z ∉ ⋂ n, B n := by
      filter_upwards [hEnot] with z hz hmem
      obtain ⟨N, hN⟩ := eventually_atTop.mp hz
      have hzB : z ∈ B N := Set.mem_iInter.mp hmem N
      obtain ⟨k, hk, hzk⟩ := (hBmem N z).mp hzB
      exact hN k hk hzk
    have hs : {z | ¬ z ∉ ⋂ n, B n} = ⋂ n, B n := by
      ext z
      change (¬ ¬ z ∈ ⋂ n, B n) ↔ z ∈ ⋂ n, B n
      exact not_not
    rw [← hs]
    exact ae_iff.mp h
  have hLim := tendsto_measure_iInter_atTop (μ := Q) (fun n => (hBmeas n).nullMeasurableSet)
    hBanti ⟨0, measure_ne_top Q (B 0)⟩
  rw [hNull] at hLim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
  · intro n
    exact zero_le _
  · intro n
    change μ {ω | 2 + d < ‖W (n + 2) ω‖} ≤ Q (B n)
    rw [← hTransfer]
    exact measure_mono (fun z hz => (hBmem n z).mpr ⟨n, le_rfl, hz⟩)
  /- @proof-region region.target-node.session.bd306c216fda70ad end -/

end Statlib.Imported

