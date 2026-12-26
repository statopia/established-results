import Statlib.HighDim.MatrixAnalysis.AndoVocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Vocabulary
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.Base
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_2152399156_2d144599_2d621698
import ProverJobs.job_37cdba13_fb1d_48f3_8450_3cf0df2fb038.ProvedNodes.Node_2894582587_ef7c9b12_3a4e2d7c

open Filter MeasureTheory Topology
open scoped BigOperators
open Statlib.Imported
open Statlib.Imported.LocalGaussianRegret
open LocalGaussianRegret

open Filter MeasureTheory Topology
open scoped BigOperators
namespace Statlib.Imported
open LocalGaussianRegret

set_option autoImplicit false in
theorem gaussian_uniform_tails_57e27bfe : ∀ (d : ℕ) (lam : ℝ) (hLam : 0 < lam),
    let D : ℝ → ℝ := fun u => lam *
      (∫ g in {g : Vec d | u / Real.sqrt lam < ‖g‖},
        ‖g‖ ^ (2 : ℕ) ∂(gaussianLaw (0 : Vec d) (1 : Mat d)))
    (∀ (A : Mat d), A ∈ covClass d 0 lam → ∀ (u : ℝ), 0 ≤ u →
      let lawZ := gaussianLaw (0 : Vec d) A
      (∫ z in {z : Vec d | u < ‖z‖}, ‖z‖ ^ (2 : ℕ) ∂lawZ) ≤ D u ∧
        lawZ.real {z : Vec d | u < ‖z‖} ≤
          Real.rpow 2 ((d : ℝ) / 2) * Real.exp (-(u ^ (2 : ℕ)) / (4 * lam))) ∧
    Tendsto D atTop (𝓝 (0 : ℝ)) := by
  /- @proof-region region.target-node.session.bebd941ac7a6f876 begin -/
  intro d lam hLam
  let mu := gaussianLaw (0 : Vec d) (1 : Mat d)
  let D : ℝ → ℝ := fun u => lam * ∫ g in {g : Vec d | u / Real.sqrt lam < ‖g‖}, ‖g‖ ^ (2 : ℕ) ∂mu
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hLam
  have htail (v : ℝ) : MeasurableSet {x : Vec d | v < ‖x‖} :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have hcomp (u a b : ℝ) (hu : 0 ≤ u) (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hab : a ^ 2 ≤ lam * b ^ 2) (h : u < a) : u / Real.sqrt lam < b := by
    apply (div_lt_iff₀ hs).2
    by_contra! hn
    have hsq := Real.sq_sqrt hLam.le
    have hmul : 0 ≤ Real.sqrt lam * b := mul_nonneg hs.le hb
    have hh : Real.sqrt lam * b < a := lt_of_le_of_lt (by simpa [mul_comm] using hn) h
    have hh' : (Real.sqrt lam * b) ^ 2 < a ^ 2 := by nlinarith
    rw [mul_pow, hsq] at hh'
    exact (not_lt_of_ge hab) hh'
  obtain ⟨hExpInt, hExp⟩ := standard_gaussian_quadratic_exponential_integral_2d144599 d
  have hmeas : Measurable (fun x : Vec d => ‖x‖ ^ (2 : ℕ)) := by fun_prop
  have hmoment : Integrable (fun x : Vec d => ‖x‖ ^ (2 : ℕ)) mu := by
    apply (hExpInt.const_mul 4).mono' hmeas.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x‖)]
    linarith [Real.add_one_le_exp (‖x‖ ^ (2 : ℕ) / 4)]
  change (∀ A : Mat d, A ∈ covClass d 0 lam → ∀ u : ℝ, 0 ≤ u →
    (∫ z in {z : Vec d | u < ‖z‖}, ‖z‖ ^ (2 : ℕ) ∂gaussianLaw (0 : Vec d) A) ≤ D u ∧
    (gaussianLaw (0 : Vec d) A).real {z : Vec d | u < ‖z‖} ≤
      Real.rpow 2 ((d : ℝ) / 2) * Real.exp (-(u ^ (2 : ℕ)) / (4 * lam))) ∧
    Tendsto D atTop (𝓝 (0 : ℝ))
  constructor
  · intro A hA u hu
    change A.transpose = A ∧ (∀ x : Vec d,
      0 * ‖x‖ ^ (2 : ℕ) ≤ quadratic A x ∧ quadratic A x ≤ lam * ‖x‖ ^ (2 : ℕ)) at hA
    have hquadratic (x : Vec d) : quadratic A x = dotProduct x.ofLp (A.mulVec x.ofLp) := by
      unfold quadratic dotProduct Matrix.mulVec
      apply Finset.sum_congr rfl
      intro i _
      change (∑ j, x.ofLp i * A i j * x.ofLp j) = x.ofLp i * ∑ j, A i j * x.ofLp j
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    have hPSD : A.PosSemidef := by
      apply Matrix.posSemidef_iff_dotProduct_mulVec.2
      constructor
      · change A.conjTranspose = A
        calc
          A.conjTranspose = A.transpose := by ext i j; rfl
          _ = A := hA.1
      · intro x
        let y : Vec d := WithLp.toLp 2 x
        change 0 ≤ dotProduct y.ofLp (A.mulVec y.ofLp)
        rw [← hquadratic]
        simpa only [zero_mul] using (hA.2 y).1
    let oldRoot (B : Mat d) (hp : B.PosSemidef) : Mat d := hp.sqrt
    let newRoot : Mat d → Mat d := open scoped MatrixOrder in CFC.sqrt
    have hRoot (B : Mat d) (hp : B.PosSemidef) : oldRoot B hp = newRoot B := by
      unfold newRoot
      rw [CFC.sqrt_eq_real_sqrt B (Matrix.nonneg_iff_posSemidef.2 hp),
        cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero,
        Matrix.IsHermitian.cfc_eq hp.isHermitian]
      rfl
    let nu : Measure (Fin d → ℝ) := Measure.pi (fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1)
    let toE : (Fin d → ℝ) → Vec d := WithLp.toLp 2
    have htoE : Measurable toE := WithLp.measurable_toLp 2 _
    let T : Vec d → Vec d := fun x => toE ((oldRoot A hPSD).mulVec x.ofLp)
    have hmT : Measurable T := htoE.comp
      ((continuous_const.matrix_mulVec continuous_id).measurable.comp (WithLp.measurable_ofLp 2 _))
    have hcoord (B : Mat d) (hB : B.transpose = B) (hp : B.PosSemidef) :
        Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure (0 : Vec d).ofLp B =
          Measure.map (oldRoot B hp).mulVec nu := by
      have hSym : (1 / 2 : ℝ) • (B + B.transpose) = B := by
        rw [hB]
        ext i j
        change (1 / 2 : ℝ) * (B i j + B i j) = B i j
        ring
      have hp' : ((1 / 2 : ℝ) • (B + B.transpose)).PosSemidef := by rw [hSym]; exact hp
      have hsame (S : Mat d) (hS : S.PosSemidef) (hEq : S = B) : oldRoot S hS = oldRoot B hp := by
        subst S
        rfl
      unfold Statlib.StatFoundation.RandomVariable.Gaussian.gaussianVectorMeasure
      rw [dif_pos hp']
      change Measure.map (fun y => (0 : Vec d).ofLp + (oldRoot _ hp').mulVec y) nu = _
      rw [hsame _ hp' hSym]
      simp only [WithLp.ofLp_zero, zero_add]
    have hone : (1 : Mat d).PosSemidef := Matrix.PosSemidef.one
    have hsone : oldRoot 1 hone = 1 := by
      rw [hRoot]
      exact CFC.sqrt_one
    have hmu : mu = Measure.map toE nu := by
      unfold mu gaussianLaw
      have hid : (1 : Mat d).mulVec = id := funext Matrix.one_mulVec
      rw [hcoord 1 Matrix.transpose_one hone, hsone, hid, Measure.map_id]
    let S := oldRoot A hPSD
    have hmA : Measurable (S.mulVec : (Fin d → ℝ) → (Fin d → ℝ)) :=
      (continuous_const.matrix_mulVec continuous_id).measurable
    have hlaw : gaussianLaw (0 : Vec d) A = Measure.map T mu := by
      change Measure.map toE _ = _
      rw [hcoord A hA.1 hPSD, hmu, Measure.map_map hmT htoE]
      change Measure.map toE (Measure.map S.mulVec nu) = _
      rw [Measure.map_map htoE hmA]
      rfl
    have hnorm (x : Vec d) : ‖T x‖ ^ (2 : ℕ) ≤ lam * ‖x‖ ^ (2 : ℕ) := by
      have hS : S.PosSemidef := by
        change (oldRoot A hPSD).PosSemidef
        rw [hRoot]
        exact Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)
      have htrans : S.transpose = S :=
        (show S.conjTranspose = S.transpose by ext i j; rfl).symm.trans hS.isHermitian.eq
      have hmul : S * S = A := by
        change oldRoot A hPSD * oldRoot A hPSD = A
        rw [hRoot]
        exact CFC.sqrt_mul_sqrt_self A (Matrix.nonneg_iff_posSemidef.2 hPSD)
      calc
        ‖T x‖ ^ (2 : ℕ) = dotProduct (S.mulVec x.ofLp) (S.mulVec x.ofLp) := by
          rw [EuclideanSpace.norm_sq_eq]
          change (∑ i, ‖S.mulVec x.ofLp i‖ ^ (2 : ℕ)) = _
          unfold dotProduct
          apply Finset.sum_congr rfl
          intro i _
          rw [Real.norm_eq_abs]
          by_cases hi : 0 ≤ S.mulVec x.ofLp i
          · rw [abs_of_nonneg hi, pow_two]
          · rw [abs_of_neg (lt_of_not_ge hi)]
            ring
        _ = dotProduct x.ofLp (A.mulVec x.ofLp) := by
          have hv := Matrix.vecMul_transpose S x.ofLp
          rw [htrans] at hv
          calc
            _ = dotProduct (Matrix.vecMul x.ofLp S) (S.mulVec x.ofLp) :=
              congrArg (fun v => dotProduct v (S.mulVec x.ofLp)) hv.symm
            _ = _ := by rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hmul]
        _ = quadratic A x := (hquadratic x).symm
        _ ≤ _ := (hA.2 x).2
    have hsubset : T ⁻¹' {z : Vec d | u < ‖z‖} ⊆ {x : Vec d | u / Real.sqrt lam < ‖x‖} := by
      intro x hx
      exact hcomp u ‖T x‖ ‖x‖ hu (norm_nonneg _) (norm_nonneg _) (hnorm x) hx
    rw [hlaw]
    constructor
    · rw [← integral_indicator (htail u),
        integral_map hmT.aemeasurable (hmeas.indicator (htail u)).aestronglyMeasurable]
      unfold D
      rw [← integral_indicator (htail (u / Real.sqrt lam)), ← integral_const_mul]
      apply integral_mono_of_nonneg
      · filter_upwards with x
        by_cases hx : u < ‖T x‖ <;> simp [hx]
      · exact (hmoment.indicator (htail (u / Real.sqrt lam))).const_mul lam
      · filter_upwards with x
        by_cases hx : u < ‖T x‖
        · have hx' : u / Real.sqrt lam < ‖x‖ := hsubset hx
          simpa only [Set.mem_setOf_eq, Set.indicator, hx, hx', if_true] using hnorm x
        · have hnonneg : 0 ≤ {g : Vec d | u / Real.sqrt lam < ‖g‖}.indicator
              (fun g => ‖g‖ ^ (2 : ℕ)) x := by
            by_cases h : u / Real.sqrt lam < ‖x‖ <;> simp [h]
          simpa [hx] using mul_nonneg hLam.le hnonneg
    · letI : IsProbabilityMeasure mu := by
        rw [hmu]
        exact Measure.isProbabilityMeasure_map htoE.aemeasurable
      let f : Vec d → ℝ := fun x => Real.exp (‖x‖ ^ (2 : ℕ) / 4)
      let q := Real.exp (u ^ (2 : ℕ) / (4 * lam))
      have hq : 0 < q := Real.exp_pos _
      have hsub : T ⁻¹' {z : Vec d | u < ‖z‖} ⊆ {x : Vec d | q ≤ f x} := by
        intro x hx
        have hx' : u / Real.sqrt lam < ‖x‖ := hsubset hx
        have hlt := (div_lt_iff₀ hs).1 hx'
        have hsq : u ^ 2 < (‖x‖ * Real.sqrt lam) ^ 2 := by nlinarith
        rw [mul_pow, Real.sq_sqrt hLam.le] at hsq
        change Real.exp (u ^ 2 / (4 * lam)) ≤ Real.exp (‖x‖ ^ 2 / 4)
        apply Real.exp_le_exp.2
        apply (div_le_iff₀ (show 0 < 4 * lam by positivity)).2
        nlinarith
      have hmark : q * mu.real {x | q ≤ f x} ≤ ∫ x, f x ∂mu :=
        mul_meas_ge_le_integral_of_nonneg (ae_of_all mu fun _ => (Real.exp_pos _).le) hExpInt q
      change (Measure.map T mu ( {z : Vec d | u < ‖z‖} )).toReal ≤ _
      rw [Measure.map_apply hmT (htail u)]
      calc
        _ ≤ mu.real {x | q ≤ f x} := measureReal_mono hsub
        _ ≤ (∫ x, f x ∂mu) / q := (le_div_iff₀ hq).2 (by rw [mul_comm]; exact hmark)
        _ = _ := by
          change (∫ x, Real.exp (‖x‖ ^ 2 / 4) ∂gaussianLaw (0 : Vec d) (1 : Mat d)) /
            Real.exp (u ^ 2 / (4 * lam)) = _
          rw [hExp, div_eq_mul_inv, ← Real.exp_neg]
          have he : -(u ^ (2 : ℕ) / (4 * lam)) = -(u ^ (2 : ℕ)) / (4 * lam) := by ring
          rw [he]
          rfl
  · let seq (n : ℕ) : Vec d → ℝ :=
      Set.indicator {x : Vec d | (n : ℝ) / Real.sqrt lam < ‖x‖} (fun x => ‖x‖ ^ (2 : ℕ))
    have hSeqLim : ∀ᵐ x ∂mu, Tendsto (fun n : ℕ => seq n x) atTop (𝓝 (0 : ℝ)) := by
      filter_upwards with x
      apply (tendsto_congr' _).2 tendsto_const_nhds
      obtain ⟨n, hn⟩ := exists_nat_ge (‖x‖ * Real.sqrt lam)
      filter_upwards [eventually_ge_atTop n] with k hk
      have hk' : ‖x‖ * Real.sqrt lam ≤ (k : ℝ) := hn.trans (by exact_mod_cast hk)
      have hx : ¬ ((k : ℝ) / Real.sqrt lam < ‖x‖) := not_lt_of_ge ((le_div_iff₀ hs).2 hk')
      simp [seq, hx]
    have hSeq := (statopia_math_node_2894582587_ef7c9b12 mu seq (fun _ => 0)
      (fun x => ‖x‖ ^ (2 : ℕ)) (fun n => hmeas.indicator (htail _)) hSeqLim
      (fun x => sq_nonneg ‖x‖) hmoment (by
        intro n
        filter_upwards with x
        by_cases hx : (n : ℝ) / Real.sqrt lam < ‖x‖ <;>
          simp [seq, hx, abs_of_nonneg (sq_nonneg ‖x‖)])).2
    have hNat : Tendsto (fun n : ℕ => D n) atTop (𝓝 0) := by
      simpa only [D, seq, integral_indicator (htail _), integral_zero, mul_zero] using
        hSeq.const_mul lam
    have hDnonneg (u : ℝ) : 0 ≤ D u :=
      mul_nonneg hLam.le (integral_nonneg fun x => sq_nonneg ‖x‖)
    have hDanti : Antitone D := by
      intro a b hab
      apply mul_le_mul_of_nonneg_left _ hLam.le
      apply setIntegral_mono_set hmoment.integrableOn
      · exact Filter.Eventually.of_forall fun x => sq_nonneg ‖x‖
      · exact Filter.Eventually.of_forall fun x hx =>
          (div_le_div_of_nonneg_right hab hs.le).trans_lt hx
    apply tendsto_order.2
    refine ⟨fun a ha => Filter.Eventually.of_forall fun u => ha.trans_le (hDnonneg u), ?_⟩
    intro a ha
    obtain ⟨n, hn⟩ := eventually_atTop.1 ((tendsto_order.1 hNat).2 a ha)
    filter_upwards [eventually_ge_atTop (n : ℝ)] with u hu
    exact (hDanti hu).trans_lt (hn n le_rfl)
  /- @proof-region region.target-node.session.bebd941ac7a6f876 end -/

end Statlib.Imported
