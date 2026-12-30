import Lean
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Vocabulary
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Base
import ProverJobs.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.ProvedNodes.Node_2402815645_1183dc35_9bb8c42f

namespace PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41
open Efficiency41

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.Efficiency41 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.Efficiency41))
open _root_.PaperProofTasks.job_9b9a3f99_119d_4eb3_8553_5490ce2d0e22.Statlib.Imported.Efficiency41

set_option autoImplicit false in
theorem triangular_multinomial_count_limit_7c557015 : ∀ {k : ℕ} (pi : Fin k → ℝ) (hpi_pos : ∀ j : Fin k, 0 < pi j)
    (hpi_sum : (∑ j : Fin k, pi j) = 1)
    (L : ℕ → ProbabilityMeasure (Fin k))
    (hrow : ∀ j : Fin k,
      Tendsto (fun n : ℕ => (L n : Measure (Fin k)).real {j}) atTop (𝓝 (pi j)))
    (eta : ℕ → ℝ) (lam : ℝ) (hlam : 0 < lam) (b : CountSpace k)
    (hscale : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * eta n) atTop
      (𝓝 (Real.sqrt lam)))
    (hshift : ∀ j : Fin k,
      Tendsto (fun n : ℕ => (n : ℝ) * eta n * ((L n : Measure (Fin k)).real {j} - pi j))
        atTop (𝓝 (b.val j)))
    (V : (n : ℕ) → (Fin n → Fin k) → CountSpace k)
    (hV : ∀ (n : ℕ) (x : Fin n → Fin k) (j : Fin k),
      (V n x).val j = eta n *
        (((Finset.univ.filter (fun i : Fin n => x i = j)).card : ℝ) - (n : ℝ) * pi j))
    (f : BoundedContinuousFunction (CountSpace k) ℝ),
    let independent : Measure (Fin k → ℝ) :=
      Measure.pi (fun j : Fin k => gaussianReal 0 ⟨pi j, le_of_lt (hpi_pos j)⟩)
    let T : (Fin k → ℝ) → (Fin k → ℝ) := fun u j =>
      b.val j + Real.sqrt lam * (u j - pi j * ∑ l : Fin k, u l)
    let limitLaw : Measure (CountSpace k) :=
      Measure.comap (fun a : CountSpace k => a.val) (Measure.map T independent)
    Tendsto (fun n : ℕ => ∫ x, f (V n x) ∂(Measure.pi (fun _ : Fin n => (L n : Measure (Fin k)))))
      atTop (𝓝 (∫ a, f a ∂limitLaw)) := by
  /- @proof-region region.target-node.session.470f4f778171bf0e begin -/
  classical
  intro k pi hpi_pos hpi_sum L hrow eta lam hlam b hscale hshift V hV f
  let independent : Measure (Fin k → ℝ) :=
    Measure.pi (fun j : Fin k => gaussianReal 0 ⟨pi j, le_of_lt (hpi_pos j)⟩)
  let T : (Fin k → ℝ) → (Fin k → ℝ) := fun u j =>
    b.val j + Real.sqrt lam * (u j - pi j * ∑ l : Fin k, u l)
  let val : CountSpace k → (Fin k → ℝ) := Subtype.val
  let row (n : ℕ) : Measure (Fin n → Fin k) :=
    Measure.pi (fun _ : Fin n => (L n : Measure (Fin k)))
  change Tendsto (fun n => ∫ x, f (V n x) ∂row n) atTop
    (𝓝 (∫ a, f a ∂Measure.comap val (Measure.map T independent)))
  have hclosed : IsClosed {u : Fin k → ℝ | (∑ j, u j) = 0} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have hval : MeasurableEmbedding val :=
    (Topology.IsClosedEmbedding.subtypeVal hclosed).measurableEmbedding
  let r : (Fin k → ℝ) → CountSpace k := fun u => ⟨fun j => u j - pi j * ∑ l, u l, by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hpi_sum, one_mul, sub_self]⟩
  have hr : Continuous r := by
    apply Continuous.subtype_mk
    fun_prop
  have hrval (u : CountSpace k) : r (val u) = u := by
    apply Subtype.ext
    funext j
    change u.val j - pi j * (∑ l, u.val l) = u.val j
    rw [u.property, mul_zero, sub_zero]
  have hTsum (u : Fin k → ℝ) : ∑ j, T u j = 0 := by
    simp only [T, Finset.sum_add_distrib, ← Finset.mul_sum, b.property,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hpi_sum, one_mul, sub_self, mul_zero, add_zero]
  let S : (Fin k → ℝ) → CountSpace k := fun u => ⟨T u, hTsum u⟩
  have hS : Continuous S := by
    apply Continuous.subtype_mk
    dsimp [T]
    fun_prop
  have hlimit : Measure.comap val (Measure.map T independent) = Measure.map S independent := by
    change Measure.comap val (Measure.map (val ∘ S) independent) = _
    rw [← Measure.map_map hval.measurable hS.measurable, hval.comap_map]
  rw [hlimit]
  let A (n : ℕ) : (Fin n → Fin k) → Vec k := fun x => WithLp.toLp 2 (val (V n x))
  let B : (Fin k → ℝ) → Vec k := fun u => WithLp.toLp 2 (T u)
  have hA (n : ℕ) : Measurable (A n) := measurable_of_finite _
  have hB : Continuous B := (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    (by dsimp [T]; fun_prop)
  letI (n : ℕ) : IsProbabilityMeasure (row n) := by dsimp [row]; infer_instance
  letI : IsProbabilityMeasure independent := by dsimp [independent]; infer_instance
  let P (n : ℕ) : ProbabilityMeasure (Vec k) :=
    ⟨Measure.map (A n) (row n), Measure.isProbabilityMeasure_map (hA n).aemeasurable⟩
  let Q : ProbabilityMeasure (Vec k) :=
    ⟨Measure.map B independent, Measure.isProbabilityMeasure_map hB.measurable.aemeasurable⟩
  have hQprob : IsProbabilityMeasure (Q : Measure (Vec k)) := Q.property
  have hc : ∀ t : Vec k, Tendsto (fun n => charFun (P n : Measure (Vec k)) t) atTop
      (𝓝 (charFun (Q : Measure (Vec k)) t)) := by
    intro t
    let v : Fin k → ℝ := t.ofLp
    let p (n : ℕ) (j : Fin k) : ℝ := (L n : Measure (Fin k)).real {j}
    let m (n : ℕ) : ℝ := ∑ j, p n j * v j
    let m₀ : ℝ := ∑ j, pi j * v j
    let d (n : ℕ) : ℝ := ∑ j, v j * ((n : ℝ) * eta n * (p n j - pi j))
    let d₀ : ℝ := ∑ j, v j * b.val j
    let F (n : ℕ) (j : Fin k) : ℂ :=
      Complex.exp (Complex.I * Complex.ofReal (eta n * (v j - m n)))
    let s : ℝ := ∑ j, pi j * (v j - m₀)^2
    have hp_nonneg (n : ℕ) (j : Fin k) : 0 ≤ p n j := by
      dsimp [p, Measure.real]
      positivity
    have hp_sum (n : ℕ) : ∑ j, p n j = 1 := by
      have h := integral_fintype (μ := (L n : Measure (Fin k))) (fun _ => (1 : ℝ))
        Integrable.of_finite
      simpa [p, Measure.real] using h.symm
    have hpow : Tendsto (fun n => (∑ j, Complex.ofReal (p n j) * F n j)^n) atTop
        (𝓝 (Complex.exp (Complex.ofReal (-(lam / 2) * s)))) := by
      exact categorical_centered_char_power_tendsto_1183dc35 k p pi hp_nonneg hp_sum
        hrow eta lam hlam hscale v
    have hdot (u : Fin k → ℝ) : inner ℝ (WithLp.toLp 2 u : Vec k) t = ∑ j, v j * u j := by
      rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro j hj
      change (inner ℝ (u j) (v j)) = v j * u j
      rw [RCLike.inner_apply]
      simp
    have hrows (n : ℕ) : charFun (P n : Measure (Vec k)) t =
        Complex.exp (Complex.I * Complex.ofReal (d n)) *
          (∑ j, Complex.ofReal (p n j) * F n j)^n := by
      have hcount (x : Fin n → Fin k) :
          (∑ j, v j * (((Finset.univ.filter (fun i : Fin n => x i = j)).card : ℝ))) =
            ∑ i, v (x i) := by
        calc
          _ = ∑ j : Fin k, ∑ i : Fin n, if x i = j then v j else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [← Finset.sum_filter]
            simp [Finset.sum_const, mul_comm]
          _ = _ := by rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
      have hdecomp (x : Fin n → Fin k) :
          (∑ j, v j * (V n x).val j) = d n + ∑ i, eta n * (v (x i) - m n) := by
        have hd' : d n = (n : ℝ) * eta n * (m n - m₀) := by
          dsimp [d, m, m₀]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        rw [hd']
        calc
          _ = eta n * ((∑ i, v (x i)) - (n : ℝ) * m₀) := by
            simp only [hV, show ∀ j (c : ℝ), v j * (eta n * (c - (n : ℝ) * pi j)) =
              eta n * (v j * c - (n : ℝ) * (pi j * v j)) by intros; ring]
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hcount]
          _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
      have hexp (x : Fin n → Fin k) :
          Complex.exp (Complex.ofReal (inner ℝ (A n x) t) * Complex.I) =
            Complex.exp (Complex.I * Complex.ofReal (d n)) * ∏ i, F n (x i) := by
        change Complex.exp (Complex.ofReal (inner ℝ (WithLp.toLp 2 (val (V n x)) : Vec k) t) *
          Complex.I) = _
        rw [hdot]
        change Complex.exp (Complex.ofReal (∑ j, v j * (V n x).val j) * Complex.I) = _
        rw [hdecomp, mul_comm _ Complex.I, Complex.ofReal_add, mul_add, Complex.exp_add]
        have hprod : Complex.exp (Complex.I * Complex.ofReal (∑ i : Fin n,
            eta n * (v (x i) - m n))) = ∏ i, F n (x i) := by
          rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
        rw [hprod]
      change charFun (Measure.map (A n) (row n)) t = _
      rw [charFun_apply, integral_map (hA n).aemeasurable (by fun_prop)]
      simp only [hexp]
      rw [integral_const_mul]
      congr 1
      change (∫ x : Fin n → Fin k, ∏ i, F n (x i) ∂Measure.pi
        (fun _ : Fin n => (L n : Measure (Fin k)))) = _
      rw [integral_fintype_prod_eq_pow, Fintype.card_fin,
        integral_fintype (F n) Integrable.of_finite]
      simp only [Complex.real_smul, p]
    have hgauss : charFun (Q : Measure (Vec k)) t =
        Complex.exp (Complex.I * Complex.ofReal d₀) *
          Complex.exp (Complex.ofReal (-(lam / 2) * s)) := by
      let c (j : Fin k) : ℝ := Real.sqrt lam * (v j - m₀)
      let G (j : Fin k) (a : ℝ) : ℂ := Complex.exp (Complex.I * Complex.ofReal (c j * a))
      have hlinear (u : Fin k → ℝ) : (∑ j, v j * T u j) = d₀ + ∑ j, c j * u j := by
        have hleft (j : Fin k) : v j * T u j = v j * b.val j + Real.sqrt lam *
            (v j * u j - (pi j * v j) * (∑ l, u l)) := by
          dsimp [T]
          ring
        have hright (j : Fin k) : c j * u j = Real.sqrt lam * (v j * u j - m₀ * u j) := by
          dsimp [c]
          ring
        simp only [hleft, hright, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_sub_distrib, ← Finset.sum_mul, d₀, m₀]
      have hexp (u : Fin k → ℝ) :
          Complex.exp (Complex.ofReal (inner ℝ (B u) t) * Complex.I) =
            Complex.exp (Complex.I * Complex.ofReal d₀) * ∏ j, G j (u j) := by
        change Complex.exp (Complex.ofReal (inner ℝ (WithLp.toLp 2 (T u) : Vec k) t) *
          Complex.I) = _
        rw [hdot, hlinear, mul_comm _ Complex.I, Complex.ofReal_add, mul_add, Complex.exp_add]
        have hprod : Complex.exp (Complex.I * Complex.ofReal (∑ j, c j * u j)) =
            ∏ j, G j (u j) := by
          rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
        rw [hprod]
      have hG (j : Fin k) :
          (∫ a, G j a ∂gaussianReal 0 ⟨pi j, le_of_lt (hpi_pos j)⟩) =
            Complex.exp (Complex.ofReal (-(lam / 2) * (pi j * (v j - m₀)^2))) := by
        have h : (∫ a, G j a ∂gaussianReal 0 ⟨pi j, le_of_lt (hpi_pos j)⟩) =
            charFun (gaussianReal 0 ⟨pi j, le_of_lt (hpi_pos j)⟩) (c j) := by
          rw [charFun_apply]
          congr 1
          funext a
          simp [G, RCLike.inner_apply, mul_comm]
        rw [h, charFun_gaussianReal]
        congr 1
        simp only [c, Complex.ofReal_mul, Complex.ofReal_pow]
        push_cast
        have hsqrt : ((Real.sqrt lam : ℝ) : ℂ)^2 = (lam : ℂ) := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (le_of_lt hlam)]
        rw [mul_pow, hsqrt]
        ring
      change charFun (Measure.map B independent) t = _
      rw [charFun_apply, integral_map hB.measurable.aemeasurable (by fun_prop)]
      simp only [hexp]
      rw [integral_const_mul]
      congr 1
      dsimp only [independent]
      rw [integral_fintype_prod_eq_prod]
      simp only [hG]
      rw [← Complex.exp_sum]
      congr 1
      dsimp only [s]
      rw [Finset.mul_sum, Complex.ofReal_sum]
    simp only [hrows, hgauss]
    apply Tendsto.mul _ hpow
    have hd : Tendsto d atTop (𝓝 d₀) := by
      have hs (a : Finset (Fin k)) : Tendsto
          (fun n : ℕ => ∑ j ∈ a, v j * ((n : ℝ) * eta n * (p n j - pi j))) atTop
          (𝓝 (∑ j ∈ a, v j * b.val j)) := by
        induction a using Finset.induction_on with
        | empty => simp
        | @insert j a hj ha =>
          simp only [Finset.sum_insert hj]
          exact (tendsto_const_nhds.mul (hshift j)).add ha
      exact hs Finset.univ
    have he : Continuous (fun z : ℝ => Complex.exp (Complex.I * Complex.ofReal z)) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact he.continuousAt.tendsto.comp hd
  have hPQ : Tendsto P atTop (𝓝 Q) := by
    letI : IsProbabilityMeasure (Q : Measure (Vec k)) := hQprob
    obtain ⟨Q', hQ', hPQ'⟩ :=
      Statlib.StatFoundation.Convergence.CramerWold.cramer_wold_charFun hc
        (by rw [charFun_zero]; simp [Measure.real])
        (Statlib.StatFoundation.Convergence.CramerWold.continuous_charFun _).continuousAt
    have heq : Q' = Q :=
      Statlib.StatFoundation.Convergence.CramerWold.probMeasure_eq_of_charFun_eq_inner hQ'
    simpa only [heq] using hPQ'
  let g : BoundedContinuousFunction (Vec k) ℝ :=
    f.compContinuous ⟨fun u => r u.ofLp, hr.comp (PiLp.continuous_ofLp 2 _)⟩
  have hg := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hPQ) g
  have hgl (n : ℕ) : (∫ x, g x ∂(P n : Measure (Vec k))) = ∫ x, f (V n x) ∂row n := by
    change (∫ x, g x ∂Measure.map (A n) (row n)) = _
    rw [integral_map (hA n).aemeasurable g.continuous.aestronglyMeasurable]
    congr 1
    funext x
    change f (r (val (V n x))) = _
    rw [hrval]
  have hgr : (∫ x, g x ∂(Q : Measure (Vec k))) = ∫ a, f a ∂Measure.map S independent := by
    change (∫ x, g x ∂Measure.map B independent) = _
    rw [integral_map hB.measurable.aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hS.measurable.aemeasurable f.continuous.aestronglyMeasurable]
    congr 1
    funext u
    change f (r (val (S u))) = _
    rw [hrval]
  simpa only [hgl, hgr] using hg
  /- @proof-region region.target-node.session.470f4f778171bf0e end -/

end Statlib.Imported

