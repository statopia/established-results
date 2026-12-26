import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes.Node_1272216057_d49a8b8d_684ae34c
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes.Node_1545343046_065d0c35_59bf3619
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ProvedNodes.Node_1681576105_271d3629_79f12496

namespace PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98



run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Statlib.Imported
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

set_option autoImplicit false in
theorem clique_low_degree_series_bound_01d4ecf7 : ∀ (m k : ℕ)
    (hm : 2 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m)
    (mu : ℝ) (hmu : 0 < mu) (D : ℕ)
    (hAC : cliqueAlternative m k mu ≪ cliqueNull m),
    let lam : ℝ := (k : ℝ) ^ (2 : ℕ) / (m : ℝ)
    ∃ g : CliqueObs m → ℝ,
      CliqueLowDegreeProjection m k D mu g ∧
        (∫⁻ y, ENNReal.ofReal (g y ^ (2 : ℕ)) ∂(cliqueNull m)) ≤
          ENNReal.ofReal (1 + ∑ d ∈ Finset.Icc 1 D,
            ((2 : ℝ) ^ d * mu ^ (2 * d) / (Nat.factorial d : ℝ)) *
              ((d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam)) ^ (2 * d)) := by
  /- @proof-region region.target-node.session.0b2b3d1c0ad46440 begin -/
  classical
  intro m k hm hk hkm mu hmu D hAC
  let support (s : Equiv.Perm (Fin m)) : Set (CliqueEdge m) :=
    {e | cliquePlantedEdge k s e}
  let nu := PMF.uniformOfFintype (Equiv.Perm (Fin m))
  obtain ⟨⟨g, hg⟩, hmoment⟩ :=
    (statopia_math_node_1545343046_065d0c35 m support nu mu hmu hAC).2 D
  refine ⟨g, hg, ?_⟩
  rw [hmoment g hg]
  apply ENNReal.ofReal_le_ofReal
  let vertices (s : Equiv.Perm (Fin m)) : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => (s i).val < k)
  let H (s t : Equiv.Perm (Fin m)) := (vertices s ∩ vertices t).card
  let R (s t : Equiv.Perm (Fin m)) : ℝ := ((support s ∩ support t).ncard : ℝ)
  have hR (s t : Equiv.Perm (Fin m)) : R s t ≤ (H s t : ℝ)^2 / 2 := by
    let V := vertices s ∩ vertices t
    let E : Finset (CliqueEdge m) := Finset.univ.filter (fun e => e ∈ support s ∩ support t)
    have hE : (↑E : Set (CliqueEdge m)) = support s ∩ support t := by ext e; simp [E]
    let A := E.product (Finset.univ : Finset Bool)
    let F (a : CliqueEdge m × Bool) : Fin m × Fin m :=
      if a.2 then a.1.val else a.1.val.swap
    have hV (e : CliqueEdge m) (he : e ∈ E) : e.val.1 ∈ V ∧ e.val.2 ∈ V := by
      have hx : e ∈ support s ∩ support t := by simpa [E] using he
      change cliquePlantedEdge k s e ∧ cliquePlantedEdge k t e at hx
      rcases hx with ⟨⟨hs₁, hs₂⟩, ⟨ht₁, ht₂⟩⟩
      simp [V, vertices, hs₁, hs₂, ht₁, ht₂]
    have hcard : A.card ≤ (V.product V).card := by
      apply Finset.card_le_card_of_injOn F
      · rintro ⟨e,b⟩ hab
        have he : e ∈ E := (Finset.mem_product.mp hab).1
        rcases hV e he with ⟨h₁,h₂⟩
        cases b <;> simp [F, h₁, h₂]
      · rintro ⟨e,b⟩ _ ⟨e',b'⟩ _ heq
        have hlt := e.property
        have hlt' := e'.property
        cases b <;> cases b' <;> simp only [F, Bool.false_eq_true, if_false, if_true] at heq
        · have h := congrArg Prod.swap heq
          have hh : e.val = e'.val := by simpa using h
          rw [Subtype.ext hh]
        · have h₁ := congrArg Prod.fst heq
          have h₂ := congrArg Prod.snd heq
          simp at h₁ h₂
          rw [← h₁, ← h₂] at hlt'
          exact (lt_asymm hlt hlt').elim
        · have h₁ := congrArg Prod.fst heq
          have h₂ := congrArg Prod.snd heq
          simp at h₁ h₂
          rw [← h₁, ← h₂] at hlt'
          exact (lt_asymm hlt hlt').elim
        · rw [Subtype.ext heq]
    have hcard' : E.card * 2 ≤ V.card * V.card := by simpa [A] using hcard
    have hreal : (E.card : ℝ) * 2 ≤ (V.card : ℝ) * (V.card : ℝ) := by exact_mod_cast hcard'
    change ((support s ∩ support t).ncard : ℝ) ≤ (V.card : ℝ)^2 / 2
    rw [← hE, Set.ncard_coe_finset, le_div_iff₀ (by norm_num : (0:ℝ) < 2), pow_two]
    exact hreal
  let p : NNReal := (k : NNReal) / (m : NNReal)
  have hp : p ≤ 1 :=
    div_le_one_of_le₀ (show (k : NNReal) ≤ (m : NNReal) by exact_mod_cast hkm) (zero_le _)
  let bern := PMF.bernoulli p hp
  let q : ℝ := (p : ℝ)
  have hq : q = (k : ℝ) / (m : ℝ) := by simp [q, p, NNReal.coe_div]
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by exact_mod_cast hp
  let X (bits : Fin k → Bool) : ℝ := (↑(∑ i : Fin k, if bits i then (1 : ℕ) else 0) : ℝ)
  let w (bits : Fin k → Bool) : ℝ := ∏ i : Fin k, (bern (bits i)).toReal
  have hw (bits : Fin k → Bool) : 0 ≤ w bits := by dsimp [w]; positivity
  have hb (b : Bool) : (bern b).toReal = if b then q else 1 - q := by
    change (PMF.bernoulli p hp b).toReal = _
    rw [PMF.bernoulli_apply]
    cases b
    · change ((1 - p : NNReal) : ℝ) = 1 - q
      rw [NNReal.coe_sub hp]; rfl
    · rfl
  have hfactor (f : (i : Fin k) → Bool → ℝ) :
      (∑ bits : Fin k → Bool, ∏ i, f i (bits i)) = ∏ i, ∑ b : Bool, f i b := by
    simpa only [Fintype.piFinset_univ] using
      (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset Bool)) f).symm
  have hmass : ∑ bits, w bits = 1 := by
    dsimp only [w]
    rw [hfactor (fun _ b => (bern b).toReal)]
    have he : (∑ b : Bool, (bern b).toReal) = 1 := by simp [hb]
    simp only [he, Finset.prod_const_one]
  have hX (bits : Fin k → Bool) : X bits = ∑ i : Fin k, if bits i then (1 : ℝ) else 0 := by
    dsimp only [X]
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases bits i <;> simp
  have hmgf (t : ℝ) : (∑ bits, w bits * Real.exp (t * X bits)) =
      (1 + q * (Real.exp t - 1)) ^ k := by
    have hprod (s : Finset (Fin k)) (bits : Fin k → Bool) :
        Real.exp (∑ i ∈ s, t * (if bits i then (1 : ℝ) else 0)) =
          ∏ i ∈ s, Real.exp (t * (if bits i then (1 : ℝ) else 0)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.exp_add, ih]
    simp only [w, hX, Finset.mul_sum, hprod, ← Finset.prod_mul_distrib]
    rw [hfactor (fun _ b => (bern b).toReal * Real.exp (t * (if b then (1 : ℝ) else 0)))]
    have he : (∑ b : Bool, (bern b).toReal * Real.exp (t * (if b then (1 : ℝ) else 0))) =
        1 + q * (Real.exp t - 1) := by simp [hb]; ring
    simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let lam : ℝ := (k : ℝ)^2 / (m : ℝ)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hklam : (k : ℝ) * q = lam := by rw [hq]; dsimp [lam]; ring
  have hmean : ∑ bits, w bits * X bits = lam := by
    simp only [hX, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi (j : Fin k) : (∑ bits, w bits * (if bits j then (1 : ℝ) else 0)) = q := by
      let f (i : Fin k) (b : Bool) := (bern b).toReal *
        (if i = j then (if b then (1 : ℝ) else 0) else 1)
      have he (i : Fin k) : (∑ b, f i b) = if i = j then q else 1 := by
        by_cases hij : i = j <;> simp [f, hij, hb]
      calc
        _ = ∑ bits : Fin k → Bool, ∏ i, f i (bits i) := by
          apply Finset.sum_congr rfl
          intro bits _
          simp only [f, Finset.prod_mul_distrib, w]
          congr 1
          symm
          rw [← Finset.mul_prod_erase Finset.univ
            (fun i => if i = j then (if bits i then (1 : ℝ) else 0) else 1) (Finset.mem_univ j),
            if_pos rfl]
          have hh : (∏ i ∈ Finset.univ.erase j,
              if i = j then (if bits i then (1 : ℝ) else 0) else 1) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            simp [(Finset.mem_erase.mp hi).1]
          rw [hh, mul_one]
        _ = _ := by
          rw [hfactor f]
          simp only [he]
          rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then q else 1)
            (Finset.mem_univ j), if_pos rfl]
          have hh : (∏ i ∈ Finset.univ.erase j, if i = j then q else 1) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            simp [(Finset.mem_erase.mp hi).1]
          rw [hh, mul_one]
    simp only [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hklam
  letI : MeasurableSpace (Fin k → Bool) := ⊤
  letI : DiscreteMeasurableSpace (Fin k → Bool) := ⟨fun _ => trivial⟩
  let bPMF := PMF.ofFintype (fun bits => ENNReal.ofReal (w bits)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun bits _ => hw bits), hmass, ENNReal.ofReal_one])
  let P := bPMF.toMeasure
  letI : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure bPMF
  have hInt (f : (Fin k → Bool) → ℝ) : (∫ bits, f bits ∂P) = ∑ bits, w bits * f bits := by
    change (∫ bits, f bits ∂bPMF.toMeasure) = _
    rw [PMF.integral_eq_sum]
    simp only [bPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  have hX0 (bits : Fin k → Bool) : 0 ≤ X bits := by dsimp [X]; positivity
  have hXk (bits : Fin k → Bool) : X bits ≤ (k : ℝ) := by
    rw [hX]
    calc
      _ ≤ ∑ _ : Fin k, (1 : ℝ) := Finset.sum_le_sum (by intro i _; split <;> norm_num)
      _ = _ := by simp
  have hPmgf (t : ℝ) (ht : 0 < t) : Integrable (fun bits => Real.exp (t * X bits)) P ∧
      mgf X P t ≤ Real.exp (lam * (Real.exp t - 1)) := by
    constructor
    · apply Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (Real.exp (t * k))
      exact Filter.Eventually.of_forall fun bits => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hXk bits) ht.le)
    · unfold mgf
      rw [hInt, hmgf]
      have h0 : 0 ≤ q * (Real.exp t - 1) := mul_nonneg hq0 (sub_nonneg.mpr (Real.one_le_exp ht.le))
      calc
        _ ≤ Real.exp (q * (Real.exp t - 1)) ^ k := by
          apply pow_le_pow_left₀ (by linarith)
          simpa only [add_comm] using Real.add_one_le_exp (q * (Real.exp t - 1))
        _ = _ := by rw [← Real.exp_nat_mul, ← hklam, mul_assoc]
  have hpow (d : ℕ) (hd : 1 ≤ d) :
      (∑ bits, w bits * X bits ^ (2*d)) ≤
        ((2 * (d : ℝ)) / Real.log (1 + 2 * (d : ℝ) / lam)) ^ (2*d) := by
    let n : ℕ := 2*d
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
    have h := (statopia_math_node_1272216057_d49a8b8d P X Measurable.of_discrete
      (Filter.Eventually.of_forall hX0) lam hlam (by rw [hInt, hmean]) hPmgf (n : ℝ) hn).1
    rw [hInt] at h
    simp only [Real.rpow_natCast] at h
    have he : (∑ bits, w bits * (X bits ^ n / lam ^ n)) =
        (∑ bits, w bits * X bits ^ n) / lam ^ n := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro bits _
      ring
    simp_rw [div_pow (X _) lam n] at h
    rw [he] at h
    have h' := (div_le_iff₀ (pow_pos hlam n)).mp h
    rw [← mul_pow] at h'
    have he' : ((n : ℝ) / lam / Real.log (1 + (n : ℝ) / lam)) * lam =
        (n : ℝ) / Real.log (1 + (n : ℝ) / lam) := by
      field_simp [hlam.ne']
    rw [he'] at h'
    simpa only [n, Nat.cast_mul, Nat.cast_ofNat] using h'
  let W (s t : Equiv.Perm (Fin m)) := (nu s).toReal * (nu t).toReal
  have hW (s t : Equiv.Perm (Fin m)) : 0 ≤ W s t := by dsimp [W]; positivity
  have hnu : (∑ s, (nu s).toReal) = 1 := by
    simp only [nu, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_inv_cancel₀
    positivity
  have hWW : (∑ s, ∑ t, W s t) = 1 := by
    simp only [W, ← Finset.mul_sum, hnu, mul_one]
  let c (d : ℕ) : ℝ := mu ^ (2*d) / (Nat.factorial d : ℝ) / (2 : ℝ)^d
  have hc (d : ℕ) : 0 ≤ c d := by dsimp [c]; positivity
  let T (d : ℕ) : ℝ := (d : ℝ) / Real.log (1 + 2 * (d : ℝ) / lam)
  have hterm (d : ℕ) (hd : 1 ≤ d) :
      (∑ s, ∑ t, W s t * (mu ^ (2*d) * R s t ^ d / (Nat.factorial d : ℝ))) ≤
        ((2 : ℝ)^d * mu ^ (2*d) / (Nat.factorial d : ℝ)) * T d ^ (2*d) := by
    have hconv : ConvexOn ℝ (Set.Icc (0 : ℝ) (k : ℝ)) (fun x : ℝ => x ^ (2*d)) :=
      ((even_two.mul_right d).convexOn_pow (𝕜 := ℝ)).subset (Set.subset_univ _) (convex_Icc _ _)
    have ho : (∑ s, ∑ t, W s t * (H s t : ℝ) ^ (2*d)) ≤ ∑ bits, w bits * X bits ^ (2*d) :=
      clique_overlap_convex_order_271d3629 m k hk hkm _ hconv
    calc
      _ ≤ ∑ s, ∑ t, W s t * (c d * (H s t : ℝ) ^ (2*d)) := by
        apply Finset.sum_le_sum
        intro s _
        apply Finset.sum_le_sum
        intro t _
        apply mul_le_mul_of_nonneg_left _ (hW s t)
        have hh := pow_le_pow_left₀ (show 0 ≤ R s t by dsimp [R]; positivity) (hR s t) d
        calc
          _ ≤ mu ^ (2*d) * (((H s t : ℝ)^2 / 2)^d) / (Nat.factorial d : ℝ) := by
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity)
          _ = _ := by rw [div_pow, ← pow_mul]; dsimp [c]; ring
      _ = c d * (∑ s, ∑ t, W s t * (H s t : ℝ) ^ (2*d)) := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ ≤ c d * (∑ bits, w bits * X bits ^ (2*d)) := mul_le_mul_of_nonneg_left ho (hc d)
      _ ≤ c d * (2 * T d) ^ (2*d) := by
        apply mul_le_mul_of_nonneg_left _ (hc d)
        simpa only [T, mul_div_assoc] using hpow d hd
      _ = _ := by
        rw [mul_pow, pow_mul, show (2 : ℝ)^2 = 2 * 2 by norm_num, mul_pow]
        dsimp [c]
        field_simp
  change (∑ s, ∑ t, W s t * (1 + ∑ d ∈ Finset.Icc 1 D,
    mu ^ (2*d) * R s t ^ d / (Nat.factorial d : ℝ))) ≤
    1 + ∑ d ∈ Finset.Icc 1 D, ((2 : ℝ)^d * mu ^ (2*d) / (Nat.factorial d : ℝ)) * T d ^ (2*d)
  simp only [mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hWW, add_le_add_iff_left]
  have hswap : ∀ s : Equiv.Perm (Fin m),
      (∑ t, ∑ d ∈ Finset.Icc 1 D, W s t * (mu ^ (2*d) * R s t ^ d / (Nat.factorial d : ℝ))) =
      ∑ d ∈ Finset.Icc 1 D, ∑ t, W s t * (mu ^ (2*d) * R s t ^ d / (Nat.factorial d : ℝ)) :=
    fun _ => Finset.sum_comm
  simp only [hswap]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum (fun d hd => hterm d (Finset.mem_Icc.mp hd).1)
  /- @proof-region region.target-node.session.0b2b3d1c0ad46440 end -/

end

end Statlib.Imported

