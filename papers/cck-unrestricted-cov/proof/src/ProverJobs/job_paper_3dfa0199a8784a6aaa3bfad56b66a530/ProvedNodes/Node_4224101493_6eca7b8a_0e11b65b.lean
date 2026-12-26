import Lean
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Vocabulary
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.Base
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1444410061_3207cb6d_5f316315
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_1874020420_b7dfb253_f0c99009
import ProverJobs.job_paper_3dfa0199a8784a6aaa3bfad56b66a530.ProvedNodes.Node_3923038332_96d3cc2c_dfc79536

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
theorem masked_group_coarse_shell_6eca7b8a : ∀ {S : Type*} [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    {n d : ℕ} (hd : 1 ≤ d) (eta : Fin n → S → Fin d → ℝ)
    (L delta : ℝ) (hL : 1 ≤ L) (hlog : Real.log (d : ℝ) ≤ L)
    (hdelta : 0 < delta) (hsmall : delta * L ≤ 1)
    (hsmallSq : delta ^ (2 : ℕ) * L ≤ (1 : ℝ) / 100)
    (hMeas : ∀ i : Fin n, Measurable (eta i))
    (hIndep : iIndepFun eta P)
    (hCenter : ∀ i : Fin n, (∫ w : S, eta i w ∂P) = 0)
    (hBound : ∀ i : Fin n, ∀ᵐ w ∂P, ‖eta i w‖ ≤ delta)
    (hMoment : ∀ j : Fin d, (∑ i : Fin n, (∫ w : S, (eta i w j) ^ (2 : ℕ) ∂P)) = 1),
    let E := Fin d → ℝ
    let A := Fin n → E × Bool
    let K : ℝ := min (Real.sqrt L) (∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P)
    ∃ I : Finset (Fin n),
      let groups : Fin 2 → Finset (Fin n) := fun l => if l = 0 then I else Iᶜ
      ∀ t : ℝ, 0 ≤ t → t ≤ (1 : ℝ) / 2 →
        let rho : ℝ := (1 - t) / (1 + t) ^ (2 : ℕ)
        let nu : Measure Bool := ENNReal.ofReal rho • Measure.dirac true +
          ENNReal.ofReal (1 - rho) • Measure.dirac false
        let mu : Measure A := Measure.pi (fun i : Fin n => (Measure.map (eta i) P).prod nu)
        let maskLaw : Measure (Fin n → Bool) := Measure.pi (fun _ : Fin n => nu)
        let M : Fin 2 → A → E := fun l a =>
          (1 + t) • (∑ i ∈ groups l, if (a i).2 = true then (a i).1 else 0)
        let splice : A × A → Fin n → E × Bool := fun aa i =>
          if i ∈ I then aa.1 i else aa.2 i
        (∀ (l : Fin 2) (z : E) (lo hi : ℝ), lo ≤ hi →
          mu.real {a : A | (⨆ j : Fin d, M l a j + z j) ∈ Set.Icc lo hi} ≤
            1000 * (hi - lo + 8 * delta) * K) ∧
        (Measure.map (fun aa : A × A =>
            ((fun i : Fin n => (splice aa i).1), (fun i : Fin n => (splice aa i).2)))
            (mu.prod mu) =
          (Measure.map (fun w : S => fun i : Fin n => eta i w) P).prod maskLaw) ∧
        (∀ b : Fin n → Bool,
          maskLaw {b} = ∏ i : Fin n, ENNReal.ofReal (if b i = true then rho else 1 - rho)) := by
  /- @proof-region region.target-node.session.00605fc63dbddf1f begin -/
  classical
  intro S _ P _ n d hd eta L delta hL hlog hdelta hsmall hsmallSq hMeas hIndep hCenter hBound hMoment E A K
  let v : Fin n → Fin d → ℝ := fun i j => ∫ w : S, (eta i w j) ^ 2 ∂P
  have hv : ∀ i j, 0 ≤ v i j ∧ v i j ≤ delta ^ 2 := by
    intro i j
    have hm : Measurable (fun w : S => (eta i w j) ^ 2) := ((measurable_pi_apply j).comp (hMeas i)).pow_const 2
    have hb : ∀ᵐ w ∂P, (eta i w j) ^ 2 ≤ delta ^ 2 := by
      filter_upwards [hBound i] with w hw
      have h := (norm_le_pi_norm (eta i w) j).trans hw
      rw [Real.norm_eq_abs] at h
      nlinarith [abs_le.mp h, sq_nonneg (eta i w j)]
    have hi : Integrable (fun w : S => (eta i w j) ^ 2) P :=
      Integrable.of_bound hm.aestronglyMeasurable _ (hb.mono fun w hw => by simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (eta i w j))] using hw)
    refine ⟨integral_nonneg (fun w => sq_nonneg _), ?_⟩
    calc
      v i j ≤ ∫ _w : S, delta ^ 2 ∂P := integral_mono_ae hi (integrable_const _) hb
      _ = delta ^ 2 := by simp
  obtain ⟨I, hI⟩ := balanced_variance_partition_b7dfb253 n d L (delta ^ 2) v hd hL (sq_nonneg _) hlog hsmallSq hv hMoment
  refine ⟨I, ?_⟩
  intro groups t ht ht' rho nu mu maskLaw M splice
  have hgroups : ∀ l j, (1 : ℝ) / 3 ≤ ∑ i ∈ groups l, v i j ∧ (∑ i ∈ groups l, v i j) ≤ 2 / 3 := by
    intro l j
    by_cases hl : l = 0
    · simpa [groups, hl] using hI j
    · have h := Finset.sum_compl_add_sum I (fun i => v i j)
      have he : (∑ i : Fin n, v i j) = 1 := hMoment j
      rw [he] at h
      obtain ⟨ha, hb⟩ := hI j
      simp only [groups, if_neg hl]
      constructor <;> linarith
  have hden : 0 < (1 + t) ^ 2 := by positivity
  have hrho0 : 0 ≤ rho := div_nonneg (by linarith) hden.le
  have hrho1 : rho ≤ 1 := (div_le_iff₀ hden).2 (by nlinarith [sq_nonneg t])
  haveI : IsProbabilityMeasure nu := by
    constructor
    change ENNReal.ofReal rho • Measure.dirac true Set.univ + ENNReal.ofReal (1 - rho) • Measure.dirac false Set.univ = 1
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hrho0 (sub_nonneg.mpr hrho1)]
    simp
  have hnu : ∀ b : Bool, nu {b} = ENNReal.ofReal (if b = true then rho else 1 - rho) := by
    intro b
    cases b <;> simp [nu, Measure.dirac_apply', Set.indicator]
  let p : Fin n → Measure E := fun i => Measure.map (eta i) P
  let q : Fin n → Measure (E × Bool) := fun i => (p i).prod nu
  haveI hp : ∀ i, IsProbabilityMeasure (p i) := fun i => Measure.isProbabilityMeasure_map (hMeas i).aemeasurable
  haveI hq : ∀ i, IsProbabilityMeasure (q i) := fun i => by dsimp [q]; infer_instance
  haveI hmu : IsProbabilityMeasure mu := by change IsProbabilityMeasure (Measure.pi q); infer_instance
  haveI hmasks : IsProbabilityMeasure maskLaw := by dsimp [maskLaw]; infer_instance
  have heval (i : Fin n) : MeasurePreserving (fun a : A => a i) mu (q i) :=
    measurePreserving_eval q i
  have hvec : Measure.map (fun w : S => fun i : Fin n => eta i w) P = Measure.pi p :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hMeas i).aemeasurable)).1 hIndep
  have hind : iIndepFun (fun (i : Fin n) (a : A) => a i) mu := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (heval i).measurable.aemeasurable)).2
    change Measure.map id mu = Measure.pi (fun i => Measure.map (fun a : A => a i) mu)
    simp only [Measure.map_id, fun i => (heval i).map_eq]
    rfl
  have hsplice : Measure.map splice (mu.prod mu) = mu := by
    have hs : Measurable splice := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ∈ I
      · simpa [splice, hi] using (heval i).measurable.comp measurable_fst
      · simpa [splice, hi] using (heval i).measurable.comp measurable_snd
    symm
    change Measure.pi q = _
    apply Measure.pi_eq
    intro s hs'
    let s₀ : Fin n → Set (E × Bool) := fun i => if i ∈ I then s i else Set.univ
    let s₁ : Fin n → Set (E × Bool) := fun i => if i ∈ I then Set.univ else s i
    have he : splice ⁻¹' (Set.univ.pi s) = (Set.univ.pi s₀) ×ˢ (Set.univ.pi s₁) := by
      ext aa
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro hh
        constructor <;> intro i <;> by_cases hi : i ∈ I <;> simpa [s₀, s₁, splice, hi] using hh i
      · rintro ⟨h₀, h₁⟩ i
        by_cases hi : i ∈ I
        · simpa [s₀, splice, hi] using h₀ i
        · simpa [s₁, splice, hi] using h₁ i
    rw [Measure.map_apply hs (MeasurableSet.univ_pi hs'), he, Measure.prod_prod]
    change Measure.pi q (Set.univ.pi s₀) * Measure.pi q (Set.univ.pi s₁) = _
    rw [Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ I <;> simp [s₀, s₁, hi]
  let split : A ≃ᵐ (Fin n → E) × (Fin n → Bool) := MeasurableEquiv.arrowProdEquivProdArrow E Bool (Fin n)
  have hsplit : MeasurePreserving split mu ((Measure.pi p).prod maskLaw) :=
    measurePreserving_arrowProdEquivProdArrow E Bool (Fin n) p (fun _ => nu)
  have hηint (i : Fin n) : Integrable (eta i) P :=
    Integrable.of_bound (hMeas i).aestronglyMeasurable delta (hBound i)
  have hpbound (i : Fin n) : ∀ᵐ x ∂p i, ‖x‖ ≤ delta :=
    (ae_map_iff (hMeas i).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).2 (hBound i)
  have hfst (i : Fin n) : MeasurePreserving (Prod.fst : E × Bool → E) (q i) (p i) :=
    measurePreserving_fst
  have hgateMeas {G : Type} [MeasurableSpace G] {f : E → G} {c : G}
      (hf : Measurable f) : Measurable (fun x : E × Bool => if x.2 = true then f x.1 else c) :=
    (hf.comp measurable_fst).ite ((measurableSet_singleton true).preimage measurable_snd) measurable_const
  have hgate {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
      (i : Fin n) (f : E → G) (hf : Measurable f) (C : ℝ) (hC : 0 ≤ C)
      (hb : ∀ᵐ x ∂p i, ‖f x‖ ≤ C) :
      (∫ x : E × Bool, (if x.2 = true then f x.1 else 0) ∂q i) =
        rho • (∫ w : S, f (eta i w) ∂P) := by
    have hi : Integrable (fun x : E × Bool => if x.2 = true then f x.1 else 0) (q i) := by
      apply Integrable.of_bound (hgateMeas hf).aestronglyMeasurable C
      filter_upwards [(hfst i).quasiMeasurePreserving.ae hb] with x hx
      change ‖f x.1‖ ≤ C at hx
      split_ifs <;> simp_all
    have hinner (x : E) : (∫ b : Bool, (if b = true then f x else 0) ∂nu) = rho • f x := by
      let g : Bool → G := fun b => if b = true then f x else 0
      have hg (b : Bool) (r : ℝ) : Integrable g (ENNReal.ofReal r • Measure.dirac b) :=
        (integrable_dirac (f := g) (a := b) (by simp)).smul_measure (by simp)
      change ∫ b, g b ∂(ENNReal.ofReal rho • Measure.dirac true + ENNReal.ofReal (1 - rho) • Measure.dirac false) = _
      rw [integral_add_measure (hg true rho) (hg false (1 - rho)), integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp [g, ENNReal.toReal_ofReal hrho0]
    change (∫ x : E × Bool, (if x.2 = true then f x.1 else 0) ∂(p i).prod nu) = _
    rw [integral_prod _ hi]
    simp only [hinner]
    rw [integral_smul, integral_map (hMeas i).aemeasurable hf.aestronglyMeasurable]
  refine ⟨?_, ?_, ?_⟩
  · intro l z lo hi hlo
    let g : Fin n → E × Bool → E := fun i x =>
      if i ∈ groups l then (1 + t) • (if x.2 = true then x.1 else 0) else 0
    let X : Fin n → A → E := fun i a => g i (a i)
    have hg (i : Fin n) : Measurable (g i) := by
      by_cases hi : i ∈ groups l
      · simpa only [g, if_pos hi] using (hgateMeas (c := (0 : E)) measurable_id).const_smul (1 + t)
      · simpa only [g, if_neg hi] using (measurable_const : Measurable (fun _ : E × Bool => (0 : E)))
    have hXm (i : Fin n) : Measurable (X i) := (hg i).comp (heval i).measurable
    have hXi : iIndepFun X mu := hind.comp g hg
    have hXc (i : Fin n) : (∫ a : A, X i a ∂mu) = 0 := by
      change (∫ a : A, g i (a i) ∂mu) = 0
      rw [← integral_map (heval i).measurable.aemeasurable (hg i).aestronglyMeasurable, (heval i).map_eq]
      by_cases hi : i ∈ groups l
      · simp only [g, if_pos hi]
        have hh := hgate i (fun x : E => x) measurable_id delta hdelta.le (hpbound i)
        dsimp only at hh
        rw [integral_smul, hh, hCenter i]
        simp
      · simp [g, hi]
    have hXb (i : Fin n) : ∀ᵐ a ∂mu, ‖X i a‖ ≤ 2 * delta := by
      have hpull := ((hfst i).comp (heval i)).quasiMeasurePreserving.ae (hpbound i)
      filter_upwards [hpull] with a ha
      change ‖(a i).1‖ ≤ delta at ha
      change ‖g i (a i)‖ ≤ _
      simp only [g]
      split_ifs with hi hj
      all_goals try (simp only [smul_zero, norm_zero]; positivity)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
      exact (mul_le_mul_of_nonneg_left ha (by linarith)).trans (by nlinarith)
    have hsum (a : A) : (∑ i : Fin n, X i a) = M l a := by
      change (∑ i : Fin n, g i (a i)) = _
      simp only [M, g, Finset.smul_sum]
      rw [← Finset.sum_filter]
      simp
    have hscale : (1 + t) ^ 2 * rho = 1 - t := by
      change (1 + t) ^ 2 * ((1 - t) / ((1 + t) ^ 2)) = 1 - t
      field_simp [hden.ne']
    have hsec (i : Fin n) (j : Fin d) :
        (∫ a : A, (X i a j) ^ 2 ∂mu) = if i ∈ groups l then (1 - t) * v i j else 0 := by
      have hm : Measurable (fun x : E × Bool => (g i x j) ^ 2) := ((measurable_pi_apply j).comp (hg i)).pow_const 2
      change (∫ a : A, (g i (a i) j) ^ 2 ∂mu) = _
      rw [← integral_map (heval i).measurable.aemeasurable hm.aestronglyMeasurable, (heval i).map_eq]
      by_cases hi : i ∈ groups l
      · have hb : ∀ᵐ x ∂p i, ‖(x j) ^ 2‖ ≤ delta ^ 2 := by
          filter_upwards [hpbound i] with x hx
          have hh := (norm_le_pi_norm x j).trans hx
          rw [Real.norm_eq_abs] at hh
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [abs_le.mp hh, sq_nonneg (x j)]
        have hmom := hgate i (fun x : E => (x j) ^ 2) ((measurable_pi_apply j).pow_const 2)
          (delta ^ 2) (sq_nonneg _) hb
        have heq (x : E × Bool) : (g i x j) ^ 2 = (1 + t) ^ 2 * (if x.2 = true then (x.1 j) ^ 2 else 0) := by
          simp only [g, if_pos hi]
          split_ifs
          · change ((1 + t) * x.1 j) ^ 2 = _
            exact mul_pow _ _ _
          · rw [smul_zero]
            change (0 : ℝ) ^ 2 = (1 + t) ^ 2 * 0
            simp
        simp_rw [heq]
        rw [integral_const_mul, hmom, if_pos hi, smul_eq_mul, ← mul_assoc, hscale]
      · simp only [g, if_neg hi]
        change (∫ _x : E × Bool, (0 : ℝ) ^ 2 ∂q i) = 0
        simp
    have hsecs (j : Fin d) : (∑ i : Fin n, ∫ a : A, (X i a j) ^ 2 ∂mu) =
        (1 - t) * ∑ i ∈ groups l, v i j := by
      simp_rw [hsec]
      rw [← Finset.sum_filter, Finset.mul_sum]
      simp
    have hlow (j : Fin d) : (1 : ℝ) / 6 ≤ ∑ i : Fin n, ∫ a : A, (X i a j) ^ 2 ∂mu := by
      rw [hsecs]
      have hs := mul_le_mul_of_nonneg_left (hgroups l j).1 (by linarith : 0 ≤ 1 - t)
      linarith
    have hupp (j : Fin d) : (∑ i : Fin n, ∫ a : A, (X i a j) ^ 2 ∂mu) ≤ 1 := by
      rw [hsecs]
      have hs := mul_le_mul_of_nonneg_left (hgroups l j).2 (by linarith : 0 ≤ 1 - t)
      linarith
    have hlognorm : (∫ a : A, ‖M l a‖ ∂mu) ≤ 6 * Real.sqrt L := by
      simpa only [hsum] using bounded_independent_supnorm_log_bound_96d3cc2c mu n d X (2 * delta) L
        hd hXm hXi hXc (by positivity) hL hlog (by linarith [hsmall] : (2 * delta) * L ≤ 2) hXb hupp
    have hfullnorm : (∫ a : A, ‖M l a‖ ∂mu) ≤ 2 * (∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P) := by
      have hsub (J : Finset (Fin n)) : (∫ w : S, ‖∑ i ∈ J, eta i w‖ ∂P) ≤
          ∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P := by
        let U : S → E := fun w => ∑ i ∈ J, eta i w
        let V : S → E := fun w => ∑ i ∈ Jᶜ, eta i w
        have hu : Measurable U := J.measurable_fun_sum (fun i _ => hMeas i)
        have hv' : Measurable V := Jᶜ.measurable_fun_sum (fun i _ => hMeas i)
        have hui : Integrable U P := integrable_finset_sum J (fun i _ => hηint i)
        have hvi : Integrable V P := integrable_finset_sum Jᶜ (fun i _ => hηint i)
        have hvc : (∫ w, V w ∂P) = 0 := by
          change (∫ w, ∑ i ∈ Jᶜ, eta i w ∂P) = 0
          rw [integral_finset_sum Jᶜ (fun i _ => hηint i)]
          simp only [hCenter, Finset.sum_const_zero]
        have hUV : (fun w => U w + V w) = fun w => ∑ i : Fin n, eta i w := by
          funext w
          simpa only [U, V, add_comm] using Finset.sum_compl_add_sum J (fun i => eta i w)
        have hdis : Disjoint J Jᶜ := Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_compl.mp hj) hi)
        have hUVind : IndepFun U V P := by
          let sumF (T : Finset (Fin n)) (x : (i : {i // i ∈ T}) → E) : E := ∑ i, x i
          have hm (T : Finset (Fin n)) : Measurable (sumF T) :=
            Finset.univ.measurable_fun_sum (fun i _ => measurable_pi_apply i)
          have hh := (iIndepFun.indepFun_finset J Jᶜ hdis hIndep hMeas).comp (hm J) (hm Jᶜ)
          have he (T : Finset (Fin n)) : (sumF T ∘ fun w : S => fun i : {i // i ∈ T} => eta i w) =
              fun w : S => ∑ i ∈ T, eta i w := by
            funext w
            exact (Finset.sum_subtype T (fun _ => Iff.rfl) (fun i => eta i w)).symm
          rwa [he J, he Jᶜ] at hh
        have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hv'.aemeasurable).mp hUVind
        have hfprod : Integrable (fun ww : S × S => ‖U ww.1 + V ww.2‖) (P.prod P) := by
          have hu' := (measurePreserving_fst (μ := P) (ν := P)).integrable_comp_of_integrable hui
          have hv'' := (measurePreserving_snd (μ := P) (ν := P)).integrable_comp_of_integrable hvi
          exact (hu'.add hv'').norm
        have houter (w : S) : ‖U w‖ ≤ ∫ w' : S, ‖U w + V w'‖ ∂P := by
          have hh := norm_integral_le_integral_norm (μ := P) (fun w' => U w + V w')
          rw [integral_add (integrable_const _) hvi, integral_const, hvc] at hh
          simpa using hh
        have heq : (∫ ww : S × S, ‖U ww.1 + V ww.2‖ ∂P.prod P) = ∫ w : S, ‖U w + V w‖ ∂P := by
          let f : E × E → ℝ := fun xy => ‖xy.1 + xy.2‖
          have hf : Measurable f := (measurable_fst.add measurable_snd).norm
          have hm : Measurable (Prod.map U V) := (hu.comp measurable_fst).prodMk (hv'.comp measurable_snd)
          calc
            _ = ∫ xy, f xy ∂Measure.map (Prod.map U V) (P.prod P) :=
              (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm
            _ = ∫ xy, f xy ∂Measure.map (fun w => (U w, V w)) P := by
              rw [hlaw, Measure.map_prod_map P P hu hv']
            _ = _ := integral_map (hu.prodMk hv').aemeasurable hf.aestronglyMeasurable
        change (∫ w, ‖U w‖ ∂P) ≤ _
        calc
          _ ≤ ∫ w : S, ∫ w' : S, ‖U w + V w'‖ ∂P ∂P :=
            integral_mono hui.norm hfprod.integral_prod_left houter
          _ = ∫ ww : S × S, ‖U ww.1 + V ww.2‖ ∂P.prod P := (integral_prod _ hfprod).symm
          _ = _ := by
            rw [heq]
            simp_rw [congrFun hUV]
      let F : (Fin n → E) × (Fin n → Bool) → ℝ := fun xb =>
        ‖(1 + t) • (∑ i ∈ groups l, if xb.2 i = true then xb.1 i else 0)‖
      have hF : Measurable F := by
        have hfs : Measurable (fun xb : (Fin n → E) × (Fin n → Bool) =>
              ∑ i ∈ groups l, if xb.2 i = true then xb.1 i else 0) :=
          (groups l).measurable_fun_sum (fun i _ =>
            ((measurable_pi_apply i).comp measurable_fst).ite
              ((measurableSet_singleton true).preimage ((measurable_pi_apply i).comp measurable_snd)) measurable_const)
        exact (hfs.const_smul (1 + t)).norm
      have hFi : Integrable F ((Measure.pi p).prod maskLaw) := by
        apply (hsplit.integrable_comp hF.aestronglyMeasurable).1
        change Integrable (fun a : A => ‖M l a‖) mu
        simp_rw [← hsum]
        exact (integrable_finset_sum Finset.univ (fun i _ => Integrable.of_bound (hXm i).aestronglyMeasurable _ (hXb i))).norm
      let η : S → Fin n → E := fun w i => eta i w
      have hη : MeasurePreserving η P (Measure.pi p) := ⟨measurable_pi_lambda _ hMeas, hvec⟩
      have hprod := hη.prod (MeasurePreserving.id maskLaw)
      have hFi' := hprod.integrable_comp_of_integrable hFi
      have htransfer : (∫ a : A, ‖M l a‖ ∂mu) = ∫ b : Fin n → Bool, ∫ w : S, F (η w, b) ∂P ∂maskLaw := by
        calc
          _ = ∫ xb, F xb ∂(Measure.pi p).prod maskLaw := hsplit.integral_comp' F
          _ = ∫ wb : S × (Fin n → Bool), F (η wb.1, wb.2) ∂P.prod maskLaw := by
            rw [← hprod.map_eq]
            exact integral_map hprod.measurable.aemeasurable hF.aestronglyMeasurable
          _ = _ := integral_prod_symm _ hFi'
      have hc : (∫ _b : Fin n → Bool, 2 * (∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P) ∂maskLaw) =
          2 * (∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P) := by simp
      rw [htransfer, ← hc]
      apply integral_mono hFi'.integral_prod_right (integrable_const _)
      intro b
      let J := (groups l).filter (fun i => b i = true)
      have hnonneg : 0 ≤ ∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P := integral_nonneg (fun _ => norm_nonneg _)
      have hpoint (w : S) : F (η w, b) = (1 + t) * ‖∑ i ∈ J, eta i w‖ := by
        change ‖(1 + t) • (∑ i ∈ groups l, if b i = true then eta i w else 0)‖ = _
        rw [← Finset.sum_filter, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 + t)]
      change (∫ w : S, F (η w, b) ∂P) ≤ 2 * (∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P)
      simp_rw [hpoint]
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left (hsub J) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hnonneg)
    have hnorm : (∫ a : A, ‖M l a‖ ∂mu) ≤ 6 * K := by
      have hn : 0 ≤ ∫ w : S, ‖∑ i : Fin n, eta i w‖ ∂P := integral_nonneg (fun _ => norm_nonneg _)
      change _ ≤ 6 * min _ _
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 6)]
      exact le_min hlognorm (by linarith)
    have hshell := bounded_sum_maximum_shell_3207cb6d mu hd X (2 * delta) (1 / 6)
      (by positivity) (by norm_num) hXm hXi hXc hXb hlow z lo hi hlo
    dsimp only at hshell
    simp_rw [hsum] at hshell
    have hwidth : 0 ≤ hi - lo + 8 * delta := by linarith
    have he : (2 / ((1 : ℝ) / 6)) * (hi - lo + 4 * (2 * delta)) = 12 * (hi - lo + 8 * delta) := by ring
    rw [he] at hshell
    exact hshell.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans (by
      have hK : 0 ≤ K := le_min (Real.sqrt_nonneg _) (integral_nonneg (fun _ => norm_nonneg _))
      nlinarith [mul_nonneg hwidth hK]))
  · have hs : Measurable splice := by
      apply measurable_pi_lambda
      intro i
      by_cases hi : i ∈ I
      · simpa only [splice, if_pos hi] using (heval i).measurable.comp measurable_fst
      · simpa only [splice, if_neg hi] using (heval i).measurable.comp measurable_snd
    change Measure.map (split ∘ splice) (mu.prod mu) = _
    rw [← Measure.map_map hsplit.measurable hs, hsplice, hsplit.map_eq, hvec]
  · intro b
    change Measure.pi (fun _ : Fin n => nu) {b} = _
    rw [Measure.pi_singleton]
    simp only [hnu]
  /- @proof-region region.target-node.session.00605fc63dbddf1f end -/

end Statlib.Imported

