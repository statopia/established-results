import Lean
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Vocabulary
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.ProvedNodes
import ProverJobs.job_09f932fb_9a73_48f2_aae9_80079ccef8bc.Base

namespace PaperProofTasks.job_09f932fb_9a73_48f2_aae9_80079ccef8bc

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

theorem Theorem_1 {Omega : Type*} [MeasurableSpace Omega] {d : ℕ} (hd : 0 < d)
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Pi : Measure ℝ) [IsProbabilityMeasure Pi]
    (X : ℕ → Omega → ℝ) (g : SGDState d → ℝ → ℝ) (thetaStar : SGDState d)
    (p mu L : ℝ) (hp : 1 < p) (hmu : 0 < mu) (hL : 0 < L)
    (hX : ∀ n : ℕ, Measurable (X n))
    (hIndep : iIndepFun X P)
    (hIdent : ∀ n : ℕ, IdentDistrib (X n) (X 0) P P)
    (hLaw : Measure.map (X 0) P = Pi)
    (hLossMeas : ∀ theta : SGDState d, Measurable (g theta))
    (hLoss : ∀ theta : SGDState d, Integrable (g theta) Pi)
    (hMin : ∀ theta : SGDState d, sgdObjective g Pi thetaStar ≤ sgdObjective g Pi theta)
    (hDiff : ∀ x : ℝ, ContDiff ℝ 1 (fun theta : SGDState d => g theta x))
    (hGradMeas : Measurable (fun z : SGDState d × ℝ => sgdGradient g z.1 z.2))
    (hStrong : ∀ theta theta' : SGDState d,
      mu * ‖theta - theta'‖ ^ (2 : ℕ) ≤
        Inner.inner ℝ (sgdMeanGradient g Pi theta - sgdMeanGradient g Pi theta')
          (theta - theta'))
    (hGradAtMin : MemLp (sgdGradient g thetaStar) (ENNReal.ofReal p) Pi)
    (hGradLip : ∀ theta theta' : SGDState d,
      MemLp (fun x => sgdGradient g theta x - sgdGradient g theta' x) (ENNReal.ofReal p) Pi ∧
      sgdMomentNorm p Pi (fun x => sgdGradient g theta x - sgdGradient g theta' x) ≤
        L * ‖theta - theta'‖) :
    (∀ gamma : ℝ, 0 < gamma → gamma < sgdStepBoundary p mu L →
      ∃ rho : ℝ, 0 ≤ rho ∧ rho ^ p = sgdRhoPower p mu L gamma ∧ rho ^ p < 1 ∧
        (∀ theta theta' : SGDState d,
          sgdMomentNorm p Pi (fun x => sgdUpdate g gamma (theta, x) -
            sgdUpdate g gamma (theta', x)) ≤ rho * ‖theta - theta'‖) ∧
        ∃ pi : ProbabilityMeasure (SGDState d),
          sgdIsStationary g gamma Pi pi ∧
          (∀ other : ProbabilityMeasure (SGDState d), sgdIsStationary g gamma Pi other → other = pi) ∧
          Integrable (fun y : SGDState d => ‖y‖ ^ p) pi.toMeasure ∧
          (∀ (theta0 : SGDState d) (f : BoundedContinuousFunction (SGDState d) ℝ),
            Tendsto (fun k : ℕ => ∫ w, f (sgdIterate g gamma X (fun _ => theta0) k w) ∂P)
              atTop (𝓝 (∫ y, f y ∂pi.toMeasure))) ∧
          (let Q := P.prod pi.toMeasure
           let stat := sgdStationaryIterate g gamma X
           (∀ k : ℕ, Measure.map (stat k) Q = pi.toMeasure) ∧
           (∀ (theta0 : SGDState d) (k : ℕ),
             sgdMomentNorm p Q (fun z =>
               sgdIterate g gamma X (fun _ => theta0) k z.1 - stat k z) ≤
               rho ^ k * sgdMomentNorm p Q (fun z => theta0 - stat 0 z) ∧
             rho ^ k * sgdMomentNorm p Q (fun z => theta0 - stat 0 z) =
               rho ^ k * ((∫ y, ‖theta0 - y‖ ^ p ∂pi.toMeasure) ^ (1 / p))))) ∧
    (2 ≤ p → ∃ C delta : ℝ, 0 < C ∧ 0 < delta ∧
      ∀ eta : ℝ, 0 < eta → eta < delta → eta < sgdStepBoundary p mu L →
      ∀ piEta : ProbabilityMeasure (SGDState d), sgdIsStationary g eta Pi piEta →
      ∀ k : ℕ,
        (sgdMomentNorm p (P.prod piEta.toMeasure) (fun z =>
          sgdStationaryIterate g eta X k z - thetaStar)) ^ (2 : ℕ) ≤ C * eta)
:= by
  /- @proof-region region.root.2659296d160d begin -/
  have hp0 : 0 < p := by linarith
  have hpow {α : Type} [MeasurableSpace α] {ν : Measure α} {f : α → SGDState d}
      (hf : MemLp f (ENNReal.ofReal p) ν) : Integrable (fun x => ‖f x‖ ^ p) ν := by
    simpa only [ENNReal.toReal_ofReal hp0.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top
  have hUpdate (γ : ℝ) : Measurable (sgdUpdate g γ) := by
    exact measurable_fst.sub (measurable_const.smul hGradMeas)
  have hLawAll (n : ℕ) : Measure.map (X n) P = Pi := (hIdent n).map_eq.trans hLaw
  have hRoot {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (x ^ p * y ^ p) ^ (1 / p) = x * y := by
    rw [← Real.mul_rpow hx hy, ← Real.rpow_mul (mul_nonneg hx hy),
      show p * (1 / p) = 1 by field_simp, Real.rpow_one]
  let Past (k : ℕ) := (↑(Finset.range k) : Type) → ℝ
  let past (k : ℕ) (w : Omega) : Past k := fun i => X i.val w
  have hPast (k : ℕ) : Measurable (past k) :=
    measurable_pi_lambda _ (fun i => hX i.val)
  have hSplit (k : ℕ) : Measure.map (fun w => (X k w, past k w)) P =
      Pi.prod (Measure.map (past k) P) := by
    let j : (↑({k} : Finset ℕ) : Type) := ⟨k, by simp⟩
    have hdis : Disjoint ({k} : Finset ℕ) (Finset.range k) := by
      rw [disjoint_comm, Finset.disjoint_singleton_right, Finset.mem_range]
      exact lt_irrefl k
    have hi := iIndepFun.indepFun_finset {k} (Finset.range k) hdis hIndep hX
    have hi' : IndepFun (X k) (past k) P :=
      hi.comp (measurable_pi_apply j) measurable_id
    rw [← hLawAll k]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hX k).aemeasurable
      (hPast k).aemeasurable).mp hi'
  have hPastRec (γ : ℝ) (k : ℕ) : ∃ B : Past k × SGDState d → SGDState d,
      Measurable B ∧ ∀ w : Omega, ∀ y : SGDState d,
        B (past k w, y) = sgdStationaryIterate g γ X k (w, y) := by
    induction k with
    | zero => exact ⟨Prod.snd, measurable_snd, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨B, hB, hBeq⟩ := ih
      let up (i : (↑(Finset.range n) : Type)) : (↑(Finset.range (n + 1)) : Type) :=
        ⟨i.val, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp i.property))⟩
      let last : (↑(Finset.range (n + 1)) : Type) := ⟨n, Finset.mem_range.mpr (by omega)⟩
      let T (z : Past (n + 1) × SGDState d) : Past n × SGDState d :=
        (fun i => z.1 (up i), z.2)
      have hT : Measurable T := (measurable_pi_lambda _
        (fun i => (measurable_pi_apply (up i)).comp measurable_fst)).prodMk measurable_snd
      refine ⟨fun z => sgdUpdate g γ (B (T z), z.1 last),
        (hUpdate γ).comp ((hB.comp hT).prodMk ((measurable_pi_apply last).comp measurable_fst)), ?_⟩
      intro w y
      change sgdUpdate g γ (B (past n w, y), X n w) =
        sgdUpdate g γ (sgdStationaryIterate g γ X n (w, y), X n w)
      rw [hBeq]
  have hStatMeas (γ : ℝ) (k : ℕ) : Measurable (sgdStationaryIterate g γ X k) := by
    obtain ⟨B, hB, hBeq⟩ := hPastRec γ k
    convert hB.comp (((hPast k).comp measurable_fst).prodMk measurable_snd) using 1
    funext z
    exact (hBeq z.1 z.2).symm
  have hLift (γ : ℝ) (a : SGDState d) (k : ℕ) (w : Omega) (y : SGDState d) :
      sgdIterate g γ X (fun _ => a) k w = sgdStationaryIterate g γ X k (w, a) := by
    induction k with
    | zero => rfl
    | succ n ih =>
      change sgdUpdate g γ (sgdIterate g γ X (fun _ => a) n w, X n w) =
        sgdUpdate g γ (sgdStationaryIterate g γ X n (w, a), X n w)
      rw [ih]
  have hFresh (π : ProbabilityMeasure (SGDState d)) (k : ℕ)
      {E : Type} [MeasurableSpace E] (B : Past k × SGDState d → E) (hB : Measurable B) :
      MeasurePreserving (fun z : Omega × SGDState d => (B (past k z.1, z.2), X k z.1))
        (P.prod π.toMeasure)
        ((Measure.map (fun z : Omega × SGDState d => B (past k z.1, z.2))
          (P.prod π.toMeasure)).prod Pi) := by
    let M := Measure.map (past k) P
    haveI : IsFiniteMeasure M := by dsimp [M]; infer_instance
    have hf : MeasurePreserving (fun w => (X k w, past k w)) P (Pi.prod M) :=
      ⟨(hX k).prodMk (hPast k), hSplit k⟩
    have ht : MeasurePreserving (fun z : Omega × SGDState d => (X k z.1, (past k z.1, z.2)))
        (P.prod π.toMeasure) (Pi.prod (M.prod π.toMeasure)) :=
      (measurePreserving_prodAssoc Pi M π.toMeasure).comp
        (hf.prod (MeasurePreserving.id π.toMeasure))
    have hbm : MeasurePreserving B (M.prod π.toMeasure)
        (Measure.map B (M.prod π.toMeasure)) := ⟨hB, rfl⟩
    have hpair : MeasurePreserving (fun z : Omega × SGDState d => (B (past k z.1, z.2), X k z.1))
        (P.prod π.toMeasure) ((Measure.map B (M.prod π.toMeasure)).prod Pi) :=
      Measure.measurePreserving_swap.comp (((MeasurePreserving.id Pi).prod hbm).comp ht)
    have hproj := (measurePreserving_snd (μ := Pi) (ν := Measure.map B (M.prod π.toMeasure))).comp
      (((MeasurePreserving.id Pi).prod hbm).comp ht)
    have hmap : Measure.map (fun z : Omega × SGDState d => B (past k z.1, z.2))
        (P.prod π.toMeasure) = Measure.map B (M.prod π.toMeasure) := hproj.map_eq
    rw [hmap]
    exact hpair
  have hStationary (γ : ℝ) (π : ProbabilityMeasure (SGDState d))
      (hπ : sgdIsStationary g γ Pi π) (k : ℕ) :
      Measure.map (sgdStationaryIterate g γ X k) (P.prod π.toMeasure) = π.toMeasure := by
    induction k with
    | zero => exact (measurePreserving_snd (μ := P) (ν := π.toMeasure)).map_eq
    | succ n ih =>
      obtain ⟨B, hB, hBeq⟩ := hPastRec γ n
      have heq : (fun z : Omega × SGDState d => B (past n z.1, z.2)) =
          sgdStationaryIterate g γ X n := funext fun z => hBeq z.1 z.2
      have hj := hFresh π n B hB
      change MeasurePreserving (fun z : Omega × SGDState d =>
          ((fun z : Omega × SGDState d => B (past n z.1, z.2)) z, X n z.1)) _ _ at hj
      rw [heq, ih] at hj
      exact ((show MeasurePreserving (sgdUpdate g γ) (π.toMeasure.prod Pi) π.toMeasure from
        ⟨hUpdate γ, hπ⟩).comp hj).map_eq
  have hFirst : ∀ gamma : ℝ, 0 < gamma → gamma < sgdStepBoundary p mu L →
      ∃ rho : ℝ, 0 ≤ rho ∧ rho ^ p = sgdRhoPower p mu L gamma ∧ rho ^ p < 1 ∧
        (∀ theta theta' : SGDState d,
          sgdMomentNorm p Pi (fun x => sgdUpdate g gamma (theta, x) -
            sgdUpdate g gamma (theta', x)) ≤ rho * ‖theta - theta'‖) ∧
        ∃ pi : ProbabilityMeasure (SGDState d),
          sgdIsStationary g gamma Pi pi ∧
          (∀ other : ProbabilityMeasure (SGDState d), sgdIsStationary g gamma Pi other → other = pi) ∧
          Integrable (fun y : SGDState d => ‖y‖ ^ p) pi.toMeasure ∧
          (∀ (theta0 : SGDState d) (f : BoundedContinuousFunction (SGDState d) ℝ),
            Tendsto (fun k : ℕ => ∫ w, f (sgdIterate g gamma X (fun _ => theta0) k w) ∂P)
              atTop (𝓝 (∫ y, f y ∂pi.toMeasure))) ∧
          (let Q := P.prod pi.toMeasure
           let stat := sgdStationaryIterate g gamma X
           (∀ k : ℕ, Measure.map (stat k) Q = pi.toMeasure) ∧
           (∀ (theta0 : SGDState d) (k : ℕ),
             sgdMomentNorm p Q (fun z =>
               sgdIterate g gamma X (fun _ => theta0) k z.1 - stat k z) ≤
               rho ^ k * sgdMomentNorm p Q (fun z => theta0 - stat 0 z) ∧
             rho ^ k * sgdMomentNorm p Q (fun z => theta0 - stat 0 z) =
               rho ^ k * ((∫ y, ‖theta0 - y‖ ^ p ∂pi.toMeasure) ^ (1 / p)))) := by
    intro γ hγ hγstep
    obtain ⟨ρ, hρ, hρlt, hρeq, hstep⟩ := sgd_one_step_factor_46df6514 hd Pi g thetaStar
      p mu L hp hmu hL hDiff hGradMeas hGradAtMin hGradLip hStrong γ hγ hγstep
    have hAnchor : Integrable (fun v : ℝ => ‖sgdUpdate g γ (thetaStar, v) - thetaStar‖ ^ p) Pi := by
      have heq (v : ℝ) : sgdUpdate g γ (thetaStar, v) - thetaStar =
          (-γ) • sgdGradient g thetaStar v := by
        unfold sgdUpdate
        rw [neg_smul]
        abel
      simpa only [heq] using hpow (hGradAtMin.const_smul (-γ))
    obtain ⟨π, hπ, huniq, hmoment, hconv⟩ := backward_stationary_law_dc17fae5 hd Pi
      (sgdUpdate g γ) (hUpdate γ) p hp thetaStar ρ hρ hρlt hAnchor
      (fun z z' => ⟨hpow (hstep z z').1, (hstep z z').2⟩)
    refine ⟨ρ, hρ, hρeq, ?_, ?_, π, hπ, huniq, hmoment, ?_, hStationary γ π hπ, ?_⟩
    · simpa only [Real.one_rpow] using Real.rpow_lt_rpow hρ hρlt hp0
    · intro z z'
      unfold sgdMomentNorm
      rw [← hRoot hρ (norm_nonneg (z - z'))]
      apply Real.rpow_le_rpow _ (hstep z z').2 (by positivity)
      apply integral_nonneg
      intro v
      positivity
    · intro a f
      let A : ℕ → Omega → SGDState d := Nat.rec (motive := fun _ => Omega → SGDState d)
        (fun _ => a) (fun j prev w => sgdUpdate g γ (prev w, X j w))
      have hA (n : ℕ) : sgdIterate g γ X (fun _ => a) n = A n := by
        induction n with
        | zero => rfl
        | succ n ih =>
          funext w
          change sgdUpdate g γ (sgdIterate g γ X (fun _ => a) n w, X n w) =
            sgdUpdate g γ (A n w, X n w)
          rw [ih]
      simpa only [hA] using hconv P X hX hIndep hIdent hLaw a f
    · intro a k
      let Q := P.prod π.toMeasure
      let C (n : ℕ) (z : Omega × SGDState d) : SGDState d × SGDState d :=
        (sgdIterate g γ X (fun _ => a) n z.1, sgdStationaryIterate g γ X n z)
      let cost (u : SGDState d × SGDState d) : ℝ := ‖u.1 - u.2‖ ^ p
      let F (u : (SGDState d × SGDState d) × ℝ) : SGDState d × SGDState d :=
        (sgdUpdate g γ (u.1.1, u.2), sgdUpdate g γ (u.1.2, u.2))
      have hcost : Measurable cost := (measurable_fst.sub measurable_snd).norm.pow_const p
      have hcost0 (u : SGDState d × SGDState d) : 0 ≤ cost u := Real.rpow_nonneg (norm_nonneg _) _
      have hF : Measurable F := ((hUpdate γ).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        ((hUpdate γ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have hC (n : ℕ) : Measurable (C n) := by
        have hf : Measurable (fun z : Omega × SGDState d => sgdIterate g γ X (fun _ => a) n z.1) := by
          have heq : (fun z : Omega × SGDState d => sgdIterate g γ X (fun _ => a) n z.1) =
              (fun z => sgdStationaryIterate g γ X n (z.1, a)) :=
            funext fun z => hLift γ a n z.1 z.2
          rw [heq]
          exact (hStatMeas γ n).comp (measurable_fst.prodMk measurable_const)
        exact hf.prodMk (hStatMeas γ n)
      have hCfresh (n : ℕ) : MeasurePreserving
          (fun z : Omega × SGDState d => (C n z, X n z.1)) Q ((Measure.map (C n) Q).prod Pi) := by
        obtain ⟨T, hT, hTeq⟩ := hPastRec γ n
        let B (u : Past n × SGDState d) := (T (u.1, a), T u)
        have hB : Measurable B := (hT.comp (measurable_fst.prodMk measurable_const)).prodMk hT
        have heq : (fun z : Omega × SGDState d => B (past n z.1, z.2)) = C n := by
          funext z
          change (T (past n z.1, a), T (past n z.1, z.2)) = _
          rw [hTeq, hTeq, ← hLift γ a n z.1 z.2]
        have hj := hFresh π n B hB
        change MeasurePreserving (fun z : Omega × SGDState d =>
          ((fun z : Omega × SGDState d => B (past n z.1, z.2)) z, X n z.1)) _ _ at hj
        rw [heq] at hj
        exact hj
      have hInitMeas : Measurable (fun y : SGDState d => ‖a - y‖ ^ p) :=
        (measurable_const.sub measurable_id).norm.pow_const p
      have hInit : Integrable (cost ∘ C 0) Q := by
        have hy : MemLp (fun y : SGDState d => y) (ENNReal.ofReal p) π.toMeasure := by
          apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
            (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp
          simpa only [ENNReal.toReal_ofReal hp0.le] using hmoment
        have ha : MemLp (fun y : SGDState d => a) (ENNReal.ofReal p) π.toMeasure := memLp_const a
        exact ((measurePreserving_snd (μ := P) (ν := π.toMeasure)).integrable_comp
          hInitMeas.aestronglyMeasurable).mpr (hpow (ha.sub hy))
      let I (n : ℕ) := ∫ z, (cost ∘ C n) z ∂Q
      have hI0 (n : ℕ) : 0 ≤ I n := integral_nonneg (fun z => hcost0 (C n z))
      have hRec (n : ℕ) (hn : Integrable (cost ∘ C n) Q) :
          Integrable (cost ∘ C (n + 1)) Q ∧ I (n + 1) ≤ ρ ^ p * I n := by
        let M := Measure.map (C n) Q
        let f := cost ∘ F
        have hf : Measurable f := hcost.comp hF
        have hpt (u : SGDState d × SGDState d) :
            Integrable (fun v => f (u, v)) Pi ∧ (∫ v, f (u, v) ∂Pi) ≤ ρ ^ p * cost u :=
          ⟨hpow (hstep u.1 u.2).1, (hstep u.1 u.2).2⟩
        have hbase : Integrable cost M :=
          (integrable_map_measure hcost.aestronglyMeasurable (hC n).aemeasurable).mpr hn
        have hdom : Integrable (fun u => ρ ^ p * cost u) M := hbase.const_mul _
        have hnorm (u : SGDState d × SGDState d) :
            (∫ v, ‖f (u, v)‖ ∂Pi) = ∫ v, f (u, v) ∂Pi := by
          congr 1
          funext v
          exact (Real.norm_eq_abs _).trans (abs_of_nonneg (hcost0 _))
        have hfi : Integrable f (M.prod Pi) := by
          apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
          refine ⟨Filter.Eventually.of_forall (fun u => (hpt u).1), ?_⟩
          apply hdom.mono' _ (Filter.Eventually.of_forall fun u => ?_)
          · exact hf.norm.aestronglyMeasurable.integral_prod_right'
          · rw [hnorm, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun v => hcost0 (F (u, v)))]
            exact (hpt u).2
        have hj := hCfresh n
        have hnext : Integrable (cost ∘ C (n + 1)) Q :=
          (hj.integrable_comp hf.aestronglyMeasurable).mpr hfi
        refine ⟨hnext, ?_⟩
        calc
          I (n + 1) = ∫ s, f s ∂M.prod Pi := by
            rw [← hj.map_eq, integral_map hj.measurable.aemeasurable hf.aestronglyMeasurable]
            rfl
          _ = ∫ u, (∫ v, f (u, v) ∂Pi) ∂M := integral_prod f hfi
          _ ≤ ∫ u, ρ ^ p * cost u ∂M := by
            apply integral_mono _ hdom (fun u => (hpt u).2)
            have hi := (integrable_prod_iff hf.aestronglyMeasurable).mp hfi
            exact hi.2.congr (Filter.Eventually.of_forall hnorm)
          _ = ρ ^ p * I n := by
            rw [integral_const_mul]
            congr 1
            exact integral_map (hC n).aemeasurable hcost.aestronglyMeasurable
      have hIter (n : ℕ) : Integrable (cost ∘ C n) Q ∧ I n ≤ (ρ ^ p) ^ n * I 0 := by
        induction n with
        | zero => exact ⟨hInit, by simp⟩
        | succ n ih =>
          obtain ⟨hIn, hle⟩ := hRec n ih.1
          refine ⟨hIn, hle.trans ?_⟩
          rw [pow_succ', mul_assoc]
          exact mul_le_mul_of_nonneg_left ih.2 (Real.rpow_nonneg hρ _)
      have hPi : I 0 = ∫ y, ‖a - y‖ ^ p ∂π.toMeasure := by
        have hs := measurePreserving_snd (μ := P) (ν := π.toMeasure)
        calc
          I 0 = ∫ y, ‖a - y‖ ^ p ∂Measure.map Prod.snd Q :=
            (integral_map hs.measurable.aemeasurable hInitMeas.aestronglyMeasurable).symm
          _ = _ := by rw [hs.map_eq]
      constructor
      · change I k ^ (1 / p) ≤ ρ ^ k * I 0 ^ (1 / p)
        apply (Real.rpow_le_rpow (hI0 k) (hIter k).2 (by positivity)).trans
        have hswap : (ρ ^ p) ^ k = (ρ ^ k) ^ p := by
          rw [← Real.rpow_natCast (ρ ^ p) k, ← Real.rpow_mul hρ,
            mul_comm p (k : ℝ), Real.rpow_natCast_mul hρ]
        have hk0 : 0 ≤ ρ ^ k := pow_nonneg hρ _
        rw [hswap, Real.mul_rpow (Real.rpow_nonneg hk0 _) (hI0 0)]
        have hkroot : ((ρ ^ k) ^ p) ^ (1 / p) = ρ ^ k := by
          simpa only [Real.one_rpow, mul_one] using hRoot hk0 (show (0 : ℝ) ≤ 1 by norm_num)
        rw [hkroot]
      · change ρ ^ k * I 0 ^ (1 / p) = _
        rw [hPi]
  refine ⟨hFirst, ?_⟩
  intro hp2
  have hZero := population_minimum_mean_zero_a1631088 Pi g thetaStar p L hp hL
    hLossMeas hLoss hMin hDiff hGradMeas hGradAtMin hGradLip
  let σ := sgdMomentNorm p Pi (sgdGradient g thetaStar)
  let K := (6 * p - 5) * L ^ (2 : ℕ)
  have hK : 0 < K := mul_pos (by linarith) (by positivity)
  let B := 3 * (p - 1) * σ ^ (2 : ℕ)
  have hB : 0 ≤ B := mul_nonneg (by linarith) (sq_nonneg σ)
  refine ⟨1 + B / mu, mu / K, by linarith [div_nonneg hB hmu.le],
    div_pos hmu hK, ?_⟩
  intro η hη hηsmall hηstep π hπ k
  obtain ⟨ρ, _, _, _, _, π', _, huniq, hmoment, _⟩ := hFirst η hη hηstep
  have hπeq := huniq π hπ
  subst π'
  have hErrMeas : Measurable (fun y : SGDState d => ‖y - thetaStar‖ ^ p) :=
    (measurable_id.sub measurable_const).norm.pow_const p
  have hy : MemLp (fun y : SGDState d => y) (ENNReal.ofReal p) π.toMeasure := by
    apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp0.le] using hmoment
  have hNu : Integrable (fun y : SGDState d => ‖y - thetaStar‖ ^ p) π.toMeasure :=
    hpow (hy.sub (memLp_const thetaStar))
  let D := (sgdMomentNorm p π.toMeasure (fun y => y - thetaStar)) ^ (2 : ℕ)
  have hD : 0 ≤ D := sq_nonneg _
  have hRio := (rio_sgd_moment_step_b186fbdd hd p hp2 Pi
    (fun z => sgdGradient g z.1 z.2) hGradMeas thetaStar hGradAtMin hZero L mu hL hmu
    hGradLip hStrong π.toMeasure hNu η hη).2
  change (sgdMomentNorm p (π.toMeasure.prod Pi) (fun z => sgdUpdate g η z - thetaStar)) ^
      (2 : ℕ) ≤ (1 - 2 * mu * η + (6 * p - 5) * η ^ (2 : ℕ) * L ^ (2 : ℕ)) * D +
        3 * (p - 1) * η ^ (2 : ℕ) * σ ^ (2 : ℕ) at hRio
  have hup : sgdMomentNorm p (π.toMeasure.prod Pi) (fun z => sgdUpdate g η z - thetaStar) =
      sgdMomentNorm p π.toMeasure (fun y => y - thetaStar) := by
    unfold sgdMomentNorm
    rw [← integral_map (hUpdate η).aemeasurable hErrMeas.aestronglyMeasurable]
    rw [show Measure.map (sgdUpdate g η) (π.toMeasure.prod Pi) = π.toMeasure from hπ]
  rw [hup] at hRio
  change D ≤ _ at hRio
  have hDrift : (2 * mu * η - K * η ^ 2) * D ≤ B * η ^ 2 := by
    dsimp only [K, B]
    linarith only [hRio]
  have hsmall : η * K ≤ mu := ((lt_div_iff₀ hK).mp hηsmall).le
  have hgap : mu * η ≤ 2 * mu * η - K * η ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsmall) hη.le]
  have hDle : D ≤ B * η / mu := by
    have hmul := (mul_le_mul_of_nonneg_right hgap hD).trans hDrift
    apply (le_div_iff₀ hmu).mpr
    apply le_of_mul_le_mul_left _ hη
    nlinarith only [hmul]
  have hStatMeas : Measurable (sgdStationaryIterate g η X k) := by
    induction k with
    | zero => exact measurable_snd
    | succ n ih =>
      exact (hUpdate η).comp (ih.prodMk ((hX n).comp measurable_fst))
  have hstatnorm : sgdMomentNorm p (P.prod π.toMeasure)
      (fun z => sgdStationaryIterate g η X k z - thetaStar) =
      sgdMomentNorm p π.toMeasure (fun y => y - thetaStar) := by
    unfold sgdMomentNorm
    rw [← integral_map hStatMeas.aemeasurable hErrMeas.aestronglyMeasurable,
      hStationary η π hπ k]
  rw [hstatnorm]
  change D ≤ (1 + B / mu) * η
  calc
    D ≤ B * η / mu := hDle
    _ = (B / mu) * η := by ring
    _ ≤ (1 + B / mu) * η := by linarith
  /- @proof-region region.root.2659296d160d end -/

end Statlib.Imported

-- Paper root revision d4b9ce53-456f-42d2-998b-ea61d5d180b4

