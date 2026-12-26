import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_1607016857_f9cd2c09_4b42c2bc
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.ProvedNodes.Node_3114759199_10c98f4d_015eb55e

namespace PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_01e83d9fb8b74bec8195365f08afe244.Statlib.Imported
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

set_option autoImplicit false in
theorem g2_calibrated_split_path_setup_9e709ab6 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n m r : ℕ) (U : Fin m → g2Space r) (delta t eps : ℝ)
    (orig copy copyAlt : Fin n → Ω → g2Space r)
    (mask : Fin n → Ω → Bool) (G : Ω → g2Space r)
    (hn : 0 < n) (hm : 0 < m) (hr : 0 < r) (hdelta : 0 ≤ delta)
    (ht : 0 < t) (ht1 : t < 1) (heps : 0 < eps) (heps4 : eps < 1 / 4)
    (hMeas : ∀ i : Fin n, Measurable (orig i) ∧ Measurable (copy i) ∧
      Measurable (copyAlt i) ∧ Measurable (mask i))
    (hG : Measurable G)
    (hIndep : g2JointlyIndependent P orig copy copyAlt mask G)
    (hCopy : ∀ i : Fin n, IdentDistrib (copy i) (orig i) P P ∧
      IdentDistrib (copyAlt i) (orig i) P P)
    (hL2 : ∀ i : Fin n, MemLp (orig i) 2 P)
    (hCenter : ∀ i : Fin n, (∫ ω, orig i ω ∂P) = 0)
    (hSecond : ∀ j k : Fin r,
      (∑ i : Fin n, ∫ ω, orig i ω j * orig i ω k ∂P) = if j = k then 1 else 0)
    (hBound : ∀ i : Fin n, ∀ᵐ ω ∂P, g2Envelope U (orig i ω) ≤ delta)
    (hMask : ∀ i : Fin n,
      P.real {ω | mask i ω = true} = (1 - t) / (1 + t) ^ (2 : ℕ))
    (hLaw : Measure.map (fun (ω : Ω) (j : Fin r) => G ω j) P =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r),
    let Q : Measure (Ω × g2Space r) := P.prod (Measure.map G P)
    let c (i : Fin n) (z : Ω × g2Space r) : g2Space r := copy i z.1
    let cAlt (i : Fin n) (z : Ω × g2Space r) : g2Space r := copyAlt i z.1
    let X (i : Fin n) (z : Ω × g2Space r) : g2Space r :=
      (1 + t) • (if mask i z.1 = true then orig i z.1 else 0)
    let G0 (z : Ω × g2Space r) : g2Space r := z.2
    let G1 (z : Ω × g2Space r) : g2Space r := G z.1
    let sigma : ℝ := Real.sqrt ((t + eps) / 2)
    let GA (z : Ω × g2Space r) : g2Space r := sigma • G0 z
    let Gfull (z : Ω × g2Space r) : g2Space r := GA z + sigma • G1 z
    let V0 (z : Ω × g2Space r) : g2Space r := (∑ i : Fin n, X i z) + GA z
    let Y (z : Ω × g2Space r) : g2Space r := (∑ i : Fin n, X i z) + Gfull z
    let shift (i : Fin n) (s : ℝ) (z : Ω × g2Space r) : g2Space r :=
      -X i z + (s * (1 + t)) • c i z
    IsProbabilityMeasure Q ∧
    (∀ i : Fin n, Measurable (X i) ∧ Measurable (c i) ∧ Measurable (cAlt i) ∧
      ∀ s : ℝ, Measurable (shift i s)) ∧
    Measurable G0 ∧ Measurable G1 ∧ Measurable GA ∧ Measurable Gfull ∧
    Measurable V0 ∧ Measurable Y ∧
    (∀ i : Fin n, MemLp (X i) 2 Q ∧ (∫ z, X i z ∂Q) = 0 ∧
      (∀ᵐ z ∂Q, g2Envelope U (X i z) ≤ 2 * delta)) ∧
    (∀ i : Fin n, MemLp (c i) 2 Q ∧ MemLp (cAlt i) 2 Q ∧
      (∀ᵐ z ∂Q, g2Envelope U (c i z) ≤ delta ∧ g2Envelope U (cAlt i z) ≤ delta)) ∧
    (∀ j k : Fin r,
      ((∑ i : Fin n, ∫ z, c i z j * c i z k ∂Q) = if j = k then 1 else 0) ∧
      ((∑ i : Fin n, ∫ z, cAlt i z j * cAlt i z k ∂Q) = if j = k then 1 else 0)) ∧
    (∀ (i : Fin n) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      ∀ᵐ z ∂Q, g2Envelope U (shift i s z) ≤ 4 * delta) ∧
    Measure.map (fun (z : Ω × g2Space r) (j : Fin r) => G1 z j) Q =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r ∧
    IsGaussian (Measure.map GA Q) ∧ (∫ z, GA z ∂Q) = 0 ∧
    IsGaussian (Measure.map Gfull Q) ∧ (∫ z, Gfull z ∂Q) = 0 ∧
    iIndepFun (Sum.elim X (fun (_ : Unit) => GA)) Q ∧
    iIndepFun (Sum.elim X (fun (_ : Unit) => Gfull)) Q ∧
    (∀ j k : Fin r,
      (covariance (fun z => V0 z j) (fun z => V0 z k) Q =
        if j = k then 1 - t + (t + eps) / 2 else 0) ∧
      (covariance (fun z => Y z j) (fun z => Y z k) Q =
        if j = k then 1 + eps else 0)) ∧
    IndepFun (fun z (i : Fin n) => (c i z, cAlt i z)) V0 Q ∧
    IndepFun (fun z (i : Fin n) => (c i z, cAlt i z)) Y Q ∧
    IndepFun G1 (fun z => (V0 z, fun (i : Fin n) => (c i z, cAlt i z, X i z))) Q ∧
    (∀ (i : Fin n) (s : ℝ),
      Measure.map (fun z => (Y z + shift i s z, c i z, cAlt i z)) Q =
        Measure.map (fun ω => (g2EvalPoint orig copy mask G t eps s i ω,
          copy i ω, copyAlt i ω)) P) ∧
    (∀ z : Ω × g2Space r, Y z = V0 z + sigma • G1 z) := by
  /- @proof-region region.target-node.session.04f59e77c0dfc24f begin -/
  intro Ω _ P _ n m r U delta t eps orig copy copyAlt mask G hn hm hr hdelta ht ht1
    heps heps4 hMeas hG hIndep hCopy hL2 hCenter hSecond hBound hMask hLaw
    Q c cAlt X G0 G1 sigma GA Gfull V0 Y shift
  letI : IsProbabilityMeasure (Measure.map G P) := by
    constructor
    rw [Measure.map_apply hG MeasurableSet.univ]
    simp
  letI hQ : IsProbabilityMeasure Q := by
    change IsProbabilityMeasure (P.prod (Measure.map G P))
    infer_instance
  have hfst : Measure.map (Prod.fst : Ω × g2Space r → Ω) Q = P := by
    dsimp [Q]
    rw [Measure.map_fst_prod]
    simp
  have hsnd : Measure.map (Prod.snd : Ω × g2Space r → g2Space r) Q = Measure.map G P := by
    dsimp [Q]
    rw [Measure.map_snd_prod]
    simp
  have hms (i : Fin n) : MeasurableSet {ω | mask i ω = true} :=
    (measurableSet_singleton true).preimage (hMeas i).2.2.2
  let XP (i : Fin n) (ω : Ω) : g2Space r :=
    (1 + t) • (if mask i ω = true then orig i ω else 0)
  have hmXP (i : Fin n) : Measurable (XP i) :=
    ((hMeas i).1.ite (hms i) measurable_const).const_smul (1 + t)
  have hmX (i : Fin n) : Measurable (X i) := (hmXP i).comp measurable_fst
  have hmc (i : Fin n) : Measurable (c i) := (hMeas i).2.1.comp measurable_fst
  have hmcAlt (i : Fin n) : Measurable (cAlt i) := (hMeas i).2.2.1.comp measurable_fst
  have hmshift (i : Fin n) (s : ℝ) : Measurable (shift i s) :=
    (hmX i).neg.add ((hmc i).const_smul (s * (1 + t)))
  have hmG0 : Measurable G0 := measurable_snd
  have hmG1 : Measurable G1 := hG.comp measurable_fst
  have hmGA : Measurable GA := hmG0.const_smul sigma
  have hmGF : Measurable Gfull := hmGA.add (hmG1.const_smul sigma)
  have hmSum : Measurable (fun z => ∑ i, X i z) :=
    Finset.measurable_sum Finset.univ (fun i _ => hmX i)
  have hmV : Measurable V0 := hmSum.add hmGA
  have hmY : Measurable Y := hmSum.add hmGF
  have hsplit (z : Ω × g2Space r) : Y z = V0 z + sigma • G1 z := by
    change (∑ i, X i z) + (GA z + sigma • G1 z) = _
    exact (add_assoc _ _ _).symm
  have hmCoord (j : Fin r) : Measurable (fun x : g2Space r => x j) :=
    (PiLp.continuous_apply 2 (fun _ : Fin r => ℝ) j).measurable
  have hmCoords : Measurable (fun (x : g2Space r) (j : Fin r) => x j) :=
    measurable_pi_lambda _ hmCoord
  have hmapFst {B : Type} [MeasurableSpace B] (f : Ω → B) (hf : Measurable f) :
      Measure.map (f ∘ Prod.fst) Q = Measure.map f P := by
    rw [← Measure.map_map hf measurable_fst, hfst]
  have hmapG1 : Measure.map G1 Q = Measure.map G P := hmapFst G hG
  have hLaw1 : Measure.map (fun (z : Ω × g2Space r) (j : Fin r) => G1 z j) Q =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r :=
    hmapFst _ (hmCoords.comp hG) |>.trans hLaw
  have hμLaw : Measure.map (fun (x : g2Space r) (j : Fin r) => x j) (Measure.map G P) =
      _root_.Statlib.StatFoundation.RandomVariable.Gaussian.standardPi r := by
    rw [Measure.map_map hmCoords hG]
    exact hLaw
  have hpairGG : Measure.map (fun z => (G0 z, G1 z)) Q = (Measure.map G P).prod (Measure.map G P) := by
    have hpair' : Measure.map (fun z : Ω × g2Space r => (G z.1, z.2)) Q =
        (Measure.map G P).prod (Measure.map G P) := by
      change Measure.map (Prod.map G id) (P.prod (Measure.map G P)) = _
      rw [← Measure.map_prod_map _ _ hG measurable_id, Measure.map_id]
    have hswap : Measure.map (Prod.swap : g2Space r × g2Space r → _) ((Measure.map G P).prod (Measure.map G P)) =
        (Measure.map G P).prod (Measure.map G P) := by
      exact Measure.prod_swap
    have hmSwap : Measurable (Prod.swap : g2Space r × g2Space r → _) :=
      measurable_snd.prodMk measurable_fst
    exact ((Measure.map_map hmSwap (hmG1.prodMk hmG0)).symm.trans
      ((congrArg (Measure.map Prod.swap) hpair').trans hswap))
  have hσ : 0 ≤ sigma := Real.sqrt_nonneg _
  have hσsq : sigma ^ 2 = (t + eps) / 2 := Real.sq_sqrt (by positivity)
  have hscale : Real.sqrt 2 * sigma = Real.sqrt (t + eps) := by
    dsimp [sigma]
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  have hmapA : Measure.map GA Q = Measure.map (fun x : g2Space r => sigma • x) (Measure.map G P) := by
    have hm : Measurable (fun x : g2Space r => sigma • x) := measurable_id.const_smul sigma
    exact (Measure.map_map hm measurable_snd).symm.trans (congrArg (Measure.map _) hsnd)
  have hmapFull : Measure.map Gfull Q =
      Measure.map (fun xy : g2Space r × g2Space r => sigma • xy.1 + sigma • xy.2)
        ((Measure.map G P).prod (Measure.map G P)) := by
    have hm : Measurable (fun xy : g2Space r × g2Space r => sigma • xy.1 + sigma • xy.2) :=
      (measurable_fst.const_smul sigma).add (measurable_snd.const_smul sigma)
    exact (Measure.map_map hm (hmG0.prodMk hmG1)).symm.trans (congrArg (Measure.map _) hpairGG)
  obtain ⟨hgA, hgFull, hgEq, hgLpA, hgLpF, hgIntA, hgIntF, hgMom⟩ :=
    g2_standard_gaussian_split_laws_10c98f4d r hr (Measure.map G P) hμLaw sigma hσ
  have hfullLaw : Measure.map Gfull Q = Measure.map (fun ω => Real.sqrt (t + eps) • G ω) P := by
    have hm : Measurable (fun x : g2Space r => Real.sqrt (t + eps) • x) :=
      measurable_id.const_smul (Real.sqrt (t + eps))
    rw [hmapFull, hgEq, hscale]
    exact Measure.map_map hm hG
  have hLpG {f : Ω × g2Space r → g2Space r} (hf : Measurable f)
      (h : MemLp (fun x : g2Space r => x) 2 (Measure.map f Q)) : MemLp f 2 Q :=
    (memLp_map_measure_iff measurable_id.aestronglyMeasurable hf.aemeasurable).1 h
  have hLpA : MemLp GA 2 Q := hLpG hmGA (hmapA.symm ▸ hgLpA)
  have hLpFull : MemLp Gfull 2 Q := hLpG hmGF (hmapFull.symm ▸ hgLpF)
  have hIntA : (∫ z, GA z ∂Q) = 0 := by
    calc
      _ = ∫ x : g2Space r, x ∂(Measure.map GA Q) :=
        (integral_map (f := id) hmGA.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := hmapA.symm ▸ hgIntA
  have hIntFull : (∫ z, Gfull z ∂Q) = 0 := by
    calc
      _ = ∫ x : g2Space r, x ∂(Measure.map Gfull Q) :=
        (integral_map (f := id) hmGF.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 0 := hmapFull.symm ▸ hgIntF
  have hmMom (j k : Fin r) : Measurable (fun x : g2Space r => x j * x k) :=
    (hmCoord j).mul (hmCoord k)
  have hMomA (j k : Fin r) : (∫ z, GA z j * GA z k ∂Q) = if j = k then (t + eps) / 2 else 0 := by
    calc
      _ = ∫ x : g2Space r, x j * x k ∂(Measure.map GA Q) :=
        (integral_map hmGA.aemeasurable (hmMom j k).aestronglyMeasurable).symm
      _ = _ := by rw [hmapA, (hgMom j k).1, hσsq]
  have hMomFull (j k : Fin r) : (∫ z, Gfull z j * Gfull z k ∂Q) = if j = k then t + eps else 0 := by
    calc
      _ = ∫ x : g2Space r, x j * x k ∂(Measure.map Gfull Q) :=
        (integral_map hmGF.aemeasurable (hmMom j k).aestronglyMeasurable).symm
      _ = _ := by
        rw [hmapFull, (hgMom j k).2, hσsq]
        split <;> ring
  have hIdFst {B : Type} [MeasurableSpace B] (f : Ω → B) (hf : Measurable f) :
      IdentDistrib (f ∘ Prod.fst) f Q P :=
    ⟨(hf.comp measurable_fst).aemeasurable, hf.aemeasurable, hmapFst f hf⟩
  have hIds (i : Fin n) : IdentDistrib (c i) (orig i) Q P :=
    (hIdFst (copy i) (hMeas i).2.1).trans (hCopy i).1
  have hIdsAlt (i : Fin n) : IdentDistrib (cAlt i) (orig i) Q P :=
    (hIdFst (copyAlt i) (hMeas i).2.2.1).trans (hCopy i).2
  have hCopyL2 (i : Fin n) : MemLp (c i) 2 Q ∧ MemLp (cAlt i) 2 Q :=
    ⟨(hIds i).symm.memLp_snd (hL2 i), (hIdsAlt i).symm.memLp_snd (hL2 i)⟩
  have hCopyMom (j k : Fin r) :
      ((∑ i : Fin n, ∫ z, c i z j * c i z k ∂Q) = if j = k then 1 else 0) ∧
      ((∑ i : Fin n, ∫ z, cAlt i z j * cAlt i z k ∂Q) = if j = k then 1 else 0) := by
    constructor
    · calc
        _ = ∑ i : Fin n, ∫ ω, orig i ω j * orig i ω k ∂P :=
          Finset.sum_congr rfl (fun i _ => ((hIds i).comp (hmMom j k)).integral_eq)
        _ = _ := hSecond j k
    · calc
        _ = ∑ i : Fin n, ∫ ω, orig i ω j * orig i ω k ∂P :=
          Finset.sum_congr rfl (fun i _ => ((hIdsAlt i).comp (hmMom j k)).integral_eq)
        _ = _ := hSecond j k
  let I := Sum (Fin n) (Sum (Fin n) (Sum (Fin n) (Sum (Fin n) Unit)))
  let A : I → Type := Sum.elim (fun _ => g2Space r)
    (Sum.elim (fun _ => g2Space r) (Sum.elim (fun _ => g2Space r)
      (Sum.elim (fun _ => Bool) (fun _ => g2Space r))))
  letI mA : (i : I) → MeasurableSpace (A i) := fun i => by
    rcases i with i | (i | (i | (i | i))) <;> dsimp [A] <;> infer_instance
  let F : (i : I) → Ω → A i := fun i => by
    rcases i with i | (i | (i | (i | i)))
    · exact orig i
    · exact copy i
    · exact copyAlt i
    · exact mask i
    · exact G
  have hmF (i : I) : Measurable (F i) := by
    rcases i with i | (i | (i | (i | i)))
    · exact (hMeas i).1
    · exact (hMeas i).2.1
    · exact (hMeas i).2.2.1
    · exact (hMeas i).2.2.2
    · exact hG
  have hiF : iIndepFun F P := by
    apply (iIndep_iff (fun i => MeasurableSpace.comap (F i) (mA i)) P).2
    intro s f hf
    apply (iIndep_iff _ P).1 (show g2JointlyIndependent P orig copy copyAlt mask G from hIndep) s
    intro i hi
    have h := hf i hi
    rcases i with i | (i | (i | (i | i))) <;> exact h
  have hiMask (i : Fin n) : IndepFun (orig i) (mask i) P := by
    exact hiF.indepFun (i := Sum.inl i) (j := Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) (by simp)
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hEnv (x : g2Space r) (b : ℝ) : g2Envelope U x ≤ b ↔ ∀ j, |g2Dot (U j) x| ≤ b := by
    unfold g2Envelope
    constructor
    · intro h j
      have hb : BddAbove (Set.range (fun j => |g2Dot (U j) x|)) := (Set.finite_range _).bddAbove
      exact (le_ciSup hb j).trans h
    · exact ciSup_le
  have hdotSM (a : ℝ) (u x : g2Space r) : g2Dot u (a • x) = a * g2Dot u x := by
    unfold g2Dot
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change u j * (a * x j) = a * (u j * x j)
    ring
  have hdotADD (u x y : g2Space r) : g2Dot u (x + y) = g2Dot u x + g2Dot u y := by
    unfold g2Dot
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change u j * (x j + y j) = u j * x j + u j * y j
    ring
  have hmEnv : Measurable (g2Envelope U) := by
    unfold g2Envelope
    apply Measurable.iSup
    intro j
    apply Measurable.abs
    exact Finset.measurable_sum Finset.univ (fun k _ => measurable_const.mul (hmCoord k))
  have hmBound : MeasurableSet {x : g2Space r | g2Envelope U x ≤ delta} := by
    exact hmEnv (show MeasurableSet (Set.Iic delta) from measurableSet_Iic)
  have hcb (i : Fin n) : ∀ᵐ z ∂Q, g2Envelope U (c i z) ≤ delta ∧ g2Envelope U (cAlt i z) ≤ delta :=
    ((hIds i).symm.ae_snd hmBound (hBound i)).and ((hIdsAlt i).symm.ae_snd hmBound (hBound i))
  have hγ : 0 ≤ 1 + t := by linarith
  have hXb (i : Fin n) : ∀ᵐ z ∂Q, g2Envelope U (X i z) ≤ 2 * delta := by
    filter_upwards [(hIdFst (orig i) (hMeas i).1).symm.ae_snd hmBound (hBound i)] with z hz
    apply (hEnv _ _).2
    intro j
    change |g2Dot (U j) ((1 + t) • (if mask i z.1 = true then orig i z.1 else 0))| ≤ _
    split_ifs
    · rw [hdotSM, abs_mul, abs_of_nonneg hγ]
      have hh := (hEnv _ _).1 hz j
      exact (mul_le_mul_of_nonneg_left hh hγ).trans (by nlinarith)
    · have hz0 : g2Dot (U j) (0 : g2Space r) = 0 := by simp [g2Dot]
      rw [smul_zero, hz0, abs_zero]
      positivity
  have hshiftB (i : Fin n) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᵐ z ∂Q, g2Envelope U (shift i s z) ≤ 4 * delta := by
    filter_upwards [hXb i, hcb i] with z hz hc
    apply (hEnv _ _).2
    intro j
    change |g2Dot (U j) (-X i z + (s * (1 + t)) • c i z)| ≤ _
    rw [hdotADD, ← neg_one_smul ℝ (X i z), hdotSM (-1), hdotSM (s * (1 + t))]
    have h1 := (hEnv _ _).1 hz j
    have h2 := (hEnv _ _).1 hc.1 j
    have hsγ : 0 ≤ s * (1 + t) := mul_nonneg hs.1 hγ
    have huγ : s * (1 + t) ≤ 2 :=
      (mul_le_mul_of_nonneg_right hs.2 hγ).trans (by linarith)
    calc
      _ ≤ |(-1 : ℝ) * g2Dot (U j) (X i z)| + |(s * (1 + t)) * g2Dot (U j) (c i z)| := abs_add_le _ _
      _ ≤ 2 * delta + 2 * delta := by
        simp only [neg_one_mul, abs_neg, abs_mul, abs_of_nonneg hsγ]
        exact add_le_add h1 ((mul_le_mul_of_nonneg_left h2 hsγ).trans (mul_le_mul_of_nonneg_right huγ hdelta))
      _ = 4 * delta := by ring
  have hXL2 (i : Fin n) : MemLp (X i) 2 Q := by
    have h : MemLp (XP i) 2 P := by
      have h' := (MemLp.indicator (hms i) (hL2 i)).const_smul (1 + t : ℝ)
      convert h' using 1
      funext ω
      simp only [XP, Pi.smul_apply, Set.indicator_apply, Set.mem_setOf_eq]
    exact (hIdFst (XP i) (hmXP i)).symm.memLp_snd h
  let b (v : Bool) : ℝ := if v = true then 1 else 0
  have hmb : Measurable b := (measurable_const : Measurable (fun _ : Bool => (1 : ℝ))).ite
    (measurableSet_singleton true) measurable_const
  have hbInt (i : Fin n) : (∫ ω, b (mask i ω) ∂P) = (1 - t) / (1 + t) ^ 2 := by
    calc
      _ = ∫ ω, ({ω | mask i ω = true} : Set Ω).indicator (fun _ => (1 : ℝ)) ω ∂P := by
        congr 1
        funext ω
        simp only [b, Set.indicator_apply, Set.mem_setOf_eq]
      _ = _ := by rw [integral_indicator_const 1 (hms i), smul_eq_mul, mul_one, hMask i]
  have hmaskMul (i : Fin n) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
      (f : g2Space r → W) (hf : Measurable f)
      (intProd : (∫ z : Bool × g2Space r, b z.1 • f z.2 ∂((Measure.map (mask i) P).prod (Measure.map (orig i) P))) =
        (∫ v, b v ∂(Measure.map (mask i) P)) • (∫ x, f x ∂(Measure.map (orig i) P))) :
      (∫ ω, b (mask i ω) • f (orig i ω) ∂P) =
        ((1 - t) / (1 + t) ^ 2) • (∫ ω, f (orig i ω) ∂P) := by
    have hmm := (hMeas i).2.2.2
    have hmo := (hMeas i).1
    have hprod := (indepFun_iff_map_prod_eq_prod_map_map hmm.aemeasurable hmo.aemeasurable).1 (hiMask i).symm
    have hm : Measurable (fun z : Bool × g2Space r => b z.1 • f z.2) :=
      (hmb.comp measurable_fst).smul (hf.comp measurable_snd)
    calc
      _ = ∫ z : Bool × g2Space r, b z.1 • f z.2 ∂(Measure.map (fun ω => (mask i ω, orig i ω)) P) :=
        (integral_map (hmm.prodMk hmo).aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by
        rw [hprod, intProd, integral_map hmm.aemeasurable hmb.aestronglyMeasurable,
          integral_map hmo.aemeasurable hf.aestronglyMeasurable, hbInt i]
  have hXC (i : Fin n) : (∫ z, X i z ∂Q) = 0 := by
    calc
      _ = ∫ ω, XP i ω ∂P := (hIdFst (XP i) (hmXP i)).integral_eq
      _ = ∫ ω, (1 + t) • (b (mask i ω) • orig i ω) ∂P := by
        congr 1
        funext ω
        by_cases h : mask i ω = true <;> simp [XP, b, h]
      _ = 0 := by
        have hh : (∫ ω, b (mask i ω) • orig i ω ∂P) = 0 := by
          calc
            _ = ((1 - t) / (1 + t) ^ 2) • (∫ ω, orig i ω ∂P) :=
              hmaskMul i id measurable_id (integral_prod_smul b id)
            _ = 0 := by rw [hCenter i, smul_zero]
        rw [integral_smul, hh, smul_zero]
  have hXM (i : Fin n) (j k : Fin r) :
      (∫ z, X i z j * X i z k ∂Q) = (1 - t) * ∫ ω, orig i ω j * orig i ω k ∂P := by
    calc
      _ = ∫ ω, XP i ω j * XP i ω k ∂P := ((hIdFst (XP i) (hmXP i)).comp (hmMom j k)).integral_eq
      _ = ∫ ω, (1 + t) ^ 2 * (b (mask i ω) • (orig i ω j * orig i ω k)) ∂P := by
        congr 1
        funext ω
        by_cases h : mask i ω = true
        · change ((1 + t) • (if mask i ω = true then orig i ω else 0)) j *
              ((1 + t) • (if mask i ω = true then orig i ω else 0)) k = _
          rw [if_pos h]
          change ((1 + t) * orig i ω j) * ((1 + t) * orig i ω k) = _
          simp [b, h]
          ring
        · simp [XP, b, h]
      _ = _ := by
        have hh : (∫ ω, b (mask i ω) • (orig i ω j * orig i ω k) ∂P) =
            ((1 - t) / (1 + t) ^ 2) * (∫ ω, orig i ω j * orig i ω k ∂P) :=
          hmaskMul i (fun x => x j * x k) (hmMom j k) (integral_prod_mul b (fun x : g2Space r => x j * x k))
        rw [integral_const_mul, hh, ← mul_assoc]
        congr 1
        field_simp
  have hgaussA : IsGaussian (Measure.map GA Q) := hmapA.symm ▸ hgA
  have hgaussFull : IsGaussian (Measure.map Gfull Q) := hmapFull.symm ▸ hgFull
  obtain ⟨hiA, hiFull, hiCV, hiCY, hiReserve, hiDG, hiDF⟩ :=
    g2_split_path_independent_blocks_f9cd2c09 P n r hn hr orig copy copyAlt mask G t sigma
      (fun i => ⟨(hMeas i).1, (hMeas i).2.1, (hMeas i).2.2.1⟩)
      (fun i => (hMeas i).2.2.2) hG hIndep
  have hEval (i : Fin n) (s : ℝ) :
      Measure.map (fun z => (Y z + shift i s z, c i z, cAlt i z)) Q =
        Measure.map (fun ω => (g2EvalPoint orig copy mask G t eps s i ω, copy i ω, copyAlt i ω)) P := by
    let D (ω : Ω) (k : Fin n) := (XP k ω, copy k ω, copyAlt k ω)
    let DP : Ω × g2Space r → _ := D ∘ Prod.fst
    let R (ω : Ω) := Real.sqrt (t + eps) • G ω
    have hmD : Measurable D := measurable_pi_lambda _ fun k =>
      (hmXP k).prodMk ((hMeas k).2.1.prodMk (hMeas k).2.2.1)
    have hmDP : Measurable DP := hmD.comp measurable_fst
    have hmR : Measurable R := hG.const_smul (Real.sqrt (t + eps))
    have hiDR : IndepFun D R P :=
      hiDG.comp measurable_id (measurable_id.const_smul (Real.sqrt (t + eps)))
    have hjoint : Measure.map (fun z => (DP z, Gfull z)) Q = Measure.map (fun ω => (D ω, R ω)) P := by
      calc
        _ = (Measure.map DP Q).prod (Measure.map Gfull Q) :=
          (indepFun_iff_map_prod_eq_prod_map_map hmDP.aemeasurable hmGF.aemeasurable).1 hiDF
        _ = (Measure.map D P).prod (Measure.map R P) := by
          rw [show Measure.map DP Q = Measure.map D P from hmapFst D hmD, hfullLaw]
        _ = _ := (indepFun_iff_map_prod_eq_prod_map_map hmD.aemeasurable hmR.aemeasurable).1 hiDR |>.symm
    let T (w : (Fin n → g2Space r × g2Space r × g2Space r) × g2Space r) :=
      ((∑ k, (w.1 k).1) + w.2 + (-(w.1 i).1 + (s * (1 + t)) • (w.1 i).2.1),
        (w.1 i).2.1, (w.1 i).2.2)
    have hmtuple (k : Fin n) : Measurable
        (fun w : (Fin n → g2Space r × g2Space r × g2Space r) × g2Space r => w.1 k) :=
      (measurable_pi_apply k).comp measurable_fst
    have hmT : Measurable T := by
      have hsum := Finset.measurable_sum Finset.univ (fun k _ => (hmtuple k).fst)
      have hi := hmtuple i
      have hshift' := hi.fst.neg.add (hi.snd.fst.const_smul (s * (1 + t)))
      have hpath := (hsum.add measurable_snd).add hshift'
      exact hpath.prodMk (hi.snd.fst.prodMk hi.snd.snd)
    calc
      _ = Measure.map T (Measure.map (fun z => (DP z, Gfull z)) Q) :=
        (Measure.map_map hmT (hmDP.prodMk hmGF)).symm
      _ = Measure.map T (Measure.map (fun ω => (D ω, R ω)) P) := congrArg (Measure.map T) hjoint
      _ = _ := by
        rw [Measure.map_map hmT (hmD.prodMk hmR)]
        congr 1
        funext ω
        change ((∑ k, XP k ω) + R ω + (-XP i ω + (s * (1 + t)) • copy i ω), copy i ω, copyAlt i ω) = _
        simp only [g2EvalPoint, g2Path, ← Finset.smul_sum, sub_eq_add_neg, add_assoc, XP, R]
  refine ⟨hQ, fun i => ⟨hmX i, hmc i, hmcAlt i, hmshift i⟩,
    hmG0, hmG1, hmGA, hmGF, hmV, hmY, fun i => ⟨hXL2 i, hXC i, hXb i⟩,
    fun i => ⟨(hCopyL2 i).1, (hCopyL2 i).2, hcb i⟩, hCopyMom, hshiftB, hLaw1,
    hgaussA, hIntA, hgaussFull, hIntFull, hiA, hiFull, ?_, hiCV, hiCY, hiReserve, hEval, hsplit⟩
  have hCov {B : Ω × g2Space r → g2Space r}
      (hB : MemLp B 2 Q) (hBc : (∫ z, B z ∂Q) = 0)
      (hi : iIndepFun (Sum.elim X (fun (_ : Unit) => B)) Q) (j k : Fin r) :
      covariance (fun z => ((∑ i, X i z) + B z) j) (fun z => ((∑ i, X i z) + B z) k) Q =
        (if j = k then 1 - t else 0) + ∫ z, B z j * B z k ∂Q := by
    let H : Fin n ⊕ Unit → Ω × g2Space r → g2Space r := Sum.elim X (fun _ => B)
    let L (d : Fin r) : g2Space r →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin r => ℝ) d
    have hHL (a : Fin n ⊕ Unit) : MemLp (H a) 2 Q := by
      rcases a with a | a
      · exact hXL2 a
      · exact hB
    have hHC (a : Fin n ⊕ Unit) : (∫ z, H a z ∂Q) = 0 := by
      rcases a with a | a
      · exact hXC a
      · exact hBc
    let f (d : Fin r) (a : Fin n ⊕ Unit) (z : Ω × g2Space r) := L d (H a z)
    have hL (d : Fin r) (a : Fin n ⊕ Unit) : MemLp (f d a) 2 Q :=
      (L d).lipschitz.comp_memLp (map_zero (L d)) (hHL a)
    have hC (d : Fin r) (a : Fin n ⊕ Unit) : (∫ z, f d a z ∂Q) = 0 := by
      calc
        _ = L d (∫ z, H a z ∂Q) := (L d).integral_comp_comm ((hHL a).integrable (by norm_num))
        _ = 0 := by rw [hHC a, map_zero]
    have hRow (a : Fin n ⊕ Unit) :
        (∑ b, covariance (f j a) (f k b) Q) = ∫ z, (H a z) j * (H a z) k ∂Q := by
      classical
      calc
        _ = covariance (f j a) (f k a) Q := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            have hInd : IndepFun (H a) (H b) Q := hi.indepFun hba.symm
            exact (hInd.comp (hmCoord j) (hmCoord k)).covariance_eq_zero (hL j a) (hL k b)
          · simp
        _ = _ := by
          rw [covariance_eq_sub (hL j a) (hL k a), hC j a, zero_mul, sub_zero]
          rfl
    have hsum (d : Fin r) (z : Ω × g2Space r) :
        ((∑ i, X i z) + B z) d = ∑ a, f d a z := by
      rw [Fintype.sum_sum_type]
      change L d ((∑ i, X i z) + B z) = (∑ i, L d (X i z)) + ∑ u : Unit, L d (B z)
      rw [map_add, map_sum]
      simp
    have hSumL : MemLp (fun z => ∑ a, f k a z) 2 Q := by
      exact?
    simp only [hsum]
    rw [covariance_fun_sum_left (hL j) hSumL]
    calc
      _ = ∑ a, ∫ z, (H a z) j * (H a z) k ∂Q := by
        apply Finset.sum_congr rfl
        intro a _
        rw [covariance_fun_sum_right (hL k) (hL j a), hRow]
      _ = (∑ i : Fin n, (1 - t) * ∫ ω, orig i ω j * orig i ω k ∂P) +
          ∫ z, B z j * B z k ∂Q := by
        rw [Fintype.sum_sum_type]
        congr 1
        · exact Finset.sum_congr rfl (fun a _ => hXM a j k)
        · change (∑ a : Unit, ∫ z, B z j * B z k ∂Q) = _
          simp
      _ = _ := by
        rw [← Finset.mul_sum, hSecond j k]
        split <;> simp
  intro j k
  constructor
  · change covariance (fun z => ((∑ i, X i z) + GA z) j) (fun z => ((∑ i, X i z) + GA z) k) Q = _
    rw [hCov hLpA hIntA hiA j k, hMomA j k]
    split <;> simp
  · change covariance (fun z => ((∑ i, X i z) + Gfull z) j) (fun z => ((∑ i, X i z) + Gfull z) k) Q = _
    rw [hCov hLpFull hIntFull hiFull j k, hMomFull j k]
    split <;> ring
  /- @proof-region region.target-node.session.04f59e77c0dfc24f end -/

end Statlib.Imported

