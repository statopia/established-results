import Lean
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Vocabulary
import ProverJobs.job_paper_01e83d9fb8b74bec8195365f08afe244.Base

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
theorem g2_split_path_independent_blocks_f9cd2c09 : ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n r : ℕ) (hn : 0 < n) (hr : 0 < r)
    (orig copy copyAlt : Fin n → Ω → g2Space r) (mask : Fin n → Ω → Bool)
    (G : Ω → g2Space r) (t sigma : ℝ)
    (hvars : ∀ i : Fin n, Measurable (orig i) ∧ Measurable (copy i) ∧ Measurable (copyAlt i))
    (hmask : ∀ i : Fin n, Measurable (mask i)) (hG : Measurable G)
    (hindep : g2JointlyIndependent P orig copy copyAlt mask G),
    let μ : Measure (g2Space r) := Measure.map G P
    let Q : Measure (Ω × g2Space r) := P.prod μ
    let XP : Fin n → Ω → g2Space r := fun i ω =>
      (1 + t) • (if mask i ω = true then orig i ω else 0)
    let X : Fin n → (Ω × g2Space r) → g2Space r := fun i => XP i ∘ Prod.fst
    let c : Fin n → (Ω × g2Space r) → g2Space r := fun i => copy i ∘ Prod.fst
    let cAlt : Fin n → (Ω × g2Space r) → g2Space r := fun i => copyAlt i ∘ Prod.fst
    let G0 : (Ω × g2Space r) → g2Space r := Prod.snd
    let G1 : (Ω × g2Space r) → g2Space r := G ∘ Prod.fst
    let GA : (Ω × g2Space r) → g2Space r := fun z => sigma • G0 z
    let Gfull : (Ω × g2Space r) → g2Space r := fun z => GA z + sigma • G1 z
    let V0 : (Ω × g2Space r) → g2Space r := fun z => (∑ i : Fin n, X i z) + GA z
    let Y : (Ω × g2Space r) → g2Space r := fun z => (∑ i : Fin n, X i z) + Gfull z
    let D : Ω → Fin n → g2Space r × g2Space r × g2Space r := fun ω i =>
      (XP i ω, copy i ω, copyAlt i ω)
    let copies : (Ω × g2Space r) → Fin n → g2Space r × g2Space r := fun z i =>
      (c i z, cAlt i z)
    iIndepFun (Sum.elim X (fun _ : Unit => GA)) Q ∧
    iIndepFun (Sum.elim X (fun _ : Unit => Gfull)) Q ∧
    IndepFun copies V0 Q ∧
    IndepFun copies Y Q ∧
    IndepFun G1 (fun z => (V0 z, fun i : Fin n => (c i z, cAlt i z, X i z))) Q ∧
    IndepFun D G P ∧
    IndepFun (D ∘ Prod.fst) Gfull Q := by
  /- @proof-region region.target-node.session.447eefdd0d0f4df4 begin -/
  intro Ω mΩ P hP n r hn hr orig copy copyAlt mask G t sigma hvars hmask hG hindep
  intro μ Q XP X c cAlt G0 G1 GA Gfull V0 Y D copies
  let E := g2Space r
  let I := Sum (Fin n) (Sum (Fin n) (Sum (Fin n) (Sum (Fin n) Unit)))
  let A : I → Type := Sum.elim (fun _ => E) (Sum.elim (fun _ => E)
    (Sum.elim (fun _ => E) (Sum.elim (fun _ => Bool) (fun _ => E))))
  letI mA (i : I) : MeasurableSpace (A i) := by
    rcases i with i | (i | (i | (i | i))) <;>
      first | exact inferInstanceAs (MeasurableSpace E) | exact inferInstanceAs (MeasurableSpace Bool)
  let F (i : I) : Ω → A i := by
    rcases i with i | (i | (i | (i | i)))
    · exact orig i
    · exact copy i
    · exact copyAlt i
    · exact mask i
    · exact G
  have hmF (i : I) : Measurable (F i) := by
    rcases i with i | (i | (i | (i | i)))
    · exact (hvars i).1
    · exact (hvars i).2.1
    · exact (hvars i).2.2
    · exact hmask i
    · exact hG
  have hiF : iIndepFun F P := by
    change iIndep (fun i => MeasurableSpace.comap (F i) (mA i)) P
    unfold g2JointlyIndependent at hindep
    convert hindep using 1
    funext i
    rcases i with i | (i | (i | (i | i))) <;> rfl
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hG.aemeasurable
  letI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (P.prod μ))
  have hQfst : Measure.map Prod.fst Q = P := by
    change Measure.map Prod.fst (P.prod μ) = P
    rw [Measure.map_fst_prod]
    simp
  let J := Sum I Unit
  let B (j : J) : Type := Sum.elim A (fun _ => E) j
  letI mB (j : J) : MeasurableSpace (B j) := by
    cases j with
    | inl i => exact mA i
    | inr u => exact inferInstanceAs (MeasurableSpace E)
  let H (j : J) : (Ω × E) → B j := by
    cases j with
    | inl i => exact F i ∘ Prod.fst
    | inr u => exact Prod.snd
  have hmH (j : J) : Measurable (H j) := by
    cases j with
    | inl i => exact (hmF i).comp measurable_fst
    | inr u => exact measurable_snd
  have hQsnd : Measure.map (Prod.snd : Ω × E → E) Q = μ := by
    change Measure.map Prod.snd (P.prod μ) = μ
    simp
  let ν (j : J) := Measure.map (H j) Q
  letI hnν (j : J) : IsProbabilityMeasure (ν j) :=
    Measure.isProbabilityMeasure_map (hmH j).aemeasurable
  have hνl (i : I) : ν (.inl i) = Measure.map (F i) P := by
    change Measure.map (F i ∘ Prod.fst) Q = _
    rw [← Measure.map_map (hmF i) measurable_fst, hQfst]
  have hνr (u : Unit) : ν (.inr u) = μ := hQsnd
  have hFmap : Measure.map (fun ω i => F i ω) P = Measure.pi (fun i => Measure.map (F i) P) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun i => (hmF i).aemeasurable)).mp hiF
  have hRmap : Measure.map (fun x : E => fun _ : Unit => x) μ =
      Measure.pi (fun u : Unit => ν (.inr u)) := by
    let e := MeasurableEquiv.piUnique (fun _ : Unit => E)
    have he : Measure.map e (Measure.pi (fun u : Unit => ν (.inr u))) = μ :=
      (measurePreserving_piUnique (fun u : Unit => ν (.inr u))).map_eq.trans (hνr default)
    have hm := congrArg (Measure.map (⇑e.symm)) he
    rw [Measure.map_map e.symm.measurable e.measurable] at hm
    have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
    simpa only [hid, Measure.map_id] using hm.symm
  have hiH : iIndepFun H Q := by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun j => (hmH j).aemeasurable)).mpr
    let e := MeasurableEquiv.sumPiEquivProdPi B
    have hR : Measurable (fun x : E => fun _ : Unit => x) :=
      measurable_pi_lambda _ (fun _ => measurable_id)
    have hL : Measurable (fun ω i => F i ω) := measurable_pi_lambda _ hmF
    have hprod := Measure.map_prod_map P μ hL hR
    rw [hFmap, hRmap, ← funext hνl] at hprod
    have he : Measure.map e.symm ((Measure.pi fun i => ν (.inl i)).prod
        (Measure.pi fun u => ν (.inr u))) = Measure.pi ν :=
      (measurePreserving_sumPiEquivProdPi_symm ν).map_eq
    rw [hprod, Measure.map_map e.symm.measurable (hL.prodMap hR)] at he
    have hf : (fun z j => H j z) = (⇑e.symm ∘ Prod.map (fun ω i => F i ω) (fun x _ => x)) := by
      funext z j
      cases j <;> rfl
    rw [hf]
    exact he
  have group {K : Type} [Fintype K] {L : K → Type} [∀ k, Fintype (L k)]
      (ι : (k : K) → L k → J) (hinj : Function.Injective (fun p : Sigma L => ι p.1 p.2)) :
      iIndepFun (fun (k : K) z (l : L k) => H (ι k l) z) Q := by
    let F' (p : Sigma L) := H (ι p.1 p.2)
    let T (p : Sigma L) := B (ι p.1 p.2)
    have hF' : iIndepFun F' Q := hiH.precomp hinj
    have hmF' (p : Sigma L) : Measurable (F' p) := hmH _
    have hmap : Measure.map (fun z p => F' p z) Q =
        Measure.pi (fun p : Sigma L => ν (ι p.1 p.2)) :=
      (iIndepFun_iff_map_fun_eq_pi_map (fun p => (hmF' p).aemeasurable)).mp hF'
    let e := MeasurableEquiv.piCurry (fun k l => B (ι k l))
    have he := Measure.infinitePi_map_piCurry (fun k l => ν (ι k l))
    simp only [Measure.infinitePi_eq_pi] at he
    change Measure.map e (Measure.pi (fun p : Sigma L => ν (ι p.1 p.2))) =
      Measure.pi (fun k => Measure.pi (fun l => ν (ι k l))) at he
    rw [← hmap, Measure.map_map e.measurable (measurable_pi_lambda _ hmF')] at he
    have hm (k : K) : Measurable (fun z (l : L k) => H (ι k l) z) :=
      measurable_pi_lambda _ (fun _ => hmH _)
    have hblock (k : K) : Measure.map (fun z (l : L k) => H (ι k l) z) Q =
        Measure.pi (fun l => ν (ι k l)) := by
      letI (k : K) : IsProbabilityMeasure (Measure.pi (fun l => ν (ι k l))) := inferInstance
      have hev := (measurePreserving_eval (fun k => Measure.pi (fun l => ν (ι k l))) k).map_eq
      rw [← he, Measure.map_map (measurable_pi_apply k)
        (e.measurable.comp (measurable_pi_lambda _ hmF'))] at hev
      exact hev
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun k => (hm k).aemeasurable)).mpr
    rw [funext hblock]
    exact he
  let jo (i : Fin n) : J := .inl (.inl i)
  let jc (i : Fin n) : J := .inl (.inr (.inl i))
  let ja (i : Fin n) : J := .inl (.inr (.inr (.inl i)))
  let jm (i : Fin n) : J := .inl (.inr (.inr (.inr (.inl i))))
  let jg : J := .inl (.inr (.inr (.inr (.inr ()))) )
  let js : J := .inr ()
  have masked {U : Type} [MeasurableSpace U] {f : U → E} {b : U → Bool}
      (hf : Measurable f) (hb : Measurable b) :
      Measurable (fun x => (1 + t) • (if b x = true then f x else 0)) := by
    have hs : MeasurableSet {x : U | b x = true} := (MeasurableSet.singleton true).preimage hb
    exact (Measurable.ite hs hf (measurable_const (a := (0 : E)))).const_smul (1 + t)
  let K := Sum (Fin n) Unit
  let ι (k : K) (b : Bool) : J :=
    match k, b with
    | .inl i, true => jo i
    | .inl i, false => jm i
    | .inr _, true => js
    | .inr _, false => jg
  have hι : Function.Injective (fun p : K × Bool => ι p.1 p.2) := by
    intro ⟨k,b⟩ ⟨k',b'⟩ h
    rcases k with i | ⟨⟩ <;> rcases k' with i' | ⟨⟩ <;> cases b <;> cases b' <;>
      simp_all [ι, jo, jm, js, jg, J, I] <;> first | cases h | exact congrArg Sum.inl h
  let S (k : K) (z : Ω × E) (b : Bool) := H (ι k b) z
  have hS : iIndepFun S Q := by
    apply group (L := fun _ => Bool) ι
    intro ⟨k,b⟩ ⟨k',b'⟩ h
    have hh : (k,b) = (k',b') := hι h
    cases hh
    rfl
  let ψ (full : Bool) (k : K) : ((b : Bool) → B (ι k b)) → E :=
    match k with
    | .inl i => fun w =>
      let a : E := w true
      let b : Bool := w false
      (1 + t) • (if b = true then a else 0)
    | .inr u => fun w =>
      let a : E := w true
      let b : E := w false
      if full then sigma • a + sigma • b else sigma • a
  have hmψ (full : Bool) (k : K) : Measurable (ψ full k) := by
    cases k with
    | inl i =>
      let a (w : (b : Bool) → B (ι (.inl i) b)) : E := w true
      let b (w : (b : Bool) → B (ι (.inl i) b)) : Bool := w false
      have ha : Measurable a := measurable_pi_apply true
      have hb : Measurable b := measurable_pi_apply false
      exact masked ha hb
    | inr u =>
      let a (w : (b : Bool) → B (ι (.inr u) b)) : E := w true
      let b (w : (b : Bool) → B (ι (.inr u) b)) : E := w false
      have ha : Measurable a := measurable_pi_apply true
      have hb : Measurable b := measurable_pi_apply false
      cases full
      · exact ha.const_smul sigma
      · exact (ha.const_smul sigma).add (hb.const_smul sigma)
  have hsumA : iIndepFun (Sum.elim X (fun _ : Unit => GA)) Q := by
    convert hS.comp (ψ false) (hmψ false) using 1
    funext k z
    cases k <;> rfl
  have hsumFull : iIndepFun (Sum.elim X (fun _ : Unit => Gfull)) Q := by
    convert hS.comp (ψ true) (hmψ true) using 1
    funext k z
    cases k <;> rfl
  classical
  let W (p : J → Bool) (b : Bool) := {j : J // p j = b}
  let T (p : J → Bool) (b : Bool) := (j : W p b) → B j.val
  let R (p : J → Bool) (b : Bool) (z : Ω × E) : T p b := fun j => H j.val z
  have pair (p : J → Bool) : IndepFun (R p true) (R p false) Q := by
    letI (b : Bool) : Fintype (W p b) := Fintype.ofFinite _
    have hh : iIndepFun (R p) Q := by
      apply group (L := W p) (fun _ j => j.val)
      rintro ⟨b, j, hj⟩ ⟨b', j', hj'⟩ he
      change j = j' at he
      subst j'
      have hb : b = b' := hj.symm.trans hj'
      cases hb
      rfl
    exact hh.indepFun (i := true) (j := false) (by decide)
  let bound {p : J → Bool} {b : Bool} (j : J) (hj : p j = b) (w : T p b) : B j :=
    w ⟨j, hj⟩
  have mbound {p : J → Bool} {b : Bool} (j : J) (hj : p j = b) :
      Measurable (bound j hj) := measurable_pi_apply (⟨j, hj⟩ : W p b)
  let getX {p : J → Bool} {b : Bool} (ho : ∀ i, p (jo i) = b) (hm : ∀ i, p (jm i) = b)
      (w : T p b) (i : Fin n) : E :=
    let a : E := bound (jo i) (ho i) w
    let m : Bool := bound (jm i) (hm i) w
    (1 + t) • (if m = true then a else 0)
  have mgetX {p : J → Bool} {b : Bool} (ho : ∀ i, p (jo i) = b) (hm : ∀ i, p (jm i) = b)
      (i : Fin n) : Measurable (fun w => getX ho hm w i) := by
    let a (w : T p b) : E := bound (jo i) (ho i) w
    let m (w : T p b) : Bool := bound (jm i) (hm i) w
    have ha : Measurable a := mbound (jo i) (ho i)
    have hb : Measurable m := mbound (jm i) (hm i)
    exact masked ha hb
  let getC {p : J → Bool} {b : Bool} (hc : ∀ i, p (jc i) = b) (ha : ∀ i, p (ja i) = b)
      (w : T p b) (i : Fin n) : E × E := (bound (jc i) (hc i) w, bound (ja i) (ha i) w)
  have mgetC {p : J → Bool} {b : Bool} (hc : ∀ i, p (jc i) = b) (ha : ∀ i, p (ja i) = b)
      (i : Fin n) : Measurable (fun w => getC hc ha w i) :=
    (mbound (jc i) (hc i)).prodMk (mbound (ja i) (ha i))
  let getA {p : J → Bool} {b : Bool} (hs : p js = b) (w : T p b) : E :=
    let a : E := bound js hs w
    sigma • a
  have mgetA {p : J → Bool} {b : Bool} (hs : p js = b) : Measurable (getA hs) := by
    let a (w : T p b) : E := bound js hs w
    have ha : Measurable a := mbound js hs
    exact ha.const_smul sigma
  let getG {p : J → Bool} {b : Bool} (hg : p jg = b) (w : T p b) : E := bound jg hg w
  have mgetG {p : J → Bool} {b : Bool} (hg : p jg = b) : Measurable (getG hg) := mbound jg hg
  let getV {p : J → Bool} {b : Bool} (ho : ∀ i, p (jo i) = b) (hm : ∀ i, p (jm i) = b)
      (hs : p js = b) (w : T p b) : E := (∑ i, getX ho hm w i) + getA hs w
  have mgetV {p : J → Bool} {b : Bool} (ho : ∀ i, p (jo i) = b) (hm : ∀ i, p (jm i) = b)
      (hs : p js = b) : Measurable (getV ho hm hs) :=
    (Finset.univ.measurable_sum (fun i _ => mgetX ho hm i)).add (mgetA hs)
  let getFull {p : J → Bool} {b : Bool} (hs : p js = b) (hg : p jg = b) (w : T p b) : E :=
    getA hs w + sigma • getG hg w
  have mgetFull {p : J → Bool} {b : Bool} (hs : p js = b) (hg : p jg = b) :
      Measurable (getFull hs hg) := (mgetA hs).add ((mgetG hg).const_smul sigma)
  let getD {p : J → Bool} {b : Bool} (ho : ∀ i, p (jo i) = b) (hm : ∀ i, p (jm i) = b)
      (hc : ∀ i, p (jc i) = b) (ha : ∀ i, p (ja i) = b) (w : T p b) (i : Fin n) : E × E × E :=
    (getX ho hm w i, getC hc ha w i)
  have mgetD {p : J → Bool} {b : Bool} (ho : ∀ i, p (jo i) = b) (hm : ∀ i, p (jm i) = b)
      (hc : ∀ i, p (jc i) = b) (ha : ∀ i, p (ja i) = b) : Measurable (getD ho hm hc ha) :=
    measurable_pi_lambda _ (fun i => (mgetX ho hm i).prodMk (mgetC hc ha i))
  let pC : J → Bool := fun j => match j with
    | .inl (.inr (.inl _)) | .inl (.inr (.inr (.inl _))) => true
    | _ => false
  have cc : ∀ i, pC (jc i) = true := fun _ => rfl
  have ca : ∀ i, pC (ja i) = true := fun _ => rfl
  have co : ∀ i, pC (jo i) = false := fun _ => rfl
  have cm : ∀ i, pC (jm i) = false := fun _ => rfl
  have cs : pC js = false := rfl
  have cg : pC jg = false := rfl
  have mc : Measurable (getC cc ca) := measurable_pi_lambda _ (mgetC cc ca)
  have hCV : IndepFun copies V0 Q := (pair pC).comp mc (mgetV co cm cs)
  have hCY : IndepFun copies Y Q := by
    have hY : Measurable (fun w : T pC false => (∑ i, getX co cm w i) + getFull cs cg w) :=
      (Finset.univ.measurable_sum (fun i _ => mgetX co cm i)).add (mgetFull cs cg)
    exact (pair pC).comp mc hY
  let pR : J → Bool := fun j => match j with
    | .inl (.inr (.inr (.inr (.inr _)))) => true
    | _ => false
  have rg : pR jg = true := rfl
  have rs : pR js = false := rfl
  have ro : ∀ i, pR (jo i) = false := fun _ => rfl
  have rm : ∀ i, pR (jm i) = false := fun _ => rfl
  have rc : ∀ i, pR (jc i) = false := fun _ => rfl
  have ra : ∀ i, pR (ja i) = false := fun _ => rfl
  have hReserve : IndepFun G1 (fun z => (V0 z, fun i : Fin n => (c i z, cAlt i z, X i z))) Q := by
    have hTuple : Measurable (fun (w : T pR false) (i : Fin n) =>
        ((getC rc ra w i).1, (getC rc ra w i).2, getX ro rm w i)) :=
      measurable_pi_lambda _ (fun i => (mgetC rc ra i).fst.prodMk
        ((mgetC rc ra i).snd.prodMk (mgetX ro rm i)))
    exact (pair pR).comp (mgetG rg) ((mgetV ro rm rs).prodMk hTuple)
  let pN : J → Bool := fun j => match j with
    | .inr _ | .inl (.inr (.inr (.inr (.inr _)))) => false
    | _ => true
  have ng : pN jg = false := rfl
  have ns : pN js = false := rfl
  have no : ∀ i, pN (jo i) = true := fun _ => rfl
  have nm : ∀ i, pN (jm i) = true := fun _ => rfl
  have nc : ∀ i, pN (jc i) = true := fun _ => rfl
  have na : ∀ i, pN (ja i) = true := fun _ => rfl
  have hDN : IndepFun (D ∘ Prod.fst) Gfull Q := (pair pN).comp (mgetD no nm nc na) (mgetFull ns ng)
  have hDG' : IndepFun (D ∘ Prod.fst) (G ∘ Prod.fst) Q :=
    (pair pN).comp (mgetD no nm nc na) (mgetG ng)
  have hDG : IndepFun D G P := by
    have hpre (s : Set Ω) (hs : MeasurableSet s) : Q (Prod.fst ⁻¹' s) = P s := by
      rw [← Measure.map_apply measurable_fst hs, hQfst]
    have hDmeas : Measurable D := by
      apply measurable_pi_lambda
      intro i
      have hXP : Measurable (XP i) := by
        have hs : MeasurableSet {ω : Ω | mask i ω = true} :=
          (MeasurableSet.singleton true).preimage (hmask i)
        exact (Measurable.ite hs (hvars i).1 (measurable_const (a := (0 : E)))).const_smul (1 + t)
      exact hXP.prodMk ((hvars i).2.1.prodMk (hvars i).2.2)
    apply (IndepFun_iff D G P).mpr
    intro a b ha hb
    rcases ha with ⟨a', ha', rfl⟩
    rcases hb with ⟨b', hb', rfl⟩
    have hh := (IndepFun_iff (D ∘ Prod.fst) (G ∘ Prod.fst) Q).mp hDG'
      ((D ∘ Prod.fst) ⁻¹' a') ((G ∘ Prod.fst) ⁻¹' b') ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
    change Q (Prod.fst ⁻¹' (D ⁻¹' a' ∩ G ⁻¹' b')) =
      Q (Prod.fst ⁻¹' (D ⁻¹' a')) * Q (Prod.fst ⁻¹' (G ⁻¹' b')) at hh
    have hma := ha'.preimage hDmeas
    have hmb := hb'.preimage hG
    rw [hpre _ (hma.inter hmb), hpre _ hma, hpre _ hmb] at hh
    exact hh
  exact ⟨hsumA, hsumFull, hCV, hCY, hReserve, hDG, hDN⟩
  /- @proof-region region.target-node.session.447eefdd0d0f4df4 end -/

end Statlib.Imported

