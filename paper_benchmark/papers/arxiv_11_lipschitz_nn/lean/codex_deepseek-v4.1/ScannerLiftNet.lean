import ScannerLiftBounds
import FactorChain

set_option maxHeartbeats 16000000
open scoped Matrix Matrix.Norms.L2Operator
open BigOperators

namespace LipschitzNN

namespace Scan

/-! ## Lifting a scalar scanner block while carrying inactive coordinates -/

noncomputable def liftSig (P : Type) [Fintype P] [DecidableEq P]
    {S : Type} [Fintype S] [DecidableEq S] (B : SigBlock S) :
    SigBlock (P ⊕ S) := by
  classical
  letI : Fintype B.μ := B.iμ
  exact {
    μ := P ⊕ B.μ
    iμ := inferInstance
    block := {
      hidden := IActNet.sumMap (P := P) B.block.hidden
      out := ILayer.sumMap (P := P) B.block.out
    }
  }

lemma liftPrevFamily_univ (P α : Type) [Fintype P] [DecidableEq P]
    [Fintype α] [DecidableEq α] :
    liftPrevFamily P (Finset.univ : Finset (Finset α)) =
      (Finset.univ : Finset (Finset (P ⊕ α))) := by
  classical
  ext S
  simp [liftPrevFamily]

lemma liftSig_outAllAdmissible {P S : Type} [Fintype P] [DecidableEq P]
    [Fintype S] [DecidableEq S] (B : SigBlock S) (hB : B.outAllAdmissible) :
    (liftSig P B).outAllAdmissible := by
  classical
  letI : Fintype B.μ := B.iμ
  unfold SigBlock.outAllAdmissible
  change iAdmissibleSets (ILayer.sumMap (P := P) B.block.out) = Finset.univ
  rw [iAdmissibleSets_sumMap]
  have hB' : iAdmissibleSets B.block.out = Finset.univ := by
    simpa [SigBlock.outAllAdmissible] using hB
  rw [hB', liftPrevFamily_univ]

lemma liftSig_id (P S : Type) [Fintype P] [DecidableEq P]
    [Fintype S] [DecidableEq S] :
    liftSig P (idSig S) = idSig (P ⊕ S) := by
  classical
  have hid : IActNet.sumMap (P := P) (IActNet.id S inferInstance) =
      IActNet.id (P ⊕ S) inferInstance := rfl
  unfold liftSig idSig identityActBlock
  dsimp only
  rw [hid, ILayer.sumMap_id]

lemma liftSig_chain (P S : Type) [Fintype P] [DecidableEq P]
    [Fintype S] [DecidableEq S] (A B : SigBlock S) :
    (liftSig P A).chain (liftSig P B) = liftSig P (A.chain B) := by
  classical
  rcases A with ⟨μA, iμA, BA⟩
  rcases B with ⟨μB, iμB, BB⟩
  letI : Fintype μA := iμA
  letI : Fintype μB := iμB
  unfold liftSig SigBlock.chain chainBlock
  dsimp only
  simp only [IActNet.sumMap_comp, IActNet.sumMap_prefixLayer]

lemma liftSig_chainList (P S : Type) [Fintype P] [DecidableEq P]
    [Fintype S] [DecidableEq S] (A : SigBlock S) (Bs : List (SigBlock S)) :
    liftSig P (chainList A Bs) =
      chainList (liftSig P A) (Bs.map (liftSig P)) := by
  classical
  induction Bs generalizing A with
  | nil => simp [chainList]
  | cons B Cs ih =>
      simp only [chainList, List.map_cons, liftSig_chain]
      exact ih (A.chain B)

lemma liftSig_fullScan {m : ℕ} (P : Type) [Fintype P] [DecidableEq P]
    (lev : Fin (m + 1) → ℕ) (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    liftSig P (fullScan lev e A) =
      chainList (liftSig P (idSig (CrossIdx m)))
        ((geomSteps lev ++ coeffSteps lev e A).map (liftSig P)) := by
  classical
  rw [fullScan, liftSig_chainList]

/-! ## Bounded lifted blocks and chain certificates -/

structure BoundedSig {S : Type} [Fintype S] (B : SigBlock S) where
  bound : ℝ
  one_le_bound : 1 ≤ bound
  hidden_fine : letI : Fintype B.μ := B.iμ
    IActNet.IFineBoundOne B.block.hidden
      (Finset.univ : Finset (Finset S)) bound
  out_bound : letI : Fintype B.μ := B.iμ
    IBoundOn B.block.out
      (IActNet.tailFamily B.block.hidden
        (Finset.univ : Finset (Finset S))) 1
  out_all : B.outAllAdmissible

lemma iboundOn_one_of_iLayerFactor_le {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (h : iLayerFactor L prev hprev ≤ 1) :
    IBoundOn L prev 1 := by
  intro S T hS hT
  exact (iSubmatrixNorm_le_iLayerFactor L S T hS prev hprev hT).trans h

lemma iboundOn_one_of_normFactor_le {α β : Type} [Fintype α] [Fintype β]
    (L : ILayer α β) (prev : Finset (Finset α)) (hprev : prev.Nonempty)
    (h : ILayer.normFactor L ≤ 1) :
    IBoundOn L prev 1 := by
  refine iboundOn_one_of_iLayerFactor_le L prev hprev ?_
  exact (ILayer.iLayerFactor_le_normFactor L prev hprev).trans h

lemma perm_iBoundOn_one {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    IBoundOn (ILayer.perm e) prev 1 :=
  iboundOn_one_of_iLayerFactor_le _ prev hprev (iLayerFactor_perm_le_one e prev hprev)

lemma iAdmissibleSets_perm_eq_univ {S A : Type} [Fintype S] [Fintype A]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) :
    iAdmissibleSets (ILayer.perm e) = Finset.univ :=
  noOppositeRows_iAdmissibleSets _ (noOppositeRows_perm e)

lemma comp_perm_right_W_apply {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq A] (e : S ≃ A) (L : ILayer A μ) (i : μ) (s : S) :
    (ILayer.comp L (ILayer.perm e)).W i s = L.W i (e s) := by
  classical
  simp only [ILayer.comp, ILayer.perm, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (e s)]
  · simp
  · intro a _ ha
    have hne : a ≠ e s := ha
    simp [hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

lemma comp_perm_right_b_apply {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq A] (e : S ≃ A) (L : ILayer A μ) (i : μ) :
    (ILayer.comp L (ILayer.perm e)).b i = L.b i := by
  simp [ILayer.comp, ILayer.perm, Matrix.mulVec, dotProduct]

lemma IAdmissible_comp_perm_iff {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (L : ILayer A μ) (T : Finset μ) :
    IAdmissible (ILayer.comp L (ILayer.perm e)) T ↔ IAdmissible L T := by
  classical
  constructor
  · intro h i hi j hj hij hneg
    apply h i hi j hj hij
    constructor
    · funext s
      simp only [Pi.neg_apply, comp_perm_right_W_apply]
      exact congrFun hneg.1 (e s)
    · simpa [comp_perm_right_b_apply] using hneg.2
  · intro h i hi j hj hij hneg
    apply h i hi j hj hij
    constructor
    · funext a
      have hrow := congrFun hneg.1 (e.symm a)
      simp only [Pi.neg_apply, comp_perm_right_W_apply, Equiv.apply_symm_apply] at hrow
      simpa using hrow
    · simpa [comp_perm_right_b_apply] using hneg.2

lemma iAdmissibleSets_comp_perm {S A μ : Type} [Fintype S] [Fintype A] [Fintype μ]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A) (L : ILayer A μ) :
    iAdmissibleSets (ILayer.comp L (ILayer.perm e)) = iAdmissibleSets L := by
  classical
  ext T
  rw [mem_iAdmissibleSets, mem_iAdmissibleSets]
  exact IAdmissible_comp_perm_iff e L T

lemma tailFamily_prefixLayer_perm {S A β : Type} [Fintype S] [Fintype A] [Fintype β]
    [DecidableEq S] [DecidableEq A] (e : S ≃ A)
    {iA : Fintype A} {iβ : Fintype β} (net : IActNet A iA β iβ)
    (prev : Finset (Finset S)) :
    IActNet.tailFamily (prefixLayer inferInstance iA iβ (ILayer.perm e) net) prev =
      IActNet.tailFamily net (Finset.univ : Finset (Finset A)) := by
  classical
  cases net with
  | id _ _ =>
      simpa [prefixLayer, IActNet.tailFamily] using
        (@iAdmissibleSets_perm_eq_univ S A inferInstance iA inferInstance inferInstance e)
  | relu _ _ _ L2 _ =>
      simp only [prefixLayer, IActNet.tailFamily]
      rw [iAdmissibleSets_comp_perm e L2]

lemma IActNet.IFineBoundOne.embedBlock {S A μ : Type}
    [Fintype S] [Fintype A] [Fintype μ] [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) {g : ℝ}
    (hB : IActNet.IFineBoundOne B.hidden
      (Finset.univ : Finset (Finset A)) g) :
    IActNet.IFineBoundOne (embedBlock e B).hidden prev g := by
  classical
  change IActNet.IFineBoundOne
    (prefixLayer inferInstance inferInstance inferInstance (ILayer.perm e) B.hidden) prev g
  have h := IActNet.IFineBoundOne.prefixLayer (ILayer.perm e) B.hidden
    (iα := inferInstance) (iβ := inferInstance) (iγ := inferInstance)
    hprev (by norm_num) (perm_iBoundOn_one e prev hprev)
    (iAdmissibleSets_perm_eq_univ e) hB
  simpa using h

lemma embedBlock_out_iboundOn_one {S A μ : Type}
    [Fintype S] [Fintype A] [Fintype μ] [DecidableEq S] [DecidableEq A]
    (e : S ≃ A) (B : IActBlock A μ A)
    (hBout : iAdmissibleSets B.out = Finset.univ)
    (hBfac : iLayerFactor B.out
      (IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A)))
      (IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩) ≤ 1)
    (prev : Finset (Finset S)) (_hprev : prev.Nonempty) :
    IBoundOn (embedBlock e B).out
      (IActNet.tailFamily (embedBlock e B).hidden prev) 1 := by
  classical
  let target : Finset (Finset μ) :=
    IActNet.tailFamily B.hidden (Finset.univ : Finset (Finset A))
  have htarget : target.Nonempty :=
    IActNet.tailFamily_nonempty B.hidden _ ⟨∅, Finset.mem_univ _⟩
  have htail : IActNet.tailFamily (embedBlock e B).hidden prev = target := by
    unfold embedBlock
    change IActNet.tailFamily
      (prefixLayer inferInstance inferInstance inferInstance (ILayer.perm e) B.hidden) prev = target
    exact tailFamily_prefixLayer_perm e B.hidden prev
  rw [htail]
  have hcompfac : iLayerFactor (ILayer.comp (ILayer.perm e.symm) B.out) target htarget ≤ 1 := by
    have hcomp := iLayerFactor_comp_le (ILayer.perm e.symm) B.out target htarget hBout
    have hperm := iLayerFactor_perm_le_one e.symm
      (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩
    have hb0 := iLayerFactor_nonneg B.out target htarget
    calc
      iLayerFactor (ILayer.comp (ILayer.perm e.symm) B.out) target htarget
          ≤ iLayerFactor (ILayer.perm e.symm)
              (Finset.univ : Finset (Finset A)) ⟨∅, Finset.mem_univ _⟩ *
            iLayerFactor B.out target htarget := hcomp
      _ ≤ 1 * 1 := mul_le_mul hperm hBfac hb0 (by norm_num)
      _ = 1 := one_mul 1
  exact iboundOn_one_of_iLayerFactor_le _ target htarget hcompfac

lemma IFineBoundOne.sumMap_univ {P α β : Type} [Fintype P] [DecidableEq P]
    {iα : Fintype α} {iβ : Fintype β} {net : IActNet α iα β iβ}
    {g : ℝ} (h : @IActNet.IFineBoundOne α iα β iβ net
      (Finset.univ : Finset (Finset α)) g) :
    letI : Fintype α := iα
    letI : Fintype β := iβ
    IActNet.IFineBoundOne (IActNet.sumMap (P := P) net)
      (Finset.univ : Finset (Finset (P ⊕ α))) g := by
  classical
  have h' := IActNet.IFineBoundOne.sumMap (P := P) h
  simpa [liftPrevFamily_univ] using h'

noncomputable def liftBoundedSig {P S : Type} [Fintype P] [DecidableEq P]
    [Fintype S] [DecidableEq S] (B : SigBlock S)
    (hBout : B.outAllAdmissible) {g : ℝ} (hg : 1 ≤ g)
    (hFine : letI : Fintype B.μ := B.iμ
      IActNet.IFineBoundOne B.block.hidden
        (Finset.univ : Finset (Finset S)) g)
    (hOut : letI : Fintype B.μ := B.iμ
      IBoundOn B.block.out
        (IActNet.tailFamily B.block.hidden (Finset.univ : Finset (Finset S))) 1) :
    BoundedSig (liftSig P B) := by
  classical
  letI : Fintype B.μ := B.iμ
  refine {
    bound := g
    one_le_bound := hg
    hidden_fine := ?_
    out_bound := ?_
    out_all := liftSig_outAllAdmissible (P := P) B hBout
  }
  · change IActNet.IFineBoundOne
      (IActNet.sumMap (P := P) B.block.hidden)
      (Finset.univ : Finset (Finset (P ⊕ S))) g
    exact IFineBoundOne.sumMap_univ (P := P) hFine
  · have hOutLift := IBoundOn.sumMap (P := P) B.block.out
      _ (by norm_num) hOut
    have htail := IActNet.tailFamily_sumMap (P := P) (iα := inferInstance)
      (iβ := B.iμ) B.block.hidden (Finset.univ : Finset (Finset S))
    have htail' : IActNet.tailFamily
        (IActNet.sumMap (P := P) B.block.hidden)
        (Finset.univ : Finset (Finset (P ⊕ S))) =
        liftPrevFamily P
          (IActNet.tailFamily B.block.hidden
            (Finset.univ : Finset (Finset S))) := by
      rw [← liftPrevFamily_univ P S]
      exact htail
    change IBoundOn (ILayer.sumMap (P := P) B.block.out)
      (IActNet.tailFamily (IActNet.sumMap (P := P) B.block.hidden)
        (Finset.univ : Finset (Finset (P ⊕ S)))) 1
    rw [htail']
    exact hOutLift

lemma BoundedSig.splitFactor_le {S : Type} [Fintype S] [DecidableEq S]
    {B : SigBlock S} (C : BoundedSig B) :
    B.splitFactor (Finset.univ : Finset (Finset S)) ⟨∅, Finset.mem_univ _⟩ ≤ C.bound := by
  classical
  letI : Fintype B.μ := B.iμ
  let prev : Finset (Finset S) := Finset.univ
  let hprev : prev.Nonempty := ⟨∅, Finset.mem_univ _⟩
  have hfine : IActNet.IFineBound B.block.hidden prev C.bound := by
    simpa [prev] using IActNet.IFineBoundOne.toIFineBound C.hidden_fine
  have hhidden : IActNet.iHiddenProd B.block.hidden prev hprev ≤ C.bound :=
    IActNet.iHiddenProd_le_fineBound B.block.hidden prev hprev hfine
  have hout : iLayerFactor B.block.out
      (IActNet.tailFamily B.block.hidden prev)
      (IActNet.tailFamily_nonempty B.block.hidden prev hprev) ≤ 1 :=
    iLayerFactor_le_of_boundOn (IActNet.tailFamily_nonempty B.block.hidden prev hprev)
      subset_rfl C.out_bound
  have hout0 : 0 ≤ iLayerFactor B.block.out
      (IActNet.tailFamily B.block.hidden prev)
      (IActNet.tailFamily_nonempty B.block.hidden prev hprev) :=
    iLayerFactor_nonneg _ _ _
  change IActNet.iHiddenProd B.block.hidden prev hprev *
      iLayerFactor B.block.out
        (IActNet.tailFamily B.block.hidden prev)
        (IActNet.tailFamily_nonempty B.block.hidden prev hprev) ≤ C.bound
  calc
    _ ≤ C.bound * 1 := mul_le_mul hhidden hout hout0 (by linarith [C.one_le_bound])
    _ = C.bound := mul_one _

lemma BoundedSig.splitFactor_le_any {S : Type} [Fintype S] [DecidableEq S]
    {B : SigBlock S} (C : BoundedSig B)
    (prev : Finset (Finset S)) (hprev : prev.Nonempty) :
    B.splitFactor prev hprev ≤ C.bound := by
  classical
  letI : Fintype B.μ := B.iμ
  have hfine : IActNet.IFineBoundOne B.block.hidden prev C.bound :=
    IActNet.IFineBoundOne.mono_prev (Finset.subset_univ prev) C.hidden_fine
  have hhidden : IActNet.iHiddenProd B.block.hidden prev hprev ≤ C.bound :=
    IActNet.iHiddenProd_le_fineBound B.block.hidden prev hprev
      (IActNet.IFineBoundOne.toIFineBound hfine)
  have hsub : IActNet.tailFamily B.block.hidden prev ⊆
      IActNet.tailFamily B.block.hidden (Finset.univ : Finset (Finset S)) :=
    tailFamily_mono B.block.hidden (Finset.subset_univ prev)
  have hout := iLayerFactor_le_of_boundOn
    (IActNet.tailFamily_nonempty B.block.hidden prev hprev) subset_rfl
    (IBoundOn.mono B.block.out hsub C.out_bound)
  have hout0 := iLayerFactor_nonneg B.block.out
    (IActNet.tailFamily B.block.hidden prev)
    (IActNet.tailFamily_nonempty B.block.hidden prev hprev)
  change IActNet.iHiddenProd B.block.hidden prev hprev *
      iLayerFactor B.block.out (IActNet.tailFamily B.block.hidden prev)
        (IActNet.tailFamily_nonempty B.block.hidden prev hprev) ≤ C.bound
  calc
    _ ≤ C.bound * 1 := mul_le_mul hhidden hout hout0 (by linarith [C.one_le_bound])
    _ = C.bound := mul_one _

noncomputable def liftedTentBounded {P : Type} {d : ℕ} [Fintype P] [DecidableEq P]
    (s c : CrossIdx d) (hsc : s ≠ c) (c0 t h : ℝ) :
    BoundedSig (liftSig P (tentSig s c hsc c0 t h)) := by
  classical
  let Rest : Type := {u : CrossIdx d // u ≠ s ∧ u ≠ c}
  let e := splitTwoEquiv s c hsc
  let B0 : IActBlock (MaxMid Rest) (MaxHidden (Unit ⊕ Rest)) (MaxMid Rest) :=
    tentBlock (α := Rest) c0 t h
  let B := tentSig s c hsc c0 t h
  letI : Fintype B.μ := B.iμ
  let univS : Finset (Finset (CrossIdx d)) := Finset.univ
  have hneS : univS.Nonempty := ⟨∅, Finset.mem_univ _⟩
  have hFine0 : IActNet.IFineBoundOne B0.hidden
      (Finset.univ : Finset (Finset (MaxMid Rest))) (Real.sqrt (1 + c0 ^ 2)) :=
    IActNet.tentBlock_hidden_ifineBoundOne (α := Rest) c0 t h
      (Finset.univ : Finset (Finset (MaxMid Rest)))
  have hFine : IActNet.IFineBoundOne B.block.hidden
      (Finset.univ : Finset (Finset (CrossIdx d))) (Real.sqrt (1 + c0 ^ 2)) := by
    change IActNet.IFineBoundOne (embedBlock e B0).hidden univS _
    exact IActNet.IFineBoundOne.embedBlock e B0 univS hneS hFine0
  have hBout0 : iAdmissibleSets B0.out = Finset.univ := by
    simpa [B0, tentBlock] using iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ Rest)
  have hfac : iLayerFactor B0.out
      (IActNet.tailFamily B0.hidden (Finset.univ : Finset (Finset (MaxMid Rest))))
      (IActNet.tailFamily_nonempty B0.hidden (Finset.univ : Finset (Finset (MaxMid Rest)))
        ⟨∅, Finset.mem_univ _⟩) ≤ 1 :=
    tentBlock_out_factor_le_one (α := Rest) c0 t h
      (Finset.univ : Finset (Finset (MaxMid Rest))) ⟨∅, Finset.mem_univ _⟩
  have hOut : IBoundOn B.block.out
      (IActNet.tailFamily B.block.hidden
        (Finset.univ : Finset (Finset (CrossIdx d)))) 1 := by
    change IBoundOn (embedBlock e B0).out
      (IActNet.tailFamily (embedBlock e B0).hidden univS) 1
    exact embedBlock_out_iboundOn_one e B0 hBout0 hfac univS hneS
  have hAll : B.outAllAdmissible := tentSig_outAllAdmissible s c hsc c0 t h
  exact liftBoundedSig (P := P) B hAll (one_le_sqrt_one_add_sq c0) hFine hOut

noncomputable def liftedVecResetBounded {P : Type} {m : ℕ} [Fintype P] [DecidableEq P]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : CrossIdx m) (coords : ι → CrossIdx m) (hinj : Function.Injective coords)
    (hnot : ∀ i, coords i ≠ s) (R β : ι → ℝ) :
    BoundedSig (liftSig P (vecResetSig s coords hinj hnot R β)) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ ∀ i, coords i ≠ u}
  let e := splitVecEquiv s coords hinj hnot
  let B0 : IActBlock (VecState ι Rest) (MaxHidden (ι ⊕ Rest)) (VecState ι Rest) :=
    vecResetBlock (ι := ι) (α := Rest) R β
  let B := vecResetSig s coords hinj hnot R β
  letI : Fintype B.μ := B.iμ
  let univS : Finset (Finset (CrossIdx m)) := Finset.univ
  have hneS : univS.Nonempty := ⟨∅, Finset.mem_univ _⟩
  have hFine0 : IActNet.IFineBoundOne B0.hidden
      (@Finset.univ (Finset (VecState ι Rest))
        (@Finset.fintype (VecState ι Rest) inferInstance))
      (Real.sqrt (1 + (Rstar R) ^ 2)) :=
    IActNet.vecResetBlock_hidden_ifineBoundOne (ι := ι) (α := Rest) R β
      (@Finset.univ (Finset (VecState ι Rest))
        (@Finset.fintype (VecState ι Rest) inferInstance))
  have hFine : IActNet.IFineBoundOne B.block.hidden
      (Finset.univ : Finset (Finset (CrossIdx m))) (Real.sqrt (1 + (Rstar R) ^ 2)) := by
    change IActNet.IFineBoundOne (embedBlock e B0).hidden univS _
    exact IActNet.IFineBoundOne.embedBlock e B0 univS hneS hFine0
  have hBout0 : iAdmissibleSets B0.out =
      (@Finset.univ (Finset (VecState ι Rest))
        (@Finset.fintype (VecState ι Rest) inferInstance)) := by
    simpa [B0, vecResetBlock] using
      (iMaxMinLayer2_iAdmissibleSets (-1 : ℝ) (ι ⊕ Rest))
  have hfac : iLayerFactor B0.out
      (IActNet.tailFamily B0.hidden
        (@Finset.univ (Finset (VecState ι Rest))
          (@Finset.fintype (VecState ι Rest) inferInstance)))
      (IActNet.tailFamily_nonempty B0.hidden
        (@Finset.univ (Finset (VecState ι Rest))
          (@Finset.fintype (VecState ι Rest) inferInstance))
        ⟨∅, @Finset.mem_univ (Finset (VecState ι Rest))
          (@Finset.fintype (VecState ι Rest) inferInstance) ∅⟩) ≤ 1 :=
    vecResetBlock_out_factor_le_one (ι := ι) (α := Rest) R β
      (@Finset.univ (Finset (VecState ι Rest))
        (@Finset.fintype (VecState ι Rest) inferInstance))
      ⟨∅, @Finset.mem_univ (Finset (VecState ι Rest))
        (@Finset.fintype (VecState ι Rest) inferInstance) ∅⟩
  have hOut : IBoundOn B.block.out
      (IActNet.tailFamily B.block.hidden
        (Finset.univ : Finset (Finset (CrossIdx m)))) 1 := by
    change IBoundOn (embedBlock e B0).out
      (IActNet.tailFamily (embedBlock e B0).hidden univS) 1
    exact embedBlock_out_iboundOn_one e B0 hBout0 hfac univS hneS
  have hAll : B.outAllAdmissible :=
    vecResetSig_outAllAdmissible s coords hinj hnot R β
  exact liftBoundedSig (P := P) B hAll
    (one_le_sqrt_one_add_sq (Rstar R)) hFine hOut

noncomputable def liftedMaskedBounded {P : Type} {m : ℕ} [Fintype P] [DecidableEq P]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (s c : CrossIdx m) (hsc : s ≠ c) (coords : ι → CrossIdx m)
    (hinj : Function.Injective coords) (hnotS : ∀ i, coords i ≠ s)
    (hnotC : ∀ i, coords i ≠ c) (c0 t h : ℝ) (M β : ι → ℝ) :
    BoundedSig (liftSig P
      (maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β)) := by
  classical
  let Rest : Type := {u : CrossIdx m // u ≠ s ∧ u ≠ c ∧ ∀ i, coords i ≠ u}
  let e := splitMaskEquiv s c hsc coords hinj hnotS hnotC
  let B0 : IActBlock (MaxMid (ι ⊕ Rest)) (MaxHidden (Unit ⊕ (ι ⊕ Rest)))
      (MaxMid (ι ⊕ Rest)) :=
    maskedBlock (ι := ι) (α := Rest) c0 t h M β
  let B := maskedSig s c hsc coords hinj hnotS hnotC c0 t h M β
  letI : Fintype B.μ := B.iμ
  let univS : Finset (Finset (CrossIdx m)) := Finset.univ
  have hneS : univS.Nonempty := ⟨∅, Finset.mem_univ _⟩
  have hFine0 : IActNet.IFineBoundOne B0.hidden
      (Finset.univ : Finset (Finset (MaxMid (ι ⊕ Rest))))
      (Real.sqrt (1 + (MaskR c0 M) ^ 2)) :=
    IActNet.maskedBlock_hidden_ifineBoundOne (ι := ι) (α := Rest) c0 t h M β
      (Finset.univ : Finset (Finset (MaxMid (ι ⊕ Rest))))
  have hFine : IActNet.IFineBoundOne B.block.hidden
      (Finset.univ : Finset (Finset (CrossIdx m))) (Real.sqrt (1 + (MaskR c0 M) ^ 2)) := by
    change IActNet.IFineBoundOne (embedBlock e B0).hidden univS _
    exact IActNet.IFineBoundOne.embedBlock e B0 univS hneS hFine0
  have hBout0 : iAdmissibleSets B0.out = Finset.univ := by
    simpa [B0, maskedBlock] using
      iMaxMinLayer2_iAdmissibleSets (1 : ℝ) (Unit ⊕ (ι ⊕ Rest))
  have hfac : iLayerFactor B0.out
      (IActNet.tailFamily B0.hidden
        (Finset.univ : Finset (Finset (MaxMid (ι ⊕ Rest)))))
      (IActNet.tailFamily_nonempty B0.hidden
        (Finset.univ : Finset (Finset (MaxMid (ι ⊕ Rest)))) ⟨∅, Finset.mem_univ _⟩) ≤ 1 :=
    maskedBlock_out_factor_le_one (ι := ι) (α := Rest) c0 t h M β
      (Finset.univ : Finset (Finset (MaxMid (ι ⊕ Rest)))) ⟨∅, Finset.mem_univ _⟩
  have hOut : IBoundOn B.block.out
      (IActNet.tailFamily B.block.hidden
        (Finset.univ : Finset (Finset (CrossIdx m)))) 1 := by
    change IBoundOn (embedBlock e B0).out
      (IActNet.tailFamily (embedBlock e B0).hidden univS) 1
    exact embedBlock_out_iboundOn_one e B0 hBout0 hfac univS hneS
  have hAll : B.outAllAdmissible :=
    maskedSig_outAllAdmissible s c hsc coords hinj hnotS hnotC c0 t h M β
  exact liftBoundedSig (P := P) B hAll
    (one_le_sqrt_one_add_sq (MaskR c0 M)) hFine hOut

lemma lifted_idSig_splitFactor_le_one {P S : Type} [Fintype P] [DecidableEq P]
    [Fintype S] [DecidableEq S]
    (prev : Finset (Finset (P ⊕ S))) (hprev : prev.Nonempty) :
    (liftSig P (idSig S)).splitFactor prev hprev ≤ 1 := by
  rw [liftSig_id]
  exact idSig_splitFactor_le_one (P ⊕ S) prev hprev

lemma liftedGeomStep_splitFactor_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (a : Fin (2 ^ lev q.succ))
    (prev : Finset (Finset (P ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (liftSig P (geomStep lev q a)).splitFactor prev hprev ≤
      Real.exp (coordH lev q.succ) := by
  classical
  unfold geomStep
  let hB := liftedTentBounded (P := P)
    (idxY q (decide (a.val % 2 = 1))) (outerX q)
    (idxY_ne_outerX q q _) (Real.sqrt (coordH lev q.succ))
    (tentMid (coordH lev q.succ) a.val) (coordH lev q.succ)
  have hstep := hB.splitFactor_le_any prev hprev
  change _ ≤ Real.sqrt (1 + (Real.sqrt (coordH lev q.succ)) ^ 2) at hstep
  have hsq : Real.sqrt (coordH lev q.succ) ^ 2 = coordH lev q.succ :=
    Real.sq_sqrt (coordH_nonneg lev q.succ)
  rw [hsq] at hstep
  exact hstep.trans (sqrt_one_add_le_exp (coordH_nonneg lev q.succ))

lemma liftedGeomRun_outAllAdmissible {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) →
    (liftSig P (geomRun lev q N hN)).outAllAdmissible
  | 0, hN => by
      simpa [geomRun] using
        (liftSig_outAllAdmissible (P := P) (idSig (CrossIdx m))
          (idSig_outAllAdmissible (CrossIdx m)))
  | N + 1, hN => by
      have hNle := Nat.le_of_succ_le hN
      have hA : (liftSig P (geomRun lev q N hNle)).outAllAdmissible :=
        liftedGeomRun_outAllAdmissible lev q N hNle
      have hB : (liftSig P (geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩)).outAllAdmissible :=
        liftSig_outAllAdmissible (P := P) _
          (geomStep_outAllAdmissible lev q ⟨N, Nat.lt_of_succ_le hN⟩)
      have hchain : ((liftSig P (geomRun lev q N hNle)).chain
          (liftSig P (geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩))).outAllAdmissible :=
        SigBlock.outAllAdmissible_chain _ _ hB
      simpa [geomRun, liftSig_chain] using hchain

lemma liftedGeomRun_splitFactor_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m) :
    (N : ℕ) → (hN : N ≤ 2 ^ lev q.succ) →
    (prev : Finset (Finset (P ⊕ CrossIdx m))) → (hprev : prev.Nonempty) →
    (liftSig P (geomRun lev q N hN)).splitFactor prev hprev ≤
      Real.exp ((N : ℝ) * coordH lev q.succ)
  | 0, _, prev, hprev => by
      have h : (liftSig P (geomRun lev q 0 (Nat.zero_le _))).splitFactor prev hprev ≤ 1 := by
        simpa [geomRun] using
          lifted_idSig_splitFactor_le_one (P := P) (S := CrossIdx m) prev hprev
      simpa using h
  | N + 1, hN, prev, hprev => by
      classical
      have hNle := Nat.le_of_succ_le hN
      let A := geomRun lev q N hNle
      let B := geomStep lev q ⟨N, Nat.lt_of_succ_le hN⟩
      have hA := liftedGeomRun_outAllAdmissible (P := P) lev q N hNle
      have hchain := SigBlock.splitFactor_chain_le
        (liftSig P A) (liftSig P B) prev hprev hA
      have hstep := liftedGeomStep_splitFactor_le (P := P) lev q
        ⟨N, Nat.lt_of_succ_le hN⟩
        (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
      have hrec := liftedGeomRun_splitFactor_le (P := P) lev q N hNle prev hprev
      have htarget : (liftSig P (geomRun lev q (N + 1) hN)).splitFactor prev hprev =
          ((liftSig P A).chain (liftSig P B)).splitFactor prev hprev := by
        change (liftSig P (A.chain B)).splitFactor prev hprev = _
        rw [liftSig_chain]
      rw [htarget]
      calc
        ((liftSig P A).chain (liftSig P B)).splitFactor prev hprev
            ≤ (liftSig P A).splitFactor prev hprev *
                (liftSig P B).splitFactor
                  (Finset.univ : Finset (Finset (P ⊕ CrossIdx m)))
                  ⟨∅, Finset.mem_univ _⟩ := hchain
        _ ≤ Real.exp ((N : ℝ) * coordH lev q.succ) *
              Real.exp (coordH lev q.succ) :=
                mul_le_mul hrec hstep
                  (SigBlock.splitFactor_nonneg _ _ _) (Real.exp_nonneg _)
        _ = Real.exp (((N + 1 : ℕ) : ℝ) * coordH lev q.succ) := by
              rw [← Real.exp_add]
              congr 1
              push_cast
              ring

lemma liftedGeomBlock_splitFactor_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (q : Fin m)
    (prev : Finset (Finset (P ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (liftSig P (geomBlock lev q)).splitFactor prev hprev ≤ Real.exp 1 := by
  have h := liftedGeomRun_splitFactor_le (P := P) lev q
    (2 ^ lev q.succ) (le_refl _) prev hprev
  have hmul : ((2 ^ lev q.succ : ℕ) : ℝ) * coordH lev q.succ = 1 := by
    rw [Nat.cast_pow]
    exact two_pow_mul_coordH lev q.succ
  rw [hmul] at h
  simpa [geomBlock] using h

lemma liftedGeomSteps_splitFactor_prod_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) :
    ((geomSteps lev).map (fun B => (liftSig P B).splitFactor
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod ≤
      Real.exp (m : ℝ) := by
  classical
  unfold geomSteps
  rw [List.map_map]
  let f : Fin m → ℝ := fun q => (liftSig P (geomBlock lev q)).splitFactor
    (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
  let g : Fin m → ℝ := fun _ => 1
  have hf0 : ∀ q ∈ List.finRange m, 0 ≤ f q := by
    intro q _
    exact SigBlock.splitFactor_nonneg _ _ _
  have hfg : ∀ q ∈ List.finRange m, f q ≤ Real.exp (g q) := by
    intro q _
    exact liftedGeomBlock_splitFactor_le (P := P) lev q _ _
  have h := list_prod_le_exp_sum (List.finRange m) f g hf0 hfg
  have hsum : ((List.finRange m).map g).sum = (m : ℝ) := by
    simp [g]
  simpa [List.map_map, f, g, hsum] using h

lemma liftedResetBlock_splitFactor_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ) (A : ℝ)
    (a : OuterCell lev) (prev : Finset (Finset (P ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (liftSig P (resetBlock lev A a)).splitFactor prev hprev ≤
      1 + (Rstar (resetR lev A)) ^ 2 := by
  classical
  unfold resetBlock
  let η := cellParity a
  have hPout : (liftSig P (resetP lev A η a)).outAllAdmissible :=
    liftSig_outAllAdmissible (P := P) _ (resetP_outAllAdmissible lev A η a)
  have hchain := SigBlock.splitFactor_chain_le
    (liftSig P (resetP lev A η a)) (liftSig P (resetN lev A η a)) prev hprev hPout
  have h1 : (liftSig P (resetP lev A η a)).splitFactor prev hprev ≤
      Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) := by
    let hb := liftedVecResetBounded (P := P) (idxP η) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_P q η) (resetR lev A) (resetBeta lev a)
    have h := hb.splitFactor_le_any prev hprev
    change _ ≤ Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) at h
    simpa [resetP, η] using h
  have h2 : (liftSig P (resetN lev A η a)).splitFactor
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩ ≤
      Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) := by
    let hb := liftedVecResetBounded (P := P) (idxN η) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_N q η) (resetR lev A) (resetBeta lev a)
    have h := hb.splitFactor_le_any
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
    change _ ≤ Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) at h
    simpa [resetN, η] using h
  have htarget : (liftSig P ((resetP lev A η a).chain (resetN lev A η a))).splitFactor
      prev hprev =
      ((liftSig P (resetP lev A η a)).chain (liftSig P (resetN lev A η a))).splitFactor
        prev hprev := by
    rw [liftSig_chain]
  rw [htarget]
  calc
    ((liftSig P (resetP lev A η a)).chain (liftSig P (resetN lev A η a))).splitFactor
        prev hprev
        ≤ Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) *
          Real.sqrt (1 + (Rstar (resetR lev A)) ^ 2) :=
          hchain.trans (mul_le_mul h1 h2
            (SigBlock.splitFactor_nonneg _ _ _) (Real.sqrt_nonneg _))
    _ = 1 + (Rstar (resetR lev A)) ^ 2 := by
          have hsq := Real.sq_sqrt (show 0 ≤ 1 + (Rstar (resetR lev A)) ^ 2 by
            exact add_nonneg zero_le_one (sq_nonneg _))
          nlinarith

lemma liftedInsertBlock_outAllAdmissible {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev) :
    (liftSig P (insertBlock lev e a a0)).outAllAdmissible :=
  liftSig_outAllAdmissible (P := P) _ (insertBlock_outAllAdmissible lev e a a0)

lemma liftedInsertBlock_splitFactor_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    (prev : Finset (Finset (P ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (liftSig P (insertBlock lev e a a0)).splitFactor prev hprev ≤
      Real.sqrt (1 + (insertC lev (e a a0)) ^ 2 +
        ∑ q : Fin m, (insertM lev a (e a a0) q) ^ 2) := by
  classical
  unfold insertBlock
  dsimp only
  split_ifs
  · let B := liftedMaskedBounded (P := P) (idxP (cellParity a)) (idxX (0 : Fin (m + 1)))
      (idxP_ne_idxX0 (cellParity a)) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_P q (cellParity a)) outerX_ne_X0
      (insertC lev (e a a0)) (insertT lev a0) (coordH lev 0)
      (insertM lev a (e a a0)) (resetBeta lev a)
    have h := B.splitFactor_le_any prev hprev
    change _ ≤ Real.sqrt (1 + (MaskR (insertC lev (e a a0))
      (insertM lev a (e a a0))) ^ 2) at h
    have hsq : 1 + (MaskR (insertC lev (e a a0)) (insertM lev a (e a a0))) ^ 2 =
        1 + (insertC lev (e a a0)) ^ 2 +
          ∑ q : Fin m, (insertM lev a (e a a0) q) ^ 2 := by
      rw [MaskR_sq]
      ring
    simpa [B, hsq] using h
  · let B := liftedMaskedBounded (P := P) (idxN (cellParity a)) (idxX (0 : Fin (m + 1)))
      (idxN_ne_idxX0 (cellParity a)) (outerX (m := m)) outerX_injective
      (fun q => outerX_ne_N q (cellParity a)) outerX_ne_X0
      (insertC lev (e a a0)) (insertT lev a0) (coordH lev 0)
      (insertM lev a (e a a0)) (resetBeta lev a)
    have h := B.splitFactor_le_any prev hprev
    change _ ≤ Real.sqrt (1 + (MaskR (insertC lev (e a a0))
      (insertM lev a (e a a0))) ^ 2) at h
    have hsq : 1 + (MaskR (insertC lev (e a a0)) (insertM lev a (e a a0))) ^ 2 =
        1 + (insertC lev (e a a0)) ^ 2 +
          ∑ q : Fin m, (insertM lev a (e a a0) q) ^ 2 := by
      rw [MaskR_sq]
      ring
    simpa [B, hsq] using h

lemma liftedInsertBlock_splitFactor_le_exp {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (a : OuterCell lev) (a0 : InnerCell lev)
    (prev : Finset (Finset (P ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (liftSig P (insertBlock lev e a a0)).splitFactor prev hprev ≤
      Real.exp (insertExp lev a (e a a0)) := by
  have heq : 1 + insertExp lev a (e a a0) =
      1 + (insertC lev (e a a0)) ^ 2 +
        ∑ q : Fin m, (insertM lev a (e a a0) q) ^ 2 := by
    unfold insertExp
    ring
  exact (liftedInsertBlock_splitFactor_le (P := P) lev e a a0 prev hprev).trans (by
    rw [← heq]
    exact sqrt_one_add_le_exp (insertExp_nonneg lev a (e a a0)))

lemma liftedOuterStep_splitFactor_prod_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) (a : OuterCell lev) :
    ((outerStep lev e A a).map (fun B => (liftSig P B).splitFactor
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod ≤
      Real.exp (outerResetExp lev A +
        ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum) := by
  classical
  unfold outerStep
  simp only [List.map_cons, List.prod_cons, List.map_map]
  let ff : SigBlock (CrossIdx m) → ℝ := fun B => (liftSig P B).splitFactor
    (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
  let fIns : Fin (2 ^ lev 0) → ℝ := fun a0 => ff (insertBlock lev e a a0)
  let gIns : Fin (2 ^ lev 0) → ℝ := fun a0 => insertExp lev a (e a a0)
  have hIns0 : ∀ a0 ∈ List.finRange (2 ^ lev 0), 0 ≤ fIns a0 := by
    intro a0 _
    exact SigBlock.splitFactor_nonneg _ _ _
  have hInsExp : ∀ a0 ∈ List.finRange (2 ^ lev 0), fIns a0 ≤ Real.exp (gIns a0) := by
    intro a0 _
    exact liftedInsertBlock_splitFactor_le_exp (P := P) lev e a a0 _ _
  have hinsProd := list_prod_le_exp_sum (List.finRange (2 ^ lev 0)) fIns gIns hIns0 hInsExp
  have hreset0 : 0 ≤ ff (resetBlock lev A a) :=
    SigBlock.splitFactor_nonneg _ _ _
  have hreset : ff (resetBlock lev A a) ≤ Real.exp (outerResetExp lev A) := by
    have h := liftedResetBlock_splitFactor_le (P := P) lev A a
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩
    have hle : 1 + (Rstar (resetR lev A)) ^ 2 ≤
        Real.exp ((Rstar (resetR lev A)) ^ 2) := by
      simpa [add_comm] using Real.add_one_le_exp ((Rstar (resetR lev A)) ^ 2)
    simpa [ff, outerResetExp] using h.trans hle
  have hprod :
      ((List.finRange (2 ^ lev 0)).map fIns).prod ≤
        Real.exp (((List.finRange (2 ^ lev 0)).map gIns).sum) := by
    simpa [List.map_map, fIns, gIns] using hinsProd
  calc
    ff (resetBlock lev A a) * ((List.finRange (2 ^ lev 0)).map fIns).prod
        ≤ Real.exp (outerResetExp lev A) *
            Real.exp (((List.finRange (2 ^ lev 0)).map gIns).sum) := by
          exact mul_le_mul hreset hprod (List.prod_nonneg (by
            intro x hx
            rcases List.mem_map.mp hx with ⟨a0, _, rfl⟩
            exact hIns0 a0 (List.mem_finRange a0))) (Real.exp_nonneg _)
    _ = Real.exp (outerResetExp lev A +
          ((List.finRange (2 ^ lev 0)).map gIns).sum) := by rw [Real.exp_add]
    _ = _ := by rfl

lemma liftedCoeffSteps_splitFactor_prod_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    ((coeffSteps lev e A).map (fun B => (liftSig P B).splitFactor
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod ≤
      Real.exp (
        ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
          outerResetExp lev A +
            ((List.finRange (2 ^ lev 0)).map (fun a0 =>
              insertExp lev a (e a a0))).sum)).sum) := by
  classical
  unfold coeffSteps
  rw [List.map_flatMap]
  let f : OuterCell lev → List ℝ := fun a =>
    (outerStep lev e A a).map (fun B => (liftSig P B).splitFactor
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)
  let g : OuterCell lev → ℝ := fun a =>
    outerResetExp lev A +
      ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum
  refine list_flatMap_prod_le_exp
    (lexCells m (fun q : Fin m => 2 ^ lev q.succ)) f g ?_ ?_
  · intro a _ x hx
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact SigBlock.splitFactor_nonneg _ _ _
  · intro a _
    simpa [f, g] using liftedOuterStep_splitFactor_prod_le (P := P) lev e A a

lemma liftedFullScan_outAllAdmissible {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ) :
    (liftSig P (fullScan lev e A)).outAllAdmissible :=
  liftSig_outAllAdmissible (P := P) _ (fullScan_outAllAdmissible lev e A)

lemma liftedFullScan_splitFactor_le {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A : ℝ)
    (prev : Finset (Finset (P ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (liftSig P (fullScan lev e A)).splitFactor prev hprev ≤
      Real.exp ((m : ℝ) +
        ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
          outerResetExp lev A +
            ((List.finRange (2 ^ lev 0)).map (fun a0 =>
              insertExp lev a (e a a0))).sum)).sum) := by
  letI dP : DecidableEq P := inferInstance
  letI dC : DecidableEq (CrossIdx m) := inferInstance
  letI dS : DecidableEq (P ⊕ CrossIdx m) := instDecidableEqSum
  rw [liftSig_fullScan, liftSig_id]
  let blocks : List (SigBlock (P ⊕ CrossIdx m)) :=
    (geomSteps lev ++ coeffSteps lev e A).map (liftSig P)
  have hall : ∀ B ∈ blocks, B.outAllAdmissible := by
    intro B hB
    change B ∈ (geomSteps lev ++ coeffSteps lev e A).map (liftSig P) at hB
    rcases List.mem_map.mp hB with ⟨C, hC, rfl⟩
    rcases List.mem_append.mp hC with hG | hC
    · exact liftSig_outAllAdmissible (P := P) C (geomSteps_outAllAdmissible lev C hG)
    · exact liftSig_outAllAdmissible (P := P) C
        (coeffSteps_outAllAdmissible lev e A C hC)
  have hbase := chainList_idSig_splitFactor_le (S := P ⊕ CrossIdx m) blocks hall prev hprev
  have hgeo := liftedGeomSteps_splitFactor_prod_le (P := P) lev
  have hcoef := liftedCoeffSteps_splitFactor_prod_le (P := P) lev e A
  have hc0 : 0 ≤ ((coeffSteps lev e A).map (fun B => (liftSig P B).splitFactor
      (Finset.univ : Finset (Finset (P ⊕ CrossIdx m))) ⟨∅, Finset.mem_univ _⟩)).prod := by
    refine List.prod_nonneg ?_
    intro x hx
    rcases List.mem_map.mp hx with ⟨B, _, rfl⟩
    exact SigBlock.splitFactor_nonneg _ _ _
  calc
    (chainList (idSig (P ⊕ CrossIdx m)) blocks).splitFactor prev hprev
        ≤ (blocks.map (fun B => B.splitFactor
            (Finset.univ : Finset (Finset (P ⊕ CrossIdx m)))
            ⟨∅, Finset.mem_univ _⟩)).prod := hbase
    _ = ((geomSteps lev).map (fun B => (liftSig P B).splitFactor
          (Finset.univ : Finset (Finset (P ⊕ CrossIdx m)))
          ⟨∅, Finset.mem_univ _⟩)).prod *
          ((coeffSteps lev e A).map (fun B => (liftSig P B).splitFactor
            (Finset.univ : Finset (Finset (P ⊕ CrossIdx m)))
            ⟨∅, Finset.mem_univ _⟩)).prod := by
          simp [blocks, List.map_append, List.prod_append, Function.comp_def]
    _ ≤ Real.exp (m : ℝ) * Real.exp (
          ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
            outerResetExp lev A +
              ((List.finRange (2 ^ lev 0)).map (fun a0 =>
                insertExp lev a (e a a0))).sum)).sum) :=
          mul_le_mul hgeo hcoef hc0 (Real.exp_nonneg _)
    _ = Real.exp ((m : ℝ) +
          ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map (fun a =>
            outerResetExp lev A +
              ((List.finRange (2 ^ lev 0)).map (fun a0 =>
                insertExp lev a (e a a0))).sum)).sum) := by rw [Real.exp_add]

lemma liftedFullScan_splitFactor_le_budget {P : Type} {m : ℕ}
    [Fintype P] [DecidableEq P] (lev : Fin (m + 1) → ℕ)
    (e : OuterCell lev → InnerCell lev → ℝ) (A E : ℝ)
    (hE : 0 ≤ E) (hA : 0 ≤ A)
    (he : ∀ a a0, |e a a0| ≤ E)
    (prev : Finset (Finset (P ⊕ CrossIdx m))) (hprev : prev.Nonempty) :
    (liftSig P (fullScan lev e A)).splitFactor prev hprev ≤
      Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
  classical
  have hbase := liftedFullScan_splitFactor_le (P := P) lev e A prev hprev
  let F : OuterCell lev → ℝ := fun a =>
    outerResetExp lev A +
      ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum
  have hlist : ((lexCells m (fun q : Fin m => 2 ^ lev q.succ)).map F).sum ≤
      ∑ a : OuterCell lev, F a := by
    refine list_sum_le_fintype_sum (lexCells m (fun q : Fin m => 2 ^ lev q.succ))
      (lexCells_nodup _) F ?_
    intro a
    unfold F
    exact add_nonneg (outerResetExp_nonneg' lev A)
      (List.sum_nonneg (fun x hx => by
        rcases List.mem_map.mp hx with ⟨a0, _, rfl⟩
        exact insertExp_nonneg lev a (e a a0)))
  have hinner : ∀ a : OuterCell lev,
      ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum ≤
        invCoordH lev 0 *
          (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
            ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
    intro a
    have hmap : ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum =
        ∑ a0 : InnerCell lev, insertExp lev a (e a a0) := by
      rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    rw [hmap]
    calc
      (∑ a0 : InnerCell lev, insertExp lev a (e a a0))
          ≤ ∑ _a0 : InnerCell lev,
              (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
                ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
            refine Finset.sum_le_sum ?_
            intro a0 _
            exact insertExp_le_envelope lev a (he a a0)
      _ = (Fintype.card (InnerCell lev) : ℝ) *
            (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
              ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
      _ = invCoordH lev 0 *
            (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
              ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2)) := by
            rw [card_innerCell_real]
  let R : OuterCell lev → ℝ := fun a => outerResetExp lev A
  let W : OuterCell lev → ℝ := fun a => invCoordH lev 0 *
    (E ^ 2 * (4 / (coordH lev 0) ^ 2 +
      ∑ q : Fin m, 1 / (coordH lev q.succ) ^ 2))
  have hFsum : (∑ a : OuterCell lev, F a) ≤
      (∑ a : OuterCell lev, R a) + (∑ a : OuterCell lev, W a) := by
    calc
      (∑ a : OuterCell lev, F a)
          = ∑ a : OuterCell lev, (outerResetExp lev A +
              ((List.finRange (2 ^ lev 0)).map (fun a0 => insertExp lev a (e a a0))).sum) := rfl
      _ = (∑ a : OuterCell lev, outerResetExp lev A) +
            ∑ a : OuterCell lev,
              ((List.finRange (2 ^ lev 0)).map
                (fun a0 => insertExp lev a (e a a0))).sum := by
            rw [Finset.sum_add_distrib]
      _ ≤ (∑ a : OuterCell lev, R a) + (∑ a : OuterCell lev, W a) := by
            refine add_le_add le_rfl ?_
            refine Finset.sum_le_sum ?_
            intro a _
            linarith [hinner a]
  have hRsum : (∑ a : OuterCell lev, R a) = resetBudget lev A := by
    simp only [R, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (OuterCell lev)).card : ℝ) =
        (Fintype.card (OuterCell lev) : ℝ) := by simp
    rw [hcard, card_outerCell_real]
    unfold resetBudget outerResetExp
    rw [Rstar_sq]
    let S : ℝ := ∑ x : Fin m, 1 / (coordH lev x.succ) ^ 2
    have hsum : (∑ x : Fin m, resetR lev A x ^ 2) = A ^ 2 * S := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      simp only [resetR, div_eq_mul_inv, mul_pow, inv_pow]
      ring
    rw [hsum]
    ring
  have hWsum : (∑ a : OuterCell lev, W a) = writeBudget lev E := by
    simp only [W, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (OuterCell lev)).card : ℝ) =
        (Fintype.card (OuterCell lev) : ℝ) := by simp
    rw [hcard, card_outerCell_real]
    unfold writeBudget
    simp_rw [Fin.prod_univ_succ]
    ring
  have hsum : (∑ a : OuterCell lev, F a) ≤ resetBudget lev A + writeBudget lev E := by
    calc
      (∑ a : OuterCell lev, F a) ≤ (∑ a : OuterCell lev, R a) +
          (∑ a : OuterCell lev, W a) := hFsum
      _ = resetBudget lev A + writeBudget lev E := by rw [hRsum, hWsum]
  calc
    (liftSig P (fullScan lev e A)).splitFactor prev hprev
        ≤ Real.exp ((m : ℝ) + (∑ a : OuterCell lev, F a)) := by
          refine hbase.trans (Real.exp_le_exp.mpr ?_)
          linarith
    _ ≤ Real.exp ((m : ℝ) + writeBudget lev E + resetBudget lev A) := by
          apply Real.exp_le_exp.mpr
          linarith


end Scan

end LipschitzNN
