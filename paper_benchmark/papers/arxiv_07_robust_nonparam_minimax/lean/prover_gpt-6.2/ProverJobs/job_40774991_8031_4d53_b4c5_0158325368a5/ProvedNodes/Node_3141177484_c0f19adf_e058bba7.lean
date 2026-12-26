import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_1039868189_dc09e50a_434b7ae4
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_1302410938_c59e6dca_dfda881b
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_3855306337_8155aedf_f951795f
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_4144479551_b10526b3_1bf32a3c
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_958209513_d07101a8_c07af6a9

namespace PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5





open MeasureTheory ProbabilityTheory
open scoped ENNReal
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_40774991_8031_4d53_b4c5_0158325368a5.Statlib.Imported

open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem fixed_offspring_transition_c0f19adf : ∀ {A : Type*} [MeasurableSpace A] (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ)) (hStar : T311Star F)
    (hF : ∀ f : A → ℝ, f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (L sigma : ℝ) (hL : 0 < L) (hSigma : 0 < sigma)
    (hBernstein : T311Bernstein PX F L)
    (d c : ℝ) (hd : 0 < d) (hScale : d ^ (2 : ℕ) ≤ L) (hc : 8 ≤ c)
    (hDiam : IsLUB {s : ℝ | ∃ f g : A → ℝ,
      f ∈ F ∧ g ∈ F ∧ s = t311Dist PX f g} d)
    (root fStar : A → ℝ) (hRoot : root ∈ F) (hTruth : fStar ∈ F)
    (n : ℕ) (hn : 0 < n) (hnEven : Even n)
    (eps : ℝ) (hEps : 0 ≤ eps) (hEpsUpper : eps ≤ 1 / 64)
    (J : ℕ) (hJ : 2 ≤ J) (G : T311Tree A)
    (hTree : T311IsPrunedTree (t311Dist PX) F d c root J G)
    (j : ℕ) (hj : 2 ≤ j) (hjJ : j ≤ J)
    (hFinite : t311LocalPacking (t311Dist PX) F (t311Radius d j) (2 * c) ≠ ⊤)
    (hFeasible : eps ≤ (1 / 100000 : ℝ) * t311Delta d c j ^ (2 : ℕ) /
      (L + sigma ^ (2 : ℕ)))
    (P : Measure (A × ℝ)) (hNoise : T311NoiseLaw PX sigma P)
    (K : Kernel (T311Sample A n) (T311Sample A n))
    (hContam : T311Contamination eps (t311CleanLaw n fStar P) K),
    let a : ℝ := 1 / 100000
    let D := t311Dist PX
    let rj := t311Radius d j
    let Mj := t311LocalPacking D F rj (2 * c)
    let eta := t311Eta d c a L sigma j
    let Pclean := t311CleanLaw n fStar P
    let mu := Pclean.compProd K
    let h := fun (i : ℕ) (w : T311Sample A n) =>
      t311Estimate D d c a L sigma eps root i G w
    let bad := fun (i : ℕ) =>
      {z : T311Sample A n × T311Sample A n | d / (2 : ℝ) ^ (i - 1) < D (h i z.2) fStar}
    mu ((bad (j - 1))ᶜ ∩ bad j) ≤
      ENNReal.ofReal (4 * (Mj.toNat : ℝ) ^ (2 : ℕ) * Real.exp (-(n : ℝ) * eta ^ (2 : ℕ))) := by
  /- @proof-region region.target-node.session.6a8f9ec13a36502d begin -/
  classical
  intro A mA PX hPX F hStar hF L sigma hL hSigma hBernstein d c hd hScale hc
    hDiam root fStar hRoot hTruth n hn hnEven eps hEps hEpsUpper J hJ G hTree
    j hj hjJ hFinite hFeasible P hNoise K hContam
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 2 := ⟨j - 2, by omega⟩
  dsimp only
  let a : ℝ := 1 / 100000
  let D := t311Dist PX
  let rj := t311Radius d (k + 2)
  let Mj := t311LocalPacking D F rj (2 * c)
  let eta := t311Eta d c a L sigma (k + 2)
  let mu := (t311CleanLaw n fStar P).compProd K
  let C := c / 2 - 1
  let delta := t311Delta d c (k + 2)
  let zeta := t311Zeta eps a L sigma delta
  let rho := 4 * Real.exp (-(n : ℝ) * eta ^ 2)
  have ha : 0 < a := by norm_num [a]
  have hc0 : 0 < c := by linarith
  have hC : 3 ≤ C := by dsimp [C]; linarith
  have hrj : rj = d / (2 : ℝ) ^ k := by
    simp [rj, t311Radius, show k + 2 - 1 = k + 1 by omega, pow_succ]
    ring
  have hdeltadef : delta = rj / c := rfl
  have hdelta : 0 < delta := by rw [hdeltadef, hrj]; positivity
  have hrjle : rj ≤ d := by
    rw [hrj, div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hd.le (by exact one_le_pow₀ (by norm_num))
  have hdeltale : delta ≤ d := by
    rw [hdeltadef, div_le_iff₀ hc0]
    exact hrjle.trans (le_mul_of_one_le_right hd.le (by linarith))
  have hdeltasq : delta ^ 2 ≤ L := by nlinarith [mul_nonneg (sub_nonneg.mpr hdeltale) (add_nonneg hdelta.le hd.le)]
  have hDen : 0 < L + sigma ^ 2 := by positivity
  have hzetapos : 0 < zeta := by
    dsimp [zeta, t311Zeta]
    positivity
  have hzeta : zeta < 1 / 4 := by
    have hfrac : a * delta ^ 2 / (L + sigma ^ 2) ≤ a := by
      rw [div_le_iff₀ hDen]
      exact mul_le_mul_of_nonneg_left (hdeltasq.trans (by nlinarith [sq_nonneg sigma])) ha.le
    dsimp [zeta, t311Zeta]
    norm_num [a] at hfrac
    linarith
  have hthreshold : (C + 1) * delta = d / (2 : ℝ) ^ (k + 1) := by
    rw [hdeltadef, hrj, pow_succ]
    dsimp [C]
    field_simp
    <;> ring
  have hexponent : -(a * (n : ℝ) * delta ^ 2) / (L + sigma ^ 2) = -(n : ℝ) * eta ^ 2 := by
    change _ = -(n : ℝ) * (Real.sqrt (a / (L + sigma ^ 2)) * delta) ^ 2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hrho : 0 ≤ rho := by dsimp [rho]; positivity
  have hdiam : ∀ f g : A → ℝ, f ∈ F → g ∈ F → D f g ≤ d :=
    fun f g hf hg => hDiam.1 ⟨f, g, hf, hg, rfl⟩
  have hpath := fun w : T311Sample A n =>
    finite_path_displacement_8155aedf PX F hF d c hd hc hdiam root hRoot J (by omega)
      G hTree a L sigma eps ha hL hSigma hEps n w
  have hGeom := statopia_math_node_4144479551_b10526b3 PX F hStar hF d c hd hDiam hc
    root hRoot J G hTree
  have hParents := statopia_math_node_1302410938_c59e6dca PX F hStar hF d c hd hc hDiam
    root hRoot J G hTree fStar hTruth (k + 2) (by omega) (by omega)
  let S := T311Sample A n
  let ν := mu.map (Prod.snd : S × S → S)
  letI : IsProbabilityMeasure P := hNoise.1
  letI : IsMarkovKernel K := hContam.1
  letI : IsProbabilityMeasure (t311CleanLaw n fStar P) := by
    let Y : A × ℝ → A × ℝ := fun z => (z.1, fStar z.1 + z.2)
    have hY : Measurable Y := measurable_fst.prodMk
      (((hF fStar hTruth).1.comp measurable_fst).add measurable_snd)
    unfold t311CleanLaw
    exact Measure.isProbabilityMeasure_map
      (measurable_pi_lambda _ (fun i => hY.comp (measurable_pi_apply i))).aemeasurable
  letI : IsProbabilityMeasure mu := by unfold mu; infer_instance
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  have hTrimMeas : Measurable (t311Trim (n := n) zeta) := by
    let m := n / 2
    let ids : List (Fin n) := List.ofFn id
    let lo := Nat.ceil (zeta * (m : ℝ)) - 1
    let hi := Nat.floor ((1 - zeta) * (m : ℝ)) - 1
    let cell (b : Fin n → Fin n → Bool) : Set (Fin n → ℝ) :=
      ⋂ i, ⋂ j, {x | b i j = decide (x i ≤ x j)}
    have hcell (b : Fin n → Fin n → Bool) : MeasurableSet (cell b) := by
      apply MeasurableSet.iInter; intro i
      apply MeasurableSet.iInter; intro j
      have hLe : MeasurableSet {x : Fin n → ℝ | x i ≤ x j} :=
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
      cases he : b i j
      · convert hLe.compl using 1
        ext x
        simp [he]
      · simpa [he] using hLe
    let cut (l : List (Fin n)) (k : ℕ) (x : Fin n → ℝ) := (l.map x).getD k 0
    have hcut (l : List (Fin n)) (k : ℕ) : Measurable (cut l k) := by
      induction l generalizing k with
      | nil => simp only [cut, List.map_nil, List.getD_nil]; exact measurable_const
      | cons i l ih =>
        cases k with
        | zero => simpa only [cut, List.map_cons, List.getD_cons_zero] using measurable_pi_apply i
        | succ k => simpa only [cut, List.map_cons, List.getD_cons_succ] using ih k
    let clip (b₁ b₂ : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :=
      if x i ≤ b₁ x then b₁ x else if x i ≤ b₂ x then x i else b₂ x
    have hclip (b₁ b₂ : (Fin n → ℝ) → ℝ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
        (i : Fin n) : Measurable (clip b₁ b₂ i) :=
      hb₁.ite (measurableSet_le (measurable_pi_apply i) hb₁)
        ((measurable_pi_apply i).ite (measurableSet_le (measurable_pi_apply i) hb₂) hb₂)
    have hsum (b₁ b₂ : (Fin n → ℝ) → ℝ) (hb₁ : Measurable b₁) (hb₂ : Measurable b₂)
        (l : List (Fin n)) : Measurable (fun x => (l.map (fun i => clip b₁ b₂ i x)).sum) := by
      induction l with
      | nil => simp only [List.map_nil, List.sum_nil]; exact measurable_const
      | cons i l ih => simp only [List.map_cons, List.sum_cons]; exact (hclip b₁ b₂ hb₁ hb₂ i).add ih
    let piece (b : Fin n → Fin n → Bool) (x : Fin n → ℝ) :=
      (2 / (n : ℝ)) * ((ids.drop m).map (fun i =>
        clip (cut ((ids.take m).mergeSort b) lo) (cut ((ids.take m).mergeSort b) hi) i x)).sum
    have hpiece (b : Fin n → Fin n → Bool) : Measurable (piece b) :=
      measurable_const.mul (hsum _ _ (hcut _ _) (hcut _ _) _)
    have heq (b : Fin n → Fin n → Bool) (x : Fin n → ℝ) (hx : x ∈ cell b) :
        t311Trim zeta x = piece b x := by
      have hrel : ∀ i j, b i j = decide (x i ≤ x j) := by
        simpa only [cell, Set.mem_iInter, Set.mem_setOf_eq] using hx
      have hOf : ids.map x = List.ofFn x := by unfold ids; rw [List.map_ofFn]; rfl
      have hsort : (((ids.take m).mergeSort b).map x) =
          ((List.ofFn x).take m).mergeSort (fun u v : ℝ => decide (u ≤ v)) := by
        rw [List.map_mergeSort (s := fun u v : ℝ => decide (u ≤ v))
          (fun i _ j _ => hrel i j), List.map_take, hOf]
      have hdrop : (ids.drop m).map x = (List.ofFn x).drop m := by rw [List.map_drop, hOf]
      unfold t311Trim piece cut
      dsimp only
      change (2 / (n : ℝ)) * (((List.ofFn x).drop m).map (fun u =>
        if u ≤ (((List.ofFn x).take m).mergeSort (fun u v : ℝ => decide (u ≤ v))).getD lo 0 then _
        else if u ≤ (((List.ofFn x).take m).mergeSort (fun u v : ℝ => decide (u ≤ v))).getD hi 0 then u else _)).sum = _
      rw [← hsort, ← hdrop, List.map_map]
      rfl
    intro s hs
    have hPre : t311Trim zeta ⁻¹' s = ⋃ b, cell b ∩ (piece b ⁻¹' s) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hx
        let b := fun i j => decide (x i ≤ x j)
        have hxb : x ∈ cell b := by simp [cell, b]
        exact ⟨b, hxb, heq b x hxb ▸ hx⟩
      · rintro ⟨b, hxb, hx⟩
        rwa [heq b x hxb]
    rw [hPre]
    exact MeasurableSet.iUnion (fun b => (hcell b).inter (hpiece b hs))
  have hPair (f g : A → ℝ) (hf : f ∈ F) (hg : g ∈ F)
      (hgNear : D g fStar ≤ delta) (hfg : C * delta ≤ D f g) :
      ν {w : S | ¬ T311Dominated D zeta w f g} ≤ ENNReal.ofReal rho := by
    let W : A × ℝ → ℝ := fun z => ((z.2 - f z.1)^2 - (z.2 - g z.1)^2) / D f g
    have hW : Measurable W :=
      (((measurable_snd.sub ((hF f hf).1.comp measurable_fst)).pow_const 2).sub
        ((measurable_snd.sub ((hF g hg).1.comp measurable_fst)).pow_const 2)).div_const _
    have hT : Measurable (fun w : S => fun i => W (w i)) :=
      measurable_pi_lambda _ (fun i => hW.comp (measurable_pi_apply i))
    have hm : MeasurableSet {w : S | ¬ T311Dominated D zeta w f g} := by
      have hpos : 0 < D f g := lt_of_lt_of_le (mul_pos (by linarith) hdelta) hfg
      have he : {w : S | ¬ T311Dominated D zeta w f g} =
          {w : S | (0 : ℝ) < t311Trim zeta (fun i => W (w i))}ᶜ := by
        ext w
        simp [T311Dominated, hpos, W]
      rw [he]
      exact (measurableSet_lt measurable_const (hTrimMeas.comp hT)).compl
    rw [show ν = mu.map (Prod.snd : S × S → S) from rfl, Measure.map_apply measurable_snd hm]
    have hb := calibrated_comparison_dc09e50a PX F hF L sigma hL hSigma hBernstein
      fStar f g hTruth hf hg C delta hC hdelta hdeltasq hgNear hfg n hn hnEven
      eps hEps hEpsUpper hFeasible P hNoise K hContam
    dsimp only at hb
    rw [show (1 / 100000 : ℝ) = a from rfl, hexponent] at hb
    exact hb
  let U := G k
  let V := G (k + 1)
  let node := fun v : ℕ => V.getD v ⟨fStar, []⟩
  let good : Finset (Fin U.length) := Finset.univ.filter
    (fun i => (U.get i).label ∈ t311Ball D F fStar rj)
  let kids (i : Fin U.length) : Finset (Fin V.length) := Finset.univ.filter
    (fun v => i.val ∈ (V.get v).parents)
  let I (i : Fin U.length) : Finset ℕ := (Finset.range V.length).filter
    (fun v => i.val ∈ (node v).parents)
  have hgood : good.card ≤ Mj.toNat := by
    have hh := hParents.1.trans hParents.2
    have he : (↑good : Set (Fin U.length)) =
        {i | (U.get i).label ∈ t311Ball D F fStar rj} := by
      ext i; simp [good]
    have hh' : (good.card : ℕ∞) ≤ Mj := by
      rw [← Set.encard_coe_eq_coe_finsetCard, he]
      simpa only [Nat.add_sub_cancel] using hh
    simpa only [ENat.toNat_coe] using ENat.toNat_le_toNat hh' hFinite
  have hnode (v : Fin V.length) : node v.val = V.get v :=
    List.getD_eq_getElem _ _ v.isLt
  have hki (i : Fin U.length) (v : Fin V.length) : v.val ∈ I i ↔ v ∈ kids i := by
    simp [I, kids, v.isLt, hnode]
  have hIcard (i : Fin U.length) : (I i).card ≤ Mj.toNat := by
    have hmap : (kids i).map Fin.valEmbedding = I i := by
      ext v
      constructor
      · intro hv
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
        exact (hki i b).2 hb
      · intro hv
        have hvlt : v < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
        let b : Fin V.length := ⟨v, hvlt⟩
        exact Finset.mem_map.mpr ⟨b, (hki i b).1 hv, rfl⟩
    have hh := hGeom.2 (k + 2) (by omega) hjJ i
    have he : (↑(kids i) : Set (Fin V.length)) = {v | i.val ∈ (V.get v).parents} := by
      ext v; simp [kids]
    have hh' : ((kids i).card : ℕ∞) ≤ Mj := by
      rw [← Set.encard_coe_eq_coe_finsetCard, he]
      exact hh
    rw [← hmap, Finset.card_map]
    simpa only [ENat.toNat_coe] using ENat.toNat_le_toNat hh' hFinite
  have hsymm (f g : A → ℝ) : D f g = D g f := by
    unfold D t311Dist
    congr 1
    congr 1
    funext x
    ring
  have hnear (i : Fin U.length) (hi : i ∈ good) :
      ∃ v : ℕ, v ∈ I i ∧ D (node v).label fStar ≤ delta := by
    by_cases hk : k = 0
    · subst k
      obtain ⟨packs, order, hpacks, horder, hV⟩ := hTree.2 0 (by omega)
      have hsep : t311Separation d c 0 = delta := by
        simp [t311Separation, delta, t311Delta, t311Radius]
        <;> ring
      have hb : fStar ∈ t311Ball D F ((G 0).get i).label (d / (2 : ℝ) ^ 0) :=
        ⟨hTruth, by rw [pow_zero, div_one]; exact hdiam _ _ (by
          have hw := Classical.choice (nonempty_of_isProbabilityMeasure ν)
          exact ((hpath hw).1 1 (by omega) (by omega)).2 i) hTruth⟩
      obtain ⟨_, hp, hmax⟩ := hpacks i
      have hclose : ∃ f ∈ packs i, D f fStar ≤ delta := by
        by_contra hnclose
        push_neg at hnclose
        have hfNot : fStar ∉ (packs i).toFinset := by
          intro hf
          have := hnclose fStar (by simpa using hf)
          have hs : D fStar fStar = 0 := by simp [D, t311Dist]
          linarith
        have hins : T311Packing D (t311Ball D F ((G 0).get i).label (d / (2 : ℝ) ^ 0))
            (t311Separation d c 0) (insert fStar (packs i).toFinset) := by
          refine ⟨?_, ?_⟩
          · intro f hf
            change f ∈ insert fStar (packs i).toFinset at hf
            rcases Finset.mem_insert.mp hf with h | hf
            · rwa [h]
            · exact hp.1 hf
          · intro f g hf hg hfg
            rcases Finset.mem_insert.mp hf with hf | hf <;>
              rcases Finset.mem_insert.mp hg with hg | hg
            · exact (hfg (hf.trans hg.symm)).elim
            · rw [hf, hsep, hsymm fStar g]
              exact (hnclose g (by simpa using hg)).le
            · rw [hg, hsep]
              exact (hnclose f (by simpa using hf)).le
            · exact hp.2 f g hf hg hfg
        have he := hmax _ hins (by simp)
        exact hfNot (he ▸ Finset.mem_insert_self _ _)
      obtain ⟨f, hf, hfNear⟩ := hclose
      have hmem : (i.val, f) ∈ order := by
        rw [horder.mem_iff, List.mem_flatMap]
        refine ⟨(packs i, i.val), List.mk_mem_zipIdx_iff_getElem?.mpr ?_,
          List.mem_map.mpr ⟨f, hf, rfl⟩⟩
        have hil : i.val < (G 0).length := i.isLt
        simp [hil]
      have hmemV : (⟨f, [i.val]⟩ : T311Node A) ∈ V := by
        change _ ∈ G (0 + 1)
        rw [hV, if_pos rfl]
        exact List.mem_map.mpr ⟨(i.val, f), hmem, rfl⟩
      obtain ⟨v, hv, he⟩ := List.mem_iff_getElem.mp hmemV
      have hev : node v = ⟨f, [i.val]⟩ := (List.getD_eq_getElem _ _ hv).trans he
      exact ⟨v, by simp [I, hv, hev], by simpa [hev] using hfNear⟩
    · have hh := (hGeom.1 (k + 2) (by omega) hjJ i).2.2 fStar
      have hi' : D ((U.get i).label) fStar ≤ rj := by
        rw [hsymm]
        exact (Finset.mem_filter.mp hi).2.2
      obtain ⟨v, hv, hvNear⟩ := hh ⟨hTruth, hi'⟩
      refine ⟨v.val, (hki i v).2 (by simpa [kids] using hv), ?_⟩
      rw [hnode v]
      exact hvNear
  let q (i : Fin U.length) (w : S) := t311Next D C delta zeta w i.val V
  let E (i : Fin U.length) : Set S :=
    {w | (C + 1) * delta ≤ D (node (q i w)).label fStar}
  let M : ℝ := Mj.toNat
  have hLabels : ∀ v ∈ V, (v : T311Node A).label ∈ F := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hv
    let w := Classical.choice (nonempty_of_isProbabilityMeasure ν)
    exact ((hpath w).1 (k + 2) (by omega) hjJ).2 ⟨l, hl⟩
  have hLabelI (i : Fin U.length) (v : ℕ) (hv : v ∈ I i) : (node v).label ∈ F := by
    have hvlt : v < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    apply hLabels
    change V.getD v ⟨fStar, []⟩ ∈ V
    rw [List.getD_eq_getElem _ _ hvlt]
    exact List.getElem_mem hvlt
  have hE (i : Fin U.length) (hi : i ∈ good) : ν (E i) ≤ ENNReal.ofReal (M * rho) := by
    have hcov := hnear i hi
    obtain ⟨v, hv, hvNear⟩ := hcov
    have hNon : (I i).Nonempty := ⟨v, hv⟩
    have ht := fixed_tournament_d07101a8 PX F hF fStar hTruth n hn hnEven C delta zeta rho
      hC hdelta hzetapos hzeta hrho ν V i.val hLabels hNon ⟨v, hv, hvNear⟩
      (fun u v hu hv hvNear huv => hPair _ _ (hLabelI i u hu) (hLabelI i v hv) hvNear huv)
    have hb : ν (E i) ≤ ENNReal.ofReal (((I i).card : ℝ) * rho) := ht.2
    have hcast : ((I i).card : ℝ) ≤ (Mj.toNat : ℝ) := by exact_mod_cast hIcard i
    exact hb.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcast hrho))
  let est (l : ℕ) (w : S) := t311Estimate D d c a L sigma eps root l G w
  let bad (l : ℕ) : Set (S × S) :=
    {z | d / (2 : ℝ) ^ (l - 1) < D (est l z.2) fStar}
  change mu ((bad (k + 1))ᶜ ∩ bad (k + 2)) ≤
    ENNReal.ofReal (4 * M ^ 2 * Real.exp (-(n : ℝ) * eta ^ 2))
  have hSub : (bad (k + 1))ᶜ ∩ bad (k + 2) ⊆
      ⋃ i ∈ good, (Prod.snd : S × S → S) ⁻¹' E i := by
    intro z hz
    change (¬ d / (2 : ℝ) ^ k < D (est (k + 1) z.2) fStar) ∧
      d / (2 : ℝ) ^ (k + 1) < D (est (k + 2) z.2) fStar at hz
    let p := t311Path D d c a L sigma eps G z.2 k
    have hp : p < U.length := (hpath z.2).2.1 (k + 1) (by omega) (by omega)
    let i : Fin U.length := ⟨p, hp⟩
    have hprev : est (k + 1) z.2 = (U.get i).label := by
      change (U.getD p ⟨root, []⟩).label = (U.get i).label
      rw [List.getD_eq_getElem _ _ hp]
      rfl
    have hi : i ∈ good := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ((hpath z.2).1 (k + 1) (by omega) (by omega)).2 i, ?_⟩
      rw [hsymm, ← hprev, hrj]
      exact le_of_not_gt hz.1
    have hpnext : q i z.2 < V.length := (hpath z.2).2.1 (k + 2) (by omega) hjJ
    have hnext : est (k + 2) z.2 = (node (q i z.2)).label := by
      change (V.getD (q i z.2) ⟨root, []⟩).label = (V.getD (q i z.2) ⟨fStar, []⟩).label
      rw [List.getD_eq_getElem _ _ hpnext, List.getD_eq_getElem _ _ hpnext]
    have hzE : z.2 ∈ E i := by
      change (C + 1) * delta ≤ D (node (q i z.2)).label fStar
      rw [hthreshold, ← hnext]
      exact hz.2.le
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, hzE⟩⟩
  calc
    mu ((bad (k + 1))ᶜ ∩ bad (k + 2)) ≤
        mu (⋃ i ∈ good, (Prod.snd : S × S → S) ⁻¹' E i) := measure_mono hSub
    _ ≤ ∑ i ∈ good, mu ((Prod.snd : S × S → S) ⁻¹' E i) := measure_biUnion_finset_le good _
    _ ≤ ∑ _i ∈ good, ENNReal.ofReal (M * rho) := by
      exact Finset.sum_le_sum (fun i hi =>
        (Measure.le_map_apply measurable_snd.aemeasurable (E i)).trans (hE i hi))
    _ = ENNReal.ofReal ((good.card : ℝ) * (M * rho)) := by
      rw [Finset.sum_const, nsmul_eq_mul,
        ENNReal.ofReal_mul (p := (good.card : ℝ)) (by positivity), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (M * (M * rho)) := by
      apply ENNReal.ofReal_le_ofReal
      have hcast : (good.card : ℝ) ≤ (Mj.toNat : ℝ) := by exact_mod_cast hgood
      exact mul_le_mul_of_nonneg_right hcast (by dsimp [M]; positivity)
    _ = ENNReal.ofReal (4 * M ^ 2 * Real.exp (-(n : ℝ) * eta ^ 2)) := by
      congr 1
      dsimp [rho]
      ring
  /- @proof-region region.target-node.session.6a8f9ec13a36502d end -/

end Statlib.Imported

