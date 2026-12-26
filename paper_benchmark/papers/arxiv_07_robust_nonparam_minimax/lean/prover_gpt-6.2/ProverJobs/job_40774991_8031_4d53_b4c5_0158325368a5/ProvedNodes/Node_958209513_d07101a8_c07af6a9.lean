import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_928994437_865d9076_9e62a956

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
theorem fixed_tournament_d07101a8 : ∀ {A : Type*} [MeasurableSpace A]
    (PX : Measure A) [IsProbabilityMeasure PX]
    (F : Set (A → ℝ))
    (hF : ∀ (f : A → ℝ), f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (fStar : A → ℝ) (hfStar : fStar ∈ F)
    (n : ℕ) (hn : 0 < n) (hnEven : Even n)
    (C delta zeta r : ℝ) (hC : 3 ≤ C) (hdelta : 0 < delta)
    (hzeta_pos : 0 < zeta) (hzeta_lt : zeta < 1 / 4) (hr : 0 ≤ r)
    (ν : Measure (T311Sample A n)) [IsProbabilityMeasure ν]
    (V : List (T311Node A)) (i : ℕ)
    (hLabels : ∀ (v : T311Node A), v ∈ V → v.label ∈ F),
    let D := t311Dist PX
    let node := fun k : ℕ => V.getD k ⟨fStar, []⟩
    let I := (Finset.range V.length).filter (fun k : ℕ => i ∈ (node k).parents)
    let q := fun w : T311Sample A n => t311Next D C delta zeta w i V
    I.Nonempty →
    (∃ k : ℕ, k ∈ I ∧ D (node k).label fStar ≤ delta) →
    (∀ u v : ℕ, u ∈ I → v ∈ I →
      D (node v).label fStar ≤ delta → C * delta ≤ D (node u).label (node v).label →
      ν {w : T311Sample A n | ¬ T311Dominated D zeta w (node u).label (node v).label} ≤
        ENNReal.ofReal r) →
    (∀ w : T311Sample A n, q w ∈ I) ∧
      ν {w : T311Sample A n | (C + 1) * delta ≤ D (node (q w)).label fStar} ≤
        ENNReal.ofReal ((I.card : ℝ) * r) := by
  /- @proof-region region.target-node.session.3031187af9319eee begin -/
  classical
  intro A _ PX _ F hF fStar hfStar n hn hnEven C delta zeta r hC hdelta
    hzeta_pos hzeta_lt hr ν _ V i hLabels D node I q hI hNear hPair
  obtain ⟨v, hv, hvNear⟩ := hNear
  have hscale : 0 < C * delta := mul_pos (by linarith) hdelta
  have hsym (f g : A → ℝ) : D f g = D g f := by
    change t311Dist PX f g = t311Dist PX g f
    unfold t311Dist
    congr 2
    funext x
    ring
  have hOpp : ∀ (w : T311Sample A n) (f g : A → ℝ),
      T311Dominated D zeta w f g → ¬ T311Dominated D zeta w g f := by
    intro w f g hfg hgf
    unfold T311Dominated at hfg hgf
    let z : Fin n → ℝ := fun j =>
      (((w j).2 - f (w j).1) ^ 2 - ((w j).2 - g (w j).1) ^ 2) / D f g
    have hz : 0 < t311Trim zeta z := hfg.2
    have hneg : (fun j : Fin n =>
        (((w j).2 - g (w j).1) ^ 2 - ((w j).2 - f (w j).1) ^ 2) / D g f) =
        fun j => -z j := by
      funext j
      dsimp only [z]
      rw [hsym g f, ← neg_div]
      congr 1
      ring
    have hz' := hgf.2
    rw [hneg] at hz'
    linarith [trim_neg_le_865d9076 n hn hnEven zeta hzeta_pos hzeta_lt z]
  let kids := (List.ofFn (fun j : Fin V.length => j)).filter
    (fun j => decide (i ∈ (V.get j).parents))
  have hnode (j : Fin V.length) : node j.val = V.get j := by
    exact List.getD_eq_getElem V _ j.isLt
  have hKids (j : Fin V.length) : j ∈ kids ↔ j.val ∈ I := by
    change j ∈ kids ↔ j.val ∈ (Finset.range V.length).filter _
    rw [Finset.mem_filter, Finset.mem_range, hnode]
    simp [kids, List.mem_filter, List.mem_ofFn, j.isLt]
  have hIndex (u : ℕ) (hu : u ∈ I) : ∃ j : Fin V.length, j ∈ kids ∧ j.val = u := by
    have hlt : u < V.length := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
    exact ⟨⟨u, hlt⟩, (hKids ⟨u, hlt⟩).2 hu, rfl⟩
  have hLabel (u : ℕ) (hu : u ∈ I) : (node u).label ∈ F := by
    obtain ⟨j, _, rfl⟩ := hIndex u hu
    rw [hnode]
    exact hLabels _ (List.getElem_mem j.isLt)
  let labels := kids.map (fun j => (V.get j).label)
  let score := fun (w : T311Sample A n) (j : Fin V.length) =>
    t311Discrepancy D C delta zeta w (V.get j).label labels
  have hFold (w : T311Sample A n) (l : List (Fin V.length)) (a : Fin V.length) :
      let b := l.foldl (fun best j => if score w j < score w best then j else best) a
      b ∈ a :: l ∧ ∀ j ∈ a :: l, score w b ≤ score w j := by
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      by_cases h : score w x < score w a
      · rw [if_pos h]
        obtain ⟨hb, hmin⟩ := ih x
        refine ⟨List.mem_cons.mpr (Or.inr hb), ?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (hmin x (by simp)).trans h.le
        · exact hmin j hj
      · rw [if_neg h]
        obtain ⟨hb, hmin⟩ := ih a
        refine ⟨?_, ?_⟩
        · rcases List.mem_cons.mp hb with hb | hb
          · exact List.mem_cons.mpr (Or.inl hb)
          · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hb)))
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hmin j (by simp)
          rcases List.mem_cons.mp hj with rfl | hj
          · exact (hmin a (by simp)).trans (le_of_not_gt h)
          · exact hmin j (List.mem_cons.mpr (Or.inr hj))
  have hSelect (w : T311Sample A n) : ∃ b ∈ kids, b.val = q w ∧
      ∀ j ∈ kids, score w b ≤ score w j := by
    obtain ⟨j, hj, _⟩ := hIndex v hv
    let choose : List (Fin V.length) → ℕ := fun l => match l with
      | [] => 0
      | a :: l => (l.foldl (fun best j => if score w j < score w best then j else best) a).val
    have hq : q w = choose kids := rfl
    cases hk : kids with
    | nil => simp [hk] at hj
    | cons a l =>
      rw [hk] at hq
      exact ⟨_, (hFold w l a).1, hq.symm, (hFold w l a).2⟩
  have hNorm (f g : A → ℝ) (hf : MemLp f 2 PX) (hg : MemLp g 2 PX) :
      D f g = ‖hf.toLp f - hg.toLp g‖ := by
    rw [← hf.toLp_sub hg, Lp.norm_toLp,
      (hf.sub hg).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    have hint : (∫ x, ‖(f - g) x‖ ^ ((2 : ℝ≥0∞).toReal) ∂PX) =
        ∫ x, (f x - g x) ^ (2 : ℕ) ∂PX := by
      congr 1
      funext x
      rw [ENNReal.toReal_ofNat, ← Nat.cast_ofNat (R := ℝ) (n := 2), Real.rpow_natCast]
      change ‖f x - g x‖ ^ (2 : ℕ) = _
      rw [Real.norm_eq_abs, sq_abs]
    rw [hint, ENNReal.toReal_ofNat]
    change √(∫ x, (f x - g x) ^ (2 : ℕ) ∂PX) = _
    rw [Real.sqrt_eq_rpow, one_div]
    exact (ENNReal.toReal_ofReal (by positivity)).symm
  have hFar (u : ℕ) (hu : u ∈ I)
      (hbad : (C + 1) * delta ≤ D (node u).label fStar) :
      C * delta ≤ D (node u).label (node v).label := by
    have huL := (hF _ (hLabel u hu)).2
    have hvL := (hF _ (hLabel v hv)).2
    have hsL := (hF _ hfStar).2
    have htri : D (node u).label fStar ≤
        D (node u).label (node v).label + D (node v).label fStar := by
      rw [hNorm _ _ huL hsL, hNorm _ _ huL hvL, hNorm _ _ hvL hsL]
      calc
        _ = ‖(huL.toLp _ - hvL.toLp _) + (hvL.toLp _ - hsL.toLp _)‖ := by
          congr 1
          abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hDiscZero (w : T311Sample A n) (f : A → ℝ) (l : List (A → ℝ))
      (h : ∀ g ∈ l, ¬ (C * delta ≤ D f g ∧ T311Dominated D zeta w f g)) :
      t311Discrepancy D C delta zeta w f l = 0 := by
    induction l with
    | nil => rfl
    | cons g gs ih =>
      unfold t311Discrepancy at ih ⊢
      rw [List.foldl_cons, if_neg (h g (by simp))]
      exact ih (fun k hk => h k (List.mem_cons.mpr (Or.inr hk)))
  have hDiscLower (w : T311Sample A n) (f g : A → ℝ) (l : List (A → ℝ))
      (hg : g ∈ l) (h : C * delta ≤ D f g ∧ T311Dominated D zeta w f g) :
      D f g ≤ t311Discrepancy D C delta zeta w f l := by
    let step : ℝ → (A → ℝ) → ℝ := fun a k =>
      if C * delta ≤ D f k ∧ T311Dominated D zeta w f k then max a (D f k) else a
    have hstep (a : ℝ) (k : A → ℝ) : a ≤ step a k := by
      dsimp only [step]
      split
      · exact le_max_left _ _
      · exact le_rfl
    have hacc (xs : List (A → ℝ)) (a : ℝ) : a ≤ xs.foldl step a := by
      induction xs generalizing a with
      | nil => exact le_rfl
      | cons k ks ih => exact (hstep a k).trans (ih (step a k))
    have hh (xs : List (A → ℝ)) (a : ℝ) (hm : g ∈ xs) : D f g ≤ xs.foldl step a := by
      induction xs generalizing a with
      | nil => simp at hm
      | cons k ks ih =>
        change D f g ≤ ks.foldl step (step a k)
        rcases List.mem_cons.mp hm with rfl | hm
        · have hle : D f g ≤ step a g := by
            dsimp only [step]
            rw [if_pos h]
            exact le_max_right _ _
          exact hle.trans (hacc ks (step a g))
        · exact ih _ hm
    exact hh l 0 hg
  let J := I.filter (fun u => C * delta ≤ D (node u).label (node v).label)
  let E := fun u : ℕ => {w : T311Sample A n |
    ¬ T311Dominated D zeta w (node u).label (node v).label}
  have hgood (w : T311Sample A n) (hw : w ∉ ⋃ u ∈ J, E u) :
      ¬ ((C + 1) * delta ≤ D (node (q w)).label fStar) := by
    intro hbad
    have hwin (u : ℕ) (hu : u ∈ I) (hd : C * delta ≤ D (node u).label (node v).label) :
        T311Dominated D zeta w (node u).label (node v).label := by
      by_contra hfail
      exact hw (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨hu, hd⟩, hfail⟩⟩)
    obtain ⟨a, ha, hav⟩ := hIndex v hv
    have haLabel : (V.get a).label = (node v).label := by rw [← hnode, hav]
    obtain ⟨b, hb, hbw, hmin⟩ := hSelect w
    have hbLabel : (V.get b).label = (node (q w)).label := by rw [← hnode, hbw]
    have hqI : q w ∈ I := hbw ▸ (hKids b).1 hb
    have hdist := hFar (q w) hqI hbad
    have hzero : score w a = 0 := by
      change t311Discrepancy D C delta zeta w (V.get a).label labels = 0
      rw [haLabel]
      apply hDiscZero
      intro g hg hdom
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [← hnode] at hdom
      have hd := hdom.1
      rw [hsym] at hd
      exact hOpp w _ _ (hwin j.val ((hKids j).1 hj) hd) hdom.2
    have hlower : D (node (q w)).label (node v).label ≤ score w b := by
      change _ ≤ t311Discrepancy D C delta zeta w (V.get b).label labels
      rw [hbLabel]
      apply hDiscLower
      · exact List.mem_map.mpr ⟨a, ha, haLabel⟩
      · exact ⟨hdist, hwin (q w) hqI hdist⟩
    have hle := hmin a ha
    linarith
  refine ⟨fun w => ?_, ?_⟩
  · obtain ⟨b, hb, hbw, _⟩ := hSelect w
    rw [← hbw]
    exact (hKids b).1 hb
  have hsub : {w : T311Sample A n | (C + 1) * delta ≤ D (node (q w)).label fStar} ⊆
      ⋃ u ∈ J, E u := by
    intro w hw
    by_contra hh
    exact hgood w hh hw
  calc
    _ ≤ ν (⋃ u ∈ J, E u) := measure_mono hsub
    _ ≤ ∑ u ∈ J, ν (E u) := measure_biUnion_finset_le J E
    _ ≤ ∑ _u ∈ I, ENNReal.ofReal r := by
      calc
        _ ≤ ∑ _u ∈ J, ENNReal.ofReal r := by
          apply Finset.sum_le_sum
          intro u hu
          obtain ⟨huI, huD⟩ := Finset.mem_filter.mp hu
          exact hPair u v huI hv hvNear huD
        _ ≤ _ := by
          have hJI : J ⊆ I := fun _ hu => (Finset.mem_filter.mp hu).1
          have hcard : J.card ≤ I.card := Finset.card_le_card hJI
          simp only [Finset.sum_const, nsmul_eq_mul]
          gcongr
    _ = ENNReal.ofReal ((I.card : ℝ) * r) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_natCast]
  /- @proof-region region.target-node.session.3031187af9319eee end -/

end Statlib.Imported

