import Lean
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Vocabulary
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.Base
import ProverJobs.job_40774991_8031_4d53_b4c5_0158325368a5.ProvedNodes.Node_525414090_3ae8f67a_e001dc78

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
theorem stopped_tree_construction_ed3fa270 : ∀ (p : ℕ) (X : Set (EuclideanSpace ℝ (Fin p))) (hX : MeasurableSet X)
    (PX : Measure (T311X X)) [IsProbabilityMeasure PX]
    (F : Set (T311X X → ℝ)) (hStar : T311Star F)
    (hF : ∀ (f : T311X X → ℝ), f ∈ F → Measurable f ∧ MemLp f 2 PX)
    (d : ℝ) (hd : IsLUB {s : ℝ | ∃ (f g : T311X X → ℝ),
      f ∈ F ∧ g ∈ F ∧ s = t311Dist PX f g} d)
    (root : T311X X → ℝ) (hroot : root ∈ F)
    (a L sigma c : ℝ) (ha : 0 < a) (hL : 0 < L) (hsigma : 0 < sigma)
    (hc : 8 ≤ c) (n : ℕ) (hn : 0 < n),
    let D := t311Dist PX
    let r := t311Radius d
    let eta := t311Eta d c a L sigma
    let M (j : ℕ) := t311LocalPacking D F (r j) (2 * c)
    let J := t311Stop D F d c a L sigma n
    1 ≤ J ∧
      (∃ G : T311Tree (T311X X), T311IsPrunedTree D F d c root J G) ∧
      (d = 0 → J = 1) ∧
      (∀ (j : ℕ), 2 ≤ j → j ≤ J →
        0 < d ∧ ∃ m : ℕ, 0 < m ∧ M j = (m : ℕ∞) ∧
          max (4 * Real.log (m : ℝ)) (Real.log 2) < (n : ℝ) * eta j ^ (2 : ℕ)) := by
  /- @proof-region region.target-node.session.a81c8310c76f8d5c begin -/
  classical
  intro p X hX PX inst F hStar hF d hd root hroot a L sigma c ha hL hsigma hc n hn
  dsimp only
  let D := t311Dist PX
  let r := t311Radius d
  let eta := t311Eta d c a L sigma
  let M (j : ℕ) := t311LocalPacking D F (r j) (2 * c)
  let S : Set ℕ := {1} ∪ {j | 1 ≤ j ∧
    max ((4 : EReal) * (M j).toENNReal.log) (↑(Real.log 2) : EReal) <
      (↑((n : ℝ) * eta j ^ (2 : ℕ)) : EReal)}
  let J := sSup S
  change 1 ≤ J ∧ (∃ G : T311Tree (T311X X), T311IsPrunedTree D F d c root J G) ∧
    (d = 0 → J = 1) ∧ (∀ j : ℕ, 2 ≤ j → j ≤ J →
      0 < d ∧ ∃ m : ℕ, 0 < m ∧ M j = (m : ℕ∞) ∧
        max (4 * Real.log (m : ℝ)) (Real.log 2) < (n : ℝ) * eta j ^ (2 : ℕ))
  have hcpos : 0 < c := by linarith
  have hself (u : T311X X → ℝ) : D u u = 0 := by simp [D, t311Dist]
  have hd0 : 0 ≤ d := by
    apply hd.1
    exact ⟨root, root, hroot, hroot, (hself root).symm⟩
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htestLog {j : ℕ} (hj : j ∈ S) (hj1 : j ≠ 1) :
      Real.log 2 < (n : ℝ) * eta j ^ (2 : ℕ) := by
    rcases hj with hj | hj
    · exact (hj1 hj).elim
    exact EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hj.2)
  have hlim : Filter.Tendsto (fun k : ℕ => (n : ℝ) * eta (k + 1) ^ (2 : ℕ))
      Filter.atTop (nhds 0) := by
    let C := Real.sqrt (a / (L + sigma ^ (2 : ℕ))) * (2 * d / c)
    have hform (k : ℕ) : eta (k + 1) = C * ((2 : ℝ)⁻¹) ^ k := by
      simp only [eta, t311Eta, t311Delta, t311Radius, Nat.add_sub_cancel, inv_pow, C,
        div_eq_mul_inv]
      ring
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    simp only [hform]
    simpa using (((hp.const_mul C).pow 2).const_mul (n : ℝ))
  have hS1 : 1 ∈ S := Or.inl rfl
  have hSBdd : BddAbove S := by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually_lt_const hlog)
    refine ⟨max 1 K, ?_⟩
    intro j hj
    by_contra! hlarge
    have hj1 : j ≠ 1 := by omega
    have htail := hK (j - 1) (by omega)
    have hindex : j - 1 + 1 = j := by omega
    rw [hindex] at htail
    exact (not_lt_of_ge htail.le) (htestLog hj hj1)
  have hJ1 : 1 ≤ J := le_csSup hSBdd hS1
  have hJS : J ∈ S := Nat.sSup_mem ⟨1, hS1⟩ hSBdd
  have hzero (hz : d = 0) : J = 1 := by
    by_contra hne
    have ht := htestLog hJS hne
    simp [eta, t311Eta, t311Delta, t311Radius, hz] at ht
    exact (not_lt_of_ge hlog.le) ht
  have hcard {u : T311X X → ℝ} (hu : u ∈ F) {j : ℕ}
      {P : Finset (T311X X → ℝ)}
      (hP : T311Packing D (t311Ball D F u (r j)) (r j / (2 * c)) P) :
      (P.card : ℕ∞) ≤ M j := by
    let packSup (v : {f : T311X X → ℝ // f ∈ F}) : ℕ∞ :=
      ⨆ Q : {Q : Finset (T311X X → ℝ) //
        T311Packing D (t311Ball D F v.val (r j)) (r j / (2 * c)) Q}, (Q.val.card : ℕ∞)
    have hp' : (P.card : ℕ∞) ≤ packSup ⟨u, hu⟩ := by
      dsimp only [packSup]
      exact le_iSup (fun Q : {Q : Finset (T311X X → ℝ) //
        T311Packing D (t311Ball D F u (r j)) (r j / (2 * c)) Q} => (Q.val.card : ℕ∞)) ⟨P, hP⟩
    exact hp'.trans (le_iSup packSup ⟨u, hu⟩)
  have hr0 (j : ℕ) : 0 ≤ r j := by
    dsimp [r, t311Radius]
    positivity
  have hM1 (j : ℕ) : (1 : ℕ∞) ≤ M j := by
    have hp : T311Packing D (t311Ball D F root (r j)) (r j / (2 * c)) {root} := by
      constructor
      · intro v hv
        have hv' : v = root := by simpa using hv
        subst v
        exact ⟨hroot, (hself root).trans_le (hr0 j)⟩
      · intro f g hf hg hfg
        have hf' : f = root := by simpa using hf
        have hg' : g = root := by simpa using hg
        exact (hfg (hf'.trans hg'.symm)).elim
    simpa using hcard hroot hp
  have hfinite (x : ℕ∞) (hx : x ≠ ⊤) : ∃ m : ℕ, x = (m : ℕ∞) := by
    change WithTop ℕ at x
    cases x with
    | top => exact (hx rfl).elim
    | coe m => exact ⟨m, rfl⟩
  have hlevels (j : ℕ) (hj2 : 2 ≤ j) (hjJ : j ≤ J) :
      0 < d ∧ ∃ m : ℕ, 0 < m ∧ M j = (m : ℕ∞) ∧
        max (4 * Real.log (m : ℝ)) (Real.log 2) < (n : ℝ) * eta j ^ (2 : ℕ) := by
    have hJne : J ≠ 1 := by omega
    have hdpos : 0 < d := lt_of_le_of_ne hd0 (fun h => hJne (hzero h.symm))
    have ht : max ((4 : EReal) * (M J).toENNReal.log) (↑(Real.log 2) : EReal) <
        (↑((n : ℝ) * eta J ^ (2 : ℕ)) : EReal) := by
      rcases hJS with h | h
      · exact (hJne h).elim
      · exact h.2
    have h4 : (4 : EReal) = ((4 : ℝ) : EReal) := (EReal.coe_natCast (n := 4)).symm
    have htop : M J ≠ ⊤ := by
      intro heq
      rw [heq, ENat.toENNReal_top, ENNReal.log_top,
        EReal.mul_top_of_pos (h4.symm ▸ EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 4)),
        top_sup_eq] at ht
      exact not_lt_of_ge le_top ht
    have hrJ : 0 < r J := by dsimp [r, t311Radius]; positivity
    have hrle : r J ≤ r j := by
      dsimp [r, t311Radius]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hMle : M j ≤ M J :=
      statopia_math_node_525414090_3ae8f67a p X hX PX F hStar hF (2 * c) (r J) (r j)
        (by positivity) hrJ hrle
    obtain ⟨b, hb⟩ := hfinite (M J) htop
    obtain ⟨m, hm⟩ := hfinite (M j) (fun heq => htop (top_le_iff.mp (heq ▸ hMle)))
    have hmpos : 0 < m := ENat.coe_le_coe.mp (hm ▸ hM1 j)
    have hbpos : 0 < b := ENat.coe_le_coe.mp (hb ▸ hM1 J)
    have hmb : m ≤ b := ENat.coe_le_coe.mp (hm ▸ hb ▸ hMle)
    have hbm : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hbpos
    have hblog : (M J).toENNReal.log = (↑(Real.log (b : ℝ)) : EReal) := by
      rw [hb, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos hbm]
    have ht4 := (le_max_left ((4 : EReal) * (M J).toENNReal.log)
      (↑(Real.log 2) : EReal)).trans_lt ht
    rw [hblog, h4, ← EReal.coe_mul] at ht4
    have ht4' := EReal.coe_lt_coe_iff.mp ht4
    have hlogle : Real.log (m : ℝ) ≤ Real.log (b : ℝ) := by
      exact Real.strictMonoOn_log.monotoneOn (by change (0 : ℝ) < (m : ℝ); exact_mod_cast hmpos)
        hbm (by exact_mod_cast hmb)
    have heta0 : 0 ≤ eta J := by
      change 0 ≤ Real.sqrt (a / (L + sigma ^ (2 : ℕ))) * (r J / c)
      positivity
    have hetale : eta J ≤ eta j := by
      change Real.sqrt (a / (L + sigma ^ (2 : ℕ))) * (r J / c) ≤
        Real.sqrt (a / (L + sigma ^ (2 : ℕ))) * (r j / c)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrle hcpos.le) (by positivity)
    have hscale : (n : ℝ) * eta J ^ (2 : ℕ) ≤ (n : ℝ) * eta j ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ heta0 hetale _) (by positivity)
    refine ⟨hdpos, m, hmpos, hm, max_lt ?_ ((htestLog hJS hJne).trans_le hscale)⟩
    exact ((mul_le_mul_of_nonneg_left hlogle (by norm_num : (0 : ℝ) ≤ 4)).trans_lt ht4').trans_le hscale
  refine ⟨hJ1, ?_, hzero, hlevels⟩
  let A := T311X X
  have hrchild (k : ℕ) : r (k + 2) = d / (2 : ℝ) ^ k := by
    have hi : k + 2 - 1 = k + 1 := by omega
    simp only [r, t311Radius, hi, pow_succ]
    have hp : (2 : ℝ) ^ k ≠ 0 := by positivity
    field_simp
  have hsep (k : ℕ) : r (k + 2) / (2 * c) ≤ t311Separation d c k := by
    rw [hrchild, t311Separation]
    split
    · rename_i hk
      subst k
      simp only [pow_zero, div_one]
      exact div_le_div_of_nonneg_left hd0 hcpos (by linarith)
    · apply le_of_eq
      rw [pow_succ]
      ring
  have hpack (k : ℕ) (hk : k + 1 < J) (u : A → ℝ) (hu : u ∈ F) :
      ∃ pack : List (A → ℝ), T311MaximalPacking D
        (t311Ball D F u (d / (2 : ℝ) ^ k)) (t311Separation d c k) pack := by
    let B := t311Ball D F u (d / (2 : ℝ) ^ k)
    let s := t311Separation d c k
    obtain ⟨_, m, _, hm, _⟩ := hlevels (k + 2) (by omega) (by omega)
    let C : Set ℕ := {b | ∃ Q : Finset (A → ℝ), T311Packing D B s Q ∧ Q.card = b}
    have hC0 : 0 ∈ C := by
      refine ⟨∅, ⟨?_, ?_⟩, rfl⟩
      · simp
      · simp
    have hCb : BddAbove C := by
      refine ⟨m, ?_⟩
      intro b hb
      obtain ⟨Q, hQ, rfl⟩ := hb
      have hQ' : T311Packing D (t311Ball D F u (r (k + 2))) (r (k + 2) / (2 * c)) Q := by
        refine ⟨?_, fun f g hf hg hfg => (hsep k).trans (hQ.2 f g hf hg hfg)⟩
        rw [hrchild]
        exact hQ.1
      exact ENat.coe_le_coe.mp (hm ▸ hcard hu hQ')
    have hmax := Nat.sSup_mem ⟨0, hC0⟩ hCb
    obtain ⟨P, hP, hPc⟩ := hmax
    refine ⟨P.toList, P.nodup_toList, ?_⟩
    rw [Finset.toList_toFinset]
    refine ⟨hP, fun Q hQ hPQ => (Finset.eq_of_subset_of_card_le hPQ ?_).symm⟩
    rw [hPc]
    exact le_csSup hCb (show Q.card ∈ C from ⟨Q, hQ, rfl⟩)
  let Valid (l : List (T311Node A)) := ∀ u ∈ l, u.label ∈ F
  have hmerge (s : ℝ) (z : ℕ × (A → ℝ)) (hz : z.2 ∈ F)
      (l : List (T311Node A)) (hl : Valid l) : Valid (t311Merge D s z l) := by
    induction l with
    | nil => simpa [t311Merge, Valid] using hz
    | cons u us ih =>
      have hu := hl u (by simp)
      have hus : Valid us := fun v hv => hl v (by simp [hv])
      simp only [t311Merge]
      split
      · split <;> simpa [Valid, hu] using hus
      · have ht := ih hus
        simpa [Valid, hu] using ht
  have hfold (s : ℝ) (order : List (ℕ × (A → ℝ))) (hor : ∀ z ∈ order, z.2 ∈ F)
      (l : List (T311Node A)) (hl : Valid l) :
      Valid (order.foldl (fun acc z => t311Merge D s z acc) l) := by
    induction order generalizing l with
    | nil => exact hl
    | cons z zs ih =>
      rw [List.foldl_cons]
      exact ih (fun w hw => hor w (by simp [hw])) _ (hmerge s z (hor z (by simp)) l hl)
  let Good := {l : List (T311Node A) // Valid l}
  let packs (k : ℕ) (hk : k + 1 < J) (l : Good) (i : Fin l.val.length) :=
    (hpack k hk (l.val.get i).label (l.property _ (by simp))).choose
  have hpacks (k : ℕ) (hk : k + 1 < J) (l : Good) (i : Fin l.val.length) :
      T311MaximalPacking D (t311Ball D F (l.val.get i).label (d / (2 : ℝ) ^ k))
        (t311Separation d c k) (packs k hk l i) :=
    (hpack k hk (l.val.get i).label (l.property _ (by simp))).choose_spec
  let order (k : ℕ) (hk : k + 1 < J) (l : Good) :=
    (List.ofFn (packs k hk l)).zipIdx.flatMap (fun entry => entry.1.map (fun f => (entry.2, f)))
  have horder (k : ℕ) (hk : k + 1 < J) (l : Good) (z : ℕ × (A → ℝ))
      (hz : z ∈ order k hk l) : z.2 ∈ F := by
    obtain ⟨⟨P, i⟩, hi, hP⟩ := List.mem_flatMap.mp hz
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hP
    have hi' := List.mem_zipIdx hi
    have hmem : P ∈ List.ofFn (packs k hk l) := by
      rw [hi'.2.2]
      simp
    obtain ⟨idx, he⟩ := List.mem_ofFn.mp hmem
    have ht := hpacks k hk l idx
    have hf' : f ∈ (packs k hk l idx).toFinset := by simpa [he] using hf
    exact (ht.2.1.1 hf').1
  let next (k : ℕ) (hk : k + 1 < J) (l : Good) : Good :=
    ⟨if k = 0 then (order k hk l).map (fun z => ⟨z.2, [z.1]⟩)
      else (order k hk l).foldl (fun acc z => t311Merge D (t311Separation d c k) z acc) [], by
      split
      · intro u hu
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hu
        exact horder k hk l z hz
      · exact hfold _ _ (horder k hk l) [] (by simp [Valid])⟩
  let levels : ℕ → Good := Nat.rec ⟨[⟨root, []⟩], by simpa [Valid] using hroot⟩
    (fun k l => if hk : k + 1 < J then next k hk l else ⟨[], by simp [Valid]⟩)
  refine ⟨fun k => (levels k).val, rfl, ?_⟩
  intro k hk
  refine ⟨packs k hk (levels k), order k hk (levels k), hpacks k hk (levels k), .refl _, ?_⟩
  change (levels (k + 1)).val = _
  have hsucc : levels (k + 1) = next k hk (levels k) := by
    dsimp only [levels, Nat.rec]
    rw [dif_pos hk]
  rw [hsucc]
  /- @proof-region region.target-node.session.a81c8310c76f8d5c end -/

end Statlib.Imported

