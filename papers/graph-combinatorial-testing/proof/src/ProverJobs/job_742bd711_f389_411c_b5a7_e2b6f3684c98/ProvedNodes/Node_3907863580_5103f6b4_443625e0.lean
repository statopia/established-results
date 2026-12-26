import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base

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
theorem clique_ram_midpoint_tests_5103f6b4 : ∀ (k : ℕ → ℕ) (mu : ℕ → ℝ)
    (hk : ∀ m : ℕ, 2 ≤ m → 1 ≤ k m ∧ k m ≤ m)
    (hmu : CliquePositiveSequence mu)
    (outlierMode : Bool),
    let test : CliqueTestSeq := by
      classical
      exact fun (m : ℕ) (y : CliqueObs m) =>
        if 2 ≤ m then
          if outlierMode then
            decide (∃ e : CliqueEdge m, mu m / 2 < y e)
          else
            decide (mu m * ((k m).choose 2 : ℝ) / 2 < ∑ e : CliqueEdge m, y e)
        else false
    ∃ (program : Array CliqueRAMInstr) (C : ℕ), 0 < C ∧
      ∀ (m : ℕ), 2 ≤ m → ∀ y : CliqueObs m,
        ∃ time : ℕ, time ≤ C * m.choose 2 ∧
          ((cliqueRAMStep program)^[time] (cliqueRAMInit (k m) (mu m) y)).output =
            some (test m y) := by
  /- @proof-region region.target-node.session.93ef340b0454a02f begin -/
  classical
  intro k mu hk hmu mode
  dsimp only
  have layout : ∀ (m : ℕ) (hm : 2 ≤ m) (y : CliqueObs m) (N : ℕ), m * m ≤ N →
      let f := fun r : ℕ => (cliqueRAMInit (k m) (mu m) y).reg (r + 3)
      (∑ r ∈ Finset.range N, f r) = (∑ e : CliqueEdge m, y e) ∧
        ∀ t : ℝ, 0 ≤ t → ((∃ r < N, t < f r) ↔ ∃ e : CliqueEdge m, t < y e) := by
    intro m hm y N hN f
    have hm0 : 0 < m := by omega
    let code := fun e : CliqueEdge m => m * e.val.1.val + e.val.2.val
    have decode (e : CliqueEdge m) : code e / m = e.val.1.val ∧ code e % m = e.val.2.val := by
      dsimp [code]
      rw [Nat.mul_add_div hm0, Nat.mul_add_mod, Nat.div_eq_of_lt e.val.2.isLt, Nat.mod_eq_of_lt e.val.2.isLt, Nat.add_zero]
      exact ⟨rfl, rfl⟩
    have hcode (e : CliqueEdge m) : code e < N := by
      apply lt_of_lt_of_le _ hN
      apply (Nat.div_lt_iff_lt_mul hm0).1
      rw [(decode e).1]
      exact e.val.1.isLt
    have expand (r : ℕ) : f r =
      if hi : r / m < m then
        if hj : r % m < m then
          if hij : r / m < r % m then y ⟨(⟨r / m, hi⟩, ⟨r % m, hj⟩), hij⟩ else 0
        else 0
      else 0 := by
      dsimp [f, cliqueRAMInit]
      have h0 : r + 3 ≠ 0 := by omega
      have h1 : r + 3 ≠ 1 := by omega
      have h2 : r + 3 ≠ 2 := by omega
      simp [h0, h1, h2]
    have hf (e : CliqueEdge m) : f (code e) = y e := by
      rw [expand, (decode e).1, (decode e).2]
      simp [e.val.1.isLt, e.val.2.isLt, e.property]
    have classified (r : ℕ) : (∃ e : CliqueEdge m, code e = r) ∨ f r = 0 := by
      by_cases hi : r / m < m
      · by_cases hij : r / m < r % m
        · exact Or.inl ⟨⟨(⟨_, hi⟩, ⟨_, Nat.mod_lt _ hm0⟩), hij⟩, Nat.div_add_mod r m⟩
        · exact Or.inr (by rw [expand]; simp [hi, Nat.mod_lt _ hm0, hij])
      · exact Or.inr (by rw [expand]; simp [hi])
    constructor
    · let p := fun r => ∃ e : CliqueEdge m, code e = r
      have hb : (∑ e : CliqueEdge m, y e) = ∑ r ∈ (Finset.range N).filter p, f r := by
        apply Finset.sum_bij (fun e _ => code e)
        · intro e _
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hcode e), e, rfl⟩
        · intro a _ b _ hab
          apply Subtype.ext
          apply Prod.ext <;> apply Fin.ext
          · exact (decode a).1.symm.trans ((congrArg (· / m) hab).trans (decode b).1)
          · exact (decode a).2.symm.trans ((congrArg (· % m) hab).trans (decode b).2)
        · intro r hr
          obtain ⟨e, he⟩ := (Finset.mem_filter.mp hr).2
          exact ⟨e, Finset.mem_univ _, he⟩
        · intro e _
          exact (hf e).symm
      rw [hb, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hp : p r
      · exact (if_pos hp).symm
      · have hz := (classified r).resolve_left hp
        rw [if_neg hp, hz]
    · intro t ht
      constructor
      · rintro ⟨r, _, hr⟩
        rcases classified r with ⟨e, he⟩ | hz
        · exact ⟨e, by simpa [← he, hf] using hr⟩
        · rw [hz] at hr
          exact (not_lt_of_ge ht hr).elim
      · rintro ⟨e, he⟩
        exact ⟨code e, hcode e, by rwa [hf]⟩
  have time_bound (m : ℕ) (hm : 2 ≤ m) : 30 + 6 * (m * m) ≤ 54 * m.choose 2 := by
    have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hp : 0 ≤ ((m : ℝ) - 2) * ((m : ℝ) + 5) :=
      mul_nonneg (by linarith) (by linarith)
    have hr : (30 : ℝ) + 6 * ((m : ℝ) * (m : ℝ)) ≤ 54 * (m.choose 2 : ℝ) := by
      rw [Nat.cast_choose_two]
      nlinarith
    exact_mod_cast hr
  let prog : Array CliqueRAMInstr := #[
    if mode then .const 3 2 else .copy 3 3,
    if mode then .div 2 2 3 else .copy 3 3,
    if mode then .branchLE 4 2 3 24 else .add 3 3 4,
    if mode then .branchLE 5 2 4 24 else .add 3 3 5,
    if mode then .branchLE 6 2 5 24 else .add 3 3 6,
    if mode then .branchLE 7 2 6 24 else .add 3 3 7,
    if mode then .branchLE 8 2 7 24 else .add 3 3 8,
    .const 4 1, .const 5 2, .const 6 3, .const 7 9, .mul 0 0 0, .add 0 0 6,
    if mode then .jump 18 else .sub 8 1 4,
    .mul 1 1 8, .mul 2 2 1, .div 2 2 5, .div 2 2 5,
    .branchLE 0 7 23 19, .load 8 7,
    if mode then .branchLE 8 2 21 24 else .add 3 3 8,
    .add 7 7 4, .jump 18,
    if mode then .jump 25 else .branchLE 3 2 25 24,
    .halt true, .halt false]
  let step := cliqueRAMStep prog
  let S := fun (pc : ℕ) (reg : ℕ → ℝ) => CliqueRAMState.mk pc reg none
  let U := fun (reg : ℕ → ℝ) (dst : ℕ) (val : ℝ) => Function.update reg dst val
  have run18 (r : ℕ → ℝ) : step (S 18 r) = S (if r 0 ≤ r 7 then 23 else 19) r := by
    have hp : prog[18]? = some (.branchLE 0 7 23 19) := rfl
    simp [step, cliqueRAMStep, S, hp]
  have run19 (r : ℕ → ℝ) (a : ℕ) (ha : r 7 = (a : ℝ)) :
      step (S 19 r) = S 20 (U r 8 (r a)) := by
    have hp : prog[19]? = some (.load 8 7) := rfl
    simp [step, cliqueRAMStep, S, hp, U, ha, cliqueRAMAddress, Nat.floor_natCast]
  have run20 (r : ℕ → ℝ) : step (S 20 r) =
      if mode then S (if r 8 ≤ r 2 then 21 else 24) r else S 21 (U r 3 (r 3 + r 8)) := by
    have hp : prog[20]? = some (if mode then .branchLE 8 2 21 24 else .add 3 3 8) := rfl
    by_cases hb : mode <;> simp [step, cliqueRAMStep, S, hp, U, hb]
  have run21 (r : ℕ → ℝ) : step (S 21 r) = S 22 (U r 7 (r 7 + r 4)) := by
    have hp : prog[21]? = some (.add 7 7 4) := rfl
    simp [step, cliqueRAMStep, S, hp, U]
  have run22 (r : ℕ → ℝ) : step (S 22 r) = S 18 r := by
    have hp : prog[22]? = some (.jump 18) := rfl
    simp [step, cliqueRAMStep, S, hp]
  have run23 (r : ℕ → ℝ) : step (S 23 r) =
      S (if mode then 25 else if r 3 ≤ r 2 then 25 else 24) r := by
    have hp : prog[23]? = some (if mode then .jump 25 else .branchLE 3 2 25 24) := rfl
    by_cases hb : mode <;> simp [step, cliqueRAMStep, S, hp, hb]
  have runH (r : ℕ → ℝ) (b : Bool) : (step (S (if b then 24 else 25) r)).output = some b := by
    cases b
    · have hp : prog[25]? = some (.halt false) := rfl
      simp [step, cliqueRAMStep, S, hp]
    · have hp : prog[24]? = some (.halt true) := rfl
      simp [step, cliqueRAMStep, S, hp]
  refine ⟨prog, 54, by decide, ?_⟩
  intro m hm y
  let init := cliqueRAMInit (k m) (mu m) y
  let f := fun a : ℕ => init.reg (a + 3)
  let n := m * m - 6
  let N := 6 + n
  have hn : m * m ≤ N := by dsimp [N, n]; omega
  have h0 : f 0 = 0 := by simp [f, init, cliqueRAMInit]
  let T := if mode then mu m / 2 else mu m * ((k m).choose 2 : ℝ) / 2
  have outputs := layout m hm y N hn
  change (∑ a ∈ Finset.range N, f a) = (∑ e : CliqueEdge m, y e) ∧
    ∀ t : ℝ, 0 ≤ t → ((∃ a < N, t < f a) ↔ ∃ e : CliqueEdge m, t < y e) at outputs
  let verdict := fun (j : ℕ) (a : ℝ) =>
    if mode then decide (∃ i < j, T < f i) else decide (T < a)
  have finalVerdict : verdict N (∑ a ∈ Finset.range N, f a) =
      (if 2 ≤ m then if mode then decide (∃ e : CliqueEdge m, mu m / 2 < y e)
        else decide (mu m * ((k m).choose 2 : ℝ) / 2 < ∑ e : CliqueEdge m, y e) else false) := by
    cases mode
    · simp [verdict, T, hm, outputs.1]
    · have he := outputs.2 (mu m / 2) (by have := hmu m hm; linarith)
      simp [verdict, T, hm, he]
  let good := fun (j : ℕ) (r : ℕ → ℝ) =>
    r 0 = ((m * m + 3 : ℕ) : ℝ) ∧ r 7 = ((j + 3 : ℕ) : ℝ) ∧ r 4 = 1 ∧ r 2 = T ∧
      (∀ a : ℕ, 9 ≤ a → r a = init.reg a) ∧
      (if mode then ∀ i < j, f i ≤ T else r 3 = ∑ i ∈ Finset.range j, f i)
  have loop (d : ℕ) : ∀ (j : ℕ) (r : ℕ → ℝ), 6 ≤ j → j + d = N → good j r →
      ∃ l : ℕ, l ≤ 5 * d + 3 ∧
        (step^[l] (S 18 r)).output = some (verdict N (∑ i ∈ Finset.range N, f i)) := by
    induction d with
    | zero =>
      intro j r hj hjN hg
      have heq : j = N := by omega
      subst j
      rcases hg with ⟨hend, hcur, _, hT, _, hpref⟩
      have hstop : r 0 ≤ r 7 := by rw [hend, hcur, Nat.cast_le]; omega
      refine ⟨3, by omega, ?_⟩
      change (step (step (step (S 18 r)))).output = _
      rw [run18, if_pos hstop, run23]
      by_cases hb : mode
      · have hh : ∀ i < N, f i ≤ T := by simpa [hb] using hpref
        have hno : ¬∃ i < N, T < f i := by rintro ⟨i, hi, hlt⟩; exact (not_lt_of_ge (hh i hi)) hlt
        simpa [hb, verdict, hno] using runH r false
      · have hsum : r 3 = ∑ i ∈ Finset.range N, f i := by simpa [hb] using hpref
        by_cases hc : r 3 ≤ r 2
        · have ht : ¬ T < ∑ i ∈ Finset.range N, f i := by rw [← hsum, ← hT]; exact not_lt_of_ge hc
          simpa [hb, verdict, hc, ht] using runH r false
        · have hlt : T < ∑ i ∈ Finset.range N, f i := by rw [← hsum, ← hT]; exact lt_of_not_ge hc
          simpa [hb, verdict, hc, hlt] using runH r true
    | succ d ih =>
      intro j r hj hjN hg
      rcases hg with ⟨hend, hcur, hone, hT, htail, hpref⟩
      have hlt : j < m * m := by dsimp [N, n] at hjN; omega
      have hgo : ¬ r 0 ≤ r 7 := by rw [hend, hcur, Nat.cast_le]; omega
      have hread : r (j + 3) = f j := htail _ (by omega)
      let q := U r 8 (f j)
      have hstep2 : step (step (S 18 r)) = S 20 q := by
        rw [run18, if_neg hgo, run19 r (j + 3) hcur, hread]
      have hq8 : q 8 = f j := by simp [q, U]
      have hq2 : q 2 = T := by simpa [q, U, Function.update_apply] using hT
      by_cases halt : mode = true ∧ T < f j
      · have hv : verdict N (∑ i ∈ Finset.range N, f i) = true := by
          have he : ∃ i < N, T < f i := ⟨j, by omega, halt.2⟩
          simp [verdict, halt.1, he]
        refine ⟨4, by omega, ?_⟩
        change (step (step (step (step (S 18 r))))).output = _
        rw [hstep2, run20, if_pos halt.1, hq8, hq2, if_neg (not_le_of_gt halt.2), hv]
        exact runH q true
      · let w := if mode then q else U q 3 (q 3 + q 8)
        have hstep3 : step (S 20 q) = S 21 w := by
          rw [run20]
          by_cases hb : mode
          · have hc : f j ≤ T := le_of_not_gt (fun h => halt ⟨hb, h⟩)
            simp [w, hb, hq8, hq2, hc]
          · simp [w, hb]
        have hw (a : ℕ) (ha3 : a ≠ 3) (ha8 : a ≠ 8) : w a = r a := by
          by_cases hb : mode <;> simp [w, q, U, hb, ha3, ha8]
        let z := U w 7 (w 7 + w 4)
        have hz (a : ℕ) (ha3 : a ≠ 3) (ha7 : a ≠ 7) (ha8 : a ≠ 8) : z a = r a := by
          simpa [z, U, Function.update_apply, ha7] using hw a ha3 ha8
        have hstep5 : step^[5] (S 18 r) = S 18 z := by
          change step (step (step (step (step (S 18 r))))) = _
          rw [hstep2, hstep3, run21, run22]
        have hzgood : good (j + 1) z := by
          refine ⟨(hz 0 (by decide) (by decide) (by decide)).trans hend, ?_,
            (hz 4 (by decide) (by decide) (by decide)).trans hone,
            (hz 2 (by decide) (by decide) (by decide)).trans hT, ?_, ?_⟩
          · have h7 := hw 7 (by decide) (by decide)
            have h4 := hw 4 (by decide) (by decide)
            simp only [z, U, Function.update_self, h7, h4, hcur, hone, Nat.cast_add]
            norm_num <;> ring
          · intro a ha
            exact (hz a (by omega) (by omega) (by omega)).trans (htail a ha)
          · by_cases hb : mode
            · have hp : ∀ i < j, f i ≤ T := by simpa [hb] using hpref
              simp only [if_pos hb]
              intro i hi
              by_cases he : i < j
              · exact hp i he
              · have hij : i = j := by omega
                subst i
                exact le_of_not_gt (fun h => halt ⟨hb, h⟩)
            · have hp : r 3 = ∑ i ∈ Finset.range j, f i := by simpa [hb] using hpref
              simp [hb, z, w, q, U, hp, Finset.sum_range_succ]
        obtain ⟨l, hl, hout⟩ := ih (j + 1) z (by omega) (by omega) hzgood
        exact ⟨l + 5, by omega, by rwa [Function.iterate_add_apply, hstep5]⟩
  have hinit0 : init.reg 0 = (m : ℝ) := by simp [init, cliqueRAMInit]
  have hinit1 : init.reg 1 = (k m : ℝ) := by simp [init, cliqueRAMInit]
  have hinit2 : init.reg 2 = mu m := by simp [init, cliqueRAMInit]
  have hinit : init = S 0 init.reg := rfl
  let setup := fun (r : ℕ → ℝ) =>
    U (U (U (U (U r 4 1) 5 2) 6 3) 7 9) 0 (r 0 * r 0 + 3)
  have runSetup (r : ℕ → ℝ) : step^[6] (S 7 r) = S 13 (setup r) := by
    have p7 : prog[7]? = some (.const 4 1) := rfl
    have p8 : prog[8]? = some (.const 5 2) := rfl
    have p9 : prog[9]? = some (.const 6 3) := rfl
    have p10 : prog[10]? = some (.const 7 9) := rfl
    have p11 : prog[11]? = some (.mul 0 0 0) := rfl
    have p12 : prog[12]? = some (.add 0 0 6) := rfl
    change step (step (step (step (step (step (S 7 r)))))) = _
    simp [step, cliqueRAMStep, S, p7, p8, p9, p10, p11, p12, setup, U]
  let setupSum := fun (r : ℕ → ℝ) =>
    U (U (U r 8 (r 1 - 1)) 1 (r 1 * (r 1 - 1))) 2 (r 2 * (r 1 * (r 1 - 1)) / 2 / 2)
  have runSetupSum (r : ℕ → ℝ) (hb : ¬ mode) (h4 : r 4 = 1) (h5 : r 5 = 2) :
      step^[5] (S 13 r) = S 18 (setupSum r) := by
    have p13 : prog[13]? = some (if mode then .jump 18 else .sub 8 1 4) := rfl
    have p14 : prog[14]? = some (.mul 1 1 8) := rfl
    have p15 : prog[15]? = some (.mul 2 2 1) := rfl
    have p16 : prog[16]? = some (.div 2 2 5) := rfl
    have p17 : prog[17]? = some (.div 2 2 5) := rfl
    change step (step (step (step (step (S 13 r))))) = _
    simp [step, cliqueRAMStep, S, p13, p14, p15, p16, p17, hb, setupSum, U, h4, h5]
  have runSetupOut (r : ℕ → ℝ) (hb : mode) : step (S 13 r) = S 18 r := by
    have p13 : prog[13]? = some (if mode then .jump 18 else .sub 8 1 4) := rfl
    simp [step, cliqueRAMStep, S, p13, hb]
  let prefSum := fun (r : ℕ → ℝ) => ((((r 3 + r 4) + r 5) + r 6) + r 7) + r 8
  have runPrefSum (r : ℕ → ℝ) (hb : ¬ mode) :
      step^[7] (S 0 r) = S 7 (U r 3 (prefSum r)) := by
    have p0 : prog[0]? = some (if mode then .const 3 2 else .copy 3 3) := rfl
    have p1 : prog[1]? = some (if mode then .div 2 2 3 else .copy 3 3) := rfl
    have p2 : prog[2]? = some (if mode then .branchLE 4 2 3 24 else .add 3 3 4) := rfl
    have p3 : prog[3]? = some (if mode then .branchLE 5 2 4 24 else .add 3 3 5) := rfl
    have p4 : prog[4]? = some (if mode then .branchLE 6 2 5 24 else .add 3 3 6) := rfl
    have p5 : prog[5]? = some (if mode then .branchLE 7 2 6 24 else .add 3 3 7) := rfl
    have p6 : prog[6]? = some (if mode then .branchLE 8 2 7 24 else .add 3 3 8) := rfl
    change step (step (step (step (step (step (step (S 0 r))))))) = _
    simp [step, cliqueRAMStep, S, p0, p1, p2, p3, p4, p5, p6, hb, prefSum, U]
  let rO := U (U init.reg 3 2) 2 (mu m / 2)
  have runThresh (hb : mode) : step^[2] init = S 2 rO := by
    have p0 : prog[0]? = some (if mode then .const 3 2 else .copy 3 3) := rfl
    have p1 : prog[1]? = some (if mode then .div 2 2 3 else .copy 3 3) := rfl
    change step (step init) = _
    rw [hinit]
    simp [step, cliqueRAMStep, S, p0, p1, hb, rO, U, hinit2]
  rw [← finalVerdict]
  change ∃ time : ℕ, time ≤ 54 * m.choose 2 ∧
    (step^[time] init).output = some (verdict N (∑ i ∈ Finset.range N, f i))
  have finish (a : ℕ) (ha : a ≤ 18) (r : ℕ → ℝ) (hr : step^[a] init = S 18 r)
      (hg : good 6 r) : ∃ time : ℕ, time ≤ 54 * m.choose 2 ∧
        (step^[time] init).output = some (verdict N (∑ i ∈ Finset.range N, f i)) := by
    obtain ⟨l, hl, hout⟩ := loop n 6 r (by decide) rfl hg
    refine ⟨l + a, le_trans ?_ (time_bound m hm), ?_⟩
    · have : n ≤ m * m := Nat.sub_le _ _
      omega
    · rwa [Function.iterate_add_apply, hr]
  have setupEnd (r : ℕ → ℝ) (hr : r 0 = (m : ℝ)) :
      setup r 0 = ((m * m + 3 : ℕ) : ℝ) := by
    simp [setup, U, hr, Nat.cast_add, Nat.cast_mul]
  have setupTail (r : ℕ → ℝ) (a : ℕ) (ha : 9 ≤ a) : setup r a = r a := by
    have h : a ≠ 0 ∧ a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6 ∧ a ≠ 7 := by omega
    simp [setup, U, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  by_cases hb : mode
  · have hT : T = mu m / 2 := if_pos hb
    have runPrefOut (i : ℕ) (hi : i < 5) : step (S (2 + i) rO) =
        S (if f (i + 1) ≤ T then 2 + (i + 1) else 24) rO := by
      have hp : prog[2 + i]? = some (if mode then .branchLE (i + 4) 2 (2 + (i + 1)) 24
        else .add 3 3 (i + 4)) := by interval_cases i <;> rfl
      have hread : rO (i + 4) = f (i + 1) := by
        have h2 : i + 4 ≠ 2 := by omega
        have h3 : i + 4 ≠ 3 := by omega
        simp [rO, U, h2, h3, f]
      have hr2 : rO 2 = T := by simp [rO, U, hT]
      simp [step, cliqueRAMStep, S, hp, hb, hread, hr2]
    have scan (j : ℕ) (hj : j ≤ 5) :
        (step^[j] (S 2 rO) = S (2 + j) rO ∧ ∀ i < j, f (i + 1) ≤ T) ∨
          ∃ l : ℕ, l ≤ j + 1 ∧ (step^[l] (S 2 rO)).output = some true ∧ ∃ i < j, T < f (i + 1) := by
      induction j with
      | zero => exact Or.inl ⟨rfl, by omega⟩
      | succ j ih =>
        rcases ih (by omega) with ⟨hr, hprev⟩ | ⟨l, hl, hout, i, hi, hlt⟩
        · rw [Function.iterate_succ_apply', hr, runPrefOut j (by omega)]
          by_cases hc : f (j + 1) ≤ T
          · refine Or.inl ⟨by rw [if_pos hc], ?_⟩
            intro i hi
            by_cases he : i < j
            · exact hprev i he
            · have : i = j := by omega
              simpa [this] using hc
          · refine Or.inr ⟨(j + 1) + 1, by omega, ?_, j, by omega, lt_of_not_ge hc⟩
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hr, runPrefOut j (by omega), if_neg hc]
            exact runH rO true
        · exact Or.inr ⟨l, by omega, hout, i, by omega, hlt⟩
    rcases scan 5 (by decide) with ⟨hs, hall⟩ | ⟨l, hl, hout, i, hi, hlt⟩
    · let r := setup rO
      have ha : step^[5 + 2] init = S 7 rO := by rw [Function.iterate_add_apply, runThresh hb]; exact hs
      have hr : step^[1 + (6 + (5 + 2))] init = S 18 r := by
        rw [Function.iterate_add_apply, Function.iterate_add_apply, ha, runSetup]
        exact runSetupOut r hb
      apply finish 14 (by decide) r hr
      refine ⟨setupEnd rO (by simp [rO, U, hinit0]), ?_, ?_, ?_, ?_, ?_⟩
      · norm_num [r, setup, U]
      · simp [r, setup, U]
      · simp [r, setup, rO, U, hT]
      · intro a ha
        change setup rO a = init.reg a
        rw [setupTail rO a ha]
        have h2 : a ≠ 2 := by omega
        have h3 : a ≠ 3 := by omega
        simp [rO, U, h2, h3]
      · simp only [if_pos hb]
        intro i hi
        by_cases hz : i = 0
        · rw [hz, h0, hT]
          have := hmu m hm
          linarith
        · have he : i - 1 + 1 = i := by omega
          simpa [he] using hall (i - 1) (by omega)
    · have hex : ∃ j < N, T < f j := ⟨i + 1, by dsimp [N]; omega, hlt⟩
      refine ⟨l + 2, le_trans ?_ (time_bound m hm), ?_⟩
      · omega
      · rw [Function.iterate_add_apply, runThresh hb, hout]
        simp [verdict, hb, hex]
  · let r := U init.reg 3 (prefSum init.reg)
    let q := setup r
    let z := setupSum q
    have hs : step^[7] init = S 7 r := by rw [hinit]; exact runPrefSum _ hb
    have h4 : q 4 = 1 := by simp [q, setup, U]
    have h5 : q 5 = 2 := by simp [q, setup, U]
    have hr : step^[5 + (6 + 7)] init = S 18 z := by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, hs, runSetup]
      exact runSetupSum q hb h4 h5
    apply finish 18 (by decide) z hr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hr0 : r 0 = (m : ℝ) := by simp [r, U, hinit0]
      simpa [z, setupSum, U, q] using setupEnd r hr0
    · norm_num [z, setupSum, q, setup, U]
    · simpa [z, setupSum, U] using h4
    · have h1 : q 1 = (k m : ℝ) := by simp [q, setup, r, U, hinit1]
      have h2 : q 2 = mu m := by simp [q, setup, r, U, hinit2]
      simp [z, setupSum, U, h1, h2, T, hb, Nat.cast_choose_two]
      ring
    · intro a ha
      have h : a ≠ 1 ∧ a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 8 := by omega
      simp [z, setupSum, U, h.1, h.2.1, h.2.2.2, q, setupTail r a ha, r, h.2.2.1]
    · simp only [if_neg hb]
      change z 3 = ∑ i ∈ Finset.range (0 + 1 + 1 + 1 + 1 + 1 + 1), f i
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      simp [z, setupSum, q, setup, r, U, prefSum, f]
  /- @proof-region region.target-node.session.93ef340b0454a02f end -/

end

end Statlib.Imported

