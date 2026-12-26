import Lean
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Vocabulary
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Base
import ProverJobs.job_846eb979_7b84_4829_aae3_b1a95609cfd1.ExternalNodes.Node_8eb6bebf45e6453b9238

namespace PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_846eb979_7b84_4829_aae3_b1a95609cfd1.Statlib.Imported

open Filter Topology MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem polytime_outlier_average_piecewise_c3fe33ea : ∀ (k : ℕ → ℕ) (μ : ℕ → ℝ),
    PolyTimeSequence (fun m : ℕ => fun y : Edge m → ℝ =>
      let n_m : ℕ := Nat.choose m 2
      let delta_m : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
      let K_m : ℕ := Nat.choose (k m) 2
      let q_m : ℝ := (m : ℝ) / ((k m : ℝ) ^ 2)
      if 2 ≤ m ∧ 2 ≤ k m ∧ (1 : ℝ) ≤ q_m then
        if sSup (Set.range (fun e : Edge m => y e)) >
            Real.sqrt (2 * Real.log (2 * (n_m : ℝ) / delta_m)) then
          (1 : ℝ)
        else 0
      else if 2 ≤ m ∧ 2 ≤ k m then
        if (∑ e : Edge m, y e) > (μ m) * (K_m : ℝ) / 2 then
          (1 : ℝ)
        else 0
      else 0) := by
  /- @proof-region region.target-node.session.8acddc36242b3ad3 begin -/
  classical
  have iter_halt : ∀ {ι : Type} (P : RealProgram ι) (y : ι → ℝ)
      (st : RealRAMState) (b : Bool),
      st.halt = some b → ∀ n : ℕ, (realRAMStep P y)^[n] st = st := by
    intro ι P y st b hst n
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [Function.iterate_succ_apply]
        have hf : realRAMStep P y st = st := by simp [realRAMStep, hst]
        rw [hf, ih]
  have runs_of_first_halt : ∀ {ι : Type} (P : RealProgram ι) (y : ι → ℝ)
      (b : Bool) (T : ℕ), 1 ≤ T →
      (realRAMStep P y realRAMInitial).halt = some b →
      RunsWithin P y T b := by
    intro ι P y b T hT hfirst
    unfold RunsWithin
    obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have hfix : ∀ n : ℕ, (realRAMStep P y)^[n]
        (realRAMStep P y realRAMInitial) = realRAMStep P y realRAMInitial := by
      intro n
      apply iter_halt
      exact hfirst
    rw [hfix]
    exact hfirst
  have get_append_self : ∀ {α : Type} (pre : List α) (x : α) (tail : List α),
      (pre ++ x :: tail)[pre.length]? = some x := by
    intro α pre x tail
    induction pre with
    | nil => rfl
    | cons a as ih => simp [List.cons_append, ih]
  have runs_mono : ∀ {ι : Type} (P : RealProgram ι) (y : ι → ℝ)
      (s T : ℕ) (b : Bool), s ≤ T → RunsWithin P y s b →
      RunsWithin P y T b := by
    intro ι P y s T b hle hr
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    unfold RunsWithin at *
    rw [Nat.add_comm, Function.iterate_add_apply]
    have hfix : (realRAMStep P y)^[k]
        ((realRAMStep P y)^[s] realRAMInitial) =
        (realRAMStep P y)^[s] realRAMInitial :=
      iter_halt P y _ b hr k
    rw [hfix]
    exact hr
  let sumBody : {ι : Type} → List ι → RealProgram ι :=
    fun {ι} l => l.flatMap (fun e =>
      [RealRAMInstr.loadInput 1 e, RealRAMInstr.add 0 0 1])
  let maxBody : {ι : Type} → List ι → RealProgram ι :=
    fun {ι} l => l.flatMap (fun e =>
      [RealRAMInstr.loadInput 1 e, RealRAMInstr.max 0 0 1])
  have sumBody_length : ∀ {ι : Type} (l : List ι),
      (sumBody l).length = 2 * l.length := by
    intro ι l
    induction l with
    | nil => rfl
    | cons e rest ih =>
        simp [sumBody, List.flatMap_cons, ih, Nat.mul_add]
  have maxBody_length : ∀ {ι : Type} (l : List ι),
      (maxBody l).length = 2 * l.length := by
    intro ι l
    induction l with
    | nil => rfl
    | cons e rest ih =>
        simp [maxBody, List.flatMap_cons, ih, Nat.mul_add]
  have run_sumBody : ∀ {ι : Type} (l : List ι) (y : ι → ℝ)
      (Q pre : RealProgram ι) (st : RealRAMState),
      st.halt = none → st.pc = pre.length →
      let stN := (realRAMStep (pre ++ sumBody l ++ Q) y)^[2 * l.length] st
      stN.pc = pre.length + 2 * l.length ∧ stN.halt = none ∧
        stN.regs 0 = st.regs 0 + (l.map y).sum := by
    intro ι l
    induction l with
    | nil =>
        intro y Q pre st hhalt hpc
        simp [sumBody, hhalt, hpc]
    | cons e rest ih =>
        intro y Q pre st hhalt hpc
        let instr1 : RealRAMInstr ι := RealRAMInstr.loadInput 1 e
        let instr2 : RealRAMInstr ι := RealRAMInstr.add 0 0 1
        let pre' : RealProgram ι := pre ++ [instr1, instr2]
        have hprog :
            pre ++ sumBody (e :: rest) ++ Q =
              pre' ++ sumBody rest ++ Q := by
          simp [sumBody, pre', instr1, instr2, List.flatMap_cons,
            List.append_assoc]
        rw [hprog]
        have hpreprog :
            pre' ++ sumBody rest ++ Q =
              pre ++ instr1 :: instr2 :: (sumBody rest ++ Q) := by
          simp [pre', List.append_assoc]
        let st1 : RealRAMState :=
          { pc := pre.length + 1,
            regs := Function.update st.regs 1 (y e), halt := none }
        have hstep1 : realRAMStep (pre' ++ sumBody rest ++ Q) y st = st1 := by
          rw [hpreprog]
          simp [realRAMStep, hhalt, hpc, get_append_self, instr1, st1]
        have hpreprog2 :
            pre' ++ sumBody rest ++ Q =
              (pre ++ [instr1]) ++ instr2 ::
                (sumBody rest ++ Q) := by
          simp [pre', List.append_assoc]
        let st2 : RealRAMState :=
          { pc := pre'.length,
            regs := Function.update (Function.update st.regs 1 (y e)) 0
              (st.regs 0 + y e),
            halt := none }
        have hstep2 : realRAMStep (pre' ++ sumBody rest ++ Q) y st1 = st2 := by
          rw [hpreprog2]
          simp [realRAMStep, st1, st2, get_append_self, instr2,
            pre', List.length_append]
        have htwo : (realRAMStep (pre' ++ sumBody rest ++ Q) y)^[2] st = st2 := by
          change realRAMStep (pre' ++ sumBody rest ++ Q) y
            (realRAMStep (pre' ++ sumBody rest ++ Q) y st) = st2
          rw [hstep1, hstep2]
        have hexp : 2 * (e :: rest).length = 2 * rest.length + 2 := by
          simp [Nat.mul_add]
        rw [hexp, Function.iterate_add_apply, htwo]
        have hst2halt : st2.halt = none := rfl
        have hst2pc : st2.pc = (pre ++ [instr1, instr2]).length := by
          simp [st2, pre']
        have hrest := ih y Q pre' st2 hst2halt hst2pc
        dsimp only at hrest ⊢
        rw [show (realRAMStep (pre' ++ sumBody rest ++ Q) y)^[2 * rest.length] st2
              = (realRAMStep (pre' ++ sumBody rest ++ Q) y)^[2 * rest.length] st2
            from rfl]
        -- extract the three components from hrest
        refine ⟨?_, ?_, ?_⟩
        · rw [hrest.1]
          simp [pre', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
            Nat.mul_add]
        · exact hrest.2.1
        · rw [hrest.2.2]
          simp [st2, List.sum_cons]
          ring
  have run_maxBody : ∀ {ι : Type} (l : List ι) (y : ι → ℝ)
      (Q pre : RealProgram ι) (st : RealRAMState),
      st.halt = none → st.pc = pre.length →
      let stN := (realRAMStep (pre ++ maxBody l ++ Q) y)^[2 * l.length] st
      stN.pc = pre.length + 2 * l.length ∧ stN.halt = none ∧
        stN.regs 0 = l.foldl (fun a e => max a (y e)) (st.regs 0) := by
    intro ι l
    induction l with
    | nil =>
        intro y Q pre st hhalt hpc
        simp [maxBody, hhalt, hpc]
    | cons e rest ih =>
        intro y Q pre st hhalt hpc
        let instr1 : RealRAMInstr ι := RealRAMInstr.loadInput 1 e
        let instr2 : RealRAMInstr ι := RealRAMInstr.max 0 0 1
        let pre' : RealProgram ι := pre ++ [instr1, instr2]
        have hprog :
            pre ++ maxBody (e :: rest) ++ Q =
              pre' ++ maxBody rest ++ Q := by
          simp [maxBody, pre', instr1, instr2, List.flatMap_cons,
            List.append_assoc]
        rw [hprog]
        have hpreprog :
            pre' ++ maxBody rest ++ Q =
              pre ++ instr1 :: instr2 :: (maxBody rest ++ Q) := by
          simp [pre', List.append_assoc]
        let st1 : RealRAMState :=
          { pc := pre.length + 1,
            regs := Function.update st.regs 1 (y e), halt := none }
        have hstep1 : realRAMStep (pre' ++ maxBody rest ++ Q) y st = st1 := by
          rw [hpreprog]
          simp [realRAMStep, hhalt, hpc, get_append_self, instr1, st1]
        have hpreprog2 :
            pre' ++ maxBody rest ++ Q =
              (pre ++ [instr1]) ++ instr2 ::
                (maxBody rest ++ Q) := by
          simp [pre', List.append_assoc]
        let st2 : RealRAMState :=
          { pc := pre'.length,
            regs := Function.update (Function.update st.regs 1 (y e)) 0
              (max (st.regs 0) (y e)),
            halt := none }
        have hstep2 : realRAMStep (pre' ++ maxBody rest ++ Q) y st1 = st2 := by
          rw [hpreprog2]
          simp [realRAMStep, st1, st2, get_append_self, instr2,
            pre', List.length_append]
        have htwo : (realRAMStep (pre' ++ maxBody rest ++ Q) y)^[2] st = st2 := by
          change realRAMStep (pre' ++ maxBody rest ++ Q) y
            (realRAMStep (pre' ++ maxBody rest ++ Q) y st) = st2
          rw [hstep1, hstep2]
        have hexp : 2 * (e :: rest).length = 2 * rest.length + 2 := by
          simp [Nat.mul_add]
        rw [hexp, Function.iterate_add_apply, htwo]
        have hst2halt : st2.halt = none := rfl
        have hst2pc : st2.pc = (pre ++ [instr1, instr2]).length := by
          simp [st2, pre']
        have hrest := ih y Q pre' st2 hst2halt hst2pc
        refine ⟨?_, ?_, ?_⟩
        · rw [hrest.1]
          simp [pre', Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
            Nat.mul_add]
        · exact hrest.2.1
        · rw [hrest.2.2]
          simp [st2, List.foldl_cons]
  have threshold_tail : ∀ {ι : Type} (y : ι → ℝ) (W : RealProgram ι)
      (t a : ℝ) (st : RealRAMState),
      st.halt = none → st.pc = W.length → st.regs 0 = a →
      ∃ b : Bool, (b = true ↔ t < a) ∧
        ((realRAMStep (W ++ [RealRAMInstr.loadConst 1 t,
          RealRAMInstr.sub 0 0 1,
          RealRAMInstr.jumpIfPos 0 (W.length + 4),
          RealRAMInstr.halt false,
          RealRAMInstr.halt true]) y)^[4] st).halt = some b := by
    intro ι y W t a st hhalt hpc hreg
    let P : RealProgram ι :=
      W ++ [RealRAMInstr.loadConst 1 t, RealRAMInstr.sub 0 0 1,
        RealRAMInstr.jumpIfPos 0 (W.length + 4),
        RealRAMInstr.halt false, RealRAMInstr.halt true]
    let s1 : RealRAMState :=
      { pc := W.length + 1, regs := Function.update st.regs 1 t, halt := none }
    have h1 : realRAMStep P y st = s1 := by
      simp [P, realRAMStep, hhalt, hpc, s1]
    let s2 : RealRAMState :=
      { pc := W.length + 2,
        regs := Function.update s1.regs 0 (s1.regs 0 - s1.regs 1),
        halt := none }
    have h2 : realRAMStep P y s1 = s2 := by
      simp [P, realRAMStep, s1, s2]
    have hreg2 : s2.regs 0 = a - t := by
      simp [s2, s1, hreg]
    by_cases ht : t < a
    · have hpos : 0 < s2.regs 0 := by rw [hreg2]; linarith
      let s3 : RealRAMState :=
        { pc := W.length + 4, regs := s2.regs, halt := none }
      have hlt : s1.regs 1 < s1.regs 0 := by
        have hsub : s2.regs 0 = s1.regs 0 - s1.regs 1 := by simp [s2]
        rw [hsub] at hpos
        linarith
      have h3 : realRAMStep P y s2 = s3 := by
        simp [P, realRAMStep, s2, s3, hlt]
      let s4 : RealRAMState :=
        { pc := W.length + 4, regs := s3.regs, halt := some true }
      have h4 : realRAMStep P y s3 = s4 := by
        simp [P, realRAMStep, s3, s4]
      refine ⟨true, ?_, ?_⟩
      · simp [ht]
      · change ((realRAMStep P y)^[4] st).halt = some true
        change (realRAMStep P y (realRAMStep P y
          (realRAMStep P y (realRAMStep P y st)))).halt = some true
        rw [h1, h2, h3, h4]
    · have hpos : ¬ 0 < s2.regs 0 := by rw [hreg2]; linarith
      let s3 : RealRAMState :=
        { pc := W.length + 3, regs := s2.regs, halt := none }
      have hge : ¬ s1.regs 1 < s1.regs 0 := by
        have hsub : s2.regs 0 = s1.regs 0 - s1.regs 1 := by simp [s2]
        rw [hsub] at hpos
        linarith
      have h3 : realRAMStep P y s2 = s3 := by
        simp [P, realRAMStep, s2, s3, hge]
      let s4 : RealRAMState :=
        { pc := W.length + 3, regs := s3.regs, halt := some false }
      have h4 : realRAMStep P y s3 = s4 := by
        simp [P, realRAMStep, s3, s4]
      refine ⟨false, ?_, ?_⟩
      · simp [ht]
      · change ((realRAMStep P y)^[4] st).halt = some false
        change (realRAMStep P y (realRAMStep P y
          (realRAMStep P y (realRAMStep P y st)))).halt = some false
        rw [h1, h2, h3, h4]
  intro k μ
  unfold PolyTimeSequence
  refine ⟨4, ?_⟩
  intro m
  by_cases hsmall : 2 ≤ m ∧ 2 ≤ k m
  · let edges : List (Edge m) := (Finset.univ : Finset (Edge m)).toList
    let efirst : Fin m := ⟨0, by omega⟩
    let esecond : Fin m := ⟨1, by omega⟩
    let e0mem : Edge m := ⟨(efirst, esecond), by simp [efirst, esecond]⟩
    have he0mem : e0mem ∈ edges := by simp [edges]
    have hedges_ne : edges ≠ [] := by
      intro h
      rw [h] at he0mem
      simp at he0mem
    obtain ⟨e0, rest, hedges⟩ : ∃ e0 rest, edges = e0 :: rest := by
      cases hcase : edges with
      | nil => rw [hcase] at he0mem; simp at he0mem
      | cons a as => exact ⟨a, as, rfl⟩
    have hedges_nodup : edges.Nodup := by
      simpa [edges] using
        Finset.nodup_toList (Finset.univ : Finset (Edge m))
    have hedges_toFinset : edges.toFinset = Finset.univ := by
      ext e
      simp [edges]
    have hsumAll : ∀ y : Edge m → ℝ,
        (edges.map y).sum = ∑ e : Edge m, y e := by
      intro y
      have h := List.sum_toFinset y hedges_nodup
      rw [hedges_toFinset] at h
      exact h.symm
    have hmemAll : ∀ e : Edge m, e ∈ edges := by
      intro e
      simp [edges]
    have hlen_m2 : edges.length ≤ m * m := by
      calc
        edges.length = Fintype.card (Edge m) := by simp [edges]
        _ ≤ Fintype.card (Fin m × Fin m) := by
          apply Fintype.card_subtype_le
        _ = m * m := by simp [Fintype.card_prod]
    have hm_le_base : m ≤ Nat.choose m 2 + 1 := by
      rw [Nat.choose_two_right]
      have hmul : 2 * (m - 1) ≤ m * (m - 1) :=
        Nat.mul_le_mul_right (m - 1) hsmall.1
      have hmul' : (m - 1) * 2 ≤ m * (m - 1) := by
        simpa [Nat.mul_comm] using hmul
      have hdiv : m - 1 ≤ m * (m - 1) / 2 :=
        (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2 hmul'
      omega
    have hprog_bound : 2 * edges.length + 5 ≤
        (Nat.choose m 2 + 1) ^ 4 := by
      let P := Nat.choose m 2 + 1
      have hmP : m ≤ P := hm_le_base
      have hP2 : 2 ≤ P := by omega
      have hlenP : edges.length ≤ P * P := by
        calc
          edges.length ≤ m * m := hlen_m2
          _ ≤ P * P := Nat.mul_le_mul hmP hmP
      let q := P * P
      have hq4 : 4 ≤ q := by
        have h := Nat.mul_le_mul hP2 hP2
        simpa [q] using h
      have h2 : 2 * edges.length ≤ 2 * q :=
        Nat.mul_le_mul_left 2 hlenP
      have h5 : 2 * q + 5 ≤ 4 * q := by omega
      have h4 : 4 * q ≤ q * q := by
        have h := Nat.mul_le_mul_right q hq4
        simpa [Nat.mul_comm] using h
      calc
        2 * edges.length + 5 ≤ 2 * q + 5 := by omega
        _ ≤ 4 * q := h5
        _ ≤ q * q := h4
        _ = P ^ 4 := by simp [q]; ring
    by_cases hq : (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2)
    · let threshold : ℝ :=
          Real.sqrt (2 * Real.log
            (2 * (Nat.choose m 2 : ℝ) /
              ((1 : ℝ) / ((m : ℝ) + 1))))
      let pre : RealProgram (Edge m) :=
        [RealRAMInstr.loadInput 0 e0]
      let W : RealProgram (Edge m) := pre ++ maxBody rest
      let tail : RealProgram (Edge m) :=
        [RealRAMInstr.loadConst 1 threshold, RealRAMInstr.sub 0 0 1,
          RealRAMInstr.jumpIfPos 0 (W.length + 4),
          RealRAMInstr.halt false, RealRAMInstr.halt true]
      let P : RealProgram (Edge m) := W ++ tail
      have hPlen : P.length = 2 * edges.length + 4 := by
        simp [P, W, pre, tail, maxBody_length, hedges, Nat.mul_add]
      refine ⟨P, ?_, ?_⟩
      · rw [hPlen]
        omega
      · intro y
        let st1 : RealRAMState := realRAMStep P y realRAMInitial
        have hst1pc : st1.pc = pre.length := by
          simp [st1, P, W, pre, realRAMStep, realRAMInitial]
        have hst1halt : st1.halt = none := by
          simp [st1, P, W, pre, realRAMStep, realRAMInitial]
        have hst1reg : st1.regs 0 = y e0 := by
          simp [st1, P, W, pre, realRAMStep, realRAMInitial]
        let n : ℕ := 2 * rest.length
        let stB : RealRAMState := (realRAMStep P y)^[n] st1
        have hbody := run_maxBody rest y tail pre st1 hst1halt hst1pc
        change stB.pc = pre.length + 2 * rest.length ∧
          stB.halt = none ∧
          stB.regs 0 = rest.foldl
            (fun a e => max a (y e)) (st1.regs 0) at hbody
        let a : ℝ := rest.foldl (fun a e => max a (y e)) (y e0)
        have hpcB : stB.pc = W.length := by
          rw [hbody.1]
          simp [W, pre, maxBody_length, Nat.add_comm]
        have hhaltB : stB.halt = none := hbody.2.1
        have hregB : stB.regs 0 = a := by
          rw [hbody.2.2, hst1reg]
        have foldl_ge_start : ∀ (l : List (Edge m)) (v : ℝ),
            v ≤ l.foldl (fun a e => max a (y e)) v := by
          intro l
          induction l with
          | nil => intro v; simp
          | cons e r ih =>
              intro v
              rw [List.foldl_cons]
              exact le_trans (le_max_left v (y e)) (ih (max v (y e)))
        have foldl_ge_mem : ∀ (l : List (Edge m)) (v : ℝ) (e : Edge m),
            e ∈ l → y e ≤ l.foldl (fun a e => max a (y e)) v := by
          intro l
          induction l with
          | nil => intro v e he; simp at he
          | cons h r ih =>
              intro v e he
              rw [List.foldl_cons]
              rcases List.mem_cons.mp he with rfl | hrest
              · exact le_trans (le_max_right v (y e))
                  (foldl_ge_start r (max v (y e)))
              · exact ih (max v (y h)) e hrest
        have foldl_witness : ∀ (l : List (Edge m)) (v : ℝ),
            (∃ e : Edge m, v = y e) →
            ∃ e : Edge m,
              l.foldl (fun a e => max a (y e)) v = y e := by
          intro l
          induction l with
          | nil => intro v hv; exact hv
          | cons e r ih =>
              intro v hv
              rw [List.foldl_cons]
              have hmax : ∃ e' : Edge m, max v (y e) = y e' := by
                by_cases hle : v ≤ y e
                · exact ⟨e, by simp [max_eq_right hle]⟩
                · obtain ⟨e', hv'⟩ := hv
                  exact ⟨e', by rw [max_eq_left (le_of_not_ge hle), hv']⟩
              exact ih (max v (y e)) hmax
        have ha_mem : a ∈ Set.range (fun e : Edge m => y e) := by
          obtain ⟨e, he⟩ := foldl_witness rest (y e0) ⟨e0, rfl⟩
          exact ⟨e, he.symm⟩
        have ha_upper : ∀ e : Edge m, y e ≤ a := by
          intro e
          have he : e ∈ edges := hmemAll e
          rw [hedges] at he
          rcases List.mem_cons.mp he with hhead | hrest
          · rw [hhead]
            exact foldl_ge_start rest (y e0)
          · exact foldl_ge_mem rest (y e0) e hrest
        have hbdd : BddAbove (Set.range (fun e : Edge m => y e)) := by
          refine ⟨a, ?_⟩
          rintro z ⟨e, rfl⟩
          exact ha_upper e
        have hle_sup : a ≤ sSup (Set.range (fun e : Edge m => y e)) :=
          le_csSup hbdd ha_mem
        have hsup_le : sSup (Set.range (fun e : Edge m => y e)) ≤ a := by
          apply csSup_le
          · exact ⟨a, ha_mem⟩
          · rintro z ⟨e, rfl⟩
            exact ha_upper e
        have ha_sSup : a = sSup (Set.range (fun e : Edge m => y e)) :=
          le_antisymm hle_sup hsup_le
        have htail := threshold_tail y W threshold a stB hhaltB hpcB hregB
        obtain ⟨b, hbiff, hbhalt⟩ := htail
        have hDelta :
            (fun m : ℕ => fun y : Edge m → ℝ =>
              let n_m : ℕ := Nat.choose m 2
              let delta_m : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
              let K_m : ℕ := Nat.choose (k m) 2
              let q_m : ℝ := (m : ℝ) / ((k m : ℝ) ^ 2)
              if 2 ≤ m ∧ 2 ≤ k m ∧ (1 : ℝ) ≤ q_m then
                if sSup (Set.range (fun e : Edge m => y e)) >
                    Real.sqrt (2 * Real.log (2 * (n_m : ℝ) / delta_m)) then
                  (1 : ℝ)
                else 0
              else if 2 ≤ m ∧ 2 ≤ k m then
                if (∑ e : Edge m, y e) > (μ m) * (K_m : ℝ) / 2 then
                  (1 : ℝ)
                else 0
              else 0) m y = if b then (1 : ℝ) else 0 := by
          dsimp only
          have hcond : 2 ≤ m ∧ 2 ≤ k m ∧
              (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2) :=
            ⟨hsmall.1, hsmall.2, hq⟩
          rw [if_pos hcond]
          by_cases hb : b = true
          · have hs : sSup (Set.range (fun e : Edge m => y e)) >
                Real.sqrt (2 * Real.log
                  (2 * (Nat.choose m 2 : ℝ) /
                    ((1 : ℝ) / ((m : ℝ) + 1)))) := by
              have hlt : threshold < a := hbiff.mp hb
              rw [ha_sSup] at hlt
              simpa only [threshold] using hlt
            rw [if_pos hs]
            rw [hb]
            rfl
          · have hb' : b = false := by
              cases b with
              | false => rfl
              | true => exact False.elim (hb rfl)
            have hs : ¬ sSup (Set.range (fun e : Edge m => y e)) >
                Real.sqrt (2 * Real.log
                  (2 * (Nat.choose m 2 : ℝ) /
                    ((1 : ℝ) / ((m : ℝ) + 1)))) := by
              intro h
              have hlt : threshold < a := by
                rw [ha_sSup]
                simpa only [threshold] using h
              exact hb (hbiff.mpr hlt)
            rw [if_neg hs]
            rw [hb']
            rfl
        refine ⟨b, ?_, ?_⟩
        · exact hDelta
        · have hrun : ((realRAMStep P y)^[n + 5]
              realRAMInitial).halt = some b := by
            have hiter : n + 5 = 4 + (n + 1) := by omega
            rw [hiter, Function.iterate_add_apply]
            change ((realRAMStep P y)^[4]
              ((realRAMStep P y)^[n + 1] realRAMInitial)).halt = some b
            rw [show n + 1 = n + 1 by rfl, Function.iterate_add_apply]
            change ((realRAMStep P y)^[4] stB).halt = some b
            exact hbhalt
          apply runs_mono P y (n + 5)
            ((Nat.choose m 2 + 1) ^ 4) b
          · have htot : n + 5 = 2 * edges.length + 3 := by
              simp [n, hedges, Nat.mul_add]
            have hlenP := hPlen
            omega
          · exact hrun
    · let threshold : ℝ :=
          (μ m) * ((Nat.choose (k m) 2 : ℕ) : ℝ) / 2
      let tail : RealProgram (Edge m) :=
        [RealRAMInstr.loadConst 1 threshold, RealRAMInstr.sub 0 0 1,
          RealRAMInstr.jumpIfPos 0 ((sumBody edges).length + 4),
          RealRAMInstr.halt false, RealRAMInstr.halt true]
      let P : RealProgram (Edge m) := sumBody edges ++ tail
      have hPlen : P.length = 2 * edges.length + 5 := by
        simp [P, tail, sumBody_length]
      refine ⟨P, ?_, ?_⟩
      · rw [hPlen]
        exact hprog_bound
      · intro y
        let stB : RealRAMState :=
          (realRAMStep P y)^[2 * edges.length] realRAMInitial
        have hbody :=
          run_sumBody edges y tail [] realRAMInitial rfl rfl
        change stB.pc = 0 + 2 * edges.length ∧ stB.halt = none ∧
          stB.regs 0 = 0 + (edges.map y).sum at hbody
        have hpcB : stB.pc = (sumBody edges).length := by
          rw [hbody.1, sumBody_length]
          omega
        have hhaltB : stB.halt = none := hbody.2.1
        have hregB : stB.regs 0 = ∑ e : Edge m, y e := by
          rw [hbody.2.2, hsumAll y]
          ring
        have htail := threshold_tail y (sumBody edges) threshold
          (∑ e : Edge m, y e) stB hhaltB hpcB hregB
        obtain ⟨b, hbiff, hbhalt⟩ := htail
        have hDelta :
            (fun m : ℕ => fun y : Edge m → ℝ =>
              let n_m : ℕ := Nat.choose m 2
              let delta_m : ℝ := (1 : ℝ) / ((m : ℝ) + 1)
              let K_m : ℕ := Nat.choose (k m) 2
              let q_m : ℝ := (m : ℝ) / ((k m : ℝ) ^ 2)
              if 2 ≤ m ∧ 2 ≤ k m ∧ (1 : ℝ) ≤ q_m then
                if sSup (Set.range (fun e : Edge m => y e)) >
                    Real.sqrt (2 * Real.log (2 * (n_m : ℝ) / delta_m)) then
                  (1 : ℝ)
                else 0
              else if 2 ≤ m ∧ 2 ≤ k m then
                if (∑ e : Edge m, y e) > (μ m) * (K_m : ℝ) / 2 then
                  (1 : ℝ)
                else 0
              else 0) m y = if b then (1 : ℝ) else 0 := by
          dsimp only
          simp [hq, hsmall]
          by_cases hb : b = true
          · have hs : (∑ e : Edge m, y e) >
                (μ m) * ((Nat.choose (k m) 2 : ℕ) : ℝ) / 2 := by
              simpa [threshold] using hbiff.mp hb
            simp [hb, hs]
          · have hb' : b = false := by cases b <;> simp_all
            have hs : ¬ (∑ e : Edge m, y e) >
                (μ m) * ((Nat.choose (k m) 2 : ℕ) : ℝ) / 2 := by
              intro h
              exact hb (hbiff.mpr (by simpa [threshold] using h))
            simp [hb', hs]
        refine ⟨b, ?_, ?_⟩
        · exact hDelta
        · let nsteps : ℕ := 2 * edges.length
          have hrun : ((realRAMStep P y)^[nsteps + 4]
              realRAMInitial).halt = some b := by
            have hiter : nsteps + 4 = 4 + nsteps := by omega
            rw [hiter, Function.iterate_add_apply]
            change ((realRAMStep (sumBody edges ++ tail) y)^[4] stB).halt =
              some b
            exact hbhalt
          apply runs_mono P y (nsteps + 4)
            ((Nat.choose m 2 + 1) ^ 4) b
          · unfold nsteps
            omega
          · exact hrun
  · refine ⟨[RealRAMInstr.halt false], ?_⟩
    constructor
    · have hpos : 0 < (Nat.choose m 2 + 1) ^ 4 := pow_pos (Nat.succ_pos _) 4
      simp only [List.length_singleton]
      omega
    · intro y
      refine ⟨false, ?_, ?_⟩
      · dsimp only
        have h1 : ¬ (2 ≤ m ∧ 2 ≤ k m ∧
            (1 : ℝ) ≤ (m : ℝ) / ((k m : ℝ) ^ 2)) := by
          intro h; exact hsmall ⟨h.1, h.2.1⟩
        simp [h1, hsmall]
      · apply runs_of_first_halt
        · have hpos : 0 < (Nat.choose m 2 + 1) ^ 4 := pow_pos (Nat.succ_pos _) 4
          omega
        · simp [realRAMStep, realRAMInitial]
  /- @proof-region region.target-node.session.8acddc36242b3ad3 end -/

end Statlib.Imported

