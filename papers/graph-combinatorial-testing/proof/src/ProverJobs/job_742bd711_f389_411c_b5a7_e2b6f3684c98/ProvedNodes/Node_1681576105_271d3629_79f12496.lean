import Lean
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Vocabulary
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.Base
import ProverJobs.job_742bd711_f389_411c_b5a7_e2b6f3684c98.ExternalNodes.Node_4e38c0b212aeaf238af1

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
theorem clique_overlap_convex_order_271d3629 : ∀ (m k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m)
    (f : ℝ → ℝ) (hf : ConvexOn ℝ (Set.Icc (0 : ℝ) (k : ℝ)) f),
    let vertices (perm : Equiv.Perm (Fin m)) : Finset (Fin m) :=
      Finset.univ.filter (fun i : Fin m => (perm i).val < k)
    let overlap (perm perm' : Equiv.Perm (Fin m)) : ℕ :=
      ((vertices perm) ∩ (vertices perm')).card
    let uniformPerm := PMF.uniformOfFintype (Equiv.Perm (Fin m))
    let p : NNReal := (k : NNReal) / (m : NNReal)
    let bernoulli := PMF.bernoulli p
      (div_le_one_of_le₀ (show (k : NNReal) ≤ (m : NNReal) by exact_mod_cast hkm) (zero_le _))
    let bernoulliSum (bits : Fin k → Bool) : ℕ :=
      ∑ i : Fin k, if bits i then 1 else 0
    (∑ perm : Equiv.Perm (Fin m), ∑ perm' : Equiv.Perm (Fin m),
      (uniformPerm perm).toReal * (uniformPerm perm').toReal * f (overlap perm perm' : ℝ)) ≤
    (∑ bits : Fin k → Bool,
      (∏ i : Fin k, (bernoulli (bits i)).toReal) * f (bernoulliSum bits : ℝ)) := by
  /- @proof-region region.target-node.session.fad8faced9a5cb3a begin -/
  intro m k hk hkm f hf vertices overlap uniformPerm p bernoulli bernoulliSum
  classical
  let rankEmb : Fin k ↪ Fin m :=
    ⟨fun j => ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩, fun _ _ h => Fin.ext (congrArg (fun a : Fin m => a.val) h)⟩
  let sample (q : Equiv.Perm (Fin m)) : Fin k ↪ Fin m := rankEmb.trans q.symm.toEmbedding
  let mask (q : Equiv.Perm (Fin m)) (j : Fin m) : Bool := decide ((q j).val < k)
  let pop (q : Equiv.Perm (Fin m)) (j : Fin m) : ℝ := if mask q j then 1 else 0
  have hpop (q : Equiv.Perm (Fin m)) (j : Fin m) : 0 ≤ pop q j ∧ pop q j ≤ 1 := by
    unfold pop
    split <;> norm_num
  have hsums (q : Equiv.Perm (Fin m)) (draws : Fin k → Fin m) :
      (∑ i, pop q (draws i)) ∈ Set.Icc (0 : ℝ) (k : ℝ) := by
    constructor
    · exact Finset.sum_nonneg (fun i _ => (hpop q (draws i)).1)
    · calc
        (∑ i, pop q (draws i)) ≤ ∑ _i : Fin k, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => (hpop q (draws i)).2)
        _ = (k : ℝ) := by simp
  have hc (q : Equiv.Perm (Fin m)) :=
    ext_hoeffding_s_sampling_comparison_hoeffding_1963_4e38c0b2 m k hk hkm (pop q)
      (Set.Icc (0 : ℝ) (k : ℝ)) (by infer_instance) f hf (hsums q)
  have hunif (q : Equiv.Perm (Fin m)) :
      (uniformPerm q).toReal = (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ := by
    simp [uniformPerm, PMF.uniformOfFintype_apply]
  have hleft (q : Equiv.Perm (Fin m)) :
      (∑ q' : Equiv.Perm (Fin m), (uniformPerm q').toReal * f (overlap q q' : ℝ)) =
      (∑ draws : Fin k ↪ Fin m, f (∑ i, pop q (draws i))) /
        (Fintype.card (Fin k ↪ Fin m) : ℝ) := by
    have hsample (a : Equiv.Perm (Fin m)) (i : Fin k) :
        sample a i = a.symm (rankEmb i) := rfl
    have hover (a : Equiv.Perm (Fin m)) :
        (overlap q a : ℝ) = ∑ i : Fin k, pop q (sample a i) := by
      have he : (vertices q ∩ vertices a) = (vertices a).filter (fun j => (q j).val < k) := by
        ext j
        simp [vertices, and_comm]
      change ((vertices q ∩ vertices a).card : ℝ) = _
      rw [he, ← Finset.sum_boole]
      have hp (j : Fin m) : (if (q j).val < k then (1 : ℝ) else 0) = pop q j := by
        simp [pop, mask]
      simp only [hp]
      symm
      apply Finset.sum_bij (fun i _ => sample a i)
      · intro i _
        have hi : (a (sample a i)).val = i.val := by simp [hsample, rankEmb]
        simp [vertices, hi, i.isLt]
      · intro i _ j _ h
        exact (sample a).injective h
      · intro j hj
        have hj' : (a j).val < k := by simpa [vertices] using hj
        refine ⟨⟨(a j).val, hj'⟩, Finset.mem_univ _, ?_⟩
        rw [hsample]
        have hh : rankEmb ⟨(a j).val, hj'⟩ = a j := Fin.ext rfl
        rw [hh, Equiv.symm_apply_apply]
      · intro i _
        rfl
    have hsurj : Function.Surjective sample := by
      intro d
      let s := Finset.univ.filter (fun j : Fin m => j.val < k)
      let g (j : Fin m) : Fin m := if h : j.val < k then d ⟨j.val, h⟩ else j
      have hg : Set.InjOn g (↑s : Set (Fin m)) := by
        intro a ha b hb hab
        have ha' : a.val < k := by simpa [s] using ha
        have hb' : b.val < k := by simpa [s] using hb
        have hd : d ⟨a.val, ha'⟩ = d ⟨b.val, hb'⟩ := by simpa [g, ha', hb'] using hab
        exact Fin.ext (congrArg (fun i : Fin k => i.val) (d.injective hd))
      have him : s.image g ⊆ (Finset.univ : Finset (Fin m)) := fun _ _ => Finset.mem_univ _
      obtain ⟨a, ha⟩ := Finset.exists_equiv_extend_of_card_eq (Finset.card_univ.symm) him hg
      let u : ↥(Finset.univ : Finset (Fin m)) ≃ Fin m :=
        { toFun := Subtype.val
          invFun := fun j => ⟨j, Finset.mem_univ j⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine ⟨(a.trans u).symm, Function.Embedding.ext fun i => ?_⟩
      have hi : (rankEmb i).val < k := i.isLt
      have hh : rankEmb i ∈ s := by simp [s, hi]
      change (a (rankEmb i)).val = d i
      have hd : g (rankEmb i) = d i := by
        dsimp only [g]
        rw [dif_pos hi]
        rfl
      exact (ha (rankEmb i) hh).trans hd
    let Fiber (d : Fin k ↪ Fin m) := {a : Equiv.Perm (Fin m) // sample a = d}
    let C := Fintype.card (Fiber rankEmb)
    have hFiber (d e : Fin k ↪ Fin m) : Fintype.card (Fiber d) = Fintype.card (Fiber e) := by
      obtain ⟨a, ha⟩ := hsurj d
      obtain ⟨b, hb⟩ := hsurj e
      let t := a.trans b.symm
      have ht (i : Fin k) : t (d i) = e i := by
        rw [← ha, ← hb, hsample, hsample]
        simp [t]
      have ht' (i : Fin k) : t.symm (e i) = d i := by rw [← ht, Equiv.symm_apply_apply]
      apply Fintype.card_congr
      refine {
        toFun := fun x => ⟨t.symm.trans x.val, ?_⟩
        invFun := fun y => ⟨t.trans y.val, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
      · apply Function.Embedding.ext
        intro i
        have h := congrArg (fun z : Fin k ↪ Fin m => z i) x.property
        simpa only [hsample, Equiv.symm_trans_apply, Equiv.symm_symm] using
          (congrArg t h).trans (ht i)
      · apply Function.Embedding.ext
        intro i
        have h := congrArg (fun z : Fin k ↪ Fin m => z i) y.property
        simpa only [hsample, Equiv.symm_trans_apply] using
          (congrArg t.symm h).trans (ht' i)
      · intro x
        apply Subtype.ext
        ext j
        simp
      · intro y
        apply Subtype.ext
        ext j
        simp
    have hC (d : Fin k ↪ Fin m) : Fintype.card (Fiber d) = C := hFiber d rankEmb
    have hcard : Fintype.card (Equiv.Perm (Fin m)) = Fintype.card (Fin k ↪ Fin m) * C := by
      rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv sample), Fintype.card_sigma]
      simp only [show ∀ d, Fintype.card {a // sample a = d} = C from hC,
        Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul]
    let G (d : Fin k ↪ Fin m) := f (∑ i : Fin k, pop q (d i))
    have hsum : (∑ a, G (sample a)) = (C : ℝ) * ∑ d, G d := by
      rw [← Fintype.sum_fiberwise sample (fun a => G (sample a)), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      calc
        (∑ a : Fiber d, G (sample a.val)) = ∑ _a : Fiber d, G d := by
          apply Finset.sum_congr rfl
          intro a _
          rw [a.property]
        _ = _ := by simp [nsmul_eq_mul, hC]
    have hC0 : C ≠ 0 := by
      intro h
      have hp : 0 < Fintype.card (Equiv.Perm (Fin m)) := by positivity
      simp [hcard, h] at hp
    simp only [hunif, hover, ← Finset.mul_sum]
    change (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ * (∑ a, G (sample a)) =
      (∑ d, G d) / (Fintype.card (Fin k ↪ Fin m) : ℝ)
    rw [hsum, hcard, Nat.cast_mul, mul_inv_rev, div_eq_mul_inv]
    have hCr : (C : ℝ) ≠ 0 := by exact_mod_cast hC0
    calc
      _ = ((C : ℝ)⁻¹ * C) * ((∑ d, G d) * (Fintype.card (Fin k ↪ Fin m) : ℝ)⁻¹) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hCr, one_mul]
  have hright (q : Equiv.Perm (Fin m)) :
      (∑ draws : Fin k → Fin m, f (∑ i, pop q (draws i))) /
        (Fintype.card (Fin k → Fin m) : ℝ) =
      (∑ bits : Fin k → Bool, (∏ i : Fin k, (bernoulli (bits i)).toReal) *
        f (bernoulliSum bits : ℝ)) := by
    let T (b : Bool) := {j : Fin m // mask q j = b}
    have htrue : Fintype.card (T true) = k := by
      let e : Fin k ≃ T true :=
        { toFun := fun i => ⟨q.symm (rankEmb i), by simp [mask, rankEmb, i.isLt]⟩
          invFun := fun j => ⟨(q j.val).val, by simpa [mask] using j.property⟩
          left_inv := by intro i; apply Fin.ext; simp [rankEmb]
          right_inv := by
            intro j
            apply Subtype.ext
            change q.symm (rankEmb ⟨(q j.val).val, _⟩) = j.val
            have he : rankEmb ⟨(q j.val).val, by simpa [mask] using j.property⟩ = q j.val := Fin.ext rfl
            rw [he, Equiv.symm_apply_apply] }
      rw [← Fintype.card_congr e, Fintype.card_fin]
    have hfalse : Fintype.card (T false) = m - k := by
      let e : T false ≃ {j : Fin m // ¬(mask q j = true)} :=
        Equiv.subtypeEquiv (Equiv.refl _) (by
          intro j
          change (mask q j = false) ↔ ¬(mask q j = true)
          cases mask q j <;> simp)
      rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_fin]
      change m - Fintype.card (T true) = m - k
      rw [htrue]
    have hm : (m : ℝ) ≠ 0 := by
      have hn : m ≠ 0 := by omega
      exact_mod_cast hn
    have hp : p ≤ 1 :=
      div_le_one_of_le₀ (show (k : NNReal) ≤ (m : NNReal) by exact_mod_cast hkm) (zero_le _)
    have hpr : (p : ℝ) = (k : ℝ) / (m : ℝ) := by simp [p, NNReal.coe_div]
    have hprob (b : Bool) : (bernoulli b).toReal = (Fintype.card (T b) : ℝ) / (m : ℝ) := by
      change (PMF.bernoulli p hp b).toReal = _
      rw [PMF.bernoulli_apply]
      cases b
      · change ((1 - p : NNReal) : ℝ) = _
        rw [NNReal.coe_sub hp, hfalse, Nat.cast_sub hkm]
        simp only [NNReal.coe_one, hpr]
        field_simp
      · change (p : ℝ) = _
        rw [hpr, htrue]
    let B (draws : Fin k → Fin m) : Fin k → Bool := fun i => mask q (draws i)
    let G (bits : Fin k → Bool) : ℝ := f (bernoulliSum bits : ℝ)
    have hG (draws : Fin k → Fin m) : f (∑ i, pop q (draws i)) = G (B draws) := by
      congr 1
      symm
      change (↑(∑ i : Fin k, if B draws i then (1 : ℕ) else 0) : ℝ) = _
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      change (↑(if B draws i then (1 : ℕ) else 0) : ℝ) = if B draws i then 1 else 0
      split <;> norm_num
    let Fiber (bits : Fin k → Bool) := {draws : Fin k → Fin m // B draws = bits}
    have hFiber (bits : Fin k → Bool) : Fintype.card (Fiber bits) = ∏ i, Fintype.card (T (bits i)) := by
      let e : Fiber bits ≃ ((i : Fin k) → T (bits i)) :=
        { toFun := fun x i => ⟨x.val i, congrFun x.property i⟩
          invFun := fun y => ⟨fun i => (y i).val, funext fun i => (y i).property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_pi]
    have hweight (bits : Fin k → Bool) :
        (∏ i : Fin k, (bernoulli (bits i)).toReal) =
          (Fintype.card (Fiber bits) : ℝ) / (Fintype.card (Fin k → Fin m) : ℝ) := by
      simp only [hprob, Finset.prod_div_distrib, hFiber, Nat.cast_prod, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fun, Nat.cast_pow]
    simp only [hG, hweight]
    change (∑ draws, G (B draws)) / (Fintype.card (Fin k → Fin m) : ℝ) =
      ∑ bits, ((Fintype.card (Fiber bits) : ℝ) / (Fintype.card (Fin k → Fin m) : ℝ)) * G bits
    rw [← Fintype.sum_fiberwise B (fun draws => G (B draws)), Finset.sum_div]
    apply Finset.sum_congr rfl
    intro bits _
    have he : (∑ draws : Fiber bits, G (B draws.val)) = (Fintype.card (Fiber bits) : ℝ) * G bits := by
      calc
        _ = ∑ _draws : Fiber bits, G bits := by
          apply Finset.sum_congr rfl
          intro draws _
          rw [draws.property]
        _ = _ := by simp [nsmul_eq_mul]
    rw [he]
    ring
  have hmass : (∑ q : Equiv.Perm (Fin m), (uniformPerm q).toReal) = 1 := by
    simp only [hunif, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply mul_inv_cancel₀
    positivity
  simp only [mul_assoc, ← Finset.mul_sum]
  calc
    _ ≤ ∑ q : Equiv.Perm (Fin m), (uniformPerm q).toReal *
        (∑ bits : Fin k → Bool, (∏ i : Fin k, (bernoulli (bits i)).toReal) *
          f (bernoulliSum bits : ℝ)) := by
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [hleft, ← hright q]
      exact hc q
    _ = _ := by rw [← Finset.sum_mul, hmass, one_mul]
  /- @proof-region region.target-node.session.fad8faced9a5cb3a end -/

end

end Statlib.Imported

