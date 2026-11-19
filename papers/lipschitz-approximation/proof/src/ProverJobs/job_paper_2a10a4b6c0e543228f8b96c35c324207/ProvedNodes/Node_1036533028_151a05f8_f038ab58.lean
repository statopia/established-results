import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

open scoped BigOperators
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section

set_option autoImplicit false in
theorem statopia_math_node_1036533028_151a05f8 : ∀ (d J : ℕ)
    (F : Finset (Fin d) → (Fin d → ℕ) → ℝ)
    (hF : ∀ A lev, A.Nonempty → (∀k,k∉A→lev k=0) → 0≤F A lev)
    (hs : Summable (fun p : {p : Finset (Fin d) × (Fin d → ℕ) //
        p.1.Nonempty ∧ ∀k,k∉p.1→p.2 k=0} => F p.val.1 p.val.2)),
    (∑v : Fin d → Option (Fin J), F (Finset.univ.filter (fun k=>v k≠none))
      (fun k=>(v k).elim 0 Fin.val)) ≤ F ∅ (fun _=>0) +
        ∑'p : {p : Finset (Fin d) × (Fin d → ℕ) //
          p.1.Nonempty ∧ ∀k,k∉p.1→p.2 k=0},F p.val.1 p.val.2 := by
  /- @proof-region region.target-node.session.84f744a77f74f988 begin -/
  classical
  have zero_finite_injective_sum_le_tsum : ∀ {I T : Type} [Fintype I] [DecidableEq I] [DecidableEq T]
    (e : I → T) (he : Function.Injective e) (f : T → ℝ) (hf : ∀t,0 ≤ f t) (hs : Summable f),
    ∑i : I,f (e i) ≤ ∑'t : T,f t := by
    intro I T _ _ _ e he f hf hs
    calc
      _ = ∑t∈Finset.univ.image e,f t := by rw [Finset.sum_image];intro i hi j hj hij;exact he hij
      _ ≤ ∑'t : T,f t := Summable.sum_le_tsum _ (fun t ht=>hf t) hs
  have zero_profile_embedding : ∀ (d J : ℕ),
    ∃ e : ↥((Finset.univ : Finset (Fin d → Option (Fin J))).erase (fun _=>none)) →
        {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀k,k∉p.1 → p.2 k=0},
      Function.Injective e ∧
      ∀v,(e v).val=(Finset.univ.filter (fun k=>v.val k≠none),fun k=>(v.val k).elim 0 Fin.val) := by
    intro d J
    classical
    let V := ↥((Finset.univ : Finset (Fin d → Option (Fin J))).erase (fun _=>none))
    let A : V → Finset (Fin d) := fun v=>Finset.univ.filter (fun k=>v.val k≠none)
    let lev : V → Fin d → ℕ := fun v k=>(v.val k).elim 0 Fin.val
    have hA (v : V) : (A v).Nonempty := by
      have hne : v.val≠(fun _=>none) := (Finset.mem_erase.mp v.2).1
      have hk : ∃k,v.val k≠none := by
        by_contra hn
        push_neg at hn
        exact hne (funext hn)
      obtain ⟨k,hk⟩ := hk
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
    have hlev (v : V) : ∀k,k∉A v → lev v k=0 := by
      intro k hk
      have hv : v.val k=none := by simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and,not_not] using hk
      simp [lev,hv]
    let e : V → {p : Finset (Fin d) × (Fin d → ℕ) // p.1.Nonempty ∧ ∀k,k∉p.1 → p.2 k=0} :=
      fun v=>⟨⟨A v,lev v⟩,hA v,hlev v⟩
    refine ⟨e,?_,fun _=>rfl⟩
    intro v w hvw
    have ha : A v=A w := congrArg (fun p=>p.val.1) hvw
    have hl : lev v=lev w := congrArg (fun p=>p.val.2) hvw
    apply Subtype.ext
    funext k
    have hm : (v.val k≠none) ↔ (w.val k≠none) := by
      have hh : k∈A v ↔ k∈A w := by rw [ha]
      simpa only [A,Finset.mem_filter,Finset.mem_univ,true_and] using hh
    cases hv : v.val k with
    | none=>
      have hh : w.val k=none := by
        simpa only [hv,ne_eq,not_true_eq_false,false_iff,not_not] using hm
      exact hh.symm
    | some a=>
      cases hw : w.val k with
      | none=>simp [hv,hw] at hm
      | some b=>
        have hh := congrFun hl k
        have hab : (a:ℕ)=(b:ℕ) := by simpa only [lev,hv,hw,Option.elim_some] using hh
        exact congrArg some (Fin.ext hab)
  intro d J F hF hs
  classical
  let f : (Fin d → Option (Fin J)) → ℝ := fun v =>
    F (Finset.univ.filter (fun k=>v k≠none)) (fun k=>(v k).elim 0 Fin.val)
  obtain ⟨e,he,hev⟩ := zero_profile_embedding d J
  have hh := zero_finite_injective_sum_le_tsum e he
    (fun p=> F p.val.1 p.val.2)
    (fun p=>hF _ _ p.property.1 p.property.2) hs
  have hsum : (∑v : ↥((Finset.univ : Finset (Fin d → Option (Fin J))).erase (fun _=>none)),
      F (e v).val.1 (e v).val.2)=∑v∈Finset.univ.erase (fun _=>none),f v := by
    simp_rw [hev]
    exact Finset.sum_coe_sort (Finset.univ.erase (fun _=>none)) f
  rw [hsum] at hh
  have heq := Finset.sum_erase_add (Finset.univ : Finset (Fin d → Option (Fin J))) f
    (Finset.mem_univ (fun _=>none))
  have hn : f (fun _=>none)=F ∅ (fun _=>0) := by simp [f]
  dsimp only [f] at heq
  rw [←heq]
  change (∑v∈Finset.univ.erase (fun _=>none),f v)+f (fun _=>none) ≤ _
  rw [hn]
  linarith
  /- @proof-region region.target-node.session.84f744a77f74f988 end -/

end

end Statlib.Imported

