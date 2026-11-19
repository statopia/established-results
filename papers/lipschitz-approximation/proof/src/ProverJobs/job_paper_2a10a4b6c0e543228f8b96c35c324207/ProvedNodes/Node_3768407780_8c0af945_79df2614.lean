import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base

namespace PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207

open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_2a10a4b6c0e543228f8b96c35c324207.Statlib.Imported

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
theorem statopia_math_node_3768407780_8c0af945 : ∀ (d K : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K)
    (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (hx : x ∈ LNN.cube d),
    Statlib.Imported.interp0 d K g x =
      ((List.finRange d).foldl
        (fun (h : (Fin d → ℝ) → ℝ) (k : Fin d) =>
          fun (y : Fin d → ℝ) =>
            ∑ τ : Fin (K + 1),
              h (Function.update y k (((τ : ℕ) : ℝ) / (K : ℝ))) *
                max (1 - |(K : ℝ) * y k - ((τ : ℕ) : ℝ)|) 0)
        g) x := by
  /- @proof-region region.target-node.session.3bbde58456fb3270 begin -/
  intro d K hd hK g x hx
  let ks := List.finRange d
  have hnd : ks.Nodup := List.nodup_finRange d
  have hlen : ks.length = d := List.length_finRange
  classical
  let psiHat : ℝ → ℝ := fun t => max (1 - |t|) 0
  let T : ((Fin d → ℝ) → ℝ) → Fin d → (Fin d → ℝ) → ℝ :=
    fun h k y =>
      ∑ τ : Fin (K + 1),
        h (Function.update y k ((τ : ℝ) / (K : ℝ))) * psiHat ((K : ℝ) * y k - (τ : ℝ))
  let Psi : (l : List (Fin d)) → ((Fin d → ℝ) → ℝ) → (Fin d → ℝ) → ℝ :=
    fun l h y =>
      ∑ σ : {j : Fin d // j ∈ l.toFinset} → Fin (K + 1),
        h (fun j => if hj : (j : Fin d) ∈ l.toFinset then ((σ ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j) *
          ∏ j : {j : Fin d // j ∈ l.toFinset}, psiHat ((K : ℝ) * y j.1 - (σ j : ℝ))
  have hPsi : ∀ (l : List (Fin d)) (h : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      Psi l h y = ∑ σ : {j : Fin d // j ∈ l.toFinset} → Fin (K + 1),
        h (fun j => if hj : (j : Fin d) ∈ l.toFinset then ((σ ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j) *
          ∏ j : {j : Fin d // j ∈ l.toFinset}, psiHat ((K : ℝ) * y j.1 - (σ j : ℝ)) :=
    fun _ _ _ => rfl
  have hT : ∀ (h : (Fin d → ℝ) → ℝ) (k : Fin d) (y : Fin d → ℝ),
      T h k y = ∑ τ : Fin (K + 1),
        h (Function.update y k ((τ : ℝ) / (K : ℝ))) * psiHat ((K : ℝ) * y k - (τ : ℝ)) :=
    fun _ _ _ => rfl

  have master : ∀ (l : List (Fin d)), l.Nodup → ∀ (h : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ),
      l.foldl T h y = Psi l h y := by
    intro l
    induction l with
    | nil =>
      intro _ h y
      show h y = Psi [] h y
      rw [hPsi]
      have hnil : ([] : List (Fin d)).toFinset = (∅ : Finset (Fin d)) := by simp
      rw [hnil]
      have hmem : ∀ j : Fin d, ¬ (j ∈ (∅ : Finset (Fin d))) := by
        intro j hj
        have hpos : 0 < (∅ : Finset (Fin d)).card := Finset.card_pos.mpr ⟨j, hj⟩
        rw [Finset.card_empty] at hpos
        exact absurd hpos (lt_irrefl 0)
      let s0 : {j : Fin d // j ∈ (∅ : Finset (Fin d))} → Fin (K + 1) :=
        fun j => (hmem j.1 j.2).elim
      have harg : (fun j : Fin d =>
          if hj : (j : Fin d) ∈ (∅ : Finset (Fin d)) then ((s0 ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j) = y := by
        funext j
        exact dif_neg (hmem j)
      rw [Finset.sum_eq_single s0]
      · rw [harg]
        have hprod : (∏ j : {j : Fin d // j ∈ (∅ : Finset (Fin d))},
            psiHat ((K : ℝ) * y j.1 - (s0 j : ℝ))) = 1 := by
          refine Finset.prod_eq_one (fun j _ => ?_)
          exact absurd j.2 (hmem j.1)
        rw [hprod, mul_one]
      · intro b _ hb
        exact absurd (funext fun j => (hmem j.1 j.2).elim) hb
      · intro hb
        exact absurd (Finset.mem_univ s0) hb
    | cons k l ih =>
      intro hnd h y
      obtain ⟨hk, hl⟩ := List.nodup_cons.mp hnd
      have hk' : k ∉ l.toFinset := fun hmem => hk (by simpa using hmem)
      have htc : (k :: l).toFinset = insert k l.toFinset := by simp
      rw [List.foldl_cons, ih hl]
      conv_rhs => rw [hPsi]
      rw [htc]
      rw [hPsi]
      let Fa : (({j : Fin d // j ∈ l.toFinset} → Fin (K + 1)) × Fin (K + 1)) → ℝ :=
        fun p =>
          h (Function.update (fun j : Fin d =>
              if hj : (j : Fin d) ∈ l.toFinset then ((p.1 ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j) k
              ((p.2 : ℝ) / (K : ℝ)))
            * psiHat ((K : ℝ) * y k - (p.2 : ℝ))
            * ∏ j : {j : Fin d // j ∈ l.toFinset}, psiHat ((K : ℝ) * y j.1 - (p.1 j : ℝ))
      let Fb : ({j : Fin d // j ∈ insert k l.toFinset} → Fin (K + 1)) → ℝ :=
        fun rho =>
          h (fun j : Fin d =>
              if hj : (j : Fin d) ∈ insert k l.toFinset then ((rho ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j)
            * ∏ j : {j : Fin d // j ∈ insert k l.toFinset}, psiHat ((K : ℝ) * y j.1 - (rho j : ℝ))
      have step0 : (∑ σ : {j : Fin d // j ∈ l.toFinset} → Fin (K + 1),
            T h k (fun j : Fin d =>
                if hj : (j : Fin d) ∈ l.toFinset then ((σ ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j)
              * ∏ j : {j : Fin d // j ∈ l.toFinset}, psiHat ((K : ℝ) * y j.1 - (σ j : ℝ)))
          = ∑ σ : {j : Fin d // j ∈ l.toFinset} → Fin (K + 1),
              ∑ τ : Fin (K + 1), Fa (σ, τ) := by
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        rw [hT]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        have hWk : (if hj : (k : Fin d) ∈ l.toFinset then ((σ ⟨k, hj⟩ : ℝ) / (K : ℝ)) else y k) = y k :=
          dif_neg hk'
        rw [hWk]
      let ef : (({j : Fin d // j ∈ insert k l.toFinset}) → Fin (K + 1)) ≃
          (({j : Fin d // j ∈ l.toFinset} → Fin (K + 1)) × Fin (K + 1)) :=
        { toFun := fun rho =>
            (fun j => rho ⟨j.1, Finset.mem_insert_of_mem j.2⟩,
              rho ⟨k, Finset.mem_insert_self k l.toFinset⟩)
          invFun := fun p => fun j =>
            if hj : (j : Fin d) ∈ l.toFinset then p.1 ⟨j, hj⟩ else p.2
          left_inv := by
            intro rho
            funext j
            show (if hj : (j : Fin d) ∈ l.toFinset then
                rho ⟨j.1, Finset.mem_insert_of_mem hj⟩ else
                rho ⟨k, Finset.mem_insert_self k l.toFinset⟩) = rho j
            by_cases hj : (j : Fin d) ∈ l.toFinset
            · rw [dif_pos hj]
            · rw [dif_neg hj]
              have hxk : (j : Fin d) = k := by
                rcases Finset.mem_insert.mp j.2 with h' | h'
                · exact h'
                · exact absurd h' hj
              exact congrArg rho (Subtype.ext hxk.symm)
          right_inv := by
            intro p
            refine Prod.ext ?_ ?_
            · funext j
              show (if hj : (j : Fin d) ∈ l.toFinset then p.1 ⟨j, hj⟩ else p.2) = p.1 j
              rw [dif_pos j.2]
            · show (if hj : (k : Fin d) ∈ l.toFinset then p.1 ⟨k, hj⟩ else p.2) = p.2
              rw [dif_neg hk'] }
      have step1 : (∑ σ : {j : Fin d // j ∈ l.toFinset} → Fin (K + 1),
            ∑ τ : Fin (K + 1), Fa (σ, τ))
          = ∑ p : (({j : Fin d // j ∈ l.toFinset} → Fin (K + 1)) × Fin (K + 1)), Fa p :=
        (Fintype.sum_prod_type (f := Fa)).symm
      have step2 : (∑ p : (({j : Fin d // j ∈ l.toFinset} → Fin (K + 1)) × Fin (K + 1)), Fa p)
          = ∑ rho : ({j : Fin d // j ∈ insert k l.toFinset}) → Fin (K + 1), Fa (ef rho) :=
        (Equiv.sum_comp ef Fa).symm
      have hU' : ∀ rho : ({j : Fin d // j ∈ insert k l.toFinset}) → Fin (K + 1),
          Function.update (fun j : Fin d =>
              if hj : (j : Fin d) ∈ l.toFinset then (((ef rho).1 ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j) k
              (((ef rho).2 : ℝ) / (K : ℝ))
            = fun j : Fin d =>
              if hj : (j : Fin d) ∈ insert k l.toFinset then ((rho ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j := by
        intro rho
        funext j
        by_cases hjk : (j : Fin d) = k
        · rw [hjk]
          simp only [Function.update]
          first | rw [dif_pos trivial] | rw [if_pos trivial]
          rw [dif_pos (Finset.mem_insert_self k l.toFinset)]
          rfl
        · simp only [Function.update]
          first
            | rw [dif_neg hjk]
            | rw [if_neg hjk]
            | rw [dif_neg (Ne.symm hjk)]
            | rw [if_neg (Ne.symm hjk)]
          show (if hj : (j : Fin d) ∈ l.toFinset then (((ef rho).1 ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j)
              = (if hj : (j : Fin d) ∈ insert k l.toFinset then ((rho ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j)
          by_cases hj : (j : Fin d) ∈ l.toFinset
          · rw [dif_pos hj, dif_pos (Finset.mem_insert_of_mem hj)]
            rfl
          · rw [dif_neg hj]
            have hmem : ¬ ((j : Fin d) ∈ insert k l.toFinset) := by
              intro h'
              rcases Finset.mem_insert.mp h' with h'' | h''
              · exact hjk h''
              · exact hj h''
            rw [dif_neg hmem]
      let cf : ({j : Fin d // j ∈ insert k l.toFinset}) ≃ Option {j : Fin d // j ∈ l.toFinset} :=
        { toFun := fun x => if hx : (x : Fin d) ∈ l.toFinset then some ⟨x.1, hx⟩ else none
          invFun := fun v => match v with
            | none => ⟨k, Finset.mem_insert_self k l.toFinset⟩
            | some jj => ⟨jj.1, Finset.mem_insert_of_mem jj.2⟩
          left_inv := by
            intro x
            by_cases hx : (x : Fin d) ∈ l.toFinset
            · simp only [dif_pos hx]
            · have hxk : (x : Fin d) = k := by
                rcases Finset.mem_insert.mp x.2 with h' | h'
                · exact h'
                · exact absurd h' hx
              simp only [dif_neg hx]
              exact Subtype.ext hxk.symm

          right_inv := by
            intro v
            cases v with
            | none => simp only [dif_neg hk']
            | some jj => simp only [dif_pos jj.2] }
      have hprod : ∀ rho : ({j : Fin d // j ∈ insert k l.toFinset}) → Fin (K + 1),
          (∏ j : {j : Fin d // j ∈ insert k l.toFinset}, psiHat ((K : ℝ) * y j.1 - (rho j : ℝ)))
            = psiHat ((K : ℝ) * y k - ((ef rho).2 : ℝ))
              * ∏ j : {j : Fin d // j ∈ l.toFinset}, psiHat ((K : ℝ) * y j.1 - ((ef rho).1 j : ℝ)) := by
        intro rho
        refine Eq.trans (Equiv.prod_comp cf.symm (fun b : {j : Fin d // j ∈ insert k l.toFinset} =>
          psiHat ((K : ℝ) * y b.1 - (rho b : ℝ)))).symm ?_
        rw [Fintype.prod_option]
        congr 1
      have step3 : (∑ rho : ({j : Fin d // j ∈ insert k l.toFinset}) → Fin (K + 1), Fa (ef rho))
          = ∑ rho : ({j : Fin d // j ∈ insert k l.toFinset}) → Fin (K + 1), Fb rho := by
        refine Finset.sum_congr rfl (fun rho _ => ?_)
        show h (Function.update (fun j : Fin d =>
              if hj : (j : Fin d) ∈ l.toFinset then (((ef rho).1 ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j) k
              (((ef rho).2 : ℝ) / (K : ℝ)))
            * psiHat ((K : ℝ) * y k - ((ef rho).2 : ℝ))
            * ∏ j : {j : Fin d // j ∈ l.toFinset}, psiHat ((K : ℝ) * y j.1 - ((ef rho).1 j : ℝ))
          = h (fun j : Fin d =>
              if hj : (j : Fin d) ∈ insert k l.toFinset then ((rho ⟨j, hj⟩ : ℝ) / (K : ℝ)) else y j)
            * ∏ j : {j : Fin d // j ∈ insert k l.toFinset}, psiHat ((K : ℝ) * y j.1 - (rho j : ℝ))
        rw [hU' rho, hprod rho]
        ring
      exact step0.trans (step1.trans (step2.trans step3))
  have hfinal : Psi ks g x = interp0 d K g x := by
    rw [hPsi]
    have hmem : ∀ j : Fin d, j ∈ ks.toFinset := by
      intro j
      have hcard : ks.toFinset.card = Fintype.card (Fin d) := by
        rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
      rw [Finset.eq_univ_of_card ks.toFinset hcard]
      exact Finset.mem_univ j
    let eSub : {j : Fin d // j ∈ ks.toFinset} ≃ Fin d :=
      { toFun := fun j => j.1
        invFun := fun j => ⟨j, hmem j⟩
        left_inv := fun j => Subtype.ext rfl
        right_inv := fun j => rfl }
    let eFun : (Fin d → Fin (K + 1)) ≃ ({j : Fin d // j ∈ ks.toFinset} → Fin (K + 1)) :=
      { toFun := fun τ j => τ (eSub j)
        invFun := fun σ j => σ (eSub.symm j)
        left_inv := fun τ => by funext j; simp [eSub]
        right_inv := fun σ => by funext j; simp [eSub] }
    rw [← Equiv.sum_comp eFun]
    rw [show interp0 d K g x =
        ∑ t ∈ Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1)),
          gridWeight d K t x * g (gridVertex d K t) from rfl]
    let emb : (Fin d → Fin (K + 1)) ↪ (Fin d → ℕ) :=
      ⟨fun τ i => (τ i : ℕ), by
        intro a b hab
        funext i
        exact Fin.ext (by simpa using congrFun hab i)⟩
    have hset : Fintype.piFinset (fun _ : Fin d => Finset.range (K + 1))
        = (Finset.univ : Finset (Fin d → Fin (K + 1))).map emb := by
      ext t
      rw [Fintype.mem_piFinset, Finset.mem_map]
      constructor
      · intro h
        refine ⟨fun i => ⟨t i, ?_⟩, Finset.mem_univ _, ?_⟩
        · simpa using h i
        · funext i
          rfl
      · rintro ⟨τ, -, rfl⟩ i
        simpa [emb] using (τ i).isLt
    rw [hset, Finset.sum_map]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    have harg : (fun j : Fin d =>
        if hj : (j : Fin d) ∈ ks.toFinset then ((eFun τ ⟨j, hj⟩ : ℝ) / (K : ℝ)) else x j)
        = fun j : Fin d => ((τ j : ℕ) : ℝ) / (K : ℝ) := by
      funext j
      rw [dif_pos (hmem j)]
      rfl
    have hprod2 : (∏ j : {j : Fin d // j ∈ ks.toFinset},
          psiHat ((K : ℝ) * x j.1 - ((eFun τ j : Fin (K + 1)) : ℝ)))
        = ∏ j : Fin d, max 0 (1 - |(K : ℝ) * x j - ((τ j : ℕ) : ℝ)|) := by
      rw [← Equiv.prod_comp eSub (fun j : Fin d => max 0 (1 - |(K : ℝ) * x j - ((τ j : ℕ) : ℝ)|))]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      show max (1 - |(K : ℝ) * x j.1 - ((τ j.1 : ℕ) : ℝ)|) 0
          = max 0 (1 - |(K : ℝ) * x j.1 - ((τ j.1 : ℕ) : ℝ)|)
      exact max_comm _ _
    rw [harg, hprod2]
    calc g (fun j : Fin d => ((τ j : ℕ) : ℝ) / (K : ℝ))
          * ∏ j : Fin d, max 0 (1 - |(K : ℝ) * x j - ((τ j : ℕ) : ℝ)|)
        = (∏ j : Fin d, max 0 (1 - |(K : ℝ) * x j - ((τ j : ℕ) : ℝ)|))
          * g (fun j : Fin d => ((τ j : ℕ) : ℝ) / (K : ℝ)) := mul_comm _ _
      _ = gridWeight d K (emb τ) x * g (gridVertex d K (emb τ)) := rfl
  show interp0 d K g x = ks.foldl T g x
  rw [master ks hnd g x]
  exact hfinal.symm
  /- @proof-region region.target-node.session.3bbde58456fb3270 end -/

end

end Statlib.Imported

