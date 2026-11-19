import Lean
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Vocabulary
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.Base
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_2176147395_9d5c9b26_d1746dae
import ProverJobs.job_paper_2a10a4b6c0e543228f8b96c35c324207.ProvedNodes.Node_3394726366_e1e52e14_2659d48a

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
theorem statopia_math_node_3205697717_7c1c6952 : ∀ (d : ℕ) (hd : 2 ≤ d) (A : Finset (Fin d)) (lev : Fin d → ℕ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (hx : x ∈ unitCube d),
    ULambda d A lev f x =
      ((2 : ℝ) ^ A.card)⁻¹ *
        ∑ eps : (k : Fin d) → Fin 2,
          ∑ a : (k : Fin d) → Fin (2 ^ levEff d A lev k),
            mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val) *
              ∏ k : Fin d,
                (if k ∈ A then
                   max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
                 else
                   rhoEndpoint (eps k) (x k)) := by
  /- @proof-region region.target-node.session.823aedf1a20de291 begin -/
  intro d hd A lev f x hx
  have hxk : ∀ k : Fin d, 0 ≤ x k ∧ x k ≤ 1 := fun k => ⟨hx.1 k, hx.2 k⟩
  have hv0 : ((0 : Fin 2) : ℕ) = 0 := by first | rfl | norm_num | decide | simp
  have hv1 : ((1 : Fin 2) : ℕ) = 1 := by first | rfl | norm_num | decide | simp
  have hc0 : ((0 : Fin 2) : ℝ) = 0 := by simp only [hv0]; norm_num
  have hc1 : ((1 : Fin 2) : ℝ) = 1 := by simp only [hv1]; norm_num

  have hlevEff_in : ∀ k : Fin d, k ∈ A → levEff d A lev k = lev k := by
    intro k hk
    unfold levEff
    rw [if_pos hk]
  have hlevEff_out : ∀ k : Fin d, k ∉ A → levEff d A lev k = 0 := by
    intro k hk
    unfold levEff
    rw [if_neg hk]
  have hpow1 : ∀ k : Fin d, k ∉ A → (2 : ℕ) ^ levEff d A lev k = 1 := by
    intro k hk
    rw [hlevEff_out k hk]
    exact pow_zero 2
  have hsub1 : ∀ k : Fin d, k ∉ A → Subsingleton (Fin (2 ^ levEff d A lev k)) := by
    intro k hk
    rw [hpow1 k hk]
    infer_instance
  have hcard_out : ∀ k : Fin d, k ∉ A → Fintype.card (Fin (2 ^ levEff d A lev k)) = 1 := by
    intro k hk
    rw [hpow1 k hk]
    exact Fintype.card_fin 1
  have hinvcard : ∀ s : Finset (Fin d), ((2 : ℝ) ^ s.card)⁻¹ * (2 : ℝ) ^ s.card = 1 := by
    intro s
    exact inv_mul_cancel₀ (by positivity)
  have hcancel : ∀ X : ℝ, ((2 : ℝ) ^ A.card)⁻¹ * ((2 : ℝ) ^ A.card * X) = X := by
    intro X
    rw [← mul_assoc, hinvcard A, one_mul]
  have hI0y : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), 0 ≤ y k → y k ≤ 1 →
      interpCoord d 0 k g y
        = ∑ e : Fin 2, rhoEndpoint e (y k) * g (Function.update y k ((e : ℕ) : ℝ)) := by
    intro k g y hy0 hy1
    have ht : ∀ τ : Fin 2,
        g (Function.update y k ((τ : ℝ) / ((2 : ℝ) ^ 0))) *
            max (1 - |((2 : ℝ) ^ 0) * y k - (τ : ℝ)|) 0
          = g (Function.update y k ((τ : ℕ) : ℝ)) * max (1 - |y k - (τ : ℝ)|) 0 := by
      intro τ
      norm_num
    rw [interpCoord]
    simp only [ht]
    change (∑ τ : Fin 2, g (Function.update y k ((τ : ℕ) : ℝ)) * max (1 - |y k - (τ : ℝ)|) 0)
      = ∑ e : Fin 2, rhoEndpoint e (y k) * g (Function.update y k ((e : ℕ) : ℝ))
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hc0, hc1]
    have e1 : |y k - 0| = y k := by rw [sub_zero, abs_of_nonneg hy0]
    have e2 : |y k - 1| = 1 - y k := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [e1, e2]
    have hm0 : max (1 - y k) 0 = 1 - y k :=
      le_antisymm (max_le le_rfl (by linarith)) (le_max_left _ _)
    have hm1 : max (1 - (1 - y k)) 0 = y k := by
      rw [show (1 : ℝ) - (1 - y k) = y k by ring]
      exact le_antisymm (max_le le_rfl hy0) (le_max_left _ _)
    rw [hm0, hm1]
    have hr0 : rhoEndpoint (0 : Fin 2) (y k) = 1 - y k := by
      unfold rhoEndpoint
      rw [if_pos hv0]
    have hr1 : rhoEndpoint (1 : Fin 2) (y k) = y k := by
      unfold rhoEndpoint
      rw [if_neg (by rw [hv1]; norm_num)]
    rw [hr0, hr1]
    ring
  have hRHSsplit : ∀ (eps : (k : Fin d) → Fin 2)
      (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)),
      mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val) *
        (∏ k : Fin d,
          (if k ∈ A then
             max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
           else rhoEndpoint (eps k) (x k)))
      = ∑ ν : (k : Fin d) → Fin 3,
          ((∏ k : Fin d, if k ∈ A then weightStep (ν k) else if ν k = 0 then (1 : ℝ) else 0) *
            f (fun k : Fin d =>
              if k ∈ A then dyadicMid (lev k) ((a k).val) + shiftStep (ν k) * (hScale (lev k) / 2)
              else epsVal eps k)) *
          (∏ k : Fin d,
            (if k ∈ A then
               max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
             else rhoEndpoint (eps k) (x k))) := by
    intro eps a
    unfold mixedCenterDiff
    rw [Finset.sum_mul]
  have hT_out : ∀ (k : Fin d), k ∉ A → ∀ (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y k = x k →
      interpCoord d 0 k g y
        = ∑ e : Fin 2, rhoEndpoint e (x k) * g (Function.update y k ((e : ℕ) : ℝ)) := by
    intro k _ g y hy
    have hy0 : 0 ≤ y k := by rw [hy]; exact (hxk k).1
    have hy1 : y k ≤ 1 := by rw [hy]; exact (hxk k).2
    rw [hI0y k g y hy0 hy1, hy]
  have hT_in : ∀ (k : Fin d) (g : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ), y k = x k →
      deltaCoord d k (lev k) g y =
        ∑ a : Fin (2 ^ lev k), ∑ ν : Fin 3,
          (weightStep ν * max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a : ℕ) + 1)|) 0) *
            g (Function.update y k
              (dyadicMid (lev k) (a : ℕ) + shiftStep ν * (hScale (lev k) / 2))) := by
    intro k g y hy
    have hy0 : 0 ≤ y k := by rw [hy]; exact (hxk k).1
    have hy1 : y k ≤ 1 := by rw [hy]; exact (hxk k).2
    rw [statopia_math_node_2176147395_9d5c9b26 d k (lev k) g y hy0 hy1, hy]
  have hcardEps : (Fintype.card ((k : {k // k ∈ A}) → Fin 2) : ℝ) = (2 : ℝ) ^ A.card := by
    have h1 : Fintype.card ((k : {k // k ∈ A}) → Fin 2) = 2 ^ A.card := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    rw [h1]
    push_cast
    try rfl
  have hsplit : ∀ (X : Fin d → Type) [∀ k : Fin d, Fintype (X k)]
      (G : ((k : Fin d) → X k) → ℝ),
      (∑ J : (k : Fin d) → X k, G J)
        = ∑ r : (k : {k // k ∈ A}) → X k.1,
            ∑ q : (k : {k // k ∉ A}) → X k.1,
              G (fun k => if h : k ∈ A then r ⟨k, h⟩ else q ⟨k, h⟩) := by
    intro X _ G
    have h1 : (∑ J : (k : Fin d) → X k, G J)
        = ∑ p : (((k : {k // k ∈ A}) → X k.1) × ((k : {k // k ∉ A}) → X k.1)),
            G (fun k => if h : k ∈ A then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩) := by
      refine Finset.sum_nbij (s := Finset.univ) (t := Finset.univ)
        (fun J : (k : Fin d) → X k => ((fun k => J k.1), (fun k => J k.1))) ?_ ?_ ?_ ?_
      · intro J _
        exact Finset.mem_univ _
      · intro J _ J' _ heq
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        funext k
        by_cases h : k ∈ A
        · exact congrFun hfst ⟨k, h⟩
        · exact congrFun hsnd ⟨k, h⟩
      · intro p _
        refine ⟨(fun k => if h : k ∈ A then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩), Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ ?_
        · funext k
          exact dif_pos k.2
        · funext k
          exact dif_neg k.2
      · intro J _
        refine congrArg G (funext (fun k => ?_))
        by_cases h : k ∈ A
        · simp [dif_pos h]
        · simp [dif_neg h]
    have h2 : (∑ p : (((k : {k // k ∈ A}) → X k.1) × ((k : {k // k ∉ A}) → X k.1)),
        G (fun k => if h : k ∈ A then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩))
        = ∑ r : (k : {k // k ∈ A}) → X k.1,
            ∑ q : (k : {k // k ∉ A}) → X k.1,
              G (fun k => if h : k ∈ A then r ⟨k, h⟩ else q ⟨k, h⟩) := by
      have hb : (∑ p : (((k : {k // k ∈ A}) → X k.1) × ((k : {k // k ∉ A}) → X k.1)),
          G (fun k => if h : k ∈ A then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩))
          = ∑ p ∈ (Finset.univ : Finset ((k : {k // k ∈ A}) → X k.1)) ×ˢ
              (Finset.univ : Finset ((k : {k // k ∉ A}) → X k.1)),
            G (fun k => if h : k ∈ A then p.1 ⟨k, h⟩ else p.2 ⟨k, h⟩) := by
        refine Finset.sum_nbij
          (s := Finset.univ)
          (t := (Finset.univ : Finset ((k : {k // k ∈ A}) → X k.1)) ×ˢ
            (Finset.univ : Finset ((k : {k // k ∉ A}) → X k.1)))
          (fun x => x) ?_ ?_ ?_ ?_
        · intro x _
          simp
        · intro x _ y _ hxy
          exact hxy
        · intro y _
          exact ⟨y, Finset.mem_univ _, rfl⟩
        · intro x _
          rfl
      rw [hb, Finset.sum_product]
    rw [h1, h2]
  have hepsRed : ∀ (G : ((k : Fin d) → Fin 2) → ℝ),
      (∀ eps eps' : (k : Fin d) → Fin 2, (∀ k : Fin d, k ∉ A → eps k = eps' k) → G eps = G eps') →
      (∑ eps : (k : Fin d) → Fin 2, G eps)
        = (2 : ℝ) ^ A.card *
            ∑ q : (k : {k // k ∉ A}) → Fin 2,
              G (fun k => if h : k ∈ A then (0 : Fin 2) else q ⟨k, h⟩) := by
    intro G hG
    rw [hsplit (X := fun _ : Fin d => Fin 2) G, Finset.sum_comm]
    have hstep : ∀ q : (k : {k // k ∉ A}) → Fin 2,
        (∑ r : (k : {k // k ∈ A}) → Fin 2,
          G (fun k => if h : k ∈ A then r ⟨k, h⟩ else q ⟨k, h⟩))
          = (2 : ℝ) ^ A.card *
              G (fun k => if h : k ∈ A then (0 : Fin 2) else q ⟨k, h⟩) := by
      intro q
      have hconst : ∀ r : (k : {k // k ∈ A}) → Fin 2,
          G (fun k => if h : k ∈ A then r ⟨k, h⟩ else q ⟨k, h⟩)
            = G (fun k => if h : k ∈ A then (0 : Fin 2) else q ⟨k, h⟩) := by
        intro r
        refine hG _ _ (fun k hk => ?_)
        simp [hk]
      calc (∑ r : (k : {k // k ∈ A}) → Fin 2,
            G (fun k => if h : k ∈ A then r ⟨k, h⟩ else q ⟨k, h⟩))
          = ∑ _r : (k : {k // k ∈ A}) → Fin 2,
              G (fun k => if h : k ∈ A then (0 : Fin 2) else q ⟨k, h⟩) :=
            Finset.sum_congr rfl (fun r _ => hconst r)
        _ = (Fintype.card ((k : {k // k ∈ A}) → Fin 2)) •
              G (fun k => if h : k ∈ A then (0 : Fin 2) else q ⟨k, h⟩) := by
            rw [Finset.sum_const, Finset.card_univ]
        _ = (2 : ℝ) ^ A.card *
              G (fun k => if h : k ∈ A then (0 : Fin 2) else q ⟨k, h⟩) := by
            rw [nsmul_eq_mul, hcardEps]
    rw [Finset.sum_congr rfl (fun q _ => hstep q), Finset.mul_sum]

  have hindep : ∀ eps eps' : (k : Fin d) → Fin 2, (∀ k : Fin d, k ∉ A → eps k = eps' k) →
      (∑ a : (k : Fin d) → Fin (2 ^ levEff d A lev k),
        mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val) *
          ∏ k : Fin d,
            (if k ∈ A then
               max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
             else rhoEndpoint (eps k) (x k)))
      = (∑ a : (k : Fin d) → Fin (2 ^ levEff d A lev k),
        mixedCenterDiff d A lev f (epsVal eps') (fun k : Fin d => (a k).val) *
          ∏ k : Fin d,
            (if k ∈ A then
               max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
             else rhoEndpoint (eps' k) (x k))) := by
    intro eps eps' h
    apply Finset.sum_congr rfl
    intro a _
    have hm : mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val)
        = mixedCenterDiff d A lev f (epsVal eps') (fun k : Fin d => (a k).val) := by
      unfold mixedCenterDiff
      apply Finset.sum_congr rfl
      intro ν _
      have hf : (fun k : Fin d =>
            if k ∈ A then
              dyadicMid (lev k) ((a k).val) + shiftStep (ν k) * (hScale (lev k) / 2)
            else epsVal eps k)
          = (fun k : Fin d =>
            if k ∈ A then
              dyadicMid (lev k) ((a k).val) + shiftStep (ν k) * (hScale (lev k) / 2)
            else epsVal eps' k) := by
        funext k
        by_cases hk : k ∈ A
        · rw [if_pos hk, if_pos hk]
        · rw [if_neg hk, if_neg hk]
          unfold epsVal
          rw [h k hk]
      rw [hf]
    have hp : (∏ k : Fin d,
          (if k ∈ A then
             max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
           else rhoEndpoint (eps k) (x k)))
        = (∏ k : Fin d,
          (if k ∈ A then
             max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
           else rhoEndpoint (eps' k) (x k))) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases hk : k ∈ A
      · rw [if_pos hk, if_pos hk]
      · rw [if_neg hk, if_neg hk, h k hk]
    rw [hm, hp]
  rw [hepsRed (fun eps : (k : Fin d) → Fin 2 =>
      ∑ a : (k : Fin d) → Fin (2 ^ levEff d A lev k),
        mixedCenterDiff d A lev f (epsVal eps) (fun k : Fin d => (a k).val) *
          ∏ k : Fin d,
            (if k ∈ A then
               max (1 - |(2 : ℝ) ^ (lev k + 1) * x k - ((2 : ℝ) * (a k).val + 1)|) 0
             else rhoEndpoint (eps k) (x k))) hindep]
  rw [hcancel]
  conv_rhs => rw [Finset.sum_congr rfl (fun (q : (k : {k // k ∉ A}) → Fin 2) _ =>
    Finset.sum_congr rfl (fun (a : (k : Fin d) → Fin (2 ^ levEff d A lev k)) _ =>
      hRHSsplit (fun k => if h : k ∈ A then (0 : Fin 2) else q ⟨k, h⟩) a))]
  have hcardAC : (Fintype.card ((k : {k // k ∉ A}) → Fin (2 ^ levEff d A lev k)) : ℝ) = 1 := by
    have h1 : Fintype.card ((k : {k // k ∉ A}) → Fin (2 ^ levEff d A lev k)) = 1 := by
      rw [Fintype.card_pi]
      rw [Finset.prod_congr rfl (fun k _ => hcard_out k.1 k.2)]
      rw [Finset.prod_const, one_pow]
    rw [h1]
    norm_num
  have hdflt : (k : {k // k ∉ A}) → Fin (2 ^ levEff d A lev k.1) :=
    fun k => ⟨0, by rw [hpow1 k.1 k.2]; norm_num⟩
  have hlevEq : ∀ k : {k // k ∈ A}, 2 ^ levEff d A lev k.1 = 2 ^ lev k.1 :=
    fun k => by rw [hlevEff_in k.1 k.2]
  have hcastSumRev : ∀ (Y : ((k : {k // k ∈ A}) → Fin (2 ^ levEff d A lev k.1)) → ℝ),
      (∑ r' : (k : {k // k ∈ A}) → Fin (2 ^ levEff d A lev k.1), Y r')
        = ∑ r : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1),
            Y (fun k => ⟨(r k).val, by rw [hlevEq k]; exact (r k).isLt⟩) := by
    intro Y
    refine Finset.sum_nbij (t := Finset.univ)
      (fun r' : (k : {k // k ∈ A}) → Fin (2 ^ levEff d A lev k.1) =>
        fun k => (⟨(r' k).val, by rw [← hlevEq k]; exact (r' k).isLt⟩ :
          Fin (2 ^ lev k.1))) ?_ ?_ ?_ ?_
    · intro r' _
      exact Finset.mem_univ _
    · intro r' _ r'' _ heq
      funext k
      exact Fin.ext (congrArg (fun f : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1) => (f k).val) heq)
    · intro r _
      refine ⟨fun k => (⟨(r k).val, by rw [hlevEq k]; exact (r k).isLt⟩ :
        Fin (2 ^ levEff d A lev k.1)), Finset.mem_univ _, ?_⟩
      funext k
      exact Fin.ext rfl
    · intro r' _
      rfl
  have hqaColl : ∀ (W : ((k : {k // k ∉ A}) → Fin (2 ^ levEff d A lev k.1)) → ℝ),
      (∑ qa : (k : {k // k ∉ A}) → Fin (2 ^ levEff d A lev k.1), W qa) = W hdflt := by
    intro W
    have hconst : ∀ qa : (k : {k // k ∉ A}) → Fin (2 ^ levEff d A lev k.1), W qa = W hdflt := by
      intro qa
      congr 1
      funext k
      haveI := hsub1 k.1 k.2
      exact Subsingleton.elim _ _
    rw [Finset.sum_congr rfl (fun qa _ => hconst qa), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcardAC, one_mul]
  have hνColl : ∀ (rν : (k : {k // k ∈ A}) → Fin 3)
      (U V : ((k : {k // k ∉ A}) → Fin 3) → ℝ),
      (∑ qν : (k : {k // k ∉ A}) → Fin 3,
        ((∏ k : Fin d,
            (if k ∈ A then weightStep (if h : k ∈ A then rν ⟨k, h⟩ else qν ⟨k, h⟩)
             else if (if h : k ∈ A then rν ⟨k, h⟩ else qν ⟨k, h⟩) = (0 : Fin 3) then (1 : ℝ) else 0)) *
          U qν) * V qν)
        = ((∏ k : Fin d,
            (if k ∈ A then weightStep (if h : k ∈ A then rν ⟨k, h⟩ else (0 : Fin 3))
             else if (if h : k ∈ A then rν ⟨k, h⟩ else (0 : Fin 3)) = (0 : Fin 3) then (1 : ℝ) else 0)) *
          U (fun _ => (0 : Fin 3))) * V (fun _ => (0 : Fin 3)) := by
    intro rν U V
    refine Finset.sum_eq_single (fun _ : {k // k ∉ A} => (0 : Fin 3)) (fun qν _ hqν => ?_)
      (fun h => absurd (Finset.mem_univ _) h)
    have hex : ∃ k : {k // k ∉ A}, qν k ≠ 0 := by
      by_contra h
      exact hqν (funext (fun k => by by_contra h'; exact h ⟨k, h'⟩))
    obtain ⟨k0, hk0⟩ := hex
    have hc0 : (if h : k0.1 ∈ A then rν ⟨k0.1, h⟩ else qν ⟨k0.1, h⟩) ≠ 0 := by
      rw [dif_neg k0.2]
      exact hk0
    have hP : (∏ k : Fin d,
        (if k ∈ A then weightStep (if h : k ∈ A then rν ⟨k, h⟩ else qν ⟨k, h⟩)
         else if (if h : k ∈ A then rν ⟨k, h⟩ else qν ⟨k, h⟩) = (0 : Fin 3) then (1 : ℝ) else 0))
        = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k0.1) ?_
      rw [if_neg k0.2, if_neg hc0]
    rw [hP]
    ring
  have hrot : ∀ (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (F : α → β → γ → ℝ),
      (∑ a : α, ∑ b : β, ∑ c : γ, F a b c) = ∑ b : β, ∑ c : γ, ∑ a : α, F a b c := by
    intro α β γ _ _ _ F
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
  have hTensor := statopia_math_node_3394726366_e1e52e14 d A lev f x
    (fun k _ g y hy => hT_in k g y hy)
    (fun k hk g y hy => hT_out k hk g y hy)
  rw [hTensor]
  haveI hfinIte : ∀ k : Fin d, Fintype ((if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2)) := by
    intro k
    by_cases h : k ∈ A
    · rw [if_pos h]
      infer_instance
    · rw [if_neg h]
      infer_instance
  have hmem_univ_trans : ∀ {α β : Type} [Fintype α] (e : α = β) (x : β),
      x ∈ Eq.mp (congrArg Finset e) (Finset.univ : Finset α) := by
    intro α β _ e x
    cases e
    exact Finset.mem_univ x
  have hpiRed :
      ∀ (B : ((k : Fin d) → (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2)) → ℝ),
        (∑ I ∈ Fintype.piFinset (α := Fin d)
            (δ := fun k : Fin d => (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2))
            (fun k : Fin d =>
              if h : k ∈ A then
                Eq.mp (congrArg Finset (if_pos h).symm)
                  (Finset.univ : Finset (Fin (2 ^ lev k) × Fin 3))
              else
                Eq.mp (congrArg Finset (if_neg h).symm) (Finset.univ : Finset (Fin 2))), B I)
          = ∑ I : (k : Fin d) → (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2), B I := by
    intro B
    refine Finset.sum_nbij (t := Finset.univ)
      (fun I : (k : Fin d) → (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2) => I) ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_univ _
    · intro I _ J _ h
      exact h
    · intro J _
      have hmem : J ∈ Fintype.piFinset (α := Fin d)
          (δ := fun k : Fin d => (if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2))
          (fun k : Fin d =>
            if h : k ∈ A then
              Eq.mp (congrArg Finset (if_pos h).symm)
                (Finset.univ : Finset (Fin (2 ^ lev k) × Fin 3))
            else
              Eq.mp (congrArg Finset (if_neg h).symm) (Finset.univ : Finset (Fin 2))) := by
        rw [Fintype.mem_piFinset]
        intro k
        by_cases h : k ∈ A
        · rw [dif_pos h]
          exact hmem_univ_trans (if_pos h).symm (J k)
        · rw [dif_neg h]
          exact hmem_univ_trans (if_neg h).symm (J k)
      exact ⟨J, hmem, rfl⟩
    · intro I _
      rfl
  rw [hpiRed]
  let X : Fin d → Type := fun k => if k ∈ A then Fin (2 ^ lev k) × Fin 3 else Fin 2
  rw [hsplit (X := X)]
  have hrt : ∀ {α β : Type} (e : α = β) (x : α), Eq.mp e.symm (Eq.mp e x) = x := by
    intro α β e x
    cases e
    rfl
  have hrt' : ∀ {α β : Type} (e : α = β) (y : β), Eq.mp e (Eq.mp e.symm y) = y := by
    intro α β e y
    cases e
    rfl
  have hcastAC : ∀ k : {k // k ∉ A}, X k.1 = Fin 2 := fun k => if_neg k.2
  have hcastA : ∀ k : {k // k ∈ A}, X k.1 = (Fin (2 ^ lev k.1) × Fin 3) := fun k => if_pos k.2
  have hqcast : ∀ (G : ((k : {k // k ∉ A}) → X k.1) → ℝ),
      (∑ q : (k : {k // k ∉ A}) → X k.1, G q)
        = ∑ q' : (k : {k // k ∉ A}) → Fin 2,
            G (fun k => Eq.mp (hcastAC k).symm (q' k)) := by
    intro G
    refine Finset.sum_nbij (t := Finset.univ)
      (fun q : (k : {k // k ∉ A}) → X k.1 => fun k => Eq.mp (hcastAC k) (q k)) ?_ ?_ ?_ ?_
    · intro q _
      exact Finset.mem_univ _
    · intro q _ q' _ heq
      funext k
      have hk : Eq.mp (hcastAC k) (q k) = Eq.mp (hcastAC k) (q' k) := congrFun heq k
      have h3 := congrArg (Eq.mp (hcastAC k).symm) hk
      rwa [hrt (hcastAC k) (q k), hrt (hcastAC k) (q' k)] at h3
    · intro p _
      refine ⟨fun k => Eq.mp (hcastAC k).symm (p k), Finset.mem_univ _, ?_⟩
      funext k
      exact hrt' (hcastAC k) (p k)
    · intro q _
      exact congrArg G (funext (fun k => (hrt (hcastAC k) (q k)).symm))
  have hAcast : ∀ (H : ((k : {k // k ∈ A}) → X k.1) → ℝ),
      (∑ r' : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1) × Fin 3,
          H (fun k => Eq.mp (hcastA k).symm (r' k)))
        = ∑ r : (k : {k // k ∈ A}) → X k.1, H r := by
    intro H
    refine Finset.sum_nbij (t := Finset.univ)
      (fun r' : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1) × Fin 3 =>
        fun k => Eq.mp (hcastA k).symm (r' k)) ?_ ?_ ?_ ?_
    · intro r' _
      exact Finset.mem_univ _
    · intro r' _ r'' _ heq
      funext k
      have hk : Eq.mp (hcastA k).symm (r' k) = Eq.mp (hcastA k).symm (r'' k) := congrFun heq k
      have h3 := congrArg (Eq.mp (hcastA k)) hk
      rwa [hrt' (hcastA k) (r' k), hrt' (hcastA k) (r'' k)] at h3
    · intro p _
      refine ⟨fun k => Eq.mp (hcastA k) (p k), Finset.mem_univ _, ?_⟩
      funext k
      exact hrt (hcastA k) (p k)
    · intro r' _
      rfl
  simp only [← hAcast]
  simp only [hqcast]
  simp only [hsplit (X := fun k : Fin d => Fin (2 ^ levEff d A lev k))]
  simp only [hsplit (X := fun _ : Fin d => Fin 3)]
  simp only [hcastSumRev]
  simp only [hqaColl]
  simp only [hνColl]
  have hmergeSub : ∀ (G : ((k : {k // k ∈ A}) → Fin (2 ^ lev k.1) × Fin 3) → ℝ),
      (∑ r' : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1) × Fin 3, G r')
        = ∑ ra : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1),
            ∑ rq : (k : {k // k ∈ A}) → Fin 3, G (fun k => (ra k, rq k)) := by
    intro G
    have h1 : (∑ r' : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1) × Fin 3, G r')
        = ∑ p : (((k : {k // k ∈ A}) → Fin (2 ^ lev k.1)) ×
              ((k : {k // k ∈ A}) → Fin 3)),
            G (fun k => (p.1 k, p.2 k)) := by
      refine Finset.sum_nbij (s := Finset.univ) (t := Finset.univ)
        (fun r' : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1) × Fin 3 =>
          ((fun k => (r' k).1), (fun k => (r' k).2))) ?_ ?_ ?_ ?_
      · intro r' _
        exact Finset.mem_univ _
      · intro r' _ r'' _ heq
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        funext k
        exact Prod.ext (congrFun hfst k) (congrFun hsnd k)
      · intro p _
        refine ⟨(fun k => (p.1 k, p.2 k)), Finset.mem_univ _, ?_⟩
        exact Prod.ext rfl rfl
      · intro r' _
        rfl
    have h2 : (∑ p : (((k : {k // k ∈ A}) → Fin (2 ^ lev k.1)) ×
            ((k : {k // k ∈ A}) → Fin 3)), G (fun k => (p.1 k, p.2 k)))
        = ∑ ra : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1),
            ∑ rq : (k : {k // k ∈ A}) → Fin 3, G (fun k => (ra k, rq k)) := by
      have hb : (∑ p : (((k : {k // k ∈ A}) → Fin (2 ^ lev k.1)) ×
            ((k : {k // k ∈ A}) → Fin 3)), G (fun k => (p.1 k, p.2 k)))
          = ∑ p ∈ (Finset.univ : Finset ((k : {k // k ∈ A}) → Fin (2 ^ lev k.1))) ×ˢ
              (Finset.univ : Finset ((k : {k // k ∈ A}) → Fin 3)),
              G (fun k => (p.1 k, p.2 k)) := by
        refine Finset.sum_nbij (s := Finset.univ)
          (t := (Finset.univ : Finset ((k : {k // k ∈ A}) → Fin (2 ^ lev k.1))) ×ˢ
            (Finset.univ : Finset ((k : {k // k ∈ A}) → Fin 3)))
          (fun x => x) ?_ ?_ ?_ ?_
        · intro x _
          simp
        · intro x _ y _ hxy
          exact hxy
        · intro y _
          exact ⟨y, Finset.mem_univ _, rfl⟩
        · intro x _
          rfl
      rw [hb, Finset.sum_product]
    rw [h1, h2]
  simp only [hmergeSub]
  conv_rhs => rw [hrot]
  refine Finset.sum_congr rfl (fun (ra : (k : {k // k ∈ A}) → Fin (2 ^ lev k.1)) _ =>
    Finset.sum_congr rfl (fun (rq : (k : {k // k ∈ A}) → Fin 3) _ =>
      Finset.sum_congr rfl (fun (q : (k : {k // k ∉ A}) → Fin 2) _ => ?_)))
  have hcastrw : ∀ {α β : Type} (e1 e2 : β = α) (y : α), Eq.mp e1 (Eq.mp e2.symm y) = y := by
    intro α β e1 e2 y
    cases e1
    cases e2
    rfl
  have hfacd : ∀ (k : Fin d) (w hh : (k ∈ A) → ℝ) (r : ¬(k ∈ A) → ℝ),
      (if hk : k ∈ A then w hk * hh hk else r hk)
        = (if hk : k ∈ A then w hk else 1) * (if hk : k ∈ A then hh hk else r hk) := by
    intro k w hh r
    by_cases h : k ∈ A
    · simp only [dif_pos h]
    · simp only [dif_neg h, one_mul]
  have hmul : ∀ (P Q F : ℝ), (P * F) * Q = (P * Q) * F := by
    intro P Q F
    ring
  rw [hmul]
  rw [← Finset.prod_mul_distrib]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    by_cases hk : k ∈ A
    · simp only [hfacd, dif_pos hk, if_pos hk, hcastrw]
    · simp only [hfacd, dif_neg hk, if_neg hk, hcastrw, if_pos trivial, one_mul]
  · apply congrArg f
    funext k
    by_cases hk : k ∈ A
    · simp only [dif_pos hk, if_pos hk, hcastrw]
    · simp only [dif_neg hk, if_neg hk, hcastrw, epsVal]
  /- @proof-region region.target-node.session.823aedf1a20de291 end -/

end

end Statlib.Imported

