import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base

open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem vector_relu_serial_8d6e3160 : ∀ (d m e L₁ L₂ : ℕ)
    (N₁ : VectorReLUNet d m L₁) (N₂ : VectorReLUNet m e L₂),
    ∃ P : VectorReLUNet d e (L₁ + L₂),
      P.eval = N₂.eval ∘ N₁.eval ∧
      P.width ≤ max N₁.width N₂.width ∧
      P.ssnp ≤ N₂.ssnp * N₁.ssnp := by
  /- @proof-region region.target-node.session.fcae746dca91e8d8 begin -/
  intro d m e L₁ L₂ N₁ N₂
  let p (r : ℕ) := if r ≤ L₁ then N₁.p r else N₂.p (r - L₁)
  have hp₁ (r : ℕ) (h : r ≤ L₁) : p r = N₁.p r := if_pos h
  have hp₂ (t : ℕ) (h : 0 < t) : p (L₁ + t) = N₂.p t := by
    dsimp [p]
    rw [if_neg (by omega : ¬ L₁ + t ≤ L₁), Nat.add_sub_cancel_left]
  have hp₂' (r : ℕ) (h : L₁ < r) : p r = N₂.p (r - L₁) := if_neg (by omega)
  have hIn : p 0 = d := (hp₁ 0 (Nat.zero_le _)).trans N₁.inputWidth
  have hOut : p (L₁ + L₂ + 1) = e := by
    rw [show L₁ + L₂ + 1 = L₁ + (L₂ + 1) by omega, hp₂ _ (by omega), N₂.outputWidth]
  let k₁ : Fin (L₁ + 1) := ⟨L₁, by omega⟩
  let k₂ : Fin (L₂ + 1) := ⟨0, by omega⟩
  let c (j : Fin (N₂.p 0)) : Fin (N₁.p (L₁ + 1)) :=
    Fin.cast (N₂.inputWidth.trans N₁.outputWidth.symm) j
  let W (k : Fin (L₁ + L₂ + 1)) : Matrix (Fin (p (k.val + 1))) (Fin (p k.val)) ℝ :=
    fun i j => if h : k.val < L₁ then
      N₁.weight ⟨k.val, by omega⟩ (Fin.cast (hp₁ (k.val + 1) (by omega)) i) (Fin.cast (hp₁ k.val (by omega)) j)
    else if h' : k.val = L₁ then
      ∑ a : Fin (N₂.p 0),
        N₂.weight k₂ (Fin.cast ((congrArg (fun r => p (r + 1)) h').trans (hp₂ 1 (by omega))) i) a *
          N₁.weight k₁ (c a) (Fin.cast ((congrArg p h').trans (hp₁ _ le_rfl)) j)
    else
      N₂.weight ⟨k.val - L₁, by omega⟩
        (Fin.cast ((hp₂' (k.val + 1) (by omega)).trans
          (congrArg N₂.p (show k.val + 1 - L₁ = (k.val - L₁) + 1 by omega))) i)
        (Fin.cast (hp₂' _ (by omega)) j)
  let b (k : Fin (L₁ + L₂ + 1)) : Fin (p (k.val + 1)) → ℝ :=
    fun i => if h : k.val < L₁ then
      N₁.bias ⟨k.val, by omega⟩ (Fin.cast (hp₁ (k.val + 1) (by omega)) i)
    else if h' : k.val = L₁ then
      let i₂ := Fin.cast ((congrArg (fun r => p (r + 1)) h').trans (hp₂ 1 (by omega))) i
      (∑ a : Fin (N₂.p 0), N₂.weight k₂ i₂ a * N₁.bias k₁ (c a)) + N₂.bias k₂ i₂
    else
      N₂.bias ⟨k.val - L₁, by omega⟩
        (Fin.cast ((hp₂' (k.val + 1) (by omega)).trans
          (congrArg N₂.p (show k.val + 1 - L₁ = (k.val - L₁) + 1 by omega))) i)
  let P : VectorReLUNet d e (L₁ + L₂) :=
    ⟨p, hIn, hOut, by
      intro r
      by_cases h : r.val ≤ L₁
      · rw [hp₁ _ h]
        exact N₁.positiveWidth ⟨r.val, by omega⟩
      · rw [hp₂' _ (by omega)]
        exact N₂.positiveWidth ⟨r.val - L₁, by omega⟩, W, b⟩
  let pre (r : ℕ) (h : r < L₁) : Fin (L₁ + L₂ + 1) := ⟨r, by omega⟩
  let post (t : ℕ) (h : t ≤ L₂) : Fin (L₁ + L₂ + 1) := ⟨L₁ + t, by omega⟩
  have wpre (r : ℕ) (h : r < L₁) (i : Fin (p (r + 1))) (j : Fin (p r)) :
      P.weight (pre r h) i j = N₁.weight ⟨r, by omega⟩
        (Fin.cast (hp₁ (r + 1) (by omega)) i) (Fin.cast (hp₁ r (by omega)) j) := by
    change W (pre r h) i j = _
    simp only [W, pre, dif_pos h]
  have bpre (r : ℕ) (h : r < L₁) (i : Fin (p (r + 1))) :
      P.bias (pre r h) i = N₁.bias ⟨r, by omega⟩ (Fin.cast (hp₁ (r + 1) (by omega)) i) := by
    change b (pre r h) i = _
    simp only [b, pre, dif_pos h]
  have wfuse (i : Fin (p (L₁ + 1))) (j : Fin (p L₁)) :
      P.weight (post 0 (Nat.zero_le _)) i j = ∑ a : Fin (N₂.p 0),
        N₂.weight k₂ (Fin.cast (hp₂ 1 (by omega)) i) a *
          N₁.weight k₁ (c a) (Fin.cast (hp₁ L₁ le_rfl) j) := by
    change W (post 0 (Nat.zero_le _)) i j = _
    simp only [W, post, Nat.add_zero, lt_irrefl, dif_neg, dif_pos, not_false_eq_true, eq_self]
  have bfuse (i : Fin (p (L₁ + 1))) :
      P.bias (post 0 (Nat.zero_le _)) i = (∑ a : Fin (N₂.p 0),
        N₂.weight k₂ (Fin.cast (hp₂ 1 (by omega)) i) a * N₁.bias k₁ (c a)) +
          N₂.bias k₂ (Fin.cast (hp₂ 1 (by omega)) i) := by
    change b (post 0 (Nat.zero_le _)) i = _
    simp only [b, post, Nat.add_zero, lt_irrefl, dif_neg, dif_pos, not_false_eq_true, eq_self]
  have wpost (t : ℕ) (ht : 0 < t) (h : t ≤ L₂)
      (i : Fin (p (L₁ + (t + 1)))) (j : Fin (p (L₁ + t))) :
      P.weight (post t h) i j = N₂.weight ⟨t, by omega⟩
        (Fin.cast (hp₂ (t + 1) (by omega)) i) (Fin.cast (hp₂ t ht) j) := by
    change W (post t h) i j = _
    simp only [W, post, dif_neg (show ¬ L₁ + t < L₁ by omega),
      dif_neg (show L₁ + t ≠ L₁ by omega)]
    let F (u : Fin (L₂ + 1)) (hr : p (L₁ + (t + 1)) = N₂.p (u.val + 1))
        (hc : p (L₁ + t) = N₂.p u.val) := N₂.weight u (Fin.cast hr i) (Fin.cast hc j)
    have aux (u v : Fin (L₂ + 1)) (he : u = v)
        (hu : p (L₁ + (t + 1)) = N₂.p (u.val + 1)) (ju : p (L₁ + t) = N₂.p u.val)
        (hv : p (L₁ + (t + 1)) = N₂.p (v.val + 1)) (jv : p (L₁ + t) = N₂.p v.val) :
        F u hu ju = F v hv jv := by subst v; rfl
    apply aux
    apply Fin.ext
    exact Nat.add_sub_cancel_left L₁ t
  have bpost (t : ℕ) (ht : 0 < t) (h : t ≤ L₂) (i : Fin (p (L₁ + (t + 1)))) :
      P.bias (post t h) i = N₂.bias ⟨t, by omega⟩ (Fin.cast (hp₂ (t + 1) (by omega)) i) := by
    change b (post t h) i = _
    simp only [b, post, dif_neg (show ¬ L₁ + t < L₁ by omega),
      dif_neg (show L₁ + t ≠ L₁ by omega)]
    let F (u : Fin (L₂ + 1)) (hr : p (L₁ + (t + 1)) = N₂.p (u.val + 1)) :=
      N₂.bias u (Fin.cast hr i)
    have aux (u v : Fin (L₂ + 1)) (he : u = v)
        (hu : p (L₁ + (t + 1)) = N₂.p (u.val + 1))
        (hv : p (L₁ + (t + 1)) = N₂.p (v.val + 1)) : F u hu = F v hv := by subst v; rfl
    apply aux
    apply Fin.ext
    exact Nat.add_sub_cancel_left L₁ t
  have sumCast {a b : ℕ} (h : a = b) (f : Fin b → ℝ) :
      (∑ j : Fin a, f (Fin.cast h j)) = ∑ j : Fin b, f j := by
    exact Fintype.sum_equiv (finCongr h) _ _ (fun _ => rfl)
  refine ⟨P, ?_, ?_, ?_⟩
  · funext x i
    have hpre (r : ℕ) (hr : r ≤ L₁) (j : Fin (p r)) :
        P.hiddenEval x r (by omega) j = N₁.hiddenEval x r hr (Fin.cast (hp₁ r hr) j) := by
      induction r with
      | zero =>
        change x (Fin.cast hIn j) = x (Fin.cast N₁.inputWidth (Fin.cast (hp₁ 0 hr) j))
        rw [Fin.cast_trans]
      | succ r ih =>
        change max (P.affine (pre r (by omega)) (P.hiddenEval x r (by omega)) j) 0 = _
        rw [VectorReLUNet.hiddenEval]
        unfold VectorReLUNet.affine
        simp only [wpre, bpre, ih (by omega)]
        rw [sumCast (hp₁ r (by omega)) (fun v =>
          N₁.weight ⟨r, by omega⟩ (Fin.cast (hp₁ (r + 1) hr) j) v * N₁.hiddenEval x r (by omega) v)]
    have hf (j : Fin (p (L₁ + 1))) :
        P.affine (post 0 (Nat.zero_le _)) (P.hiddenEval x L₁ (by omega)) j =
          N₂.affine k₂ (N₂.hiddenEval (N₁.eval x) 0 (Nat.zero_le _))
            (Fin.cast (hp₂ 1 (by omega)) j) := by
      unfold VectorReLUNet.affine
      simp only [wfuse, bfuse, hpre L₁ le_rfl]
      have hz (a : Fin (N₂.p 0)) : N₂.hiddenEval (N₁.eval x) 0 (Nat.zero_le _) a =
          (∑ v : Fin (N₁.p L₁), N₁.weight k₁ (c a) v * N₁.hiddenEval x L₁ le_rfl v) +
            N₁.bias k₁ (c a) := rfl
      let u := N₂.weight k₂ (Fin.cast (hp₂ 1 (by omega)) j)
      let A (a : Fin (N₂.p 0)) := N₁.weight k₁ (c a)
      let z := N₁.hiddenEval x L₁ le_rfl
      have hsum : (∑ v : Fin (p L₁), (∑ a, u a * A a (Fin.cast (hp₁ L₁ le_rfl) v)) *
          z (Fin.cast (hp₁ L₁ le_rfl) v)) = ∑ a, u a * (∑ v, A a v * z v) := by
        calc
          _ = ∑ v : Fin (N₁.p L₁), (∑ a, u a * A a v) * z v :=
            sumCast (hp₁ L₁ le_rfl) _
          _ = _ := by
            simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
      simp only [hz, mul_add, Finset.sum_add_distrib]
      let B := ∑ a, u a * N₁.bias k₁ (c a)
      let D := N₂.bias k₂ (Fin.cast (hp₂ 1 (by omega)) j)
      change (∑ v : Fin (p L₁), (∑ a, u a * A a (Fin.cast (hp₁ L₁ le_rfl) v)) *
          z (Fin.cast (hp₁ L₁ le_rfl) v)) + (B + D) =
        ((∑ a, u a * (∑ v, A a v * z v)) + B) + D
      rw [hsum, add_assoc]
    have hsuf (t : ℕ) (ht : 0 < t) (ht' : t ≤ L₂) (j : Fin (p (L₁ + t))) :
        P.hiddenEval x (L₁ + t) (by omega) j =
          N₂.hiddenEval (N₁.eval x) t ht' (Fin.cast (hp₂ t ht) j) := by
      induction t with
      | zero => omega
      | succ t ih =>
        cases t with
        | zero =>
          change max (P.affine (post 0 (Nat.zero_le _)) (P.hiddenEval x L₁ (by omega)) j) 0 = _
          rw [VectorReLUNet.hiddenEval, hf]
        | succ t =>
          change max (P.affine (post (t + 1) (by omega))
            (P.hiddenEval x (L₁ + (t + 1)) (by omega)) j) 0 = _
          rw [VectorReLUNet.hiddenEval]
          unfold VectorReLUNet.affine
          simp only [wpost (t + 1) (by omega), bpost (t + 1) (by omega), ih (by omega) (by omega)]
          rw [sumCast (hp₂ (t + 1) (by omega)) (fun v => N₂.weight ⟨t + 1, by omega⟩
            (Fin.cast (hp₂ (t + 1 + 1) (by omega)) j) v * N₂.hiddenEval (N₁.eval x) (t + 1) (by omega) v)]
    by_cases h : L₂ = 0
    · have aux (t : ℕ) (ht : t ≤ L₂) (he : t = L₂)
          (hout : p (L₁ + t + 1) = e) (hout₂ : N₂.p (t + 1) = e) :
          P.affine (post t ht) (P.hiddenEval x (L₁ + t) (by omega)) (Fin.cast hout.symm i) =
          N₂.affine ⟨t, by omega⟩ (N₂.hiddenEval (N₁.eval x) t ht) (Fin.cast hout₂.symm i) := by
        obtain rfl : t = 0 := he.trans h
        have hh := hf (Fin.cast hout.symm i)
        rw [Fin.cast_cast] at hh
        exact hh
      exact aux L₂ le_rfl rfl hOut N₂.outputWidth
    · change P.affine (post L₂ le_rfl) (P.hiddenEval x (L₁ + L₂) le_rfl)
        (Fin.cast hOut.symm i) = _
      simp only [Function.comp_apply, VectorReLUNet.eval, VectorReLUNet.affine,
        wpost L₂ (by omega), bpost L₂ (by omega), hsuf L₂ (by omega) le_rfl, Fin.cast_trans]
      rw [sumCast (hp₂ L₂ (by omega)) (fun v => N₂.weight ⟨L₂, by omega⟩
        (Fin.cast N₂.outputWidth.symm i) v * N₂.hiddenEval (N₁.eval x) L₂ le_rfl v)]
  · unfold VectorReLUNet.width
    apply Finset.sup_le
    intro r _
    change p r.val ≤ max _ _
    by_cases h : r.val ≤ L₁
    · rw [hp₁ _ h]
      exact le_trans (Finset.le_sup (f := fun k : Fin (L₁ + 2) => N₁.p k.val)
        (Finset.mem_univ ⟨r.val, by omega⟩)) (le_max_left _ _)
    · rw [hp₂' _ (by omega)]
      exact le_trans (Finset.le_sup (f := fun k : Fin (L₂ + 2) => N₂.p k.val)
        (Finset.mem_univ ⟨r.val - L₁, by omega⟩)) (le_max_right _ _)
  · let tr {a b : ℕ} (h : a = b) (I : Finset (Fin a)) := I.map (finCongr h).toEmbedding
    have memtr {a b : ℕ} (h : a = b) (I : Finset (Fin a)) (i : Fin b) :
        i ∈ tr h I ↔ Fin.cast h.symm i ∈ I := by
      subst b
      simp [tr]
    have trfull {a b : ℕ} (h : a = b) : tr h Finset.univ = Finset.univ :=
      Finset.map_univ_equiv _
    have adm0 (I : Finset (Fin (p 0))) (hI : P.admissible 0 I) :
        N₁.admissible 0 (tr (hp₁ 0 (Nat.zero_le _)) I) := by
      change I = Finset.univ at hI
      change tr _ I = Finset.univ
      rw [hI, trfull]
    have admPre (r : ℕ) (hr : r ≤ L₁) (I : Finset (Fin (p r))) (hI : P.admissible r I) :
        N₁.admissible r (tr (hp₁ r hr) I) := by
      cases r with
      | zero => exact adm0 I hI
      | succ r =>
        have h : r < L₁ := by omega
        have h' : r < L₁ + L₂ := by omega
        simp only [VectorReLUNet.admissible, dif_pos h, dif_pos h'] at hI ⊢
        intro i j hi hj hij ho
        let a := hp₁ (r + 1) hr
        have hi' := (memtr a I i).mp hi
        have hj' := (memtr a I j).mp hj
        apply hI (Fin.cast a.symm i) (Fin.cast a.symm j) hi' hj'
        · intro he
          apply hij
          have := congrArg (Fin.cast a) he
          simpa only [Fin.cast_cast, Fin.cast_eq_self] using this
        · apply Prod.ext
          · funext v
            change P.weight (pre r h) (Fin.cast a.symm i) v = -P.weight (pre r h) (Fin.cast a.symm j) v
            have he : N₁.weight ⟨r, by omega⟩ i (Fin.cast (hp₁ r (by omega)) v) =
                -N₁.weight ⟨r, by omega⟩ j (Fin.cast (hp₁ r (by omega)) v) :=
              congrFun (congrArg Prod.fst ho) _
            simpa only [wpre r h, Fin.cast_cast, Fin.cast_eq_self] using he
          · change P.bias (pre r h) (Fin.cast a.symm i) = -P.bias (pre r h) (Fin.cast a.symm j)
            have he : N₁.bias ⟨r, by omega⟩ i = -N₁.bias ⟨r, by omega⟩ j := congrArg Prod.snd ho
            simpa only [bpre r h, Fin.cast_cast, Fin.cast_eq_self] using he
    have admFuse (I : Finset (Fin (p (L₁ + 1)))) (hI : P.admissible (L₁ + 1) I) :
        N₂.admissible 1 (tr (hp₂ 1 (by omega)) I) := by
      by_cases h : 0 < L₂
      · have h' : L₁ < L₁ + L₂ := by omega
        simp only [VectorReLUNet.admissible, dif_pos h, dif_pos h'] at hI ⊢
        intro i j hi hj hij ho
        let a := hp₂ 1 (by omega)
        have hi' := (memtr a I i).mp hi
        have hj' := (memtr a I j).mp hj
        apply hI (Fin.cast a.symm i) (Fin.cast a.symm j) hi' hj'
        · intro he
          apply hij
          have := congrArg (Fin.cast a) he
          simpa only [Fin.cast_cast, Fin.cast_eq_self] using this
        · have hw (v : Fin (N₂.p 0)) : N₂.weight k₂ i v = -(N₂.weight k₂ j v) :=
            congrFun (congrArg Prod.fst ho) v
          have hb : N₂.bias k₂ i = -(N₂.bias k₂ j) := congrArg Prod.snd ho
          apply Prod.ext
          · funext v
            change P.weight (post 0 (Nat.zero_le _)) (Fin.cast a.symm i) v =
              -P.weight (post 0 (Nat.zero_le _)) (Fin.cast a.symm j) v
            simp only [wfuse, Fin.cast_cast, Fin.cast_eq_self, hw, neg_mul, Finset.sum_neg_distrib]
          · change P.bias (post 0 (Nat.zero_le _)) (Fin.cast a.symm i) =
              -P.bias (post 0 (Nat.zero_le _)) (Fin.cast a.symm j)
            simp only [bfuse, Fin.cast_cast, Fin.cast_eq_self, hw, hb, neg_mul, Finset.sum_neg_distrib]
            ring
      · have h' : ¬ L₁ < L₁ + L₂ := by omega
        simp only [VectorReLUNet.admissible, dif_neg h, dif_neg h'] at hI ⊢
        rw [hI, trfull]
    have admPost (t : ℕ) (ht : 0 < t) (hs : t ≤ L₂ + 1)
        (I : Finset (Fin (p (L₁ + t)))) (hI : P.admissible (L₁ + t) I) :
        N₂.admissible t (tr (hp₂ t ht) I) := by
      cases t with
      | zero => omega
      | succ t =>
        by_cases ht₀ : t = 0
        · subst t
          exact admFuse I hI
        by_cases h : t < L₂
        · have h' : L₁ + t < L₁ + L₂ := by omega
          change P.admissible ((L₁ + t) + 1) I at hI
          simp only [VectorReLUNet.admissible, dif_pos h, dif_pos h'] at hI ⊢
          intro i j hi hj hij ho
          let a := hp₂ (t + 1) ht
          have hi' := (memtr a I i).mp hi
          have hj' := (memtr a I j).mp hj
          apply hI (Fin.cast a.symm i) (Fin.cast a.symm j) hi' hj'
          · intro he
            apply hij
            have := congrArg (Fin.cast a) he
            simpa only [Fin.cast_cast, Fin.cast_eq_self] using this
          · apply Prod.ext
            · funext v
              change P.weight (post t (by omega)) (Fin.cast a.symm i) v =
                -P.weight (post t (by omega)) (Fin.cast a.symm j) v
              have he : N₂.weight ⟨t, by omega⟩ i (Fin.cast (hp₂ t (by omega)) v) =
                  -N₂.weight ⟨t, by omega⟩ j (Fin.cast (hp₂ t (by omega)) v) :=
                congrFun (congrArg Prod.fst ho) _
              simpa only [wpost t (by omega), Fin.cast_cast, Fin.cast_eq_self] using he
            · change P.bias (post t (by omega)) (Fin.cast a.symm i) =
                -P.bias (post t (by omega)) (Fin.cast a.symm j)
              have he : N₂.bias ⟨t, by omega⟩ i = -N₂.bias ⟨t, by omega⟩ j := congrArg Prod.snd ho
              simpa only [bpost t (by omega), Fin.cast_cast, Fin.cast_eq_self] using he
        · have h' : ¬ L₁ + t < L₁ + L₂ := by omega
          change P.admissible ((L₁ + t) + 1) I at hI
          simp only [VectorReLUNet.admissible, dif_neg h, dif_neg h'] at hI ⊢
          rw [hI, trfull]
    have snonneg {a b n : ℕ} (N : VectorReLUNet a b n) (k : Fin (n + 1)) (I J) :
        0 ≤ N.submatrixNorm k I J := by
      unfold VectorReLUNet.submatrixNorm
      split <;> first | exact le_rfl | exact norm_nonneg _
    have sbdd {a b n : ℕ} (N : VectorReLUNet a b n) (k : Fin (n + 1)) :
        BddAbove {s : ℝ | ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧
          s = N.submatrixNorm k I J} := by
      apply Set.Finite.bddAbove
      apply (Set.finite_range (fun z : Finset (Fin (N.p (k.val + 1))) × Finset (Fin (N.p k.val)) =>
        N.submatrixNorm k z.1 z.2)).subset
      rintro s ⟨I, J, _, _, rfl⟩
      exact ⟨(I, J), rfl⟩
    have sle {a b n : ℕ} (N : VectorReLUNet a b n) (k : Fin (n + 1)) (I J)
        (hI : N.admissible (k.val + 1) I) (hJ : N.admissible k.val J) :
        N.submatrixNorm k I J ≤ N.layerSSNP k :=
      le_csSup (sbdd N k) ⟨I, J, hI, hJ, rfl⟩
    have lnonneg {a b n : ℕ} (N : VectorReLUNet a b n) (k : Fin (n + 1)) : 0 ≤ N.layerSSNP k := by
      let S := {s : ℝ | ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧
        s = N.submatrixNorm k I J}
      change 0 ≤ sSup S
      by_cases h : S.Nonempty
      · obtain ⟨s, I, J, hI, hJ, rfl⟩ := h
        exact (snonneg N k I J).trans (sle N k I J hI hJ)
      · have hempty : S = ∅ := by
          ext s
          exact ⟨fun hs => (h ⟨s, hs⟩).elim, fun hs => hs.elim⟩
        rw [hempty, Real.sSup_empty]
    have layerBound {a b n : ℕ} (N : VectorReLUNet a b n) (k : Fin (n + 1))
        (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ I J, N.admissible (k.val + 1) I →
          N.admissible k.val J → N.submatrixNorm k I J ≤ C) : N.layerSSNP k ≤ C := by
      let S := {s : ℝ | ∃ I J, N.admissible (k.val + 1) I ∧ N.admissible k.val J ∧
        s = N.submatrixNorm k I J}
      change sSup S ≤ C
      by_cases h : S.Nonempty
      · apply csSup_le h
        rintro s ⟨I, J, hI, hJ, rfl⟩
        exact hbound I J hI hJ
      · have hempty : S = ∅ := by
          ext s
          exact ⟨fun hs => (h ⟨s, hs⟩).elim, fun hs => hs.elim⟩
        rw [hempty, Real.sSup_empty]
        exact hC
    let op {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (M : Matrix a b ℝ) :=
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)
    have opval {a b : Type} [Fintype a] [Fintype b] [DecidableEq b] (M : Matrix a b ℝ)
        (x : EuclideanSpace ℝ b) (i : a) : (op M x).ofLp i = ∑ j, M i j * x.ofLp j := by
      change ((Matrix.toEuclideanLin M) x).ofLp i = _
      rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      rfl
    have normCoord {a b : Type} [Fintype a] [Fintype b] (e : a ≃ b)
        (x : EuclideanSpace ℝ a) (y : EuclideanSpace ℝ b)
        (h : ∀ i, x.ofLp i = y.ofLp (e i)) : ‖x‖ = ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      exact congrArg Real.sqrt (Fintype.sum_equiv e _ _ (fun i => by rw [h i]))
    have opReindex {a b a' b' : Type} [Fintype a] [Fintype b] [Fintype a'] [Fintype b']
        [DecidableEq b] [DecidableEq b'] (er : a ≃ a') (ec : b ≃ b')
        (M : Matrix a b ℝ) (M' : Matrix a' b' ℝ) (h : ∀ i j, M i j = M' (er i) (ec j)) :
        ‖op M‖ ≤ ‖op M'‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
      intro x
      let y : EuclideanSpace ℝ b' := WithLp.toLp 2 (fun j => x.ofLp (ec.symm j))
      have hy (j : b) : x.ofLp j = y.ofLp (ec j) := by
        change x.ofLp j = x.ofLp (ec.symm (ec j))
        rw [Equiv.symm_apply_apply]
      have hxy : ‖x‖ = ‖y‖ := normCoord ec x y hy
      have hM : ‖op M x‖ = ‖op M' y‖ := by
        apply normCoord er
        intro i
        rw [opval, opval]
        exact Fintype.sum_equiv ec _ _ (fun j => by rw [h i j, hy j])
      rw [hM, hxy]
      exact (op M').le_opNorm y
    have opMul {a b c : Type} [Fintype a] [Fintype b] [Fintype c] [DecidableEq b]
        [DecidableEq c] (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
        ‖op (A * B)‖ ≤ ‖op A‖ * ‖op B‖ := by
      have hh : op (A * B) = (op A).comp (op B) := by
        ext x i
        change ((Matrix.toEuclideanLin (A * B)) x).ofLp i =
          ((Matrix.toEuclideanLin A) ((Matrix.toEuclideanLin B) x)).ofLp i
        simp only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [hh]
      exact ContinuousLinearMap.opNorm_comp_le _ _
    let etr {a b : ℕ} (h : a = b) (I : Finset (Fin a)) :
        {i : Fin a // i ∈ I} ≃ {i : Fin b // i ∈ tr h I} :=
      (finCongr h).subtypeEquiv (fun i => by
        change i ∈ I ↔ Fin.cast h i ∈ tr h I
        rw [memtr, Fin.cast_cast, Fin.cast_eq_self])
    have etr_val {a b : ℕ} (h : a = b) (I : Finset (Fin a)) (i : {i : Fin a // i ∈ I}) :
        (etr h I i).val = Fin.cast h i.val := rfl
    have copyBound {a b n a' b' n' : ℕ} (N : VectorReLUNet a b n) (M : VectorReLUNet a' b' n')
        (k : Fin (n + 1)) (l : Fin (n' + 1)) (hr : N.p (k.val + 1) = M.p (l.val + 1))
        (hc : N.p k.val = M.p l.val) (I : Finset (Fin (N.p (k.val + 1))))
        (J : Finset (Fin (N.p k.val)))
        (hw : ∀ i j, N.weight k i j = M.weight l (Fin.cast hr i) (Fin.cast hc j)) :
        N.submatrixNorm k I J ≤ M.submatrixNorm l (tr hr I) (tr hc J) := by
      by_cases h : I = ∅ ∨ J = ∅
      · simpa only [VectorReLUNet.submatrixNorm, if_pos h] using snonneg M l (tr hr I) (tr hc J)
      · have h' : ¬ (tr hr I = ∅ ∨ tr hc J = ∅) := by
          simpa only [tr, Finset.map_eq_empty] using h
        simp only [VectorReLUNet.submatrixNorm, if_neg h, if_neg h']
        apply opReindex (etr hr I) (etr hc J)
        intro i j
        exact hw i.val j.val
    have lpre (r : ℕ) (h : r < L₁) :
        P.layerSSNP (pre r h) ≤ N₁.layerSSNP ⟨r, by omega⟩ := by
      apply layerBound _ _ _ (lnonneg _ _)
      intro I J hI hJ
      let hr := hp₁ (r + 1) (by omega)
      let hc := hp₁ r (by omega)
      exact (copyBound P N₁ (pre r h) ⟨r, by omega⟩ hr hc I J (wpre r h)).trans
        (sle N₁ ⟨r, by omega⟩ _ _ (admPre (r + 1) (by omega) I hI) (admPre r (by omega) J hJ))
    have lpost (t : ℕ) (ht : 0 < t) (h : t ≤ L₂) :
        P.layerSSNP (post t h) ≤ N₂.layerSSNP ⟨t, by omega⟩ := by
      apply layerBound _ _ _ (lnonneg _ _)
      intro I J hI hJ
      let hr := hp₂ (t + 1) (by omega)
      let hc := hp₂ t ht
      exact (copyBound P N₂ (post t h) ⟨t, by omega⟩ hr hc I J (wpost t ht h)).trans
        (sle N₂ ⟨t, by omega⟩ _ _ (admPost (t + 1) (by omega) (by omega) I hI)
          (admPost t ht (by omega) J hJ))
    have lfuse : P.layerSSNP (post 0 (Nat.zero_le _)) ≤ N₂.layerSSNP k₂ * N₁.layerSSNP k₁ := by
      have hC := mul_nonneg (lnonneg N₂ k₂) (lnonneg N₁ k₁)
      apply layerBound _ _ _ hC
      intro I J hI hJ
      by_cases hempty : I = ∅ ∨ J = ∅
      · simpa only [VectorReLUNet.submatrixNorm, if_pos hempty] using hC
      let hr := hp₂ 1 (by omega)
      let hc := hp₁ L₁ le_rfl
      let I' := tr hr I
      let J' := tr hc J
      let U₁ : Finset (Fin (N₁.p (L₁ + 1))) := Finset.univ
      let U₂ : Finset (Fin (N₂.p 0)) := Finset.univ
      have hU₁ : N₁.admissible (L₁ + 1) U₁ := by simp [VectorReLUNet.admissible, U₁]
      have hU₂ : N₂.admissible 0 U₂ := rfl
      have nU₁ : U₁ ≠ ∅ := by
        intro h
        have hz : (⟨0, N₁.positiveWidth ⟨L₁ + 1, by omega⟩⟩ : Fin (N₁.p (L₁ + 1))) ∈ U₁ := Finset.mem_univ _
        simpa only [h, Finset.notMem_empty] using hz
      have nU₂ : U₂ ≠ ∅ := by
        intro h
        have hz : (⟨0, N₂.positiveWidth ⟨0, by omega⟩⟩ : Fin (N₂.p 0)) ∈ U₂ := Finset.mem_univ _
        simpa only [h, Finset.notMem_empty] using hz
      have nI : I' ≠ ∅ := by
        intro h
        exact hempty (Or.inl (Finset.map_eq_empty.mp h))
      have nJ : J' ≠ ∅ := by
        intro h
        exact hempty (Or.inr (Finset.map_eq_empty.mp h))
      let A : Matrix {i // i ∈ I} (Fin (N₂.p 0)) ℝ := fun i a => N₂.weight k₂ (Fin.cast hr i.val) a
      let B : Matrix (Fin (N₂.p 0)) {j // j ∈ J} ℝ := fun a j => N₁.weight k₁ (c a) (Fin.cast hc j.val)
      let e₂ : Fin (N₂.p 0) ≃ {i // i ∈ U₂} := (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
      let e₁ : Fin (N₂.p 0) ≃ {i // i ∈ U₁} :=
        (finCongr (N₂.inputWidth.trans N₁.outputWidth.symm)).trans
          (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
      have ha : ‖op A‖ ≤ N₂.submatrixNorm k₂ I' U₂ := by
        rw [VectorReLUNet.submatrixNorm, if_neg (not_or.mpr ⟨nI, nU₂⟩)]
        apply opReindex (etr hr I) e₂
        intro i a
        rfl
      have hb : ‖op B‖ ≤ N₁.submatrixNorm k₁ U₁ J' := by
        rw [VectorReLUNet.submatrixNorm, if_neg (not_or.mpr ⟨nU₁, nJ⟩)]
        apply opReindex e₁ (etr hc J)
        intro a j
        rfl
      have hm : (P.weight (post 0 (Nat.zero_le _))).submatrix
          (fun i : {i // i ∈ I} => i.val) (fun j : {j // j ∈ J} => j.val) = A * B := by
        ext i j
        rw [Matrix.submatrix_apply, Matrix.mul_apply]
        exact wfuse i.val j.val
      rw [VectorReLUNet.submatrixNorm, if_neg hempty, hm]
      exact (opMul A B).trans (mul_le_mul
        (ha.trans (sle N₂ k₂ I' U₂ (admFuse I hI) hU₂))
        (hb.trans (sle N₁ k₁ U₁ J' hU₁ (admPre L₁ le_rfl J hJ)))
        (norm_nonneg _) (lnonneg N₂ k₂))
    let E := finCongr (show L₁ + (L₂ + 1) = L₁ + L₂ + 1 by omega)
    let F (i : Fin (L₁ + (L₂ + 1))) := P.layerSSNP (E i)
    have hP : P.ssnp = (∏ i : Fin L₁, P.layerSSNP (pre i.val i.isLt)) *
        (P.layerSSNP (post 0 (Nat.zero_le _)) *
          ∏ j : Fin L₂, P.layerSSNP (post j.succ.val (by have := j.isLt; simp only [Fin.val_succ]; omega))) := by
      unfold VectorReLUNet.ssnp
      calc
        _ = ∏ i, F i := (Fintype.prod_equiv E F P.layerSSNP (fun _ => rfl)).symm
        _ = (∏ i : Fin L₁, F (Fin.castAdd (L₂ + 1) i)) *
            (F (Fin.natAdd L₁ (0 : Fin (L₂ + 1))) *
              ∏ j : Fin L₂, F (Fin.natAdd L₁ j.succ)) := by
          rw [Fin.prod_univ_add, Fin.prod_univ_succ]
        _ = _ := rfl
    have h₁ : N₁.ssnp = (∏ i : Fin L₁, N₁.layerSSNP i.castSucc) * N₁.layerSSNP k₁ :=
      Fin.prod_univ_castSucc _
    have h₂ : N₂.ssnp = N₂.layerSSNP k₂ * ∏ j : Fin L₂, N₂.layerSSNP j.succ :=
      Fin.prod_univ_succ _
    have hpreProd : (∏ i : Fin L₁, P.layerSSNP (pre i.val i.isLt)) ≤
        ∏ i : Fin L₁, N₁.layerSSNP i.castSucc := by
      apply Finset.prod_le_prod (fun _ _ => lnonneg _ _)
      intro i _
      exact lpre i.val i.isLt
    have hpostProd : (∏ j : Fin L₂, P.layerSSNP (post j.succ.val (by have := j.succ.isLt; omega))) ≤
        ∏ j : Fin L₂, N₂.layerSSNP j.succ := by
      apply Finset.prod_le_prod (fun _ _ => lnonneg _ _)
      intro j _
      have hj := j.succ.isLt
      exact lpost j.succ.val (by rw [Fin.val_succ]; omega) (by omega)
    rw [hP, h₁, h₂]
    calc
      _ ≤ (∏ i : Fin L₁, N₁.layerSSNP i.castSucc) *
          ((N₂.layerSSNP k₂ * N₁.layerSSNP k₁) * ∏ j : Fin L₂, N₂.layerSSNP j.succ) := by
        apply mul_le_mul hpreProd
        · exact mul_le_mul lfuse hpostProd (Finset.prod_nonneg (fun _ _ => lnonneg _ _))
            (mul_nonneg (lnonneg N₂ k₂) (lnonneg N₁ k₁))
        · exact mul_nonneg (lnonneg _ _) (Finset.prod_nonneg (fun _ _ => lnonneg _ _))
        · exact Finset.prod_nonneg (fun _ _ => lnonneg _ _)
      _ = _ := by ring
  /- @proof-region region.target-node.session.fcae746dca91e8d8 end -/

end

end Statlib.Imported
