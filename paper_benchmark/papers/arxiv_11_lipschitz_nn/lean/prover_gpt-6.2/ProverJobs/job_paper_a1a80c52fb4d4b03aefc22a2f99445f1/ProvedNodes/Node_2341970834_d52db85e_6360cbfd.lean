import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Vocabulary
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.Base
import ProverJobs.job_paper_a1a80c52fb4d4b03aefc22a2f99445f1.ProvedNodes.Node_2737288498_154c45cc_73a8556a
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
theorem dyadic_tensor_hat_decomposition_d52db85e : ∀ (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 1 ≤ J) (f : UnitCube d → ℝ),
    let Detail := Σ A : {A : Finset (Fin d) // A.Nonempty}, Fin A.val.card → Fin J
    let r (lam : Detail) : ℕ := lam.1.val.card
    let active (lam : Detail) : Fin (r lam) ≃o ↥(lam.1.val) :=
      lam.1.val.orderIsoOfFin rfl
    let Inactive (lam : Detail) := {i : Fin d // i ∉ lam.1.val}
    let K (lam : Detail) (q : Fin (r lam)) : ℕ := 2 ^ (lam.2 q).val
    let h (lam : Detail) (q : Fin (r lam)) : ℝ := 1 / (K lam q : ℝ)
    let Cell (lam : Detail) := (q : Fin (r lam)) → Fin (K lam q)
    let Boundary (lam : Detail) := Inactive lam → Fin 2
    let w (j : Fin 3) : ℝ := if j = 1 then 1 else -(1 / 2)
    let node (n : ℕ) (a : Fin n) (j : Fin 3) : Set.Icc (0 : ℝ) 1 :=
      ⟨((a.val : ℝ) + (j.val : ℝ) / 2) / (n : ℝ), by
        have hn : (0 : ℝ) < (n : ℝ) := by
          exact_mod_cast Nat.zero_lt_of_lt a.isLt
        have ha : (a.val : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt a.isLt
        have hj : (j.val : ℝ) ≤ 2 := by
          exact_mod_cast (Nat.le_of_lt_succ j.isLt : j.val ≤ 2)
        constructor
        · positivity
        · apply (div_le_one₀ hn).2
          linarith⟩
    let point (lam : Detail) (eps : Boundary lam) (a : Cell lam)
        (nu : Fin (r lam) → Fin 3) : UnitCube d :=
      fun i => if hi : i ∈ lam.1.val then
        let q := (active lam).symm ⟨i, hi⟩
        node (K lam q) (a q) (nu q)
      else
        let b := eps ⟨i, hi⟩
        ⟨(b.val : ℝ), by
          constructor
          · exact Nat.cast_nonneg _
          · exact_mod_cast (Nat.le_of_lt_succ b.isLt : b.val ≤ 1)⟩
    let coeff (lam : Detail) (eps : Boundary lam) (a : Cell lam) : ℝ :=
      ∑ nu : Fin (r lam) → Fin 3,
        (∏ q : Fin (r lam), w (nu q)) * f (point lam eps a nu)
    let rho (b : Fin 2) (t : ℝ) : ℝ := if b = 0 then 1 - t else t
    let T (lam : Detail) (q : Fin (r lam)) (a : Fin (K lam q)) (t : ℝ) : ℝ :=
      (2 / h lam q) * max 0 (h lam q / 2 - |t - ((a.val : ℝ) + 1 / 2) * h lam q|)
    let U (lam : Detail) (x : UnitCube d) : ℝ :=
      ∑ eps : Boundary lam,
        (∏ i : Inactive lam, rho (eps i) (x i.val : ℝ)) *
          (∑ a : Cell lam, coeff lam eps a *
            (∏ q : Fin (r lam), T lam q (a q) (x ((active lam) q).val : ℝ)))
    ∀ x : UnitCube d,
      zerothInterpolant (2 ^ J) f x = zerothInterpolant 1 f x + ∑ lam : Detail, U lam x := by
  /- @proof-region region.target-node.session.babc49cbad64f4aa begin -/
  classical
  intro d hd J hJ f Detail r active Inactive K h Cell Boundary w node point coeff rho T U x
  let V := Set.Icc (0 : ℝ) 1
  let vertex (n : ℕ) (b : Fin (n + 1)) : V := gridVertex (fun _ : Fin 1 => b) 0
  let hat (n : ℕ) (b : Fin (n + 1)) (t : V) : ℝ :=
    max 0 (1 - |(n : ℝ) * t.val - (b.val : ℝ)|)
  let tent (n : ℕ) (a : Fin n) (t : V) : ℝ :=
    (2 / (1 / (n : ℝ))) * max 0 ((1 / (n : ℝ)) / 2 -
      |t.val - ((a.val : ℝ) + 1 / 2) * (1 / (n : ℝ))|)
  let P (n : ℕ) (t : V) (g : V → ℝ) : ℝ :=
    ∑ b : Fin (n + 1), hat n b t * g (vertex n b)
  have hdyadic (n : ℕ) (hn : 0 < n) (t : V) (g : V → ℝ) :
      P (2 * n) t g = P n t g +
        ∑ a : Fin n, ∑ j : Fin 3, (tent n a t * w j) * g (node n a j) := by
    have hh := dyadic_scalar_hat_refinement_154c45cc n hn t g
    dsimp only at hh
    simpa only [P, hat, vertex, tent, w, node, neg_div] using hh
  have oneWeight (t : V) (b : Fin 2) : hat 1 b t = rho b t.val := by
    fin_cases b
    · simp only [hat, rho, Fin.val_mk, Nat.cast_one, Nat.cast_zero]
      norm_num
      rw [abs_of_nonneg t.property.1, max_eq_right (sub_nonneg.mpr t.property.2)]
    · simp only [hat, rho, Fin.val_mk, Nat.cast_one]
      norm_num
      rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
      have he : 1 - -(t.val - 1) = t.val := by ring
      rw [he, max_eq_right t.property.1]
  have hone (t : V) (g : V → ℝ) :
      P 1 t g = ∑ b : Fin 2, rho b t.val * g (vertex 1 b) := by
    exact Finset.sum_congr rfl (fun b _ => congrArg (· * g (vertex 1 b)) (oneWeight t b))
  let Level := Option (Fin J)
  let B : Level → Type := fun o =>
    match o with
    | none => Fin 2
    | some l => Fin (2 ^ l.val) × Fin 3
  letI bFinite (o : Level) : Fintype (B o) := by
    cases o <;> dsimp [B] <;> infer_instance
  let loc : (o : Level) → B o → V := fun o =>
    match o with
    | none => vertex 1
    | some l => fun p => node (2 ^ l.val) p.1 p.2
  let wt : (o : Level) → B o → V → ℝ := fun o =>
    match o with
    | none => fun b t => rho b t.val
    | some l => fun p t => tent (2 ^ l.val) p.1 t * w p.2
  have telescope (m : ℕ) (t : V) (g : V → ℝ) :
      P (2 ^ m) t g = P 1 t g + ∑ l : Fin m,
        ∑ a : Fin (2 ^ l.val), ∑ j : Fin 3,
          (tent (2 ^ l.val) a t * w j) * g (node (2 ^ l.val) a j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', hdyadic _ (by positivity), ih, Fin.sum_univ_castSucc, add_assoc]
      change P 1 t g + (_ + _) = P 1 t g + (_ + _)
      apply congrArg (P 1 t g + ·)
      apply congrArg (· + (∑ a : Fin (2 ^ m), ∑ j : Fin 3,
        (tent (2 ^ m) a t * w j) * g (node (2 ^ m) a j)))
      apply Finset.sum_congr rfl
      intro l hl
      rfl
  let Label := Σ o : Level, B o
  have scalar (t : V) (g : V → ℝ) :
      P (2 ^ J) t g = ∑ b : Label, wt b.1 b.2 t * g (loc b.1 b.2) := by
    rw [telescope, hone]
    change _ = ∑ b : Σ o : Level, B o, wt b.1 b.2 t * g (loc b.1 b.2)
    rw [Fintype.sum_sigma]
    change _ = ∑ o : Option (Fin J), ∑ b : B o, wt o b t * g (loc o b)
    rw [Fintype.sum_option]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    exact (Fintype.sum_prod_type' (fun a j =>
      (tent (2 ^ l.val) a t * w j) * g (node (2 ^ l.val) a j))).symm
  let eval (m : ℕ) (S : Type) [Fintype S] (pos : S → V) (weight : S → V → ℝ)
      (g : UnitCube m → ℝ) (t : UnitCube m) : ℝ :=
    ∑ b : Fin m → S, (∏ i, weight (b i) (t i)) * g (fun i => pos (b i))
  have evalSucc (m : ℕ) (S : Type) [Fintype S] (pos : S → V) (weight : S → V → ℝ)
      (g : UnitCube (m + 1) → ℝ) (t : UnitCube (m + 1)) :
      eval (m + 1) S pos weight g t = ∑ b : S, weight b (t 0) *
        eval m S pos weight (fun y => g (Fin.cons (pos b) y)) (Fin.tail t) := by
    unfold eval
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => S)),
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc]
    congr 2
    apply congrArg g
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
    · simp only [Fin.cons_succ]
  let N := 2 ^ J
  let W (b : Label) := wt b.1 b.2
  let L (b : Label) := loc b.1 b.2
  have tensor (m : ℕ) (g : UnitCube m → ℝ) (t : UnitCube m) :
      eval m (Fin (N + 1)) (vertex N) (hat N) g t = eval m Label L W g t := by
    induction m with
    | zero =>
      unfold eval
      rw [Fintype.sum_unique, Fintype.sum_unique]
      simp only [Fin.prod_univ_zero, one_mul]
      congr 1
      funext i
      exact Fin.elim0 i
    | succ m ih =>
      rw [evalSucc, evalSucc]
      have hs := scalar (t 0) (fun v =>
        eval m Label L W (fun y => g (Fin.cons v y)) (Fin.tail t))
      refine Eq.trans ?_ hs
      apply Finset.sum_congr rfl
      intro b hb
      exact congrArg (hat N b (t 0) * ·)
        (ih (fun y => g (Fin.cons (vertex N b) y)) (Fin.tail t))
  have expand : zerothInterpolant (2 ^ J) f x = eval d Label L W f x := tensor d f x
  let Branch := Fin d → Level
  let Q (s : Branch) := (i : Fin d) → B (s i)
  let assemble : (Σ s : Branch, Q s) ≃ (Fin d → Label) :=
    { toFun := fun a i => ⟨a.1 i, a.2 i⟩
      invFun := fun b => ⟨fun i => (b i).1, fun i => (b i).2⟩
      left_inv := fun a => by cases a; rfl
      right_inv := fun b => by
        funext i
        change Sigma.mk (b i).1 (b i).2 = b i
        cases b i
        rfl }
  let term (s : Branch) : ℝ :=
    ∑ b : Q s, (∏ i : Fin d, wt (s i) (b i) (x i)) * f (fun i => loc (s i) (b i))
  have grouped : eval d Label L W f x = ∑ s : Branch, term s := by
    unfold eval
    rw [← Equiv.sum_comp assemble, Fintype.sum_sigma]
    rfl
  let decode (o : Option Detail) : Branch := fun i =>
    match o with
    | none => none
    | some lam => if hi : i ∈ lam.1.val then some (lam.2 ((active lam).symm ⟨i, hi⟩)) else none
  let support (s : Branch) : Finset (Fin d) := Finset.univ.filter (fun i => (s i).isSome)
  have memSupport (s : Branch) (i : Fin d) : i ∈ support s ↔ (s i).isSome = true := by
    simp [support]
  have support_decode (lam : Detail) : support (decode (some lam)) = lam.1.val := by
    apply Finset.ext
    intro i
    rw [memSupport]
    by_cases hi : i ∈ lam.1.val <;> simp [decode, hi]
  have decode_inj : Function.Injective decode := by
    intro oa ob he
    cases oa with
    | none =>
      cases ob with
      | none => rfl
      | some lam =>
        obtain ⟨i, hi⟩ := lam.1.property
        have hh := congrFun he i
        simp [decode, hi] at hh
    | some lam =>
      cases ob with
      | none =>
        obtain ⟨i, hi⟩ := lam.1.property
        have hh := congrFun he i
        simp [decode, hi] at hh
      | some lam' =>
        have hs := congrArg support he
        rw [support_decode, support_decode] at hs
        have hA : lam.1 = lam'.1 := Subtype.ext hs
        cases lam with
        | mk A l =>
          cases lam' with
          | mk A' l' =>
            change A = A' at hA
            subst A'
            have hh : l = l' := by
              funext q
              let i := (active ⟨A, l⟩ q)
              have hq := congrFun he i.val
              have hq₁ : (active ⟨A, l⟩).symm i = q := (active ⟨A, l⟩).symm_apply_apply q
              have hq₂ : (active ⟨A, l'⟩).symm i = q := hq₁
              have hm : some (l q) = some (l' q) := by
                simpa only [decode, dif_pos i.property, hq₁, hq₂] using hq
              injection hm
            rw [hh]
  have decode_surj : Function.Surjective decode := by
    intro s
    by_cases hs : (support s).Nonempty
    · let A := (⟨support s, hs⟩ : {A : Finset (Fin d) // A.Nonempty})
      let e := (support s).orderIsoOfFin (rfl : (support s).card = (support s).card)
      let l : Fin (support s).card → Fin J := fun q =>
        (s (e q).val).get ((memSupport s (e q).val).1 (e q).property)
      refine ⟨some ⟨A, l⟩, ?_⟩
      funext i
      by_cases hi : i ∈ support s
      · have he : (e (e.symm ⟨i, hi⟩)).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)
        change (if hi' : i ∈ support s then some (l (e.symm ⟨i, hi'⟩)) else none) = s i
        rw [dif_pos hi]
        exact (Option.some_get _).trans (congrArg s he)
      · have hn : s i = none := by
          cases hsi : s i with
          | none => rfl
          | some j => exact (hi ((memSupport s i).2 (by simp [hsi]))).elim
        simpa only [decode, A, dif_neg hi] using hn.symm
    · refine ⟨none, ?_⟩
      funext i
      change none = s i
      cases hsi : s i with
      | none => rfl
      | some j => exact (hs ⟨i, (memSupport s i).2 (by simp [hsi])⟩).elim
  let chooseBranch : Option Detail ≃ Branch := Equiv.ofBijective decode ⟨decode_inj, decode_surj⟩
  have separated : (∑ s : Branch, term s) = term (decode none) + ∑ lam : Detail, term (decode (some lam)) := by
    rw [← Equiv.sum_comp chooseBranch term, Fintype.sum_option]
    rfl
  have base : term (decode none) = zerothInterpolant 1 f x := by
    unfold zerothInterpolant tensorHat
    change (∑ b : Fin d → Fin 2, (∏ i, rho (b i) (x i).val) * f (gridVertex b)) = _
    apply Finset.sum_congr rfl
    intro b hb
    congr 1
    exact Finset.prod_congr rfl (fun i _ => (oneWeight (x i) (b i)).symm)
  rw [expand, grouped, separated, base]
  congr 1
  apply Finset.sum_congr rfl
  intro lam hlam
  let s := decode (some lam)
  let A := ↥(lam.1.val)
  let e := (active lam).toEquiv
  let Nu := Fin (r lam) → Fin 3
  have hact (q : Fin (r lam)) : s (e q).val = some (lam.2 q) := by
    change (if hi : (active lam q).val ∈ lam.1.val then
      some (lam.2 ((active lam).symm ⟨(active lam q).val, hi⟩)) else none) = _
    rw [dif_pos (active lam q).property, (active lam).symm_apply_apply q]
  have hina (i : Inactive lam) : s i.val = none := by
    change (if hi : i.val ∈ lam.1.val then some (lam.2 ((active lam).symm ⟨i.val, hi⟩)) else none) = _
    rw [dif_neg i.property]
  let ea (q : Fin (r lam)) : B (s (e q).val) ≃ Fin (K lam q) × Fin 3 :=
    Equiv.cast (congrArg B (hact q))
  let ei (i : Inactive lam) : B (s i.val) ≃ Fin 2 := Equiv.cast (congrArg B (hina i))
  let sep := Equiv.piEquivPiSubtypeProd (fun i => i ∈ lam.1.val) (fun i => B (s i))
  let eaPi : ((i : A) → B (s i.val)) ≃ ((q : Fin (r lam)) → Fin (K lam q) × Fin 3) :=
    (Equiv.piCongrLeft (fun i : A => B (s i.val)) e).symm.trans (Equiv.piCongrRight ea)
  let eiPi := Equiv.piCongrRight ei
  let splitPair : ((q : Fin (r lam)) → Fin (K lam q) × Fin 3) ≃ Cell lam × Nu :=
    { toFun := fun p => (fun q => (p q).1, fun q => (p q).2)
      invFun := fun p q => (p.1 q, p.2 q)
      left_inv := fun p => by funext q; rfl
      right_inv := fun p => by cases p; rfl }
  let E : Q s ≃ Boundary lam × (Cell lam × Nu) :=
    (sep.trans (Equiv.prodCongr (eaPi.trans splitPair) eiPi)).trans (Equiv.prodComm _ _)
  have ae (b : Q s) (q : Fin (r lam)) :
      ea q (b (e q).val) = ((E b).2.1 q, (E b).2.2 q) := rfl
  have ie (b : Q s) (i : Inactive lam) : ei i (b i.val) = (E b).1 i := rfl
  have wtCast (o o' : Level) (hEq : o = o') (b : B o) (t : V) :
      wt o b t = wt o' (Equiv.cast (congrArg B hEq) b) t := by
    cases hEq
    rfl
  have locCast (o o' : Level) (hEq : o = o') (b : B o) :
      loc o b = loc o' (Equiv.cast (congrArg B hEq) b) := by
    cases hEq
    rfl
  have aw (b : Q s) (q : Fin (r lam)) : wt (s (e q).val) (b (e q).val) (x (e q).val) =
      T lam q ((E b).2.1 q) (x (e q).val).val * w ((E b).2.2 q) := by
    calc
      _ = wt (some (lam.2 q)) (ea q (b (e q).val)) (x (e q).val) := wtCast _ _ (hact q) _ _
      _ = _ := by rw [ae]
  have iw (b : Q s) (i : Inactive lam) : wt (s i.val) (b i.val) (x i.val) =
      rho ((E b).1 i) (x i.val).val := by
    calc
      _ = wt none (ei i (b i.val)) (x i.val) := wtCast _ _ (hina i) _ _
      _ = _ := by rw [ie]
  have ap (b : Q s) (q : Fin (r lam)) : loc (s (e q).val) (b (e q).val) =
      node (K lam q) ((E b).2.1 q) ((E b).2.2 q) := by
    calc
      _ = loc (some (lam.2 q)) (ea q (b (e q).val)) := locCast _ _ (hact q) _
      _ = _ := by rw [ae]
  have ip (b : Q s) (i : Inactive lam) : loc (s i.val) (b i.val) = vertex 1 ((E b).1 i) := by
    calc
      _ = loc none (ei i (b i.val)) := locCast _ _ (hina i) _
      _ = _ := by rw [ie]
  have hpoint (b : Q s) : (fun i : Fin d => loc (s i) (b i)) =
      point lam (E b).1 (E b).2.1 (E b).2.2 := by
    funext i
    by_cases hi : i ∈ lam.1.val
    · let q := e.symm ⟨i, hi⟩
      have he : e q = ⟨i, hi⟩ := e.apply_symm_apply ⟨i, hi⟩
      have hh := ap b q
      rw [he] at hh
      simpa only [point, dif_pos hi] using hh
    · rw [ip b ⟨i, hi⟩]
      simp only [point, dif_neg hi]
      apply Subtype.ext
      simp [vertex, gridVertex]
  have hprod (b : Q s) : (∏ i : Fin d, wt (s i) (b i) (x i)) =
      (∏ i : Inactive lam, rho ((E b).1 i) (x i.val).val) *
        ((∏ q : Fin (r lam), T lam q ((E b).2.1 q) (x (e q).val).val) *
          ∏ q : Fin (r lam), w ((E b).2.2 q)) := by
    let F (i : Fin d) := wt (s i) (b i) (x i)
    change (∏ i, F i) = _
    rw [← Equiv.prod_comp (Equiv.sumCompl (fun i => i ∈ lam.1.val)) F,
      Fintype.prod_sum_type]
    change ((∏ i : A, F i.val) * ∏ i : Inactive lam, F i.val) = _
    rw [← Equiv.prod_comp e (fun i : A => F i.val)]
    simp only [F, aw, iw, Finset.prod_mul_distrib]
    exact mul_comm _ _
  let kernel (p : Boundary lam × (Cell lam × Nu)) : ℝ :=
    (∏ i : Inactive lam, rho (p.1 i) (x i.val).val) *
      (((∏ q : Fin (r lam), w (p.2.2 q)) * f (point lam p.1 p.2.1 p.2.2)) *
        ∏ q : Fin (r lam), T lam q (p.2.1 q) (x (e q).val).val)
  calc
    term (decode (some lam)) = ∑ p, kernel p := by
      change (∑ b : Q s, (∏ i : Fin d, wt (s i) (b i) (x i)) * f (fun i => loc (s i) (b i))) = _
      apply Fintype.sum_equiv E
      intro b
      rw [hprod b, hpoint b]
      unfold kernel
      ring
    _ = U lam x := by
      simp only [U, coeff, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type, kernel]
      rfl
  /- @proof-region region.target-node.session.babc49cbad64f4aa end -/

end

end Statlib.Imported
