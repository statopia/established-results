import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base

namespace PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Paper9d36 then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Paper9d36))
open _root_.PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36

set_option autoImplicit false in
theorem statopia_math_node_284792745_c5faf215 : ∀ (P c n : ℕ) (sz : Fin P → ℕ) (m' : ℕ)
    (col : (p : Fin P) → Fin (sz p) → Fin n)
    (W : (p : Fin P) → Matrix (Fin m') (Fin (sz p)) ℝ)
    (b : (p : Fin P) → Fin m' → ℝ)
    (Lext : Matrix (Fin c) (Fin n) ℝ)
    (beta : ℝ) (hbeta : 0 < beta) (hm' : 0 < m')
    (hcol : ∀ p : Fin P, Function.Injective (col p))
    (hdisj : ∀ p p' : Fin P, p ≠ p' →
      Disjoint (col p '' (Finset.univ : Finset (Fin (sz p))))
        (col p' '' (Finset.univ : Finset (Fin (sz p')))))
    (L : Matrix (Fin (P * m' + c)) (Fin n) ℝ) (bL : Fin (P * m' + c) → ℝ)
    (hact : ∀ (r : Fin (P * m' + c)) (p : Fin P) (i : Fin m'),
      (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → ∀ x : Fin n → ℝ,
        (∑ j : Fin n, L r j * x j) = beta * (∑ i' : Fin (sz p), W p i i' * x (col p i')))
    (hzero : ∀ (r : Fin (P * m' + c)) (p : Fin P) (i : Fin m'),
      (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → ∀ j : Fin n,
        (∀ i' : Fin (sz p), col p i' ≠ j) → L r j = 0)
    (hactE : ∀ (r : Fin (P * m' + c)) (e : Fin c), (r : ℕ) = P * m' + (e : ℕ) →
      ∀ x : Fin n → ℝ, (∑ j : Fin n, L r j * x j) = ∑ j : Fin n, Lext e j * x j)
    (hzeroE : ∀ (r : Fin (P * m' + c)), (∃ e : Fin c, (r : ℕ) = P * m' + (e : ℕ)) →
      ∀ (p : Fin P) (i' : Fin (sz p)), L r (col p i') = 0)
    (hpair : ∀ (I : Finset (Fin (P * m' + c))), I ∈ admissibleIdx L bL →
      ∀ (p : Fin P) (i j : Fin m') (r r' : Fin (P * m' + c)),
        (r : ℕ) = (p : ℕ) * m' + (i : ℕ) → (r' : ℕ) = (p : ℕ) * m' + (j : ℕ) →
        r ∈ I → r' ∈ I → i ≠ j →
        ((W p) i, b p i) ≠ -((W p) j, b p j)),
    ∀ (Irows : Finset (Finset (Fin n)))
      (J0 : (p : Fin P) → Finset (Finset (Fin (sz p)))) (gamma delta : ℝ),
      0 ≤ gamma → 0 ≤ delta →
      (∀ J ∈ Irows, ∀ p : Fin P,
        ((Finset.univ : Finset (Fin (sz p))).filter (fun i : Fin (sz p) => col p i ∈ J)) ∈ J0 p) →
      (∀ p : Fin P, ssnpNorm (admissibleIdx (W p) (b p)) (J0 p) (W p) ≤ gamma) →
      (∀ J ∈ Irows,
        opNormSpectral (Lext.submatrix (fun e : Fin c => e) (fun j : ↥J => (j : Fin n))) ≤ delta) →
      ssnpNorm (admissibleIdx L bL) Irows L ≤ max delta (beta * gamma) := by
  /- @proof-region region.target-node.session.6962f722cf27ca66 begin -/
  intro P c n sz mp col W b Lext beta hbeta hmp hcol hdisj L bL hact hzero hactE hzeroE hpair
  intro Irows J0 gamma delta hgamma hdelta hJ hb hc
  classical
  have coe_sum : ∀ {α : Type 0} [Fintype α] (I : Finset α) (f : α → ℝ),
      (∑ i : ↥I, f (i : α)) = ∑ i ∈ I, f i := by
    intro α _ I f
    exact Finset.sum_coe_sort I f
  have frob_step : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 → ∑ i, (∑ j, A i j * x j) ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
    intro ι κ _ _ A x hx
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) :=
          Finset.sum_le_sum (fun i _ =>
            Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ) (fun j => A i j) (fun j => x j))
      _ = (∑ i, ∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, A i j ^ 2 := by rw [hx, mul_one]
  have frob_bdd : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ _ _ A
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_le_sqrt (frob_step A x hx)
  have frob_bound : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A
    unfold opNormSpectral
    refine Real.sSup_le ?_ (Real.sqrt_nonneg _)
    rintro c ⟨x, hx, rfl⟩
    exact Real.sqrt_le_sqrt (frob_step A x hx)
  have op_apply : ∀ {ι κ : Type 0} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),


      ∑ i, (∑ j, A i j * x j) ^ 2 ≤ (opNormSpectral A) ^ 2 * ∑ j, x j ^ 2 := by
    intro ι κ _ _ A x
    have hS : 0 ≤ ∑ j, x j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg (x j))
    rcases lt_or_ge (0 : ℝ) (∑ j, x j ^ 2) with hpos | hnonpos
    · set s : ℝ := Real.sqrt (∑ j, x j ^ 2) with hs
      have hsne : s ≠ 0 := by
        rw [hs]; exact ne_of_gt (Real.sqrt_pos.2 hpos)
      have hss : s ^ 2 = ∑ j, x j ^ 2 := by
        rw [hs]; exact Real.sq_sqrt (le_of_lt hpos)
      set u : κ → ℝ := fun j => x j / s with hu
      have hux : ∀ j, x j = s * u j := by
        intro j
        rw [hu]
        field_simp
      have husum : ∑ j, u j ^ 2 = 1 := by
        have hterm : ∀ j, u j ^ 2 = x j ^ 2 / s ^ 2 := by
          intro j; rw [hu]; ring
        rw [Finset.sum_congr rfl (fun j _ => hterm j), ← Finset.sum_div, hss]
        exact div_self (ne_of_gt hpos)
      have hmem : Real.sqrt (∑ i, (∑ j, A i j * u j) ^ 2) ∈
          {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
            c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := ⟨u, husum, rfl⟩
      have hle : Real.sqrt (∑ i, (∑ j, A i j * u j) ^ 2) ≤ opNormSpectral A := by
        unfold opNormSpectral
        exact le_csSup (frob_bdd A) hmem

      have hsq : ∑ i, (∑ j, A i j * u j) ^ 2 ≤ (opNormSpectral A) ^ 2 := by
        have h1 : Real.sqrt (∑ i, (∑ j, A i j * u j) ^ 2) ^ 2 =
            ∑ i, (∑ j, A i j * u j) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
        nlinarith [Real.sqrt_nonneg (∑ i, (∑ j, A i j * u j) ^ 2)]
      have hrow : ∀ i, ∑ j, A i j * x j = s * ∑ j, A i j * u j := by
        intro i
        calc ∑ j, A i j * x j = ∑ j, A i j * (s * u j) :=
              Finset.sum_congr rfl (fun j _ => by rw [hux j])
          _ = ∑ j, s * (A i j * u j) := Finset.sum_congr rfl (fun j _ => by ring)
          _ = s * ∑ j, A i j * u j := by rw [Finset.mul_sum]
      calc ∑ i, (∑ j, A i j * x j) ^ 2
          = ∑ i, (s * ∑ j, A i j * u j) ^ 2 :=
              Finset.sum_congr rfl (fun i _ => by rw [hrow i])
        _ = s ^ 2 * ∑ i, (∑ j, A i j * u j) ^ 2 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun i _ => by ring)
        _ ≤ s ^ 2 * (opNormSpectral A) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg s)
        _ = (opNormSpectral A) ^ 2 * ∑ j, x j ^ 2 := by rw [hss]; ring
    · have hS0 : ∑ j, x j ^ 2 = 0 := le_antisymm hnonpos hS
      have hxj : ∀ j, x j = 0 := by
        intro j
        have h2 : x j ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (f := fun j => x j ^ 2)
            (fun i _ => sq_nonneg (x i))).1 hS0 j (Finset.mem_univ j)
        exact eq_zero_of_pow_eq_zero h2
      have hzero' : ∀ i, ∑ j, A i j * x j = 0 := fun i =>
        Finset.sum_eq_zero (fun j _ => by rw [hxj j, mul_zero])
      have hsum0 : ∑ i, (∑ j, A i j * x j) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun i _ => by rw [hzero' i]; ring)
      rw [hsum0, hS0, mul_zero]
  set bl : Fin P × Fin mp → Fin (P * mp + c) := fun q =>
    ⟨(q.1 : ℕ) * mp + (q.2 : ℕ), by
      have h1 : (q.1 : ℕ) + 1 ≤ P := Nat.succ_le_of_lt q.1.isLt
      have h3 : (q.1 : ℕ) * mp + (q.2 : ℕ) < (q.1 : ℕ) * mp + mp :=
        add_lt_add_right q.2.isLt _
      have h4 : (q.1 : ℕ) * mp + mp = ((q.1 : ℕ) + 1) * mp := by ring
      have h5 : ((q.1 : ℕ) + 1) * mp ≤ P * mp := Nat.mul_le_mul h1 (le_refl mp)
      exact lt_of_lt_of_le (lt_of_lt_of_le h3 (le_of_eq h4))
        (le_trans h5 (Nat.le_add_right _ _))⟩ with hbl
  set ex : Fin c → Fin (P * mp + c) := fun e =>
    ⟨P * mp + (e : ℕ), add_lt_add_right e.isLt (P * mp)⟩ with hex
  have hbl_inj : Function.Injective bl := by
    rintro ⟨p, i⟩ ⟨p', i'⟩ h
    have hval : (p : ℕ) * mp + (i : ℕ) = (p' : ℕ) * mp + (i' : ℕ) := by
      have hh := congrArg (fun r : Fin (P * mp + c) => (r : ℕ)) h
      simpa only [hbl, Fin.val_mk] using hh
    have hp : p = p' := by
      rcases lt_trichotomy (p : ℕ) (p' : ℕ) with hlt | heq | hgt
      · exfalso
        have hle : (p : ℕ) + 1 ≤ (p' : ℕ) := Nat.succ_le_of_lt hlt
        have h2 : (p : ℕ) * mp + mp ≤ (p' : ℕ) * mp := by
          calc (p : ℕ) * mp + mp = ((p : ℕ) + 1) * mp := by ring
            _ ≤ (p' : ℕ) * mp := Nat.mul_le_mul hle (le_refl mp)
        have h3 : (p : ℕ) * mp + (i : ℕ) < (p' : ℕ) * mp + (i' : ℕ) :=
          lt_of_lt_of_le (lt_of_lt_of_le (add_lt_add_right i.isLt _) h2)
            (Nat.le_add_right _ _)
        exact absurd hval (ne_of_lt h3)
      · exact Fin.ext heq
      · exfalso
        have hle : (p' : ℕ) + 1 ≤ (p : ℕ) := Nat.succ_le_of_lt hgt
        have h2 : (p' : ℕ) * mp + mp ≤ (p : ℕ) * mp := by
          calc (p' : ℕ) * mp + mp = ((p' : ℕ) + 1) * mp := by ring
            _ ≤ (p : ℕ) * mp := Nat.mul_le_mul hle (le_refl mp)
        have h3 : (p' : ℕ) * mp + (i' : ℕ) < (p : ℕ) * mp + (i : ℕ) :=
          lt_of_lt_of_le (lt_of_lt_of_le (add_lt_add_right i'.isLt _) h2)
            (Nat.le_add_right _ _)
        exact absurd hval (ne_of_gt h3)
    refine Prod.ext hp (Fin.ext ?_)
    rw [hp] at hval
    exact Nat.add_left_cancel hval
  have hex_inj : Function.Injective ex := by
    intro e e' h
    have hval : P * mp + (e : ℕ) = P * mp + (e' : ℕ) := by
      have hh := congrArg (fun r : Fin (P * mp + c) => (r : ℕ)) h
      simpa only [hex, Fin.val_mk] using hh
    exact Fin.ext (Nat.add_left_cancel hval)
  have hbl_surj : ∀ r : Fin (P * mp + c), (r : ℕ) < P * mp →
      ∃ q : Fin P × Fin mp, bl q = r := by
    intro r hr
    have hp : (r : ℕ) / mp < P := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [mul_comm mp P]
      exact hr
    have hi : (r : ℕ) % mp < mp := Nat.mod_lt _ hmp
    refine ⟨(⟨(r : ℕ) / mp, hp⟩, ⟨(r : ℕ) % mp, hi⟩), ?_⟩
    apply Fin.ext
    simp only [hbl, Fin.val_mk]
    have hdm := Nat.mod_add_div (r : ℕ) mp
    rw [mul_comm mp ((r : ℕ) / mp), add_comm] at hdm
    exact hdm
  have hex_surj : ∀ r : Fin (P * mp + c), ¬ (r : ℕ) < P * mp →
      ∃ e : Fin c, ex e = r := by
    intro r hr
    have hle : P * mp ≤ (r : ℕ) := not_lt.mp hr
    have hlt : (r : ℕ) - P * mp < c := by
      have h2 := r.isLt
      omega
    refine ⟨⟨(r : ℕ) - P * mp, hlt⟩, ?_⟩
    apply Fin.ext
    simp only [hex, Fin.val_mk]
    exact Nat.add_sub_of_le hle
  have hlt_cases : ∀ r : Fin (P * mp + c), (r : ℕ) < P * mp ∨ P * mp ≤ (r : ℕ) :=
    fun r => Nat.lt_or_ge _ _
  have hbl_val : ∀ (p : Fin P) (i : Fin mp),
      ((bl (p, i) : Fin (P * mp + c)) : ℕ) = (p : ℕ) * mp + (i : ℕ) := by
    intro p i
    simp only [hbl, Fin.val_mk]
  have hex_val : ∀ e : Fin c, ((ex e : Fin (P * mp + c)) : ℕ) = P * mp + (e : ℕ) := by
    intro e
    simp only [hex, Fin.val_mk]
  have hbl_lt : ∀ q : Fin P × Fin mp, (bl q : ℕ) < P * mp := by
    rintro ⟨p, i⟩
    have h1 : (p : ℕ) + 1 ≤ P := Nat.succ_le_of_lt p.isLt
    have h3 : (p : ℕ) * mp + (i : ℕ) < (p : ℕ) * mp + mp := add_lt_add_right i.isLt _
    have h4 : (p : ℕ) * mp + mp = ((p : ℕ) + 1) * mp := by ring
    have h5 : ((p : ℕ) + 1) * mp ≤ P * mp := Nat.mul_le_mul h1 (le_refl mp)
    have h6 : (p : ℕ) * mp + (i : ℕ) < P * mp :=
      lt_of_lt_of_le (lt_of_lt_of_le h3 (le_of_eq h4)) h5
    simpa only [hbl, Fin.val_mk] using h6
  have hex_ge : ∀ e : Fin c, P * mp ≤ (ex e : ℕ) := by
    intro e
    have h1 : P * mp ≤ P * mp + (e : ℕ) := Nat.le_add_right _ _
    simpa only [hex, Fin.val_mk] using h1
  have hdec : ∀ (I : Finset (Fin (P * mp + c))) (g : Fin (P * mp + c) → ℝ),
      ∑ r ∈ I, g r
        = (∑ p : Fin P, ∑ i : Fin mp, (if bl (p, i) ∈ I then g (bl (p, i)) else 0))
          + ∑ e : Fin c, (if ex e ∈ I then g (ex e) else 0) := by
    intro I g
    have hs1 : ∑ r ∈ I, g r
        = ∑ r ∈ I.filter (fun r : Fin (P * mp + c) => (r : ℕ) < P * mp), g r
          + ∑ r ∈ I.filter (fun r : Fin (P * mp + c) => ¬ (r : ℕ) < P * mp), g r := by
      rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun r _ => by
        by_cases h : (r : ℕ) < P * mp <;> simp [h])
    have hs2 : ∑ r ∈ I.filter (fun r : Fin (P * mp + c) => (r : ℕ) < P * mp), g r
        = ∑ p : Fin P, ∑ i : Fin mp, (if bl (p, i) ∈ I then g (bl (p, i)) else 0) := by
      have hset : I.filter (fun r : Fin (P * mp + c) => (r : ℕ) < P * mp)
          = ((Finset.univ : Finset (Fin P × Fin mp)).filter (fun q => bl q ∈ I)).image bl := by
        ext r
        constructor
        · intro hr
          obtain ⟨hrI, hrlt⟩ := Finset.mem_filter.1 hr
          obtain ⟨q, hq⟩ := hbl_surj r hrlt
          exact Finset.mem_image.2 ⟨q, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hq ▸ hrI⟩, hq⟩
        · intro hr
          obtain ⟨q, hq, hqr⟩ := Finset.mem_image.1 hr
          rw [Finset.mem_filter] at hq
          rw [Finset.mem_filter, ← hqr]
          exact ⟨hq.2, hbl_lt q⟩
      rw [hset, Finset.sum_image (fun x _ y _ hxy => hbl_inj hxy), Finset.sum_filter]
      simp only [Fintype.sum_prod_type]
    have hs3 : ∑ r ∈ I.filter (fun r : Fin (P * mp + c) => ¬ (r : ℕ) < P * mp), g r
        = ∑ e : Fin c, (if ex e ∈ I then g (ex e) else 0) := by
      have hset : I.filter (fun r : Fin (P * mp + c) => ¬ (r : ℕ) < P * mp)
          = ((Finset.univ : Finset (Fin c)).filter (fun e => ex e ∈ I)).image ex := by
        ext r
        constructor
        · intro hr
          obtain ⟨hrI, hrlt⟩ := Finset.mem_filter.1 hr
          obtain ⟨e, he⟩ := hex_surj r hrlt
          exact Finset.mem_image.2 ⟨e, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, he ▸ hrI⟩, he⟩
        · intro hr
          obtain ⟨e, he, her⟩ := Finset.mem_image.1 hr
          rw [Finset.mem_filter] at he
          rw [Finset.mem_filter, ← her]
          exact ⟨he.2, not_lt.2 (hex_ge e)⟩
      rw [hset, Finset.sum_image (fun x _ y _ hxy => hex_inj hxy), ← Finset.sum_filter]
    rw [hs1, hs2, hs3]
  have frob_sub : ∀ {α β : Type 0} [Fintype α] [Fintype β] (A : Matrix α β ℝ)
      (I : Finset α) (J : Finset β),
      ∑ i : ↥I, ∑ j : ↥J, A (i : α) (j : β) ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
    intro α β _ _ A I J
    have hin : ∀ i : α, (∑ j : ↥J, A i (j : β) ^ 2) = ∑ j ∈ J, A i j ^ 2 :=
      fun i => coe_sum J (fun j => A i j ^ 2)
    calc ∑ i : ↥I, ∑ j : ↥J, A (i : α) (j : β) ^ 2
        = ∑ i : ↥I, ∑ j ∈ J, A (i : α) j ^ 2 :=
          Finset.sum_congr rfl (fun i _ => hin (i : α))
      _ = ∑ i ∈ I, ∑ j ∈ J, A i j ^ 2 := coe_sum I (fun i => ∑ j ∈ J, A i j ^ 2)
      _ ≤ ∑ i ∈ (Finset.univ : Finset α), ∑ j ∈ J, A i j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
            (fun i _ _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
      _ ≤ ∑ i ∈ (Finset.univ : Finset α), ∑ j ∈ (Finset.univ : Finset β), A i j ^ 2 :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ J) (fun j _ _ => sq_nonneg _))
      _ = ∑ i, ∑ j, A i j ^ 2 := rfl
  have ssnp_bdd : ∀ p : Fin P, BddAbove {c : ℝ |
      ∃ I ∈ admissibleIdx (W p) (b p), ∃ J ∈ J0 p,
        c = opNormSpectral ((W p).submatrix (fun i : ↥I => (i : Fin mp))
          (fun j : ↥J => (j : Fin (sz p))))} := by
    intro p
    refine ⟨Real.sqrt (∑ i : Fin mp, ∑ j : Fin (sz p), (W p) i j ^ 2), ?_⟩
    rintro c ⟨I, _, J, _, rfl⟩
    have hconv : ∑ i : ↥I, ∑ j : ↥J, ((W p).submatrix (fun i : ↥I => (i : Fin mp))
        (fun j : ↥J => (j : Fin (sz p)))) i j ^ 2
        = ∑ i : ↥I, ∑ j : ↥J, (W p) (i : Fin mp) (j : Fin (sz p)) ^ 2 := by
      simp only [Matrix.submatrix_apply]
    have h1 : opNormSpectral ((W p).submatrix (fun i : ↥I => (i : Fin mp))
        (fun j : ↥J => (j : Fin (sz p)))) ≤
        Real.sqrt (∑ i : ↥I, ∑ j : ↥J, ((W p).submatrix (fun i : ↥I => (i : Fin mp))
          (fun j : ↥J => (j : Fin (sz p)))) i j ^ 2) := frob_bound _
    rw [hconv] at h1
    exact le_trans h1 (Real.sqrt_le_sqrt (frob_sub (W p) I J))
  have hM0 : 0 ≤ max delta (beta * gamma) := le_trans hdelta (le_max_left _ _)
  have hspec : ∀ (I : Finset (Fin (P * mp + c))) (J : Finset (Fin n)),
      I ∈ admissibleIdx L bL → J ∈ Irows → ∀ p : Fin P,
      opNormSpectral ((W p).submatrix
        (fun i : ↥((Finset.univ : Finset (Fin mp)).filter (fun i => bl (p, i) ∈ I)) =>
          (i : Fin mp))
        (fun j : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun j => col p j ∈ J)) =>
          (j : Fin (sz p)))) ≤ gamma := by
    intro I J hI hJin p
    have hIp : ((Finset.univ : Finset (Fin mp)).filter (fun i => bl (p, i) ∈ I))
        ∈ admissibleIdx (W p) (b p) := by
      unfold admissibleIdx
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.subset_univ _, ?_⟩
      intro i hi j hj hij
      have hiI : bl (p, i) ∈ I := (Finset.mem_filter.1 hi).2
      have hjI : bl (p, j) ∈ I := (Finset.mem_filter.1 hj).2
      exact hpair I hI p i j (bl (p, i)) (bl (p, j)) (hbl_val p i) (hbl_val p j) hiI hjI hij
    have hJp : ((Finset.univ : Finset (Fin (sz p))).filter (fun j => col p j ∈ J)) ∈ J0 p :=
      hJ J hJin p
    refine le_trans (le_csSup (ssnp_bdd p) ⟨_, hIp, _, hJp, rfl⟩) (hb p)
  have key : ∀ (I : Finset (Fin (P * mp + c))) (J : Finset (Fin n)),
      I ∈ admissibleIdx L bL → J ∈ Irows →
      opNormSpectral (L.submatrix (fun i : ↥I => (i : Fin (P * mp + c)))
        (fun j : ↥J => (j : Fin n))) ≤ max delta (beta * gamma) := by
    intro I J hI hJ
    unfold opNormSpectral
    refine Real.sSup_le ?_ hM0
    rintro c ⟨y, hy, rfl⟩
    simp only [Matrix.submatrix_apply]
    have hcore : ∑ i : ↥I, (∑ j : ↥J, L (i : Fin (P * mp + c)) (j : Fin n) * y j) ^ 2
        ≤ (max delta (beta * gamma)) ^ 2 := by
      have hM1 : delta ≤ max delta (beta * gamma) := le_max_left _ _
      have hM2 : beta * gamma ≤ max delta (beta * gamma) := le_max_right _ _
      have hLext0 : ∀ (e : Fin c) (j₀ : Fin n),
          (∃ (p : Fin P) (i' : Fin (sz p)), col p i' = j₀) → Lext e j₀ = 0 := by
        intro e j₀ hj₀
        obtain ⟨p, i', hi'⟩ := hj₀
        have h1 := hactE (ex e) e (hex_val e) (fun k => if k = j₀ then (1 : ℝ) else 0)
        have hstep : ∀ k : Fin n, L (ex e) k * (if k = j₀ then (1 : ℝ) else 0)
            = (if j₀ = k then (1 : ℝ) else 0) * L (ex e) k := by
          intro k
          by_cases h : k = j₀
          · subst h; simp
          · have h2 : ¬ (j₀ = k) := fun hh => h hh.symm
            simp [h, h2]
        have hstep2 : ∀ k : Fin n, Lext e k * (if k = j₀ then (1 : ℝ) else 0)
            = (if j₀ = k then (1 : ℝ) else 0) * Lext e k := by
          intro k
          by_cases h : k = j₀
          · subst h; simp
          · have h2 : ¬ (j₀ = k) := fun hh => h hh.symm
            simp [h, h2]
        have h2 : ∑ k : Fin n, L (ex e) k * (if k = j₀ then (1 : ℝ) else 0) = L (ex e) j₀ := by
          rw [Finset.sum_congr rfl (fun k _ => hstep k), Finset.sum_boole_mul]
          simp
        have h3 : ∑ k : Fin n, Lext e k * (if k = j₀ then (1 : ℝ) else 0) = Lext e j₀ := by
          rw [Finset.sum_congr rfl (fun k _ => hstep2 k), Finset.sum_boole_mul]
          simp
        rw [h2, h3] at h1
        rw [← h1, ← hi']
        exact hzeroE (ex e) ⟨e, hex_val e⟩ p i'
      set ty : Fin n → ℝ := fun j => if h : j ∈ J then y ⟨j, h⟩ else 0 with hty
      have htyJ : ∀ (j : Fin n) (hj : j ∈ J), ty j = y ⟨j, hj⟩ := by
        intro j hj
        rw [hty]
        dsimp only
        split
        next h => exact congrArg y (Subtype.ext rfl)
        next h => exact absurd hj h
      have hty0 : ∀ j : Fin n, j ∉ J → ty j = 0 := by
        intro j hj
        rw [hty]
        dsimp only
        split
        next h => exact absurd h hj
        next h => rfl
      have hty1 : ∑ j : Fin n, ty j ^ 2 = 1 := by
        have h1 : ∑ j : Fin n, ty j ^ 2 = ∑ j ∈ J, ty j ^ 2 := by
          rw [Finset.sum_subset (Finset.subset_univ J)]
          intro j _ hj
          simp [hty0 j hj]
        have h2 : ∑ j ∈ J, ty j ^ 2 = ∑ j : ↥J, y j ^ 2 := by
          rw [← coe_sum J (fun j => ty j ^ 2)]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [htyJ ((j : ↥J) : Fin n) j.2]
        rw [h1, h2]
        exact hy
      have hbridge : ∀ r : Fin (P * mp + c), ∑ j : Fin n, L r j * ty j
          = ∑ j : ↥J, L r (j : Fin n) * y j := by
        intro r
        have h1 : ∑ j : Fin n, L r j * ty j = ∑ j ∈ J, L r j * ty j := by
          rw [Finset.sum_subset (Finset.subset_univ J)]
          intro j _ hj
          rw [hty0 j hj, mul_zero]
        rw [h1, ← coe_sum J (fun j => L r j * ty j)]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [htyJ ((j : ↥J) : Fin n) j.2]
      set tyb : Fin n → ℝ :=
        fun j => if (∃ p : Fin P, ∃ i' : Fin (sz p), col p i' = j) then ty j else 0 with htyb
      set tyo : Fin n → ℝ := fun j => ty j - tyb j with htyo
      have hcross : ∀ j : Fin n, tyb j * tyo j = 0 := by
        intro j
        have h2 : tyo j = ty j - tyb j := by simp only [htyo]
        rw [h2]
        by_cases h : ∃ p : Fin P, ∃ i' : Fin (sz p), col p i' = j
        · have h3 : tyb j = ty j := by
            rw [htyb]
            dsimp only
            rw [if_pos h]
          rw [h3]; ring
        · have h3 : tyb j = 0 := by
            rw [htyb]
            dsimp only
            rw [if_neg h]
          rw [h3]; ring
      have hslit : ∑ j : Fin n, ty j ^ 2
          = ∑ j : Fin n, tyb j ^ 2 + ∑ j : Fin n, tyo j ^ 2 := by
        have hp : ∀ j : Fin n, ty j ^ 2 = tyb j ^ 2 + tyo j ^ 2 := by
          intro j
          have h1 : ty j = tyb j + tyo j := by
            rw [htyo]; ring
          rw [h1]
          nlinarith [hcross j]
        rw [Finset.sum_congr rfl (fun j _ => hp j), Finset.sum_add_distrib]
      have hgoal : ∑ i : ↥I, (∑ j : ↥J, L (i : Fin (P * mp + c)) (j : Fin n) * y j) ^ 2
          = ∑ r ∈ I, (∑ j : Fin n, L r j * ty j) ^ 2 := by
        rw [coe_sum I (fun i : Fin (P * mp + c) =>
          (∑ j : ↥J, L i (j : Fin n) * y j) ^ 2)]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [hbridge r]
      have hdecI := hdec I (fun r => (∑ j : Fin n, L r j * ty j) ^ 2)
      simp only at hdecI
      have hblock : (∑ p : Fin P, ∑ i : Fin mp,
          (if bl (p, i) ∈ I then (∑ j : Fin n, L (bl (p, i)) j * ty j) ^ 2 else 0))
          ≤ (beta * gamma) ^ 2 * ∑ j : Fin n, tyb j ^ 2 := by
        have hstep1 : ∀ p : Fin P,
            ∑ i : Fin mp,
              (if bl (p, i) ∈ I then (∑ j : Fin n, L (bl (p, i)) j * ty j) ^ 2 else 0)
              ≤ beta ^ 2 * gamma ^ 2 * ∑ i' : Fin (sz p), ty (col p i') ^ 2 := by
          intro p
          set Ip : Finset (Fin mp) :=
            (Finset.univ : Finset (Fin mp)).filter (fun i => bl (p, i) ∈ I) with hIpD
          set Jp : Finset (Fin (sz p)) :=
            (Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J) with hJpD
          have htyv : ∀ i' : Fin (sz p), i' ∉ Jp → ty (col p i') = 0 := by
            intro i' hi'
            have hmem : col p i' ∉ J := by
              intro hc
              exact hi' (by rw [hJpD]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
            exact hty0 (col p i') hmem
          have hrow : ∀ i : ↥Ip, ∑ j : Fin n, L (bl (p, (i : Fin mp))) j * ty j
              = beta * ∑ i' : ↥Jp,
                  (W p) (i : Fin mp) (i' : Fin (sz p)) * ty (col p (i' : Fin (sz p))) := by
            intro i
            rw [hact (bl (p, (i : Fin mp))) p (i : Fin mp) (hbl_val p (i : Fin mp)) ty]
            congr 1
            rw [coe_sum Jp (fun i' : Fin (sz p) =>
              (W p) (i : Fin mp) i' * ty (col p i'))]
            rw [Finset.sum_subset (Finset.subset_univ Jp)]
            intro i' _ hi'
            rw [htyv i' hi', mul_zero]
          have hJJ : ∑ i' : Fin (sz p), ty (col p i') ^ 2
              = ∑ i' : ↥Jp, ty (col p (i' : Fin (sz p))) ^ 2 := by
            rw [coe_sum Jp (fun i' : Fin (sz p) => ty (col p i') ^ 2)]
            rw [Finset.sum_subset (Finset.subset_univ Jp)]
            intro i' _ hi'
            rw [htyv i' hi']
            ring
          have hs : opNormSpectral ((W p).submatrix (fun i : ↥Ip => (i : Fin mp))
              (fun j : ↥Jp => (j : Fin (sz p)))) ≤ gamma := by
            simpa only [hIpD, hJpD] using hspec I J hI hJ p
          have hA0 : (0 : ℝ) ≤ opNormSpectral ((W p).submatrix (fun i : ↥Ip => (i : Fin mp))
              (fun j : ↥Jp => (j : Fin (sz p)))) := by
            unfold opNormSpectral
            exact Real.sSup_nonneg (fun c hc => by
              obtain ⟨x, hx, rfl⟩ := hc
              exact Real.sqrt_nonneg _)
          have hAg : (opNormSpectral ((W p).submatrix (fun i : ↥Ip => (i : Fin mp))
              (fun j : ↥Jp => (j : Fin (sz p))))) ^ 2 ≤ gamma ^ 2 := by
            nlinarith [hs, hA0, hgamma]
          have hz2 : (0 : ℝ) ≤ ∑ i' : ↥Jp, ty (col p (i' : Fin (sz p))) ^ 2 :=
            Finset.sum_nonneg (fun i' _ => sq_nonneg _)
          have hop := op_apply ((W p).submatrix (fun i : ↥Ip => (i : Fin mp))
            (fun j : ↥Jp => (j : Fin (sz p))))
            (fun i' : ↥Jp => ty (col p (i' : Fin (sz p))))
          have heq : ∑ i : ↥Ip, (∑ i' : ↥Jp,
                ((W p).submatrix (fun i : ↥Ip => (i : Fin mp))
                  (fun j : ↥Jp => (j : Fin (sz p)))) i i'
                  * ty (col p (i' : Fin (sz p)))) ^ 2
              = ∑ i : ↥Ip, (∑ i' : ↥Jp,
                  (W p) (i : Fin mp) (i' : Fin (sz p))
                    * ty (col p (i' : Fin (sz p)))) ^ 2 := by
            refine Finset.sum_congr rfl (fun i _ => ?_)
            simp only [Matrix.submatrix_apply]
          calc ∑ i : Fin mp,
                (if bl (p, i) ∈ I then (∑ j : Fin n, L (bl (p, i)) j * ty j) ^ 2 else 0)
              = ∑ i : ↥Ip, (∑ j : Fin n, L (bl (p, (i : Fin mp))) j * ty j) ^ 2 := by
                rw [← Finset.sum_filter, ← hIpD,
                  ← coe_sum Ip (fun i : Fin mp =>
                    (∑ j : Fin n, L (bl (p, i)) j * ty j) ^ 2)]
            _ = beta ^ 2 * ∑ i : ↥Ip, (∑ i' : ↥Jp,
                  (W p) (i : Fin mp) (i' : Fin (sz p))
                    * ty (col p (i' : Fin (sz p)))) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => ?_)
                rw [hrow i]; ring
            _ ≤ beta ^ 2 * ((opNormSpectral ((W p).submatrix (fun i : ↥Ip => (i : Fin mp))
                  (fun j : ↥Jp => (j : Fin (sz p))))) ^ 2
                  * ∑ i' : ↥Jp, ty (col p (i' : Fin (sz p))) ^ 2) := by
                rw [← heq]
                exact mul_le_mul_of_nonneg_left hop (by positivity)
            _ ≤ beta ^ 2 * (gamma ^ 2
                  * ∑ i' : ↥Jp, ty (col p (i' : Fin (sz p))) ^ 2) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAg hz2) (by positivity)
            _ = beta ^ 2 * gamma ^ 2 * ∑ i' : ↥Jp, ty (col p (i' : Fin (sz p))) ^ 2 := by ring
            _ = beta ^ 2 * gamma ^ 2 * ∑ i' : Fin (sz p), ty (col p i') ^ 2 := by rw [← hJJ]
        have hB1 : ∑ p : Fin P, ∑ i' : Fin (sz p), ty (col p i') ^ 2 ≤ ∑ j : Fin n, tyb j ^ 2 := by
          have hb1a : ∀ p : Fin P, ∑ i' : Fin (sz p), ty (col p i') ^ 2
              = ∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), ty j ^ 2 := by
            intro p
            rw [Finset.sum_image]
            exact fun x _ y _ hxy => hcol p hxy
          have hb1c : ∀ (p : Fin P) (j : Fin n),
              j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)) → tyb j = ty j := by
            intro p j hj
            obtain ⟨i', _, hcol'⟩ := Finset.mem_image.1 hj
            subst hcol'
            rw [htyb]
            dsimp only
            rw [if_pos ⟨p, i', rfl⟩]
          have hb1b : ∑ p : Fin P,
                ∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), tyb j ^ 2
              ≤ ∑ j : Fin n, tyb j ^ 2 := by
            have hbU : ∑ j ∈ ((Finset.univ : Finset (Fin P)).biUnion
                    (fun p => (Finset.univ : Finset (Fin (sz p))).image (col p))), tyb j ^ 2
                = ∑ p : Fin P,
                  ∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), tyb j ^ 2 := by
              refine Finset.sum_biUnion ?_
              intro p _ p' _ hpp
              show Disjoint ((Finset.univ : Finset (Fin (sz p))).image (col p))
                ((Finset.univ : Finset (Fin (sz p'))).image (col p'))
              rw [← Finset.disjoint_coe]
              simpa using hdisj p p' hpp
            rw [← hbU]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun j _ _ => sq_nonneg _)
          calc ∑ p : Fin P, ∑ i' : Fin (sz p), ty (col p i') ^ 2
              = ∑ p : Fin P,
                  ∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), ty j ^ 2 :=
                Finset.sum_congr rfl (fun p _ => hb1a p)
            _ = ∑ p : Fin P,
                  ∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), tyb j ^ 2 :=
                Finset.sum_congr rfl (fun p _ =>
                  Finset.sum_congr rfl (fun j hj => by rw [hb1c p j hj]))
            _ ≤ ∑ j : Fin n, tyb j ^ 2 := hb1b
        calc ∑ p : Fin P, ∑ i : Fin mp,
              (if bl (p, i) ∈ I then (∑ j : Fin n, L (bl (p, i)) j * ty j) ^ 2 else 0)
            ≤ ∑ p : Fin P, beta ^ 2 * gamma ^ 2 * ∑ i' : Fin (sz p), ty (col p i') ^ 2 :=
              Finset.sum_le_sum (fun p _ => hstep1 p)
          _ = beta ^ 2 * gamma ^ 2 * ∑ p : Fin P, ∑ i' : Fin (sz p), ty (col p i') ^ 2 := by
              rw [Finset.mul_sum]
          _ ≤ beta ^ 2 * gamma ^ 2 * ∑ j : Fin n, tyb j ^ 2 :=
              mul_le_mul_of_nonneg_left hB1 (by positivity)
          _ = (beta * gamma) ^ 2 * ∑ j : Fin n, tyb j ^ 2 := by rw [mul_pow]
      have hextra : (∑ e : Fin c,
          (if ex e ∈ I then (∑ j : Fin n, L (ex e) j * ty j) ^ 2 else 0))
          ≤ delta ^ 2 * ∑ j : Fin n, tyo j ^ 2 := by
        have htyo0 : ∀ j : Fin n, j ∉ J → tyo j = 0 := by
          intro j hj
          have h1 : ty j = 0 := hty0 j hj
          have h2 : tyb j = 0 := by
            rw [htyb]
            dsimp only
            by_cases h : ∃ p : Fin P, ∃ i' : Fin (sz p), col p i' = j
            · rw [if_pos h, h1]
            · rw [if_neg h]
          simp only [htyo]
          rw [h2, h1]
          ring
        have hrow : ∀ e : Fin c, ∑ j : Fin n, L (ex e) j * ty j
            = ∑ j : Fin n, Lext e j * tyo j := by
          intro e
          rw [hactE (ex e) e (hex_val e) ty]
          have h0 : ∑ j : Fin n, Lext e j * tyb j = 0 := by
            refine Finset.sum_eq_zero (fun j _ => ?_)
            by_cases h : ∃ p : Fin P, ∃ i' : Fin (sz p), col p i' = j
            · rw [hLext0 e j h, zero_mul]
            · have hb0 : tyb j = 0 := by
                rw [htyb]
                dsimp only
                rw [if_neg h]
              rw [hb0, mul_zero]
          have hsplit : ∑ j : Fin n, Lext e j * ty j
              = ∑ j : Fin n, Lext e j * tyb j + ∑ j : Fin n, Lext e j * tyo j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            have htj : ty j = tyb j + tyo j := by
              rw [htyo]; ring
            rw [htj]; ring
          rw [hsplit, h0, zero_add]
        have hterm : ∀ e : Fin c,
            (if ex e ∈ I then (∑ j : Fin n, L (ex e) j * ty j) ^ 2 else 0)
              ≤ (∑ j : ↥J, Lext e (j : Fin n) * tyo (j : Fin n)) ^ 2 := by
          intro e
          have hbr : ∑ j : Fin n, Lext e j * tyo j
              = ∑ j : ↥J, Lext e (j : Fin n) * tyo (j : Fin n) := by
            have h1 : ∑ j : Fin n, Lext e j * tyo j = ∑ j ∈ J, Lext e j * tyo j := by
              rw [Finset.sum_subset (Finset.subset_univ J)]
              intro j _ hj
              rw [htyo0 j hj, mul_zero]
            rw [h1]
            exact (coe_sum J (fun j => Lext e j * tyo j)).symm
          by_cases h : ex e ∈ I
          · rw [if_pos h, hrow e, hbr]
          · rw [if_neg h]
            exact sq_nonneg _
        calc ∑ e : Fin c,
              (if ex e ∈ I then (∑ j : Fin n, L (ex e) j * ty j) ^ 2 else 0)
            ≤ ∑ e : Fin c, (∑ j : ↥J, Lext e (j : Fin n) * tyo (j : Fin n)) ^ 2 :=
              Finset.sum_le_sum (fun e _ => hterm e)
          _ ≤ (opNormSpectral (Lext.submatrix (fun e : Fin c => e)
                (fun j : ↥J => (j : Fin n)))) ^ 2
                * ∑ j : ↥J, tyo (j : Fin n) ^ 2 := by
              have hop := op_apply (Lext.submatrix (fun e : Fin c => e)
                (fun j : ↥J => (j : Fin n))) (fun j : ↥J => tyo (j : Fin n))
              have heq : ∑ e : Fin c, (∑ j : ↥J,
                    (Lext.submatrix (fun e : Fin c => e) (fun j : ↥J => (j : Fin n))) e j
                      * tyo (j : Fin n)) ^ 2
                  = ∑ e : Fin c, (∑ j : ↥J,
                      Lext e (j : Fin n) * tyo (j : Fin n)) ^ 2 := by
                refine Finset.sum_congr rfl (fun e _ => ?_)
                simp only [Matrix.submatrix_apply]
              rw [← heq]
              exact hop
          _ ≤ delta ^ 2 * ∑ j : ↥J, tyo (j : Fin n) ^ 2 := by
              have hA0 : (0 : ℝ) ≤ opNormSpectral (Lext.submatrix (fun e : Fin c => e)
                  (fun j : ↥J => (j : Fin n))) := by
                unfold opNormSpectral
                exact Real.sSup_nonneg (fun c hc => by
                  obtain ⟨x, hx, rfl⟩ := hc
                  exact Real.sqrt_nonneg _)
              have hs := hc J hJ
              have hAg : (opNormSpectral (Lext.submatrix (fun e : Fin c => e)
                  (fun j : ↥J => (j : Fin n)))) ^ 2 ≤ delta ^ 2 := by
                nlinarith [hs, hA0, hdelta]
              exact mul_le_mul_of_nonneg_right hAg
                (Finset.sum_nonneg (fun j _ => sq_nonneg _))
          _ ≤ delta ^ 2 * ∑ j : Fin n, tyo j ^ 2 := by
              have h1 : ∑ j : ↥J, tyo (j : Fin n) ^ 2 ≤ ∑ j : Fin n, tyo j ^ 2 := by
                rw [coe_sum J (fun j => tyo j ^ 2)]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
                  (fun j _ _ => sq_nonneg _)
              exact mul_le_mul_of_nonneg_left h1 (sq_nonneg delta)
      have hb1 : (0 : ℝ) ≤ ∑ j : Fin n, tyb j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hb2 : (0 : ℝ) ≤ ∑ j : Fin n, tyo j ^ 2 := Finset.sum_nonneg (fun j _ => sq_nonneg _)
      have hfin : (beta * gamma) ^ 2 * ∑ j : Fin n, tyb j ^ 2
            + delta ^ 2 * ∑ j : Fin n, tyo j ^ 2
          ≤ (max delta (beta * gamma)) ^ 2
            * (∑ j : Fin n, tyb j ^ 2 + ∑ j : Fin n, tyo j ^ 2) := by
        have hA : (beta * gamma) ^ 2 ≤ (max delta (beta * gamma)) ^ 2 := by
          have h0 : (0 : ℝ) ≤ beta * gamma := mul_nonneg (le_of_lt hbeta) hgamma
          simpa [pow_two] using mul_self_le_mul_self h0 hM2
        have hB : delta ^ 2 ≤ (max delta (beta * gamma)) ^ 2 := by
          simpa [pow_two] using mul_self_le_mul_self hdelta hM1
        have h1 := mul_le_mul_of_nonneg_right hA hb1
        have h2 := mul_le_mul_of_nonneg_right hB hb2
        calc (beta * gamma) ^ 2 * ∑ j : Fin n, tyb j ^ 2
              + delta ^ 2 * ∑ j : Fin n, tyo j ^ 2
            ≤ (max delta (beta * gamma)) ^ 2 * ∑ j : Fin n, tyb j ^ 2
              + (max delta (beta * gamma)) ^ 2 * ∑ j : Fin n, tyo j ^ 2 := by linarith
          _ = (max delta (beta * gamma)) ^ 2
                * (∑ j : Fin n, tyb j ^ 2 + ∑ j : Fin n, tyo j ^ 2) := by ring
      have hlast : (max delta (beta * gamma)) ^ 2
            * (∑ j : Fin n, tyb j ^ 2 + ∑ j : Fin n, tyo j ^ 2)
          = (max delta (beta * gamma)) ^ 2 := by
        rw [← hslit, hty1, mul_one]
      calc ∑ i : ↥I, (∑ j : ↥J, L (i : Fin (P * mp + c)) (j : Fin n) * y j) ^ 2
          = ∑ r ∈ I, (∑ j : Fin n, L r j * ty j) ^ 2 := hgoal
        _ = (∑ p : Fin P, ∑ i : Fin mp,
              (if bl (p, i) ∈ I then (∑ j : Fin n, L (bl (p, i)) j * ty j) ^ 2 else 0))
            + ∑ e : Fin c,
              (if ex e ∈ I then (∑ j : Fin n, L (ex e) j * ty j) ^ 2 else 0) := hdecI
        _ ≤ (beta * gamma) ^ 2 * ∑ j : Fin n, tyb j ^ 2
              + delta ^ 2 * ∑ j : Fin n, tyo j ^ 2 := by
            linarith [hblock, hextra]
        _ ≤ (max delta (beta * gamma)) ^ 2
              * (∑ j : Fin n, tyb j ^ 2 + ∑ j : Fin n, tyo j ^ 2) := hfin
        _ = (max delta (beta * gamma)) ^ 2 := hlast
    have hsq : Real.sqrt
        (∑ i : ↥I, (∑ j : ↥J, L (i : Fin (P * mp + c)) (j : Fin n) * y j) ^ 2) ^ 2
        = ∑ i : ↥I, (∑ j : ↥J, L (i : Fin (P * mp + c)) (j : Fin n) * y j) ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    nlinarith [Real.sqrt_nonneg
      (∑ i : ↥I, (∑ j : ↥J, L (i : Fin (P * mp + c)) (j : Fin n) * y j) ^ 2)]
  unfold ssnpNorm
  refine Real.sSup_le ?_ hM0
  rintro c ⟨I, hI, J, hJ, rfl⟩
  exact key I J hI hJ



  /- @proof-region region.target-node.session.6962f722cf27ca66 end -/

end Statlib.Imported

