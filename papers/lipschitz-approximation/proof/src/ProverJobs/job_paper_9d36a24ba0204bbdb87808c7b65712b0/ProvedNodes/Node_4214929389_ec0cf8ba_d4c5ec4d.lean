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
theorem statopia_math_node_4214929389_ec0cf8ba : ∀ (m P c n : ℕ) (W0 : Matrix (Fin 1) (Fin m) ℝ) (b0 : Fin 1 → ℝ)
    (sigma : ℝ) (hsigma : 0 < sigma) (hc_le_one : c ≤ 1)
    (S : Matrix (Fin n) (Fin (P * m + c)) ℝ) (bS : Fin n → ℝ)
    (hS : S = fun (q : Fin n) (j : Fin (P * m + c)) =>
      if (q : ℕ) < P then
        sigma * (∑ i : Fin m,
          if ((j : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0)
      else if (q : ℕ) = P ∧ (j : ℕ) = P * m then 1 else 0)
    (hbS : bS = fun (q : Fin n) =>
      if (q : ℕ) < P then b0 0
      else if (q : ℕ) = P ∧ 1 ≤ c then 0 else 1)
    (Irows : Finset (Finset (Fin (P * m + c))))
    (J0 : Finset (Finset (Fin m)))
    (hJ : ∀ J ∈ Irows, ∀ (q : Fin n) (hq : (q : ℕ) < P),
      ((Finset.univ : Finset (Fin m)).filter (fun (i : Fin m) =>
        (⟨(q : ℕ) * m + (i : ℕ), by
          have hi : (i : ℕ) < m := i.isLt
          have hq1 : (q : ℕ) + 1 ≤ P := by omega
          have h2 : (q : ℕ) * m + m = ((q : ℕ) + 1) * m :=
            (Nat.succ_mul (q : ℕ) m).symm
          calc (q : ℕ) * m + (i : ℕ) < (q : ℕ) * m + m := by omega
            _ = ((q : ℕ) + 1) * m := h2
            _ ≤ P * m := Nat.mul_le_mul hq1 (le_refl m)
            _ ≤ P * m + c := Nat.le_add_right _ _⟩ : Fin (P * m + c)) ∈ J)) ∈ J0),
    ssnpNorm (admissibleIdx S bS) Irows S ≤
      max 1 (sigma * ssnpNorm {(Finset.univ : Finset (Fin 1))} J0 W0) := by
  /- @proof-region region.target-node.session.fcbf389050983721 begin -/
  intro m P c n W0 b0 sigma hsigma hc_le_one S bS hS hbS Irows J0 hJ
  set g0 : ℝ := ssnpNorm {(Finset.univ : Finset (Fin 1))} J0 W0 with hg0def
  have hFrob : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (x : κ → ℝ),
      (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A x hx
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ) (fun j => A i j) (fun j => x j)
      _ = ∑ i, ∑ j, A i j ^ 2 := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hx, mul_one]
  have opNorm_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ _ _ A
    simp only [opNormSpectral]
    exact Real.sSup_nonneg (fun c hc => by
      obtain ⟨x, hx, rfl⟩ := hc
      exact Real.sqrt_nonneg _)
  have opNorm_bddAbove : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ _ _ A
    exact ⟨_, fun c hc => by obtain ⟨x, hx, rfl⟩ := hc; exact hFrob A x hx⟩
  have opNorm_le_sq_sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ _ _ A
    simp only [opNormSpectral]
    refine Real.sSup_le (fun c hc => ?_) (Real.sqrt_nonneg _)
    obtain ⟨x, hx, rfl⟩ := hc
    exact hFrob A x hx
  have hsub : ∀ {α : Type} [Fintype α] (s : Finset α) (f : α → ℝ), (∀ x, 0 ≤ f x) →
      ∑ x : ↥s, f x ≤ ∑ x : α, f x := by
    intro α _ s f hf
    rw [Finset.sum_coe_sort s f]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun x _ _ => hf x)
  have ssnp_bddAbove : ∀ {nc nr : ℕ} (Ir : Finset (Finset (Fin nr)))
      (Jc : Finset (Finset (Fin nc))) (W : Matrix (Fin nr) (Fin nc) ℝ),
      BddAbove {c : ℝ | ∃ I ∈ Ir, ∃ J ∈ Jc,
        c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nr))
          (fun j : ↥J => (j : Fin nc)))} := by
    intro nc nr Ir Jc W
    refine ⟨Real.sqrt (∑ i, ∑ j, W i j ^ 2), ?_⟩
    rintro c ⟨I, -, J, -, rfl⟩
    refine le_trans (opNorm_le_sq_sum _) (Real.sqrt_le_sqrt ?_)
    calc ∑ a : ↥I, ∑ b : ↥J, W (↑a) (↑b) ^ 2
        ≤ ∑ a : ↥I, ∑ j : Fin nc, W (↑a) j ^ 2 := by
          refine Finset.sum_le_sum (fun a _ => ?_)
          exact hsub J (fun j => W (↑a) j ^ 2) (fun j => sq_nonneg _)
      _ ≤ ∑ i : Fin nr, ∑ j : Fin nc, W i j ^ 2 :=
          hsub I (fun i => ∑ j : Fin nc, W i j ^ 2)
            (fun i => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  have opNorm_apply : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
      (x : κ → ℝ),
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤
        opNormSpectral A * Real.sqrt (∑ j, x j ^ 2) := by
    intro ι κ _ _ A x
    set nrm : ℝ := Real.sqrt (∑ j, x j ^ 2) with hnrm
    have hnrm_nonneg : 0 ≤ nrm := Real.sqrt_nonneg _
    have hsq : nrm ^ 2 = ∑ j, x j ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg (x j)))
    rcases lt_or_ge 0 nrm with hpos | hle
    · have hne : nrm ≠ 0 := ne_of_gt hpos
      have hxn : ∀ j, nrm * (x j / nrm) = x j := by
        intro j
        rw [div_eq_mul_inv]
        calc nrm * (x j * nrm⁻¹) = x j * (nrm * nrm⁻¹) := by ring
          _ = x j * 1 := by rw [mul_inv_cancel₀ hne]
          _ = x j := by ring
      have hy : ∑ j, (x j / nrm) ^ 2 = 1 := by
        have h1 : ∑ j, (x j / nrm) ^ 2 = (∑ j, x j ^ 2) / nrm ^ 2 := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl (fun j _ => by rw [div_pow])
        rw [h1, ← hsq, div_self (pow_ne_zero 2 hne)]
      have hle' : Real.sqrt (∑ i, (∑ j, A i j * (x j / nrm)) ^ 2) ≤ opNormSpectral A :=
        le_csSup (opNorm_bddAbove A) ⟨fun j => x j / nrm, hy, rfl⟩
      have hfac : ∀ i, (∑ j, A i j * x j) = nrm * (∑ j, A i j * (x j / nrm)) := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        calc A i j * x j = A i j * (nrm * (x j / nrm)) := by rw [hxn j]
          _ = nrm * (A i j * (x j / nrm)) := by ring
      have hfx : ∑ i, (∑ j, A i j * x j) ^ 2
          = nrm ^ 2 * ∑ i, (∑ j, A i j * (x j / nrm)) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [hfac i, mul_pow])
      rw [hfx, Real.sqrt_mul (sq_nonneg nrm), Real.sqrt_sq (le_of_lt hpos)]
      calc nrm * Real.sqrt (∑ i, (∑ j, A i j * (x j / nrm)) ^ 2)
            ≤ nrm * opNormSpectral A := mul_le_mul_of_nonneg_left hle' (le_of_lt hpos)
        _ = opNormSpectral A * nrm := by ring
    · have h0 : nrm = 0 := le_antisymm hle hnrm_nonneg
      have hsum0 : ∑ j, x j ^ 2 = 0 := by rw [← hsq, h0]; ring
      have hxzero : ∀ j, x j = 0 := by
        intro j
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp hsum0
          j (Finset.mem_univ j)
        exact sq_eq_zero_iff.mp h
      have hzero : ∑ i, (∑ j, A i j * x j) ^ 2 = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hz : (∑ j, A i j * x j) = 0 := by
          refine Finset.sum_eq_zero (fun j _ => ?_)
          rw [hxzero j, mul_zero]
        rw [hz]
        ring
      rw [hzero, h0, mul_zero, Real.sqrt_zero]
  have key : ∀ (I : Finset (Fin n)) (J : Finset (Fin (P * m + c))), J ∈ Irows →
      ∀ (x : ↥J → ℝ), (∑ b : ↥J, x b ^ 2) = 1 →
      Real.sqrt (∑ a : ↥I, (∑ b : ↥J, S (a : Fin n) (b : Fin (P * m + c)) * x b) ^ 2)
        ≤ max 1 (sigma * g0) := by
    intro I J hJm x hx
    set z : Fin (P * m + c) → ℝ := fun k => if h : k ∈ J then x ⟨k, h⟩ else 0 with hz
    have hzJ : ∀ (k : Fin (P * m + c)) (hk : k ∈ J), z k = x ⟨k, hk⟩ := by
      intro k hk
      rw [hz]
      exact dif_pos hk
    have hzs : ∑ k : Fin (P * m + c), z k ^ 2 = 1 := by
      have h1 : ∑ k : Fin (P * m + c), z k ^ 2 = ∑ k ∈ J, z k ^ 2 := by
        refine (Finset.sum_subset (Finset.subset_univ J) ?_).symm
        intro k _ hk
        rw [hz]
        simp [hk]
      have h2 : ∑ k ∈ J, z k ^ 2 = ∑ b : ↥J, x b ^ 2 := by
        rw [← Finset.sum_coe_sort J (fun k => z k ^ 2)]
        exact Finset.sum_congr rfl (fun b _ => by rw [hzJ (b : Fin (P * m + c)) b.2])
      rw [h1, h2, hx]
    have hcol : ∀ (q : Fin n), (q : ℕ) < P → ∀ i : Fin m, (q : ℕ) * m + (i : ℕ) < P * m + c := by
      intro q hq i
      have hi : (i : ℕ) < m := i.isLt
      have h1 : (q : ℕ) * m + (i : ℕ) < (q : ℕ) * m + m := Nat.add_lt_add_left hi _
      have h2 : (q : ℕ) * m + m ≤ P * m := by
        calc (q : ℕ) * m + m = ((q : ℕ) + 1) * m := by ring
          _ ≤ P * m := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq)
      exact lt_of_lt_of_le h1 (le_trans h2 (Nat.le_add_right (P * m) c))
    have hrow : ∀ a : ↥I, (∑ b : ↥J, S (a : Fin n) (↑b) * x b)
        = ∑ k : Fin (P * m + c), S (a : Fin n) k * z k := by
      intro a
      have h1 : ∑ k : Fin (P * m + c), S (a : Fin n) k * z k
          = ∑ k ∈ J, S (a : Fin n) k * z k := by
        refine (Finset.sum_subset (Finset.subset_univ J) ?_).symm
        intro k _ hk
        rw [hz]
        simp [hk]
      rw [h1, ← Finset.sum_coe_sort J (fun k => S (a : Fin n) k * z k)]
      exact Finset.sum_congr rfl (fun b _ => by rw [hzJ (b : Fin (P * m + c)) b.2])
    have hsingle : ∀ (N : ℕ) (v : ℝ) (hN : N < P * m + c),
        ∑ k : Fin (P * m + c), (if ((k : ℕ) = N) then v else 0) * z k = v * z ⟨N, hN⟩ := by
      intro N v hN
      have hcongr : ∑ k : Fin (P * m + c), (if ((k : ℕ) = N) then v else 0) * z k
          = ∑ k : Fin (P * m + c), (if k = ⟨N, hN⟩ then v * z k else 0) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hk : ((k : ℕ) = N)
        · rw [if_pos hk, if_pos (Fin.ext hk)]
        · rw [if_neg hk, if_neg (fun hh => hk (by rw [hh])), zero_mul]
      rw [hcongr]
      simp
    have hmain : ∑ a : ↥I, (∑ k : Fin (P * m + c), S (a : Fin n) k * z k) ^ 2
        ≤ (max 1 (sigma * g0)) ^ 2 := by
      by_cases hK : 0 < P * m + c
      · have hg0_nonneg : 0 ≤ g0 := by
          rw [hg0def]
          simp only [ssnpNorm]
          exact Real.sSup_nonneg (fun cc hc => by
            obtain ⟨I', -, J', -, rfl⟩ := hc
            exact opNorm_nonneg _)
        set massq : Fin n → ℝ := (fun q => if h : (q : ℕ) < P then
          ∑ i : Fin m, z ⟨(q : ℕ) * m + (i : ℕ), hcol q h i⟩ ^ 2 else 0) with hmassq
        set massP : ℝ := (if hp : P * m < P * m + c then z ⟨P * m, hp⟩ ^ 2 else 0) with hmassP
        have hmassq_pos : ∀ (q : Fin n) (hq : (q : ℕ) < P),
            massq q = ∑ i : Fin m, z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ ^ 2 := by
          intro q hq
          rw [hmassq]
          exact dif_pos hq
        have hmassP_nonneg : 0 ≤ massP := by
          rw [hmassP]
          split_ifs with hp
          · exact sq_nonneg _
          · exact le_refl 0
        have hrowlt : ∀ (q : Fin n) (hq : (q : ℕ) < P),
            (∑ k : Fin (P * m + c), S q k * z k) ^ 2 ≤ sigma ^ 2 * g0 ^ 2 * massq q := by
          intro q hq
          have hSq : ∀ k : Fin (P * m + c), S q k = sigma * (∑ i : Fin m,
              if ((k : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0) := by
            intro k
            simp only [hS]
            rw [if_pos hq]
          have hsum : ∑ k : Fin (P * m + c), S q k * z k
              = sigma * ∑ i : Fin m, W0 0 i * z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ := by
            have h1 : ∑ k : Fin (P * m + c), S q k * z k
                = sigma * ∑ k : Fin (P * m + c), (∑ i : Fin m,
                    if ((k : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0) * z k := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun k _ => by rw [hSq k]; ring)
            have h2 : ∑ k : Fin (P * m + c), (∑ i : Fin m,
                    if ((k : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0) * z k
                = ∑ i : Fin m, W0 0 i * z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ := by
              have hcomm : ∑ k : Fin (P * m + c), (∑ i : Fin m,
                    if ((k : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0) * z k
                  = ∑ i : Fin m, ∑ k : Fin (P * m + c),
                    (if ((k : ℕ) = (q : ℕ) * m + (i : ℕ)) then W0 0 i else 0) * z k := by
                simp only [Finset.sum_mul]
                exact Finset.sum_comm
              rw [hcomm]
              exact Finset.sum_congr rfl (fun i _ =>
                hsingle ((q : ℕ) * m + (i : ℕ)) (W0 0 i) (hcol q hq i))
            rw [h1, h2]
          rw [hsum, hmassq_pos q hq]
          set Jq : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter
            (fun i => (⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ : Fin (P * m + c)) ∈ J) with hJqdef
          have hJq : Jq ∈ J0 := hJ J hJm q hq
          set A : Matrix (↥(Finset.univ : Finset (Fin 1))) (↥Jq) ℝ :=
            W0.submatrix (fun a : ↥(Finset.univ : Finset (Fin 1)) => (a : Fin 1))
              (fun b : ↥Jq => (b : Fin m)) with hAdef
          have hAle : opNormSpectral A ≤ g0 := by
            rw [hg0def]
            simp only [ssnpNorm]
            refine le_csSup (ssnp_bddAbove ({(Finset.univ : Finset (Fin 1))}) J0 W0)
              ⟨(Finset.univ : Finset (Fin 1)), by simp, Jq, hJq, rfl⟩
          set yv : ↥Jq → ℝ :=
            fun b => z ⟨(q : ℕ) * m + ((b : Fin m) : ℕ), hcol q hq (b : Fin m)⟩ with hyvdef
          set a0 : ↥(Finset.univ : Finset (Fin 1)) := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ with ha0
          have hfin1 : ∀ x' y' : Fin 1, x' = y' := by
            intro x' y'
            exact Fin.ext (by have hx := x'.isLt; have hy := y'.isLt; omega)
          have hXa0 : (∑ b : ↥Jq, A a0 b * yv b)
              = ∑ i : Fin m, W0 0 i * z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ := by
            have hval : (a0 : Fin 1) = 0 := hfin1 _ _
            have hb : ∑ b : ↥Jq, A a0 b * yv b
                = ∑ b : ↥Jq, W0 0 ((b : ↥Jq) : Fin m) *
                    z ⟨(q : ℕ) * m + (((b : ↥Jq) : Fin m) : ℕ), hcol q hq ((b : ↥Jq) : Fin m)⟩ := by
              refine Finset.sum_congr rfl (fun b _ => ?_)
              show W0 (a0 : Fin 1) ((b : ↥Jq) : Fin m)
                  * z ⟨(q : ℕ) * m + (((b : ↥Jq) : Fin m) : ℕ), hcol q hq ((b : ↥Jq) : Fin m)⟩
                = W0 0 ((b : ↥Jq) : Fin m)
                  * z ⟨(q : ℕ) * m + (((b : ↥Jq) : Fin m) : ℕ), hcol q hq ((b : ↥Jq) : Fin m)⟩
              rw [hval]
            rw [hb, Finset.sum_coe_sort Jq
              (fun i => W0 0 i * z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩)]
            refine Finset.sum_subset (Finset.subset_univ Jq) (fun i _ hi => ?_)
            have hni : (⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ : Fin (P * m + c)) ∉ J := by
              intro hmem
              exact hi (by rw [hJqdef]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
            have hz0 : z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ = 0 := by
              rw [hz]
              exact dif_neg hni
            rw [hz0, mul_zero]
          have happ := opNorm_apply A yv
          have hXsq : (∑ b : ↥Jq, A a0 b * yv b) ^ 2
              ≤ opNormSpectral A ^ 2 * (∑ b : ↥Jq, yv b ^ 2) := by
            have hsingle_le : (∑ b : ↥Jq, A a0 b * yv b) ^ 2
                ≤ ∑ a : ↥(Finset.univ : Finset (Fin 1)), (∑ b : ↥Jq, A a b * yv b) ^ 2 :=
              Finset.single_le_sum
                (f := fun a : ↥(Finset.univ : Finset (Fin 1)) =>
                  (∑ b : ↥Jq, A a b * yv b) ^ 2)
                (fun a _ => sq_nonneg _) (Finset.mem_univ a0)
            have hD : 0 ≤ opNormSpectral A * Real.sqrt (∑ b : ↥Jq, yv b ^ 2) :=
              mul_nonneg (opNorm_nonneg A) (Real.sqrt_nonneg _)
            have habs : |∑ b : ↥Jq, A a0 b * yv b|
                ≤ opNormSpectral A * Real.sqrt (∑ b : ↥Jq, yv b ^ 2) := by
              rw [← Real.sqrt_sq_eq_abs]
              exact le_trans (Real.sqrt_le_sqrt hsingle_le) happ
            calc (∑ b : ↥Jq, A a0 b * yv b) ^ 2
                = |∑ b : ↥Jq, A a0 b * yv b| ^ 2 := by rw [sq_abs]
              _ ≤ (opNormSpectral A * Real.sqrt (∑ b : ↥Jq, yv b ^ 2)) ^ 2 := by
                  calc |∑ b : ↥Jq, A a0 b * yv b| ^ 2
                      = |∑ b : ↥Jq, A a0 b * yv b| * |∑ b : ↥Jq, A a0 b * yv b| := by ring
                    _ ≤ |∑ b : ↥Jq, A a0 b * yv b| *
                          (opNormSpectral A * Real.sqrt (∑ b : ↥Jq, yv b ^ 2)) :=
                        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
                    _ ≤ (opNormSpectral A * Real.sqrt (∑ b : ↥Jq, yv b ^ 2)) *
                          (opNormSpectral A * Real.sqrt (∑ b : ↥Jq, yv b ^ 2)) :=
                        mul_le_mul_of_nonneg_right habs hD
                    _ = (opNormSpectral A * Real.sqrt (∑ b : ↥Jq, yv b ^ 2)) ^ 2 := by ring
              _ = opNormSpectral A ^ 2 * (∑ b : ↥Jq, yv b ^ 2) := by
                  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg (yv b)))]
          have hAle2 : opNormSpectral A ^ 2 ≤ g0 ^ 2 := by
            calc opNormSpectral A ^ 2 = opNormSpectral A * opNormSpectral A := by ring
              _ ≤ opNormSpectral A * g0 := mul_le_mul_of_nonneg_left hAle (opNorm_nonneg A)
              _ ≤ g0 * g0 := mul_le_mul_of_nonneg_right hAle hg0_nonneg
              _ = g0 ^ 2 := by ring
          have hyvsub : ∑ b : ↥Jq, yv b ^ 2
              ≤ ∑ i : Fin m, z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ ^ 2 :=
            hsub Jq (fun i => z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ ^ 2)
              (fun i => sq_nonneg _)
          have hfinal : (∑ i : Fin m, W0 0 i * z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩) ^ 2
              ≤ g0 ^ 2 * ∑ i : Fin m, z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ ^ 2 := by
            rw [← hXa0]
            exact le_trans hXsq (mul_le_mul hAle2 hyvsub
              (Finset.sum_nonneg (fun b _ => sq_nonneg _)) (sq_nonneg g0))
          calc (sigma * ∑ i : Fin m, W0 0 i * z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩) ^ 2
              = sigma ^ 2 * (∑ i : Fin m, W0 0 i * z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩) ^ 2 := by
                ring
            _ ≤ sigma ^ 2 * (g0 ^ 2 * ∑ i : Fin m, z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ ^ 2) :=
                mul_le_mul_of_nonneg_left hfinal (sq_nonneg sigma)
            _ = sigma ^ 2 * g0 ^ 2 * ∑ i : Fin m, z ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ ^ 2 := by
                ring
        have hrowge : ∀ (q : Fin n), ¬ (q : ℕ) < P →
            (∑ k : Fin (P * m + c), S q k * z k)
              = (if hqP : (q : ℕ) = P then
                  (if hp : P * m < P * m + c then z ⟨P * m, hp⟩ else 0) else 0) := by
          intro q hq
          have hSq : ∀ k : Fin (P * m + c), S q k
              = if ((q : ℕ) = P ∧ (k : ℕ) = P * m) then 1 else 0 := by
            intro k
            simp only [hS]
            rw [if_neg hq]
          rw [Finset.sum_congr rfl (fun k _ => by rw [hSq k])]
          by_cases hqP : (q : ℕ) = P
          · rw [dif_pos hqP]
            have hcollapse : ∑ k : Fin (P * m + c),
                  (if ((q : ℕ) = P ∧ (k : ℕ) = P * m) then (1 : ℝ) else 0) * z k
                = ∑ k : Fin (P * m + c), (if ((k : ℕ) = P * m) then (1 : ℝ) else 0) * z k := by
              refine Finset.sum_congr rfl (fun k _ => ?_)
              by_cases hk : ((k : ℕ) = P * m)
              · rw [if_pos ⟨hqP, hk⟩, if_pos hk]
              · rw [if_neg (fun hh => hk hh.2), if_neg hk]
            rw [hcollapse]
            split_ifs with hp
            · rw [hsingle (P * m) 1 hp]
              ring
            · have hz0 : ∑ k : Fin (P * m + c),
                    (if ((k : ℕ) = P * m) then (1 : ℝ) else 0) * z k = 0 := by
                refine Finset.sum_eq_zero (fun k _ => ?_)
                rw [if_neg (by omega)]
                ring
              rw [hz0]
          · rw [dif_neg hqP]
            have hz0 : ∑ k : Fin (P * m + c),
                  (if ((q : ℕ) = P ∧ (k : ℕ) = P * m) then (1 : ℝ) else 0) * z k = 0 := by
              refine Finset.sum_eq_zero (fun k _ => ?_)
              rw [if_neg (fun hh => hqP hh.1)]
              ring
            rw [hz0]
        have hdisj : (∑ q ∈ I.filter (fun q : Fin n => (q : ℕ) < P), massq q) + massP ≤ 1 := by
          set QF : Finset (Fin n) := I.filter (fun q : Fin n => (q : ℕ) < P) with hQF
          set colf : Fin n → Fin m → Fin (P * m + c) := (fun q i =>
            if h : (q : ℕ) < P then ⟨(q : ℕ) * m + (i : ℕ), hcol q h i⟩ else ⟨0, hK⟩) with hcolf
          have hcolf_pos : ∀ (q : Fin n) (hq : (q : ℕ) < P) (i : Fin m),
              colf q i = ⟨(q : ℕ) * m + (i : ℕ), hcol q hq i⟩ := by
            intro q hq i
            rw [hcolf]
            exact dif_pos hq
          have hmassq_eq : ∑ q ∈ QF, massq q
              = ∑ q ∈ QF, ∑ i : Fin m, z (colf q i) ^ 2 := by
            refine Finset.sum_congr rfl (fun q hq => ?_)
            have hq' : (q : ℕ) < P := by
              have h := hq
              rw [hQF] at h
              exact (Finset.mem_filter.mp h).2
            rw [hmassq_pos q hq']
            exact Finset.sum_congr rfl (fun i _ => by rw [hcolf_pos q hq' i])
          set D : Finset (Fin n × Fin m) := QF ×ˢ (Finset.univ : Finset (Fin m)) with hD
          set Phi : Fin n × Fin m → Fin (P * m + c) := fun p => colf p.1 p.2 with hPhi
          have hinj : ∀ p ∈ D, ∀ p' ∈ D, Phi p = Phi p' → p = p' := by
            rintro ⟨q, i⟩ hp ⟨q', i'⟩ hp' heq
            have hq : (q : ℕ) < P := by
              have hmem : (q, i) ∈ QF ×ˢ (Finset.univ : Finset (Fin m)) := by
                rwa [hD] at hp
              exact (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
            have hq' : (q' : ℕ) < P := by
              have hmem : (q', i') ∈ QF ×ˢ (Finset.univ : Finset (Fin m)) := by
                rwa [hD] at hp'
              exact (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
            have hv : (q : ℕ) * m + (i : ℕ) = (q' : ℕ) * m + (i' : ℕ) := by
              have h2 := congrArg (fun y : Fin (P * m + c) => (y : ℕ)) heq
              have e1 : ((Phi (q, i) : Fin (P * m + c)) : ℕ) = (q : ℕ) * m + (i : ℕ) := by
                have h0 := congrArg (fun y : Fin (P * m + c) => (y : ℕ)) (hcolf_pos q hq i)
                simpa using h0
              have e2 : ((Phi (q', i') : Fin (P * m + c)) : ℕ) = (q' : ℕ) * m + (i' : ℕ) := by
                have h0 := congrArg (fun y : Fin (P * m + c) => (y : ℕ)) (hcolf_pos q' hq' i')
                simpa using h0
              simp only [] at h2
              rw [e1, e2] at h2
              exact h2
            have hqq : q = q' := by
              rcases le_total (q : ℕ) (q' : ℕ) with h | h
              · rcases lt_or_eq_of_le h with hlt | heqe
                · exfalso
                  have hm2 : (q : ℕ) * m + m ≤ (q' : ℕ) * m := by
                    have h0 := Nat.mul_le_mul_right m (show (q : ℕ) + 1 ≤ (q' : ℕ) by omega)
                    simpa [Nat.add_mul] using h0
                  have h2 : (q : ℕ) * m + (i : ℕ) < (q : ℕ) * m + m :=
                    Nat.add_lt_add_left i.isLt _
                  have h3 : (q : ℕ) * m + m ≤ (q' : ℕ) * m + (i' : ℕ) :=
                    le_trans hm2 (Nat.le_add_right _ _)
                  omega
                · exact Fin.ext heqe
              · rcases lt_or_eq_of_le h with hlt | heqe
                · exfalso
                  have hm2 : (q' : ℕ) * m + m ≤ (q : ℕ) * m := by
                    have h0 := Nat.mul_le_mul_right m (show (q' : ℕ) + 1 ≤ (q : ℕ) by omega)
                    simpa [Nat.add_mul] using h0
                  have h2 : (q' : ℕ) * m + (i' : ℕ) < (q' : ℕ) * m + m :=
                    Nat.add_lt_add_left i'.isLt _
                  have h3 : (q' : ℕ) * m + m ≤ (q : ℕ) * m + (i : ℕ) :=
                    le_trans hm2 (Nat.le_add_right _ _)
                  omega
                · exact Fin.ext heqe.symm
            have hii : i = i' := by
              have hv2 : (i : ℕ) = (i' : ℕ) := by
                rw [hqq] at hv
                omega
              exact Fin.ext hv2
            rw [hqq, hii]
          have hprod : ∑ p ∈ D, z (Phi p) ^ 2 = ∑ q ∈ QF, ∑ i : Fin m, z (colf q i) ^ 2 := by
            rw [hD, hPhi, Finset.sum_product]
          have himage : ∑ k ∈ D.image Phi, z k ^ 2 = ∑ p ∈ D, z (Phi p) ^ 2 :=
            Finset.sum_image hinj
          have hsum1 : ∑ q ∈ QF, massq q = ∑ k ∈ D.image Phi, z k ^ 2 := by
            rw [hmassq_eq, ← hprod, himage]
          have hD3 : ∑ k ∈ D.image Phi, z k ^ 2 ≤ 1 :=
            calc ∑ k ∈ D.image Phi, z k ^ 2 ≤ ∑ k : Fin (P * m + c), z k ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun k _ _ => sq_nonneg _)
              _ = 1 := hzs
          have hltP : ∀ p ∈ D, ((Phi p : Fin (P * m + c)) : ℕ) < P * m := by
            intro p hp
            obtain ⟨q, i⟩ := p
            have hq : (q : ℕ) < P := by
              have hmem : (q, i) ∈ QF ×ˢ (Finset.univ : Finset (Fin m)) := by
                rwa [hD] at hp
              exact (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).2
            have e1 : ((Phi (q, i) : Fin (P * m + c)) : ℕ) = (q : ℕ) * m + (i : ℕ) := by
              have h0 := congrArg (fun y : Fin (P * m + c) => (y : ℕ)) (hcolf_pos q hq i)
              simpa using h0
            rw [e1]
            have hm2 : (q : ℕ) * m + m ≤ P * m := by
              have h0 := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hq)
              simpa [Nat.add_mul] using h0
            exact lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) hm2
          by_cases hp : P * m < P * m + c
          · have hD4 : (⟨P * m, hp⟩ : Fin (P * m + c)) ∉ D.image Phi := by
              intro hmem
              obtain ⟨p, hpD, hpeq⟩ := Finset.mem_image.mp hmem
              have h1 := hltP p hpD
              rw [hpeq] at h1
              exact absurd h1 (lt_irrefl (P * m))
            have hplus : ∑ k ∈ D.image Phi, z k ^ 2
                + z (⟨P * m, hp⟩ : Fin (P * m + c)) ^ 2 ≤ 1 := by
              have hins : ∑ k ∈ insert (⟨P * m, hp⟩ : Fin (P * m + c)) (D.image Phi), z k ^ 2
                  = ∑ k ∈ D.image Phi, z k ^ 2
                    + z (⟨P * m, hp⟩ : Fin (P * m + c)) ^ 2 := by
                rw [Finset.sum_insert hD4, add_comm]
              rw [← hins]
              calc ∑ k ∈ insert (⟨P * m, hp⟩ : Fin (P * m + c)) (D.image Phi), z k ^ 2
                  ≤ ∑ k : Fin (P * m + c), z k ^ 2 :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun k _ _ => sq_nonneg _)
                _ = 1 := hzs
            have hmassP_eq : massP = z (⟨P * m, hp⟩ : Fin (P * m + c)) ^ 2 := by
              rw [hmassP]
              exact dif_pos hp
            rw [hsum1, hmassP_eq]
            exact hplus
          · have hmassP_eq : massP = 0 := by
              rw [hmassP]
              exact dif_neg hp
            rw [hsum1, hmassP_eq, add_zero]
            exact hD3
        have hstep1 : ∑ a : ↥I, (∑ k : Fin (P * m + c), S (a : Fin n) k * z k) ^ 2
            = ∑ q ∈ I, (∑ k : Fin (P * m + c), S q k * z k) ^ 2 :=
          Finset.sum_coe_sort I (fun q => (∑ k : Fin (P * m + c), S q k * z k) ^ 2)
        set Q : Finset (Fin n) := I.filter (fun q : Fin n => (q : ℕ) < P) with hQ
        set QS : Finset (Fin n) := I.filter (fun q : Fin n => ¬ (q : ℕ) < P) with hQS
        have hsplit : ∑ q ∈ I, (∑ k : Fin (P * m + c), S q k * z k) ^ 2
            = ∑ q ∈ Q, (∑ k : Fin (P * m + c), S q k * z k) ^ 2
            + ∑ q ∈ QS, (∑ k : Fin (P * m + c), S q k * z k) ^ 2 := by
          rw [hQ, hQS, Finset.sum_filter_add_sum_filter_not]
        rw [hstep1, hsplit]
        have hmassq_nonneg : 0 ≤ ∑ q ∈ Q, massq q := by
          refine Finset.sum_nonneg (fun q hq => ?_)
          have hq' : (q : ℕ) < P := by
            have h := hq
            rw [hQ] at h
            exact (Finset.mem_filter.mp h).2
          rw [hmassq_pos q hq']
          exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
        have hA : ∑ q ∈ Q, (∑ k : Fin (P * m + c), S q k * z k) ^ 2
            ≤ sigma ^ 2 * g0 ^ 2 * ∑ q ∈ Q, massq q := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum (fun q hq => ?_)
          have hq' : (q : ℕ) < P := by
            have h := hq
            rw [hQ] at h
            exact (Finset.mem_filter.mp h).2
          exact hrowlt q hq'
        have hB : ∑ q ∈ QS, (∑ k : Fin (P * m + c), S q k * z k) ^ 2 ≤ massP := by
          have h1 : ∑ q ∈ QS, (∑ k : Fin (P * m + c), S q k * z k) ^ 2
              = ∑ q ∈ QS.filter (fun q : Fin n => (q : ℕ) = P),
                (∑ k : Fin (P * m + c), S q k * z k) ^ 2 := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
            intro q hqQS hqnot
            have hq' : ¬ (q : ℕ) < P := by
              have h := hqQS
              rw [hQS] at h
              exact (Finset.mem_filter.mp h).2
            have hqne : (q : ℕ) ≠ P := fun hcon =>
              hqnot (Finset.mem_filter.mpr ⟨hqQS, hcon⟩)
            rw [hrowge q hq', dif_neg hqne]
            ring
          rw [h1, hmassP]
          split_ifs with hp
          · have hconst : ∀ q ∈ QS.filter (fun q : Fin n => (q : ℕ) = P),
                (∑ k : Fin (P * m + c), S q k * z k) ^ 2 = z ⟨P * m, hp⟩ ^ 2 := by
              intro q hq
              have hqP := (Finset.mem_filter.mp hq).2
              have hq' : ¬ (q : ℕ) < P := by
                have h := (Finset.mem_filter.mp hq).1
                rw [hQS] at h
                exact (Finset.mem_filter.mp h).2
              rw [hrowge q hq', dif_pos hqP, dif_pos hp]
            have hcard : (QS.filter (fun q : Fin n => (q : ℕ) = P)).card ≤ 1 := by
              refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
              exact Fin.ext (by rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2])
            calc ∑ q ∈ QS.filter (fun q : Fin n => (q : ℕ) = P),
                  (∑ k : Fin (P * m + c), S q k * z k) ^ 2
                = ∑ _q ∈ QS.filter (fun q : Fin n => (q : ℕ) = P), z ⟨P * m, hp⟩ ^ 2 :=
                  Finset.sum_congr rfl hconst
              _ = ((QS.filter (fun q : Fin n => (q : ℕ) = P)).card : ℝ) * z ⟨P * m, hp⟩ ^ 2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 1 * z ⟨P * m, hp⟩ ^ 2 := by
                  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
                  exact_mod_cast hcard
              _ = z ⟨P * m, hp⟩ ^ 2 := by ring
          · have hzero : ∀ q ∈ QS.filter (fun q : Fin n => (q : ℕ) = P),
                (∑ k : Fin (P * m + c), S q k * z k) ^ 2 = 0 := by
              intro q hq
              have hqP := (Finset.mem_filter.mp hq).2
              have hq' : ¬ (q : ℕ) < P := by
                have h := (Finset.mem_filter.mp hq).1
                rw [hQS] at h
                exact (Finset.mem_filter.mp h).2
              rw [hrowge q hq', dif_pos hqP, dif_neg hp]
              ring
            calc ∑ q ∈ QS.filter (fun q : Fin n => (q : ℕ) = P),
                  (∑ k : Fin (P * m + c), S q k * z k) ^ 2
                = 0 := Finset.sum_eq_zero hzero
              _ ≤ 0 := le_refl 0
        have hsgnn : 0 ≤ sigma * g0 := mul_nonneg (le_of_lt hsigma) hg0_nonneg
        have hC2 : sigma ^ 2 * g0 ^ 2 ≤ (max 1 (sigma * g0)) ^ 2 := by
          have h1 : sigma ^ 2 * g0 ^ 2 = (sigma * g0) * (sigma * g0) := by ring
          rw [h1]
          calc (sigma * g0) * (sigma * g0) ≤ (sigma * g0) * (max 1 (sigma * g0)) :=
                mul_le_mul_of_nonneg_left (le_max_right _ _) hsgnn
            _ ≤ (max 1 (sigma * g0)) * (max 1 (sigma * g0)) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (le_trans hsgnn (le_max_right _ _))
            _ = (max 1 (sigma * g0)) ^ 2 := by ring
        have h1le : 1 ≤ (max 1 (sigma * g0)) ^ 2 := by
          have ht : (1 : ℝ) ≤ max 1 (sigma * g0) := le_max_left _ _
          have h := mul_le_mul ht ht zero_le_one (le_trans zero_le_one ht)
          simpa [pow_two] using h
        have hs1 : sigma ^ 2 * g0 ^ 2 * (∑ q ∈ Q, massq q)
            ≤ (max 1 (sigma * g0)) ^ 2 * (∑ q ∈ Q, massq q) :=
          mul_le_mul_of_nonneg_right hC2 hmassq_nonneg
        have hs2 : massP ≤ (max 1 (sigma * g0)) ^ 2 * massP := by
          calc massP = 1 * massP := (one_mul massP).symm
            _ ≤ (max 1 (sigma * g0)) ^ 2 * massP :=
                mul_le_mul_of_nonneg_right h1le hmassP_nonneg
        have hCM : (max 1 (sigma * g0)) ^ 2 * (∑ q ∈ Q, massq q)
            + (max 1 (sigma * g0)) ^ 2 * massP ≤ (max 1 (sigma * g0)) ^ 2 := by
          rw [← mul_add]
          calc (max 1 (sigma * g0)) ^ 2 * ((∑ q ∈ Q, massq q) + massP)
              ≤ (max 1 (sigma * g0)) ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hdisj (sq_nonneg _)
            _ = (max 1 (sigma * g0)) ^ 2 := by ring
        linarith
      · haveI : IsEmpty (Fin (P * m + c)) := ⟨fun k => by have h := k.isLt; omega⟩
        have hzero : ∑ a : ↥I, (∑ k : Fin (P * m + c), S (a : Fin n) k * z k) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun a _ => ?_)
          have h0 : (∑ k : Fin (P * m + c), S (a : Fin n) k * z k) = 0 :=
            Finset.sum_eq_zero (fun k _ => (IsEmpty.false k).elim)
          rw [h0]
          ring
        rw [hzero]
        exact sq_nonneg (max 1 (sigma * g0))
    rw [Real.sqrt_le_iff]
    refine ⟨le_trans zero_le_one (le_max_left 1 (sigma * g0)), ?_⟩
    calc ∑ a : ↥I, (∑ b : ↥J, S (a : Fin n) (↑b) * x b) ^ 2
        = ∑ a : ↥I, (∑ k : Fin (P * m + c), S (a : Fin n) k * z k) ^ 2 :=
          Finset.sum_congr rfl (fun a _ => by rw [hrow a])
      _ ≤ (max 1 (sigma * g0)) ^ 2 := hmain
  have hC : (0 : ℝ) ≤ max 1 (sigma * g0) := le_trans zero_le_one (le_max_left 1 (sigma * g0))
  simp only [ssnpNorm]
  refine Real.sSup_le (fun c hc => ?_) hC
  obtain ⟨I, -, J, hJm, rfl⟩ := hc
  simp only [opNormSpectral]
  refine Real.sSup_le (fun c hc => ?_) hC
  obtain ⟨x, hx, rfl⟩ := hc
  exact key I J hJm x hx
  /- @proof-region region.target-node.session.fcbf389050983721 end -/

end Statlib.Imported

