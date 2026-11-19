import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1336765289_e1aef849_eba13033
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3001112230_bb0eece8_e2a33d3f
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3561409415_1d7af80b_b53ee39a
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3918699336_1bef9ed9_952aeb6a
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_586103768_ab78b222_da70fdec
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_690115181_64eff8a3_e561fbd8
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_981800461_016ac316_c05f5fa5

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
theorem statopia_math_node_1450023507_06e5eaf5 : ∀ (B : ℕ) (hB : 1 ≤ B)
    (m : ℕ → ℕ) (hm0 : m 0 = 2)
    (hm_lo : ∀ j : ℕ, 1 ≤ j → j ≤ B → 1 ≤ m j)
    (hm_hi : ∀ j : ℕ, 1 ≤ j → j ≤ B → m j ≤ 20)
    (V : (j : ℕ) → Matrix (Fin (m (j + 1))) (Fin (m j)) ℝ)
    (bv : (j : ℕ) → Fin (m (j + 1)) → ℝ)
    (mpre : ℕ) (hmpre : 1 ≤ mpre)
    (Wpre : Matrix (Fin 1) (Fin mpre) ℝ) (bpre : Fin 1 → ℝ)
    (P c : ℕ) (hc : c ≤ 1) (hPc : 1 ≤ P + c)
    (hprod : max 1 (opNormSpectral Wpre) *
      (∏ k : Fin B,
        max 1 (ssnpNorm (admissibleIdx (V (k : ℕ)) (bv (k : ℕ)))
          (Nat.rec (motive := fun j => Finset (Finset (Fin (m j))))
            {(Finset.univ : Finset (Fin (m 0)))}
            (fun j _ => admissibleIdx (V j) (bv j)) (k : ℕ))
          (V (k : ℕ)))) ≤ 3),
    let Pp : ℕ := (P + c) / 2
    let cp : ℕ := (P + c) % 2
    let v : (Fin (P * mpre + c) → ℝ) → Fin (P + c) → ℝ :=
      fun x q =>
        if hq : (q : ℕ) < P then
          (∑ ip : Fin mpre,
              Wpre 0 ip *
                x ⟨(q : ℕ) * mpre + (ip : ℕ), by
                  calc (q : ℕ) * mpre + (ip : ℕ) < (q : ℕ) * mpre + mpre :=
                        Nat.add_lt_add_left ip.isLt _
                    _ = ((q : ℕ) + 1) * mpre := (Nat.succ_mul (q : ℕ) mpre).symm
                    _ ≤ P * mpre := Nat.mul_le_mul_right mpre (Nat.succ_le_of_lt hq)
                    _ ≤ P * mpre + c := Nat.le_add_right _ c⟩) + bpre 0
        else
          x ⟨P * mpre, by
            have h1 : P ≤ (q : ℕ) := Nat.le_of_not_lt hq
            have h2 : P < P + c := lt_of_le_of_lt h1 q.isLt
            have h3 : 0 < c := by omega
            exact Nat.lt_add_of_pos_right h3⟩
    let gs : (Fin (m 0) → ℝ) → (Fin (m B) → ℝ) :=
      Nat.rec (motive := fun k => (Fin (m 0) → ℝ) → (Fin (m k) → ℝ))
        (fun y => y)
        (fun k ih y i => max ((∑ ip : Fin (m k), V k i ip * ih y ip) + bv k i) 0) B
    ∀ (D : ℕ) (rest : Net (Pp * m B + cp) D),
      ∃ N : Net (P * mpre + c) (D + B),
        ∃ I1 : Finset (Finset (Fin (Pp * m B + cp))),
          (∀ (x : Fin (P * mpre + c) → ℝ), (∀ q : Fin (P + c), 0 ≤ v x q) →
              ∃ L : Fin (Pp * m B + cp) → ℝ,
                (N.eval x = rest.eval L) ∧
                  (∀ (p : Fin Pp) (i : Fin (m B)),
                      L ⟨(p : ℕ) * m B + (i : ℕ), by
                          have h1 : (p : ℕ) * m B + (i : ℕ) < (p : ℕ) * m B + m B :=
                            Nat.add_lt_add_left i.isLt _
                          have h2 : (p : ℕ) * m B + m B = ((p : ℕ) + 1) * m B :=
                            (Nat.succ_mul (p : ℕ) (m B)).symm
                          have h3 : ((p : ℕ) + 1) * m B ≤ Pp * m B :=
                            Nat.mul_le_mul_right (m B) (Nat.succ_le_of_lt p.isLt)
                          omega⟩ =
                        gs (fun s : Fin (m 0) =>
                          v x ⟨2 * (p : ℕ) + (s : ℕ), by
                            have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
                            have hs2 : (s : ℕ) < 2 := by
                              have hs : (s : ℕ) < m 0 := s.isLt
                              omega
                            have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp :=
                              Nat.mul_le_mul_left 2 hp1
                            have h4 : 2 * Pp ≤ P + c := by
                              calc 2 * Pp = Pp * 2 := Nat.mul_comm 2 Pp
                                _ ≤ P + c := Nat.div_mul_le_self (P + c) 2
                            omega⟩) i) ∧
                  (∀ (hcp : cp = 1),
                      L ⟨Pp * m B, by
                          have hpos : 0 < cp := by omega
                          exact Nat.lt_add_of_pos_right hpos⟩ =
                        v x ⟨P + c - 1, by omega⟩)) ∧
            (N.width ≤ max (P * mpre + c) (max rest.width (Pp * 20 + cp))) ∧
            (∀ I0 : Finset (Finset (Fin (P * mpre + c))),
              N.rhoAux I0 ≤ 3 * rest.rhoAux I1) := by
  /- @proof-region region.target-node.session.2479eca095a7e90e begin -/
  classical
  intro B hB mw hm0 hmlo hmhi W bW mpre hmpre Wpre bpre P c hc hn hprod
  have opNormSpectral_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (c : ℝ),
      0 ≤ c → (∀ x : κ → ℝ, (∑ j, x j ^ 2) = 1 →
        Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ c) → opNormSpectral A ≤ c := by
    intro ι κ hι hκ A c hc h
    unfold opNormSpectral
    exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hc
  have opNormSpectral_nonneg : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      0 ≤ opNormSpectral A := by
    intro ι κ hι hκ A
    unfold opNormSpectral
    exact Real.sSup_nonneg (by rintro _ ⟨x, hx, rfl⟩; exact Real.sqrt_nonneg _)
  have ssnpNorm_le : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ) (c : ℝ),
      0 ≤ c → (∀ (I : Finset (Fin nrows)) (J : Finset (Fin ncols)),
        opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin nrows))
          (fun j : ↥J => (j : Fin ncols))) ≤ c) → ssnpNorm Irows Jcols W ≤ c := by
    intro ncols nrows Irows Jcols W c hc h
    unfold ssnpNorm
    exact Real.sSup_le (by rintro _ ⟨I, hI, J, hJ, rfl⟩; exact h I J) hc
  have ssnpNorm_nonneg : ∀ {ncols nrows : ℕ} (Irows : Finset (Finset (Fin nrows)))
      (Jcols : Finset (Finset (Fin ncols))) (W : Matrix (Fin nrows) (Fin ncols) ℝ),
      0 ≤ ssnpNorm Irows Jcols W := by
    intro ncols nrows Irows Jcols W
    unfold ssnpNorm
    exact Real.sSup_nonneg (by
      rintro _ ⟨I, hI, J, hJ, rfl⟩
      exact opNormSpectral_nonneg _)
  have width_step : ∀ {d D m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D), Net.width (Net.step m W b rest) = max d (Net.width rest) := by
    intro d D m W b rest
    rfl
  have rho_step : ∀ {d D m : ℕ} (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
      (rest : Net m D) (I0 : Finset (Finset (Fin d))),
      Net.rhoAux (Net.step m W b rest) I0
        = ssnpNorm (admissibleIdx W b) I0 W * Net.rhoAux rest (admissibleIdx W b) := by
    intro d D m W b rest I0
    rfl
  have rho_base : ∀ {d : ℕ} (W : Matrix (Fin 1) (Fin d) ℝ) (b : Fin 1 → ℝ)
      (I0 : Finset (Finset (Fin d))),
      Net.rhoAux (Net.base d W b) I0 = ssnpNorm {(Finset.univ : Finset (Fin 1))} I0 W := by
    intro d W b I0
    rfl
  have rho_def : ∀ {d D : ℕ} (N : Net d D),
      Net.rho N = Net.rhoAux N {(Finset.univ : Finset (Fin d))} := by
    intro d D N
    rfl
  have pow_two_le_sum : ∀ {n : ℕ} (f : Fin n → ℝ) (i : Fin n),
      f i ^ 2 ≤ ∑ j, f j ^ 2 := by
    intro n f i
    exact Finset.single_le_sum (f := fun j => f j ^ 2) (fun j _ => by positivity)
      (Finset.mem_univ i)
  have sum_split : ∀ {P n : ℕ} (f : Fin (P * n) → ℝ),
      (∑ r : Fin (P * n), f r) = ∑ p : Fin P, ∑ i : Fin n, f (finProdFinEquiv (p, i)) := by
    intro P n f
    rw [← Equiv.sum_comp (finProdFinEquiv (m := P) (n := n)) f]
    exact Fintype.sum_prod_type _
  have opNormSpectral_bdd : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
        c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
    intro ι κ hι hκ A
    refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
    rintro c ⟨x, hx, rfl⟩
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
      _ = ∑ i, ∑ j, A i j ^ 2 := by simp [hx]
  have le_opNormSpectral : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
      (x : κ → ℝ), (∑ j, x j ^ 2) = 1 →
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A := by
    intro ι κ hι hκ A x hx
    unfold opNormSpectral
    exact le_csSup (opNormSpectral_bdd A) ⟨x, hx, rfl⟩
  have opNormSpectral_apply_le : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ)
      (x : κ → ℝ),
      Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)
        ≤ opNormSpectral A * Real.sqrt (∑ j, x j ^ 2) := by
    intro ι κ hι hκ A x
    by_cases hx0 : (∑ j, x j ^ 2) = 0
    · have hxzero : ∀ j, x j = 0 := by
        intro j
        have hle : x j ^ 2 ≤ ∑ i, x i ^ 2 := by
          refine Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => ?_) (Finset.mem_univ j)
          positivity
        rw [hx0] at hle
        have hx2 : x j ^ 2 = 0 := le_antisymm hle (by positivity)
        rw [pow_two] at hx2
        exact mul_self_eq_zero.mp hx2
      have hsum : ∀ i, (∑ j, A i j * x j) = 0 := by
        intro i
        exact Finset.sum_eq_zero (fun j _ => by rw [hxzero j, mul_zero])
      simp [hx0, hsum]
    · have hpos : 0 < ∑ j, x j ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx0)
      set s : ℝ := Real.sqrt (∑ j, x j ^ 2) with hsdef
      have hs2 : s ^ 2 = ∑ j, x j ^ 2 := Real.sq_sqrt hpos.le
      have hspos : 0 < s := Real.sqrt_pos.mpr hpos
      have hsne : s ≠ 0 := ne_of_gt hspos
      have hunit : (∑ j, (x j / s) ^ 2) = 1 := by
        have h1 : ∀ j, (x j / s) ^ 2 = x j ^ 2 / s ^ 2 := fun j => by rw [div_pow]
        simp only [h1]
        rw [← Finset.sum_div, ← hs2]
        exact div_self (ne_of_gt (pow_pos hspos 2))
      have hmain : Real.sqrt (∑ i, (∑ j, A i j * (x j / s)) ^ 2) ≤ opNormSpectral A :=
        le_opNormSpectral A (fun j => x j / s) hunit
      have hxsplit : ∀ j, s * (x j / s) = x j := by
        intro j
        field_simp
      have hrow : ∀ i, (∑ j, A i j * x j) = s * ∑ j, A i j * (x j / s) := by
        intro i
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        have h1 : A i j * x j = A i j * (s * (x j / s)) := by rw [hxsplit j]
        rw [h1, ← mul_assoc, mul_comm (A i j) s, mul_assoc]
      have hkey : ∀ i, (∑ j, A i j * x j) ^ 2
          = s ^ 2 * (∑ j, A i j * (x j / s)) ^ 2 := by
        intro i
        rw [hrow i, mul_pow]

      have hsum2 : (∑ i, (∑ j, A i j * x j) ^ 2)
          = s ^ 2 * ∑ i, (∑ j, A i j * (x j / s)) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => hkey i)
      rw [hsum2, Real.sqrt_mul (by positivity), Real.sqrt_sq hspos.le]
      have hfin := mul_le_mul_of_nonneg_left hmain hspos.le
      calc s * Real.sqrt (∑ i, (∑ j, A i j * (x j / s)) ^ 2)
          ≤ s * opNormSpectral A := hfin
        _ = opNormSpectral A * s := by ring

  have opNormSpectral_le_sqrt : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
      opNormSpectral A ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
    intro ι κ hι hκ A
    refine opNormSpectral_le A _ (Real.sqrt_nonneg _) ?_
    intro x hx
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, (∑ j, A i j * x j) ^ 2
        ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
      _ = ∑ i, ∑ j, A i j ^ 2 := by simp [hx]
  have rhoAux_nonneg : ∀ {d D : ℕ} (N : Net d D) (I0 : Finset (Finset (Fin d))),
      0 ≤ N.rhoAux I0 := by
    intro d D N
    induction N with
    | base d' W b =>
        intro I0
        exact ssnpNorm_nonneg _ _ _
    | step m W b rest ih =>
        intro I0
        rw [rho_step]
        exact mul_nonneg (ssnpNorm_nonneg _ _ _) (ih _)
  have width_pos : ∀ {d D : ℕ} (N : Net d D), 1 ≤ N.width := by
    intro d D N
    induction N with
    | base d' W b => exact le_max_right d' 1
    | step m W b rest ih =>
        exact le_trans ih (le_max_right _ (Net.width rest))
  intro Pp cp v hBfun D rest
  by_cases hP0 : P = 0
  · have hc1 : c = 1 := by omega
    subst hP0
    subst hc1
    obtain ⟨B', hB'⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    subst hB'
    have hmw0 : 0 * mw (B' + 1) = 0 := zero_mul _
    let X : ℕ := (0 + 1) / 2 * mw (B' + 1) + (0 + 1) % 2
    let Y : ℕ := 0 * mpre + 1
    have hX1 : X = 1 := by
      show (0 + 1) / 2 * mw (B' + 1) + (0 + 1) % 2 = 1
      omega
    have hY1 : Y = 1 := by
      show 0 * mpre + 1 = 1
      omega
    have hW1 : (0 + 1) / 2 * 20 + (0 + 1) % 2 = 1 := by norm_num
    let c1 : Fin X := ⟨(0 + 1) / 2 * mw (B' + 1), by
      show (0 + 1) / 2 * mw (B' + 1) < (0 + 1) / 2 * mw (B' + 1) + (0 + 1) % 2
      omega⟩
    let c0 : Fin Y := ⟨0 * mpre, by
      show 0 * mpre < 0 * mpre + 1
      omega⟩
    have sum_sel : ∀ (n : ℕ) (cc : Fin n) (y : Fin n → ℝ),
        (∑ j : Fin n, (if cc = j then (1 : ℝ) else 0) * y j) = y cc := by
      intro n cc y
      have hterm : ∀ j : Fin n, (if cc = j then (1 : ℝ) else 0) * y j
          = (if cc = j then y j else 0) := by
        intro j
        by_cases h : cc = j
        · simp [h]
        · simp [h]
      simp only [hterm]
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter (fun j : Fin n => cc = j)) = {cc} := by
        ext j
        simp
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      rw [hfilter]
      simp
    let pad : ∀ n : ℕ, Net X (D + n) := fun n =>
      Nat.rec (motive := fun n => Net X (D + n)) rest
        (fun n ih => Net.step X (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0) ih) n
    have pad_eval : ∀ (n : ℕ) (y : Fin X → ℝ), (∀ i, 0 ≤ y i) →
        (pad n).eval y = rest.eval y := by
      intro n
      induction n with
      | zero => intro y hy; rfl
      | succ n ih =>
          intro y hy
          show (pad n).eval
              (fun i : Fin X =>
                max ((∑ j : Fin X, (1 : Matrix (Fin X) (Fin X) ℝ) i j * y j)
                  + (fun _ => (0 : ℝ)) i) 0) = rest.eval y
          have hfun : (fun i : Fin X =>
                max ((∑ j : Fin X, (1 : Matrix (Fin X) (Fin X) ℝ) i j * y j)
                  + (fun _ => (0 : ℝ)) i) 0) = y := by
            funext i
            have h1 : (∑ j : Fin X, (1 : Matrix (Fin X) (Fin X) ℝ) i j * y j) = y i := by
              have hpt : ∀ j : Fin X, (1 : Matrix (Fin X) (Fin X) ℝ) i j * y j
                  = (if i = j then (1 : ℝ) else 0) * y j := by
                intro j
                rw [Matrix.one_apply]
              exact (Finset.sum_congr rfl (fun j _ => hpt j)).trans (sum_sel X i y)
            rw [h1]
            show max (y i + 0) 0 = y i
            rw [add_zero, max_eq_left (hy i)]
          rw [hfun]
          exact ih y hy
    have pad_width : ∀ n : ℕ, (pad n).width ≤ max X rest.width := by
      intro n
      induction n with
      | zero => exact le_max_right X rest.width
      | succ n ih =>
          show max X (pad n).width ≤ max X rest.width
          exact max_le (le_max_left X rest.width) ih
    refine ⟨Net.step X
        (fun i j => if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0)
        (fun _ => 0) (pad B'),
      admissibleIdx (fun i j => if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0)
        (fun _ => 0), ?_, ?_, ?_⟩
    · intro x hx
      have hx0 : 0 ≤ x c0 := hx ⟨0, by omega⟩
      let L : Fin X → ℝ := fun i => if i = c1 then x c0 else 0
      have hL : ∀ i, 0 ≤ L i := by
        intro i
        by_cases hi : i = c1
        · show 0 ≤ (if i = c1 then x c0 else 0)
          rw [if_pos hi]
          exact hx0
        · show 0 ≤ (if i = c1 then x c0 else 0)
          rw [if_neg hi]
      refine ⟨L, ?_, ?_, ?_⟩
      · show (pad B').eval
            (fun i : Fin X =>
              max ((∑ j : Fin Y,
                  (if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0) * x j)
                + (fun _ => (0 : ℝ)) i) 0) = rest.eval L
        have hfun : (fun i : Fin X =>
              max ((∑ j : Fin Y,
                  (if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0) * x j)
                + (fun _ => (0 : ℝ)) i) 0) = L := by
          funext i
          have hrow : (∑ j : Fin Y,
              (if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0) * x j)
              = (if i = c1 then x c0 else 0) := by
            by_cases hi : i = c1
            · subst hi
              simp only [if_pos rfl]
              exact sum_sel Y c0 x
            · have hzero : ∀ j : Fin Y,
                  (if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0) * x j = 0 := by
                intro j
                rw [if_neg hi, zero_mul]
              rw [Finset.sum_eq_zero (fun j _ => hzero j), if_neg hi]
          rw [hrow]
          show max ((if i = c1 then x c0 else 0) + 0) 0
            = (if i = c1 then x c0 else 0)
          rw [add_zero]
          by_cases hi : i = c1
          · rw [if_pos hi]
            exact max_eq_left hx0
          · rw [if_neg hi]
            simp
        rw [hfun]
        exact pad_eval B' L hL
      · intro p
        exact absurd p.isLt (by omega)
      · intro hcs
        show (if (⟨(0 + 1) / 2 * mw (B' + 1), by
              show (0 + 1) / 2 * mw (B' + 1) < X
              omega⟩ : Fin X) = c1 then x c0 else 0)
          = v x ⟨0 + 1 - 1, by omega⟩
        rw [if_pos rfl]
        exact congrArg x (Fin.ext rfl)
    · have hXle : X ≤ (0 + 1) / 2 * 20 + (0 + 1) % 2 := by omega
      have h23 : max X rest.width ≤ max rest.width ((0 + 1) / 2 * 20 + (0 + 1) % 2) :=
        max_le (le_trans hXle (le_max_right rest.width _)) (le_max_left rest.width _)
      rw [width_step]
      refine max_le (le_max_left Y _) ?_
      exact le_trans (le_trans (pad_width B') h23) (le_max_right Y _)
    · have hsub : ∀ i j : Fin X, i = j := by
        intro i j
        exact Fin.ext (by omega)
      have hall : ∀ {ncols : ℕ} (M : Matrix (Fin X) (Fin ncols) ℝ) (bb : Fin X → ℝ)
          (I : Finset (Fin X)), I ∈ admissibleIdx M bb := by
        intro ncols M bb I
        unfold admissibleIdx
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), ?_⟩
        intro i _ j _ hij
        exact absurd (hsub i j) hij
      have hIin : admissibleIdx
          (fun i j => if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0) (fun _ => 0)
          = admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0) := by
        ext I
        exact ⟨fun _ => hall _ _ I, fun _ => hall _ _ I⟩
      have hcardX : ∀ I : Finset (Fin X), I.card ≤ 1 := by
        intro I
        have h1 : I.card ≤ (Finset.univ : Finset (Fin X)).card :=
          Finset.card_le_card (Finset.subset_univ I)
        have h2 : (Finset.univ : Finset (Fin X)).card = X := by simp
        omega
      have hcardY : ∀ J : Finset (Fin Y), J.card ≤ 1 := by
        intro J
        have h1 : J.card ≤ (Finset.univ : Finset (Fin Y)).card :=
          Finset.card_le_card (Finset.subset_univ J)
        have h2 : (Finset.univ : Finset (Fin Y)).card = Y := by simp
        omega
      have small_opNorm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ),
          Fintype.card ι ≤ 1 → Fintype.card κ ≤ 1 → (∀ i j, A i j ^ 2 ≤ 1) →
          opNormSpectral A ≤ 1 := by
        intro ι κ hι hκ A hci hck hA
        refine opNormSpectral_le A 1 zero_le_one ?_
        intro x hx
        refine Real.sqrt_le_one.mpr ?_
        have hrow : ∀ i : ι, (∑ j : κ, A i j * x j) ^ 2 ≤ 1 := by
          intro i
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
            (fun j => A i j) (fun j => x j)
          have hcol : (∑ j : κ, A i j ^ 2) ≤ 1 := by
            refine le_trans (Finset.sum_le_sum (fun j _ => hA i j)) ?_
            have hun : (∑ j : κ, (1 : ℝ)) = (Fintype.card κ : ℝ) := by simp
            rw [hun]
            have hck' : (Fintype.card κ : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr hck
            simpa using hck'
          rw [hx, mul_one] at hcs
          exact le_trans hcs hcol
        calc ∑ i : ι, (∑ j : κ, A i j * x j) ^ 2 ≤ ∑ i : ι, (1 : ℝ) :=
              Finset.sum_le_sum (fun i _ => hrow i)
          _ ≤ 1 := by
              have hun : (∑ i : ι, (1 : ℝ)) = (Fintype.card ι : ℝ) := by simp
              rw [hun]
              have hci' : (Fintype.card ι : ℝ) ≤ ((1 : ℕ) : ℝ) := Nat.cast_le.mpr hci
              simpa using hci'
      have fid_le : ∀ J : Finset (Finset (Fin X)),
          ssnpNorm (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) J
            (1 : Matrix (Fin X) (Fin X) ℝ) ≤ 1 := by
        intro J
        refine ssnpNorm_le _ _ _ 1 zero_le_one ?_
        intro I J'
        refine small_opNorm _ ?_ ?_ ?_
        · simpa using hcardX I
        · simpa using hcardX J'
        · intro i j
          rw [Matrix.submatrix_apply, Matrix.one_apply]
          by_cases h : (i : Fin X) = (j : Fin X)
          · rw [if_pos h]; norm_num
          · rw [if_neg h]; norm_num
      have fout_le : ∀ I0 : Finset (Finset (Fin Y)),
          ssnpNorm (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) I0
            (fun i j => if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0) ≤ 1 := by
        intro I0
        refine ssnpNorm_le _ _ _ 1 zero_le_one ?_
        intro I J
        refine small_opNorm _ ?_ ?_ ?_
        · simpa using hcardX I
        · simpa using hcardY J
        · intro i j
          rw [Matrix.submatrix_apply]
          by_cases h : (i : Fin X) = c1
          · rw [if_pos h]
            by_cases h2 : c0 = (j : Fin Y)
            · rw [if_pos h2]; norm_num
            · rw [if_neg h2]; norm_num
          · rw [if_neg h]; norm_num
      have pad_rho : ∀ n : ℕ,
          (pad n).rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0))
            ≤ rest.rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n ih =>
            rw [rho_step]
            have hstep : ssnpNorm
                (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0))
                (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0))
                (1 : Matrix (Fin X) (Fin X) ℝ) ≤ 1 := fid_le _
            calc ssnpNorm (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0))
                  (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0))
                  (1 : Matrix (Fin X) (Fin X) ℝ) *
                  (pad n).rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0))
                ≤ 1 * rest.rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) :=
                  mul_le_mul hstep ih (rhoAux_nonneg _ _) zero_le_one
              _ = rest.rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) :=
                  one_mul _
      intro I0
      rw [rho_step, hIin]
      have hnn : 0 ≤ rest.rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) :=
        rhoAux_nonneg _ _
      calc ssnpNorm (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) I0
            (fun i j => if i = c1 then (if c0 = j then (1 : ℝ) else 0) else 0) *
            (pad B').rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0))
          ≤ 1 * rest.rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) :=
            mul_le_mul (fout_le I0) (pad_rho B') (rhoAux_nonneg _ _) zero_le_one
        _ ≤ 3 * rest.rhoAux (admissibleIdx (1 : Matrix (Fin X) (Fin X) ℝ) (fun _ => 0)) := by
            rw [one_mul]
            exact le_mul_of_one_le_left hnn (by norm_num)
  · have hP1 : 1 ≤ P := by omega
    have hm1 : 1 ≤ mw 1 := hmlo 1 le_rfl hB
    obtain ⟨L0, bL0, hblk0, hcar0, hadm0, hfac0⟩ :=
      statopia_math_node_690115181_64eff8a3 (mw 0) (mw 1) mpre P c hm0 hm1 hmpre hc hP1
        Wpre bpre (W 0) (bW 0)
    obtain ⟨B', rfl⟩ : ∃ B', B = B' + 1 := ⟨B - 1, by omega⟩
    cases B' with
    | zero =>
      refine ⟨Net.step ((P + c) / 2 * mw (0 + 1) + (P + c) % 2) L0 bL0 rest,
        admissibleIdx L0 bL0, ?_, ?_, ?_⟩
      · intro x hx
        refine ⟨fun k => max ((∑ j, L0 k j * x j) + bL0 k) 0, rfl, ?_, ?_⟩
        · intro p i
          have hBf : hBfun = fun (y : Fin (mw 0) → ℝ) (k : Fin (mw (0 + 1))) =>
              max ((∑ ip : Fin (mw 0), W 0 k ip * y ip) + bW 0 k) 0 := rfl
          rw [hBf]
          dsimp only
          rw [hblk0 x p i]
        · intro hcs
          dsimp only
          rw [hcar0 x hcs]
          exact max_eq_left (hx _)
      · rw [width_step]
        exact max_le (le_max_left (P * mpre + c) _)
          (le_trans (le_max_left rest.width ((P + c) / 2 * 20 + (P + c) % 2))
            (le_max_right (P * mpre + c) _))
      · intro I0
        rw [rho_step]
        have hprod3 : max 1 (opNormSpectral Wpre) * max 1 (ssnpNorm (admissibleIdx (W 0) (bW 0))
            {(Finset.univ : Finset (Fin (mw 0)))} (W 0)) ≤ 3 := by
          have h := hprod
          rw [Fin.prod_univ_succ] at h
          simpa using h
        exact mul_le_mul (le_trans (hfac0 I0) hprod3) le_rfl
          (rhoAux_nonneg rest (admissibleIdx L0 bL0)) (by norm_num)
    | succ B'' =>
      have hcp : (P + c) % 2 ≤ 1 := by
        have h := Nat.mod_lt (P + c) (by norm_num : 0 < 2)
        omega
      let H : (j : ℕ) → (Fin (mw 0) → ℝ) → (Fin (mw j) → ℝ) := fun j =>
        Nat.rec (motive := fun j => (Fin (mw 0) → ℝ) → (Fin (mw j) → ℝ))
          (fun y => y)
          (fun j ih y i => max ((∑ ip : Fin (mw j), W j i ip * ih y ip) + bW j i) 0) j
      let Gs : (k : ℕ) → (Fin (mw 1) → ℝ) → (Fin (mw (k + 1)) → ℝ) := fun k =>
        Nat.rec (motive := fun k => (Fin (mw 1) → ℝ) → (Fin (mw (k + 1)) → ℝ))
          (fun y => y)
          (fun k ih y i =>
            max ((∑ ip : Fin (mw (k + 1)), W (k + 1) i ip * ih y ip) + bW (k + 1) i) 0) k
      have hHG : ∀ (k : ℕ) (y : Fin (mw 0) → ℝ), H (k + 1) y = Gs k (H 1 y) := by
        intro k
        induction k with
        | zero => intro y; rfl
        | succ k ih =>
            intro y
            show (fun i : Fin (mw (k + 1 + 1)) =>
                max ((∑ ip : Fin (mw (k + 1)), W (k + 1) i ip * (H (k + 1) y) ip)
                  + bW (k + 1) i) 0)
              = (fun i : Fin (mw (k + 1 + 1)) =>
                max ((∑ ip : Fin (mw (k + 1)), W (k + 1) i ip * (Gs k (H 1 y)) ip)
                  + bW (k + 1) i) 0)
            rw [ih y]
      obtain ⟨T, I1T, hevalT, hwidthT, hrhoT⟩ :=
        statopia_math_node_3561409415_1d7af80b (B'' + 1) ((P + c) / 2) ((P + c) % 2)
          (by omega) hcp (fun k => mw (k + 1))
          (fun k hk => hmlo (k + 1) (by omega) (by omega))
          (fun k hk => hmhi (k + 1) (by omega) (by omega))
          (fun k => W (k + 1)) (fun k => bW (k + 1)) D
          (admissibleIdx (W 0) (bW 0)) rest
      refine ⟨Net.step ((P + c) / 2 * mw (0 + 1) + (P + c) % 2) L0 bL0 T, I1T,
        ?_, ?_, ?_⟩
      · intro x hx
        have hy : ∀ q, 0 ≤ (fun k => max ((∑ j, L0 k j * x j) + bL0 k) 0) q :=
          fun q => le_max_right _ _
        obtain ⟨L, hTL, hblk, hcar⟩ :=
          hevalT (fun k => max ((∑ j, L0 k j * x j) + bL0 k) 0) hy
        refine ⟨L, hTL, ?_, ?_⟩
        · intro p i
          have hrow_lt : ∀ (q : Fin ((P + c) / 2)) (t : Fin (mw 1)),
              (q : ℕ) * mw 1 + (t : ℕ) < (P + c) / 2 * mw 1 + (P + c) % 2 := by
            intro q t
            calc (q : ℕ) * mw 1 + (t : ℕ) < (q : ℕ) * mw 1 + mw 1 :=
                  Nat.add_lt_add_left t.isLt _
              _ = ((q : ℕ) + 1) * mw 1 := (Nat.succ_mul (q : ℕ) (mw 1)).symm
              _ ≤ ((P + c) / 2) * mw 1 :=
                  Nat.mul_le_mul_right (mw 1) (Nat.succ_le_of_lt q.isLt)
              _ ≤ ((P + c) / 2) * mw 1 + (P + c) % 2 := Nat.le_add_right _ _
          have hpair_lt : ∀ (q : Fin ((P + c) / 2)) (t : Fin (mw 0)),
              2 * (q : ℕ) + (t : ℕ) < P + c := by
            intro q t
            have ht : (t : ℕ) < 2 := by have h := t.isLt; omega
            have hq : 2 * (q : ℕ) + 2 ≤ 2 * ((P + c) / 2) := by
              have h := q.isLt
              omega
            have hd : 2 * ((P + c) / 2) ≤ P + c := by
              calc 2 * ((P + c) / 2) = (P + c) / 2 * 2 := Nat.mul_comm 2 _
                _ ≤ P + c := Nat.div_mul_le_self (P + c) 2
            omega
          have hcomp : hBfun (fun s : Fin (mw 0) =>
                v x ⟨2 * (p : ℕ) + (s : ℕ), hpair_lt p s⟩) i
              = Gs (B'' + 1) (H 1 (fun s : Fin (mw 0) =>
                v x ⟨2 * (p : ℕ) + (s : ℕ), hpair_lt p s⟩)) i := by
            have hB : hBfun = H (B'' + 1 + 1) := rfl
            rw [hB]
            exact congrFun (hHG (B'' + 1) _) i
          have hstep : (fun s : Fin (mw 1) =>
                max ((∑ j, L0 ⟨(p : ℕ) * mw 1 + (s : ℕ), hrow_lt p s⟩ j * x j)
                  + bL0 ⟨_, hrow_lt p s⟩) 0)
              = H 1 (fun s : Fin (mw 0) =>
                v x ⟨2 * (p : ℕ) + (s : ℕ), hpair_lt p s⟩) := by
            funext s
            show max ((∑ j, L0 ⟨(p : ℕ) * mw 1 + (s : ℕ), _⟩ j * x j) + bL0 ⟨_, _⟩) 0
              = max ((∑ ip : Fin (mw 0), W 0 s ip * v x ⟨2 * (p : ℕ) + (ip : ℕ), _⟩)
                + bW 0 s) 0
            rw [hblk0 x p s]
          rw [hcomp, hblk p i]
          dsimp only
          rw [hstep]
        · intro hcs
          rw [hcar hcs]
          show max ((∑ j, L0 ⟨(P + c) / 2 * mw 1, _⟩ j * x j) + bL0 ⟨_, _⟩) 0
            = v x ⟨P + c - 1, _⟩
          rw [hcar0 x hcs]
          exact max_eq_left (hx _)
      · rw [width_step]
        refine max_le (le_max_left (P * mpre + c) _) ?_
        refine le_trans hwidthT (max_le ?_ (le_max_right (P * mpre + c) _))
        refine le_trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left ((P + c) / 2) (hmhi 1 (by omega) (by omega)))
          ((P + c) % 2)) ?_
        exact le_trans (le_max_right rest.width _) (le_max_right (P * mpre + c) _)
      · intro I0
        rw [rho_step]
        let Icol : (j : ℕ) → Finset (Finset (Fin (mw j))) := fun j =>
          Nat.rec (motive := fun k => Finset (Finset (Fin (mw k))))
            ({(Finset.univ : Finset (Fin (mw 0)))} : Finset (Finset (Fin (mw 0))))
            (fun k _ => admissibleIdx (W k) (bW k)) j
        let Jc : (k : ℕ) → Finset (Finset (Fin (mw (k + 1)))) := fun k =>
          Nat.rec (motive := fun j => Finset (Finset (Fin (mw (j + 1)))))
            (admissibleIdx (W 0) (bW 0))
            (fun j _ => admissibleIdx (W (j + 1)) (bW (j + 1))) k
        let fLam : ℕ → ℝ := fun j =>
          max 1 (ssnpNorm (admissibleIdx (W j) (bW j)) (Icol j) (W j))
        let fF : ℕ → ℝ := fun k =>
          max 1 (ssnpNorm (admissibleIdx (W (k + 1)) (bW (k + 1))) (Jc k) (W (k + 1)))
        have hJcol : ∀ k : ℕ, Jc k = Icol (k + 1) := by
          intro k
          cases k with
          | zero => rfl
          | succ k => rfl
        have hT : T.rhoAux (admissibleIdx L0 bL0)
            ≤ (∏ k : Fin (B'' + 1), fF (k : ℕ)) * rest.rhoAux I1T :=
          hrhoT (admissibleIdx L0 bL0) (fun J hJ p => hadm0 J hJ p)
        have hP1 : max 1 (opNormSpectral Wpre) *
            (∏ j : Fin (B'' + 1 + 1), fLam (j : ℕ)) ≤ 3 := hprod
        have hf0 : fLam 0 = max 1 (ssnpNorm (admissibleIdx (W 0) (bW 0))
            {(Finset.univ : Finset (Fin (mw 0)))} (W 0)) := rfl
        have hshift : ∀ i : Fin (B'' + 1), fLam ((i : ℕ) + 1) = fF (i : ℕ) := by
          intro i
          show max 1 (ssnpNorm (admissibleIdx (W ((i : ℕ) + 1)) (bW ((i : ℕ) + 1)))
              (Icol ((i : ℕ) + 1)) (W ((i : ℕ) + 1)))
            = max 1 (ssnpNorm (admissibleIdx (W ((i : ℕ) + 1)) (bW ((i : ℕ) + 1)))
              (Jc (i : ℕ)) (W ((i : ℕ) + 1)))
          rw [← hJcol (i : ℕ)]
        have hP2 : (max 1 (opNormSpectral Wpre) *
            max 1 (ssnpNorm (admissibleIdx (W 0) (bW 0))
              {(Finset.univ : Finset (Fin (mw 0)))} (W 0))) *
            (∏ k : Fin (B'' + 1), fF (k : ℕ)) ≤ 3 := by
          have hp : (∏ i : Fin (B'' + 1), fLam ((i.succ : Fin (B'' + 1 + 1)) : ℕ))
              = ∏ k : Fin (B'' + 1), fF (k : ℕ) := by
            refine Finset.prod_congr rfl (fun i _ => ?_)
            rw [Fin.val_succ]
            exact hshift i
          have h1 := hP1
          rw [Fin.prod_univ_succ] at h1
          rw [show fLam ((0 : Fin (B'' + 1 + 1)) : ℕ)
              = max 1 (ssnpNorm (admissibleIdx (W 0) (bW 0))
                {(Finset.univ : Finset (Fin (mw 0)))} (W 0)) from hf0] at h1
          rw [hp] at h1
          rw [← mul_assoc] at h1
          exact h1
        have hR : 0 ≤ rest.rhoAux I1T := rhoAux_nonneg rest I1T
        have hfac := hfac0 I0
        calc ssnpNorm (admissibleIdx L0 bL0) I0 L0 * T.rhoAux (admissibleIdx L0 bL0)
            ≤ (max 1 (opNormSpectral Wpre) *
                max 1 (ssnpNorm (admissibleIdx (W 0) (bW 0))
                  {(Finset.univ : Finset (Fin (mw 0)))} (W 0))) *
                ((∏ k : Fin (B'' + 1), fF (k : ℕ)) * rest.rhoAux I1T) :=
              mul_le_mul hfac hT (rhoAux_nonneg T _)
                (mul_nonneg (le_trans zero_le_one (le_max_left 1 _))
                  (le_trans zero_le_one (le_max_left 1 _)))
          _ = ((max 1 (opNormSpectral Wpre) *
                max 1 (ssnpNorm (admissibleIdx (W 0) (bW 0))
                  {(Finset.univ : Finset (Fin (mw 0)))} (W 0))) *
                (∏ k : Fin (B'' + 1), fF (k : ℕ))) * rest.rhoAux I1T := by ring
          _ ≤ 3 * rest.rhoAux I1T := mul_le_mul_of_nonneg_right hP2 hR
  /- @proof-region region.target-node.session.2479eca095a7e90e end -/

end Statlib.Imported

