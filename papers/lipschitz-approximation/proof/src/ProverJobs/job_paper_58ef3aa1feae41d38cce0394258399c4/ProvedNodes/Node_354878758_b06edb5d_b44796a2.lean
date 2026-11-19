import Lean
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Vocabulary
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.Base
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_3582304565_bdfe3085_eddefe18
import ProverJobs.job_paper_58ef3aa1feae41d38cce0394258399c4.ProvedNodes.Node_650303793_16dfb669_e5c34ecf

namespace PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4
open scoped BigOperators
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.DiffSign then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.DiffSign))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.DiffSign
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SSNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SSNN))
open _root_.PaperProofTasks.job_paper_58ef3aa1feae41d38cce0394258399c4.Statlib.Imported.SSNN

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
theorem statopia_math_node_354878758_b06edb5d : ∀ (m W : ℕ) (hW : m ≤ W) (Theta0 : SSNN)
    (h0 : Theta0.dim 0 = m) (hout0 : Theta0.dim (Theta0.depth + 1) = m)
    (hw0 : ∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta0.dim j ≤ W)
    (e : Fin W ≃ Fin m ⊕ Fin (W - m)),
    ∃ (Theta : SSNN) (hdepth : Theta.depth = Theta0.depth)
      (hin : Theta.dim 0 = W) (hout : Theta.dim (Theta.depth + 1) = W),
      (∀ j : ℕ, j ≤ Theta0.depth + 1 → Theta.dim j = Theta0.dim j + (W - m)) ∧
      (∀ j : ℕ, Theta.dim j ≤ W + ((Finset.range (Theta0.depth + 2)).sup Theta0.dim - m)) ∧
      (∀ j : ℕ, j ≤ Theta0.depth → ssnpFactor Theta j ≤ max (1 : ℝ) (ssnpFactor Theta0 j)) ∧
      splitNormProduct Theta ≤ max (1 : ℝ) (splitNormProduct Theta0) ∧
      (∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
        ∀ i : Fin W,
          Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
              (Fin.cast hout.symm i) =
            (match e i with
              | Sum.inl a =>
                Theta0.eval
                  (fun i0 : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i0))))
                  (Fin.cast hout0.symm a)
              | Sum.inr t => x (e.symm (Sum.inr t)))) := by
  /- @proof-region region.target-node.session.c4c9cc57e723719b begin -/
  intro m W hW Theta0 h0 hout0 hw0 e
  let d := Theta0.depth
  let dimT : ℕ → ℕ := fun j => if j ≤ d + 1 then Theta0.dim j + (W - m) else 0
  have hdimT : ∀ j : ℕ, j ≤ d + 1 → dimT j = Theta0.dim j + (W - m) :=
    fun j hj => if_pos hj
  have hin : dimT 0 = W := by
    rw [hdimT 0 (Nat.zero_le _), h0]; omega
  have hout : dimT (d + 1) = W := by
    rw [hdimT (d + 1) le_rfl, hout0]; omega
  have hsub_nonneg : ∀ (p q : ℕ) (M : Matrix (Fin p) (Fin q) ℝ) (I : Finset (Fin p))
      (J : Finset (Fin q)), 0 ≤ submatrixNorm M I J := by
    intro p q M I J
    unfold submatrixNorm
    split_ifs with h
    · unfold matOpNorm
      positivity
    · exact le_refl 0
  have hf_nonneg : ∀ j ∈ Finset.range (d + 1), 0 ≤ ssnpFactor Theta0 j := by
    intro j _
    refine Real.sSup_nonneg ?_
    rintro c ⟨I, J, hI, hJ, rfl⟩
    exact hsub_nonneg _ _ (Theta0.weight j) I J
  have key : ∃ al mu : ℕ → ℝ,
      (∀ j ∈ Finset.range (d + 1), 0 < al j) ∧
      (∀ j ∈ Finset.range (d + 1), 0 < mu j) ∧
      (∏ j ∈ Finset.range (d + 1), al j = 1) ∧
      (∏ j ∈ Finset.range (d + 1), mu j = 1) ∧
      (∀ j ∈ Finset.range (d + 1), max (al j * ssnpFactor Theta0 j) (mu j) ≤
        max 1 (ssnpFactor Theta0 j)) ∧
      ((∏ j ∈ Finset.range (d + 1), max (al j * ssnpFactor Theta0 j) (mu j)) ≤
        max 1 (∏ j ∈ Finset.range (d + 1), ssnpFactor Theta0 j)) := by
    obtain ⟨al, mu, h1, h2, h3, h4, h5, h6⟩ :=
      statopia_math_node_650303793_16dfb669 (d + 1) (by omega)
        (fun j => ssnpFactor Theta0 j) hf_nonneg
    exact ⟨al, mu, h1, h2, h3, h4, h5, h6⟩
  obtain ⟨al, mu, halpos, hmupos, halprod, hmulprod, hallayer, halprod2⟩ := key
  let phi : (j : ℕ) → j ≤ d + 1 → (Fin (dimT j) ≃ Fin (Theta0.dim j) ⊕ Fin (W - m)) :=
    fun j hj =>
      if h0j : j = 0 then
        h0j.symm ▸ ((finCongr hin).trans
          (e.trans (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m))))))
      else if hdj : j = d + 1 then
        hdj.symm ▸ ((finCongr hout).trans
          (e.trans (Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))))))
      else
        (finCongr (hdimT j hj)).trans finSumFinEquiv.symm

  let hup1 : ∀ j : ℕ, j ≤ d → j + 1 ≤ d + 1 := fun j h => by omega
  let hup0 : ∀ j : ℕ, j ≤ d → j ≤ d + 1 := fun j h => by omega
  let wtb : (j : ℕ) → j ≤ d → Matrix (Fin (dimT (j + 1))) (Fin (dimT j)) ℝ := fun j h =>
    Matrix.of fun (i : Fin (dimT (j + 1))) (q : Fin (dimT j)) =>
      match phi (j + 1) (hup1 j h) i, phi j (hup0 j h) q with
      | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
      | Sum.inr b, Sum.inr g => if b = g then mu j else 0
      | _, _ => 0
  let bsb : (j : ℕ) → j ≤ d → Fin (dimT (j + 1)) → ℝ := fun j h =>
    fun (i : Fin (dimT (j + 1))) =>
      match phi (j + 1) (hup1 j h) i with
      | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
      | Sum.inr _ => 0
  let wt : (j : ℕ) → Matrix (Fin (dimT (j + 1))) (Fin (dimT j)) ℝ := fun j =>
    if h : j ≤ d then wtb j h else 0
  let bs : (j : ℕ) → Fin (dimT (j + 1)) → ℝ := fun j =>
    if h : j ≤ d then bsb j h else 0

  let Theta : SSNN :=
    { depth := d, dim := dimT, weight := wt, bias := bs }
  have hsharp : ∀ j : ℕ, j ≤ d →
      ssnpFactor Theta j ≤ max (al j * ssnpFactor Theta0 j) (mu j) := by
    refine statopia_math_node_3582304565_bdfe3085 (W - m) d Theta0 Theta al mu rfl rfl
      (fun t ht => halpos t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
      (fun t ht => hmupos t (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))) phi ?_ ?_
    · intro j hj hj1 i q
      have h1 : wt j i q = wtb j hj i q := by
        simp only [wt]
        rw [dif_pos hj]
      have h2 : wtb j hj i q =
          (match phi (j + 1) (hup1 j hj) i, phi j (hup0 j hj) q with
            | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
            | Sum.inr b, Sum.inr g => if b = g then mu j else 0
            | _, _ => 0) := rfl
      have h3 : phi (j + 1) (hup1 j hj) i = phi (j + 1) hj1 i := rfl
      have h4 : phi j (hup0 j hj) q = phi j (Nat.le_trans hj (Nat.le_succ d)) q := rfl
      refine Eq.trans h1 (Eq.trans h2 ?_)
      rw [h3, h4]
      cases hA : phi (j + 1) hj1 i with
      | inl a =>
        cases hB : phi j (Nat.le_trans hj (Nat.le_succ d)) q with
        | inl c => rfl
        | inr g => rfl
      | inr b =>
        cases hB : phi j (Nat.le_trans hj (Nat.le_succ d)) q with
        | inl c => rfl
        | inr g =>
          by_cases hbg : b = g
          · simp only [if_pos hbg]
          · simp only [if_neg hbg]
    · intro j hj hj1 i
      have h1 : bs j i = bsb j hj i := by
        simp only [bs]
        rw [dif_pos hj]
      have h2 : bsb j hj i =
          (match phi (j + 1) (hup1 j hj) i with
            | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
            | Sum.inr _ => 0) := rfl
      have h3 : phi (j + 1) (hup1 j hj) i = phi (j + 1) hj1 i := rfl
      refine Eq.trans h1 (Eq.trans h2 ?_)
      rw [h3]
      cases hA : phi (j + 1) hj1 i with
      | inl a => rfl
      | inr b => rfl


  have heval : ∀ (x : Fin W → ℝ), (∀ t : Fin (W - m), 0 ≤ x (e.symm (Sum.inr t))) →
      ∀ i : Fin W,
        Theta.eval (fun j : Fin (Theta.dim 0) => x (Fin.cast hin j))
            (Fin.cast hout.symm i) =
          (match e i with
            | Sum.inl a =>
              Theta0.eval
                (fun i0 : Fin (Theta0.dim 0) => x (e.symm (Sum.inl (Fin.cast h0 i0))))
                (Fin.cast hout0.symm a)
            | Sum.inr t => x (e.symm (Sum.inr t))) := by
    intro x hx i
    let x' : Fin (dimT 0) → ℝ := fun q => x (Fin.cast hin q)
    let x0 : Fin (Theta0.dim 0) → ℝ := fun a => x (e.symm (Sum.inl (Fin.cast h0 a)))
    let yv : Fin (W - m) → ℝ := fun t => x (e.symm (Sum.inr t))
    have hcongr_cast : ∀ {p q : ℕ} (h : p = q) (y : Fin p), finCongr h y = Fin.cast h y :=
      fun h y => rfl
    have hcast_inv : ∀ {p q : ℕ} (h : p = q) (y : Fin q), Fin.cast h (Fin.cast h.symm y) = y :=
      fun h y => Fin.ext rfl
    have hsumCongr_inl : ∀ {α β γ δ : Type} (f : α ≃ β) (g : γ ≃ δ) (a : α),
        Equiv.sumCongr f g (Sum.inl a) = Sum.inl (f a) := fun f g a => rfl
    have hsumCongr_inr : ∀ {α β γ δ : Type} (f : α ≃ β) (g : γ ≃ δ) (b : γ),
        Equiv.sumCongr f g (Sum.inr b) = Sum.inr (g b) := fun f g b => rfl
    have hphi_last : ∀ (hj : d + 1 ≤ d + 1),
        phi (d + 1) hj = (finCongr hout).trans
          (e.trans (Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))))) := by
      intro hj
      simp only [phi]
      rw [dif_neg (by omega : ¬ (d + 1 = 0))]
      simp
    have hinv : ∀ (j : ℕ) (hj : j ≤ d + 1) (i : Fin (dimT j)),
        Theta.evalAux j x' i =
          (match phi j hj i with
            | Sum.inl a => (∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 a
            | Sum.inr t => (∏ t ∈ Finset.range j, mu t) * yv t) := by
      intro j
      induction j with
      | zero =>
        intro hj i
        have hphi_zero : phi 0 hj = (finCongr hin).trans
            (e.trans (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m))))) := by
          simp only [phi]
          simp
        have hpt : phi 0 hj i =
            Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m)))
              (e (finCongr hin i)) := by
          rw [hphi_zero]
          rfl
        cases hh : phi 0 hj i with
        | inl a =>
          rw [hpt] at hh
          have h2 : e (finCongr hin i) = Sum.inl (Fin.cast h0 a) := by
            apply (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m)))).injective
            rw [hh, hsumCongr_inl, hcongr_cast, hcast_inv h0.symm a]
          show x (Fin.cast hin i) =
            (∏ t ∈ Finset.range 0, al t) * Theta0.evalAux 0 x0 a
          rw [Finset.range_zero, Finset.prod_empty, one_mul]
          show x (Fin.cast hin i) = x (e.symm (Sum.inl (Fin.cast h0 a)))
          rw [← h2, Equiv.symm_apply_apply, hcongr_cast]
        | inr t =>
          rw [hpt] at hh
          have h2 : e (finCongr hin i) = Sum.inr t := by
            apply (Equiv.sumCongr (finCongr h0.symm) (Equiv.refl (Fin (W - m)))).injective
            rw [hh, hsumCongr_inr]
            rfl
          show x (Fin.cast hin i) = (∏ s ∈ Finset.range 0, mu s) * yv t
          rw [Finset.range_zero, Finset.prod_empty, one_mul]
          show x (Fin.cast hin i) = x (e.symm (Sum.inr t))
          rw [← h2, Equiv.symm_apply_apply, hcongr_cast]
      | succ j ih =>
        intro hj i
        have hjd : j ≤ d := by omega
        have hpi_irrel : ∀ {h1 h2 : j + 1 ≤ d + 1} (y : Fin (dimT (j + 1))),
            phi (j + 1) h1 y = phi (j + 1) h2 y := fun y => rfl
        have hpi_irrel0 : ∀ {h1 h2 : j ≤ d + 1} (y : Fin (dimT j)),
            phi j h1 y = phi j h2 y := fun y => rfl
        have hrelu : ∀ (c z : ℝ), 0 ≤ c → max (c * z) 0 = c * max z 0 := by
          intro c z hc
          by_cases hz : z ≤ 0
          · rw [max_eq_right hz, mul_zero, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hz)]
          · rw [max_eq_left (le_of_lt (not_le.mp hz)),
              max_eq_left (mul_nonneg hc (le_of_lt (not_le.mp hz)))]
        have hLv : Theta.evalAux (j + 1) x' i =
            (if j < d then (fun u : ℝ => max u 0) else fun u : ℝ => u)
              ((∑ q : Fin (dimT j), wt j i q * Theta.evalAux j x' q) + bs j i) := rfl
        have hval_inl : ∀ (c : Fin (Theta0.dim j)),
            Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inl c)) =
              (∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c := by
          intro c
          rw [ih (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inl c)),
            Equiv.apply_symm_apply]
        have hval_inr : ∀ (g : Fin (W - m)),
            Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inr g)) =
              (∏ t ∈ Finset.range j, mu t) * yv g := by
          intro g
          rw [ih (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inr g)),
            Equiv.apply_symm_apply]
        cases hpi : phi (j + 1) hj i with
        | inl a =>
          have hwt_inl : ∀ (c : Fin (Theta0.dim j)),
              wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c)) = al j * Theta0.weight j a c := by
            intro c
            simp only [wt]
            rw [dif_pos hjd]
            show (match phi (j + 1) (hup1 j hjd) i,
                  phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inl c)) with
                | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                | _, _ => 0) = al j * Theta0.weight j a c
            rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
              Equiv.apply_symm_apply]
          have hwt_inr : ∀ (g : Fin (W - m)),
              wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g)) = 0 := by
            intro g
            simp only [wt]
            rw [dif_pos hjd]
            show (match phi (j + 1) (hup1 j hjd) i,
                  phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inr g)) with
                | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                | _, _ => 0) = 0
            rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
              Equiv.apply_symm_apply]
          have hbsv : bs j i = (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a := by
            simp only [bs]
            rw [dif_pos hjd]
            show (match phi (j + 1) (hup1 j hjd) i with
                | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
                | Sum.inr _ => 0) = (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
            rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi]
          have hzero : (∑ g : Fin (W - m), (0 : ℝ) * yv g) = 0 := by simp
          have hfac : al j * (∏ t ∈ Finset.range j, al t) =
              (∏ t ∈ Finset.range (j + 1), al t) := by
            rw [Finset.prod_range_succ]
            ring
          have hnn : 0 ≤ (∏ t ∈ Finset.range (j + 1), al t) := by
            refine Finset.prod_nonneg ?_
            intro t ht
            rw [Finset.mem_range] at ht
            exact le_of_lt (halpos t (Finset.mem_range.mpr (by omega)))
          have hsumfac : (∑ c : Fin (Theta0.dim j),
                al j * Theta0.weight j a c * ((∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c))
              = (∏ t ∈ Finset.range (j + 1), al t)
                * (∑ c : Fin (Theta0.dim j), Theta0.weight j a c * Theta0.evalAux j x0 c) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro c _
            rw [← hfac]
            ring
          have hsum1 : (∑ q : Fin (dimT j), wt j i q * Theta.evalAux j x' q) =
              (∑ c : Fin (Theta0.dim j),
                  al j * Theta0.weight j a c * ((∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c))
                + (∑ g : Fin (W - m), (0 : ℝ) * yv g) := by
            rw [← Equiv.sum_comp (phi j (hup0 j hjd)).symm
              (fun q => wt j i q * Theta.evalAux j x' q)]
            rw [Fintype.sum_sum_type]
            have e1 : ∀ c : Fin (Theta0.dim j),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c))
                    * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inl c))
                  = al j * Theta0.weight j a c
                    * ((∏ t ∈ Finset.range j, al t) * Theta0.evalAux j x0 c) := by
              intro c
              rw [hwt_inl c, hval_inl c]
            have e2 : ∀ g : Fin (W - m),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g))
                    * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inr g))
                  = (0 : ℝ) * yv g := by
              intro g
              rw [hwt_inr g, hval_inr g, zero_mul, zero_mul]
            rw [Finset.sum_congr rfl (fun c _ => e1 c), Finset.sum_congr rfl (fun g _ => e2 g)]
          have hT : Theta0.evalAux (j + 1) x0 a =
              (if j < d then (fun u : ℝ => max u 0) else fun u : ℝ => u)
                ((∑ c : Fin (Theta0.dim j), Theta0.weight j a c * Theta0.evalAux j x0 c)
                  + Theta0.bias j a) := rfl
          show Theta.evalAux (j + 1) x' i =
            (∏ t ∈ Finset.range (j + 1), al t) * Theta0.evalAux (j + 1) x0 a
          rw [hLv, hsum1, hzero, add_zero, hbsv, hsumfac, ← mul_add, hT]
          by_cases hlt : j < d
          · rw [if_pos hlt]
            exact hrelu _ _ hnn
          · rw [if_neg hlt]


        | inr t =>
          have hwt_inl : ∀ (c : Fin (Theta0.dim j)),
              wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c)) = 0 := by
            intro c
            simp only [wt]
            rw [dif_pos hjd]
            show (match phi (j + 1) (hup1 j hjd) i,
                  phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inl c)) with
                | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                | _, _ => 0) = 0
            rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
              Equiv.apply_symm_apply]
          have hwt_inr : ∀ (g : Fin (W - m)),
              wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g)) = (if t = g then mu j else 0) := by
            intro g
            simp only [wt]
            rw [dif_pos hjd]
            show (match phi (j + 1) (hup1 j hjd) i,
                  phi j (hup0 j hjd) ((phi j (hup0 j hjd)).symm (Sum.inr g)) with
                | Sum.inl a, Sum.inl c => al j * Theta0.weight j a c
                | Sum.inr b, Sum.inr g => if b = g then mu j else 0
                | _, _ => 0) = (if t = g then mu j else 0)
            rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi,
              Equiv.apply_symm_apply]
          have hbsv : bs j i = 0 := by
            simp only [bs]
            rw [dif_pos hjd]
            show (match phi (j + 1) (hup1 j hjd) i with
                | Sum.inl a => (∏ t ∈ Finset.range (j + 1), al t) * Theta0.bias j a
                | Sum.inr _ => 0) = 0
            rw [hpi_irrel (h1 := hup1 j hjd) (h2 := hj) (y := i), hpi]
          have hfacm : mu j * (∏ s ∈ Finset.range j, mu s) =
              (∏ s ∈ Finset.range (j + 1), mu s) := by
            rw [Finset.prod_range_succ]
            ring
          have hreassoc : mu j * ((∏ s ∈ Finset.range j, mu s) * yv t) =
              (∏ s ∈ Finset.range (j + 1), mu s) * yv t := by
            rw [← hfacm]
            ring
          have hnnc : 0 ≤ (∏ s ∈ Finset.range (j + 1), mu s) := by
            refine Finset.prod_nonneg ?_
            intro s hs
            rw [Finset.mem_range] at hs
            exact le_of_lt (hmupos s (Finset.mem_range.mpr (by omega)))
          have hsum1 : (∑ q : Fin (dimT j), wt j i q * Theta.evalAux j x' q) =
              mu j * ((∏ s ∈ Finset.range j, mu s) * yv t) := by
            rw [← Equiv.sum_comp (phi j (hup0 j hjd)).symm
              (fun q => wt j i q * Theta.evalAux j x' q)]
            rw [Fintype.sum_sum_type]
            have e1 : ∀ c : Fin (Theta0.dim j),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inl c))
                    * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inl c)) = 0 := by
              intro c
              rw [hwt_inl c, zero_mul]
            have e2 : ∀ g : Fin (W - m),
                wt j i ((phi j (hup0 j hjd)).symm (Sum.inr g))
                    * Theta.evalAux j x' ((phi j (hup0 j hjd)).symm (Sum.inr g))
                  = (if t = g then mu j else 0) * ((∏ s ∈ Finset.range j, mu s) * yv g) := by
              intro g
              rw [hwt_inr g, hval_inr g]
            rw [Finset.sum_congr rfl (fun c _ => e1 c), Finset.sum_congr rfl (fun g _ => e2 g)]
            have hz : (∑ c : Fin (Theta0.dim j), (0 : ℝ)) = 0 := by simp
            rw [hz, zero_add]
            refine Eq.trans (Finset.sum_eq_single t ?_ ?_) ?_
            · intro g _ hg
              rw [if_neg (fun h => hg h.symm), zero_mul]
            · intro ht
              exact absurd (Finset.mem_univ t) ht
            · rw [if_pos rfl]
          show Theta.evalAux (j + 1) x' i =
            (∏ s ∈ Finset.range (j + 1), mu s) * yv t
          rw [hLv, hsum1, hbsv, add_zero, hreassoc]
          by_cases hlt : j < d
          · rw [if_pos hlt]
            exact max_eq_left (mul_nonneg hnnc (hx t))
          · rw [if_neg hlt]




    have hkey := hinv (d + 1) le_rfl (Fin.cast hout.symm i)
    have hphi_pt : phi (d + 1) le_rfl (Fin.cast hout.symm i) =
        Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))) (e i) := by
      rw [hphi_last le_rfl]
      change Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m)))
          (e ((finCongr hout) (Fin.cast hout.symm i))) =
        Equiv.sumCongr (finCongr hout0.symm) (Equiv.refl (Fin (W - m))) (e i)
      rw [hcongr_cast, hcast_inv hout i]
    refine hkey.trans ?_
    rw [hphi_pt]
    cases hh : e i with
    | inl a =>
      rw [hsumCongr_inl]
      simp only [hcongr_cast, halprod, one_mul]
      rfl
    | inr t =>
      show (∏ s ∈ Finset.range (d + 1), mu s) * yv ((Equiv.refl (Fin (W - m))) t) =
        x (e.symm (Sum.inr t))
      rw [hmulprod, one_mul]
      rfl





  refine ⟨Theta, rfl, hin, hout, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hdimT j hj
  · intro j
    have hmem : 0 ∈ Finset.range (Theta0.depth + 2) := by
      rw [Finset.mem_range]; omega
    have hmS : m ≤ (Finset.range (Theta0.depth + 2)).sup Theta0.dim := by
      calc m = Theta0.dim 0 := h0.symm
        _ ≤ (Finset.range (Theta0.depth + 2)).sup Theta0.dim := Finset.le_sup hmem
    by_cases hj : j ≤ d + 1
    · have hj' : j ≤ Theta0.depth + 1 := hj
      have hmemj : j ∈ Finset.range (Theta0.depth + 2) := by
        rw [Finset.mem_range]; omega
      have hjS : Theta0.dim j ≤ (Finset.range (Theta0.depth + 2)).sup Theta0.dim :=
        Finset.le_sup hmemj
      rw [show Theta.dim j = Theta0.dim j + (W - m) from hdimT j hj]
      omega
    · rw [show Theta.dim j = 0 from if_neg hj]
      omega
  · intro j hj
    have hj' : j ≤ d := hj
    exact le_trans (hsharp j hj') (hallayer j (Finset.mem_range.mpr (by omega)))
  · have hstep : (∏ j ∈ Finset.range (d + 1), ssnpFactor Theta j) ≤
        ∏ j ∈ Finset.range (d + 1), max (al j * ssnpFactor Theta0 j) (mu j) := by
      refine Finset.prod_le_prod ?_ ?_
      · intro j _
        refine Real.sSup_nonneg ?_
        rintro c ⟨I, J, hI, hJ, rfl⟩
        exact hsub_nonneg _ _ (Theta.weight j) I J
      · intro j hj
        exact hsharp j (by rw [Finset.mem_range] at hj; omega)
    have hgoal : (∏ j ∈ Finset.range (d + 1), ssnpFactor Theta j) ≤
        max 1 (∏ j ∈ Finset.range (d + 1), ssnpFactor Theta0 j) :=
      le_trans hstep halprod2
    exact hgoal
  · exact heval


  /- @proof-region region.target-node.session.c4c9cc57e723719b end -/

end
end Statlib.Imported

