import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix.Norms.L2Operator
open Matrix
open PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet
open PaperProofTasks.job_paper_33e631f4510547698aa6a79a62f1e3ce.Statlib.Imported
namespace Statlib.Imported.SharpSerialManual
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported.SharpSerialManual then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported.SharpSerialManual))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem sharp_statopia_math_node_19770753_f6ded2e0 : ∀ (w0 wk wk1 wkp : ℕ)
    (m' n' : Type) [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']
    (Wk : Matrix m' n' ℝ) (bk : m' → ℝ) (Jset : Set (Finset n'))
    (B : Matrix (Fin wk1) (Fin wk) ℝ) (β : Fin wk1 → ℝ)
    (Bp : Matrix (Fin wk) (Fin wkp) ℝ) (βp : Fin wk → ℝ)
    (lam : ℝ) (hlam : 0 < lam)
    (pkr : m' ≃ ((Fin 1 ⊕ Fin w0) ⊕ Fin wk1))
    (pkc : n' ≃ ((Fin 1 ⊕ Fin w0) ⊕ Fin wk))
    (hWk : ∀ (i : m') (j : n'),
      Wk i j =
        (match pkr i, pkc j with
         | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _) => 1
         | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => 0
         | Sum.inl (Sum.inl _), Sum.inr _ => 0
         | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => 0
         | Sum.inl (Sum.inr r), Sum.inl (Sum.inr s) => if r = s then 1 else 0
         | Sum.inl (Sum.inr _), Sum.inr _ => 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr t, Sum.inr s => B t s))
    (hbk : ∀ (i : m'),
      bk i = (match pkr i with | Sum.inl _ => 0 | Sum.inr t => lam * β t))
    (hJset : ∀ J ∈ Jset, ∀ s1 s2 : Fin wk, s1 ≠ s2 →
      (∃ j ∈ J, pkc j = Sum.inr s1) → (∃ j ∈ J, pkc j = Sum.inr s2) →
      (Bp s1, βp s1) ≠ -(Bp s2, βp s2))
    (hBnd : ∀ (R : Finset (Fin wk1)) (S : Finset (Fin wk)),
      R ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota B β → S ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota Bp βp →
      PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)) ≤ 1),
    ssnp Wk bk Jset ≤ 1 := by
  /- @proof-region region.native.F367_Node_19770753_f6ded2e0_a7c4b8ad begin -/
  intro w0 wk wk1 wkp m' n' _ _ _ _ Wk bk Jset B β Bp βp lam hlam pkr pkc hWk hbk hJset hBnd
  refine Real.sSup_le ?_ zero_le_one
  rintro r ⟨I, hI, J, hJ, rfl⟩
  let M : Matrix ↥I ↥J ℝ := Wk.submatrix (Subtype.val : ↥I → m') (Subtype.val : ↥J → n')
  change PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M ≤ 1
  set R : Finset (Fin wk1) := Finset.univ.filter (fun t => ∃ i : ↥I, pkr (i : m') = Sum.inr t) with hRdef
  set S : Finset (Fin wk) := Finset.univ.filter (fun s => ∃ j : ↥J, pkc (j : n') = Sum.inr s) with hSdef
  have hRmem : ∀ t, t ∈ R ↔ ∃ i : ↥I, pkr (i : m') = Sum.inr t := by
    intro t
    rw [hRdef]
    simp
  have hSmem : ∀ s, s ∈ S ↔ ∃ j : ↥J, pkc (j : n') = Sum.inr s := by
    intro s
    rw [hSdef]
    simp
  have hrowNet : ∀ (i : m') (t : Fin wk1) (j : n'), pkr i = Sum.inr t →
      Wk i j = match pkc j with | Sum.inl _ => (0 : ℝ) | Sum.inr s => B t s := by
    intro i t j ht
    rw [hWk i j, ht]
    rcases hx : pkc j with (c | u)
    · rcases c with (u' | r') <;> rfl
    · rfl
  have hrowState : ∀ (i : m') (q : Fin 1 ⊕ Fin w0) (j : n'), pkr i = Sum.inl q →
      Wk i j = if Sum.inl q = pkc j then (1 : ℝ) else 0 := by
    intro i q j hq
    rw [hWk i j, hq]
    rcases hx : pkc j with (c | u)
    · rcases q with (u₀ | r₀) <;> rcases c with (u₁ | r₁)
      · have huu : u₁ = u₀ := Subsingleton.elim u₁ u₀
        simp [hx, huu]
      · simp
      · simp
      · by_cases h : r₀ = r₁ <;> simp [h]
    · rcases q with (u₀ | r₀) <;> simp
  have hSIota : S ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota Bp βp := by
    intro s1 hs1 s2 hs2 hne
    obtain ⟨j1, hpk1⟩ := (hSmem s1).1 hs1
    obtain ⟨j2, hpk2⟩ := (hSmem s2).1 hs2
    exact hJset J hJ s1 s2 hne ⟨(j1 : n'), j1.2, hpk1⟩ ⟨(j2 : n'), j2.2, hpk2⟩
  have hRIota : R ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota B β := by
    intro t ht s hs hts hEq
    obtain ⟨i, hpi⟩ := (hRmem t).1 ht
    obtain ⟨j, hpj⟩ := (hRmem s).1 hs
    have hB : B t = -B s := by
      have h := congrArg Prod.fst hEq
      simpa using h
    have hβ : β t = -β s := by
      have h := congrArg Prod.snd hEq
      simpa using h
    refine hI (i : m') i.2 (j : m') j.2 ?_ ?_
    · intro h
      rw [h] at hpi
      exact hts (Sum.inr.inj (hpi.symm.trans hpj))
    · have hW : Wk (i : m') = -(Wk (j : m')) := by
        funext x
        rw [Pi.neg_apply, hrowNet (i : m') t x hpi, hrowNet (j : m') s x hpj]
        rcases hx : pkc x with (c | u)
        · simp
        · show B t u = -B s u
          simpa using congrFun hB u
      have hb : bk (i : m') = -(bk (j : m')) := by
        rw [hbk (i : m'), hbk (j : m'), hpi, hpj]
        show lam * β t = -(lam * β s)
        rw [hβ, mul_neg]
      refine Prod.ext ?_ ?_
      · simpa using hW
      · simpa using hb
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  change ‖(Matrix.toEuclideanLin M) x‖ ≤ 1 * ‖x‖
  rw [Matrix.toEuclideanLin_apply]
  set v : ↥J → ℝ := x.ofLp with hv
  have hattachS : ∀ (f : Fin wk → ℝ), (∑ s : ↥S, f (s : Fin wk)) = ∑ s ∈ S, f s := by
    intro f
    refine Finset.sum_bij (fun (a : ↥S) (_ : a ∈ (Finset.univ : Finset ↥S)) => (a : Fin wk)) ?_ ?_ ?_ ?_
    · intro a _
      exact a.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
    · intro a _
      rfl
  have hattachR : ∀ (f : Fin wk1 → ℝ), (∑ t : ↥R, f (t : Fin wk1)) = ∑ t ∈ R, f t := by
    intro f
    refine Finset.sum_bij (fun (a : ↥R) (_ : a ∈ (Finset.univ : Finset ↥R)) => (a : Fin wk1)) ?_ ?_ ?_ ?_
    · intro a _
      exact a.2
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro b hb
      exact ⟨⟨b, hb⟩, Finset.mem_univ _, rfl⟩
    · intro a _
      rfl
  have hleft : ‖WithLp.toLp 2 (M.mulVec v)‖ = Real.sqrt (∑ i : ↥I, (M.mulVec v i)^2) := by
    rw [EuclideanSpace.norm_eq]
    simp
  have hright : ‖x‖ = Real.sqrt (∑ j : ↥J, (v j)^2) := by
    rw [EuclideanSpace.norm_eq]
    simp [← hv]
  rw [hleft, hright, one_mul]
  apply Real.sqrt_le_sqrt
  have hkey : ∀ (a : (Fin 1 ⊕ Fin w0) ⊕ Fin wk) (g : ↥J → ℝ),
      (∑ j : ↥J, (if a = pkc (j : n') then (1 : ℝ) else 0) * g j)^2
        = ∑ j : ↥J, (if a = pkc (j : n') then (g j)^2 else 0) := by
    intro a g
    by_cases hex : ∃ j : ↥J, a = pkc (j : n')
    · obtain ⟨j₀, hj₀⟩ := hex
      have hT : ∀ j : ↥J, (a = pkc (j : n')) ↔ j = j₀ := by
        intro j
        constructor
        · intro h
          exact Subtype.ext (pkc.injective (h.symm.trans hj₀))
        · intro h
          rw [h]
          exact hj₀
      have hfilter : (Finset.univ : Finset ↥J).filter (fun j : ↥J => a = pkc (j : n')) = {j₀} := by
        ext j
        rw [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h => (hT j).1 h.2, fun h => ⟨by simp, (hT j).2 h⟩⟩
      have e1 : (∑ j : ↥J, (if a = pkc (j : n') then (1 : ℝ) else 0) * g j) = g j₀ := by
        have h₁ : (∑ j : ↥J, (if a = pkc (j : n') then (1 : ℝ) else 0) * g j)
            = ∑ j : ↥J, (if a = pkc (j : n') then (1 : ℝ) * g j else 0) :=
          Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
        rw [h₁, ← Finset.sum_filter, hfilter]
        simp [hj₀]
      have e2 : (∑ j : ↥J, (if a = pkc (j : n') then (g j)^2 else 0)) = (g j₀)^2 := by
        rw [← Finset.sum_filter, hfilter]
        simp [hj₀]
      rw [e1, e2]
    · push_neg at hex
      have e1 : (∑ j : ↥J, (if a = pkc (j : n') then (1 : ℝ) else 0) * g j) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [if_neg (hex j), zero_mul]
      have e2 : (∑ j : ↥J, (if a = pkc (j : n') then (g j)^2 else 0)) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [if_neg (hex j)]
      rw [e1, e2, pow_two, mul_zero]
  set Y : Fin wk → ℝ := fun s => ∑ j : ↥J, (if Sum.inr s = pkc (j : n') then v j else 0) with hYdef
  have hYval : ∀ s : Fin wk,
      Y s = ∑ j : ↥J, (if Sum.inr s = pkc (j : n') then (1 : ℝ) else 0) * v j := by
    intro s
    simp only [hYdef]
    exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
  have hYsq : ∀ s : Fin wk,
      (Y s)^2 = ∑ j : ↥J, (if Sum.inr s = pkc (j : n') then (v j)^2 else 0) := by
    intro s
    rw [hYval s, hkey (Sum.inr s) v]
  have hYzero : ∀ s : Fin wk, s ∉ S → Y s = 0 := by
    intro s hs
    rw [hYval s]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have hne : ¬ (Sum.inr s = pkc (j : n')) := by
      intro h
      exact hs ((hSmem s).2 ⟨j, h.symm⟩)
    rw [if_neg hne, zero_mul]
  have hNetEntryF : ∀ (i : ↥I) (t : Fin wk1), pkr (i : m') = Sum.inr t →
      M.mulVec v i = ∑ s ∈ S, B t s * Y s := by
    intro i t hpi
    have e0 : M.mulVec v i =
        ∑ j : ↥J, (match pkc (j : n') with | Sum.inl _ => (0 : ℝ) | Sum.inr s => B t s) * v j := by
      rw [show M.mulVec v i = ∑ j : ↥J, Wk (i : m') (j : n') * v j from rfl]
      exact Finset.sum_congr rfl (fun j _ => by rw [hrowNet (i : m') t (j : n') hpi])
    rw [e0]
    have e1 : (∑ j : ↥J, (match pkc (j : n') with | Sum.inl _ => (0 : ℝ) | Sum.inr s => B t s) * v j)
        = ∑ j : ↥J, ∑ s : Fin wk, (if Sum.inr s = pkc (j : n') then B t s * v j else 0) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rcases hx : pkc (j : n') with (c | u)
      · have hz : (∑ s : Fin wk, (if Sum.inr s = Sum.inl c then B t s * v j else 0)) = 0 := by
          refine Finset.sum_eq_zero (fun s _ => ?_)
          rw [if_neg (by simp)]
        rw [hz]
        simp
      · have hz : (∑ s : Fin wk,
            (if Sum.inr s = (Sum.inr u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk)) then B t s * v j else 0))
            = B t u * v j := by
          rw [← Finset.sum_filter]
          have hf : (Finset.univ : Finset (Fin wk)).filter
              (fun s : Fin wk => Sum.inr s = (Sum.inr u : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk))) = {u} := by
            ext b
            rw [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => Sum.inr.inj h.2, fun h => ⟨by simp, by rw [h]⟩⟩
          rw [hf, Finset.sum_singleton]
        rw [hz]
    rw [e1, Finset.sum_comm]
    have e2 : (∑ s : Fin wk, ∑ j : ↥J, (if Sum.inr s = pkc (j : n') then B t s * v j else 0))
        = ∑ s : Fin wk, B t s * Y s := by
      refine Finset.sum_congr rfl (fun s _ => ?_)
      have h1 : (∑ j : ↥J, (if Sum.inr s = pkc (j : n') then B t s * v j else 0))
          = ∑ j : ↥J, B t s * ((if Sum.inr s = pkc (j : n') then (1 : ℝ) else 0) * v j) :=
        Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
      rw [h1, ← Finset.mul_sum, ← hYval s]
    rw [e2]
    have hsub : (∑ s : Fin wk, B t s * Y s) = ∑ s ∈ S, B t s * Y s := by
      have h1 : (∑ s : Fin wk, B t s * Y s) = ∑ s : Fin wk, (if s ∈ S then B t s * Y s else 0) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        by_cases hs : s ∈ S
        · rw [if_pos hs]
        · rw [if_neg hs, hYzero s hs, mul_zero]
      have hf : (Finset.univ : Finset (Fin wk)).filter (fun s : Fin wk => s ∈ S) = S := by
        ext s
        simp
      rw [h1, ← Finset.sum_filter, hf]
    rw [hsub]
  have hbnd2 : (∑ t : ↥R, ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)) t)^2)
      ≤ ∑ s : ↥S, (Y (s : Fin wk))^2 := by
    have h3 : ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)))‖ ≤ 1 :=
      hBnd R S hRIota hSIota
    have h4 := ContinuousLinearMap.le_opNorm
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk))))
      (WithLp.toLp 2 (fun s : ↥S => Y (s : Fin wk)))
    have h5 : ‖WithLp.toLp 2 ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)))‖
        ≤ 1 * ‖WithLp.toLp 2 (fun s : ↥S => Y (s : Fin wk))‖ := by
      have h4' : ‖WithLp.toLp 2 ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)))‖
          ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)))‖ * ‖WithLp.toLp 2 (fun s : ↥S => Y (s : Fin wk))‖ := by
        simpa [Matrix.toEuclideanLin_apply] using h4
      exact le_trans h4' (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    have e1 : (∑ t : ↥R, ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)) t)^2)
        = ‖WithLp.toLp 2 ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)))‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    have e2 : (∑ s : ↥S, (Y (s : Fin wk))^2) = ‖WithLp.toLp 2 (fun s : ↥S => Y (s : Fin wk))‖^2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp
    have h6 : ‖WithLp.toLp 2 ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)))‖
        * ‖WithLp.toLp 2 ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)))‖
        ≤ ‖WithLp.toLp 2 (fun s : ↥S => Y (s : Fin wk))‖ * ‖WithLp.toLp 2 (fun s : ↥S => Y (s : Fin wk))‖ := by
      have h7 := mul_le_mul h5 h5 (norm_nonneg _) (by rw [one_mul]; exact norm_nonneg _)
      rwa [one_mul] at h7
    rw [e1, e2, pow_two, pow_two]
    exact h6
  have hnetSum' : (∑ t ∈ R, (∑ s ∈ S, B t s * Y s)^2)
      = ∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ∃ t : Fin wk1, pkr (i : m') = Sum.inr t), (M.mulVec v i)^2 := by
    refine Finset.sum_bij
      (fun (t : Fin wk1) (ht : t ∈ R) => Classical.choose ((hRmem t).1 ht)) ?_ ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨t, Classical.choose_spec ((hRmem t).1 ht)⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := Classical.choose_spec ((hRmem t₁).1 ht₁)
      have h2 := Classical.choose_spec ((hRmem t₂).1 ht₂)
      have hsub : ((Classical.choose ((hRmem t₁).1 ht₁) : ↥I) : m') = ((Classical.choose ((hRmem t₂).1 ht₂) : ↥I) : m') := by
        have hh := congrArg (fun z : ↥I => (z : m')) heq
        simpa using hh
      have h3 : (Sum.inr t₁ : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk1)) = Sum.inr t₂ := by
        rw [← h1, hsub, h2]
      exact Sum.inr.inj h3
    · intro a ha
      obtain ⟨t₀, ht₀⟩ := (Finset.mem_filter.1 ha).2
      refine ⟨t₀, (hRmem t₀).2 ⟨a, ht₀⟩, ?_⟩
      apply Subtype.ext
      exact pkr.injective ((Classical.choose_spec ((hRmem t₀).1 ((hRmem t₀).2 ⟨a, ht₀⟩))).trans ht₀.symm)
    · intro t ht
      exact (congrArg (fun z => z^2) (hNetEntryF (Classical.choose ((hRmem t).1 ht)) t (Classical.choose_spec ((hRmem t).1 ht)))).symm
  have hnetSum : (∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ∃ t : Fin wk1, pkr (i : m') = Sum.inr t), (M.mulVec v i)^2)
      = ∑ t ∈ R, (∑ s ∈ S, B t s * Y s)^2 := hnetSum'.symm
  have hnet2 : (∑ t : ↥R, ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)) t)^2)
      = ∑ t ∈ R, (∑ s ∈ S, B t s * Y s)^2 := by
    rw [← hattachR (fun t => (∑ s ∈ S, B t s * Y s)^2)]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    show ((B.submatrix (Subtype.val : ↥R → Fin wk1) (Subtype.val : ↥S → Fin wk)).mulVec (fun s : ↥S => Y (s : Fin wk)) t)^2
      = (∑ s ∈ S, B (t : Fin wk1) s * Y s)^2
    rw [← hattachS (fun s => B (t : Fin wk1) s * Y s)]
    simp [Matrix.mulVec, dotProduct]
  have hstateAt : ∀ (i : ↥I), (¬ ∃ t : Fin wk1, pkr (i : m') = Sum.inr t) →
      (M.mulVec v i)^2 = ∑ j : ↥J,
        (if (∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c) then (v j)^2 else 0) := by
    intro i hi
    obtain ⟨q, hq⟩ : ∃ q : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl q := by
      rcases h : pkr (i : m') with (q | t)
      · exact ⟨q, rfl⟩
      · exact absurd ⟨t, h⟩ hi
    have hiff : ∀ j : ↥J, (Sum.inl q = pkc (j : n')) ↔
        (∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c) := by
      intro j
      constructor
      · intro h
        exact ⟨q, hq, h.symm⟩
      · rintro ⟨c, hc1, hc2⟩
        have hqc : q = c := Sum.inl.inj (by rw [← hq, hc1])
        rw [hqc, ← hc2]
    have key : (M.mulVec v i)^2 = ∑ j : ↥J, (if Sum.inl q = pkc (j : n') then (v j)^2 else 0) := by
      have e0 : M.mulVec v i = ∑ j : ↥J, (if Sum.inl q = pkc (j : n') then (1 : ℝ) else 0) * v j := by
        rw [show M.mulVec v i = ∑ j : ↥J, Wk (i : m') (j : n') * v j from rfl]
        exact Finset.sum_congr rfl (fun j _ => by rw [hrowState (i : m') q (j : n') hq])
      rw [e0, hkey (Sum.inl q) v]
    rw [key]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : Sum.inl q = pkc (j : n')
    · rw [if_pos h, if_pos ((hiff j).1 h)]
    · rw [if_neg h, if_neg (fun hh => h ((hiff j).2 hh))]
  have hstatePart : (∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ¬ ∃ t : Fin wk1, pkr (i : m') = Sum.inr t), (M.mulVec v i)^2)
      ≤ ∑ j ∈ (Finset.univ : Finset ↥J).filter (fun j : ↥J => ¬ ∃ s : Fin wk, pkc (j : n') = Sum.inr s), (v j)^2 := by
    have e2 : (∑ j ∈ (Finset.univ : Finset ↥J).filter (fun j : ↥J => ¬ ∃ s : Fin wk, pkc (j : n') = Sum.inr s), (v j)^2)
        = ∑ j : ↥J, (if ¬ ∃ s : Fin wk, pkc (j : n') = Sum.inr s then (v j)^2 else 0) := by
      rw [Finset.sum_filter]
    rw [e2]
    have e1 : (∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ¬ ∃ t : Fin wk1, pkr (i : m') = Sum.inr t), (M.mulVec v i)^2)
        = ∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ¬ ∃ t : Fin wk1, pkr (i : m') = Sum.inr t),
            ∑ j : ↥J, (if (∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c) then (v j)^2 else 0) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      exact hstateAt i (Finset.mem_filter.1 hi).2
    rw [e1, Finset.sum_comm]
    refine Finset.sum_le_sum (fun j _ => ?_)
    by_cases hj : ∃ s : Fin wk, pkc (j : n') = Sum.inr s
    · rw [if_neg (fun h : ¬ ∃ s : Fin wk, pkc (j : n') = Sum.inr s => h hj)]
      refine le_of_eq (Finset.sum_eq_zero (fun i hi => ?_))
      have hne : ¬ (∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c) := by
        rintro ⟨c, hc1, hc2⟩
        obtain ⟨s, hs⟩ := hj
        have hcontra : (Sum.inl c : ((Fin 1 ⊕ Fin w0) ⊕ Fin wk)) = Sum.inr s := by rw [← hc2, hs]
        exact absurd hcontra (by simp)
      rw [if_neg hne]
    · rw [if_pos hj]
      set T : Finset ↥I := (Finset.univ : Finset ↥I).filter (fun i : ↥I => ¬ ∃ t : Fin wk1, pkr (i : m') = Sum.inr t) with hT
      have hcard : (T.filter (fun i : ↥I => ∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        obtain ⟨ca, hca1, hca2⟩ := (Finset.mem_filter.1 ha).2
        obtain ⟨cb, hcb1, hcb2⟩ := (Finset.mem_filter.1 hb).2
        have hcc : ca = cb := Sum.inl.inj (by rw [← hca2, hcb2])
        refine Subtype.ext (pkr.injective ?_)
        rw [hca1, hcb1, hcc]
      have hsum : (∑ i ∈ T, (if (∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c) then (v j)^2 else 0))
          = (T.filter (fun i : ↥I => ∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c)).card * (v j)^2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      have hcardR : ((T.filter (fun i : ↥I => ∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c)).card : ℝ) ≤ (1 : ℝ) := by
        simpa using Nat.cast_le.mpr hcard
      calc (T.filter (fun i : ↥I => ∃ c : Fin 1 ⊕ Fin w0, pkr (i : m') = Sum.inl c ∧ pkc (j : n') = Sum.inl c)).card * (v j)^2
          ≤ 1 * (v j)^2 := mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)
        _ = (v j)^2 := one_mul _
  have hSsum : (∑ s : ↥S, (Y (s : Fin wk))^2)
      = ∑ j ∈ (Finset.univ : Finset ↥J).filter (fun j : ↥J => ∃ s : Fin wk, pkc (j : n') = Sum.inr s), (v j)^2 := by
    have eR : (∑ j ∈ (Finset.univ : Finset ↥J).filter (fun j : ↥J => ∃ s : Fin wk, pkc (j : n') = Sum.inr s), (v j)^2)
        = ∑ j : ↥J, (if (∃ s : Fin wk, pkc (j : n') = Sum.inr s) then (v j)^2 else 0) := by
      rw [Finset.sum_filter]
    rw [eR]
    have eL : (∑ s : ↥S, (Y (s : Fin wk))^2)
        = ∑ j : ↥J, ∑ s : ↥S, (if Sum.inr (s : Fin wk) = pkc (j : n') then (v j)^2 else 0) := by
      have h1 : (∑ s : ↥S, (Y (s : Fin wk))^2)
          = ∑ s : ↥S, ∑ j : ↥J, (if Sum.inr (s : Fin wk) = pkc (j : n') then (v j)^2 else 0) := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        exact hYsq (s : Fin wk)
      rw [h1, Finset.sum_comm]
    rw [eL]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : ∃ s : Fin wk, pkc (j : n') = Sum.inr s
    · rw [if_pos hj]
      obtain ⟨s₀, hs₀⟩ := hj
      have hmem : s₀ ∈ S := (hSmem s₀).2 ⟨j, hs₀⟩
      have hfil : (Finset.univ : Finset ↥S).filter (fun s : ↥S => Sum.inr (s : Fin wk) = pkc (j : n')) = {⟨s₀, hmem⟩} := by
        ext s
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h
          exact Subtype.ext (Sum.inr.inj (h.2.trans hs₀))
        · intro h
          rw [h]
          exact ⟨by simp, by rw [hs₀]⟩
      have h2 : (∑ s : ↥S, (if Sum.inr (s : Fin wk) = pkc (j : n') then (v j)^2 else 0)) = (v j)^2 := by
        rw [← Finset.sum_filter, hfil, Finset.sum_singleton]
      rw [h2]
    · rw [if_neg hj]
      refine Finset.sum_eq_zero (fun s _ => ?_)
      rw [if_neg (fun h => hj ⟨(s : Fin wk), h.symm⟩)]
  have hnetbound : (∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ∃ t : Fin wk1, pkr (i : m') = Sum.inr t), (M.mulVec v i)^2)
      ≤ ∑ j ∈ (Finset.univ : Finset ↥J).filter (fun j : ↥J => ∃ s : Fin wk, pkc (j : n') = Sum.inr s), (v j)^2 := by
    rw [hnetSum, ← hnet2]
    exact hbnd2.trans (le_of_eq hSsum)
  have hrowsplit : (∑ i : ↥I, (M.mulVec v i)^2)
      = (∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ∃ t : Fin wk1, pkr (i : m') = Sum.inr t), (M.mulVec v i)^2)
      + (∑ i ∈ (Finset.univ : Finset ↥I).filter (fun i : ↥I => ¬ ∃ t : Fin wk1, pkr (i : m') = Sum.inr t), (M.mulVec v i)^2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ↥I))
      (p := fun i : ↥I => ∃ t : Fin wk1, pkr (i : m') = Sum.inr t) (f := fun i : ↥I => (M.mulVec v i)^2)]
  have hcolsplit : (∑ j : ↥J, (v j)^2)
      = (∑ j ∈ (Finset.univ : Finset ↥J).filter (fun j : ↥J => ∃ s : Fin wk, pkc (j : n') = Sum.inr s), (v j)^2)
      + (∑ j ∈ (Finset.univ : Finset ↥J).filter (fun j : ↥J => ¬ ∃ s : Fin wk, pkc (j : n') = Sum.inr s), (v j)^2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ↥J))
      (p := fun j : ↥J => ∃ s : Fin wk, pkc (j : n') = Sum.inr s) (f := fun j : ↥J => (v j)^2)]
  rw [hrowsplit, hcolsplit]
  exact add_le_add hnetbound hstatePart
  /- @proof-region region.native.F367_Node_19770753_f6ded2e0_a7c4b8ad end -/

#print axioms sharp_statopia_math_node_19770753_f6ded2e0
end
end Statlib.Imported.SharpSerialManual

