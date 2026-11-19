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
theorem statopia_math_node_1327161184_6dfa0189 : ∀ (P c n : ℕ) (sz : Fin P → ℕ) (m1 : ℕ)
    (col : (p : Fin P) → Fin (sz p) → Fin n)
    (W : (p : Fin P) → Matrix (Fin m1) (Fin (sz p)) ℝ)
    (b : (p : Fin P) → Fin m1 → ℝ)
    (Lext : Matrix (Fin c) (Fin n) ℝ)
    (beta : ℝ) (hbeta : 0 < beta)
    (hcol : ∀ p : Fin P, Function.Injective (col p))
    (hdisj : ∀ p p' : Fin P, p ≠ p' →
      Disjoint (col p '' (Finset.univ : Finset (Fin (sz p))))
        (col p' '' (Finset.univ : Finset (Fin (sz p'))))),
    let row : Fin P → Fin m1 → Fin (P * m1 + c) := fun p i =>
      ⟨(p : ℕ) * m1 + (i : ℕ), by
        have h1 : (p : ℕ) + 1 ≤ P := p.isLt
        have h2 : (i : ℕ) < m1 := i.isLt
        calc (p : ℕ) * m1 + (i : ℕ) < (p : ℕ) * m1 + m1 := Nat.add_lt_add_left h2 _
          _ = ((p : ℕ) + 1) * m1 := by ring
          _ ≤ P * m1 := Nat.mul_le_mul_right m1 h1
          _ ≤ P * m1 + c := Nat.le_add_right _ _⟩
    let extra : Fin c → Fin (P * m1 + c) := fun e =>
      ⟨P * m1 + (e : ℕ), Nat.add_lt_add_left e.isLt (P * m1)⟩
    ∀ (L : Matrix (Fin (P * m1 + c)) (Fin n) ℝ) (bL : Fin (P * m1 + c) → ℝ),
      (∀ (p : Fin P) (i : Fin m1) (i' : Fin (sz p)),
        L (row p i) (col p i') = beta * W p i i') →
      (∀ (p : Fin P) (i : Fin m1) (j : Fin n),
        (∀ i' : Fin (sz p), col p i' ≠ j) → L (row p i) j = 0) →
      (∀ (e : Fin c) (j : Fin n), L (extra e) j = Lext e j) →
      (∀ I ∈ admissibleIdx L bL, ∀ p : Fin P,
        ((Finset.univ : Finset (Fin m1)).filter (fun i => row p i ∈ I))
          ∈ admissibleIdx (W p) (b p)) →
      ∀ (Irows : Finset (Finset (Fin n)))
        (J0 : (p : Fin P) → Finset (Finset (Fin (sz p)))) (gamma delta : ℝ),
        (∀ J ∈ Irows, ∀ p : Fin P,
          ((Finset.univ : Finset (Fin (sz p))).filter (fun i => col p i ∈ J)) ∈ J0 p) →
        (∀ p : Fin P, ssnpNorm (admissibleIdx (W p) (b p)) (J0 p) (W p) ≤ gamma) →
        (∀ J ∈ Irows,
          opNormSpectral (Lext.submatrix (fun e : Fin c => e) (fun j : ↥J => (j : Fin n)))
            ≤ delta) →
        ssnpNorm (admissibleIdx L bL) Irows L ≤ Real.sqrt (delta ^ 2 + (beta * gamma) ^ 2) := by
  /- @proof-region region.target-node.session.184582bfbcc5284f begin -/
  classical
  intro P c n sz m' col W b Lext beta hbeta hcol hdisj
  intro row extra L bL hrow hzero hext hAdm
  intro Irows J0 gamma delta hcolJ hgamma hdelta
  rw [ssnpNorm]
  apply Real.sSup_le
  · intro cc hcc
    obtain ⟨I, hI, J, hJ, rfl⟩ := hcc
    rw [opNormSpectral]
    apply Real.sSup_le
    · intro d hd
      obtain ⟨y, hy, rfl⟩ := hd
      apply Real.sqrt_le_sqrt
      simp only [Matrix.submatrix_apply]
      let yt : Fin n → ℝ := fun j => if h : j ∈ J then y ⟨j, h⟩ else 0
      have key : ∑ i : ↥I, (∑ j : ↥J, L ↑i ↑j * y j) ^ 2
          = ∑ p : Fin P, ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
              (∑ j : Fin n, L (row p i) j * yt j) ^ 2
            + ∑ e ∈ ((Finset.univ : Finset (Fin c)).filter (fun e => extra e ∈ I)),
              (∑ j : Fin n, L (extra e) j * yt j) ^ 2 := by
        have sum_amb : ∀ {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (g : α → ℝ),
            (∑ i : ↥s, g ↑i) = ∑ i ∈ s, g i := by
          intro α _ _ s g
          calc (∑ i : ↥s, g ↑i) = ∑ i ∈ s.attach, g ↑i := by rw [Finset.attach_eq_univ]
            _ = ∑ i ∈ s, g i := Finset.sum_attach s g
        have hyt_eq : ∀ (j : ↥J), yt (↑j) = y j := by
          intro j
          simp only [yt]
          rw [dif_pos j.property]
        have hinner : ∀ r : Fin (P * m' + c), (∑ j : ↥J, L r ↑j * y j) = ∑ j : Fin n, L r j * yt j := by
          intro r
          have hconv2 : (∑ j : Fin n, L r j * yt j) = ∑ j : ↥J, L r ↑j * y j := by
            have hsub : (∑ j : Fin n, L r j * yt j) = ∑ j ∈ J, L r j * yt j := by
              rw [← Finset.sum_subset (Finset.subset_univ J)]
              intro j _ hj
              simp only [yt]
              rw [dif_neg hj]
              ring
            rw [hsub, ← Finset.sum_attach (f := fun j => L r j * yt j), Finset.attach_eq_univ]
            exact Finset.sum_congr rfl (fun j _ => by rw [hyt_eq j])
          exact hconv2.symm
        let G : Fin (P * m' + c) → ℝ := fun r => (∑ j : Fin n, L r j * yt j) ^ 2
        let K : Fin (P * m' + c) → ℝ := fun r => if r ∈ I then G r else 0
        have hIK : (∑ r ∈ I, G r) = ∑ r : Fin (P * m' + c), K r := by
          have h1 : (∑ r ∈ I, G r) = ∑ r ∈ I, K r :=
            Finset.sum_congr rfl (fun r hr => by simp only [K]; rw [if_pos hr])
          rw [h1, Finset.sum_subset (Finset.subset_univ I)]
          intro r _ hr
          simp only [K]
          rw [if_neg hr]
        have hp : ∀ p : Fin P, (∑ i : Fin m', K (row p i))
            = ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)), G (row p i) := by
          intro p
          rw [Finset.sum_filter]
        have he : (∑ e : Fin c, K (extra e))
            = ∑ e ∈ ((Finset.univ : Finset (Fin c)).filter (fun e => extra e ∈ I)), G (extra e) := by
          rw [Finset.sum_filter]
        have hfull : (∑ r : Fin (P * m' + c), K r)
            = ∑ p : Fin P, ∑ i : Fin m', K (row p i) + ∑ e : Fin c, K (extra e) := by
          have hinjRow : ∀ (p : Fin P) (i j : Fin m'), row p i = row p j → i = j := by
            intro p i j h
            have hv := congrArg Fin.val h
            simp only [row] at hv
            exact Fin.ext (Nat.add_left_cancel hv)
          have hinjExtra : ∀ (e e' : Fin c), extra e = extra e' → e = e' := by
            intro e e' h
            have hv := congrArg Fin.val h
            simp only [extra] at hv
            exact Fin.ext (Nat.add_left_cancel hv)
          have hdisj : Disjoint
              ((Finset.univ : Finset (Fin P)).biUnion (fun p => (Finset.univ : Finset (Fin m')).image (row p)))
              ((Finset.univ : Finset (Fin c)).image extra) := by
            rw [Finset.disjoint_left]
            intro a ha ha'
            rw [Finset.mem_biUnion] at ha
            obtain ⟨p, _, ha⟩ := ha
            rw [Finset.mem_image] at ha ha'
            obtain ⟨i, _, hi⟩ := ha
            obtain ⟨e, _, he⟩ := ha'
            have heq : (row p i) = extra e := by rw [hi, he]
            have hv : (p : ℕ) * m' + (i : ℕ) = P * m' + (e : ℕ) := by
              have h := congrArg Fin.val heq
              simpa only [row, extra] using h
            have hlt : (p : ℕ) * m' + (i : ℕ) < P * m' + (e : ℕ) := by
              have hi2 : (i : ℕ) < m' := i.isLt
              have h1 : (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' :=
                Nat.add_lt_add_left hi2 ((p : ℕ) * m')
              have h2 : ((p : ℕ) + 1) * m' = (p : ℕ) * m' + m' := Nat.succ_mul (p : ℕ) m'
              have h4 : ((p : ℕ) + 1) * m' ≤ P * m' :=
                Nat.mul_le_mul_right m' (Nat.succ_le_of_lt p.isLt)
              calc (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' := h1
                _ = ((p : ℕ) + 1) * m' := h2.symm
                _ ≤ P * m' := h4
                _ ≤ P * m' + (e : ℕ) := Nat.le_add_right _ _
            exact absurd hv hlt.ne
          have hunion :
              ((Finset.univ : Finset (Fin P)).biUnion (fun p => (Finset.univ : Finset (Fin m')).image (row p)))
                ∪ ((Finset.univ : Finset (Fin c)).image extra) = (Finset.univ : Finset (Fin (P * m' + c))) := by
            apply Finset.ext
            intro r
            simp only [Finset.mem_union, Finset.mem_univ]
            constructor
            · intro _; trivial
            · intro _
              by_cases hr : (r : ℕ) < P * m'
              · left
                rw [Finset.mem_biUnion]
                have hm'pos : 0 < m' := by
                  rcases Nat.eq_zero_or_pos m' with h | h
                  · exfalso
                    have hP0 : P * m' = 0 := by rw [h, Nat.mul_zero]
                    have hr2 : (r : ℕ) < 0 := lt_of_lt_of_le hr (le_of_eq hP0)
                    omega
                  · exact h
                refine ⟨⟨(r : ℕ) / m', Nat.div_lt_of_lt_mul (lt_of_lt_of_le hr (le_of_eq (Nat.mul_comm P m')))⟩, Finset.mem_univ _, ?_⟩
                rw [Finset.mem_image]
                refine ⟨⟨(r : ℕ) % m', Nat.mod_lt (r : ℕ) hm'pos⟩, Finset.mem_univ _, ?_⟩
                apply Fin.ext
                change (r : ℕ) / m' * m' + (r : ℕ) % m' = (r : ℕ)
                rw [Nat.mul_comm, Nat.add_comm]
                exact Nat.mod_add_div (r : ℕ) m'
              · right
                rw [Finset.mem_image]
                have hle : P * m' ≤ (r : ℕ) := Nat.le_of_not_lt hr
                refine ⟨⟨(r : ℕ) - P * m', ?_⟩, Finset.mem_univ _, ?_⟩
                · have hlt : (r : ℕ) < P * m' + c := r.isLt
                  have hk : (r : ℕ) = ((r : ℕ) - P * m') + P * m' := (Nat.sub_add_cancel hle).symm
                  rw [hk] at hlt
                  rw [Nat.add_comm ((r : ℕ) - P * m') (P * m')] at hlt
                  exact Nat.lt_of_add_lt_add_left hlt
                · apply Fin.ext
                  change P * m' + ((r : ℕ) - P * m') = (r : ℕ)
                  rw [Nat.add_comm]
                  exact Nat.sub_add_cancel hle
          calc (∑ r : Fin (P * m' + c), K r)
              = ∑ r ∈ (Finset.univ : Finset (Fin (P * m' + c))), K r := rfl
            _ = ∑ r ∈ (((Finset.univ : Finset (Fin P)).biUnion (fun p => (Finset.univ : Finset (Fin m')).image (row p)))
                  ∪ ((Finset.univ : Finset (Fin c)).image extra)), K r := by rw [hunion]
            _ = ∑ r ∈ ((Finset.univ : Finset (Fin P)).biUnion (fun p => (Finset.univ : Finset (Fin m')).image (row p))), K r
                  + ∑ r ∈ ((Finset.univ : Finset (Fin c)).image extra), K r := Finset.sum_union hdisj
            _ = (∑ p ∈ (Finset.univ : Finset (Fin P)), ∑ r ∈ (Finset.univ : Finset (Fin m')).image (row p), K r)
                  + ∑ r ∈ ((Finset.univ : Finset (Fin c)).image extra), K r := by
                  rw [Finset.sum_biUnion (fun p _ p' _ hne => by
                    simp only [Function.onFun]
                    rw [Finset.disjoint_left]
                    intro a ha ha'
                    rw [Finset.mem_image] at ha ha'
                    obtain ⟨i, _, hi⟩ := ha
                    obtain ⟨i', _, hi'⟩ := ha'
                    have heq : (row p i) = row p' i' := by rw [hi, hi']
                    have hv : (p : ℕ) * m' + (i : ℕ) = (p' : ℕ) * m' + (i' : ℕ) := by
                      have h := congrArg Fin.val heq
                      simpa only [row] using h
                    have hne' : (p : ℕ) ≠ (p' : ℕ) := fun h => hne (Fin.ext h)
                    rcases lt_or_gt_of_ne hne' with hlt | hgt
                    · have hi2 : (i : ℕ) < m' := i.isLt
                      have h1 : (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' :=
                        Nat.add_lt_add_left hi2 ((p : ℕ) * m')
                      have h2 : ((p : ℕ) + 1) * m' = (p : ℕ) * m' + m' := Nat.succ_mul (p : ℕ) m'
                      have h4 : ((p : ℕ) + 1) * m' ≤ (p' : ℕ) * m' :=
                        Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hlt)
                      have hmono : (p : ℕ) * m' + (i : ℕ) < (p' : ℕ) * m' + (i' : ℕ) := by
                        calc (p : ℕ) * m' + (i : ℕ) < (p : ℕ) * m' + m' := h1
                          _ = ((p : ℕ) + 1) * m' := h2.symm
                          _ ≤ (p' : ℕ) * m' := h4
                          _ ≤ (p' : ℕ) * m' + (i' : ℕ) := Nat.le_add_right _ _
                      exact hmono.ne hv
                    · have hi2 : (i' : ℕ) < m' := i'.isLt
                      have h1 : (p' : ℕ) * m' + (i' : ℕ) < (p' : ℕ) * m' + m' :=
                        Nat.add_lt_add_left hi2 ((p' : ℕ) * m')
                      have h2 : ((p' : ℕ) + 1) * m' = (p' : ℕ) * m' + m' := Nat.succ_mul (p' : ℕ) m'
                      have h4 : ((p' : ℕ) + 1) * m' ≤ (p : ℕ) * m' :=
                        Nat.mul_le_mul_right m' (Nat.succ_le_of_lt hgt)
                      have hmono : (p' : ℕ) * m' + (i' : ℕ) < (p : ℕ) * m' + (i : ℕ) := by
                        calc (p' : ℕ) * m' + (i' : ℕ) < (p' : ℕ) * m' + m' := h1
                          _ = ((p' : ℕ) + 1) * m' := h2.symm
                          _ ≤ (p : ℕ) * m' := h4
                          _ ≤ (p : ℕ) * m' + (i : ℕ) := Nat.le_add_right _ _
                      exact hmono.ne' hv)]
            _ = (∑ p : Fin P, ∑ i : Fin m', K (row p i)) + ∑ e : Fin c, K (extra e) := by
                  rw [Finset.sum_image (fun e _ e' _ h => hinjExtra e e' h)]
                  rw [show (∑ p ∈ (Finset.univ : Finset (Fin P)), ∑ r ∈ (Finset.univ : Finset (Fin m')).image (row p), K r)
                      = ∑ p : Fin P, ∑ i : Fin m', K (row p i) from
                    Finset.sum_congr rfl (fun p _ => by
                      rw [Finset.sum_image (fun i _ j _ h => hinjRow p i j h)])]
        rw [show (∑ i : ↥I, (∑ j : ↥J, L ↑i ↑j * y j) ^ 2) = ∑ r ∈ I, G r from by
          rw [show (∑ i : ↥I, (∑ j : ↥J, L ↑i ↑j * y j) ^ 2) = ∑ i : ↥I, G ↑i from
            Finset.sum_congr rfl (fun i _ => by rw [hinner])]
          exact sum_amb I G]
        rw [hIK, hfull]
        rw [show (∑ p : Fin P, ∑ i : Fin m', K (row p i))
            = ∑ p : Fin P, ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)), G (row p i) from
          Finset.sum_congr rfl (fun p _ => hp p)]
        rw [he]
      rw [key]
      have hcolsum : ∑ p : Fin P,
          ∑ i ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i => col p i ∈ J)),
            yt (col p i) ^ 2 ≤ 1 := by
        have hytJ : ∀ (j : ↥J), yt (↑j) = y j := by
          intro j
          simp only [yt]
          rw [dif_pos j.property]
        have hsumJ : ∑ j : Fin n, yt j ^ 2 = 1 := by
          have e1 : ∑ j : Fin n, yt j ^ 2 = ∑ j ∈ J, yt j ^ 2 := by
            rw [Finset.sum_subset (Finset.subset_univ J)]
            intro x _ hx
            simp only [yt]
            rw [dif_neg hx]
            ring
          have e2 : ∑ j ∈ J, yt j ^ 2 = ∑ j : ↥J, y j ^ 2 := by
            rw [← Finset.sum_attach]
            rw [Finset.attach_eq_univ]
            apply Finset.sum_congr rfl
            intro j _
            rw [hytJ j]
          rw [e1, e2, hy]
        calc ∑ p : Fin P,
              ∑ i ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i => col p i ∈ J)),
                yt (col p i) ^ 2
            ≤ ∑ p : Fin P, ∑ i : Fin (sz p), yt (col p i) ^ 2 := by
              apply Finset.sum_le_sum
              intro p _
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun i _ _ => sq_nonneg _)
          _ = ∑ p : Fin P,
                ∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), yt j ^ 2 := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Finset.sum_image (fun x _ y' _ hxy => hcol p hxy)]
          _ = ∑ j ∈ (Finset.univ : Finset (Fin P)).biUnion
                  (fun p => (Finset.univ : Finset (Fin (sz p))).image (col p)), yt j ^ 2 := by
              rw [Finset.sum_biUnion (fun p _ p' _ hne => by
                simp only [Function.onFun]
                rw [Finset.disjoint_left]
                intro a ha ha'
                simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha ha'
                obtain ⟨i, hi⟩ := ha
                obtain ⟨i', hi'⟩ := ha'
                have h := hdisj p p' hne
                rw [Set.disjoint_left] at h
                exact h ⟨i, Finset.mem_univ i, hi⟩ ⟨i', Finset.mem_univ i', hi'⟩)]
          _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)), yt j ^ 2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · exact Finset.subset_univ _
              · intro j _ _
                exact sq_nonneg _
          _ = 1 := hsumJ
      have hopnorm_extract : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (R : ℝ),
          opNormSpectral A ≤ R → ∀ (x : κ → ℝ), (∑ j, x j ^ 2) = 1 →
          ∑ i, (∑ j, A i j * x j) ^ 2 ≤ R ^ 2 := by
        intro ι κ _ _ A R hR x hx
        have hbdd : BddAbove {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
            c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} := by
          refine ⟨Real.sqrt (∑ i, ∑ j, A i j ^ 2), ?_⟩
          rintro c ⟨x', hx', rfl⟩
          apply Real.sqrt_le_sqrt
          calc ∑ i, (∑ j, A i j * x' j) ^ 2
              ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x' j ^ 2) := by
                apply Finset.sum_le_sum
                intro i _
                exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x' j)
            _ = ∑ i, ∑ j, A i j ^ 2 := by simp only [hx', mul_one]
        have hmem : Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ∈
            {c : ℝ | ∃ x : κ → ℝ, (∑ j, x j ^ 2) = 1 ∧
              c = Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2)} :=
          ⟨x, hx, rfl⟩
        have hle1 : Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ opNormSpectral A :=
          le_csSup hbdd hmem
        have hle : Real.sqrt (∑ i, (∑ j, A i j * x j) ^ 2) ≤ R := le_trans hle1 hR
        have hSnn : (0 : ℝ) ≤ ∑ i, (∑ j, A i j * x j) ^ 2 :=
          Finset.sum_nonneg (fun i _ => sq_nonneg _)
        nlinarith [mul_self_le_mul_self (Real.sqrt_nonneg _) hle, Real.sq_sqrt hSnn]
      have hopnorm_extract2 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) (R : ℝ),
          opNormSpectral A ≤ R → ∀ (x : κ → ℝ),
          ∑ i, (∑ j, A i j * x j) ^ 2 ≤ R ^ 2 * ∑ j, x j ^ 2 := by
        intro ι κ _ _ A R hR x
        by_cases hx0 : ∑ j, x j ^ 2 = 0
        · have hcs : ∑ i, (∑ j, A i j * x j) ^ 2 ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) := by
            apply Finset.sum_le_sum
            intro i _
            exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) (fun j => x j)
          have hz : ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) = 0 := by
            apply Finset.sum_eq_zero
            intro i _
            rw [hx0, mul_zero]
          have hgoal0 : R ^ 2 * ∑ j, x j ^ 2 = 0 := by rw [hx0, mul_zero]
          rw [hgoal0]
          rw [hz] at hcs
          exact hcs
        · have hxpos : 0 < ∑ j, x j ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg (fun j _ => sq_nonneg (x j))) (Ne.symm hx0)
          set s : ℝ := Real.sqrt (∑ j, x j ^ 2) with hs
          have hspos : 0 < s := by rw [hs]; exact Real.sqrt_pos_of_pos hxpos
          have hne : s ≠ 0 := ne_of_gt hspos
          have hs2 : s ^ 2 = ∑ j, x j ^ 2 := by rw [hs, Real.sq_sqrt (le_of_lt hxpos)]
          set xhat : κ → ℝ := fun j => x j / s with hxhat
          have hxhat_unit : ∑ j, xhat j ^ 2 = 1 := by
            have h1 : ∑ j, xhat j ^ 2 = ∑ j, x j ^ 2 / s ^ 2 := by
              apply Finset.sum_congr rfl
              intro j _
              rw [hxhat, div_pow]
            rw [h1, ← Finset.sum_div, ← hs2, div_self (pow_ne_zero 2 hne)]
          have hxs : ∀ j, x j = s * xhat j := by
            intro j
            rw [hxhat]
            field_simp
          have hunit := hopnorm_extract A R hR xhat hxhat_unit
          have hscale : ∑ i, (∑ j, A i j * x j) ^ 2 =
              s ^ 2 * ∑ i, (∑ j, A i j * xhat j) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            have hinner : (∑ j, A i j * x j) = s * ∑ j, A i j * xhat j := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              rw [hxs j]
              ring
            rw [hinner, mul_pow]
          rw [hscale, hs2]
          have hnn : (0 : ℝ) ≤ ∑ j, x j ^ 2 := le_of_lt hxpos
          have hml := mul_le_mul_of_nonneg_left hunit hnn
          nlinarith [hml]


      have hblock : ∑ p : Fin P,
            ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
              (∑ j : Fin n, L (row p i) j * yt j) ^ 2
          ≤ beta ^ 2 * gamma ^ 2 *
            (∑ p : Fin P,
              ∑ i ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i => col p i ∈ J)),
                yt (col p i) ^ 2) := by
        have hroweval : ∀ (p : Fin P) (i : Fin m'), (∑ j : Fin n, L (row p i) j * yt j)
            = beta * ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i') := by
          intro p i
          have h1 : (∑ j : Fin n, L (row p i) j * yt j)
              = ∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), L (row p i) j * yt j := by
            rw [Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin (sz p))).image (col p)))]
            intro j _ hj
            have hz : L (row p i) j = 0 :=
              hzero p i j (fun i' hc => hj (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', hc⟩))
            rw [hz, zero_mul]
          have h2 : (∑ j ∈ ((Finset.univ : Finset (Fin (sz p))).image (col p)), L (row p i) j * yt j)
              = ∑ i' : Fin (sz p), L (row p i) (col p i') * yt (col p i') := by
            rw [Finset.sum_image (fun x _ y' _ hxy => hcol p hxy)]
          have h3a : (∑ i' : Fin (sz p), L (row p i) (col p i') * yt (col p i'))
              = ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), L (row p i) (col p i') * yt (col p i') := by
            rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)))]
            intro i' _ hi'
            have hnc : col p i' ∉ J := fun hc => hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ i', hc⟩)
            simp only [yt]
            rw [dif_neg hnc, mul_zero]
          have h3b : (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), L (row p i) (col p i') * yt (col p i'))
              = ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), (beta * W p i i') * yt (col p i') := by
            apply Finset.sum_congr rfl
            intro i' _
            rw [hrow p i i']
          have h4 : (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), (beta * W p i i') * yt (col p i'))
              = beta * ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i') := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i' _
            rw [mul_assoc]
          rw [h1, h2, h3a, h3b, h4]
        have hb1 : (∑ p : Fin P, ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
              (∑ j : Fin n, L (row p i) j * yt j) ^ 2)
            = beta ^ 2 * ∑ p : Fin P,
              ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [hroweval p i, mul_pow]
        rw [hb1]
        have hper : ∑ p : Fin P, ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
              (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2
            ≤ gamma ^ 2 * ∑ p : Fin P,
              ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2 := by
          have sum_amb : ∀ {α : Type} [Fintype α] [DecidableEq α] (s : Finset α) (g : α → ℝ),
              (∑ i : ↥s, g ↑i) = ∑ i ∈ s, g i := by
            intro α _ _ s g
            calc (∑ i : ↥s, g ↑i) = ∑ i ∈ s.attach, g ↑i := by rw [Finset.attach_eq_univ]
              _ = ∑ i ∈ s, g i := Finset.sum_attach s g
          have hperp : ∀ p : Fin P,
              ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2
              ≤ gamma ^ 2 * ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2 := by
            intro p
            let A : Matrix ↥((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I))
                ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)) ℝ :=
              (W p).submatrix (fun i => (i : Fin m')) (fun i' => (i' : Fin (sz p)))
            let v : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)) → ℝ :=
              fun i' => yt (col p (i' : Fin (sz p)))
            have hA : opNormSpectral A ≤ gamma := by
              have hbdd : BddAbove {c : ℝ | ∃ I' ∈ admissibleIdx (W p) (b p), ∃ J' ∈ J0 p,
                  c = opNormSpectral ((W p).submatrix (fun i : ↥I' => (i : Fin m')) (fun j : ↥J' => (j : Fin (sz p))))} := by
                obtain ⟨a, ha⟩ := Finset.bddAbove (((admissibleIdx (W p) (b p)).product (J0 p)).image
                  (fun IJ : Finset (Fin m') × Finset (Fin (sz p)) =>
                    opNormSpectral ((W p).submatrix (fun i : ↥(IJ.1) => (i : Fin m')) (fun j : ↥(IJ.2) => (j : Fin (sz p))))))
                refine ⟨a, ?_⟩
                rintro c ⟨I', hI', J', hJ', rfl⟩
                exact ha (Finset.mem_image.mpr ⟨(I', J'), Finset.mem_product.mpr ⟨hI', hJ'⟩, rfl⟩)
              have hmem : opNormSpectral A ∈ {c : ℝ | ∃ I' ∈ admissibleIdx (W p) (b p), ∃ J' ∈ J0 p,
                  c = opNormSpectral ((W p).submatrix (fun i : ↥I' => (i : Fin m')) (fun j : ↥J' => (j : Fin (sz p))))} :=
                ⟨_, hAdm I hI p, _, hcolJ J hJ p, rfl⟩
              exact le_trans (le_csSup hbdd hmem) (hgamma p)
            have hout := hopnorm_extract2 A gamma hA v
            have eR : (∑ i' : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), v i' ^ 2)
                = ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2 :=
              sum_amb _ (fun i' => yt (col p i') ^ 2)
            have eL : (∑ i : ↥((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                  (∑ i' : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), A i i' * v i') ^ 2)
                = ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                  (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2 := by
              have step1 : (∑ i : ↥((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                    (∑ i' : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), A i i' * v i') ^ 2)
                  = ∑ i : ↥((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                    (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p (i : Fin m') i' * yt (col p i')) ^ 2 := by
                apply Finset.sum_congr rfl
                intro i _
                congr 1
                rw [show (∑ i' : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), A i i' * v i')
                    = ∑ i' : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p (i : Fin m') (i' : Fin (sz p)) * yt (col p (i' : Fin (sz p))) from by
                  apply Finset.sum_congr rfl
                  intro i' _
                  simp only [A, Matrix.submatrix_apply, v]]
                rw [sum_amb _ (fun i' => W p (i : Fin m') i' * yt (col p i'))]
              rw [step1, sum_amb _ (fun i => (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2)]
            calc ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                  (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2
                = ∑ i : ↥((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                  (∑ i' : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), A i i' * v i') ^ 2 := eL.symm
              _ ≤ gamma ^ 2 * ∑ i' : ↥((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), v i' ^ 2 := hout
              _ = gamma ^ 2 * ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2 := by rw [eR]
          calc ∑ p : Fin P, ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
                (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2
              ≤ ∑ p : Fin P, gamma ^ 2 * ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2 :=
                Finset.sum_le_sum (fun p _ => hperp p)
            _ = gamma ^ 2 * ∑ p : Fin P, ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2 := by rw [Finset.mul_sum]
        calc beta ^ 2 * (∑ p : Fin P, ∑ i ∈ ((Finset.univ : Finset (Fin m')).filter (fun i => row p i ∈ I)),
              (∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), W p i i' * yt (col p i')) ^ 2)
            ≤ beta ^ 2 * (gamma ^ 2 * (∑ p : Fin P,
              ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2)) :=
              mul_le_mul_of_nonneg_left hper (by positivity)
          _ = beta ^ 2 * gamma ^ 2 * (∑ p : Fin P,
              ∑ i' ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i' => col p i' ∈ J)), yt (col p i') ^ 2) := by ring
      have hextra : ∑ e ∈ ((Finset.univ : Finset (Fin c)).filter (fun e => extra e ∈ I)),
              (∑ j : Fin n, L (extra e) j * yt j) ^ 2 ≤ delta ^ 2 := by
        have hytJ2 : ∀ (j : ↥J), yt (↑j) = y j := by
          intro j
          simp only [yt]
          rw [dif_pos j.property]
        have hconv : ∀ e : Fin c, (∑ j : Fin n, L (extra e) j * yt j)
            = ∑ j : ↥J, Lext e ↑j * y j := by
          intro e
          have h1 : (∑ j : Fin n, L (extra e) j * yt j)
              = ∑ j : Fin n, Lext e j * yt j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [hext e j]
          rw [h1]
          have hsub : (∑ j : Fin n, Lext e j * yt j) = ∑ j ∈ J, Lext e j * yt j := by
            rw [← Finset.sum_subset (Finset.subset_univ J)]
            intro j _ hj
            simp only [yt]
            rw [dif_neg hj]
            ring
          rw [hsub]
          rw [← Finset.sum_attach (f := fun j => Lext e j * yt j)]
          rw [Finset.attach_eq_univ]
          apply Finset.sum_congr rfl
          intro j _
          rw [hytJ2 j]
        have heq : ∑ e ∈ ((Finset.univ : Finset (Fin c)).filter (fun e => extra e ∈ I)),
              (∑ j : Fin n, L (extra e) j * yt j) ^ 2
            = ∑ e ∈ ((Finset.univ : Finset (Fin c)).filter (fun e => extra e ∈ I)),
              (∑ j : ↥J, Lext e ↑j * y j) ^ 2 := by
          apply Finset.sum_congr rfl
          intro e _
          rw [hconv e]
        rw [heq]
        have hle1 : ∑ e ∈ ((Finset.univ : Finset (Fin c)).filter (fun e => extra e ∈ I)),
              (∑ j : ↥J, Lext e ↑j * y j) ^ 2
            ≤ ∑ e : Fin c, (∑ j : ↥J, Lext e ↑j * y j) ^ 2 := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro e _ _
          exact sq_nonneg _
        have hfin : ∑ e : Fin c, (∑ j : ↥J, Lext e ↑j * y j) ^ 2 ≤ delta ^ 2 := by
          have h := hopnorm_extract
            (Lext.submatrix (fun e : Fin c => e) (fun j : ↥J => (j : Fin n))) delta (hdelta J hJ) y hy
          simpa only [Matrix.submatrix_apply] using h
        linarith [hle1, hfin]
      have hbge : (0 : ℝ) ≤ beta ^ 2 * gamma ^ 2 := by positivity
      have hC : beta ^ 2 * gamma ^ 2 *
            (∑ p : Fin P,
              ∑ i ∈ ((Finset.univ : Finset (Fin (sz p))).filter (fun i => col p i ∈ J)),
                yt (col p i) ^ 2) ≤ (beta * gamma) ^ 2 := by
        rw [show (beta * gamma) ^ 2 = beta ^ 2 * gamma ^ 2 * 1 by ring]
        exact mul_le_mul_of_nonneg_left hcolsum hbge
      nlinarith [hblock, hC, hextra, hcolsum]
    · exact Real.sqrt_nonneg _
  · exact Real.sqrt_nonneg _
  /- @proof-region region.target-node.session.184582bfbcc5284f end -/

end Statlib.Imported

