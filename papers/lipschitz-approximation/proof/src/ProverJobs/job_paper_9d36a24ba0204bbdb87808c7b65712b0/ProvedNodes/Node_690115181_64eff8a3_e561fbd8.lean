import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1336765289_e1aef849_eba13033
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1739440943_ea5a7ce2_7f664d36
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2635067395_5a728194_63f287b1
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3001112230_bb0eece8_e2a33d3f
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_3424251116_2821a4bd_55a220e7
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_753092841_87e305e5_cb6bd197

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
theorem statopia_math_node_690115181_64eff8a3 : ∀ (nu m1 mpre P c : ℕ) (hnu : nu = 2) (hm1 : 1 ≤ m1) (hmpre : 1 ≤ mpre)
    (hcle : c ≤ 1) (hP : 1 ≤ P)
    (Wpre : Matrix (Fin 1) (Fin mpre) ℝ) (bpre : Fin 1 → ℝ)
    (W1 : Matrix (Fin m1) (Fin nu) ℝ) (b1 : Fin m1 → ℝ),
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
    let rowFn : (p : Fin Pp) → Fin m1 → Fin (Pp * m1 + cp) :=
      fun p i =>
        ⟨(p : ℕ) * m1 + (i : ℕ), by
          calc (p : ℕ) * m1 + (i : ℕ) < (p : ℕ) * m1 + m1 :=
                Nat.add_lt_add_left i.isLt _
            _ = ((p : ℕ) + 1) * m1 := (Nat.succ_mul (p : ℕ) m1).symm
            _ ≤ Pp * m1 := Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt p.isLt)
            _ ≤ Pp * m1 + cp := Nat.le_add_right _ cp⟩
    ∃ L0 : Matrix (Fin (Pp * m1 + cp)) (Fin (P * mpre + c)) ℝ,
      ∃ bL0 : Fin (Pp * m1 + cp) → ℝ,
        (∀ (x : Fin (P * mpre + c) → ℝ) (p : Fin Pp) (i : Fin m1),
            (∑ j : Fin (P * mpre + c), L0 (rowFn p i) j * x j) + bL0 (rowFn p i)
              = (∑ s : Fin nu,
                    W1 i s *
                      v x ⟨2 * (p : ℕ) + (s : ℕ), by
                        have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
                        have hs2 : (s : ℕ) < 2 := by omega
                        have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp :=
                          Nat.mul_le_mul_left 2 hp1
                        have h4 : 2 * Pp ≤ P + c := by
                          calc 2 * Pp = Pp * 2 := Nat.mul_comm 2 Pp
                            _ ≤ P + c := Nat.div_mul_le_self (P + c) 2
                        omega⟩) + b1 i) ∧
          (∀ (x : Fin (P * mpre + c) → ℝ) (hcs : cp = 1),
            (∑ j : Fin (P * mpre + c),
                L0 ⟨Pp * m1, by
                  have hpos : 0 < cp := by omega
                  exact Nat.lt_add_of_pos_right hpos⟩ j * x j) +
              bL0 ⟨Pp * m1, by
                  have hpos : 0 < cp := by omega
                  exact Nat.lt_add_of_pos_right hpos⟩
              = v x ⟨P + c - 1, by omega⟩) ∧
          (∀ I ∈ admissibleIdx L0 bL0, ∀ p : Fin Pp,
            ((Finset.univ : Finset (Fin m1)).filter (fun i : Fin m1 => rowFn p i ∈ I))
              ∈ admissibleIdx W1 b1) ∧
          (∀ I0 : Finset (Finset (Fin (P * mpre + c))),
            ssnpNorm (admissibleIdx L0 bL0) I0 L0
              ≤ max 1 (opNormSpectral Wpre) *
                  max 1 (ssnpNorm (admissibleIdx W1 b1)
                    {(Finset.univ : Finset (Fin nu))} W1)) := by
  /- @proof-region region.target-node.session.5bb03e57e0dd7f68 begin -/
  classical
  intro nu m1 mpre P c hnu hm1 hmpre hcle hP Wpre bpre W1 b1
  intro Pp cp v rowFn
  subst hnu
  have hPp : Pp = (P + c) / 2 := rfl
  have hcp : cp = (P + c) % 2 := rfl
  have hdec : 2 * Pp + cp = P + c := by
    have h := Nat.div_add_mod (P + c) 2
    rw [← hPp, ← hcp] at h
    omega
  have hmod2 : P % 2 < 2 := Nat.mod_lt P (by norm_num)
  have hmod : P % 2 = 0 ∨ P % 2 = 1 := by omega
  rcases hmod with hPev | hPod
  · have hcpc : cp = c := by rw [hcp]; omega
    have hPp2 : 2 * Pp = P := by omega
    let K : Fin (2 * mpre) → Fin 2 × Fin mpre := fun j => (finProdFinEquiv (m := 2) (n := mpre)).symm j
    let sz : Fin Pp → ℕ := fun _ => 2 * mpre
    let col : (p : Fin Pp) → Fin (sz p) → Fin (P * mpre + c) :=
      fun p j =>
        ⟨(2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + ((K j).2 : ℕ), by
          have hk : ((K j).1 : ℕ) < 2 := (K j).1.isLt
          have hip : ((K j).2 : ℕ) < mpre := (K j).2.isLt
          have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
          have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
          have h5 : 2 * (p : ℕ) + ((K j).1 : ℕ) + 1 ≤ P := by omega
          calc (2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + ((K j).2 : ℕ)
              < (2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
            _ = (2 * (p : ℕ) + ((K j).1 : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
            _ ≤ P * mpre := Nat.mul_le_mul_right mpre h5
            _ ≤ P * mpre + c := Nat.le_add_right _ c⟩
    let R : Matrix (Fin 2) (Fin (2 * mpre)) ℝ :=
      fun k j => if (K j).1 = k then Wpre 0 (K j).2 else 0
    let Wb : (p : Fin Pp) → Matrix (Fin m1) (Fin (sz p)) ℝ :=
      fun _p i j => ∑ k : Fin 2, W1 i k * R k j
    let bb : (p : Fin Pp) → Fin m1 → ℝ :=
      fun _p i => (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
    let Lext : Matrix (Fin cp) (Fin (P * mpre + c)) ℝ :=
      fun _e j => if (j : ℕ) = P * mpre then 1 else 0
    let bext : Fin cp → ℝ := fun _ => 0
    have hmono : ∀ (u u' cc cc' : ℕ), cc < mpre → cc' < mpre → u < u' →
        u * mpre + cc < u' * mpre + cc' := by
      intro u u' cc cc' hc hc' hlt
      calc u * mpre + cc < u * mpre + mpre := Nat.add_lt_add_left hc _
        _ = (u + 1) * mpre := (Nat.succ_mul _ mpre).symm
        _ ≤ u' * mpre := Nat.mul_le_mul_right mpre hlt
        _ ≤ u' * mpre + cc' := Nat.le_add_right _ _
    have hcol : ∀ p : Fin Pp, Function.Injective (col p) := by
      intro p j j' hjj
      have hv : (2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + ((K j).2 : ℕ)
          = (2 * (p : ℕ) + ((K j').1 : ℕ)) * mpre + ((K j').2 : ℕ) := by
        have h := congrArg (fun t : Fin (P * mpre + c) => (t : ℕ)) hjj
        exact h
      have hx : ((K j).1 : ℕ) = ((K j').1 : ℕ) := by
        rcases Nat.lt_trichotomy ((K j).1 : ℕ) ((K j').1 : ℕ) with h | h | h
        · exact absurd (hmono (2 * (p : ℕ) + ((K j).1 : ℕ))
            (2 * (p : ℕ) + ((K j').1 : ℕ)) ((K j).2 : ℕ) ((K j').2 : ℕ)
            (K j).2.isLt (K j').2.isLt (by omega)) (by omega)
        · exact h
        · exact absurd (hmono (2 * (p : ℕ) + ((K j').1 : ℕ))
            (2 * (p : ℕ) + ((K j).1 : ℕ)) ((K j').2 : ℕ) ((K j).2 : ℕ)
            (K j').2.isLt (K j).2.isLt (by omega)) (by omega)
      have hy : ((K j).2 : ℕ) = ((K j').2 : ℕ) := by
        rw [hx] at hv
        exact Nat.add_left_cancel hv
      have hKeq : K j = K j' := Prod.ext (Fin.ext hx) (Fin.ext hy)
      exact (finProdFinEquiv (m := 2) (n := mpre)).symm.injective hKeq
    have hdisj : ∀ p p' : Fin Pp, p ≠ p' →
        Disjoint (col p '' (Finset.univ : Finset (Fin (sz p))))
          (col p' '' (Finset.univ : Finset (Fin (sz p')))) := by
      intro p p' hne
      refine Set.disjoint_left.mpr ?_
      intro a ha ha'
      have ha2 : ∃ i : Fin (sz p), col p i = a := by simpa using ha
      obtain ⟨i, hi⟩ := ha2
      have ha3 : ∃ i' : Fin (sz p'), col p' i' = a := by simpa using ha'
      obtain ⟨i', hi'⟩ := ha3
      have hv : (2 * (p : ℕ) + ((K i).1 : ℕ)) * mpre + ((K i).2 : ℕ)
          = (2 * (p' : ℕ) + ((K i').1 : ℕ)) * mpre + ((K i').2 : ℕ) := by
        have h := congrArg (fun t : Fin (P * mpre + c) => (t : ℕ)) (hi.trans hi'.symm)
        exact h
      have hp : p = p' := by
        rcases Nat.lt_trichotomy (p : ℕ) (p' : ℕ) with h | h | h
        · exact absurd (hmono (2 * (p : ℕ) + ((K i).1 : ℕ))
            (2 * (p' : ℕ) + ((K i').1 : ℕ)) ((K i).2 : ℕ) ((K i').2 : ℕ)
            (K i).2.isLt (K i').2.isLt (by omega)) (by omega)
        · exact Fin.ext h
        · exact absurd (hmono (2 * (p' : ℕ) + ((K i').1 : ℕ))
            (2 * (p : ℕ) + ((K i).1 : ℕ)) ((K i').2 : ℕ) ((K i).2 : ℕ)
            (K i').2.isLt (K i).2.isLt (by omega)) (by omega)
      exact hne hp
    have hoff : ∀ (e : Fin cp) (p : Fin Pp) (i' : Fin (sz p)), Lext e (col p i') = 0 := by
      intro e p i'
      have hk : ((K i').1 : ℕ) < 2 := (K i').1.isLt
      have hip : ((K i').2 : ℕ) < mpre := (K i').2.isLt
      have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
      have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
      have h5 : 2 * (p : ℕ) + ((K i').1 : ℕ) + 1 ≤ P := by omega
      have hlt : ((col p i' : Fin (P * mpre + c)) : ℕ) < P * mpre := by
        calc ((col p i' : Fin (P * mpre + c)) : ℕ)
            = (2 * (p : ℕ) + ((K i').1 : ℕ)) * mpre + ((K i').2 : ℕ) := rfl
          _ < (2 * (p : ℕ) + ((K i').1 : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
          _ = (2 * (p : ℕ) + ((K i').1 : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
          _ ≤ P * mpre := Nat.mul_le_mul_right mpre h5
      have hne : ((col p i' : Fin (P * mpre + c)) : ℕ) ≠ P * mpre := by omega
      show (if ((col p i' : Fin (P * mpre + c)) : ℕ) = P * mpre then (1 : ℝ) else 0) = 0
      rw [if_neg hne]
    obtain ⟨L, bL, hL1, hL2, hL3, hL4⟩ :=
      statopia_math_node_1336765289_e1aef849 Pp cp (P * mpre + c) sz m1 col Wb bb Lext bext 1
        (by norm_num) (by omega) hcol hdisj hoff
    have hcple : cp ≤ 1 := by
      have h2 : cp < 2 := by rw [hcp]; exact Nat.mod_lt _ (by norm_num)
      omega
    refine ⟨L, bL, ?_, ?_, ?_, ?_⟩
    · intro x p i
      have hLa : (∑ j : Fin (P * mpre + c), L (rowFn p i) j * x j) + bL (rowFn p i)
          = (∑ i' : Fin (sz p), Wb p i i' * x (col p i')) + bb p i := by
        have h := hL1 x p i
        rw [one_mul] at h
        exact h
      rw [hLa]
      have hK : ∀ q : Fin 2 × Fin mpre, K (finProdFinEquiv (m := 2) (n := mpre) q) = q := by
        intro q
        show (finProdFinEquiv (m := 2) (n := mpre)).symm (finProdFinEquiv q) = q
        exact Equiv.symm_apply_apply _ _
      have hinner : ∀ (k : Fin 2) (ip : Fin mpre),
          (∑ k' : Fin 2, W1 i k' * R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))
            = W1 i k * Wpre 0 ip := by
        intro k ip
        have hRk : ∀ k' : Fin 2,
            R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip))
              = (if k = k' then Wpre 0 ip else 0) := by
          intro k'
          show (if (K (finProdFinEquiv (m := 2) (n := mpre) (k, ip))).1 = k' then
              Wpre 0 ((K (finProdFinEquiv (m := 2) (n := mpre) (k, ip))).2) else 0)
            = (if k = k' then Wpre 0 ip else 0)
          rw [hK (k, ip)]
        calc (∑ k' : Fin 2, W1 i k' * R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))
            = ∑ k' : Fin 2, (if k = k' then (1 : ℝ) else 0) * (W1 i k' * Wpre 0 ip) := by
              refine Finset.sum_congr rfl ?_
              intro k' _
              rw [hRk k']
              by_cases hkk : k = k'
              · rw [if_pos hkk, if_pos hkk, one_mul]
              · rw [if_neg hkk, if_neg hkk, zero_mul, mul_zero]
          _ = W1 i k * Wpre 0 ip := by
              rw [Finset.sum_boole_mul]
              simp
      have hcol_eq : ∀ (s : Fin 2) (ip : Fin mpre),
          (⟨(2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ), by
              have hip : (ip : ℕ) < mpre := ip.isLt
              have hs2 : (s : ℕ) < 2 := s.isLt
              have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
              have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
              have h5 : 2 * (p : ℕ) + (s : ℕ) + 1 ≤ P := by omega
              calc (2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ)
                  < (2 * (p : ℕ) + (s : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
                _ = (2 * (p : ℕ) + (s : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
                _ ≤ P * mpre := Nat.mul_le_mul_right mpre h5
                _ ≤ P * mpre + c := Nat.le_add_right _ c⟩ : Fin (P * mpre + c))
            = col p (finProdFinEquiv (m := 2) (n := mpre) (s, ip)) := by
        intro s ip
        apply Fin.ext
        show (2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ)
          = (2 * (p : ℕ) + ((K (finProdFinEquiv (m := 2) (n := mpre) (s, ip))).1 : ℕ)) * mpre
            + ((K (finProdFinEquiv (m := 2) (n := mpre) (s, ip))).2 : ℕ)
        rw [hK (s, ip)]
      have hv : ∀ s : Fin 2, W1 i s * v x ⟨2 * (p : ℕ) + (s : ℕ), by
            have hs2 : (s : ℕ) < 2 := s.isLt
            have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
            have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
            have h4 : 2 * Pp ≤ P + c := by omega
            omega⟩
          = W1 i s * (∑ ip : Fin mpre,
              Wpre 0 ip * x (col p (finProdFinEquiv (m := 2) (n := mpre) (s, ip))))
            + W1 i s * bpre 0 := by
        intro s
        have hv1 : v x ⟨2 * (p : ℕ) + (s : ℕ), by
              have hs2 : (s : ℕ) < 2 := s.isLt
              have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
              have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
              have h4 : 2 * Pp ≤ P + c := by omega
              omega⟩
            = (∑ ip : Fin mpre, Wpre 0 ip * x ⟨(2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ), by
                have hip : (ip : ℕ) < mpre := ip.isLt
                have h5 : 2 * (p : ℕ) + (s : ℕ) + 1 ≤ P := by omega
                calc (2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ)
                    < (2 * (p : ℕ) + (s : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
                  _ = (2 * (p : ℕ) + (s : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
                  _ ≤ P * mpre := Nat.mul_le_mul_right mpre h5
                  _ ≤ P * mpre + c := Nat.le_add_right _ c⟩) + bpre 0 := by
          dsimp only [v]
          split_ifs with hq
          · rfl
          · omega
        rw [hv1, mul_add]
        refine congrArg (fun t => t + W1 i s * bpre 0) ?_
        refine congrArg (fun t => W1 i s * t) ?_
        exact Finset.sum_congr rfl (fun ip _ =>
          congrArg (fun (t : Fin (P * mpre + c)) => Wpre 0 ip * x t) (hcol_eq s ip))
      have hre : (∑ i' : Fin (2 * mpre), (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))
          = ∑ q : Fin 2 × Fin mpre,
              (∑ k : Fin 2, W1 i k * R k (finProdFinEquiv (m := 2) (n := mpre) q))
                * x (col p (finProdFinEquiv (m := 2) (n := mpre) q)) := by
        exact (Equiv.sum_comp (finProdFinEquiv (m := 2) (n := mpre))
          (fun i' => (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))).symm
      have hsplit : (∑ q : Fin 2 × Fin mpre,
              (∑ k : Fin 2, W1 i k * R k (finProdFinEquiv (m := 2) (n := mpre) q))
                * x (col p (finProdFinEquiv (m := 2) (n := mpre) q)))
          = ∑ k : Fin 2, ∑ ip : Fin mpre,
              (∑ k' : Fin 2, W1 i k' * R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))
                * x (col p (finProdFinEquiv (m := 2) (n := mpre) (k, ip))) := by
        rw [Fintype.sum_prod_type]
      have hLHS1 : (∑ i' : Fin (2 * mpre), (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))
          = ∑ k : Fin 2, W1 i k * (∑ ip : Fin mpre,
              Wpre 0 ip * x (col p (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))) := by
        rw [hre, hsplit]
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro ip _
        rw [hinner k ip]
        ring
      have hbias : (∑ k : Fin 2, W1 i k) * bpre 0 = ∑ k : Fin 2, W1 i k * bpre 0 := by
        rw [Finset.sum_mul]
      have hRw : (∑ s : Fin 2, W1 i s * v x ⟨2 * (p : ℕ) + (s : ℕ), by
            have hs2 : (s : ℕ) < 2 := s.isLt
            have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
            have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
            have h4 : 2 * Pp ≤ P + c := by omega
            omega⟩)
          = (∑ s : Fin 2, W1 i s * (∑ ip : Fin mpre,
                Wpre 0 ip * x (col p (finProdFinEquiv (m := 2) (n := mpre) (s, ip)))))
            + ∑ s : Fin 2, W1 i s * bpre 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun s _ => hv s)
      show (∑ i' : Fin (2 * mpre), (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))
          + ((∑ k : Fin 2, W1 i k) * bpre 0 + b1 i)
          = (∑ s : Fin 2, W1 i s * v x ⟨2 * (p : ℕ) + (s : ℕ), by
            have hs2 : (s : ℕ) < 2 := s.isLt
            have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
            have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
            have h4 : 2 * Pp ≤ P + c := by omega
            omega⟩) + b1 i
      rw [hLHS1, hbias, hRw]
      ring
    · intro x hcs
      have hc1 : c = 1 := by omega
      have hcpos : 0 < cp := by omega
      have hnv : ¬ ((⟨P + c - 1, by omega⟩ : Fin (P + c)) : ℕ) < P := by
        show ¬ (P + c - 1 < P)
        omega
      have hR : v x ⟨P + c - 1, by omega⟩ = x ⟨P * mpre, by omega⟩ := by
        dsimp only [v]
        split_ifs with hq
        · exact absurd hq hnv
        · rfl
      have hi0 : P * mpre < P * mpre + c := by omega
      have hsingle : (∑ j : Fin (P * mpre + c), Lext ⟨0, hcpos⟩ j * x j) + bext ⟨0, hcpos⟩
          = x ⟨P * mpre, by omega⟩ := by
        have hbe : bext ⟨0, hcpos⟩ = 0 := rfl
        rw [hbe, add_zero]
        have hpt : ∀ j : Fin (P * mpre + c),
            Lext ⟨0, hcpos⟩ j
              = (if (⟨P * mpre, hi0⟩ : Fin (P * mpre + c)) = j then (1 : ℝ) else 0) := by
          intro j
          show (if (j : ℕ) = P * mpre then (1 : ℝ) else 0)
            = (if (⟨P * mpre, hi0⟩ : Fin (P * mpre + c)) = j then (1 : ℝ) else 0)
          by_cases h : ((j : ℕ) = P * mpre)
          · have hj : (⟨P * mpre, hi0⟩ : Fin (P * mpre + c)) = j := by
              apply Fin.ext
              show P * mpre = (j : ℕ)
              omega
            rw [if_pos h, if_pos hj]
          · have hj : ¬ ((⟨P * mpre, hi0⟩ : Fin (P * mpre + c)) = j) := by
              intro hh
              have hv : P * mpre = (j : ℕ) :=
                congrArg (fun t : Fin (P * mpre + c) => (t : ℕ)) hh
              exact h (by omega)
            rw [if_neg h, if_neg hj]
        rw [Finset.sum_congr rfl (fun j _ => by rw [hpt j])]
        rw [Finset.sum_boole_mul]
        simp
      have h2' : (∑ j : Fin (P * mpre + c), L ⟨Pp * m1, by omega⟩ j * x j)
            + bL ⟨Pp * m1, by omega⟩
          = (∑ j : Fin (P * mpre + c), Lext ⟨0, hcpos⟩ j * x j) + bext ⟨0, hcpos⟩ := by
        simpa using hL2 x ⟨0, hcpos⟩
      exact h2'.trans (hsingle.trans hR.symm)
    · intro I hI p
      have hIp := hL3 I hI p
      unfold admissibleIdx at hIp ⊢
      rw [Finset.mem_filter] at hIp ⊢
      obtain ⟨-, hprop⟩ := hIp
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      intro i hi j hj hij hcon
      have hW : W1 i = -W1 j := by
        have h := congrArg Prod.fst hcon
        simpa using h
      have hb : b1 i = -b1 j := by
        have h := congrArg Prod.snd hcon
        simpa using h
      have h1k : ∀ k : Fin 2, W1 i k = -(W1 j k) := fun k => by
        have h := congrFun hW k
        simpa using h
      have hWi : Wb p i = -Wb p j := by
        funext t
        show (∑ k : Fin 2, W1 i k * R k t) = -(∑ k : Fin 2, W1 j k * R k t)
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun k _ => by rw [h1k k, neg_mul])
      have hS : (∑ k : Fin 2, W1 i k) = -(∑ k : Fin 2, W1 j k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun k _ => by simpa using h1k k)
      have hbi : bb p i = -bb p j := by
        show (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
          = -((∑ k : Fin 2, W1 j k) * bpre 0 + b1 j)
        rw [hS, hb]
        ring
      exact hprop i hi j hj hij (Prod.ext hWi hbi)
    · intro I0
      have hd0 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) := le_trans zero_le_one (le_max_left 1 _)
      have hg0 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) *
          max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) :=
        mul_nonneg hd0 (le_trans zero_le_one (le_max_left 1 _))
      have ha : ∀ J ∈ I0, ∀ p : Fin Pp,
          ((Finset.univ : Finset (Fin (sz p))).filter (fun i : Fin (sz p) => col p i ∈ J))
            ∈ (Finset.univ : Finset (Fin (sz p))).powerset := by
        intro J _ p
        exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
      have hb : ∀ p : Fin Pp,
          ssnpNorm (admissibleIdx (Wb p) (bb p)) ((Finset.univ : Finset (Fin (sz p))).powerset) (Wb p)
            ≤ max 1 (opNormSpectral Wpre) *
              max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by
        intro p
        exact statopia_math_node_753092841_87e305e5 m1 mpre hm1 hmpre Wpre bpre W1 b1
      have hc : ∀ J ∈ I0,
          opNormSpectral (Lext.submatrix (fun e : Fin cp => e) (fun j : ↥J => (j : Fin (P * mpre + c))))
            ≤ max 1 (opNormSpectral Wpre) := by
        intro J _
        exact (statopia_math_node_1739440943_ea5a7ce2 mpre P c hmpre hP hcle Wpre cp hcple J).1
      refine le_trans (hL4 I0 (fun p => (Finset.univ : Finset (Fin (sz p))).powerset)
        (max 1 (opNormSpectral Wpre) *
          max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1))
        (max 1 (opNormSpectral Wpre)) hg0 hd0 ha hb hc) ?_
      have hle : max 1 (opNormSpectral Wpre) ≤
          max 1 (opNormSpectral Wpre) *
            max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by
        have h1 : (1 : ℝ) ≤
            max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) :=
          le_max_left 1 _
        have h3 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) := le_trans zero_le_one (le_max_left 1 _)
        calc max 1 (opNormSpectral Wpre) = max 1 (opNormSpectral Wpre) * 1 := (mul_one _).symm
          _ ≤ max 1 (opNormSpectral Wpre) *
                max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) :=
              mul_le_mul_of_nonneg_left h1 h3
      rw [one_mul, max_eq_right hle]
  · rcases (by omega : c = 0 ∨ c = 1) with hc0 | hc1
    · have hPp2 : 2 * Pp = P - 1 := by omega
      let K : Fin (2 * mpre) → Fin 2 × Fin mpre := fun j => (finProdFinEquiv (m := 2) (n := mpre)).symm j
      let sz : Fin Pp → ℕ := fun _ => 2 * mpre
      let col : (p : Fin Pp) → Fin (sz p) → Fin (P * mpre + c) :=
        fun p j =>
          ⟨(2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + ((K j).2 : ℕ), by
            have hk : ((K j).1 : ℕ) < 2 := (K j).1.isLt
            have hip : ((K j).2 : ℕ) < mpre := (K j).2.isLt
            have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
            have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
            have h5 : 2 * (p : ℕ) + ((K j).1 : ℕ) + 1 ≤ P := by omega
            calc (2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + ((K j).2 : ℕ)
                < (2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
              _ = (2 * (p : ℕ) + ((K j).1 : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
              _ ≤ P * mpre := Nat.mul_le_mul_right mpre h5
              _ ≤ P * mpre + c := Nat.le_add_right _ c⟩
      let R : Matrix (Fin 2) (Fin (2 * mpre)) ℝ :=
        fun k j => if (K j).1 = k then Wpre 0 (K j).2 else 0
      let Wb : (p : Fin Pp) → Matrix (Fin m1) (Fin (sz p)) ℝ :=
        fun _p i j => ∑ k : Fin 2, W1 i k * R k j
      let bb : (p : Fin Pp) → Fin m1 → ℝ :=
        fun _p i => (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
      let Lext : Matrix (Fin cp) (Fin (P * mpre + c)) ℝ :=
        fun _e j => ∑ ip : Fin mpre,
          if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0
      let bext : Fin cp → ℝ := fun _ => bpre 0
      have hmono : ∀ (u u' cc cc' : ℕ), cc < mpre → cc' < mpre → u < u' →
          u * mpre + cc < u' * mpre + cc' := by
        intro u u' cc cc' hc hc' hlt
        calc u * mpre + cc < u * mpre + mpre := Nat.add_lt_add_left hc _
          _ = (u + 1) * mpre := (Nat.succ_mul _ mpre).symm
          _ ≤ u' * mpre := Nat.mul_le_mul_right mpre hlt
          _ ≤ u' * mpre + cc' := Nat.le_add_right _ _
      have hcol : ∀ p : Fin Pp, Function.Injective (col p) := by
        intro p j j' hjj
        have hv : (2 * (p : ℕ) + ((K j).1 : ℕ)) * mpre + ((K j).2 : ℕ)
            = (2 * (p : ℕ) + ((K j').1 : ℕ)) * mpre + ((K j').2 : ℕ) := by
          have h := congrArg (fun t : Fin (P * mpre + c) => (t : ℕ)) hjj
          exact h
        have hx : ((K j).1 : ℕ) = ((K j').1 : ℕ) := by
          rcases Nat.lt_trichotomy ((K j).1 : ℕ) ((K j').1 : ℕ) with h | h | h
          · exact absurd (hmono (2 * (p : ℕ) + ((K j).1 : ℕ))
              (2 * (p : ℕ) + ((K j').1 : ℕ)) ((K j).2 : ℕ) ((K j').2 : ℕ)
              (K j).2.isLt (K j').2.isLt (by omega)) (by omega)
          · exact h
          · exact absurd (hmono (2 * (p : ℕ) + ((K j').1 : ℕ))
              (2 * (p : ℕ) + ((K j).1 : ℕ)) ((K j').2 : ℕ) ((K j).2 : ℕ)
              (K j').2.isLt (K j).2.isLt (by omega)) (by omega)
        have hy : ((K j).2 : ℕ) = ((K j').2 : ℕ) := by
          rw [hx] at hv
          exact Nat.add_left_cancel hv
        have hKeq : K j = K j' := Prod.ext (Fin.ext hx) (Fin.ext hy)
        exact (finProdFinEquiv (m := 2) (n := mpre)).symm.injective hKeq
      have hdisj : ∀ p p' : Fin Pp, p ≠ p' →
          Disjoint (col p '' (Finset.univ : Finset (Fin (sz p))))
            (col p' '' (Finset.univ : Finset (Fin (sz p')))) := by
        intro p p' hne
        refine Set.disjoint_left.mpr ?_
        intro a ha ha'
        have ha2 : ∃ i : Fin (sz p), col p i = a := by simpa using ha
        obtain ⟨i, hi⟩ := ha2
        have ha3 : ∃ i' : Fin (sz p'), col p' i' = a := by simpa using ha'
        obtain ⟨i', hi'⟩ := ha3
        have hv : (2 * (p : ℕ) + ((K i).1 : ℕ)) * mpre + ((K i).2 : ℕ)
            = (2 * (p' : ℕ) + ((K i').1 : ℕ)) * mpre + ((K i').2 : ℕ) := by
          have h := congrArg (fun t : Fin (P * mpre + c) => (t : ℕ)) (hi.trans hi'.symm)
          exact h
        have hp : p = p' := by
          rcases Nat.lt_trichotomy (p : ℕ) (p' : ℕ) with h | h | h
          · exact absurd (hmono (2 * (p : ℕ) + ((K i).1 : ℕ))
              (2 * (p' : ℕ) + ((K i').1 : ℕ)) ((K i).2 : ℕ) ((K i').2 : ℕ)
              (K i).2.isLt (K i').2.isLt (by omega)) (by omega)
          · exact Fin.ext h
          · exact absurd (hmono (2 * (p' : ℕ) + ((K i').1 : ℕ))
              (2 * (p : ℕ) + ((K i).1 : ℕ)) ((K i').2 : ℕ) ((K i).2 : ℕ)
              (K i').2.isLt (K i).2.isLt (by omega)) (by omega)
        exact hne hp
      have hoff : ∀ (e : Fin cp) (p : Fin Pp) (i' : Fin (sz p)), Lext e (col p i') = 0 := by
        intro e p i'
        have hip : ((K i').2 : ℕ) < mpre := (K i').2.isLt
        have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
        have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
        have h5 : 2 * (p : ℕ) + ((K i').1 : ℕ) + 1 ≤ P - 1 := by omega
        have hlt : ((col p i' : Fin (P * mpre + c)) : ℕ) < (P - 1) * mpre := by
          calc ((col p i' : Fin (P * mpre + c)) : ℕ)
              = (2 * (p : ℕ) + ((K i').1 : ℕ)) * mpre + ((K i').2 : ℕ) := rfl
            _ < (2 * (p : ℕ) + ((K i').1 : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
            _ = (2 * (p : ℕ) + ((K i').1 : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
            _ ≤ (P - 1) * mpre := Nat.mul_le_mul_right mpre h5
        show (∑ ip : Fin mpre,
          if ((col p i' : Fin (P * mpre + c)) : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) = 0
        refine Finset.sum_eq_zero (fun ip _ => ?_)
        have hne : ((col p i' : Fin (P * mpre + c)) : ℕ) ≠ (P - 1) * mpre + (ip : ℕ) := by omega
        rw [if_neg hne]
      obtain ⟨L, bL, hL1, hL2, hL3, hL4⟩ :=
        statopia_math_node_1336765289_e1aef849 Pp cp (P * mpre + c) sz m1 col Wb bb Lext bext 1
          (by norm_num) (by omega) hcol hdisj hoff
      have hcple : cp ≤ 1 := by
        have h2 : cp < 2 := by rw [hcp]; exact Nat.mod_lt _ (by norm_num)
        omega
      refine ⟨L, bL, ?_, ?_, ?_, ?_⟩
      · intro x p i
        have hLa : (∑ j : Fin (P * mpre + c), L (rowFn p i) j * x j) + bL (rowFn p i)
            = (∑ i' : Fin (sz p), Wb p i i' * x (col p i')) + bb p i := by
          have h := hL1 x p i
          rw [one_mul] at h
          exact h
        rw [hLa]
        have hK : ∀ q : Fin 2 × Fin mpre, K (finProdFinEquiv (m := 2) (n := mpre) q) = q := by
          intro q
          show (finProdFinEquiv (m := 2) (n := mpre)).symm (finProdFinEquiv q) = q
          exact Equiv.symm_apply_apply _ _
        have hinner : ∀ (k : Fin 2) (ip : Fin mpre),
            (∑ k' : Fin 2, W1 i k' * R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))
              = W1 i k * Wpre 0 ip := by
          intro k ip
          have hRk : ∀ k' : Fin 2,
              R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip))
                = (if k = k' then Wpre 0 ip else 0) := by
            intro k'
            show (if (K (finProdFinEquiv (m := 2) (n := mpre) (k, ip))).1 = k' then
                Wpre 0 ((K (finProdFinEquiv (m := 2) (n := mpre) (k, ip))).2) else 0)
              = (if k = k' then Wpre 0 ip else 0)
            rw [hK (k, ip)]
          calc (∑ k' : Fin 2, W1 i k' * R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))
              = ∑ k' : Fin 2, (if k = k' then (1 : ℝ) else 0) * (W1 i k' * Wpre 0 ip) := by
                refine Finset.sum_congr rfl ?_
                intro k' _
                rw [hRk k']
                by_cases hkk : k = k'
                · rw [if_pos hkk, if_pos hkk, one_mul]
                · rw [if_neg hkk, if_neg hkk, zero_mul, mul_zero]
            _ = W1 i k * Wpre 0 ip := by
                rw [Finset.sum_boole_mul]
                simp
        have hcol_eq : ∀ (s : Fin 2) (ip : Fin mpre),
            (⟨(2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ), by
                have hip : (ip : ℕ) < mpre := ip.isLt
                have hs2 : (s : ℕ) < 2 := s.isLt
                have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
                have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
                have h5 : 2 * (p : ℕ) + (s : ℕ) + 1 ≤ P := by omega
                calc (2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ)
                    < (2 * (p : ℕ) + (s : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
                  _ = (2 * (p : ℕ) + (s : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
                  _ ≤ P * mpre := Nat.mul_le_mul_right mpre h5
                  _ ≤ P * mpre + c := Nat.le_add_right _ c⟩ : Fin (P * mpre + c))
              = col p (finProdFinEquiv (m := 2) (n := mpre) (s, ip)) := by
          intro s ip
          apply Fin.ext
          show (2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ)
            = (2 * (p : ℕ) + ((K (finProdFinEquiv (m := 2) (n := mpre) (s, ip))).1 : ℕ)) * mpre
              + ((K (finProdFinEquiv (m := 2) (n := mpre) (s, ip))).2 : ℕ)
          rw [hK (s, ip)]
        have hv : ∀ s : Fin 2, W1 i s * v x ⟨2 * (p : ℕ) + (s : ℕ), by
              have hs2 : (s : ℕ) < 2 := s.isLt
              have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
              have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
              have h4 : 2 * Pp ≤ P + c := by omega
              omega⟩
            = W1 i s * (∑ ip : Fin mpre,
                Wpre 0 ip * x (col p (finProdFinEquiv (m := 2) (n := mpre) (s, ip))))
              + W1 i s * bpre 0 := by
          intro s
          have hv1 : v x ⟨2 * (p : ℕ) + (s : ℕ), by
                have hs2 : (s : ℕ) < 2 := s.isLt
                have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
                have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
                have h4 : 2 * Pp ≤ P + c := by omega
                omega⟩
              = (∑ ip : Fin mpre, Wpre 0 ip * x ⟨(2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ), by
                  have hip : (ip : ℕ) < mpre := ip.isLt
                  have h5 : 2 * (p : ℕ) + (s : ℕ) + 1 ≤ P := by omega
                  calc (2 * (p : ℕ) + (s : ℕ)) * mpre + (ip : ℕ)
                      < (2 * (p : ℕ) + (s : ℕ)) * mpre + mpre := Nat.add_lt_add_left hip _
                    _ = (2 * (p : ℕ) + (s : ℕ) + 1) * mpre := (Nat.succ_mul _ mpre).symm
                    _ ≤ P * mpre := Nat.mul_le_mul_right mpre h5
                    _ ≤ P * mpre + c := Nat.le_add_right _ c⟩) + bpre 0 := by
            dsimp only [v]
            split_ifs with hq
            · rfl
            · omega
          rw [hv1, mul_add]
          refine congrArg (fun t => t + W1 i s * bpre 0) ?_
          refine congrArg (fun t => W1 i s * t) ?_
          exact Finset.sum_congr rfl (fun ip _ =>
            congrArg (fun (t : Fin (P * mpre + c)) => Wpre 0 ip * x t) (hcol_eq s ip))
        have hre : (∑ i' : Fin (2 * mpre), (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))
            = ∑ q : Fin 2 × Fin mpre,
                (∑ k : Fin 2, W1 i k * R k (finProdFinEquiv (m := 2) (n := mpre) q))
                  * x (col p (finProdFinEquiv (m := 2) (n := mpre) q)) := by
          exact (Equiv.sum_comp (finProdFinEquiv (m := 2) (n := mpre))
            (fun i' => (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))).symm
        have hsplit : (∑ q : Fin 2 × Fin mpre,
                (∑ k : Fin 2, W1 i k * R k (finProdFinEquiv (m := 2) (n := mpre) q))
                  * x (col p (finProdFinEquiv (m := 2) (n := mpre) q)))
            = ∑ k : Fin 2, ∑ ip : Fin mpre,
                (∑ k' : Fin 2, W1 i k' * R k' (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))
                  * x (col p (finProdFinEquiv (m := 2) (n := mpre) (k, ip))) := by
          rw [Fintype.sum_prod_type]
        have hLHS1 : (∑ i' : Fin (2 * mpre), (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))
            = ∑ k : Fin 2, W1 i k * (∑ ip : Fin mpre,
                Wpre 0 ip * x (col p (finProdFinEquiv (m := 2) (n := mpre) (k, ip)))) := by
          rw [hre, hsplit]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro ip _
          rw [hinner k ip]
          ring
        have hbias : (∑ k : Fin 2, W1 i k) * bpre 0 = ∑ k : Fin 2, W1 i k * bpre 0 := by
          rw [Finset.sum_mul]
        have hRw : (∑ s : Fin 2, W1 i s * v x ⟨2 * (p : ℕ) + (s : ℕ), by
              have hs2 : (s : ℕ) < 2 := s.isLt
              have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
              have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
              have h4 : 2 * Pp ≤ P + c := by omega
              omega⟩)
            = (∑ s : Fin 2, W1 i s * (∑ ip : Fin mpre,
                  Wpre 0 ip * x (col p (finProdFinEquiv (m := 2) (n := mpre) (s, ip)))))
              + ∑ s : Fin 2, W1 i s * bpre 0 := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun s _ => hv s)
        show (∑ i' : Fin (2 * mpre), (∑ k : Fin 2, W1 i k * R k i') * x (col p i'))
            + ((∑ k : Fin 2, W1 i k) * bpre 0 + b1 i)
            = (∑ s : Fin 2, W1 i s * v x ⟨2 * (p : ℕ) + (s : ℕ), by
              have hs2 : (s : ℕ) < 2 := s.isLt
              have hp1 : (p : ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
              have h2 : 2 * ((p : ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
              have h4 : 2 * Pp ≤ P + c := by omega
              omega⟩) + b1 i
        rw [hLHS1, hbias, hRw]
        ring
      · intro x hcs
        have hcpos : 0 < cp := by omega
        have hconv : P + c - 1 = P - 1 := by omega
        have hcolb : ∀ ip : Fin mpre, (P - 1) * mpre + (ip : ℕ) < P * mpre + c := by
          intro ip
          have h3 : (ip : ℕ) < mpre := ip.isLt
          calc (P - 1) * mpre + (ip : ℕ)
              < (P - 1) * mpre + mpre := Nat.add_lt_add_left h3 _
            _ = ((P - 1) + 1) * mpre := (Nat.succ_mul _ mpre).symm
            _ = P * mpre := by rw [show P - 1 + 1 = P by omega]
            _ ≤ P * mpre + c := Nat.le_add_right _ c
        have hv1 : v x ⟨P + c - 1, by omega⟩
            = (∑ ip : Fin mpre,
                Wpre 0 ip * x (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)))
              + bpre 0 := by
          dsimp only [v]
          split_ifs with hq
          · refine congrArg (fun t => t + bpre 0) ?_
            refine Finset.sum_congr rfl (fun ip _ => ?_)
            refine congrArg (fun (t : Fin (P * mpre + c)) => Wpre 0 ip * x t) ?_
            apply Fin.ext
            show (P + c - 1) * mpre + (ip : ℕ) = (P - 1) * mpre + (ip : ℕ)
            rw [hconv]
          · exfalso
            have hqv : ((⟨P + c - 1, by omega⟩ : Fin (P + c)) : ℕ) < P := by
              show P + c - 1 < P
              omega
            exact hq hqv
        have hsingle : (∑ j : Fin (P * mpre + c), Lext ⟨0, hcpos⟩ j * x j) + bext ⟨0, hcpos⟩
            = (∑ ip : Fin mpre,
                Wpre 0 ip * x (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)))
              + bpre 0 := by
          have hbe : bext ⟨0, hcpos⟩ = bpre 0 := rfl
          rw [hbe]
          have hstep : (∑ j : Fin (P * mpre + c), Lext ⟨0, hcpos⟩ j * x j)
              = ∑ ip : Fin mpre,
                  Wpre 0 ip * x (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) := by
            have ha : (∑ j : Fin (P * mpre + c), Lext ⟨0, hcpos⟩ j * x j)
                = ∑ j : Fin (P * mpre + c), ∑ ip : Fin mpre,
                    (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              show (∑ ip : Fin mpre,
                if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j = _
              rw [Finset.sum_mul]
            have hb1 : (∑ j : Fin (P * mpre + c), ∑ ip : Fin mpre,
                    (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j)
                = ∑ q : Fin (P * mpre + c) × Fin mpre,
                    (if (q.1 : ℕ) = (P - 1) * mpre + (q.2 : ℕ) then Wpre 0 q.2 else 0) * x q.1 :=
              (Fintype.sum_prod_type (f := fun q : Fin (P * mpre + c) × Fin mpre =>
                (if (q.1 : ℕ) = (P - 1) * mpre + (q.2 : ℕ) then Wpre 0 q.2 else 0) * x q.1)).symm
            have hb2 : (∑ q : Fin (P * mpre + c) × Fin mpre,
                    (if (q.1 : ℕ) = (P - 1) * mpre + (q.2 : ℕ) then Wpre 0 q.2 else 0) * x q.1)
                = ∑ q : Fin mpre × Fin (P * mpre + c),
                    (if (q.2 : ℕ) = (P - 1) * mpre + (q.1 : ℕ) then Wpre 0 q.1 else 0) * x q.2 := by
              have h := Equiv.sum_comp (Equiv.prodComm (Fin (P * mpre + c)) (Fin mpre))
                (fun q : Fin mpre × Fin (P * mpre + c) =>
                  (if (q.2 : ℕ) = (P - 1) * mpre + (q.1 : ℕ) then Wpre 0 q.1 else 0) * x q.2)
              simpa using h
            have hb3 : (∑ q : Fin mpre × Fin (P * mpre + c),
                    (if (q.2 : ℕ) = (P - 1) * mpre + (q.1 : ℕ) then Wpre 0 q.1 else 0) * x q.2)
                = ∑ ip : Fin mpre, ∑ j : Fin (P * mpre + c),
                    (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j :=
              Fintype.sum_prod_type (f := fun q : Fin mpre × Fin (P * mpre + c) =>
                (if (q.2 : ℕ) = (P - 1) * mpre + (q.1 : ℕ) then Wpre 0 q.1 else 0) * x q.2)
            have hc' : ∀ ip : Fin mpre, (∑ j : Fin (P * mpre + c),
                    (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j)
                = Wpre 0 ip *
                  x (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) := by
              intro ip
              have hpt : ∀ j : Fin (P * mpre + c),
                  (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0)
                    = (if (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) = j
                        then Wpre 0 ip else 0) := by
                intro j
                by_cases h : ((j : ℕ) = (P - 1) * mpre + (ip : ℕ))
                · have hj : (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) = j := by
                    apply Fin.ext
                    show (P - 1) * mpre + (ip : ℕ) = (j : ℕ)
                    omega
                  rw [if_pos h, if_pos hj]
                · have hj : ¬ ((⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) = j) := by
                    intro hh
                    have hv : (P - 1) * mpre + (ip : ℕ) = (j : ℕ) :=
                      congrArg (fun t : Fin (P * mpre + c) => (t : ℕ)) hh
                    exact h (by omega)
                  rw [if_neg h, if_neg hj]
              calc (∑ j : Fin (P * mpre + c),
                    (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j)
                  = ∑ j : Fin (P * mpre + c),
                      (if (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) = j
                        then (1 : ℝ) else 0) * (Wpre 0 ip * x j) := by
                    refine Finset.sum_congr rfl (fun j _ => ?_)
                    rw [hpt j]
                    by_cases hjj : (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) = j
                    · rw [if_pos hjj, if_pos hjj, one_mul]
                    · simp [hjj]
                _ = Wpre 0 ip *
                      x (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) := by
                    rw [Finset.sum_boole_mul]
                    simp
            calc (∑ j : Fin (P * mpre + c), Lext ⟨0, hcpos⟩ j * x j)
                = ∑ j : Fin (P * mpre + c), ∑ ip : Fin mpre,
                    (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j := ha
              _ = ∑ q : Fin (P * mpre + c) × Fin mpre,
                    (if (q.1 : ℕ) = (P - 1) * mpre + (q.2 : ℕ) then Wpre 0 q.2 else 0) * x q.1 := hb1
              _ = ∑ q : Fin mpre × Fin (P * mpre + c),
                    (if (q.2 : ℕ) = (P - 1) * mpre + (q.1 : ℕ) then Wpre 0 q.1 else 0) * x q.2 := hb2
              _ = ∑ ip : Fin mpre, ∑ j : Fin (P * mpre + c),
                    (if (j : ℕ) = (P - 1) * mpre + (ip : ℕ) then Wpre 0 ip else 0) * x j := hb3
              _ = ∑ ip : Fin mpre,
                    Wpre 0 ip * x (⟨(P - 1) * mpre + (ip : ℕ), hcolb ip⟩ : Fin (P * mpre + c)) :=
                  Finset.sum_congr rfl (fun ip _ => hc' ip)
          rw [hstep]
        have h2' : (∑ j : Fin (P * mpre + c), L ⟨Pp * m1, by omega⟩ j * x j)
              + bL ⟨Pp * m1, by omega⟩
            = (∑ j : Fin (P * mpre + c), Lext ⟨0, hcpos⟩ j * x j) + bext ⟨0, hcpos⟩ := by
          simpa using hL2 x ⟨0, hcpos⟩
        exact h2'.trans (hsingle.trans hv1.symm)
      · intro I hI p
        have hIp := hL3 I hI p
        unfold admissibleIdx at hIp ⊢
        rw [Finset.mem_filter] at hIp ⊢
        obtain ⟨-, hprop⟩ := hIp
        refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
        intro i hi j hj hij hcon
        have hW : W1 i = -W1 j := by
          have h := congrArg Prod.fst hcon
          simpa using h
        have hb : b1 i = -b1 j := by
          have h := congrArg Prod.snd hcon
          simpa using h
        have h1k : ∀ k : Fin 2, W1 i k = -(W1 j k) := fun k => by
          have h := congrFun hW k
          simpa using h
        have hWi : Wb p i = -Wb p j := by
          funext t
          show (∑ k : Fin 2, W1 i k * R k t) = -(∑ k : Fin 2, W1 j k * R k t)
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun k _ => by rw [h1k k, neg_mul])
        have hS : (∑ k : Fin 2, W1 i k) = -(∑ k : Fin 2, W1 j k) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun k _ => by simpa using h1k k)
        have hbi : bb p i = -bb p j := by
          show (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
            = -((∑ k : Fin 2, W1 j k) * bpre 0 + b1 j)
          rw [hS, hb]
          ring
        exact hprop i hi j hj hij (Prod.ext hWi hbi)
      · intro I0
        have hd0 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) := le_trans zero_le_one (le_max_left 1 _)
        have hg0 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) *
            max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) :=
          mul_nonneg hd0 (le_trans zero_le_one (le_max_left 1 _))
        have ha : ∀ J ∈ I0, ∀ p : Fin Pp,
            ((Finset.univ : Finset (Fin (sz p))).filter (fun i : Fin (sz p) => col p i ∈ J))
              ∈ (Finset.univ : Finset (Fin (sz p))).powerset := by
          intro J _ p
          exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
        have hb : ∀ p : Fin Pp,
            ssnpNorm (admissibleIdx (Wb p) (bb p)) ((Finset.univ : Finset (Fin (sz p))).powerset) (Wb p)
              ≤ max 1 (opNormSpectral Wpre) *
                max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by
          intro p
          exact statopia_math_node_753092841_87e305e5 m1 mpre hm1 hmpre Wpre bpre W1 b1
        have hc : ∀ J ∈ I0,
            opNormSpectral (Lext.submatrix (fun e : Fin cp => e) (fun j : ↥J => (j : Fin (P * mpre + c))))
              ≤ max 1 (opNormSpectral Wpre) := by
          intro J _
          exact (statopia_math_node_1739440943_ea5a7ce2 mpre P c hmpre hP hcle Wpre cp hcple J).2
        refine le_trans (hL4 I0 (fun p => (Finset.univ : Finset (Fin (sz p))).powerset)
          (max 1 (opNormSpectral Wpre) *
            max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1))
          (max 1 (opNormSpectral Wpre)) hg0 hd0 ha hb hc) ?_
        have hle : max 1 (opNormSpectral Wpre) ≤
            max 1 (opNormSpectral Wpre) *
              max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) := by
          have h1 : (1 : ℝ) ≤
              max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) :=
            le_max_left 1 _
          have h3 : (0 : ℝ) ≤ max 1 (opNormSpectral Wpre) := le_trans zero_le_one (le_max_left 1 _)
          calc max 1 (opNormSpectral Wpre) = max 1 (opNormSpectral Wpre) * 1 := (mul_one _).symm
            _ ≤ max 1 (opNormSpectral Wpre) *
                  max 1 (ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1) :=
                mul_le_mul_of_nonneg_left h1 h3
        rw [one_mul, max_eq_right hle]
    · have hc3 :=
        statopia_math_node_3424251116_2821a4bd m1 mpre P c hm1 hmpre hc1 hP hPod Wpre bpre W1 b1
      exact hc3
  /- @proof-region region.target-node.session.5bb03e57e0dd7f68 end -/

end Statlib.Imported

