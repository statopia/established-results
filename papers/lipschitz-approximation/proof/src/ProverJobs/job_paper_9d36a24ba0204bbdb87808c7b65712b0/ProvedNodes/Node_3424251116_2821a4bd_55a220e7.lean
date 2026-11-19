import Lean
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Vocabulary
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Base
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_1336765289_e1aef849_eba13033
import ProverJobs.job_paper_9d36a24ba0204bbdb87808c7b65712b0.ProvedNodes.Node_2635067395_5a728194_63f287b1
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
theorem statopia_math_node_3424251116_2821a4bd : ∀ (m1 mpre P c : ℕ) (hm1 : 1 ≤ m1) (hmpre : 1 ≤ mpre) (hc1 : c = 1) (hP : 1 ≤ P)
    (hPodd : P % 2 = 1)
    (Wpre : Matrix (Fin 1) (Fin mpre) ℝ) (bpre : Fin 1 → ℝ)
    (W1 : Matrix (Fin m1) (Fin 2) ℝ) (b1 : Fin m1 → ℝ),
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
              = (∑ s : Fin 2,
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
                    {(Finset.univ : Finset (Fin 2))} W1)) := by
  /- @proof-region region.target-node.session.8649e58284c30bad begin -/
  intro m1 mpre P c hm1 hmpre hc1 hP hPodd Wpre bpre W1 b1
  subst hc1
  let Pp : ℕ := (P + 1) / 2
  let cp : ℕ := (P + 1) % 2
  let v : (Fin (P * mpre + 1) → ℝ) → Fin (P + 1) → ℝ :=
    fun x q =>
      if hq : (q : ℕ) < P then
        (∑ ip : Fin mpre,
            Wpre 0 ip *
              x ⟨(q : ℕ) * mpre + (ip : ℕ), by
                calc (q : ℕ) * mpre + (ip : ℕ) < (q : ℕ) * mpre + mpre :=
                      Nat.add_lt_add_left ip.isLt _
                  _ = ((q : ℕ) + 1) * mpre := (Nat.succ_mul (q : ℕ) mpre).symm
                  _ ≤ P * mpre := Nat.mul_le_mul_right mpre (Nat.succ_le_of_lt hq)
                  _ ≤ P * mpre + 1 := Nat.le_add_right _ 1⟩) + bpre 0
      else
        x ⟨P * mpre, by
          have h3 : 0 < (1:ℕ) := by omega
          exact Nat.lt_add_of_pos_right h3⟩
  let rowFn : (p : Fin Pp) → Fin m1 → Fin (Pp * m1 + cp) :=
    fun p i =>
      ⟨(p : ℕ) * m1 + (i : ℕ), by
        calc (p : ℕ) * m1 + (i : ℕ) < (p : ℕ) * m1 + m1 :=
              Nat.add_lt_add_left i.isLt _
          _ = ((p : ℕ) + 1) * m1 := (Nat.succ_mul (p : ℕ) m1).symm
          _ ≤ Pp * m1 := Nat.mul_le_mul_right m1 (Nat.succ_le_of_lt p.isLt)
          _ ≤ Pp * m1 + cp := Nat.le_add_right _ cp⟩
  have hcp0 : cp = 0 := by
    show (P + 1) % 2 = 0
    omega
  have hPp2 : 2 * Pp = P + 1 := by
    show 2 * ((P + 1) / 2) = P + 1
    have h := Nat.div_add_mod (P + 1) 2
    have h2 : (P + 1) % 2 = 0 := hcp0
    omega
  have hPp1 : 1 ≤ Pp := by omega
  let sz : Fin Pp → ℕ := fun p => if (p : ℕ) + 1 = Pp then mpre + 1 else 2 * mpre
  have hsz_le : ∀ p : Fin Pp, sz p ≤ 2 * mpre := by
    intro p
    simp only [sz]
    split_ifs with h
    · omega
    · exact le_rfl
  have hcolval : ∀ (p : Fin Pp) (j : Fin (sz p)), 2 * (p:ℕ) * mpre + (j:ℕ) < P * mpre + 1 := by
    intro p j
    have hj : (j:ℕ) < sz p := j.isLt
    by_cases hb : (p:ℕ) + 1 = Pp
    · have hsz : sz p = mpre + 1 := by
        simp only [sz]; rw [if_pos hb]
      have h2 : 2 * (p:ℕ) = P - 1 := by omega
      have hjle : (j:ℕ) ≤ mpre := by omega
      have h3 : 2 * (p:ℕ) * mpre + mpre = P * mpre := by
        rw [← Nat.succ_mul]
        congr 1
        omega
      have h4 : 2 * (p:ℕ) * mpre + (j:ℕ) ≤ 2 * (p:ℕ) * mpre + mpre := Nat.add_le_add_left hjle _
      omega
    · have hsz : sz p = 2 * mpre := by
        simp only [sz]; rw [if_neg hb]
      have hj' : (j:ℕ) < 2 * mpre := by omega
      have hplt : (p:ℕ) + 1 ≤ Pp - 1 := by omega
      have h2 : 2 * ((p:ℕ) + 1) ≤ 2 * (Pp - 1) := Nat.mul_le_mul_left 2 hplt
      have h4 : 2 * (Pp - 1) = P - 1 := by omega
      have h5 : 2 * (p:ℕ) + 2 ≤ P - 1 := by omega
      have h6 : (2 * (p:ℕ) + 2) * mpre ≤ (P - 1) * mpre := Nat.mul_le_mul_right mpre h5
      have h7 : (P - 1) * mpre ≤ P * mpre := Nat.mul_le_mul_right mpre (by omega)
      have h8 : 2 * (p:ℕ) * mpre + (j:ℕ) < (2 * (p:ℕ) + 2) * mpre := by
        have h9 : 2 * (p:ℕ) * mpre + (j:ℕ) < 2 * (p:ℕ) * mpre + 2 * mpre := Nat.add_lt_add_left hj' _
        have h10 : 2 * (p:ℕ) * mpre + 2 * mpre = (2 * (p:ℕ) + 2) * mpre := by ring
        omega
      omega
  let col : (p : Fin Pp) → Fin (sz p) → Fin (P * mpre + 1) :=
    fun p j => ⟨2 * (p:ℕ) * mpre + (j:ℕ), hcolval p j⟩
  have hcol : ∀ p : Fin Pp, Function.Injective (col p) := by
    intro p a b hab
    have hv : 2 * (p:ℕ) * mpre + (a:ℕ) = 2 * (p:ℕ) * mpre + (b:ℕ) := by
      have h := congrArg (fun t : Fin (P * mpre + 1) => (t:ℕ)) hab
      dsimp only [col] at h
      exact h
    exact Fin.ext (by omega)
  have hdisj : ∀ p p' : Fin Pp, p ≠ p' →
      Disjoint (col p '' (Finset.univ : Finset (Fin (sz p))))
              (col p' '' (Finset.univ : Finset (Fin (sz p')))) := by
    intro p p' hpp
    rw [Set.disjoint_left]
    rintro a ⟨i, -, rfl⟩ ⟨i', -, hi'⟩
    have hval : 2 * (p:ℕ) * mpre + (i:ℕ) = 2 * (p':ℕ) * mpre + (i':ℕ) := by
      have h := congrArg (fun t : Fin (P * mpre + 1) => (t:ℕ)) hi'
      dsimp only [col] at h
      exact h.symm
    have hi1 : (i:ℕ) < 2 * mpre := lt_of_lt_of_le i.isLt (hsz_le p)
    have hi2 : (i':ℕ) < 2 * mpre := lt_of_lt_of_le i'.isLt (hsz_le p')
    have hppv : (p:ℕ) = (p':ℕ) := by
      rcases Nat.lt_trichotomy (p:ℕ) (p':ℕ) with h | h | h
      · exfalso
        have h1 : 2 * (p:ℕ) + 2 ≤ 2 * (p':ℕ) := by omega
        have h2 : 2 * (p:ℕ) * mpre + 2 * mpre = (2 * (p:ℕ) + 2) * mpre := by ring
        have h3 : (2 * (p:ℕ) + 2) * mpre ≤ 2 * (p':ℕ) * mpre := Nat.mul_le_mul_right mpre h1
        have h4 : 2 * (p:ℕ) * mpre + (i:ℕ) < 2 * (p:ℕ) * mpre + 2 * mpre := Nat.add_lt_add_left hi1 _
        omega
      · exact h
      · exfalso
        have h1 : 2 * (p':ℕ) + 2 ≤ 2 * (p:ℕ) := by omega
        have h2 : 2 * (p':ℕ) * mpre + 2 * mpre = (2 * (p':ℕ) + 2) * mpre := by ring
        have h3 : (2 * (p':ℕ) + 2) * mpre ≤ 2 * (p:ℕ) * mpre := Nat.mul_le_mul_right mpre h1
        have h4 : 2 * (p':ℕ) * mpre + (i':ℕ) < 2 * (p':ℕ) * mpre + 2 * mpre := Nat.add_lt_add_left hi2 _
        omega
    exact hpp (Fin.ext hppv)
  let Wb : (p : Fin Pp) → Matrix (Fin m1) (Fin (sz p)) ℝ :=
    fun p i j =>
      if hb : (p:ℕ) + 1 = Pp then
        (if h : (j:ℕ) < mpre then W1 i 0 * Wpre 0 ⟨(j:ℕ), h⟩ else W1 i 1)
      else
        ∑ q : Fin 2 × Fin mpre, if q.1 * mpre + q.2 = (j:ℕ) then W1 i q.1 * Wpre 0 q.2 else 0
  let bb : (p : Fin Pp) → Fin m1 → ℝ :=
    fun p i => if (p:ℕ) + 1 = Pp then W1 i 0 * bpre 0 + b1 i else (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
  let Lext : Matrix (Fin cp) (Fin (P * mpre + 1)) ℝ := fun _ _ => 0
  let bext : Fin cp → ℝ := fun _ => 0
  have hoff : ∀ (e : Fin cp) (p : Fin Pp) (i' : Fin (sz p)), Lext e (col p i') = 0 :=
    fun e p i' => rfl
  obtain ⟨L, bL, hL1, hL2, hL3, hL4⟩ :=
    statopia_math_node_1336765289_e1aef849 Pp cp (P * mpre + 1) sz m1 col Wb bb Lext bext 1
      (by norm_num) (by omega) hcol hdisj hoff
  refine ⟨L, bL, ?_, ?_, ?_, ?_⟩
  · intro x p i
    have h := hL1 x p i
    rw [one_mul] at h
    rw [show (∑ j : Fin (P * mpre + 1), L (rowFn p i) j * x j) + bL (rowFn p i)
          = (∑ i' : Fin (sz p), Wb p i i' * x (col p i')) + bb p i from h]
    by_cases hp : (p:ℕ) + 1 = Pp
    · have hszp : sz p = mpre + 1 := by
        simp only [sz]; rw [if_pos hp]
      have h2p : 2 * (p:ℕ) = P - 1 := by omega
      have hbbB : bb p i = W1 i 0 * bpre 0 + b1 i := by
        simp only [bb]; rw [if_pos hp]
      have hWbif : ∀ (j : Fin (sz p)), Wb p i j =
          (if h : (j:ℕ) < mpre then W1 i 0 * Wpre 0 ⟨(j:ℕ), h⟩ else W1 i 1) := by
        intro j
        simp only [Wb]
        rw [dif_pos hp]
      have e1 : (∑ j : Fin (sz p), Wb p i j * x (col p j))
          = ∑ t : Fin (mpre + 1),
              (if h : (t:ℕ) < mpre then W1 i 0 * Wpre 0 ⟨(t:ℕ), h⟩ else W1 i 1)
                * x (col p (Fin.cast hszp.symm t)) := by
        rw [show (∑ j : Fin (sz p), Wb p i j * x (col p j))
              = ∑ j : Fin (sz p),
                  (if h : (j:ℕ) < mpre then W1 i 0 * Wpre 0 ⟨(j:ℕ), h⟩ else W1 i 1)
                    * x (col p j) from
            Finset.sum_congr rfl (fun j _ => by rw [hWbif j])]
        exact (Equiv.sum_comp (finCongr hszp).symm _).symm
      have e2 : (∑ t : Fin (mpre + 1),
              (if h : (t:ℕ) < mpre then W1 i 0 * Wpre 0 ⟨(t:ℕ), h⟩ else W1 i 1)
                * x (col p (Fin.cast hszp.symm t)))
          = (∑ ip : Fin mpre,
              W1 i 0 * Wpre 0 ip * x (col p (Fin.cast hszp.symm (Fin.castSucc ip))))
            + W1 i 1 * x (col p (Fin.cast hszp.symm (Fin.last mpre))) := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl (fun ip _ => ?_)
          rw [dif_pos (show ((Fin.castSucc ip : Fin (mpre + 1)) : ℕ) < mpre from by simp)]
          rfl
        · rw [dif_neg (show ¬ (((Fin.last mpre : Fin (mpre + 1)) : ℕ) < mpre) from by simp)]
      have hcolv' : ∀ (ip : Fin mpre), 2 * (p:ℕ) * mpre + (ip:ℕ) < P * mpre + 1 := by
        intro ip
        have hip : (ip:ℕ) < sz p := by omega
        exact hcolval p ⟨(ip:ℕ), hip⟩
      have hz : ((0 : Fin 2) : ℕ) = 0 := by simp
      rw [hbbB, e1, e2, Fin.sum_univ_two]
      dsimp only
      rw [dif_pos (show 2 * (p:ℕ) + ((0 : Fin 2) : ℕ) < P from by rw [hz]; omega)]
      rw [dif_neg (show ¬ ((2 * (p:ℕ) + ((1 : Fin 2) : ℕ)) : ℕ) < P from by
        have ho : ((1 : Fin 2) : ℕ) = 1 := by simp
        rw [ho]; omega)]
      have hbp : (2 * (p:ℕ) + ((0 : Fin 2) : ℕ)) * mpre = 2 * (p:ℕ) * mpre := by
        rw [hz]; ring
      have hle : ∀ (ip : Fin mpre),
          (2 * (p:ℕ) + ((0 : Fin 2) : ℕ)) * mpre + (ip:ℕ) < P * mpre + 1 := by
        intro ip
        rw [hbp]
        exact hcolv' ip
      have hx1 : ∀ (ip : Fin mpre),
          x (⟨(2 * (p:ℕ) + ((0 : Fin 2) : ℕ)) * mpre + (ip:ℕ), hle ip⟩ : Fin (P * mpre + 1))
            = x (col p (Fin.cast hszp.symm (Fin.castSucc ip))) := by
        intro ip
        congr 1
      have hx2 : x (⟨P * mpre, by omega⟩ : Fin (P * mpre + 1))
          = x (col p (Fin.cast hszp.symm (Fin.last mpre))) := by
        congr 1
        exact Fin.ext (by
          show P * mpre = 2 * (p:ℕ) * mpre + mpre
          rw [← Nat.succ_mul]
          congr 1
          omega)
      have hmul : W1 i 0 * ((∑ ip : Fin mpre,
              Wpre 0 ip * x (⟨(2 * (p:ℕ) + ((0 : Fin 2) : ℕ)) * mpre + (ip:ℕ), hle ip⟩ : Fin (P * mpre + 1))) + bpre 0)
          = (∑ ip : Fin mpre,
              W1 i 0 * (Wpre 0 ip * x (⟨(2 * (p:ℕ) + ((0 : Fin 2) : ℕ)) * mpre + (ip:ℕ), hle ip⟩ : Fin (P * mpre + 1))))
            + W1 i 0 * bpre 0 := by
        rw [mul_add, Finset.mul_sum]
      rw [hmul]
      rw [show (∑ ip : Fin mpre,
                W1 i 0 * (Wpre 0 ip * x (⟨(2 * (p:ℕ) + ((0 : Fin 2) : ℕ)) * mpre + (ip:ℕ), hle ip⟩ : Fin (P * mpre + 1))))
            = ∑ ip : Fin mpre,
                W1 i 0 * Wpre 0 ip * x (col p (Fin.cast hszp.symm (Fin.castSucc ip))) from
          Finset.sum_congr rfl (fun ip _ => by rw [hx1 ip]; ring)]
      rw [hx2]
      ring
    · have hszp : sz p = 2 * mpre := by
        simp only [sz]; rw [if_neg hp]
      have hbbR : bb p i = (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i := by
        simp only [bb]; rw [if_neg hp]
      have hWbR : ∀ (j : Fin (sz p)), Wb p i j =
          ∑ q : Fin 2 × Fin mpre, if q.1 * mpre + q.2 = (j:ℕ) then W1 i q.1 * Wpre 0 q.2 else 0 := by
        intro j; simp only [Wb]; exact dif_neg hp
      have hszlt : ∀ q : Fin 2 × Fin mpre, q.1 * mpre + q.2 < sz p := by
        intro q
        have h1 : (q.1:ℕ) < 2 := q.1.isLt
        have h2 : (q.2:ℕ) < mpre := q.2.isLt
        have h4 : q.1 * mpre + q.2 < q.1 * mpre + mpre := Nat.add_lt_add_left h2 _
        have h5 : q.1 * mpre + mpre = ((q.1:ℕ) + 1) * mpre := (Nat.succ_mul _ _).symm
        have h6 : ((q.1:ℕ) + 1) * mpre ≤ 2 * mpre := Nat.mul_le_mul_right mpre (by omega)
        have h7 : q.1 * mpre + q.2 < 2 * mpre := by omega
        omega
      have hcollapse : ∀ q : Fin 2 × Fin mpre,
          (∑ j : Fin (sz p), (if q.1 * mpre + q.2 = (j:ℕ) then W1 i q.1 * Wpre 0 q.2 else (0:ℝ)) * x (col p j))
            = W1 i q.1 * Wpre 0 q.2 * x (col p ⟨q.1 * mpre + q.2, hszlt q⟩) := by
        intro q
        have h1 : (∑ j : Fin (sz p), (if q.1 * mpre + q.2 = (j:ℕ) then W1 i q.1 * Wpre 0 q.2 else (0:ℝ)) * x (col p j))
            = ∑ j : Fin (sz p),
                (if (⟨q.1 * mpre + q.2, hszlt q⟩ : Fin (sz p)) = j then (1:ℝ) else 0)
                  * (W1 i q.1 * Wpre 0 q.2 * x (col p j)) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases hj : q.1 * mpre + q.2 = (j:ℕ)
          · have hje : (⟨q.1 * mpre + q.2, hszlt q⟩ : Fin (sz p)) = j := Fin.ext hj
            subst hje
            simp
          · have hje : ¬ ((⟨q.1 * mpre + q.2, hszlt q⟩ : Fin (sz p)) = j) := by
              intro hh
              exact hj (show (q.1 * mpre + q.2 : ℕ) = (j:ℕ) from
                congrArg (fun t : Fin (sz p) => (t:ℕ)) hh)
            simp [hj, hje]
        rw [h1, Finset.sum_boole_mul]
        simp
      have hLsum : (∑ j : Fin (sz p), Wb p i j * x (col p j))
          = ∑ q : Fin 2 × Fin mpre, W1 i q.1 * Wpre 0 q.2 * x (col p ⟨q.1 * mpre + q.2, hszlt q⟩) := by
        rw [show (∑ j : Fin (sz p), Wb p i j * x (col p j))
              = ∑ j : Fin (sz p),
                  (∑ q : Fin 2 × Fin mpre, if q.1 * mpre + q.2 = (j:ℕ) then W1 i q.1 * Wpre 0 q.2 else 0)
                    * x (col p j) from
            Finset.sum_congr rfl (fun j _ => by rw [hWbR j])]
        rw [show (∑ j : Fin (sz p),
                  (∑ q : Fin 2 × Fin mpre, if q.1 * mpre + q.2 = (j:ℕ) then W1 i q.1 * Wpre 0 q.2 else 0)
                    * x (col p j))
              = ∑ j : Fin (sz p), ∑ q : Fin 2 × Fin mpre,
                  (if q.1 * mpre + q.2 = (j:ℕ) then W1 i q.1 * Wpre 0 q.2 else 0) * x (col p j) from
            Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun q _ => hcollapse q)
      have hLsum2 : (∑ q : Fin 2 × Fin mpre, W1 i q.1 * Wpre 0 q.2 * x (col p ⟨q.1 * mpre + q.2, hszlt q⟩))
          = (∑ ip : Fin mpre, W1 i (0:Fin 2) * Wpre 0 ip *
                x (col p ⟨((0:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((0:Fin 2), ip)⟩))
            + (∑ ip : Fin mpre, W1 i (1:Fin 2) * Wpre 0 ip *
                x (col p ⟨((1:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((1:Fin 2), ip)⟩)) := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have hsel : 2 * (p:ℕ) + 2 ≤ P - 1 := by
        have hplt : (p:ℕ) + 1 ≤ Pp - 1 := by omega
        have h2 : 2 * ((p:ℕ) + 1) ≤ 2 * (Pp - 1) := Nat.mul_le_mul_left 2 hplt
        have h4 : 2 * (Pp - 1) = P - 1 := by omega
        omega
      have hcolv'' : ∀ (s : Fin 2) (ip : Fin mpre),
          (2 * (p:ℕ) + (s:ℕ)) * mpre + (ip:ℕ) < P * mpre + 1 := by
        intro s ip
        have hs : (s:ℕ) < 2 := s.isLt
        have h1 : 2 * (p:ℕ) + (s:ℕ) + 1 ≤ P := by omega
        have h3 : (2 * (p:ℕ) + (s:ℕ)) * mpre + mpre = (2 * (p:ℕ) + (s:ℕ) + 1) * mpre := by ring
        have h4 : (2 * (p:ℕ) + (s:ℕ) + 1) * mpre ≤ P * mpre := Nat.mul_le_mul_right mpre h1
        have h5 : (2 * (p:ℕ) + (s:ℕ)) * mpre + (ip:ℕ) < (2 * (p:ℕ) + (s:ℕ)) * mpre + mpre :=
          Nat.add_lt_add_left ip.isLt _
        omega
      have hxarg : ∀ (s : Fin 2) (ip : Fin mpre),
          x (⟨(2 * (p:ℕ) + (s:ℕ)) * mpre + (ip:ℕ), hcolv'' s ip⟩ : Fin (P * mpre + 1))
            = x (col p ⟨(s:ℕ) * mpre + (ip:ℕ), hszlt (s, ip)⟩) := by
        intro s ip
        congr 1
        exact Fin.ext (by ring)
      have hRHS : (∑ s : Fin 2, W1 i s * v x ⟨2 * (p:ℕ) + (s:ℕ), by
              have hp1 : (p:ℕ) + 1 ≤ Pp := Nat.succ_le_of_lt p.isLt
              have hs2 : (s:ℕ) < 2 := by omega
              have h2 : 2 * ((p:ℕ) + 1) ≤ 2 * Pp := Nat.mul_le_mul_left 2 hp1
              have h4 : 2 * Pp ≤ P + 1 := by
                calc 2 * Pp = Pp * 2 := Nat.mul_comm 2 Pp
                  _ ≤ P + 1 := Nat.div_mul_le_self (P + 1) 2
              omega⟩) + b1 i
          = W1 i (0:Fin 2) * ((∑ ip : Fin mpre, Wpre 0 ip *
                x (col p ⟨((0:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((0:Fin 2), ip)⟩)) + bpre 0)
            + W1 i (1:Fin 2) * ((∑ ip : Fin mpre, Wpre 0 ip *
                x (col p ⟨((1:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((1:Fin 2), ip)⟩)) + bpre 0)
            + b1 i := by
        have hz : ((0 : Fin 2) : ℕ) = 0 := by simp
        have ho : ((1 : Fin 2) : ℕ) = 1 := by simp
        rw [Fin.sum_univ_two]
        simp only [v]
        rw [dif_pos (show 2 * (p:ℕ) + ((0:Fin 2):ℕ) < P from by rw [hz]; omega)]
        rw [dif_pos (show 2 * (p:ℕ) + ((1:Fin 2):ℕ) < P from by rw [ho]; omega)]
        have e0 : (∑ ip : Fin mpre,
              Wpre 0 ip * x (⟨(2 * (p:ℕ) + ((0:Fin 2):ℕ)) * mpre + (ip:ℕ), hcolv'' (0:Fin 2) ip⟩ : Fin (P * mpre + 1)))
            = ∑ ip : Fin mpre,
              Wpre 0 ip * x (col p ⟨((0:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((0:Fin 2), ip)⟩) := by
          refine Finset.sum_congr rfl (fun ip _ => ?_)
          rw [hxarg (0:Fin 2) ip]
        have e1 : (∑ ip : Fin mpre,
              Wpre 0 ip * x (⟨(2 * (p:ℕ) + ((1:Fin 2):ℕ)) * mpre + (ip:ℕ), hcolv'' (1:Fin 2) ip⟩ : Fin (P * mpre + 1)))
            = ∑ ip : Fin mpre,
              Wpre 0 ip * x (col p ⟨((1:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((1:Fin 2), ip)⟩) := by
          refine Finset.sum_congr rfl (fun ip _ => ?_)
          rw [hxarg (1:Fin 2) ip]
        rw [e0, e1]
      have hA0 : (∑ ip : Fin mpre, W1 i (0:Fin 2) * Wpre 0 ip *
            x (col p ⟨((0:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((0:Fin 2), ip)⟩))
          = W1 i (0:Fin 2) * (∑ ip : Fin mpre, Wpre 0 ip *
            x (col p ⟨((0:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((0:Fin 2), ip)⟩)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun ip _ => by ring)
      have hA1 : (∑ ip : Fin mpre, W1 i (1:Fin 2) * Wpre 0 ip *
            x (col p ⟨((1:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((1:Fin 2), ip)⟩))
          = W1 i (1:Fin 2) * (∑ ip : Fin mpre, Wpre 0 ip *
            x (col p ⟨((1:Fin 2):ℕ) * mpre + (ip:ℕ), hszlt ((1:Fin 2), ip)⟩)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun ip _ => by ring)
      have hsum2 : (∑ k : Fin 2, W1 i k) = W1 i (0:Fin 2) + W1 i (1:Fin 2) := by
        rw [Fin.sum_univ_two]
      rw [hbbR, hLsum, hLsum2, hsum2, hRHS, hA0, hA1]
      ring
  · intro x hcs
    exact absurd hcs (by omega)
  · intro I hI p
    have hprop := hL3 I hI p
    have hkey : ∀ (i j : Fin m1), (W1 i, b1 i) = -(W1 j, b1 j) →
        (Wb p i, bb p i) = -(Wb p j, bb p j) := by
      intro i j hij
      have hWt : ∀ t : Fin 2, W1 i t = -(W1 j t) := by
        intro t
        simpa using congrFun (congrArg Prod.fst hij) t
      have hbt : b1 i = -(b1 j) := by
        simpa using congrArg Prod.snd hij
      have hWsum : (∑ k : Fin 2, W1 i k) = -(∑ k : Fin 2, W1 j k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun k _ => hWt k)
      have hvalB : ∀ (g : Fin m1) (t : Fin (sz p)), (p:ℕ) + 1 = Pp → (ht : (t:ℕ) < mpre) →
          Wb p g t = W1 g 0 * Wpre 0 ⟨(t:ℕ), ht⟩ := by
        intro g t hq ht
        simp only [Wb]
        rw [dif_pos hq, dif_pos ht]
      have hvalB2 : ∀ (g : Fin m1) (t : Fin (sz p)), (p:ℕ) + 1 = Pp → ¬ ((t:ℕ) < mpre) →
          Wb p g t = W1 g 1 := by
        intro g t hq ht
        simp only [Wb]
        rw [dif_pos hq, dif_neg ht]
      have hvalR : ∀ (g : Fin m1) (t : Fin (sz p)), ¬ ((p:ℕ) + 1 = Pp) →
          Wb p g t = ∑ q : Fin 2 × Fin mpre, if q.1 * mpre + q.2 = (t:ℕ) then W1 g q.1 * Wpre 0 q.2 else 0 := by
        intro g t hq
        simp only [Wb]
        exact dif_neg hq
      have hWfun : Wb p i = -Wb p j := by
        funext t
        show Wb p i t = -(Wb p j t)
        by_cases hbp : (p:ℕ) + 1 = Pp
        · by_cases ht : (t:ℕ) < mpre
          · rw [hvalB i t hbp ht, hvalB j t hbp ht, hWt 0]
            ring
          · rw [hvalB2 i t hbp ht, hvalB2 j t hbp ht]
            exact hWt 1
        · rw [hvalR i t hbp, hvalR j t hbp, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun q _ => ?_)
          by_cases hq : q.1 * mpre + q.2 = (t:ℕ)
          · rw [if_pos hq, if_pos hq, hWt q.1]
            ring
          · rw [if_neg hq, if_neg hq]
            ring
      have hbfun : bb p i = -bb p j := by
        simp only [bb]
        by_cases hbp : (p:ℕ) + 1 = Pp
        · simp only [if_pos hbp, hWt 0, hbt]
          ring
        · simp only [if_neg hbp, hWsum, hbt]
          ring
      rw [hWfun, hbfun]
      rfl
    have hprop' : ∀ (a b : Fin m1), rowFn p a ∈ I → rowFn p b ∈ I → a ≠ b →
        (Wb p a, bb p a) ≠ -(Wb p b, bb p b) := by
      intro a b ha hb hab
      have hmem := hprop
      simp only [admissibleIdx, Finset.mem_filter, Finset.mem_powerset] at hmem
      exact hmem.2 a ⟨Finset.mem_univ a, ha⟩ b ⟨Finset.mem_univ b, hb⟩ hab
    have hgoal : ((Finset.univ : Finset (Fin m1)).filter (fun i => rowFn p i ∈ I)) ∈
        (Finset.univ : Finset (Fin m1)).powerset.filter
          (fun J => ∀ i ∈ J, ∀ j ∈ J, i ≠ j → (W1 i, b1 i) ≠ -(W1 j, b1 j)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun x _ => Finset.mem_univ x), ?_⟩
      intro i hi j hj hij heq
      exact hprop' i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij (hkey i j heq)
    exact hgoal
  · intro I0
    let r1 : ℝ := ssnpNorm (admissibleIdx W1 b1) {(Finset.univ : Finset (Fin 2))} W1
    let delta : ℝ := max 1 (opNormSpectral Wpre)
    let J0 : (q : Fin Pp) → Finset (Finset (Fin (sz q))) :=
      fun q => (Finset.univ : Finset (Fin (sz q))).powerset
    have hd0 : 0 ≤ delta := le_trans zero_le_one (le_max_left _ _)
    have hr10 : 0 ≤ max 1 r1 := le_trans zero_le_one (le_max_left _ _)
    have hg0 : 0 ≤ delta * max 1 r1 := mul_nonneg hd0 hr10
    have hA : ∀ J ∈ I0, ∀ q : Fin Pp,
        ((Finset.univ : Finset (Fin (sz q))).filter (fun i => col q i ∈ J)) ∈ J0 q :=
      fun J _ q => Finset.mem_powerset.mpr (fun x _ => Finset.mem_univ x)
    have hB : ∀ q : Fin Pp,
        ssnpNorm (admissibleIdx (Wb q) (bb q)) (J0 q) (Wb q) ≤ delta * max 1 r1 := by
      intro q
      by_cases hq : (q:ℕ) + 1 = Pp
      · have hszq : sz q = mpre + 1 := by simp only [sz]; rw [if_pos hq]
        refine statopia_math_node_2635067395_5a728194 m1 mpre (sz q) hm1 hmpre hszq
          Wpre bpre W1 b1 (Wb q) (bb q) ?_ ?_
        · funext i j
          simp only [Wb]
          rw [dif_pos hq]
          by_cases hj : (j:ℕ) < mpre
          · rw [dif_pos hj]
            have hjne : (j:ℕ) ≠ mpre := by omega
            rw [Fin.sum_univ_two]
            simp [hj, hjne]
          · rw [dif_neg hj]
            have hjm : (j:ℕ) = mpre := by have := j.isLt; omega
            rw [Fin.sum_univ_two]
            simp [hj, hjm]
        · have h0eq : ((0 : Fin 2)) = ⟨0, by omega⟩ := Fin.ext (by simp)
          funext i
          simp only [bb]
          rw [if_pos hq, h0eq]
      · have hszq : sz q = 2 * mpre := by simp only [sz]; rw [if_neg hq]
        have hopNorm_comp : ∀ {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']
            (e : κ' ≃ κ) (A : Matrix ι κ ℝ),
            opNormSpectral (A.submatrix id e) = opNormSpectral A := by
          intro ι κ κ' _ _ _ e A
          have hcomp : ∀ (i : ι) (x : κ' → ℝ),
              (∑ j : κ', (A.submatrix id e) i j * x j) = ∑ k : κ, A i k * x (e.symm k) := by
            intro i x
            rw [show (∑ j : κ', (A.submatrix id e) i j * x j)
                  = ∑ j : κ', A i (e j) * x (e.symm (e j)) from
                Finset.sum_congr rfl (fun j _ => by
                  rw [show (A.submatrix id e) i j = A i (e j) from rfl,
                    Equiv.symm_apply_apply])]
            exact Equiv.sum_comp e (fun k : κ => A i k * x (e.symm k))
          have hcomp2 : ∀ (i : ι) (x : κ → ℝ),
              (∑ j : κ', (A.submatrix id e) i j * x (e j)) = ∑ k : κ, A i k * x k := by
            intro i x
            rw [show (∑ j : κ', (A.submatrix id e) i j * x (e j))
                  = ∑ j : κ', A i (e j) * x (e j) from
                Finset.sum_congr rfl (fun j _ => by
                  rw [show (A.submatrix id e) i j = A i (e j) from rfl])]
            exact Equiv.sum_comp e (fun k : κ => A i k * x k)
          simp only [opNormSpectral]
          refine congrArg sSup ?_
          ext c
          constructor
          · rintro ⟨x, hx1, hxc⟩
            refine ⟨fun k => x (e.symm k), ?_, ?_⟩
            · have h : (∑ k : κ, x (e.symm k) ^ 2) = ∑ z : κ', x z ^ 2 :=
                Equiv.sum_comp e.symm (fun z : κ' => x z ^ 2)
              rw [h, hx1]
            · rw [hxc]
              congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_)
              congr 1
              exact hcomp i x
          · rintro ⟨x, hx1, hxc⟩
            refine ⟨fun j => x (e j), ?_, ?_⟩
            · have h : (∑ j : κ', x (e j) ^ 2) = ∑ z : κ, x z ^ 2 :=
                Equiv.sum_comp e (fun z : κ => x z ^ 2)
              rw [h, hx1]
            · rw [hxc]
              congr 1
              refine Finset.sum_congr rfl (fun i _ => ?_)
              congr 1
              exact (hcomp2 i x).symm
        have hadm_comp : ∀ {n n' : ℕ} (e : Fin n' ≃ Fin n) (M : Matrix (Fin m1) (Fin n) ℝ)
            (b : Fin m1 → ℝ), admissibleIdx (M.submatrix id e) b = admissibleIdx M b := by
          intro n n' e M b
          have hiff : ∀ (i j : Fin m1),
              ((M.submatrix id e) i, b i) = -((M.submatrix id e) j, b j) ↔
                (M i, b i) = -(M j, b j) := by
            intro i j
            have hrow : ((fun c : Fin n' => M i (e c)) = -(fun c : Fin n' => M j (e c)))
                ↔ (M i = -(M j)) := by
              constructor
              · intro h
                funext k
                have hk : M i (e (e.symm k)) = -(M j (e (e.symm k))) := congrFun h (e.symm k)
                rw [Equiv.apply_symm_apply] at hk
                exact hk
              · intro h
                funext c
                exact congrFun h (e c)
            constructor
            · intro h
              have hfst : ((fun c : Fin n' => M i (e c)) = -(fun c : Fin n' => M j (e c))) :=
                congrArg Prod.fst h
              have hsnd : b i = -(b j) := congrArg Prod.snd h
              refine Prod.ext ?_ hsnd
              exact hrow.mp hfst
            · intro h
              have hfst : M i = -(M j) := congrArg Prod.fst h
              have hsnd : b i = -(b j) := congrArg Prod.snd h
              refine Prod.ext ?_ hsnd
              exact hrow.mpr hfst
          simp only [admissibleIdx]
          refine Finset.ext (fun I => ?_)
          simp only [Finset.mem_filter, Finset.mem_powerset]
          constructor
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun i hi j hj hij heq => h2 i hi j hj hij ((hiff i j).mpr heq)⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1, fun i hi j hj hij heq => h2 i hi j hj hij ((hiff i j).mp heq)⟩
        let Ki : Fin (2 * mpre) → Fin 2 × Fin mpre :=
          fun j => (finProdFinEquiv (m := 2) (n := mpre)).symm j
        let Wn : Matrix (Fin m1) (Fin (2 * mpre)) ℝ :=
          fun i j => ∑ k : Fin 2, W1 i k * (if (Ki j).1 = k then Wpre 0 (Ki j).2 else 0)
        let bW : Fin m1 → ℝ := fun i => (∑ k : Fin 2, W1 i k) * bpre 0 + b1 i
        have hbbW : bb q = bW := by
          funext i
          simp only [bb, bW]
          rw [if_neg hq]
        have hKi_col : ∀ (i : Fin m1) (j : Fin (2 * mpre)),
            Wn i j = W1 i (Ki j).1 * Wpre 0 (Ki j).2 := by
          intro i j
          simp only [Wn]
          rw [show (∑ k : Fin 2, W1 i k * (if (Ki j).1 = k then Wpre 0 (Ki j).2 else (0:ℝ)))
              = ∑ k : Fin 2, (if (Ki j).1 = k then (1:ℝ) else 0)
                  * (W1 i k * Wpre 0 (Ki j).2) from
            Finset.sum_congr rfl (fun k _ => by
              by_cases hc : (Ki j).1 = k
              · rw [if_pos hc, if_pos hc]; ring
              · rw [if_neg hc, if_neg hc]; ring)]
          rw [Finset.sum_boole_mul]
          simp
        have hltφ : ∀ p : Fin 2 × Fin mpre, p.1 * mpre + p.2 < sz q := by
          intro p
          have h1 : (p.1:ℕ) < 2 := p.1.isLt
          have h2 : (p.2:ℕ) < mpre := p.2.isLt
          have h4 : p.1 * mpre + p.2 < p.1 * mpre + mpre := Nat.add_lt_add_left h2 _
          have h5 : p.1 * mpre + mpre = ((p.1:ℕ) + 1) * mpre := (Nat.succ_mul _ _).symm
          have h6 : ((p.1:ℕ) + 1) * mpre ≤ 2 * mpre := Nat.mul_le_mul_right mpre (by omega)
          have h7 : p.1 * mpre + p.2 < 2 * mpre := by omega
          omega
        have hψlt1 : ∀ j : Fin (sz q), (j:ℕ) / mpre < 2 := by
          intro j
          have hdm : ((j:ℕ) / mpre) * mpre + (j:ℕ) % mpre = (j:ℕ) := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (j:ℕ) mpre
          have hr : (j:ℕ) % mpre < mpre := Nat.mod_lt _ (by omega)
          have hj : (j:ℕ) < 2 * mpre := by omega
          by_contra hc
          have h2 : 2 ≤ (j:ℕ) / mpre := by omega
          have h3 : 2 * mpre ≤ ((j:ℕ) / mpre) * mpre := Nat.mul_le_mul_right mpre h2
          omega
        have hψlt2 : ∀ j : Fin (sz q), (j:ℕ) % mpre < mpre := fun j => Nat.mod_lt _ (by omega)
        let φ : Fin 2 × Fin mpre → Fin (sz q) := fun p => ⟨p.1 * mpre + p.2, hltφ p⟩
        let ψ : Fin (sz q) → Fin 2 × Fin mpre :=
          fun j => (⟨(j:ℕ) / mpre, hψlt1 j⟩, ⟨(j:ℕ) % mpre, hψlt2 j⟩)
        have hφψ : ∀ j : Fin (sz q), φ (ψ j) = j := by
          intro j
          have hdm : ((j:ℕ) / mpre) * mpre + (j:ℕ) % mpre = (j:ℕ) := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (j:ℕ) mpre
          exact Fin.ext hdm
        have hψφ : ∀ p : Fin 2 × Fin mpre, ψ (φ p) = p := by
          intro p
          have hdm : ((p.1 * mpre + p.2) / mpre) * mpre + (p.1 * mpre + p.2) % mpre
              = (p.1 * mpre + p.2) := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod (p.1 * mpre + p.2) mpre
          have hr : (p.1 * mpre + p.2) % mpre < mpre := Nat.mod_lt _ (by omega)
          have hb : (p.2:ℕ) < mpre := p.2.isLt
          have hdv : ((p.1 * mpre + p.2) / mpre) = (p.1:ℕ) := by
            rcases Nat.lt_trichotomy ((p.1 * mpre + p.2) / mpre) (p.1:ℕ) with h | h | h
            · exfalso
              have h1 : (((p.1 * mpre + p.2) / mpre) + 1) * mpre ≤ p.1 * mpre :=
                Nat.mul_le_mul_right mpre (by omega)
              have h2 : (((p.1 * mpre + p.2) / mpre) + 1) * mpre
                  = ((p.1 * mpre + p.2) / mpre) * mpre + mpre := by ring
              omega
            · exact h
            · exfalso
              have h1 : ((p.1:ℕ) + 1) * mpre ≤ ((p.1 * mpre + p.2) / mpre) * mpre :=
                Nat.mul_le_mul_right mpre (by omega)
              have h2 : ((p.1:ℕ) + 1) * mpre = p.1 * mpre + mpre := by ring
              omega
          have hmd : (p.1 * mpre + p.2) % mpre = (p.2:ℕ) := by
            rw [hdv] at hdm
            exact Nat.add_left_cancel hdm
          exact Prod.ext (Fin.ext hdv) (Fin.ext hmd)
        let σe : Fin 2 × Fin mpre ≃ Fin (sz q) := ⟨φ, ψ, hψφ, hφψ⟩
        let τ : Fin (sz q) ≃ Fin (2 * mpre) :=
          σe.symm.trans (finProdFinEquiv (m := 2) (n := mpre))
        have hKiτ : ∀ j : Fin (sz q), Ki (τ j) = ψ j := by
          intro j
          exact Equiv.symm_apply_apply (finProdFinEquiv (m := 2) (n := mpre)) (ψ j)
        have hpair_inj : ∀ p p' : Fin 2 × Fin mpre,
            p.1 * mpre + p.2 = p'.1 * mpre + p'.2 → p = p' := by
          intro p p' hp
          have h1 : (p.1:ℕ) < 2 := p.1.isLt
          have h1' : (p'.1:ℕ) < 2 := p'.1.isLt
          have h2 : (p.2:ℕ) < mpre := p.2.isLt
          have h2' : (p'.2:ℕ) < mpre := p'.2.isLt
          have hp1 : (p.1:ℕ) = (p'.1:ℕ) := by
            rcases Nat.lt_trichotomy (p.1:ℕ) (p'.1:ℕ) with h | h | h
            · exfalso
              have ha : ((p.1:ℕ) + 1) * mpre ≤ p'.1 * mpre :=
                Nat.mul_le_mul_right mpre (by omega)
              have hb : ((p.1:ℕ) + 1) * mpre = p.1 * mpre + mpre := by ring
              omega
            · exact h
            · exfalso
              have ha : ((p'.1:ℕ) + 1) * mpre ≤ p.1 * mpre :=
                Nat.mul_le_mul_right mpre (by omega)
              have hb : ((p'.1:ℕ) + 1) * mpre = p'.1 * mpre + mpre := by ring
              omega
          have hp2 : (p.2:ℕ) = (p'.2:ℕ) := by
            rw [hp1] at hp
            exact Nat.add_left_cancel hp
          exact Prod.ext (Fin.ext hp1) (Fin.ext hp2)
        have hWb_col : ∀ (i : Fin m1) (j : Fin (sz q)),
            Wb q i j = W1 i (ψ j).1 * Wpre 0 (ψ j).2 := by
          intro i j
          have hWbR : Wb q i j = ∑ p : Fin 2 × Fin mpre,
              if p.1 * mpre + p.2 = (j:ℕ) then W1 i p.1 * Wpre 0 p.2 else 0 := by
            simp only [Wb]; exact dif_neg hq
          rw [hWbR]
          rw [show (∑ p : Fin 2 × Fin mpre,
                if p.1 * mpre + p.2 = (j:ℕ) then W1 i p.1 * Wpre 0 p.2 else (0:ℝ))
              = ∑ p : Fin 2 × Fin mpre,
                  (if ψ j = p then (1:ℝ) else 0) * (W1 i p.1 * Wpre 0 p.2) from
            Finset.sum_congr rfl (fun p _ => by
              have hiff : (p.1 * mpre + p.2 = (j:ℕ)) ↔ (ψ j = p) := by
                constructor
                · intro hp'
                  have h1 : φ p = j := Fin.ext hp'
                  have h2 : ψ (φ p) = ψ j := by rw [h1]
                  rw [hψφ] at h2
                  exact h2.symm
                · intro hp'
                  have h1 : φ (ψ j) = φ p := by rw [hp']
                  rw [hφψ] at h1
                  exact (congrArg (fun t : Fin (sz q) => (t:ℕ)) h1).symm
              by_cases hc : p.1 * mpre + p.2 = (j:ℕ)
              · rw [if_pos hc, if_pos (hiff.mp hc)]; ring
              · rw [if_neg hc, if_neg (fun hh => hc (hiff.mpr hh))]; ring)]
          rw [Finset.sum_boole_mul]
          simp
        have hWbW : Wb q = Wn.submatrix id (fun j => τ j) := by
          funext i j
          rw [hWb_col i j]
          show W1 i (ψ j).1 * Wpre 0 (ψ j).2 = Wn i (τ j)
          rw [hKi_col i (τ j), hKiτ j]
        have hnode : ssnpNorm (admissibleIdx Wn bW)
            ((Finset.univ : Finset (Fin (2 * mpre))).powerset) Wn ≤ delta * max 1 r1 :=
          statopia_math_node_753092841_87e305e5 m1 mpre hm1 hmpre Wpre bpre W1 b1
        let himg_equiv : ∀ {n n' : ℕ} (e : Fin n' ≃ Fin n) (J : Finset (Fin n')),
            ↥J ≃ ↥(J.image e) :=
          fun {n n'} e J =>
          { toFun := fun j => ⟨e ↑j, Finset.mem_image.mpr ⟨↑j, j.2, rfl⟩⟩

            invFun := fun j' => ⟨e.symm ↑j', by
              obtain ⟨a, ha, hja⟩ := Finset.mem_image.mp j'.2
              rw [← hja, Equiv.symm_apply_apply]
              exact ha⟩
            left_inv := fun j => Subtype.ext (Equiv.symm_apply_apply e ↑j)
            right_inv := fun j' => Subtype.ext (Equiv.apply_symm_apply e ↑j') }
        have hssnp_comp : ∀ {n n' : ℕ} (e : Fin n' ≃ Fin n) (M : Matrix (Fin m1) (Fin n) ℝ)
            (b : Fin m1 → ℝ),
            ssnpNorm (admissibleIdx (M.submatrix id e) b)
                ((Finset.univ : Finset (Fin n')).powerset) (M.submatrix id e)
              = ssnpNorm (admissibleIdx M b) ((Finset.univ : Finset (Fin n)).powerset) M := by
          intro n n' e M b
          simp only [ssnpNorm]
          refine csSup_eq_csSup_of_forall_exists_le ?_ ?_
          · rintro c ⟨I, hI, J, hJ, rfl⟩
            refine ⟨opNormSpectral (M.submatrix (fun i : ↥I => (i : Fin m1))
              (fun j : ↥(J.image e) => (j : Fin n))), ?_, ?_⟩
            · exact ⟨I, (hadm_comp e M b) ▸ hI, J.image e,
                Finset.mem_powerset.mpr (fun x _ => Finset.mem_univ x), rfl⟩
            · have hE : opNormSpectral ((M.submatrix id e).submatrix (fun i : ↥I => (i : Fin m1))
                  (fun j : ↥J => (j : Fin n')))
                  = opNormSpectral (M.submatrix (fun i : ↥I => (i : Fin m1))
                      (fun j : ↥(J.image e) => (j : Fin n))) := by
                rw [show (M.submatrix id e).submatrix (fun i : ↥I => (i : Fin m1))
                      (fun j : ↥J => (j : Fin n'))
                    = (M.submatrix (fun i : ↥I => (i : Fin m1))
                        (fun j : ↥(J.image e) => (j : Fin n))).submatrix id (himg_equiv e J) from
                  by funext i j; rfl]
                exact hopNorm_comp (himg_equiv e J) _
              rw [hE]
          · rintro c ⟨I, hI, J, hJ, rfl⟩
            refine ⟨opNormSpectral ((M.submatrix id e).submatrix (fun i : ↥I => (i : Fin m1))
              (fun j : ↥(J.image e.symm) => (j : Fin n'))), ?_, ?_⟩
            · exact ⟨I, (hadm_comp e M b).symm ▸ hI, J.image e.symm,
                Finset.mem_powerset.mpr (fun x _ => Finset.mem_univ x), rfl⟩
            · have hE : opNormSpectral ((M.submatrix id e).submatrix (fun i : ↥I => (i : Fin m1))
                  (fun j : ↥(J.image e.symm) => (j : Fin n')))
                  = opNormSpectral (M.submatrix (fun i : ↥I => (i : Fin m1))
                      (fun j : ↥J => (j : Fin n))) := by
                rw [show (M.submatrix id e).submatrix (fun i : ↥I => (i : Fin m1))
                      (fun j : ↥(J.image e.symm) => (j : Fin n'))
                    = (M.submatrix (fun i : ↥I => (i : Fin m1))
                        (fun j : ↥J => (j : Fin n))).submatrix id
                          ((himg_equiv e.symm J).symm) from rfl]
                exact hopNorm_comp ((himg_equiv e.symm J).symm) _
              rw [hE]
        have htrans : ssnpNorm (admissibleIdx (Wb q) (bb q)) (J0 q) (Wb q)
            = ssnpNorm (admissibleIdx Wn bW)
                ((Finset.univ : Finset (Fin (2 * mpre))).powerset) Wn := by
          rw [hWbW, hbbW]
          exact hssnp_comp τ Wn bW
        rw [htrans]
        exact hnode
    have hC : ∀ J ∈ I0,
        opNormSpectral (Lext.submatrix (fun e : Fin cp => e)
          (fun j : ↥J => (j : Fin (P * mpre + 1)))) ≤ delta := by
      intro J hJ
      haveI : IsEmpty (Fin cp) := ⟨fun i => by have h := i.isLt; omega⟩
      refine Real.sSup_le ?_ hd0
      intro c hc
      obtain ⟨x, -, hxc⟩ := hc
      rw [hxc]
      have h0 : (∑ i : Fin cp,
          (∑ j : ↥J,
            (Lext.submatrix (fun e : Fin cp => e)
              (fun j : ↥J => (j : Fin (P * mpre + 1)))) i j * x j) ^ 2) = 0 := by
        simp
      rw [h0, Real.sqrt_zero]
      exact hd0
    have hmain := hL4 I0 J0 (delta * max 1 r1) delta hg0 hd0 hA hB hC
    rw [one_mul] at hmain
    refine le_trans hmain ?_
    have hgam : delta ≤ delta * max 1 r1 := by
      have h1 : (1:ℝ) ≤ max 1 r1 := le_max_left _ _
      calc delta = delta * 1 := (mul_one delta).symm
        _ ≤ delta * max 1 r1 := mul_le_mul_of_nonneg_left h1 hd0
    exact max_le hgam (le_refl (delta * max 1 r1))
  /- @proof-region region.target-node.session.8649e58284c30bad end -/

end Statlib.Imported

