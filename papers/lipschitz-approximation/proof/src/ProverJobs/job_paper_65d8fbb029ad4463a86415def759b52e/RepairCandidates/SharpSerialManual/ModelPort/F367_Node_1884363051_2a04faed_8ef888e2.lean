import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_387de9b3c1e94973a7f5
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ExternalNodes.Node_9ca1bdff0467425a8ba0
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_1161197228_7236181c_8bacefc6
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_1709382442_6a66eba4_4d00e19c
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_19770753_f6ded2e0_a7c4b8ad
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_343485839_6614ffcf_1652f0f4
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.RepairCandidates.SharpSerialManual.ModelPort.F367_Node_728112388_4997a1bc_92c55b76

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
theorem sharp_statopia_math_node_1884363051_2a04faed : ∀ (d D : ℕ) (w : ℕ → ℕ) (Θ : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet d D w)
    (hD : 1 ≤ D) (hwout : w (D + 1) = 1)
    (Γ a : ℝ) (hΓ : 0 < Γ) (ha : 0 < a) (hBal : Θ.Balanced Γ)
    (wa : ℕ → ℕ)
    (hwa0 : wa 0 = w 0 + 1)
    (hwamid : ∀ k : ℕ, 1 ≤ k → k ≤ D → wa k = w k + (w 0 + 1))
    (hwatop : ∀ k : ℕ, D + 1 ≤ k → wa k = w 0 + 1)
    (Θa : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.ReluNet (w 0 + 1) (D + 1) wa)
    (e0 : Fin (wa 0) ≃ (Fin 1 ⊕ Fin (w 0)))
    (elvl : (k : ℕ) → 1 ≤ k → k ≤ D →
      Fin (wa k) ≃ ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w k)))
    (eTop : Fin (wa (D + 1)) ≃ (Fin 1 ⊕ Fin (w 0)))
    (eTop2 : Fin (wa (D + 2)) ≃ (Fin 1 ⊕ Fin (w 0)))
    (lam : ℕ → ℝ)
    (hlam : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ D → 0 < lam k)
    (hW0 : ∀ (i : Fin (wa 1)) (j : Fin (wa 0)),
      Θa.W ⟨0, by omega⟩ i j =
        (match elvl 1 (le_refl 1) hD i, e0 j with
         | Sum.inl (Sum.inl u), Sum.inl u' => if u = u' then 1 else 0
         | Sum.inl (Sum.inl _), Sum.inr _ => 0
         | Sum.inl (Sum.inr _), Sum.inl _ => 0
         | Sum.inl (Sum.inr r), Sum.inr s => if r = s then 1 else 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr t, Sum.inr s => Real.sqrt a * Θ.W ⟨0, Nat.succ_pos D⟩ t s))
    (hb0 : ∀ (i : Fin (wa 1)),
      Θa.b ⟨0, by omega⟩ i =
        (match elvl 1 (le_refl 1) hD i with
         | Sum.inl _ => 0
         | Sum.inr t => Real.sqrt a * Θ.b ⟨0, Nat.succ_pos D⟩ t))
    (hWmid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ D)
      (i : Fin (wa (k + 1))) (j : Fin (wa k)),
      Θa.W ⟨k, by omega⟩ i j =
        (match elvl (k + 1) (by omega) hk2 i, elvl k hk1 (by omega) j with
         | Sum.inl (Sum.inl _), Sum.inl (Sum.inl _) => 1
         | Sum.inl (Sum.inl _), Sum.inl (Sum.inr _) => 0
         | Sum.inl (Sum.inl _), Sum.inr _ => 0
         | Sum.inl (Sum.inr _), Sum.inl (Sum.inl _) => 0
         | Sum.inl (Sum.inr r), Sum.inl (Sum.inr s) => if r = s then 1 else 0
         | Sum.inl (Sum.inr _), Sum.inr _ => 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr t, Sum.inr s => Θ.W ⟨k, by omega⟩ t s))
    (hbmid : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k + 1 ≤ D) (i : Fin (wa (k + 1))),
      Θa.b ⟨k, by omega⟩ i =
        (match elvl (k + 1) (by omega) hk2 i with
         | Sum.inl _ => 0
         | Sum.inr t => lam k * Θ.b ⟨k, by omega⟩ t))
    (hWD : ∀ (i : Fin (wa (D + 1))) (j : Fin (wa D)),
      Θa.W ⟨D, by omega⟩ i j =
        (match eTop i, elvl D hD le_rfl j with
         | Sum.inl _, Sum.inl (Sum.inl _) => 1 / Real.sqrt (1 + a * Γ)
         | Sum.inl _, Sum.inl (Sum.inr _) => 0
         | Sum.inl _, Sum.inr s =>
             (1 / Real.sqrt (1 + a * Γ)) * Real.sqrt a *
               Θ.W ⟨D, Nat.lt_succ_self D⟩
                 ⟨0, by rw [hwout]; exact Nat.one_pos⟩ s
         | Sum.inr _, Sum.inl (Sum.inl _) => 0
         | Sum.inr r, Sum.inl (Sum.inr s) => if r = s then 1 else 0
         | Sum.inr _, Sum.inr _ => 0))
    (hbD : ∀ (i : Fin (wa (D + 1))) (r : Fin (w 0)),
      eTop i = Sum.inr r → Θa.b ⟨D, by omega⟩ i = 0)
    (hWD1 : ∀ (i : Fin (wa (D + 2))) (j : Fin (wa (D + 1))),
      Θa.W ⟨D + 1, by omega⟩ i j =
        (match eTop2 i, eTop j with
         | Sum.inl _, Sum.inl _ => Real.sqrt (1 + a * Γ)
         | Sum.inl _, Sum.inr _ => 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr r, Sum.inr s => if r = s then 1 else 0))
    (hbD1 : ∀ (i : Fin (wa (D + 2))), Θa.b ⟨D + 1, by omega⟩ i = 0),

    Θa.Balanced (1 + a * Γ) := by
  /- @proof-region region.native.F367_Node_1884363051_2a04faed_8ef888e2 begin -/
  intro d D w Theta hD hwout Gamma a hGamma ha hBal wa hwa0 hwamid hwahi Thetaa e0 elvl eTop eTop2
    lam hlam hW0 hb0 hWmid hbmid hWD hbD hWD1 hbD1
  have hG0 : (0 : ℝ) ≤ 1 + a * Gamma := by positivity
  have hfnn : (0 : ℝ) ≤ Real.sqrt (1 + a * Gamma) := Real.sqrt_nonneg _
  have hBD0 : ∀ (R : Finset (Fin (w 1))),
      R ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨0, Nat.succ_pos D⟩) (Theta.b ⟨0, Nat.succ_pos D⟩) →
      PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm ((Theta.W ⟨0, Nat.succ_pos D⟩).submatrix
        (Subtype.val : ↥R → Fin (w (0 + 1)))
        (Subtype.val : ↥(Finset.univ : Finset (Fin (w 0))) → Fin (w 0))) ≤ Real.sqrt Gamma := by
    intro R hR
    have hdep := sharp_statopia_math_node_728112388_4997a1bc (Theta.W ⟨0, Nat.succ_pos D⟩)
      (Theta.b ⟨0, Nat.succ_pos D⟩) (Theta.levelIdx ⟨0, Nat.succ_pos D⟩)
    have hJ0 : (Finset.univ : Finset (Fin (w 0))) ∈ Theta.levelIdx ⟨0, Nat.succ_pos D⟩ :=
      Set.mem_singleton _
    exact (hdep.2.2.2.2 R hR Finset.univ hJ0).trans hBal.1
  set p0r : Fin (wa 1) ≃ ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w 1)) := elvl 1 (le_refl 1) hD with hp0r
  set p0c : Fin (wa 0) ≃ (Fin 1 ⊕ Fin (w 0)) := e0 with hp0c
  set pEr : Fin (wa (D + 2)) ≃ (Fin 1 ⊕ Fin (w 0)) := eTop2 with hpEr
  set pEc : Fin (wa (D + 1)) ≃ (Fin 1 ⊕ Fin (w 0)) := eTop with hpEc
  have hW0 : ∀ (i : Fin (wa 1)) (j : Fin (wa 0)),
      Thetaa.W ⟨0, by omega⟩ i j =
        (match p0r i, p0c j with
         | Sum.inl (Sum.inl u), Sum.inl u' => if u = u' then 1 else 0
         | Sum.inl (Sum.inl _), Sum.inr _ => 0
         | Sum.inl (Sum.inr _), Sum.inl _ => 0
         | Sum.inl (Sum.inr r), Sum.inr s => if r = s then 1 else 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr t, Sum.inr s => Real.sqrt a * Theta.W ⟨0, Nat.succ_pos D⟩ t s) := by
    intro i j
    simpa only [hp0r, hp0c] using hW0 i j
  have hb0 : ∀ (i : Fin (wa 1)),
      Thetaa.b ⟨0, by omega⟩ i =
        (match p0r i with
         | Sum.inl _ => 0
         | Sum.inr t => Real.sqrt a * Theta.b ⟨0, Nat.succ_pos D⟩ t) := by
    intro i
    simpa only [hp0r] using hb0 i
  have hWE : ∀ (i : Fin (wa (D + 2))) (j : Fin (wa (D + 1))),
      Thetaa.W ⟨D + 1, by omega⟩ i j =
        (match pEr i, pEc j with
         | Sum.inl _, Sum.inl _ => Real.sqrt (1 + a * Gamma)
         | Sum.inl _, Sum.inr _ => 0
         | Sum.inr _, Sum.inl _ => 0
         | Sum.inr r, Sum.inr s => if r = s then 1 else 0) := by
    intro i j
    simpa only [hpEr, hpEc] using hWD1 i j
  have htransp : ∀ (m : ℕ) (hm : m + 1 ≤ D) (J : Finset (Fin (wa (m + 1)))),
      J ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Thetaa.W ⟨m, by omega⟩) (Thetaa.b ⟨m, by omega⟩) →
      (Finset.univ.filter (fun t : Fin (w (m + 1)) =>
          ∃ j ∈ J, elvl (m + 1) (by omega) hm j = Sum.inr t))
        ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨m, by omega⟩) (Theta.b ⟨m, by omega⟩) := by
    intro m hm J hJ t1 ht1 t2 ht2 hne hopp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    obtain ⟨j1, hj1, he1⟩ := ht1
    obtain ⟨j2, hj2, he2⟩ := ht2
    have hjne : j1 ≠ j2 := by
      rintro rfl
      exact hne (by
        have h2 : (Sum.inr t1 : ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w (m + 1)))) = Sum.inr t2 :=
          he1.symm.trans he2
        simpa using h2)
    have hWopp : ∀ s : Fin (w m),
        Theta.W ⟨m, by omega⟩ t1 s = -Theta.W ⟨m, by omega⟩ t2 s := by
      intro s
      simpa using congrFun (congrArg Prod.fst hopp) s
    have hbopp : Theta.b ⟨m, by omega⟩ t1 = -Theta.b ⟨m, by omega⟩ t2 := by
      simpa using congrArg Prod.snd hopp
    rcases m with _ | m'
    · have he1' : p0r j1 = Sum.inr t1 := by rw [hp0r]; exact he1
      have he2' : p0r j2 = Sum.inr t2 := by rw [hp0r]; exact he2
      have hrow : ∀ col : Fin (wa 0),
          Thetaa.W ⟨0, by omega⟩ j1 col = -Thetaa.W ⟨0, by omega⟩ j2 col := by
        intro col
        rw [hW0 j1 col, hW0 j2 col, he1', he2']
        rcases hc : p0c col with c | s
        · simp [hc]
        · simp only [hWopp s]
          ring
      have hbias : Thetaa.b ⟨0, by omega⟩ j1 = -Thetaa.b ⟨0, by omega⟩ j2 := by
        rw [hb0 j1, hb0 j2, he1', he2']
        simp only [hbopp]
        ring
      exact hJ j1 hj1 j2 hj2 hjne (Prod.ext (funext hrow) hbias)
    · have hrow : ∀ col : Fin (wa (m' + 1)),
          Thetaa.W ⟨m' + 1, by omega⟩ j1 col = -Thetaa.W ⟨m' + 1, by omega⟩ j2 col := by
        intro col
        rw [hWmid (m' + 1) (by omega) hm j1 col, hWmid (m' + 1) (by omega) hm j2 col,
          he1, he2]
        rcases hc : elvl (m' + 1) (by omega) (by omega) col with c | s
        · simp [hc]
        · simp only [hWopp s]
      have hbias : Thetaa.b ⟨m' + 1, by omega⟩ j1 = -Thetaa.b ⟨m' + 1, by omega⟩ j2 := by
        rw [hbmid (m' + 1) (by omega) hm j1, hbmid (m' + 1) (by omega) hm j2, he1, he2]
        simp only [hbopp]
        ring
      exact hJ j1 hj1 j2 hj2 hjne (Prod.ext (funext hrow) hbias)


  refine ⟨?_, ?_, ?_⟩
  · classical
    refine Real.sSup_le ?_ hfnn
    rintro r ⟨I, hI, J, hJ, rfl⟩
    obtain rfl : J = Finset.univ := by simpa [levelIdx] using hJ
    set R : Finset (Fin (w 1)) := Finset.univ.filter (fun t => ∃ i ∈ I, p0r i = Sum.inr t) with hRdef
    have hRsub : ∀ i ∈ I, ∀ t : Fin (w 1), p0r i = Sum.inr t → t ∈ R := by
      intro i hi t ht
      rw [hRdef]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, hi, ht⟩
    have hRiot : R ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨0, Nat.succ_pos D⟩) (Theta.b ⟨0, Nat.succ_pos D⟩) := by
      intro t1 ht1 t2 ht2 hne hopp
      rw [hRdef] at ht1 ht2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
      obtain ⟨i1, hi1, hp1⟩ := ht1
      obtain ⟨i2, hi2, hp2⟩ := ht2
      have hWa : ∀ s : Fin (w 0),
          Theta.W ⟨0, Nat.succ_pos D⟩ t1 s = -(Theta.W ⟨0, Nat.succ_pos D⟩ t2 s) := by
        intro s
        simpa using congrFun (congrArg Prod.fst hopp) s
      have hba : Theta.b ⟨0, Nat.succ_pos D⟩ t1 = -(Theta.b ⟨0, Nat.succ_pos D⟩ t2) := by
        simpa using congrArg Prod.snd hopp
      have hne' : i1 ≠ i2 := by
        rintro rfl
        have h2 : (Sum.inr t1 : (Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w 1)) = Sum.inr t2 :=
          hp1.symm.trans hp2
        exact hne (by simpa using h2)
      have hrow : ∀ j : Fin (wa 0),
          Thetaa.W ⟨0, by omega⟩ i1 j = -Thetaa.W ⟨0, by omega⟩ i2 j := by
        intro j
        rw [hW0 i1 j, hW0 i2 j, hp1, hp2]
        rcases hj : p0c j with b' | s
        · simp
        · simp only [hWa s]
          ring
      have hbias : Thetaa.b ⟨0, by omega⟩ i1 = -Thetaa.b ⟨0, by omega⟩ i2 := by
        rw [hb0 i1, hb0 i2, hp1, hp2]
        simp only [hba]
        ring
      exact hI i1 hi1 i2 hi2 hne' (Prod.ext (funext hrow) hbias)
    have hRlev : R ∈ Theta.levelIdx ⟨1, by omega⟩ := hRiot
    have hblock := sharp_statopia_math_node_1709382442_6a66eba4 d D w Theta hD hwout Gamma a hGamma
      ha.le hBal R hRlev
    refine le_trans ?_ hblock
    refine ContinuousLinearMap.opNorm_le_bound
      (M := PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R))
      (f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        ((Thetaa.W ⟨0, by omega⟩).submatrix (Subtype.val : ↥I → Fin (wa (0 + 1)))
          (Subtype.val : ↥(Finset.univ : Finset (Fin (wa 0))) → Fin (wa 0))))) ?_ ?_
    · exact ContinuousLinearMap.opNorm_nonneg
        (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
          (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R)))
    · intro x
      classical
      set y : Fin 1 ⊕ Fin (w 0) → ℝ := fun c => x.ofLp ⟨p0c.symm c, Finset.mem_univ _⟩ with hy
      have hleft : ∀ (i : ↥I), ¬(∃ t : Fin (w 1), p0r (i : Fin (wa 1)) = Sum.inr t) →
          ∃ c : Fin 1 ⊕ Fin (w 0), p0r (i : Fin (wa 1)) = Sum.inl c := by
        intro i h
        rcases hp : p0r (i : Fin (wa 1)) with c | t
        · exact ⟨c, rfl⟩
        · exact absurd ⟨t, hp⟩ h
      set φ : ↥I → ((Fin 1 ⊕ Fin (w 0)) ⊕ ↥R) := fun i =>
        if h : ∃ t : Fin (w 1), p0r (i : Fin (wa 1)) = Sum.inr t then
          Sum.inr ⟨Classical.choose h, hRsub i i.2 (Classical.choose h) (Classical.choose_spec h)⟩
        else Sum.inl (Classical.choose (hleft i h)) with hφdef
      have hφrow : ∀ i : ↥I, p0r (i : Fin (wa 1)) =
          (match φ i with
           | Sum.inl c => Sum.inl c
           | Sum.inr t => Sum.inr (t : Fin (w 1))) := by
        intro i
        simp only [hφdef]
        by_cases h : ∃ t : Fin (w 1), p0r (i : Fin (wa 1)) = Sum.inr t
        · rw [dif_pos h]
          exact Classical.choose_spec h
        · rw [dif_neg h]
          exact Classical.choose_spec (hleft i h)
      have hφinj : Function.Injective φ := by
        intro i1 i2 h
        have hm : (match φ i1 with
              | Sum.inl c => Sum.inl c
              | Sum.inr t => Sum.inr (t : Fin (w 1)))
            = (match φ i2 with
              | Sum.inl c => Sum.inl c
              | Sum.inr t => Sum.inr (t : Fin (w 1))) := by rw [h]
        exact Subtype.ext (p0r.injective ((hφrow i1).trans (hm.trans (hφrow i2).symm)))
      have hφinl : ∀ (i : ↥I) (c : Fin 1 ⊕ Fin (w 0)),
          p0r (i : Fin (wa 1)) = Sum.inl c → φ i = Sum.inl c := by
        intro i c hc
        have h : ¬ ∃ t : Fin (w 1), p0r (i : Fin (wa 1)) = Sum.inr t := by
          rintro ⟨t, ht⟩
          rw [hc] at ht
          cases ht
        simp only [hφdef]
        rw [dif_neg h]
        have hspec := Classical.choose_spec (hleft i h)
        simpa using (hspec.symm.trans hc)
      have hφinr : ∀ (i : ↥I) (t : Fin (w 1)) (ht : p0r (i : Fin (wa 1)) = Sum.inr t),
          φ i = Sum.inr ⟨t, hRsub i i.2 t ht⟩ := by
        intro i t ht
        have h : ∃ t : Fin (w 1), p0r (i : Fin (wa 1)) = Sum.inr t := ⟨t, ht⟩
        simp only [hφdef]
        rw [dif_pos h]
        refine congrArg Sum.inr (Subtype.ext ?_)
        have hspec := Classical.choose_spec h
        simpa using (hspec.symm.trans ht)
      let e2 : ↥(Finset.univ : Finset (Fin (wa 0))) ≃ (Fin 1 ⊕ Fin (w 0)) :=
        Equiv.ofBijective
          (fun j : ↥(Finset.univ : Finset (Fin (wa 0))) => p0c (j : Fin (wa 0)))
          ⟨fun j1 j2 h => Subtype.ext (p0c.injective h),
            fun c => ⟨⟨p0c.symm c, Finset.mem_univ _⟩, p0c.apply_symm_apply c⟩⟩
      have he2val : ∀ j : ↥(Finset.univ : Finset (Fin (wa 0))),
          (e2 j : Fin 1 ⊕ Fin (w 0)) = p0c (j : Fin (wa 0)) := fun j => rfl
      have he2symm : ∀ c : Fin 1 ⊕ Fin (w 0),
          e2.symm c = ⟨p0c.symm c, Finset.mem_univ _⟩ := by
        intro c
        refine e2.injective ?_
        rw [Equiv.apply_symm_apply]
        exact (p0c.apply_symm_apply c).symm
      set I' : Finset ((Fin 1 ⊕ Fin (w 0)) ⊕ ↥R) := Finset.univ.image φ with hI'def
      have hI'mem : ∀ r : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥R, r ∈ I' ↔ ∃ i : ↥I, φ i = r := by
        intro r
        rw [hI'def]
        constructor
        · intro h
          obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
          exact ⟨i, hi⟩
        · rintro ⟨i, hi⟩
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
      set Φ : ↥I ≃ ↥I' := Equiv.ofBijective
        (fun i : ↥I => (⟨φ i, by rw [hI'mem]; exact ⟨i, rfl⟩⟩ : ↥I'))
        ⟨fun i1 i2 h => hφinj (Subtype.ext_iff.mp h),
          fun r => by
            obtain ⟨i, hi⟩ := (hI'mem ((r : ↥I') : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥R)).mp r.2
            exact ⟨i, Subtype.ext hi⟩⟩ with hΦdef
      have hΦval : ∀ i : ↥I,
          ((Φ i : ↥I') : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥R) = φ i := by
        intro i
        rw [hΦdef]
        exact rfl
      have hNmat : (Thetaa.W ⟨0, by omega⟩).submatrix
          (Subtype.val : ↥I → Fin (wa (0 + 1)))
          (Subtype.val : ↥(Finset.univ : Finset (Fin (wa 0))) → Fin (wa 0))
          = (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R).submatrix
              (fun i : ↥I => ((Φ i : ↥I') : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥R)) ⇑e2 := by
        ext i j
        show Thetaa.W ⟨0, by omega⟩ (i : Fin (wa 1)) (j : Fin (wa 0))
          = block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R
              ((Φ i : ↥I') : (Fin 1 ⊕ Fin (w 0)) ⊕ ↥R) (e2 j)
        have h1 := hW0 (i : Fin (wa 1)) (j : Fin (wa 0))
        rw [hΦval i]
        rcases hφi : φ i with c | t
        · have hrowi : p0r (i : Fin (wa 1)) = Sum.inl c := by
            have h := hφrow i
            rw [hφi] at h
            exact h
          rw [h1, hrowi]
          rcases c with c1 | r
          · rcases hj : p0c (j : Fin (wa 0)) with d | s
            · rw [he2val j, hj]
              simp only [block1]
              have hcd : c1 = d := by
                apply Fin.ext
                have h1 := c1.isLt
                have h2 := d.isLt
                omega
              simp [hcd]
            · rw [he2val j, hj]
              first | rfl | simp only [block1]
          · rcases hj : p0c (j : Fin (wa 0)) with d | s
            · rw [he2val j, hj]
              first | rfl | simp only [block1]
            · rw [he2val j, hj]
              first | rfl | simp only [block1]
        · have hrowi : p0r (i : Fin (wa 1)) = Sum.inr (t : Fin (w 1)) := by
            have h := hφrow i
            rw [hφi] at h
            exact h
          rw [h1, hrowi]
          rcases hj : p0c (j : Fin (wa 0)) with d | s
          · rw [he2val j, hj]
            first | rfl | simp only [block1]
          · rw [he2val j, hj]
            first | rfl | simp only [block1]


      show ‖(Matrix.toEuclideanLin ((Thetaa.W ⟨0, by omega⟩).submatrix
          (Subtype.val : ↥I → Fin (wa (0 + 1)))
          (Subtype.val : ↥(Finset.univ : Finset (Fin (wa 0))) → Fin (wa 0)))) x‖
        ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R) * ‖x‖
      rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
      set M0 : Matrix ↥I' ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))) ℝ :=
        (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R).submatrix
          (Subtype.val : ↥I' → (Fin 1 ⊕ Fin (w 0)) ⊕ ↥R)
          (Subtype.val : ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))) → Fin 1 ⊕ Fin (w 0)) with hM0def
      let ζ : ↥(Finset.univ : Finset (Fin (wa 0))) ≃ ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))) :=
        { toFun := fun j => ⟨e2 j, Finset.mem_univ _⟩
          invFun := fun c => e2.symm (c : Fin 1 ⊕ Fin (w 0))
          left_inv := fun j => by
            apply Subtype.ext
            simp
          right_inv := fun c => by
            apply Subtype.ext
            simp }
      let v : ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))) → ℝ := fun c => x.ofLp (ζ.symm c)
      have hNM : (Thetaa.W ⟨0, by omega⟩).submatrix
          (Subtype.val : ↥I → Fin (wa (0 + 1)))
          (Subtype.val : ↥(Finset.univ : Finset (Fin (wa 0))) → Fin (wa 0))
          = M0.submatrix (fun i : ↥I => (Φ i : ↥I')) ⇑ζ := by
        rw [hNmat, hM0def, Matrix.submatrix_submatrix]
        rfl
      have hvec : ((Thetaa.W ⟨0, by omega⟩).submatrix
          (Subtype.val : ↥I → Fin (wa (0 + 1)))
          (Subtype.val : ↥(Finset.univ : Finset (Fin (wa 0))) → Fin (wa 0))).mulVec x.ofLp
          = (M0.mulVec v) ∘ (fun i : ↥I => (Φ i : ↥I')) := by
        rw [hNM, Matrix.submatrix_mulVec_equiv]
        rfl
      have hvnorm : ‖(WithLp.toLp 2 v :
            EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))))‖ = ‖x‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp only [WithLp.ofLp_toLp]
        congr 1
        exact Equiv.sum_comp ζ.symm (fun j => ‖x.ofLp j‖ ^ 2)
      have hvnormΦ : ‖(WithLp.toLp 2 ((M0.mulVec v) ∘ (fun i : ↥I => (Φ i : ↥I'))) :
            EuclideanSpace ℝ ↥I)‖ = ‖(WithLp.toLp 2 (M0.mulVec v) : EuclideanSpace ℝ ↥I')‖ := by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        simp only [WithLp.ofLp_toLp, Function.comp_apply]
        congr 1
        exact Equiv.sum_comp Φ (fun r : ↥I' => ‖(M0.mulVec v) r‖ ^ 2)
      have hop : ‖(WithLp.toLp 2 (M0.mulVec v) : EuclideanSpace ℝ ↥I')‖ ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M0 * ‖x‖ := by
        calc ‖WithLp.toLp 2 (M0.mulVec v)‖
            = ‖(Matrix.toEuclideanLin M0)
                (WithLp.toLp 2 v :
                  EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))))‖ := by
              rw [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp]
            _ = ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M0))
                (WithLp.toLp 2 v :
                  EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))))‖ := rfl
            _ ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M0 * ‖(WithLp.toLp 2 v :
                  EuclideanSpace ℝ ↥(Finset.univ : Finset (Fin 1 ⊕ Fin (w 0))))‖ :=
              ContinuousLinearMap.le_opNorm _ _
            _ = PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M0 * ‖x‖ := by rw [hvnorm]
      have hM0le : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M0 ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R) := by
        rw [hM0def]
        exact (sharp_statopia_math_node_728112388_4997a1bc
          (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R)
          (fun _ => (0 : ℝ)) Set.univ).1 I' Finset.univ
      calc ‖(WithLp.toLp 2 (((Thetaa.W ⟨0, by omega⟩).submatrix
              (Subtype.val : ↥I → Fin (wa (0 + 1)))
              (Subtype.val : ↥(Finset.univ : Finset (Fin (wa 0))) → Fin (wa 0))).mulVec x.ofLp) :
              EuclideanSpace ℝ ↥I)‖
          = ‖(WithLp.toLp 2 ((M0.mulVec v) ∘ (fun i : ↥I => (Φ i : ↥I'))) :
              EuclideanSpace ℝ ↥I)‖ := by rw [hvec]
          _ = ‖(WithLp.toLp 2 (M0.mulVec v) : EuclideanSpace ℝ ↥I')‖ := hvnormΦ
          _ ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M0 * ‖x‖ := hop
          _ ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm (block1 (w 1) (w 0) (Theta.W ⟨0, Nat.succ_pos D⟩) a R) * ‖x‖ :=
              mul_le_mul_of_nonneg_right hM0le (norm_nonneg x)
  · have hDg : (1 : ℝ) ≤ Real.sqrt (1 + a * Gamma) := by
      have h1 : (1 : ℝ) ≤ 1 + a * Gamma := by
        have hmul := mul_pos ha hGamma
        linarith
      calc (1 : ℝ) = Real.sqrt 1 := by rw [Real.sqrt_one]
        _ ≤ Real.sqrt (1 + a * Gamma) := Real.sqrt_le_sqrt h1
    exact sharp_statopia_math_node_1161197228_7236181c (w0 := w 0)
      (m := Fin (wa (D + 2))) (n := Fin (wa (D + 1)))
      (W := Thetaa.W ⟨D + 1, Nat.lt_succ_self (D + 1)⟩)
      (b := Thetaa.b ⟨D + 1, Nat.lt_succ_self (D + 1)⟩)
      (Jset := PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Thetaa.W ⟨D, by omega⟩) (Thetaa.b ⟨D, by omega⟩))
      (Dg := Real.sqrt (1 + a * Gamma)) (hDg := hDg) (σ := pEr) (τ := pEc)
      (hW := fun i j => by
        have h := hWE i j
        rcases hi : pEr i with a' | r <;> rcases hj : pEc j with b' | s <;>
          simp only [hi, hj] at h ⊢ <;> exact h)
  · intro k hk1 hk2
    refine Real.sSup_le ?_ zero_le_one
    rintro r ⟨I, hI, J, hJ, rfl⟩
    by_cases hkD : (k : ℕ) = D
    · have hD2 : D < D + 2 := by omega
      have hk : k = (⟨D, hD2⟩ : Fin (D + 2)) := Fin.ext (by simpa using hkD)
      subst hk
      set Brow : Fin (w D) → ℝ :=
        fun t => Theta.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, by rw [hwout]; exact Nat.one_pos⟩ t
        with hBrowdef
      have hBnet : ∀ J' ∈ Thetaa.levelIdx (⟨D, hD2⟩ : Fin (D + 2)),
          ∑ t : Fin (w D),
            (if t ∈ Finset.univ.filter (fun t : Fin (w D) =>
                ∃ j ∈ J', elvl D hD le_rfl j = Sum.inr t) then
              (Brow t) ^ 2
            else 0) ≤ Gamma := by
        intro J' hJ'
        obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
        set S : Finset (Fin (w (D' + 1))) := Finset.univ.filter (fun t : Fin (w (D' + 1)) =>
          ∃ j ∈ J', elvl (D' + 1) hD le_rfl j = Sum.inr t) with hSdef
        set r0 : Fin (w (D' + 1 + 1)) := ⟨0, by rw [hwout]; exact Nat.one_pos⟩ with hr0
        have hr0mem : r0 ∈ ({r0} : Finset (Fin (w (D' + 1 + 1)))) := Finset.mem_singleton_self r0
        set M : Matrix ↥({r0} : Finset (Fin (w (D' + 1 + 1)))) ↥S ℝ :=
          (Theta.W ⟨D' + 1, by omega⟩).submatrix
            (Subtype.val : ↥({r0} : Finset (Fin (w (D' + 1 + 1)))) → Fin (w (D' + 1 + 1)))
            (Subtype.val : ↥S → Fin (w (D' + 1))) with hMdef
        have hJ'' : J' ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Thetaa.W ⟨D', by omega⟩) (Thetaa.b ⟨D', by omega⟩) := hJ'
        have hSiot : S ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨D', by omega⟩) (Theta.b ⟨D', by omega⟩) := by
          simpa only [hSdef] using htransp D' (by omega) J' hJ''
        have hrowset : ({r0} : Finset (Fin (w (D' + 1 + 1)))) ∈
            PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨D' + 1, by omega⟩) (Theta.b ⟨D' + 1, by omega⟩) := by
          intro i hi j hj hne
          rw [Finset.mem_singleton] at hi hj
          exact absurd (hi.trans hj.symm) hne
        have hMle : PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M ≤ Real.sqrt Gamma := by
          rw [hMdef]
          exact (sharp_statopia_math_node_728112388_4997a1bc (Theta.W ⟨D' + 1, by omega⟩)
            (Theta.b ⟨D' + 1, by omega⟩)
            (PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨D', by omega⟩) (Theta.b ⟨D', by omega⟩))).2.2.2.2
            {r0} hrowset S hSiot |>.trans hBal.2.1
        have hrow : ∀ t : ↥S, M ⟨r0, hr0mem⟩ t = Brow (t : Fin (w (D' + 1))) := by
          intro t
          rw [hMdef, hBrowdef]
          rfl
        have hnorm_y : ‖(WithLp.toLp 2 (fun t : ↥S => Brow (t : Fin (w (D' + 1)))) :
            EuclideanSpace ℝ ↥S)‖
            = Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2) := by
          rw [EuclideanSpace.norm_eq]
        have hmv : (M.mulVec (fun t : ↥S => Brow (t : Fin (w (D' + 1))))) ⟨r0, hr0mem⟩
            = ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2 := by
          show (∑ t : ↥S, M ⟨r0, hr0mem⟩ t * Brow (t : Fin (w (D' + 1))))
            = ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [hrow t, Real.norm_eq_abs, sq_abs]
          ring
        have hval_nn : (0 : ℝ) ≤ (M.mulVec (fun t : ↥S => Brow (t : Fin (w (D' + 1)))))
            ⟨r0, hr0mem⟩ := by
          rw [hmv]
          exact Finset.sum_nonneg (fun t _ => sq_nonneg _)
        have hcoord : (M.mulVec (fun t : ↥S => Brow (t : Fin (w (D' + 1))))) ⟨r0, hr0mem⟩
            ≤ ‖(WithLp.toLp 2 (M.mulVec (fun t : ↥S => Brow (t : Fin (w (D' + 1))))) :
                EuclideanSpace ℝ ↥({r0} : Finset (Fin (w (D' + 1 + 1)))))‖ := by
          rw [← Real.norm_of_nonneg hval_nn]
          have h := PiLp.norm_apply_le
            (WithLp.toLp 2 (M.mulVec (fun t : ↥S => Brow (t : Fin (w (D' + 1))))) :
              EuclideanSpace ℝ ↥({r0} : Finset (Fin (w (D' + 1 + 1)))))
            ⟨r0, hr0mem⟩
          simpa only [WithLp.ofLp_toLp] using h
        have hop : ‖(WithLp.toLp 2 (M.mulVec (fun t : ↥S => Brow (t : Fin (w (D' + 1))))) :
              EuclideanSpace ℝ ↥({r0} : Finset (Fin (w (D' + 1 + 1)))))‖
            ≤ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm M * Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2) := by
          have h := ContinuousLinearMap.le_opNorm
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M))
            (WithLp.toLp 2 (fun t : ↥S => Brow (t : Fin (w (D' + 1)))) : EuclideanSpace ℝ ↥S)
          rw [← hnorm_y]
          exact h
        have hQle : ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2
            ≤ Real.sqrt Gamma * Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2) := by
          conv_lhs => rw [← hmv]
          exact le_trans hcoord (le_trans hop (mul_le_mul_of_nonneg_right hMle (Real.sqrt_nonneg _)))
        have hroot : Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2)
            ≤ Real.sqrt Gamma := by
          have hQnn : (0 : ℝ) ≤ ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2 :=
            Finset.sum_nonneg (fun t _ => sq_nonneg _)
          have h0 : (0 : ℝ) ≤ Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2) :=
            Real.sqrt_nonneg _
          rcases eq_or_lt_of_le h0 with hz | hpos
          · rw [← hz]
            exact Real.sqrt_nonneg _
          · refine le_of_mul_le_mul_right ?_ hpos
            calc Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2) *
                  Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2)
                = ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2 := Real.mul_self_sqrt hQnn
              _ ≤ Real.sqrt Gamma * Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2) := hQle
        have hfin : ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2 ≤ Gamma := by
          have h0 : (0 : ℝ) ≤ Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2) :=
            Real.sqrt_nonneg _
          have h2 : (Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2)) ^ 2
              ≤ (Real.sqrt Gamma) ^ 2 := by
            nlinarith [hroot, h0, Real.sqrt_nonneg Gamma]
          calc ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2
              = (Real.sqrt (∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2)) ^ 2 :=
                (Real.sq_sqrt (Finset.sum_nonneg (fun t _ => sq_nonneg _))).symm
            _ ≤ (Real.sqrt Gamma) ^ 2 := h2
            _ = Gamma := Real.sq_sqrt (le_of_lt hGamma)
        have hconv : ∑ t : Fin (w (D' + 1)), (if t ∈ S then (Brow t) ^ 2 else 0)
            = ∑ t : ↥S, ‖Brow (t : Fin (w (D' + 1)))‖ ^ 2 := by
          rw [← Finset.sum_filter]
          rw [show (Finset.univ.filter (fun t : Fin (w (D' + 1)) => t ∈ S)) = S from
            Finset.ext (fun t => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
          rw [Finset.sum_subtype S (fun t => Iff.rfl) (fun t => (Brow t) ^ 2)]
          exact Finset.sum_congr rfl (fun t _ => by simp only [Real.norm_eq_abs, sq_abs])
        rw [hconv]
        exact hfin
      have hc : (1 / Real.sqrt (1 + a * Gamma)) * (1 / Real.sqrt (1 + a * Gamma)) *
          (1 + a * Gamma) ≤ 1 := by
        have hx : (0 : ℝ) < 1 + a * Gamma := by positivity
        have hsq : Real.sqrt (1 + a * Gamma) ^ 2 = 1 + a * Gamma := Real.sq_sqrt hx.le
        have hne : Real.sqrt (1 + a * Gamma) ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
        field_simp
        nlinarith [hsq]
      have hBr : ∀ s : Fin (w D), Brow s =
          Theta.W ⟨D, Nat.lt_succ_self D⟩ ⟨0, by rw [hwout]; exact Nat.one_pos⟩ s :=
        fun s => by rw [hBrowdef]
      have hchild := sharp_statopia_math_node_343485839_6614ffcf (w0 := w 0) (wk := w D)
        (m := Fin (wa (D + 1))) (n := Fin (wa D))
        (W := Thetaa.W (⟨D, hD2⟩ : Fin (D + 2)))
        (bk := Thetaa.b (⟨D, hD2⟩ : Fin (D + 2)))
        (Jset := Thetaa.levelIdx (⟨D, hD2⟩ : Fin (D + 2)))
        (Brow := Brow)
        (a := a) (Gamma := Gamma) (c := 1 / Real.sqrt (1 + a * Gamma))
        (pkr := pEc) (pkc := elvl D hD le_rfl)
        (ha := ha) (hGamma := hGamma) (hc := hc)
        (hW := fun i j => by
          have h := hWD i j
          rcases hi : pEc i with a' | r
          · rcases hj : elvl D hD le_rfl j with b' | s
            · rcases hb : b' with b1 | b2
              · simp only [hi, hj, hb] at h ⊢
                exact h
              · simp only [hi, hj, hb] at h ⊢
                exact h
            · simp only [hi, hj] at h ⊢
              rw [hBr s]
              exact h
          · rcases hj : elvl D hD le_rfl j with b' | s
            · rcases hb : b' with b1 | b2
              · simp only [hi, hj, hb] at h ⊢
                exact h
              · simp only [hi, hj, hb] at h ⊢
                exact h
            · simp only [hi, hj] at h ⊢
              exact h)
        (hB := fun J' hJ' => by
          refine le_trans (Finset.sum_le_sum (fun t _ => ?_)) (hBnet J' hJ')
          by_cases hp : ∃ j ∈ J', elvl D hD le_rfl j = Sum.inr t
          · simp [if_pos hp]
          · simp [if_neg hp])
      exact (sharp_statopia_math_node_728112388_4997a1bc
        (Thetaa.W (⟨D, hD2⟩ : Fin (D + 2)))
        (Thetaa.b (⟨D, hD2⟩ : Fin (D + 2)))
        (Thetaa.levelIdx (⟨D, hD2⟩ : Fin (D + 2)))).2.2.2.2 I hI J hJ |>.trans hchild
    · obtain ⟨kk, hkk⟩ := k
      have hk01 : 1 ≤ kk := hk1
      have hk02 : kk + 1 ≤ D + 1 := hk2
      have hkD' : kk ≠ D := hkD
      obtain ⟨k', rfl⟩ : ∃ k', kk = k' + 1 := ⟨kk - 1, by omega⟩
      have h1k : 1 ≤ k' + 1 := by omega
      have h2k : k' + 1 + 1 ≤ D := by omega
      set pkr : Fin (wa (k' + 1 + 1)) ≃ ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w (k' + 1 + 1))) :=
        elvl (k' + 1 + 1) (by omega) h2k with hpkr
      set pkc : Fin (wa (k' + 1)) ≃ ((Fin 1 ⊕ Fin (w 0)) ⊕ Fin (w (k' + 1))) :=
        elvl (k' + 1) h1k (by omega) with hpkc
      have hkk2 : k' + 1 < D + 1 := by omega
      have hJset : ∀ J ∈ Thetaa.levelIdx (⟨k' + 1, hkk⟩ : Fin (D + 2)),
          ∀ s1 s2 : Fin (w (k' + 1)), s1 ≠ s2 →
          (∃ j ∈ J, pkc j = Sum.inr s1) → (∃ j ∈ J, pkc j = Sum.inr s2) →
          (Theta.W ⟨k', by omega⟩ s1, Theta.b ⟨k', by omega⟩ s1) ≠
            -(Theta.W ⟨k', by omega⟩ s2, Theta.b ⟨k', by omega⟩ s2) := by
        intro J hJ s1 s2 hne hs1 hs2
        have hJ' : J ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Thetaa.W ⟨k', by omega⟩) (Thetaa.b ⟨k', by omega⟩) := hJ
        have hSiot : (Finset.univ.filter (fun t : Fin (w (k' + 1)) =>
            ∃ j ∈ J, pkc j = Sum.inr t))
            ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨k', by omega⟩) (Theta.b ⟨k', by omega⟩) := by
          simpa only [hpkc] using htransp k' (by omega) J hJ'
        exact hSiot s1 (by simpa using hs1) s2 (by simpa using hs2) hne
      have hBnd : ∀ (R : Finset (Fin (w (k' + 1 + 1)))) (S : Finset (Fin (w (k' + 1)))),
          R ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨k' + 1, hkk2⟩) (Theta.b ⟨k' + 1, hkk2⟩) →
          S ∈ PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.Iota (Theta.W ⟨k', by omega⟩) (Theta.b ⟨k', by omega⟩) →
          PaperProofTasks.job_paper_f367a057f4a44a01b64864a6cf587ded.Statlib.Imported.opNorm ((Theta.W ⟨k' + 1, hkk2⟩).submatrix
            (Subtype.val : ↥R → Fin (w (k' + 1 + 1)))
            (Subtype.val : ↥S → Fin (w (k' + 1)))) ≤ 1 := by
        intro R S hR hS
        have hdep := sharp_statopia_math_node_728112388_4997a1bc (Theta.W ⟨k' + 1, hkk2⟩)
          (Theta.b ⟨k' + 1, hkk2⟩) (Theta.levelIdx (⟨k' + 1, hkk2⟩ : Fin (D + 1)))
        have hSlev : S ∈ Theta.levelIdx (⟨k' + 1, hkk2⟩ : Fin (D + 1)) := hS
        exact (hdep.2.2.2.2 R hR S hSlev).trans (hBal.2.2 ⟨k' + 1, hkk2⟩ h1k h2k)
      have hchild := sharp_statopia_math_node_19770753_f6ded2e0 (w 0) (w (k' + 1))
        (w (k' + 1 + 1)) (w k') (Fin (wa (k' + 1 + 1))) (Fin (wa (k' + 1)))
        (Thetaa.W ⟨k' + 1, hkk⟩) (Thetaa.b ⟨k' + 1, hkk⟩)
        (Thetaa.levelIdx (⟨k' + 1, hkk⟩ : Fin (D + 2)))
        (Theta.W ⟨k' + 1, hkk2⟩) (Theta.b ⟨k' + 1, hkk2⟩)
        (Theta.W ⟨k', by omega⟩) (Theta.b ⟨k', by omega⟩)
        (lam (k' + 1)) (hlam (k' + 1) h1k h2k) pkr pkc
        (fun i j => by
          have h := hWmid (k' + 1) h1k h2k i j
          rw [← hpkr, ← hpkc] at h
          rcases hi : pkr i with c | t
          · rcases hj : pkc j with d | s
            · rcases hc : c with c1 | r
              · rcases hd : d with d1 | s2
                · rw [hi, hj, hc, hd] at h
                  exact h
                · rw [hi, hj, hc, hd] at h
                  exact h
              · rcases hd : d with d1 | s2
                · rw [hi, hj, hc, hd] at h
                  exact h
                · rw [hi, hj, hc, hd] at h
                  exact h
            · rcases hc : c with c1 | r
              · rw [hi, hj, hc] at h
                exact h
              · rw [hi, hj, hc] at h
                exact h
          · rcases hj : pkc j with d | s
            · rw [hi, hj] at h
              exact h
            · rw [hi, hj] at h
              exact h)
        (fun i => by
          have h := hbmid (k' + 1) h1k h2k i
          rw [← hpkr] at h
          rcases hi : pkr i with c | t
          · rw [hi] at h
            exact h
          · rw [hi] at h
            exact h)
        hJset hBnd
      exact (sharp_statopia_math_node_728112388_4997a1bc (Thetaa.W ⟨k' + 1, hkk⟩)
        (Thetaa.b ⟨k' + 1, hkk⟩)
        (Thetaa.levelIdx (⟨k' + 1, hkk⟩ : Fin (D + 2)))).2.2.2.2 I hI J hJ |>.trans hchild
  /- @proof-region region.native.F367_Node_1884363051_2a04faed_8ef888e2 end -/

#print axioms sharp_statopia_math_node_1884363051_2a04faed
end
end Statlib.Imported.SharpSerialManual

