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
theorem statopia_math_node_1396127886_c9f04eb4 : ∀ (ns m d : ℕ) (W : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (I0' : Finset (Finset (Fin d)))
    (Wp : Matrix (Fin (ns + m)) (Fin (ns + d)) ℝ)
    (hWp : ∀ (r : Fin (ns + m)) (c : Fin (ns + d)),
      Wp r c =
        (if h : (c : ℕ) < ns then (if (r : ℕ) = (c : ℕ) then (1 : ℝ) else 0)
         else if h2 : ns ≤ (r : ℕ) then
           W ⟨(r : ℕ) - ns, by have := r.isLt; omega⟩
             ⟨(c : ℕ) - ns, by have := c.isLt; omega⟩
         else 0)),
    ∀ (I : Finset (Fin (ns + m))) (J : Finset (Fin (ns + d))) (x : ↥J → ℝ),
      ((I.filter (fun r : Fin (ns + m) => ns ≤ (r : ℕ))).attach.image
        (fun r => (⟨(r.1 : ℕ) - ns,
          by have := r.1.isLt; have := (Finset.mem_filter.mp r.2).2; omega⟩ : Fin m))
        ∈ admissibleIdx W b) →
      ((J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
        (fun c => (⟨(c.1 : ℕ) - ns,
          by have := c.1.isLt; have := (Finset.mem_filter.mp c.2).2; omega⟩ : Fin d))
        ∈ I0') →
      ∑ i : ↥I, (if (((i : Fin (ns + m)) : ℕ) < ns) then 0
          else (∑ j : ↥J, Wp (i : Fin (ns + m)) (j : Fin (ns + d)) * x j) ^ 2)
        ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 *
            ∑ j : ↥J, (if (((j : Fin (ns + d)) : ℕ) < ns) then 0 else x j ^ 2) := by
  /- @proof-region region.target-node.session.de8093e5a85817c4 begin -/
  intro ns m d W b I0' Wp hWp I J x hI hJ
  classical
  set Ih : Finset (Fin m) := (I.filter (fun r : Fin (ns + m) => ns ≤ (r : ℕ))).attach.image
      (fun r => (⟨(r.1 : ℕ) - ns,
        by have := r.1.isLt; have := (Finset.mem_filter.mp r.2).2; omega⟩ : Fin m)) with hIh
  set Jh : Finset (Fin d) := (J.filter (fun c : Fin (ns + d) => ns ≤ (c : ℕ))).attach.image
      (fun c => (⟨(c.1 : ℕ) - ns,
        by have := c.1.isLt; have := (Finset.mem_filter.mp c.2).2; omega⟩ : Fin d)) with hJh
  let H : Matrix ↥Ih ↥Jh ℝ := W.submatrix (fun a => (a : Fin m)) (fun c => (c : Fin d))
  have hquad : ∀ z : ↥Jh → ℝ,
      (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * z c) ^ 2) ≤
        (opNormSpectral H) ^ 2 * ∑ c : ↥Jh, z c ^ 2 := by
    intro z
    classical
    set S : Set ℝ := {t : ℝ | ∃ u : ↥Jh → ℝ,
      (∑ c : ↥Jh, u c ^ 2) = 1 ∧ t = Real.sqrt (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2)} with hS
    have hop : opNormSpectral H = sSup S := rfl
    have hunit_le : ∀ u : ↥Jh → ℝ, (∑ c : ↥Jh, u c ^ 2) = 1 → ∀ c, |u c| ≤ 1 := by
      intro u hu c
      have h1 : u c ^ 2 ≤ 1 := by
        have h := Finset.single_le_sum (f := fun c' : ↥Jh => u c' ^ 2) (s := Finset.univ)
          (fun c' _ => sq_nonneg (u c')) (Finset.mem_univ c)
        rwa [hu] at h
      exact abs_le_of_sq_le_sq (by simpa using h1) zero_le_one
    have hbd : BddAbove S := by
      refine ⟨Real.sqrt (∑ a : ↥Ih, (∑ c : ↥Jh, |H a c|) ^ 2), ?_⟩
      rintro t ⟨u, hu, rfl⟩
      apply Real.sqrt_le_sqrt
      apply Finset.sum_le_sum
      intro a _
      have hnn : (0 : ℝ) ≤ ∑ c : ↥Jh, |H a c| := Finset.sum_nonneg (fun c _ => abs_nonneg _)
      have hstep : |∑ c : ↥Jh, H a c * u c| ≤ ∑ c : ↥Jh, |H a c| := by
        refine (Finset.abs_sum_le_sum_abs (fun c : ↥Jh => H a c * u c) Finset.univ).trans ?_
        apply Finset.sum_le_sum
        intro c _
        rw [abs_mul]
        calc |H a c| * |u c| ≤ |H a c| * 1 :=
              mul_le_mul_of_nonneg_left (hunit_le u hu c) (abs_nonneg _)
          _ = |H a c| := by rw [mul_one]
      calc (∑ c : ↥Jh, H a c * u c) ^ 2 = |∑ c : ↥Jh, H a c * u c| ^ 2 := by rw [sq_abs]
        _ ≤ (∑ c : ↥Jh, |H a c|) ^ 2 := by
              rw [sq_le_sq, abs_of_nonneg hnn]
              simpa using hstep
    have hop_nonneg : 0 ≤ opNormSpectral H := by
      rw [hop]
      exact Real.sSup_nonneg (by rintro t ⟨u, hu, rfl⟩; exact Real.sqrt_nonneg _)
    rcases eq_or_ne (∑ c : ↥Jh, z c ^ 2) 0 with hq | hq
    · have hz : z = 0 := by
        funext c
        have h1 : z c ^ 2 ≤ ∑ c' : ↥Jh, z c' ^ 2 :=
          Finset.single_le_sum (f := fun c' : ↥Jh => z c' ^ 2) (s := Finset.univ)
            (fun c' _ => sq_nonneg (z c')) (Finset.mem_univ c)
        rw [hq] at h1
        have h2 : z c ^ 2 = 0 := le_antisymm h1 (sq_nonneg _)
        exact (mul_self_eq_zero).mp (by simpa [pow_two] using h2)
      have hL : (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * z c) ^ 2) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        have hz0 : (∑ c : ↥Jh, H a c * z c) = 0 := by
          apply Finset.sum_eq_zero
          intro c _
          rw [hz]
          simp
        rw [hz0]
        simp
      rw [hL, hq, mul_zero]
    · have hqpos : 0 < ∑ c : ↥Jh, z c ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun c _ => sq_nonneg (z c))) (Ne.symm hq)
      set q : ℝ := ∑ c : ↥Jh, z c ^ 2 with hqdef
      have hqpos' : 0 < q := hqpos
      set u : ↥Jh → ℝ := fun c => z c / Real.sqrt q with hudef
      have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt (le_of_lt hqpos')
      have hsne : Real.sqrt q ≠ 0 := by
        intro h0
        rw [h0] at hsq
        simp at hsq
        linarith
      have hterm : ∀ c : ↥Jh, u c ^ 2 = z c ^ 2 / q := by
        intro c
        show (z c / Real.sqrt q) ^ 2 = z c ^ 2 / q
        rw [div_pow, hsq]
      have hnorm : (∑ c : ↥Jh, u c ^ 2) = 1 := by
        calc (∑ c : ↥Jh, u c ^ 2) = ∑ c : ↥Jh, z c ^ 2 / q :=
              Finset.sum_congr rfl (fun c _ => hterm c)
          _ = (∑ c : ↥Jh, z c ^ 2) / q := by
                simp only [div_eq_mul_inv, Finset.sum_mul]
          _ = 1 := by
                rw [← hqdef]
                exact div_self (ne_of_gt hqpos')
      have hmemS : Real.sqrt (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2) ∈ S := ⟨u, hnorm, rfl⟩
      have hle : Real.sqrt (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2) ≤ opNormSpectral H := by
        rw [hop]
        exact le_csSup hbd hmemS
      have hbound : (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2) ≤ (opNormSpectral H) ^ 2 := by
        have hsa : 0 ≤ ∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2 :=
          Finset.sum_nonneg (fun a _ => sq_nonneg _)
        have h1 : Real.sqrt (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2) ^ 2 ≤
            (opNormSpectral H) ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg hop_nonneg]
          exact hle
        rwa [Real.sq_sqrt hsa] at h1
      have hscale : ∀ a : ↥Ih,
          (∑ c : ↥Jh, H a c * z c) = Real.sqrt q * (∑ c : ↥Jh, H a c * u c) := by
        intro a
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        have hzc : z c = Real.sqrt q * u c := by
          show z c = Real.sqrt q * (z c / Real.sqrt q)
          field_simp
        rw [hzc]
        ring
      calc (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * z c) ^ 2)
          = ∑ a : ↥Ih, (Real.sqrt q * (∑ c : ↥Jh, H a c * u c)) ^ 2 :=
            Finset.sum_congr rfl (fun a _ => by rw [hscale a])
        _ = q * ∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro a _
              rw [mul_pow, hsq]
        _ ≤ q * (opNormSpectral H) ^ 2 := mul_le_mul_of_nonneg_left hbound (le_of_lt hqpos')
        _ = (opNormSpectral H) ^ 2 * q := by ring
  have hrowmem : ∀ a : ↥Ih, ∃ i : ↥I, (((i : Fin (ns + m)) : ℕ)) = ns + (a.1 : ℕ) := by
    intro a
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp a.2
    let r' : ↥(I.filter (fun r : Fin (ns + m) => ns ≤ (r : ℕ))) := ↑r
    have hr2 : (r' : Fin (ns + m)) ∈ I :=
      (Finset.mem_filter.mp (show (r' : Fin (ns + m)) ∈
        I.filter (fun r : Fin (ns + m) => ns ≤ (r : ℕ)) from r'.2)).1
    have hge : ns ≤ ((r' : Fin (ns + m)) : ℕ) :=
      (Finset.mem_filter.mp (show (r' : Fin (ns + m)) ∈
        I.filter (fun r : Fin (ns + m) => ns ≤ (r : ℕ)) from r'.2)).2
    have hval : ((r' : Fin (ns + m)) : ℕ) - ns = (a.1 : ℕ) := by
      have h2 := congrArg (fun z : Fin m => (z : ℕ)) hr
      simpa using h2
    refine ⟨⟨(r' : Fin (ns + m)), hr2⟩, ?_⟩
    show ((r' : Fin (ns + m)) : ℕ) = ns + (a.1 : ℕ)
    omega
  have hcolmem : ∀ c : ↥Jh, ∃ j : ↥J, (((j : Fin (ns + d)) : ℕ)) = ns + (c.1 : ℕ) := by
    intro c
    obtain ⟨r, -, hr⟩ := Finset.mem_image.mp c.2
    let r' : ↥(J.filter (fun r : Fin (ns + d) => ns ≤ (r : ℕ))) := ↑r
    have hr2 : (r' : Fin (ns + d)) ∈ J :=
      (Finset.mem_filter.mp (show (r' : Fin (ns + d)) ∈
        J.filter (fun r : Fin (ns + d) => ns ≤ (r : ℕ)) from r'.2)).1
    have hge : ns ≤ ((r' : Fin (ns + d)) : ℕ) :=
      (Finset.mem_filter.mp (show (r' : Fin (ns + d)) ∈
        J.filter (fun r : Fin (ns + d) => ns ≤ (r : ℕ)) from r'.2)).2
    have hval : ((r' : Fin (ns + d)) : ℕ) - ns = (c.1 : ℕ) := by
      have h2 := congrArg (fun z : Fin d => (z : ℕ)) hr
      simpa using h2
    refine ⟨⟨(r' : Fin (ns + d)), hr2⟩, ?_⟩
    show ((r' : Fin (ns + d)) : ℕ) = ns + (c.1 : ℕ)
    omega
  let φc : ↥Ih → ↥I := fun a => Classical.choose (hrowmem a)
  have hφc : ∀ a : ↥Ih, (((φc a : ↥I) : Fin (ns + m)) : ℕ) = ns + (a.1 : ℕ) :=
    fun a => Classical.choose_spec (hrowmem a)
  let ψc : ↥Jh → ↥J := fun c => Classical.choose (hcolmem c)
  have hψc : ∀ c : ↥Jh, (((ψc c : ↥J) : Fin (ns + d)) : ℕ) = ns + (c.1 : ℕ) :=
    fun c => Classical.choose_spec (hcolmem c)
  let y : ↥Jh → ℝ := fun c => x (ψc c)
  have hHnonneg : 0 ≤ opNormSpectral H := by
    have hop' : opNormSpectral H = sSup {t : ℝ | ∃ u : ↥Jh → ℝ,
      (∑ c : ↥Jh, u c ^ 2) = 1 ∧
        t = Real.sqrt (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * u c) ^ 2)} := rfl
    rw [hop']
    exact Real.sSup_nonneg (by rintro t ⟨u, hu, rfl⟩; exact Real.sqrt_nonneg _)
  have hssnp : ssnpNorm (admissibleIdx W b) I0' W = sSup {c : ℝ | ∃ I ∈ admissibleIdx W b,
      ∃ J ∈ I0', c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m))
        (fun j : ↥J => (j : Fin d)))} := rfl
  have hbddS : BddAbove {c : ℝ | ∃ I ∈ admissibleIdx W b,
      ∃ J ∈ I0', c = opNormSpectral (W.submatrix (fun i : ↥I => (i : Fin m))
        (fun j : ↥J => (j : Fin d)))} := by
    have hB : BddAbove (↑(((admissibleIdx W b).product I0').image
        (fun p : Finset (Fin m) × Finset (Fin d) =>
          opNormSpectral (W.submatrix (fun i : ↥p.1 => (i : Fin m))
            (fun j : ↥p.2 => (j : Fin d))))) : Set ℝ) :=
      (Finset.finite_toSet _).bddAbove
    refine BddAbove.mono ?_ hB
    rintro c ⟨I, hI', J, hJ', rfl⟩
    exact Finset.mem_image.mpr ⟨(I, J), Finset.mem_product.mpr ⟨hI', hJ'⟩, rfl⟩
  have hHle : opNormSpectral H ≤ ssnpNorm (admissibleIdx W b) I0' W := by
    rw [hssnp]
    exact le_csSup hbddS ⟨Ih, hI, Jh, hJ, rfl⟩
  have hHsq : (opNormSpectral H) ^ 2 ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 := by
    have hsnn : 0 ≤ ssnpNorm (admissibleIdx W b) I0' W := le_trans hHnonneg hHle
    rw [sq_le_sq, abs_of_nonneg hHnonneg, abs_of_nonneg hsnn]
    exact hHle
  have hrow_vis : ∀ a : ↥Ih, ns ≤ (((φc a : ↥I) : Fin (ns + m)) : ℕ) := by
    intro a
    have := hφc a
    omega
  have hcol_vis : ∀ c : ↥Jh, ns ≤ (((ψc c : ↥J) : Fin (ns + d)) : ℕ) := by
    intro c
    have := hψc c
    omega
  have hsurjI : ∀ i : ↥I, ns ≤ (((i : Fin (ns + m)) : ℕ)) → ∃ a : ↥Ih, φc a = i := by
    intro i hi
    have hlt : (((i : Fin (ns + m)) : ℕ)) - ns < m := by
      have := (i : Fin (ns + m)).isLt
      omega
    let b : Fin m := ⟨((i : Fin (ns + m)) : ℕ) - ns, hlt⟩
    have hbmem : b ∈ Ih := by
      rw [hIh]
      refine Finset.mem_image.mpr ⟨⟨(i : Fin (ns + m)), ?_⟩, Finset.mem_attach _ _, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(show (i : Fin (ns + m)) ∈ I from i.2), hi⟩
      · apply Fin.ext
        rfl
    refine ⟨⟨b, hbmem⟩, ?_⟩
    have h1 : (((φc ⟨b, hbmem⟩ : ↥I) : Fin (ns + m)) : ℕ) = ns + (b : ℕ) := by
      simpa using hφc ⟨b, hbmem⟩
    apply Subtype.ext
    apply Fin.ext
    rw [h1]
    show ns + (((i : Fin (ns + m)) : ℕ) - ns) = ((i : Fin (ns + m)) : ℕ)
    omega
  have hsurjJ : ∀ j : ↥J, ns ≤ (((j : Fin (ns + d)) : ℕ)) → ∃ c : ↥Jh, ψc c = j := by
    intro j hj
    have hlt : (((j : Fin (ns + d)) : ℕ)) - ns < d := by
      have := (j : Fin (ns + d)).isLt
      omega
    let b : Fin d := ⟨((j : Fin (ns + d)) : ℕ) - ns, hlt⟩
    have hbmem : b ∈ Jh := by
      rw [hJh]
      refine Finset.mem_image.mpr ⟨⟨(j : Fin (ns + d)), ?_⟩, Finset.mem_attach _ _, ?_⟩
      · exact Finset.mem_filter.mpr ⟨(show (j : Fin (ns + d)) ∈ J from j.2), hj⟩
      · apply Fin.ext
        rfl
    refine ⟨⟨b, hbmem⟩, ?_⟩
    have h1 : (((ψc ⟨b, hbmem⟩ : ↥J) : Fin (ns + d)) : ℕ) = ns + (b : ℕ) := by
      simpa using hψc ⟨b, hbmem⟩
    apply Subtype.ext
    apply Fin.ext
    rw [h1]
    show ns + (((j : Fin (ns + d)) : ℕ) - ns) = ((j : Fin (ns + d)) : ℕ)
    omega
  have hWhidden : ∀ (r : Fin (ns + m)) (j : Fin (ns + d)),
      ns ≤ (r : ℕ) → (j : ℕ) < ns → Wp r j = 0 := by
    intro r j hr hj
    have hne : ¬ ((r : ℕ) = (j : ℕ)) := by omega
    rw [hWp, dif_pos hj, if_neg hne]
  have hentry : ∀ a : ↥Ih, ∀ c : ↥Jh,
      Wp ((φc a : ↥I) : Fin (ns + m)) ((ψc c : ↥J) : Fin (ns + d)) = H a c := by
    intro a c
    have ha : ns ≤ (((φc a : ↥I) : Fin (ns + m)) : ℕ) := hrow_vis a
    have hc : ns ≤ (((ψc c : ↥J) : Fin (ns + d)) : ℕ) := hcol_vis c
    have hc' : ¬ (((ψc c : ↥J) : Fin (ns + d)) : ℕ) < ns := by omega
    rw [hWp, dif_neg hc', dif_pos ha]
    rw [show H a c = W (a : Fin m) (c : Fin d) from rfl]
    congr 1
    · apply Fin.ext
      show (((φc a : ↥I) : Fin (ns + m)) : ℕ) - ns = ((a : Fin m) : ℕ)
      have h1 := hφc a
      omega
    · apply Fin.ext
      show (((ψc c : ↥J) : Fin (ns + d)) : ℕ) - ns = ((c : Fin d) : ℕ)
      have h1 := hψc c
      omega
  have hrowsum : ∀ (G : ↥I → ℝ),
      (∀ i : ↥I, (((i : Fin (ns + m)) : ℕ) < ns) → G i = 0) →
      (∑ i : ↥I, G i) = ∑ a : ↥Ih, G (φc a) := by
    intro G hG
    have hinj : ∀ a ∈ (Finset.univ : Finset ↥Ih), ∀ b ∈ Finset.univ, φc a = φc b → a = b := by
      intro a _ b _ hab
      have h1 : ns + (a.1 : ℕ) = ns + (b.1 : ℕ) := by
        rw [← hφc a, ← hφc b, hab]
      have h2 : (a.1 : ℕ) = (b.1 : ℕ) := by omega
      exact Subtype.ext (Fin.ext h2)
    have hSeq : (Finset.univ.filter (fun i : ↥I => ¬ (((i : Fin (ns + m)) : ℕ) < ns)))
        = (Finset.univ : Finset ↥Ih).image φc := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hi
        exact hsurjI i (by omega)
      · rintro ⟨a, -, rfl⟩
        have h := hrow_vis a
        omega
    have hstep1 : (∑ i ∈ Finset.univ.filter (fun i : ↥I => ¬ (((i : Fin (ns + m)) : ℕ) < ns)), G i)
        = ∑ i : ↥I, G i := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      apply hG i
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    rw [← hstep1, hSeq, Finset.sum_image hinj]
  have hcolsum : ∀ (G : ↥J → ℝ),
      (∀ j : ↥J, (((j : Fin (ns + d)) : ℕ) < ns) → G j = 0) →
      (∑ j : ↥J, G j) = ∑ c : ↥Jh, G (ψc c) := by
    intro G hG
    have hinj : ∀ a ∈ (Finset.univ : Finset ↥Jh), ∀ b ∈ Finset.univ, ψc a = ψc b → a = b := by
      intro a _ b _ hab
      have h1 : ns + (a.1 : ℕ) = ns + (b.1 : ℕ) := by
        rw [← hψc a, ← hψc b, hab]
      have h2 : (a.1 : ℕ) = (b.1 : ℕ) := by omega
      exact Subtype.ext (Fin.ext h2)
    have hSeq : (Finset.univ.filter (fun j : ↥J => ¬ (((j : Fin (ns + d)) : ℕ) < ns)))
        = (Finset.univ : Finset ↥Jh).image ψc := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        exact hsurjJ j (by omega)
      · rintro ⟨a, -, rfl⟩
        have h := hcol_vis a
        omega
    have hstep1 : (∑ j ∈ Finset.univ.filter (fun j : ↥J => ¬ (((j : Fin (ns + d)) : ℕ) < ns)), G j)
        = ∑ j : ↥J, G j := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro j _ hj
      apply hG j
      by_contra h
      exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    rw [← hstep1, hSeq, Finset.sum_image hinj]
  have hleft :
      (∑ i : ↥I, (if (((i : Fin (ns + m)) : ℕ) < ns) then 0
        else (∑ j : ↥J, Wp (i : Fin (ns + m)) (j : Fin (ns + d)) * x j) ^ 2))
      = ∑ a : ↥Ih, (∑ c : ↥Jh, H a c * y c) ^ 2 := by
    refine (hrowsum (fun i : ↥I => if (((i : Fin (ns + m)) : ℕ) < ns) then 0
      else (∑ j : ↥J, Wp (i : Fin (ns + m)) (j : Fin (ns + d)) * x j) ^ 2) ?_).trans ?_
    · intro i hi
      simp only [if_pos hi]
    · apply Finset.sum_congr rfl
      intro a _
      have hvis : ¬ (((φc a : ↥I) : Fin (ns + m)) : ℕ) < ns := by
        have := hrow_vis a
        omega
      simp only [if_neg hvis]
      congr 1
      refine (hcolsum (fun j : ↥J =>
        Wp ((φc a : ↥I) : Fin (ns + m)) ((j : ↥J) : Fin (ns + d)) * x j) ?_).trans ?_
      · intro j hj
        simp only [hWhidden ((φc a : ↥I) : Fin (ns + m)) ((j : ↥J) : Fin (ns + d))
          (hrow_vis a) hj, zero_mul]
      · show (∑ c : ↥Jh,
            Wp ((φc a : ↥I) : Fin (ns + m)) ((ψc c : ↥J) : Fin (ns + d)) * x (ψc c))
            = ∑ c : ↥Jh, H a c * x (ψc c)
        apply Finset.sum_congr rfl
        intro c _
        rw [hentry a c]
  have hright :
      (∑ j : ↥J, (if (((j : Fin (ns + d)) : ℕ) < ns) then 0 else x j ^ 2))
      = ∑ c : ↥Jh, y c ^ 2 := by
    refine (hcolsum (fun j : ↥J =>
      if (((j : Fin (ns + d)) : ℕ) < ns) then 0 else x j ^ 2) ?_).trans ?_
    · intro j hj
      simp only [if_pos hj]
    · show (∑ c : ↥Jh,
          (if (((ψc c : ↥J) : Fin (ns + d)) : ℕ) < ns then (0 : ℝ) else x (ψc c) ^ 2))
          = ∑ c : ↥Jh, x (ψc c) ^ 2
      apply Finset.sum_congr rfl
      intro c _
      have hvis : ¬ (((ψc c : ↥J) : Fin (ns + d)) : ℕ) < ns := by
        have := hcol_vis c
        omega
      simp only [if_neg hvis]
  rw [hleft, hright]
  calc (∑ a : ↥Ih, (∑ c : ↥Jh, H a c * y c) ^ 2)
      ≤ (opNormSpectral H) ^ 2 * ∑ c : ↥Jh, y c ^ 2 := hquad y
    _ ≤ (ssnpNorm (admissibleIdx W b) I0' W) ^ 2 * ∑ c : ↥Jh, y c ^ 2 :=
        mul_le_mul_of_nonneg_right hHsq (Finset.sum_nonneg (fun c _ => sq_nonneg _))
  /- @proof-region region.target-node.session.de8093e5a85817c4 end -/

end Statlib.Imported

