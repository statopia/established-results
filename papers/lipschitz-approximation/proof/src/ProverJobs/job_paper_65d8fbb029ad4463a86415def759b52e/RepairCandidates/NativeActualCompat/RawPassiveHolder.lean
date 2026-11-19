import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_40628559_352dc6f1_e1f21f7d

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Topology
namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option autoImplicit false in
theorem intermediate_raw_passive_MemHolder : ∀ (d p : ℕ) (e : Fin p → Fin d) (L : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) (c : Fin d → ℝ) (hbasis : ∀j,L (dirVec j)=dirVec (e j)) (hmaps : Set.MapsTo (fun x=>L x+c) (unitCube p) (unitCube d)) (hcontract : ∀x y : Fin p → ℝ,l2norm ((L x+c)-(L y+c)) ≤ l2norm (x-y)) (s B : ℝ) (hs : 0<s) (f : (Fin d → ℝ) → ℝ) (hf : f∈HolderClass d s B) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1),
    IntermediateMixed.MemHolderWithin p (s-(midxNorm α:ℝ)) B (fun x=>partialDeriv f α (L x+c)) := by
  /- @proof-region region.native.RawPassiveHolder begin -/
  have intermediate_cube_pi : ∀ (d : ℕ),
      unitCube d = Set.pi Set.univ (fun _ : Fin d => Set.Icc (0:ℝ) 1) := by
    intro d
    ext x
    simp [unitCube, Set.mem_Icc, Pi.le_def, Set.mem_pi]
  have intermediate_cube_uniqueDiff : ∀ (d : ℕ),
      UniqueDiffOn ℝ (unitCube d) := by
    intro d
    rw [intermediate_cube_pi]
    exact UniqueDiffOn.univ_pi (fun _ => uniqueDiffOn_Icc zero_lt_one)
  have intermediate_cube_interior_nonempty : ∀ (d : ℕ),
      (interior (unitCube d)).Nonempty := by
    intro d
    rw [intermediate_cube_pi, interior_pi_set (Set.toFinite Set.univ)]
    refine ⟨fun _ => (1/2:ℝ),?_⟩
    intro i hi
    rw [interior_Icc]
    norm_num
  have intermediate_linear_basis_expansion : ∀ (d : ℕ) (v : Fin d  →  ℝ),
      v = ∑j : Fin d, v j • dirVec j := by
    intro d v
    classical
    funext k
    simp [Finset.sum_apply, Pi.smul_apply, dirVec]
  have intermediate_fderiv_basis : ∀ (d : ℕ) (g : (Fin d  →  ℝ)  →  ℝ) (x : Fin d  →  ℝ),
      fderivWithin ℝ g (unitCube d) x = ∑j : Fin d, (dirDeriv j g x) • (ContinuousLinearMap.proj j) := by
    intro d g x
    classical
    ext v
    rw [intermediate_linear_basis_expansion d v, map_sum]
    simp [map_smul, ContinuousLinearMap.sum_apply, dirDeriv, Finset.sum_apply, dirVec]
  have intermediate_fderiv_differentiable : ∀ (d : ℕ) (g : (Fin d  →  ℝ)  →  ℝ) (h : ∀j, DifferentiableOn ℝ (dirDeriv j g) (unitCube d)),
      DifferentiableOn ℝ (fderivWithin ℝ g (unitCube d)) (unitCube d) := by
    intro d g h
    classical
    have hs : DifferentiableOn ℝ (fun x => ∑j : Fin d, (dirDeriv j g x) • (ContinuousLinearMap.proj j : (Fin d  →  ℝ)  →L[ℝ] ℝ)) (unitCube d) := by
      have ht := DifferentiableOn.sum (u := (Finset.univ : Finset (Fin d))) (fun j _ => (h j).smul_const (ContinuousLinearMap.proj j : (Fin d  →  ℝ)  →L[ℝ] ℝ))
      apply ht.congr
      intro x hx
      simp only [Finset.sum_apply]
    exact hs.congr (fun x hx => intermediate_fderiv_basis d g x)
  have intermediate_dirDeriv_congr : ∀ {d : ℕ} {f g : (Fin d  →  ℝ)  →  ℝ} (he : Set.EqOn f g (unitCube d)) (j : Fin d),
      Set.EqOn (dirDeriv j f) (dirDeriv j g) (unitCube d) := by
    intro d f g he j
    intro x hx
    exact congrArg (fun T : (Fin d  →  ℝ)  →L[ℝ] ℝ => T (dirVec j)) (fderivWithin_congr' he hx)
  have intermediate_dirDeriv_commute : ∀ (d : ℕ) (g : (Fin d  →  ℝ)  →  ℝ) (hg : DifferentiableOn ℝ g (unitCube d)) (h : ∀j, DifferentiableOn ℝ (dirDeriv j g) (unitCube d)) (j k : Fin d),
      Set.EqOn (dirDeriv k (dirDeriv j g)) (dirDeriv j (dirDeriv k g)) (unitCube d) := by
    intro d g hg h j k
    intro x hx
    have hu := intermediate_cube_uniqueDiff d
    have hdf := intermediate_fderiv_differentiable d g h
    have hsym := (convex_Icc (0 : Fin d  →  ℝ) 1).second_derivative_within_at_symmetric
      (intermediate_cube_interior_nonempty d)
      (f := g) (f' := fderivWithin ℝ g (unitCube d))
      (fun z hz => (hg z (interior_subset hz)).hasFDerivWithinAt.hasFDerivAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset))
      hx ((hdf x hx).hasFDerivWithinAt.mono interior_subset) (dirVec k) (dirVec j)
    have heval : ∀i : Fin d,
        fderivWithin ℝ (dirDeriv i g) (unitCube d) x =
          (fderivWithin ℝ (fderivWithin ℝ g (unitCube d)) (unitCube d) x).flip (dirVec i) := by
      intro i
      have hh := (hdf x hx).hasFDerivWithinAt.clm_apply (hasFDerivWithinAt_const (dirVec i) x (unitCube d))
      simpa [dirDeriv] using hh.fderivWithin (hu x hx)
    change fderivWithin ℝ (dirDeriv j g) (unitCube d) x (dirVec k) =
      fderivWithin ℝ (dirDeriv k g) (unitCube d) x (dirVec j)
    rw [heval j,heval k]
    exact hsym
  have intermediate_iter_append : ∀ {d : ℕ} (p q : List (Fin d)) (f : (Fin d → ℝ) → ℝ),
      iterDirDeriv (p++q) f=iterDirDeriv q (iterDirDeriv p f) := by
    intro d p q f
    induction p generalizing f with
    | nil => rfl
    | cons j p ih => simpa only [List.cons_append,iterDirDeriv] using ih (dirDeriv j f)
  have intermediate_iter_congr : ∀ {d : ℕ} (l : List (Fin d)) {f g : (Fin d → ℝ) → ℝ} (he : Set.EqOn f g (unitCube d)),
      Set.EqOn (iterDirDeriv l f) (iterDirDeriv l g) (unitCube d) := by
    intro d l f g he
    induction l generalizing f g with
    | nil => exact he
    | cons j l ih => exact ih (intermediate_dirDeriv_congr he j)
  have intermediate_iter_perm_of_diff : ∀ (d N : ℕ) (f : (Fin d → ℝ) → ℝ) (hdiff : ∀ p : List (Fin d),p.length<N → DifferentiableOn ℝ (iterDirDeriv p f) (unitCube d)) {a b : List (Fin d)} (hp : a.Perm b) (hlen : a.length ≤ N),
      Set.EqOn (iterDirDeriv a f) (iterDirDeriv b f) (unitCube d) := by
    intro d N f hdiff a b hp hlen
    have go : ∀ {a b : List (Fin d)},a.Perm b → ∀p : List (Fin d),p.length+a.length ≤ N → 
        Set.EqOn (iterDirDeriv (p++a) f) (iterDirDeriv (p++b) f) (unitCube d) := by
      intro a b hp
      induction hp with
      | nil => intro p h; intro x hx; rfl
      | @cons j a b hp ih =>
        intro p h
        have hh := ih (p++[j]) (by simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *; omega)
        simpa only [List.append_assoc,List.singleton_append] using hh
      | swap j k l =>
        intro p h
        have hg := hdiff p (by simp only [List.length_cons] at h; omega)
        have hj : ∀i,DifferentiableOn ℝ (dirDeriv i (iterDirDeriv p f)) (unitCube d) := by
          intro i
          have hh := hdiff (p++[i]) (by simp only [List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *; omega)
          simpa only [intermediate_iter_append,iterDirDeriv] using hh
        have hh := intermediate_iter_congr l (intermediate_dirDeriv_commute d (iterDirDeriv p f) hg hj k j)
        simpa only [intermediate_iter_append,iterDirDeriv] using hh
      | @trans a b c hab hbc ihab ihbc =>
        intro p h
        exact (ihab p h).trans (ihbc p (by rw [←hab.length_eq]; exact h))
    simpa only [List.nil_append] using go hp [] (by simpa only [List.length_nil,zero_add] using hlen)
  have intermediate_midxDirs_count : ∀ {d : ℕ} (w : Fin d → ℕ) (j : Fin d),
      (midxDirs w).count j=w j := by
    intro d w j
    simp [midxDirs,List.count_flatMap,List.map_ofFn,List.count_replicate,Function.comp_def,List.sum_ofFn]
  have intermediate_midxDirs_length : ∀ {d : ℕ} (w : Fin d → ℕ),
      (midxDirs w).length=midxNorm w := by
    intro d w
    simp [midxDirs,midxNorm,List.length_flatMap,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  have intermediate_list_perm_midxDirs : ∀ {d : ℕ} (dirs : List (Fin d)),
      dirs.Perm (midxDirs (fun j=>dirs.count j)) := by
    intro d dirs
    apply List.perm_iff_count.mpr
    intro j
    exact (intermediate_midxDirs_count (fun j=>dirs.count j) j).symm
  have intermediate_all_list_differentiable : ∀ (d u : ℕ) (f : (Fin d → ℝ) → ℝ) (h : ∀w : Fin d → ℕ,midxNorm w<u → DifferentiableOn ℝ (partialDeriv f w) (unitCube d)),
      ∀l : List (Fin d),l.length<u → DifferentiableOn ℝ (iterDirDeriv l f) (unitCube d) := by
    intro d u f h
    have go : ∀n : ℕ,n<u → ∀l : List (Fin d),l.length=n → DifferentiableOn ℝ (iterDirDeriv l f) (unitCube d) := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn l hl
        have hlow : ∀p : List (Fin d),p.length<n → DifferentiableOn ℝ (iterDirDeriv p f) (unitCube d) := by
          intro p hp
          exact ih p.length hp (hp.trans hn) p rfl
        have he := intermediate_iter_perm_of_diff d n f hlow (intermediate_list_perm_midxDirs l) (by omega)
        have hm : midxNorm (fun j=>l.count j)=n := by
          rw [←intermediate_midxDirs_length,←(intermediate_list_perm_midxDirs l).length_eq,hl]
        exact (h (fun j=>l.count j) (by omega)).congr (fun x hx=>he hx)
    intro l hl
    exact go l.length hl l rfl
  have intermediate_all_list_continuous : ∀ (d u : ℕ) (f : (Fin d → ℝ) → ℝ) (hdiff : ∀w : Fin d → ℕ,midxNorm w<u → DifferentiableOn ℝ (partialDeriv f w) (unitCube d)) (htop : ∀w : Fin d → ℕ,midxNorm w=u → ContinuousOn (partialDeriv f w) (unitCube d)),
      ∀l : List (Fin d),l.length ≤ u → ContinuousOn (iterDirDeriv l f) (unitCube d) := by
    intro d u f hdiff htop
    have hd := intermediate_all_list_differentiable d u f hdiff
    intro l hl
    by_cases hh : l.length<u
    · exact (hd l hh).continuousOn
    · have he := intermediate_iter_perm_of_diff d u f hd (intermediate_list_perm_midxDirs l) hl
      have hm : midxNorm (fun j=>l.count j)=u := by
        rw [←intermediate_midxDirs_length,←(intermediate_list_perm_midxDirs l).length_eq]
        omega
      exact (htop (fun j=>l.count j) hm).congr (fun x hx=>he hx)
  have intermediate_contDiff_of_all_lists : ∀ (d N : ℕ) (f : (Fin d → ℝ) → ℝ) (hdiff : ∀l : List (Fin d),l.length<N → DifferentiableOn ℝ (iterDirDeriv l f) (unitCube d)) (hcont : ∀l : List (Fin d),l.length ≤ N → ContinuousOn (iterDirDeriv l f) (unitCube d)),
      ContDiffOn ℝ N f (unitCube d) := by
    intro d N f hdiff hcont
    classical
    induction N generalizing f with
    | zero => exact contDiffOn_zero.mpr (hcont [] (by simp))
    | succ N ih =>
      have hd : DifferentiableOn ℝ f (unitCube d) := hdiff [] (by simp)
      have hdir : ∀j : Fin d,ContDiffOn ℝ N (dirDeriv j f) (unitCube d) := by
        intro j
        apply ih
        · intro l hl
          exact hdiff (j::l) (by simp only [List.length_cons]; omega)
        · intro l hl
          exact hcont (j::l) (by simp only [List.length_cons]; omega)
      have hdf : ∀v : Fin d → ℝ,ContDiffOn ℝ N (fun x=>fderivWithin ℝ f (unitCube d) x v) (unitCube d) := by
        intro v
        have ht := ContDiffOn.sum (s := (Finset.univ : Finset (Fin d)))
          (fun j _ => (contDiffOn_const (c := v j)).mul (hdir j))
        apply ht.congr
        intro x hx
        have hh := congrArg (fun T : (Fin d → ℝ) →L[ℝ]ℝ => T v) (intermediate_fderiv_basis d f x)
        simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,mul_comm,Finset.sum_apply] using hh
      simpa only [Nat.cast_succ] using (contDiffOn_succ_of_fderiv_apply hd (by intro h; simp at h) hdf)
  have intermediate_l2norm_sub_pos : ∀ {d : ℕ} {x y : Fin d→ℝ} (hne : x≠y),
      0<l2norm (x-y) := by
    intro d x y hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    apply Real.sqrt_pos.mpr
    apply Finset.sum_pos'
    · intro j hj;exact sq_nonneg _
    · refine ⟨i,Finset.mem_univ _,?_⟩
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
  have intermediate_cube_modulus_continuous : ∀ {d : ℕ} (g : (Fin d→ℝ)→ℝ) (B gamma : ℝ) (hgamma : 0<gamma) (hmod : ∀x∈unitCube d,∀y∈unitCube d,|g x-g y| ≤ B*(l2norm (x-y))^gamma),
      ContinuousOn g (unitCube d) := by
    intro d g B gamma hgamma hmod
    intro x hx
    change Filter.Tendsto g (nhdsWithin x (unitCube d)) (nhds (g x))
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hc : Continuous (fun y:Fin d→ℝ=>B*(l2norm (y-x))^gamma) := by
      apply continuous_const.mul
      apply (Real.continuous_rpow_const (le_of_lt hgamma)).comp
      unfold l2norm
      fun_prop
    have ht : Filter.Tendsto (fun y:Fin d→ℝ=>B*(l2norm (y-x))^gamma)
        (nhdsWithin x (unitCube d)) (nhds 0) := by
      have hh : Filter.Tendsto (fun y:Fin d→ℝ=>B*(l2norm (y-x))^gamma)
          (nhdsWithin x (unitCube d)) (nhds (B*(l2norm (x-x))^gamma)) :=
        (hc.continuousAt (x:=x)).tendsto.mono_left nhdsWithin_le_nhds
      simpa [l2norm,Real.zero_rpow (ne_of_gt hgamma)] using hh
    apply squeeze_zero' (Filter.Eventually.of_forall (fun y=>norm_nonneg (g y-g x))) ?_ ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [Real.norm_eq_abs] using hmod y hy x hx
  have intermediate_cube_ratio_holder_continuous : ∀ {d : ℕ} (g : (Fin d→ℝ)→ℝ) (B gamma : ℝ) (hgamma : 0<gamma) (hmod : ∀x∈unitCube d,∀y∈unitCube d,x≠y→|g x-g y|/(l2norm (x-y))^gamma ≤ B),
      ContinuousOn g (unitCube d) := by
    intro d g B gamma hgamma hmod
    apply intermediate_cube_modulus_continuous g B gamma hgamma
    intro x hx y hy
    by_cases heq : x=y
    · subst y
      simp [l2norm,Real.zero_rpow (ne_of_gt hgamma)]
    · have hp : 0<(l2norm (x-y))^gamma := Real.rpow_pos_of_pos (intermediate_l2norm_sub_pos heq) _
      exact (div_le_iff₀ hp).mp (hmod x hx y hy heq)
  have intermediate_HolderClass_top_continuous : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d→ℝ)→ℝ} (hf : f∈HolderClass d s B) (hgamma : 0<s-((Nat.ceil s:ℝ)-1)) (w : Fin d→ℕ) (hw : midxNorm w=Nat.ceil s-1),
      ContinuousOn (partialDeriv f w) (unitCube d) := by
    intro d s B f hf hgamma w hw
    exact intermediate_cube_ratio_holder_continuous (partialDeriv f w) B _ hgamma (hf.2.2 w hw)
  have intermediate_HolderClass_all_list_diff : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f∈HolderClass d s B),
      ∀l : List (Fin d),l.length<Nat.ceil s-1 → DifferentiableOn ℝ (iterDirDeriv l f) (unitCube d) := by
    intro d s B f hf
    apply intermediate_all_list_differentiable
    intro w hw
    exact hf.1 w (by omega)
  have intermediate_HolderClass_contDiffOn : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hs : 0<s) (hf : f∈HolderClass d s B),
      ContDiffOn ℝ ((Nat.ceil s-1 : ℕ) : WithTop ℕ∞) f (unitCube d) := by
    intro d s B f hs hf
    have hgamma : 0<s-((Nat.ceil s:ℝ)-1) := by linarith [Nat.ceil_lt_add_one hs.le]
    have hd := intermediate_HolderClass_all_list_diff hf
    apply intermediate_contDiff_of_all_lists d (Nat.ceil s-1) f hd
    apply intermediate_all_list_continuous
    · intro w hw
      exact hf.1 w (by omega)
    · intro w hw
      exact intermediate_HolderClass_top_continuous hf hgamma w hw
  have intermediate_HolderClass_iter_perm : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f∈HolderClass d s B) {a b : List (Fin d)} (hp : a.Perm b) (hlen : a.length ≤ Nat.ceil s-1),
      Set.EqOn (iterDirDeriv a f) (iterDirDeriv b f) (unitCube d) := by
    intro d s B f hf a b hp hlen
    exact intermediate_iter_perm_of_diff d (Nat.ceil s-1) f (intermediate_HolderClass_all_list_diff hf) hp hlen
  have intermediate_partialDeriv_compose : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f∈HolderClass d s B) (α β : Fin d → ℕ) (horder : midxNorm α+midxNorm β ≤ Nat.ceil s-1),
      Set.EqOn (partialDeriv (partialDeriv f α) β) (partialDeriv f (α+β)) (unitCube d) := by
    intro d s B f hf α β horder
    have hp : ((midxDirs α)++(midxDirs β)).Perm (midxDirs (α+β)) := by
      apply List.perm_iff_count.mpr
      intro j
      simp only [List.count_append,intermediate_midxDirs_count,Pi.add_apply]
    have hh := intermediate_HolderClass_iter_perm hf hp (by
      simpa only [List.length_append,intermediate_midxDirs_length] using horder)
    intro x hx
    simpa only [partialDeriv,intermediate_iter_append] using hh hx
  have intermediate_iterDirDeriv_contDiff : ∀ (d k : ℕ) (l : List (Fin d)) (f : (Fin d → ℝ) → ℝ) (hf : ContDiffOn ℝ (l.length+k) f (unitCube d)),
      ContDiffOn ℝ k (iterDirDeriv l f) (unitCube d) := by
    intro d k l f hf
    induction l generalizing f with
    | nil => simpa [iterDirDeriv] using hf
    | cons j l ih =>
      have hdf : ContDiffOn ℝ (l.length+k) (fderivWithin ℝ f (unitCube d)) (unitCube d) :=
        hf.fderivWithin (intermediate_cube_uniqueDiff d) (by
          exact_mod_cast (show l.length+k+1 ≤ (j::l).length+k by simp only [List.length_cons]; omega))
      exact ih (dirDeriv j f) (hdf.clm_apply contDiffOn_const)
  have intermediate_HolderClass_partial_contDiff : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hs : 0<s) (hf : f∈HolderClass d s B) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1),
      ContDiffOn ℝ ((Nat.ceil s-1-midxNorm α : ℕ) : WithTop ℕ∞) (partialDeriv f α) (unitCube d) := by
    intro d s B f hs hf α hα
    apply intermediate_iterDirDeriv_contDiff
    apply (intermediate_HolderClass_contDiffOn hs hf).of_le
    rw [intermediate_midxDirs_length]
    have he : midxNorm α+(Nat.ceil s-1-midxNorm α)=Nat.ceil s-1 := by omega
    exact_mod_cast (le_of_eq he)
  have intermediate_midxNorm_add : ∀ {d : ℕ} (α β : Fin d → ℕ),
      midxNorm (α+β)=midxNorm α+midxNorm β := by
    intro d α β
    simp only [midxNorm,Pi.add_apply,Finset.sum_add_distrib]
  have intermediate_HolderClass_partial : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hs : 0<s) (hf : f∈HolderClass d s B) (α : Fin d → ℕ) (hα : midxNorm α ≤ Nat.ceil s-1),
      partialDeriv f α ∈ HolderClass d (s-(midxNorm α:ℝ)) B := by
    intro d s B f hs hf α hα
    have hc : Nat.ceil (s-(midxNorm α:ℝ))=Nat.ceil s-midxNorm α := Nat.ceil_sub_natCast s _
    have ho : Nat.ceil (s-(midxNorm α:ℝ))-1=Nat.ceil s-1-midxNorm α := by omega
    have hreg := intermediate_HolderClass_partial_contDiff hs hf α hα
    refine ⟨?_,?_,?_⟩
    · intro w hw
      have hh : ContDiffOn ℝ (1:ℕ) (partialDeriv (partialDeriv f α) w) (unitCube d) := by
        apply intermediate_iterDirDeriv_contDiff
        apply hreg.of_le
        rw [intermediate_midxDirs_length]
        exact_mod_cast (show midxNorm w+1 ≤ Nat.ceil s-1-midxNorm α by omega)
      exact hh.differentiableOn (by norm_num)
    · intro w hw x hx
      have ha : midxNorm α+midxNorm w ≤ Nat.ceil s-1 := by omega
      rw [intermediate_partialDeriv_compose hf α w ha hx]
      exact hf.2.1 (α+w) (by rw [intermediate_midxNorm_add]; exact ha) x hx
    · intro w hw x hx y hy hxy
      have ha : midxNorm α+midxNorm w ≤ Nat.ceil s-1 := by omega
      rw [intermediate_partialDeriv_compose hf α w ha hx,intermediate_partialDeriv_compose hf α w ha hy]
      have hγ : s-(midxNorm α:ℝ)-((Nat.ceil (s-(midxNorm α:ℝ)):ℝ)-1)=s-((Nat.ceil s:ℝ)-1) := by
        rw [hc,Nat.cast_sub (show midxNorm α ≤ Nat.ceil s by omega)]
        ring
      rw [hγ]
      exact hf.2.2 (α+w) (by rw [intermediate_midxNorm_add]; omega) x hx y hy hxy
  have intermediate_HolderClass_bound_nonneg : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f∈HolderClass d s B),
      0 ≤ B := by
    intro d s B f hf
    have hh := hf.2.1 (fun _=>0) (by simp [midxNorm]) 0 (by simp [unitCube])
    exact (abs_nonneg _).trans hh
  have intermediate_dirDeriv_affine_pullback : ∀ (d p : ℕ) (e : Fin p → Fin d) (L : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) (c : Fin d → ℝ) (hbasis : ∀j,L (dirVec j)=dirVec (e j)) (hmaps : Set.MapsTo (fun x=>L x+c) (unitCube p) (unitCube d)) (g : (Fin d → ℝ) → ℝ) (hg : DifferentiableOn ℝ g (unitCube d)) (j : Fin p),
      Set.EqOn (dirDeriv j (fun x=>g (L x+c)))
        (fun x=>dirDeriv (e j) g (L x+c)) (unitCube p) := by
    intro d p e L c hbasis hmaps g hg j
    intro x hx
    have hφ : HasFDerivAt (fun x : Fin p → ℝ=>L x+c) L x := by
      simpa only [add_zero] using L.hasFDerivAt.add_const c
    have hh := (hg (L x+c) (hmaps hx)).hasFDerivWithinAt.comp x hφ.hasFDerivWithinAt hmaps
    change fderivWithin ℝ (fun x=>g (L x+c)) (unitCube p) x (dirVec j)=_
    have he := congrArg (fun T : (Fin p → ℝ) →L[ℝ] ℝ=>T (dirVec j))
      (hh.fderivWithin (intermediate_cube_uniqueDiff p x hx))
    exact he.trans (by simp only [ContinuousLinearMap.comp_apply,hbasis]; rfl)
  have intermediate_iterDirDeriv_affine_pullback : ∀ (d p N : ℕ) (e : Fin p → Fin d) (L : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) (c : Fin d → ℝ) (hbasis : ∀j,L (dirVec j)=dirVec (e j)) (hmaps : Set.MapsTo (fun x=>L x+c) (unitCube p) (unitCube d)) (g : (Fin d → ℝ) → ℝ) (hdiff : ∀l : List (Fin d),l.length<N → DifferentiableOn ℝ (iterDirDeriv l g) (unitCube d)) (l : List (Fin p)) (hl : l.length ≤ N),
      Set.EqOn (iterDirDeriv l (fun x=>g (L x+c)))
        (fun x=>iterDirDeriv (l.map e) g (L x+c)) (unitCube p) := by
    intro d p N e L c hbasis hmaps g hdiff l hl
    induction l generalizing g N with
    | nil => intro x hx; rfl
    | cons j l ih =>
      have hg : DifferentiableOn ℝ g (unitCube d) := hdiff [] (by simp only [List.length_nil]; simp only [List.length_cons] at hl; omega)
      have he := intermediate_dirDeriv_affine_pullback d p e L c hbasis hmaps g hg j
      have hlow : ∀a : List (Fin d),a.length<N-1 → DifferentiableOn ℝ (iterDirDeriv a (dirDeriv (e j) g)) (unitCube d) := by
        intro a ha
        exact hdiff (e j::a) (by simp only [List.length_cons]; omega)
      have hh := ih (N-1) (dirDeriv (e j) g) hlow (by simp only [List.length_cons] at hl; omega)
      exact (intermediate_iter_congr l he).trans hh
  have intermediate_HolderClass_iter_bound : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hf : f∈HolderClass d s B) (l : List (Fin d)) (hl : l.length ≤ Nat.ceil s-1) (x : Fin d → ℝ) (hx : x∈unitCube d),
      |iterDirDeriv l f x| ≤ B := by
    intro d s B f hf l hl x hx
    have he := intermediate_HolderClass_iter_perm hf (intermediate_list_perm_midxDirs l) hl
    rw [he hx]
    exact hf.2.1 (fun j=>l.count j) (by
      rw [←intermediate_midxDirs_length,←(intermediate_list_perm_midxDirs l).length_eq]
      exact hl) x hx
  have intermediate_HolderClass_iter_modulus : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hs : 0<s) (hf : f∈HolderClass d s B) (l : List (Fin d)) (hl : l.length=Nat.ceil s-1) (x : Fin d → ℝ) (hx : x∈unitCube d) (y : Fin d → ℝ) (hy : y∈unitCube d),
      |iterDirDeriv l f x-iterDirDeriv l f y| ≤ B*(l2norm (x-y))^(s-((Nat.ceil s:ℝ)-1)) := by
    intro d s B f hs hf l hl x hx y hy
    have hγ : 0<s-((Nat.ceil s:ℝ)-1) := by linarith [Nat.ceil_lt_add_one hs.le]
    by_cases heq : x=y
    · subst y
      simp [l2norm,Real.zero_rpow hγ.ne']
    · have he := intermediate_HolderClass_iter_perm hf (intermediate_list_perm_midxDirs l) hl.le
      rw [he hx,he hy]
      have hw : midxNorm (fun j=>l.count j)=Nat.ceil s-1 := by
        rw [←intermediate_midxDirs_length,←(intermediate_list_perm_midxDirs l).length_eq,hl]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (intermediate_l2norm_sub_pos heq) _)).mp
        (hf.2.2 (fun j=>l.count j) hw x hx y hy heq)
  have intermediate_HolderClass_affine_pullback : ∀ (d p : ℕ) (e : Fin p → Fin d) (L : (Fin p → ℝ) →L[ℝ] (Fin d → ℝ)) (c : Fin d → ℝ) (hbasis : ∀j,L (dirVec j)=dirVec (e j)) (hmaps : Set.MapsTo (fun x=>L x+c) (unitCube p) (unitCube d)) (hcontract : ∀x y : Fin p → ℝ,l2norm ((L x+c)-(L y+c)) ≤ l2norm (x-y)) (s B : ℝ) (hs : 0<s) (g : (Fin d → ℝ) → ℝ) (hg : g∈HolderClass d s B),
      (fun x=>g (L x+c))∈HolderClass p s B := by
    intro d p e L c hbasis hmaps hcontract s B hs g hg
    have hB := intermediate_HolderClass_bound_nonneg hg
    have hlin : ∀w : Fin p → ℕ,midxNorm w ≤ Nat.ceil s-1 →
        Set.EqOn (partialDeriv (fun x=>g (L x+c)) w)
          (fun x=>iterDirDeriv ((midxDirs w).map e) g (L x+c)) (unitCube p) := by
      intro w hw
      exact intermediate_iterDirDeriv_affine_pullback d p (Nat.ceil s-1) e L c hbasis hmaps g
        (intermediate_HolderClass_all_list_diff hg) (midxDirs w)
        (by simpa only [intermediate_midxDirs_length] using hw)
    have hφ : DifferentiableOn ℝ (fun x : Fin p → ℝ=>L x+c) (unitCube p) :=
      (L.differentiable.add_const c).differentiableOn
    refine ⟨?_,?_,?_⟩
    · intro w hw
      have hd := intermediate_HolderClass_all_list_diff hg ((midxDirs w).map e) (by
        simp only [List.length_map,intermediate_midxDirs_length]
        omega)
      exact (hd.comp hφ hmaps).congr (hlin w (by omega))
    · intro w hw x hx
      rw [hlin w hw hx]
      exact intermediate_HolderClass_iter_bound hg ((midxDirs w).map e)
        (by simpa only [List.length_map,intermediate_midxDirs_length] using hw) _ (hmaps hx)
    · intro w hw x hx y hy hxy
      rw [hlin w hw.le hx,hlin w hw.le hy]
      have hm := intermediate_HolderClass_iter_modulus hs hg ((midxDirs w).map e)
        (by simpa only [List.length_map,intermediate_midxDirs_length] using hw) _ (hmaps hx) _ (hmaps hy)
      have hγ : 0<s-((Nat.ceil s:ℝ)-1) := by linarith [Nat.ceil_lt_add_one hs.le]
      apply (div_le_iff₀ (Real.rpow_pos_of_pos (intermediate_l2norm_sub_pos hxy) _)).mpr
      exact hm.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Real.sqrt_nonneg _) (hcontract x y) hγ.le) hB)
  intro d p e L c hbasis hmaps hcontract s B hs f hf α hα
  have hceilpos : 0<Nat.ceil s := Nat.ceil_pos.mpr hs
  have hσ : 0<s-(midxNorm α:ℝ) := by
    have hh : (midxNorm α:ℝ)+1 ≤ (Nat.ceil s:ℝ) := by exact_mod_cast (show midxNorm α+1 ≤ Nat.ceil s by omega)
    linarith [Nat.ceil_lt_add_one hs.le]
  exact statopia_math_node_40628559_352dc6f1 hσ
    (intermediate_HolderClass_affine_pullback d p e L c hbasis hmaps hcontract (s-(midxNorm α:ℝ)) B hσ _
      (intermediate_HolderClass_partial hs hf α hα))
  /- @proof-region region.native.RawPassiveHolder end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_raw_passive_MemHolder

