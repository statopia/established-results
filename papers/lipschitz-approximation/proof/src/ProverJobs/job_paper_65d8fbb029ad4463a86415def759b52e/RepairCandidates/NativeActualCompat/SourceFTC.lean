import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base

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
theorem intermediate_source_first_derivative_FTC : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hs : 2<s) (hf : f∈HolderClass d s B) (j : Fin d) (x : Fin d → ℝ) (h : ℝ) (hmaps : Set.MapsTo (fun t : ℝ=>x+t•(h•dirVec j)) (Set.Icc (0:ℝ) 1) (unitCube d)),
    partialDeriv f (fun i=>([j] : List (Fin d)).count i) x-
      partialDeriv f (fun i=>([j] : List (Fin d)).count i) (x+h•dirVec j) =
      -2*h*∫t : ℝ in (0:ℝ)..1,
        partialDeriv f (fun i=>([j,j] : List (Fin d)).count i) (x+t•(h•dirVec j))/
          (midxFact (fun i=>([j,j] : List (Fin d)).count i):ℝ) := by
  /- @proof-region region.native.SourceFTC begin -/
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
  have intermediate_line_FTC : ∀ (d : ℕ) (g : (Fin d → ℝ) → ℝ) (hg : ContDiffOn ℝ (1:ℕ) g (unitCube d)) (x v : Fin d → ℝ) (hmaps : Set.MapsTo (fun t : ℝ=>x+t•v) (Set.Icc (0:ℝ) 1) (unitCube d)),
      g (x+v)-g x = ∫t : ℝ in (0:ℝ)..1,fderivWithin ℝ g (unitCube d) (x+t•v) v := by
    intro d g hg x v hmaps
    let φ : ℝ → Fin d → ℝ := fun t=>x+t•v
    have hd : DifferentiableOn ℝ g (unitCube d) := hg.differentiableOn (by norm_num)
    have hdf : ContinuousOn (fun y=>fderivWithin ℝ g (unitCube d) y v) (unitCube d) :=
      ((hg.fderivWithin (intermediate_cube_uniqueDiff d) (m:=0) (by norm_num)).continuousOn).clm_apply continuousOn_const
    have hcφ : Continuous φ := by dsimp [φ]; fun_prop
    have hc : ContinuousOn (fun t=>g (φ t)) (Set.Icc (0:ℝ) 1) := hg.continuousOn.comp hcφ.continuousOn hmaps
    have hci : ContinuousOn (fun t=>fderivWithin ℝ g (unitCube d) (φ t) v) (Set.uIcc (0:ℝ) 1) := by
      simpa only [Set.uIcc_of_le zero_le_one] using hdf.comp hcφ.continuousOn hmaps
    have hi : IntervalIntegrable (fun t=>fderivWithin ℝ g (unitCube d) (φ t) v) MeasureTheory.volume (0:ℝ) 1 := hci.intervalIntegrable
    have hder : ∀t∈Set.Ioo (0:ℝ) 1,HasDerivAt (fun t=>g (φ t)) (fderivWithin ℝ g (unitCube d) (φ t) v) t := by
      intro t ht
      have hφ : HasDerivAt φ v t := by
        simpa only [one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
      have hh := (hd (φ t) (hmaps ⟨ht.1.le,ht.2.le⟩)).hasFDerivWithinAt.comp_hasDerivWithinAt t hφ.hasDerivWithinAt hmaps
      exact hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hder hi
    simpa [φ] using hh.symm
  have intermediate_firstDerivative_line_FTC : ∀ {d : ℕ} {s B : ℝ} {f : (Fin d → ℝ) → ℝ} (hs : 2<s) (hf : f∈HolderClass d s B) (j : Fin d) (x : Fin d → ℝ) (h : ℝ) (hmaps : Set.MapsTo (fun t : ℝ=>x+t•(h•dirVec j)) (Set.Icc (0:ℝ) 1) (unitCube d)),
      dirDeriv j f x-dirDeriv j f (x+h•dirVec j) =
        -h*∫t : ℝ in (0:ℝ)..1,dirDeriv j (dirDeriv j f) (x+t•(h•dirVec j)) := by
    intro d s B f hs hf j x h hmaps
    have hceil : 2<Nat.ceil s := by exact_mod_cast hs.trans_le (Nat.le_ceil s)
    have hCf : ContDiffOn ℝ (2:ℕ) f (unitCube d) :=
      (intermediate_HolderClass_contDiffOn (by linarith) hf).of_le (by
        exact_mod_cast (show 2 ≤ Nat.ceil s-1 by omega))
    have hCg : ContDiffOn ℝ (1:ℕ) (dirDeriv j f) (unitCube d) :=
      (hCf.fderivWithin (intermediate_cube_uniqueDiff d) (m:=1) (by norm_num)).clm_apply contDiffOn_const
    have hh := intermediate_line_FTC d (dirDeriv j f) hCg x (h•dirVec j) hmaps
    have he : (fun t : ℝ=>fderivWithin ℝ (dirDeriv j f) (unitCube d) (x+t•(h•dirVec j)) (h•dirVec j)) =
        (fun t : ℝ=>h*dirDeriv j (dirDeriv j f) (x+t•(h•dirVec j))) := by
      funext t
      simp only [map_smul,dirDeriv,smul_eq_mul]
    rw [he,intervalIntegral.integral_const_mul] at hh
    linarith
  have intermediate_second_direction_factorial : ∀ (d : ℕ) (j : Fin d),
      midxFact (fun i=>([j,j] : List (Fin d)).count i)=2 := by
    intro d j
    have he : ∀i : Fin d,((([j,j] : List (Fin d)).count i).factorial)=(if i=j then 2 else 1) := by
      intro i
      by_cases hi : i=j
      · subst i; norm_num
      · simp [List.count_cons,hi,Ne.symm hi]
    simp only [midxFact,he]
    simp
  intro d s B f hs hf j x h hmaps
  have hceil : 2<Nat.ceil s := by exact_mod_cast hs.trans_le (Nat.le_ceil s)
  have h1 := intermediate_HolderClass_iter_perm hf (intermediate_list_perm_midxDirs ([j] : List (Fin d)))
    (by simp only [List.length_cons,List.length_nil]; omega)
  have h2 := intermediate_HolderClass_iter_perm hf (intermediate_list_perm_midxDirs ([j,j] : List (Fin d)))
    (by simp only [List.length_cons,List.length_nil]; omega)
  have hx0 : x∈unitCube d := by simpa using hmaps (show (0:ℝ)∈Set.Icc 0 1 by norm_num)
  have hx1 : x+h•dirVec j∈unitCube d := by simpa using hmaps (show (1:ℝ)∈Set.Icc 0 1 by norm_num)
  have hfirst0 := (intermediate_HolderClass_iter_perm hf (intermediate_list_perm_midxDirs ([j] : List (Fin d)))
    (by simp only [List.length_cons,List.length_nil]; omega)) hx0
  have hfirst1 := (intermediate_HolderClass_iter_perm hf (intermediate_list_perm_midxDirs ([j] : List (Fin d)))
    (by simp only [List.length_cons,List.length_nil]; omega)) hx1
  change dirDeriv j f x=partialDeriv f (fun i=>([j] : List (Fin d)).count i) x at hfirst0
  change dirDeriv j f (x+h•dirVec j)=partialDeriv f (fun i=>([j] : List (Fin d)).count i) (x+h•dirVec j) at hfirst1
  rw [←hfirst0,←hfirst1]
  have hh := intermediate_firstDerivative_line_FTC hs hf j x h hmaps
  have he : (∫t : ℝ in (0:ℝ)..1,dirDeriv j (dirDeriv j f) (x+t•(h•dirVec j))) =
      (∫t : ℝ in (0:ℝ)..1,partialDeriv f (fun i=>([j,j] : List (Fin d)).count i) (x+t•(h•dirVec j))) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t∈Set.Icc (0:ℝ) 1 := by simpa only [Set.uIcc_of_le zero_le_one] using ht
    exact h2 (hmaps ht')
  rw [he] at hh
  rw [intermediate_second_direction_factorial, Nat.cast_ofNat]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  norm_num at *
  nlinarith
  /- @proof-region region.native.SourceFTC end -/
end
end Statlib.Imported
#print axioms Statlib.Imported.intermediate_source_first_derivative_FTC

