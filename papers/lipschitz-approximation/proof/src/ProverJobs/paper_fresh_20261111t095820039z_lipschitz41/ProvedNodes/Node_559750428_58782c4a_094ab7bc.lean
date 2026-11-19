import Lean
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Vocabulary
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.Base
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_1518122441_bfefa887_d64cb99e
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ProvedNodes.Node_1553051108_44205cf2_868e6bd5
import ProverJobs.paper_fresh_20261111t095820039z_lipschitz41.ExternalNodes.Node_a560fb48608b4fa9877f

namespace PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41

run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `LNN.FNNRep then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.LNN.FNNRep))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.LNN.FNNRep
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))
open _root_.PaperProofTasks.paper_fresh_20261111t095820039z_lipschitz41.Statlib.Imported

namespace Statlib.Imported
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib))
run_cmd do
  if (← _root_.Lean.MonadEnv.getEnv).isNamespace `Statlib.Imported then
    _root_.Lean.Elab.Command.elabCommand (← `(command| open _root_.Statlib.Imported))

set_option autoImplicit false in
theorem statopia_math_node_559750428_58782c4a : ∀ (d : ℕ) (hd : 1 ≤ d) (s : ℝ)
    (hs : (d : ℝ) / 2 + 1 < s) (B : ℝ) (hB : 0 < B) (f : (Fin d → ℝ) → ℝ)
    (hf : LNN.holderClass d s B f),
    PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.HolderClass
      d s (Nat.ceil s - 1) 1 (fun x => f x / B) := by
  /- @proof-region region.target-node.session.622a83afb72fa9e4 begin -/
  intro d hd s hs B hB f hf
  have hS : Set.Icc (0 : Fin d → ℝ) 1 = LNN.cube d := by
    ext x
    simp [LNN.cube, Pi.le_def]
  have hbas : ∀ i : Fin d, Pi.single i (1 : ℝ) = LNN.stdBasis i := by
    intro i
    funext j
    by_cases h : j = i
    · subst h
      simp [LNN.stdBasis]
    · simp [LNN.stdBasis, Pi.single, Function.update, h]
  have hcongr : ∀ (g₁ g₂ : (Fin d → ℝ) → ℝ), (∀ y ∈ LNN.cube d, g₁ y = g₂ y) →
      ∀ x ∈ LNN.cube d,
      fderivWithin ℝ g₁ (LNN.cube d) x = fderivWithin ℝ g₂ (LNN.cube d) x := by
    intro g₁ g₂ h x hx
    exact fderivWithin_congr h (h x hx)
  have hstep : ∀ (i : Fin d) (g : (Fin d → ℝ) → ℝ),
      (fun z => fderivWithin ℝ g (Set.Icc (0 : Fin d → ℝ) 1) z (Pi.single i 1))
        = LNN.partialWithin i (LNN.cube d) g := by
    intro i g
    funext z
    show fderivWithin ℝ g (Set.Icc (0 : Fin d → ℝ) 1) z (Pi.single i 1)
      = fderivWithin ℝ g (LNN.cube d) z (LNN.stdBasis i)
    rw [hS, hbas i]
  have hpkg : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList l g
        = l.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g := by
    intro l
    induction l with
    | nil =>
        intro g
        rfl
    | cons j js ih =>
        intro g
        have h1 :
            PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList
                (j :: js) g
              = PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList
                js (fun z => fderivWithin ℝ g (Set.Icc (0 : Fin d → ℝ) 1) z (Pi.single j 1)) :=
          rfl
        rw [h1, hstep j g, ih]
        rfl
  have hiter : ∀ (n : ℕ) (i : Fin d) (g : (Fin d → ℝ) → ℝ),
      (List.replicate n i).foldl (fun h k => LNN.partialWithin k (LNN.cube d) h) g
        = (LNN.partialWithin i (LNN.cube d))^[n] g := by
    intro n
    induction n with
    | zero =>
        intro i g
        rfl
    | succ n ih =>
        intro i g
        rw [List.replicate_succ]
        show (List.replicate n i).foldl (fun h k => LNN.partialWithin k (LNN.cube d) h)
            (LNN.partialWithin i (LNN.cube d) g) = (LNN.partialWithin i (LNN.cube d))^[n + 1] g
        have hshift : ∀ (m : ℕ),
            (LNN.partialWithin i (LNN.cube d))^[m] ((LNN.partialWithin i (LNN.cube d)) g)
              = (LNN.partialWithin i (LNN.cube d))^[m + 1] g := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
              exact congrArg (LNN.partialWithin i (LNN.cube d)) ihm
        rw [ih i (LNN.partialWithin i (LNN.cube d) g)]
        exact hshift n
  have hconv : Convex ℝ (LNN.cube d) := by
    rw [LNN.cube]
    exact convex_pi (fun _ _ => convex_Icc 0 1)
  have hint : (interior (LNN.cube d)).Nonempty := by
    refine ⟨fun _ => (1 : ℝ) / 2, ?_⟩
    rw [LNN.cube, interior_pi_set Set.finite_univ, Set.mem_univ_pi, interior_Icc]
    intro i
    norm_num
  have hUD : UniqueDiffOn ℝ (LNN.cube d) := uniqueDiffOn_convex hconv hint
  have hcomp : IsCompact (LNN.cube d) := by
    rw [LNN.cube]
    exact isCompact_univ_pi (fun _ => ConditionallyCompleteLinearOrder.isCompact_Icc 0 1)
  have hfoldl_append : ∀ (l₁ l₂ : List (Fin d)) (g : (Fin d → ℝ) → ℝ),
      List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g (l₁ ++ l₂)
        = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h)
            (List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g l₁) l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ g
        rfl
    | cons i l₁ ih =>
        intro l₂ g
        exact ih l₂ (LNN.partialWithin i (LNN.cube d) g)
  have hfm_append : ∀ (l₁ l₂ : List (Fin d)) (r : Fin d → List (Fin d)),
      (l₁ ++ l₂).flatMap r = l₁.flatMap r ++ l₂.flatMap r := by
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ r
        rfl
    | cons a l₁ ih =>
        intro l₂ r
        show r a ++ (l₁ ++ l₂).flatMap r = (r a ++ l₁.flatMap r) ++ l₂.flatMap r
        rw [ih l₂ r, List.append_assoc]
  have hfm_single : ∀ (k : Fin d) (r : Fin d → List (Fin d)), [k].flatMap r = r k := by
    intro k r
    exact List.append_nil (r k)
  have hfold : ∀ (ks : List (Fin d)) (m : Fin d → ℕ) (g : (Fin d → ℝ) → ℝ),
      ks.foldr (fun k h => (LNN.partialWithin k (LNN.cube d))^[m k] h) g
        = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g
            (ks.reverse.flatMap (fun k => List.replicate (m k) k)) := by
    intro ks
    induction ks with
    | nil =>
        intro m g
        rfl
    | cons k ks ih =>
        intro m g
        calc (List.cons k ks).foldr (fun j h => (LNN.partialWithin j (LNN.cube d))^[m j] h) g
            = (LNN.partialWithin k (LNN.cube d))^[m k]
                (ks.foldr (fun j h => (LNN.partialWithin j (LNN.cube d))^[m j] h) g) := rfl
          _ = (LNN.partialWithin k (LNN.cube d))^[m k]
                (List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g
                  (ks.reverse.flatMap (fun j => List.replicate (m j) j))) := by rw [ih m g]
          _ = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h)
                (List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g
                  (ks.reverse.flatMap (fun j => List.replicate (m j) j)))
                (List.replicate (m k) k) := by rw [hiter]
          _ = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g
                ((ks.reverse.flatMap (fun j => List.replicate (m j) j)) ++ List.replicate (m k) k) := by
              rw [hfoldl_append]
          _ = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g
                ((List.cons k ks).reverse.flatMap (fun j => List.replicate (m j) j)) := by
              rw [List.reverse_cons, hfm_append, hfm_single]
  have hrep_rev : ∀ (n : ℕ) (k : Fin d), (List.replicate n k).reverse = List.replicate n k := by
    have hshift : ∀ (n : ℕ) (k : Fin d),
        List.replicate n k ++ [k] = k :: List.replicate n k := by
      intro n
      induction n with
      | zero =>
          intro k
          rfl
      | succ n ih =>
          intro k
          show k :: (List.replicate n k ++ [k]) = k :: k :: List.replicate n k
          rw [ih k]
    intro n
    induction n with
    | zero =>
        intro k
        rfl
    | succ n ih =>
        intro k
        rw [List.replicate_succ, List.reverse_cons, ih k, hshift n k]
  have hflat_rev : ∀ (l : List (Fin d)) (r : Fin d → List (Fin d)),
      (∀ k, (r k).reverse = r k) → l.reverse.flatMap r = (l.flatMap r).reverse := by
    intro l
    induction l with
    | nil =>
        intro r _
        rfl
    | cons a l ih =>
        intro r hr
        have hL : (List.cons a l).reverse.flatMap r = l.reverse.flatMap r ++ r a := by
          rw [List.reverse_cons, hfm_append]
          show l.reverse.flatMap r ++ List.flatMap r [a] = l.reverse.flatMap r ++ r a
          rw [hfm_single a r]
        have hR : (List.cons a l).flatMap r = r a ++ l.flatMap r := rfl
        rw [hL, hR, List.reverse_append, hr a, ih r hr]
  have hlen_g : ∀ (l : List (Fin d)) (r : Fin d → List (Fin d)),
      (l.flatMap r).length = (l.map (fun k => (r k).length)).sum := by
    intro l
    induction l with
    | nil =>
        intro r
        rfl
    | cons a l ih =>
        intro r
        show (r a ++ l.flatMap r).length = ((r a).length :: (l.map (fun k => (r k).length))).sum
        rw [List.length_append, ih r, List.sum_cons]
  have hsum_toFinset : ∀ (l : List (Fin d)) (f : Fin d → ℕ), l.Nodup →
      (l.map f).sum = l.toFinset.sum f := by
    intro l
    induction l with
    | nil =>
        intro f _
        rfl
    | cons x l ih =>
        intro f hnd
        have hx : x ∉ l.toFinset := by
          rw [List.mem_toFinset]
          exact (List.nodup_cons.mp hnd).1
        have htl : l.Nodup := (List.nodup_cons.mp hnd).2
        show (f x :: List.map f l).sum = (x :: l).toFinset.sum f
        rw [List.sum_cons, List.toFinset_cons, Finset.sum_insert hx, ih f htl]
  have hlen_mi : ∀ (a : Fin d → ℕ),
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).length
        = PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miSum a := by
    intro a
    show ((List.finRange d).flatMap (fun k => List.replicate (a k) k)).length = ∑ k, a k
    rw [hlen_g]
    simp only [List.length_replicate]
    rw [hsum_toFinset (List.finRange d) a (List.nodup_finRange d), List.toFinset_finRange]
  have hmi_rev : ∀ (a : Fin d → ℕ),
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse
        = (List.finRange d).reverse.flatMap (fun k => List.replicate (a k) k) := by
    intro a
    show ((List.finRange d).flatMap (fun k => List.replicate (a k) k)).reverse
      = (List.finRange d).reverse.flatMap (fun k => List.replicate (a k) k)
    exact (hflat_rev (List.finRange d) (fun k => List.replicate (a k) k)
      (fun k => hrep_rev (a k) k)).symm
  have hid : ∀ (a : Fin d → ℕ),
      LNN.multiDeriv a (LNN.cube d) f
        = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f
            ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse) := by
    intro a
    rw [hmi_rev a]
    exact hfold (List.finRange d) a f
  have hChainCongr : ∀ (l : List (Fin d)) (g₁ g₂ : (Fin d → ℝ) → ℝ),
      (∀ y ∈ LNN.cube d, g₁ y = g₂ y) → ∀ x ∈ LNN.cube d,
      List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g₁ l x
        = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g₂ l x := by
    intro l
    induction l with
    | nil =>
        intro g₁ g₂ h x hx
        exact h x hx
    | cons i l ih =>
        intro g₁ g₂ h x hx
        have h' : ∀ y ∈ LNN.cube d,
            LNN.partialWithin i (LNN.cube d) g₁ y = LNN.partialWithin i (LNN.cube d) g₂ y := by
          intro y hy
          exact congrArg (fun L => L (LNN.stdBasis i)) (hcongr g₁ g₂ h y hy)
        exact ih (LNN.partialWithin i (LNN.cube d) g₁) (LNN.partialWithin i (LNN.cube d) g₂) h' x hx
  have hDivStep : ∀ (i : Fin d) (g : (Fin d → ℝ) → ℝ), ∀ y ∈ LNN.cube d,
      LNN.partialWithin i (LNN.cube d) (fun z => g z / B) y
        = LNN.partialWithin i (LNN.cube d) g y / B := by
    intro i g y hy
    have hUDy : UniqueDiffWithinAt ℝ (LNN.cube d) y := hUD.uniqueDiffWithinAt hy
    have hfun : (fun z => g z / B) = (B⁻¹ • g : (Fin d → ℝ) → ℝ) := by
      funext z
      show g z / B = B⁻¹ * g z
      rw [div_eq_mul_one_div]
      ring
    have hderiv : fderivWithin ℝ (B⁻¹ • g) (LNN.cube d) y
        = B⁻¹ • fderivWithin ℝ g (LNN.cube d) y :=
      fderivWithin_const_smul_of_field (𝕜 := ℝ) (f := g) (s := LNN.cube d) (x := y) B⁻¹ hUDy
    show fderivWithin ℝ (fun z => g z / B) (LNN.cube d) y (LNN.stdBasis i)
        = fderivWithin ℝ g (LNN.cube d) y (LNN.stdBasis i) / B
    rw [hfun, hderiv, ContinuousLinearMap.smul_apply]
    show B⁻¹ * (fderivWithin ℝ g (LNN.cube d) y (LNN.stdBasis i))
        = fderivWithin ℝ g (LNN.cube d) y (LNN.stdBasis i) / B
    rw [div_eq_mul_one_div]
    ring
  have hDivChain : ∀ (l : List (Fin d)) (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      x ∈ LNN.cube d →
      List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) (fun z => g z / B) l x
        = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) g l x / B := by
    intro l
    induction l with
    | nil =>
        intro g x hx
        rfl
    | cons i l ih =>
        intro g x hx
        have hstep' : ∀ y ∈ LNN.cube d,
            LNN.partialWithin i (LNN.cube d) (fun z => g z / B) y
              = (fun z => LNN.partialWithin i (LNN.cube d) g z / B) y := by
          intro y hy
          exact hDivStep i g y hy
        have h1 : List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h)
              (fun z => g z / B) (i :: l) x
            = List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h)
                (fun z => LNN.partialWithin i (LNN.cube d) g z / B) l x :=
          hChainCongr l (LNN.partialWithin i (LNN.cube d) (fun z => g z / B))
            (fun z => LNN.partialWithin i (LNN.cube d) g z / B) hstep' x hx
        rw [h1, ih (LNN.partialWithin i (LNN.cube d) g) x hx]
        rfl
  have hscale : ∀ (c E : ℝ), c ≤ B * E → c / B ≤ E := by
    intro c E h
    have hBne : B ≠ 0 := ne_of_gt hB
    have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
    have hmul : c * B⁻¹ ≤ (B * E) * B⁻¹ := mul_le_mul_of_nonneg_right h (le_of_lt hBinv)
    have hone : B * B⁻¹ = 1 := mul_inv_cancel₀ hBne
    have hE : (B * E) * B⁻¹ = E := by
      calc (B * E) * B⁻¹ = E * (B * B⁻¹) := by ring
        _ = E * 1 := by rw [hone]
        _ = E := by ring
    rw [hE] at hmul
    calc c / B = c * B⁻¹ := by ring
      _ ≤ E := hmul
  have hsub_div : ∀ (c e : ℝ), c / B - e / B = (c - e) / B := by
    intro c e
    ring
  have hmd : ∀ (a : Fin d → ℕ),
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miSum a
        ≤ Nat.ceil s - 1 → ∀ z ∈ LNN.cube d,
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.multiDeriv a
          (fun w => f w / B) z
        = LNN.multiDeriv a (LNN.cube d) f z / B := by
    intro a ha z hz
    have hlen : (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).length
        ≤ Nat.ceil s - 1 := by
      rw [hlen_mi a]
      exact ha
    have hlenrev :
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse).length
          ≤ Nat.ceil s - 1 := by
      rw [List.length_reverse]
      exact hlen
    have hperm :
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse).Perm
          (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a) :=
      List.reverse_perm _
    have hchain := statopia_math_node_1518122441_bfefa887 d (Nat.ceil s - 1) f hf.1
      ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse)
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a)
      hperm hlenrev z hz
    have hdiv := hDivChain
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a) f z hz
    have hpkgz := congrFun (hpkg
      (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a)
      (fun w => f w / B)) z
    have hidz := congrFun (hid a) z
    show PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.derivList
        (PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a)
        (fun w => f w / B) z
      = LNN.multiDeriv a (LNN.cube d) f z / B
    rw [hpkgz, hdiv, hidz, hchain]
  have hPt : ∀ (a : Fin d → ℕ),
      PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miSum a
        ≤ Nat.ceil s - 1 → ∀ x ∈ LNN.cube d,
      |LNN.multiDeriv a (LNN.cube d) f x| ≤ B := by
    intro a ha x hx
    have hlen :
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse).length
          ≤ Nat.ceil s - 1 := by
      rw [List.length_reverse, hlen_mi a]
      exact ha
    have hcont : ContinuousOn (List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse))
        (LNN.cube d) :=
      statopia_math_node_1553051108_44205cf2 d (Nat.ceil s - 1) f hf.1 _ hlen
    have hbdd : BddAbove ((fun z => |List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse) z|)
        '' LNN.cube d) :=
      hcomp.bddAbove_image hcont.abs
    have hsup : sSup ((fun z => |List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse) z|)
        '' LNN.cube d) ≤ B := by
      have h := hf.2.1 a ha
      rw [hid a] at h
      exact h
    have hle : |List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse) x|
        ≤ sSup ((fun z => |List.foldl (fun h i => LNN.partialWithin i (LNN.cube d) h) f
        ((PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miList a).reverse) z|)
        '' LNN.cube d) :=
      le_csSup hbdd ⟨x, hx, rfl⟩
    rw [hid a]
    exact le_trans hle hsup
  refine ⟨?_, ?_⟩
  · intro a ha x hx
    have hx' : x ∈ LNN.cube d := by
      rw [← hS]
      exact hx
    rw [hmd a ha x hx', abs_div, abs_of_pos hB]
    exact hscale _ _ (by
      rw [mul_one]
      exact hPt a ha x hx')
  · intro a ha x hx y hy hne
    have hx' : x ∈ LNN.cube d := by
      rw [← hS]
      exact hx
    have hy' : y ∈ LNN.cube d := by
      rw [← hS]
      exact hy
    have ha' :
        PaperProofTasks.job_paper_9d36a24ba0204bbdb87808c7b65712b0.Paper9d36.miSum a
          ≤ Nat.ceil s - 1 := by
      rw [ha]
    rw [hmd a ha' x hx', hmd a ha' y hy', hsub_div, abs_div, abs_of_pos hB, one_mul]
    exact hscale _ _ (hf.2.2 a ha x hx' y hy' hne)
  /- @proof-region region.target-node.session.622a83afb72fa9e4 end -/

end Statlib.Imported

