import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Vocabulary
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.Base
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1155223469_00bf14c8_316538ef
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_1455910016_242a906e_2d08ea81
import ProverJobs.job_paper_15596a99336d44b286c1fa3b4c5c2e33.ProvedNodes.Node_2585676536_91b1ecb8_f2ed983a


open Statlib.Imported
open scoped BigOperators
open Statlib.Imported.HolderApprox
open Statlib.Imported.HolderApprox.ReLUNet
open HolderApprox

namespace Statlib.Imported
open scoped BigOperators
noncomputable section
open HolderApprox

set_option autoImplicit false in
theorem nodal_parity_scan_06c4c8b0 : ∀ (J m q : ℕ) (hJ : 1 ≤ J) (hq : 1 ≤ q)
    (i : Fin q → Fin m),
    let K : ℕ := 2 ^ J
    let h : ℝ := TaylorDyadic.mesh J
    let H : Fin 2 → ℝ → ℝ := TaylorDyadic.nodalHat J
    ∃ N : VectorReLUNet m (m + 3 * q) (2 * q * (K + 2)),
      N.width ≤ m + 3 * q + 6 ∧
      N.ssnp ≤ Real.rpow 2 ((q : ℝ) / 2) * Real.exp (3 * (q : ℝ) / 4) ∧
      (∀ (w : Fin m → ℝ), (∀ k : Fin m, 0 ≤ w k) →
        (∀ j : Fin q, w (i j) ≤ 1) →
        (∀ k : Fin m, N.eval w (Fin.castAdd (3 * q) k) = w k) ∧
        (∀ (j : Fin q) (b : Fin 2),
          N.eval w ⟨m + 3 * j.val + b.val, by have hj := j.isLt; have hb := b.isLt; omega⟩ =
            Real.rpow h (3 / 2) * H b (w (i j))) ∧
        (∀ j : Fin q,
          N.eval w ⟨m + 3 * j.val + 2, by have hj := j.isLt; omega⟩ =
            Real.rpow h (3 / 2) * max (H 0 (w (i j))) (H 1 (w (i j))))) ∧
      (∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → ∀ b : Fin 2,
        H b u ∈ Set.Icc (0 : ℝ) 1) := by
  /- @proof-region region.target-node.session.6946ef3143b9e872 begin -/
  classical
  intro J m q hJ hq i
  let K : ℕ := 2 ^ J
  let h : ℝ := TaylorDyadic.mesh J
  let H := TaylorDyadic.nodalHat J
  change ∃ N : VectorReLUNet m (m + 3 * q) (2 * q * (K + 2)), _
  have hpos : 0 < h := by dsimp [h, TaylorDyadic.mesh]; positivity
  have hm : 0 < m := (i ⟨0, by omega⟩).isLt |> Nat.zero_lt_of_lt
  let M := m + 3 * q
  have hM : 3 ≤ M := by dsimp [M]; omega
  let input : Fin m → Fin M := Fin.castAdd (3 * q)
  let slot (j : Fin q) (b : Fin 3) : Fin M :=
    ⟨m + 3 * j.val + b.val, by have hj := j.isLt; have hb := b.isLt; dsimp [M]; omega⟩
  have hsinj : Function.Injective (fun p : Fin q × Fin 3 => slot p.1 p.2) := by
    rintro ⟨j,b⟩ ⟨k,c⟩ e
    have ee := congrArg Fin.val e
    change m + 3 * j.val + b.val = m + 3 * k.val + c.val at ee
    have hb := b.isLt
    have hc := c.isLt
    have ej : j = k := Fin.ext (by omega)
    have eb : b = c := Fin.ext (by omega)
    cases ej
    cases eb
    rfl
  have hinput_slot (k : Fin m) (j : Fin q) (b : Fin 3) : input k ≠ slot j b := by
    intro e
    have ee := congrArg Fin.val e
    change k.val = m + 3 * j.val + b.val at ee
    have hk := k.isLt
    omega
  have compose := split_network_calculus_91b1ecb8.1
  have pad := split_network_calculus_91b1ecb8.2.2.1
  have maxGate := split_tent_gates_242a906e.1
  have insertGate := split_tent_gates_242a906e.2.1
  have layerNN {d e L : ℕ} (N : VectorReLUNet d e L) (k : Fin (L + 1)) :
      0 ≤ N.layerSSNP k := by
    apply Real.sSup_nonneg
    rintro _ ⟨I, T, _, _, rfl⟩
    unfold VectorReLUNet.submatrixNorm
    split <;> positivity
  have netNN {d e L : ℕ} (N : VectorReLUNet d e L) : 0 ≤ N.ssnp :=
    Finset.prod_nonneg (fun _ _ => layerNN N _)
  let B := M + 6
  let Good (d e L : ℕ) (c : ℝ) (S : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → Fin e → ℝ) :=
    ∃ N : VectorReLUNet d e L, N.width ≤ B ∧ N.ssnp ≤ c ∧ Set.EqOn N.eval f S
  have seq {d e a l r : ℕ} {c v : ℝ} {S : Set (Fin d → ℝ)} {T : Set (Fin e → ℝ)}
      {f : (Fin d → ℝ) → Fin e → ℝ} {g : (Fin e → ℝ) → Fin a → ℝ}
      (hv : 0 ≤ v) (hf : Good d e l c S f) (hg : Good e a r v T g)
      (hst : Set.MapsTo f S T) : Good d a (l + r) (v * c) S (g ∘ f) := by
    obtain ⟨F, hFw, hFc, hFe⟩ := hf
    obtain ⟨G, hGw, hGv, hGe⟩ := hg
    obtain ⟨P, hPe, hPw, hPs⟩ := compose d e a l r F G
    refine ⟨P, hPw.trans (max_le hFw hGw), hPs.trans (mul_le_mul hGv hFc (netNN F) hv), ?_⟩
    intro x hx
    rw [hPe]
    change G.eval (F.eval x) = g (f x)
    rw [hFe hx, hGe (hst hx)]
  have wire {d e r : ℕ} (hd : 0 < d) (he : 0 < e) (hk : max d e ≤ B)
      (f : Fin e → Option (Fin d))
      (hf : ∀ k, (Finset.univ.filter (fun j => f j = some k)).card ≤ r) :
      Good d e 0 (Real.sqrt (r : ℝ)) Set.univ (fun x j => (f j).elim 0 x) := by
    obtain ⟨N, hw, hs, _, hev⟩ := split_affine_coordinate_wiring_00bf14c8 d e r hd he f hf
    refine ⟨N, hw.trans hk, hs, ?_⟩
    intro x _
    funext j
    change N.eval x j = (f j).elim 0 x
    rw [hev x j]
    cases f j <;> rfl
  have single {d e : ℕ} (f : Fin e → Option (Fin d))
      (hf : ∀ a b k, f a = some k → f b = some k → a = b) :
      ∀ k, (Finset.univ.filter (fun j => f j = some k)).card ≤ 1 := by
    intro k
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact hf a b k (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have rewire {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hk : max d e ≤ B)
      (f : Fin e → Fin d) (hf : Function.Injective f) :
      Good d e 0 1 Set.univ (fun x => x ∘ f) := by
    have hh := wire (r := 1) hd he hk (some ∘ f) (single _ (by
      intro a b k ha hb
      apply hf
      simpa using ha.trans hb.symm))
    simpa using hh
  have weaken {d e l : ℕ} {c : ℝ} {S T : Set (Fin d → ℝ)}
      {f g : (Fin d → ℝ) → Fin e → ℝ} (hn : Good d e l c T g)
      (hst : S ⊆ T) (hfg : Set.EqOn g f S) : Good d e l c S f := by
    obtain ⟨N, hw, hc, he⟩ := hn
    exact ⟨N, hw, hc, fun x hx => (he (hst hx)).trans (hfg hx)⟩
  have pairPerm {d : ℕ} {a b p t : Fin d} (hab : a ≠ b) (hpt : p ≠ t) :
      ∃ E : Fin d ≃ Fin d, E p = a ∧ E t = b := by
    let E₀ := Equiv.swap p a
    let c := E₀.symm b
    have hpc : p ≠ c := by
      intro e
      have he : E₀ p = b := by rw [e]; exact E₀.apply_symm_apply b
      exact hab ((Equiv.swap_apply_left p a).symm.trans he)
    refine ⟨(Equiv.swap t c).trans E₀, ?_, ?_⟩
    · change E₀ (Equiv.swap t c p) = a
      rw [Equiv.swap_apply_of_ne_of_ne hpt hpc]
      exact Equiv.swap_apply_left p a
    · change E₀ (Equiv.swap t c t) = b
      rw [Equiv.swap_apply_left]
      exact E₀.apply_symm_apply b
  let nn (d : ℕ) : Set (Fin d → ℝ) := {x | ∀ k, 0 ≤ x k}
  let upd {d : ℕ} (a : Fin d) (v : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
    fun k => if k = a then v else x k
  let tent (a : ℕ) (u : ℝ) := Real.sqrt h * (h - |u - (a : ℝ) * h|)
  have ins : ∀ (d : ℕ), 2 ≤ d → d ≤ M → ∀ (a b : Fin d), a ≠ b → ∀ (l : ℕ),
      Good d d 2 (Real.sqrt (1 + h)) {x | x ∈ nn d ∧ x b ≤ 1}
        (fun x => upd a (max (x a) (tent l (x b))) x) := by
    intro d hd hdM
    obtain ⟨n, rfl⟩ : ∃ n, d = 2 + n := ⟨d - 2, by omega⟩
    intro a b hab l
    let p : Fin (2 + n) := Fin.castAdd n (0 : Fin 2)
    let t : Fin (2 + n) := Fin.castAdd n (1 : Fin 2)
    have hpt : p ≠ t := by intro e; have ee := congrArg Fin.val e; simp [p, t] at ee
    obtain ⟨E, he0, he1⟩ := pairPerm hab hpt
    have hpw : max (2 + n) (2 + n) ≤ B := by dsimp [B]; omega
    have hew := rewire (by omega : 0 < 2 + n) (by omega) hpw E E.injective
    have hiw := rewire (by omega : 0 < 2 + n) (by omega) hpw E.symm E.symm.injective
    obtain ⟨G, hw, h0, h1, h2, hev⟩ := insertGate 1 n le_rfl (Real.sqrt h)
      ((l : ℝ) * h) (2 * h) (fun _ => 0) (fun _ => 0) (Real.sqrt_nonneg _) (by simp) (by positivity)
    have hw' : G.width ≤ B := by dsimp [B]; omega
    have h0' : G.layerSSNP 0 ≤ Real.sqrt (1 + h) := by
      simpa [Real.sq_sqrt hpos.le] using h0
    have hs : G.ssnp ≤ Real.sqrt (1 + h) := by
      unfold VectorReLUNet.ssnp
      have hh := Finset.prod_le_prod (f := G.layerSSNP)
        (g := Fin.cons (Real.sqrt (1 + h)) (fun _ : Fin 2 => 1))
        (s := Finset.univ) (fun k _ => layerNN G k) (by
          intro k _
          refine Fin.cases h0' (fun k => ?_) k
          refine Fin.cases h1 (fun k => ?_) k
          refine Fin.cases h2 (fun k => Fin.elim0 k) k)
      simpa [Fin.prod_univ_succ] using hh
    have gate : Good (2 + n) (2 + n) 2 (Real.sqrt (1 + h))
        {x | x ∈ nn (2 + n) ∧ x t ≤ 1} (fun x => upd p (max (x p) (tent l (x t))) x) := by
      refine ⟨G, hw', hs, ?_⟩
      intro x hx
      let xt : Set.Icc (0 : ℝ) 1 := ⟨x t, hx.1 t, hx.2⟩
      let tail : Fin n → ℝ := fun k => x (Fin.natAdd 2 k)
      let z : UnitCube 0 := fun k => Fin.elim0 k
      have hrepr (A : ℝ) :
          Fin.append (Fin.cons A (Fin.cons (x t) (fun k => (z k : ℝ)))) tail = upd p A x := by
        funext k
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k
        · refine Fin.cases ?_ (fun j => ?_) k
          · simp [upd, p, Fin.append_left]
          · refine Fin.cases ?_ (fun z => Fin.elim0 z) j
            simp [upd, t, Fin.append_left, hpt.symm]
        · have hk : Fin.natAdd 2 k ≠ p := by
            intro e
            have ee := congrArg Fin.val e
            change 2 + k.val = 0 at ee
            omega
          simp [Fin.append_right, tail, upd, hk]
      have hG := hev (x p) xt z tail (hx.1 p) (fun k => hx.1 _)
      have hxrep : upd p (x p) x = x := by funext k; by_cases hk : k = p <;> simp [upd, hk]
      change G.eval x = _
      have hG' : G.eval (upd p (x p) x) = upd p (max (x p) (tent l (x t))) x := by
        dsimp only [xt] at hG
        simp only [zero_mul, Finset.sum_const_zero, sub_zero,
          show (2 * h) / 2 = h by ring] at hG
        rw [hrepr, hrepr] at hG
        exact hG
      rwa [hxrep] at hG'
    let S : Set (Fin (2 + n) → ℝ) := {x | x ∈ nn (2 + n) ∧ x b ≤ 1}
    have s1 := seq (Real.sqrt_nonneg _) (weaken (S := S) hew (Set.subset_univ _) (fun _ _ => rfl)) gate
      (by intro x hx; exact ⟨fun k => hx.1 (E k), by simpa [Function.comp_def, he1] using hx.2⟩)
    have s2 := seq zero_le_one s1 hiw (by intro x hx; trivial)
    apply weaken (S := {x | x ∈ nn (2 + n) ∧ x b ≤ 1}) (by simpa using s2) (fun _ hx => hx)
    intro x hx
    funext k
    have eqp : E.symm k = p ↔ k = a := by rw [← he0]; exact E.symm_apply_eq
    change (if E.symm k = p then max (x (E p)) (tent l (x (E t))) else x (E (E.symm k))) = _
    simp [upd, eqp, he0, he1]
  have maxAt : ∀ d : ℕ, 1 ≤ d → d ≤ M → ∀ (a b c : Fin d), b ≠ c →
      Good d d 2 (Real.sqrt 2) (nn d) (fun x => upd a (max (x b) (x c)) x) := by
    intro d hd hdM
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    intro a b c hbc
    let E : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 a
    have he0 : E 0 = a := Equiv.swap_apply_left _ _
    let tail : Fin n → Fin (n + 1) := fun k => E k.succ
    let f : Fin (n + 2) → Fin (n + 1) := Fin.cons b (Fin.cons c tail)
    have mult (k : Fin (n + 1)) :
        (Finset.univ.filter (fun j => some (f j) = some k)).card ≤ 2 := by
      let A : Finset (Fin (n + 2)) := Finset.univ.filter
        (fun j => 2 ≤ j.val ∧ f j = k)
      let p : Fin (n + 2) := if k = b then 0 else 1
      have hA : A.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro u hu v hv
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        revert hu' hv'
        refine Fin.cases (by simp) (fun u => Fin.cases (by simp) (fun u => ?_) u) u
        refine Fin.cases (by simp) (fun v => Fin.cases (by simp) (fun v => ?_) v) v
        intro hu' hv'
        have e : E u.succ = E v.succ := hu'.2.trans hv'.2.symm
        rw [Fin.succ_injective _ (E.injective e)]
      have hsub : Finset.univ.filter (fun j => some (f j) = some k) ⊆ insert p A := by
        intro j hj
        have hj' : f j = k := Option.some.inj (Finset.mem_filter.mp hj).2
        apply Finset.mem_insert.mpr
        revert hj'
        refine Fin.cases (fun e => Or.inl (by simp [p, ← e, f])) (fun j => ?_) j
        refine Fin.cases (fun e => Or.inl (by
          have ec : c = k := e
          have hk : k ≠ b := by rw [← ec]; exact hbc.symm
          simp [p, hk])) (fun j e => ?_) j
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, e⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have iw : Good (n + 1) (n + 2) 0 (Real.sqrt 2) Set.univ (fun x => x ∘ f) := by
      have hw : max (n + 1) (n + 2) ≤ B := by dsimp [B]; omega
      simpa using wire (r := 2) (by omega) (by omega) hw (some ∘ f) mult
    have ow := rewire (by omega : 0 < n + 1) (by omega)
      (show max (n + 1) (n + 1) ≤ B by dsimp [B]; omega) E.symm E.symm.injective
    obtain ⟨G, hw, hnorm, hev⟩ := maxGate n 1 (Or.inl rfl)
    have gate : Good (n + 2) (n + 1) 1 1 (nn (n + 2))
        (fun x => Fin.cons (max (x 0) (x 1)) (fun k => x k.succ.succ)) := by
      refine ⟨G, hw.trans (by dsimp [B]; omega), ?_, ?_⟩
      · unfold VectorReLUNet.ssnp
        have hh := Finset.prod_le_prod (f := G.layerSSNP) (g := fun _ => (1 : ℝ))
          (s := Finset.univ) (fun k _ => layerNN G k) (fun k _ => hnorm k)
        simpa using hh
      · intro x hx
        let w : Fin n → ℝ := fun k => x k.succ.succ
        have ee : Fin.cons (x 0) (Fin.cons (x 1) w) = x := by
          funext k
          refine Fin.cases (by simp) (fun j => Fin.cases (by simp) (fun l => by simp [w]) j) k
        have mm : (x 0 + x 1 + 1 * |x 0 - x 1|) / 2 = max (x 0) (x 1) := by
          rcases le_total (x 0) (x 1) with h | h
          · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; ring
          · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; ring
        simpa only [ee, mm] using hev (x 0) (x 1) w (fun k => hx _)
    have s1 := seq zero_le_one (weaken (S := nn (n + 1)) iw (Set.subset_univ _) (fun _ _ => rfl))
      gate (by intro x hx k; exact hx (f k))
    have s2 := seq zero_le_one s1 ow (by intro x hx; trivial)
    have g : Good (n + 1) (n + 1) 1 (Real.sqrt 2) (nn (n + 1))
        (fun x => upd a (max (x b) (x c)) x) := by
      apply weaken (by simpa using s2) (fun _ hx => hx)
      intro x hx
      funext k
      obtain ⟨l, rfl⟩ : ∃ l, k = E l := ⟨E.symm k, (E.apply_symm_apply k).symm⟩
      simp only [Function.comp_apply, E.symm_apply_apply]
      refine Fin.cases ?_ (fun l => ?_) l
      · simp [upd, he0, f]
      · have hl : E l.succ ≠ a := by
          rw [← he0]
          intro e
          have ee := congrArg Fin.val (E.injective e)
          simp at ee
        simp [upd, hl, f, tail]
    obtain ⟨G, hw, hc, hev⟩ := g
    obtain ⟨P, he, hpw, hpc, _⟩ := pad _ _ _ G (nn (n + 1)) 1 (by
      refine ⟨fun _ => 0, ?_⟩
      intro x hx k
      rw [hev hx]
      change 0 ≤ (if k = a then max (x b) (x c) else x k)
      split
      · exact (hx b).trans (le_max_left _ _)
      · exact hx k)
    exact ⟨P, hpw.trans hw, hpc.trans hc, fun x hx => (he hx).trans (hev hx)⟩
  let raw (a : ℕ) (u : ℝ) := max (1 - |u - (a : ℝ) * h| / h) 0
  let part (A : ℕ) (b : Fin 2) (u : ℝ) :=
    ∑ a ∈ (Finset.range A).filter (fun a => a % 2 = b.val), raw a u
  let sc := Real.rpow h (3 / 2)
  have scpos : 0 < sc := by dsimp [sc]; positivity
  have partNN (A : ℕ) (b : Fin 2) (u : ℝ) : 0 ≤ part A b u :=
    Finset.sum_nonneg (fun _ _ => le_max_right _ _)
  have disjointRaw {a l : ℕ} {u : ℝ} (hal : a < l) (hmod : a % 2 = l % 2)
      (ha : 0 < raw a u) : raw l u = 0 := by
    have hstepN : a + 2 ≤ l := by omega
    have hstep : (a : ℝ) + 2 ≤ (l : ℝ) := by exact_mod_cast hstepN
    have near {k : ℕ} (hk : 0 < raw k u) : |u - (k : ℝ) * h| < h := by
      have hd : 1 - |u - (k : ℝ) * h| / h > 0 := by simpa [raw] using hk
      have hd' : |u - (k : ℝ) * h| / h < 1 := by linarith
      simpa using (div_lt_iff₀ hpos).mp hd'
    by_contra hl
    have hb : 0 < raw l u := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hl)
    have htri := abs_add_le (u - (a : ℝ) * h) ((l : ℝ) * h - u)
    rw [abs_sub_comm ((l : ℝ) * h) u] at htri
    have he : u - (a : ℝ) * h + ((l : ℝ) * h - u) = ((l : ℝ) - a) * h := by ring
    rw [he, abs_of_nonneg (mul_nonneg (by linarith) hpos.le)] at htri
    have hsep := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ (l : ℝ) - a by linarith) hpos.le
    linarith [near ha, near hb]
  have rawZero {a l : ℕ} {u : ℝ} (hne : a ≠ l) (hmod : a % 2 = l % 2)
      (ha : 0 < raw a u) : raw l u = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjointRaw h hmod ha
    · by_contra hl
      have hb : 0 < raw l u := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hl)
      have hz := disjointRaw h hmod.symm hb
      linarith
  have rangePart (A : ℕ) (b : Fin 2) (u : ℝ) : part A b u ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨partNN A b u, ?_⟩
    by_cases he : ∃ a ∈ (Finset.range A).filter (fun a => a % 2 = b.val), 0 < raw a u
    · obtain ⟨a, ha, hapos⟩ := he
      have hh : part A b u = raw a u := by
        apply Finset.sum_eq_single a
        · intro l hl hla
          exact rawZero hla.symm ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hl).2.symm) hapos
        · exact fun hn => (hn ha).elim
      rw [hh]
      exact max_le (by linarith [div_nonneg (abs_nonneg (u - (a : ℝ) * h)) hpos.le]) zero_le_one
    · have hz : part A b u = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        exact le_antisymm (le_of_not_gt (fun hp => he ⟨a, ha, hp⟩)) (le_max_right _ _)
      rw [hz]; exact zero_le_one
  have tentScale (a : ℕ) (u : ℝ) : max (tent a u) 0 = sc * raw a u := by
    have hs : sc = Real.sqrt h * h := by
      dsimp [sc]
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.rpow_add hpos, ← Real.sqrt_eq_rpow, Real.rpow_one]
    dsimp only [raw]
    rw [mul_max_of_nonneg _ _ scpos.le, mul_zero]
    congr 1
    rw [hs]
    dsimp [tent]
    field_simp [hpos.ne']
  have partStep (A : ℕ) (b : Fin 2) (u : ℝ) :
      part (A + 1) b u = part A b u + if A % 2 = b.val then raw A u else 0 := by
    simp only [part, Finset.sum_filter, Finset.sum_range_succ]
  have stepEq (A : ℕ) (b : Fin 2) (u : ℝ) (hb : A % 2 = b.val) :
      max (sc * part A b u) (tent A u) = sc * part (A + 1) b u := by
    rw [partStep, if_pos hb]
    by_cases ha : 0 < raw A u
    · have hz : part A b u = 0 := by
        apply Finset.sum_eq_zero
        intro a hmem
        obtain ⟨hA, hpar⟩ := Finset.mem_filter.mp hmem
        have hlt := Finset.mem_range.mp hA
        exact rawZero (ne_of_gt hlt) (hb.trans hpar.symm) ha
      simp only [hz, mul_zero, zero_add, max_comm 0 (tent A u)]
      exact tentScale _ _
    · have hz : raw A u = 0 := le_antisymm (le_of_not_gt ha) (le_max_right _ _)
      have ht : tent A u ≤ 0 := by
        have hh := tentScale A u
        rw [hz, mul_zero] at hh
        exact (le_max_left _ _).trans_eq hh
      rw [hz, add_zero, max_eq_left (ht.trans (mul_nonneg scpos.le (partNN _ _ _)))]
  let out (j : Fin q) (b : Fin 2) := slot j (Fin.castAdd 1 b)
  let src (j : Fin q) := input (i j)
  let bit (A : ℕ) : Fin 2 := ⟨A % 2, by omega⟩
  have outInj (j : Fin q) : Function.Injective (out j) := by
    intro a b he
    have ht := congrArg Prod.snd (hsinj (a₁ := (j, Fin.castAdd 1 a)) (a₂ := (j, Fin.castAdd 1 b)) he)
    have hv := congrArg (fun k : Fin 3 => k.val) ht
    exact Fin.ext hv
  have srcNe (j : Fin q) (b : Fin 2) : src j ≠ out j b := hinput_slot _ _ _
  have idNet : Good M M 0 1 Set.univ id := by
    have hB : max M M ≤ B := by dsimp [B]; omega
    simpa using rewire (show 0 < M by omega) (show 0 < M by omega) hB id (fun _ _ e => e)
  let D (j : Fin q) : Set (Fin M → ℝ) := {x | x ∈ nn M ∧ x (src j) ≤ 1 ∧ ∀ b, x (out j b) = 0}
  let R := Real.sqrt (1 + h)
  have rNN : 0 ≤ R := Real.sqrt_nonneg _
  have scan (j : Fin q) (A : ℕ) :
      ∃ f : (Fin M → ℝ) → Fin M → ℝ, Good M M (2 * A) (R ^ A) (D j) f ∧
        ∀ x ∈ D j, f x ∈ nn M ∧
          (∀ b, f x (out j b) = sc * part A b (x (src j))) ∧
          (∀ k, (∀ b, k ≠ out j b) → f x k = x k) := by
    induction A with
    | zero =>
      refine ⟨id, ?_, ?_⟩
      · simpa using weaken (S := D j) idNet (Set.subset_univ _) (fun _ _ => rfl)
      · intro x hx
        refine ⟨hx.1, fun b => ?_, fun _ _ => rfl⟩
        simpa [part] using hx.2.2 b
    | succ A ih =>
      obtain ⟨f, hf, hfe⟩ := ih
      let a := out j (bit A)
      let g : (Fin M → ℝ) → Fin M → ℝ := fun x => upd a (max (x a) (tent A (x (src j)))) x
      have hg : Good M M 2 R {x | x ∈ nn M ∧ x (src j) ≤ 1} g :=
        ins M (by omega) le_rfl a (src j) (srcNe j _).symm A
      have hmap : Set.MapsTo f (D j) {x | x ∈ nn M ∧ x (src j) ≤ 1} := by
        intro x hx
        obtain ⟨hn, hb, hk⟩ := hfe x hx
        exact ⟨hn, (hk (src j) (srcNe j)).trans_le hx.2.1⟩
      have hh := seq rNN hf hg hmap
      refine ⟨g ∘ f, ?_, ?_⟩
      · rw [show 2 * (A + 1) = 2 * A + 2 by omega, pow_succ, mul_comm (R ^ A) R]
        exact hh
      · intro x hx
        obtain ⟨hn, hb, hk⟩ := hfe x hx
        have hsrc := hk (src j) (srcNe j)
        refine ⟨?_, ?_, ?_⟩
        · intro k
          change 0 ≤ (if k = a then max (f x a) (tent A (f x (src j))) else f x k)
          split
          · exact (hn a).trans (le_max_left _ _)
          · exact hn k
        · intro b
          by_cases e : b = bit A
          · subst b
            simpa only [Function.comp_apply, g, upd, if_pos rfl, a, hb, hsrc] using
              stepEq A (bit A) (x (src j)) rfl
          · have hne : out j b ≠ a := fun ee => e (outInj j ee)
            have hpar : A % 2 ≠ b.val := by
              intro ee
              exact e (Fin.ext ee.symm)
            simp [g, upd, hne, hb, partStep, hpar]
        · intro k hne
          have ha : k ≠ a := hne (bit A)
          simpa [g, upd, ha] using hk k hne
  let top (j : Fin q) := slot j 2
  have slotJ {j k : Fin q} {b c : Fin 3} (e : slot j b = slot k c) : j = k :=
    congrArg Prod.fst (hsinj (a₁ := (j, b)) (a₂ := (k, c)) e)
  have outTop (j : Fin q) (b : Fin 2) : out j b ≠ top j := by
    intro e
    have ht := congrArg Prod.snd (hsinj (a₁ := (j, Fin.castAdd 1 b)) (a₂ := (j, (2 : Fin 3))) e)
    have hv := congrArg (fun k : Fin 3 => k.val) ht
    change b.val = 2 at hv
    exact (Nat.ne_of_lt b.isLt) hv
  let C := Real.sqrt 2 * R ^ (K + 1)
  have cNN : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg rNN _)
  have block (j : Fin q) :
      ∃ f : (Fin M → ℝ) → Fin M → ℝ, Good M M (2 * (K + 2)) C (D j) f ∧
        ∀ x ∈ D j, f x ∈ nn M ∧
          (∀ b, f x (out j b) = sc * H b (x (src j))) ∧
          f x (top j) = sc * max (H 0 (x (src j))) (H 1 (x (src j))) ∧
          (∀ k, k ≠ top j → (∀ b, k ≠ out j b) → f x k = x k) := by
    obtain ⟨f, hf, hfe⟩ := scan j (K + 1)
    let g : (Fin M → ℝ) → Fin M → ℝ := fun x => upd (top j) (max (x (out j 0)) (x (out j 1))) x
    have hg : Good M M 2 (Real.sqrt 2) (nn M) g :=
      maxAt M (by omega) le_rfl _ _ _ (fun e => by have ee := outInj j e; simp at ee)
    have hh := seq (Real.sqrt_nonneg _) hf hg (fun x hx => (hfe x hx).1)
    refine ⟨g ∘ f, ?_, ?_⟩
    · rw [show 2 * (K + 2) = 2 * (K + 1) + 2 by omega]
      exact hh
    · intro x hx
      obtain ⟨hn, hb, hk⟩ := hfe x hx
      have hb' (b : Fin 2) : f x (out j b) = sc * H b (x (src j)) := hb b
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        change 0 ≤ (if k = top j then max (f x (out j 0)) (f x (out j 1)) else f x k)
        split
        · exact (hn _).trans (le_max_left _ _)
        · exact hn k
      · intro b
        simpa [g, upd, outTop j b] using hb' b
      · simp only [Function.comp_apply, g, upd, hb']
        exact (mul_max_of_nonneg _ _ scpos.le).symm
      · intro k ht ho
        simpa [g, upd, ht] using hk k ho
  let S : Set (Fin m → ℝ) := {w | w ∈ nn m ∧ ∀ j, w (i j) ≤ 1}
  let embed : (Fin m → ℝ) → Fin M → ℝ := fun w => Fin.append w (fun _ => 0)
  have embedNet : Good m M 0 1 S embed := by
    let f : Fin M → Option (Fin m) := fun k => if hk : k.val < m then some ⟨k.val, hk⟩ else none
    have hf := single f (by
      intro a b k ha hb
      dsimp only [f] at ha hb
      split at ha
      · split at hb
        · have ea := congrArg (fun t : Fin m => t.val) (Option.some.inj ha)
          have eb := congrArg (fun t : Fin m => t.val) (Option.some.inj hb)
          exact Fin.ext (ea.trans eb.symm)
        · simp at hb
      · simp at ha)
    have hw : max m M ≤ B := by dsimp [B, M]; omega
    have hh := wire (r := 1) hm (by omega) hw f hf
    have hh' : Good m M 0 1 Set.univ (fun x k => (f k).elim 0 x) := by simpa using hh
    apply weaken hh' (Set.subset_univ _)
    intro w hw
    funext k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · have ha := a.isLt
      simp [f, embed, Fin.append_left, ha]
    · simp [f, embed, Fin.append_right]
  have embedInput (w : Fin m → ℝ) (k : Fin m) : embed w (input k) = w k :=
    Fin.append_left _ _ _
  have embedSlot (w : Fin m → ℝ) (j : Fin q) (b : Fin 3) : embed w (slot j b) = 0 := by
    let a : Fin (3 * q) := ⟨3 * j.val + b.val, by have hj := j.isLt; have hb := b.isLt; omega⟩
    rw [show slot j b = Fin.natAdd m a by apply Fin.ext; dsimp [slot, a]; omega]
    exact Fin.append_right w (fun _ => 0) a
  have embedNN (w : Fin m → ℝ) (hw : w ∈ nn m) : embed w ∈ nn M := by
    intro k
    refine Fin.addCases (fun a => ?_) (fun b => ?_) k
    · rw [show Fin.castAdd (3 * q) a = input a from rfl, embedInput]; exact hw a
    · exact le_of_eq (Fin.append_right w (fun _ => 0) b).symm
  let depth := 2 * (K + 2)
  have allBlocks (n : ℕ) (hnq : n ≤ q) :
      ∃ f : (Fin m → ℝ) → Fin M → ℝ, Good m M (n * depth) (C ^ n) S f ∧
        ∀ w ∈ S, f w ∈ nn M ∧
          (∀ k, f w (input k) = w k) ∧
          (∀ j : Fin q, j.val < n →
            (∀ b, f w (out j b) = sc * H b (w (i j))) ∧
            f w (top j) = sc * max (H 0 (w (i j))) (H 1 (w (i j)))) ∧
          (∀ j : Fin q, n ≤ j.val → ∀ b, f w (out j b) = 0) := by
    induction n with
    | zero =>
      refine ⟨embed, by simpa using embedNet, ?_⟩
      intro w hw
      exact ⟨embedNN w hw.1, embedInput w, fun j h => (Nat.not_lt_zero j.val h).elim,
        fun j _ b => embedSlot w j (Fin.castAdd 1 b)⟩
    | succ n ih =>
      let j : Fin q := ⟨n, by omega⟩
      obtain ⟨f, hf, hfe⟩ := ih (by omega)
      obtain ⟨g, hg, hge⟩ := block j
      have hmap : Set.MapsTo f S (D j) := by
        intro w hw
        obtain ⟨hn, hi, _, hz⟩ := hfe w hw
        exact ⟨hn, (hi (i j)).trans_le (hw.2 j), hz j le_rfl⟩
      have hh := seq cNN hf hg hmap
      refine ⟨g ∘ f, ?_, ?_⟩
      · rw [Nat.succ_mul, pow_succ, mul_comm (C ^ n) C]
        exact hh
      · intro w hw
        obtain ⟨hn, hi, hd, hz⟩ := hfe w hw
        obtain ⟨hn', ho', ht', hkeep⟩ := hge (f w) (hmap hw)
        have hsrc : f w (src j) = w (i j) := hi _
        refine ⟨hn', ?_, ?_, ?_⟩
        · intro k
          exact (hkeep _ (hinput_slot k j 2) (fun b => hinput_slot k j (Fin.castAdd 1 b))).trans (hi k)
        · intro l hl
          by_cases e : l = j
          · subst l
            rw [← hsrc]
            exact ⟨ho', ht'⟩
          · have hlt : l.val < n := by
              by_contra h
              apply e
              apply Fin.ext
              change l.val = n
              omega
            refine ⟨fun b => ?_, ?_⟩
            · exact (hkeep _ (fun he => e (slotJ he)) (fun _ he => e (slotJ he))).trans ((hd l hlt).1 b)
            · exact (hkeep _ (fun he => e (slotJ he)) (fun _ he => e (slotJ he))).trans (hd l hlt).2
        · intro l hl b
          have e : l ≠ j := fun he => by subst l; change n + 1 ≤ n at hl; omega
          exact (hkeep _ (fun he => e (slotJ he)) (fun _ he => e (slotJ he))).trans (hz l (by omega) b)
  have hK : 2 ≤ K := Nat.pow_le_pow_right (by decide : 0 < 2) hJ
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hhK : h = ((K : ℝ))⁻¹ := by simp [h, K, TaylorDyadic.mesh, Nat.cast_pow]
  have hmK : h * (K : ℝ) = 1 := by rw [hhK]; field_simp [show (K : ℝ) ≠ 0 by linarith]
  have hhalf : h ≤ 1 / 2 := by nlinarith [mul_le_mul_of_nonneg_left hKR hpos.le]
  have hR : R ≤ Real.exp (h / 2) := by
    dsimp [R]
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + h by positivity)]
  have hR' : R ^ (K + 1) ≤ Real.exp (3 / 4) := by
    calc
      R ^ (K + 1) ≤ Real.exp (h / 2) ^ (K + 1) := pow_le_pow_left₀ rNN hR _
      _ = Real.exp (((K + 1 : ℕ) : ℝ) * (h / 2)) := (Real.exp_nat_mul _ _).symm
      _ ≤ _ := by rw [Real.exp_le_exp, Nat.cast_add, Nat.cast_one]; nlinarith
  have h₂ : (Real.sqrt 2) ^ q = Real.rpow 2 ((q : ℝ) / 2) := by
    change (Real.sqrt 2) ^ q = (2 : ℝ) ^ ((q : ℝ) / 2)
    simp only [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul]
    congr 1
    ring
  have bound : C ^ q ≤ Real.rpow 2 ((q : ℝ) / 2) * Real.exp (3 * (q : ℝ) / 4) := by
    dsimp [C]
    rw [mul_pow, h₂, show 3 * (q : ℝ) / 4 = (q : ℝ) * (3 / 4) by ring, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg rNN _) hR' _)
      (show 0 ≤ (2 : ℝ) ^ ((q : ℝ) / 2) by positivity)
  obtain ⟨f, hf, hfe⟩ := allBlocks q le_rfl
  rw [show q * depth = 2 * q * (K + 2) by dsimp [depth]; ring] at hf
  obtain ⟨N, hw, hs, he⟩ := hf
  refine ⟨N, hw, hs.trans bound, ?_, ?_⟩
  · intro w hn hi
    have hw' : w ∈ S := ⟨hn, hi⟩
    obtain ⟨_, hkeep, hdone, _⟩ := hfe w hw'
    rw [he hw']
    refine ⟨hkeep, ?_, ?_⟩
    · intro j b
      exact (hdone j j.isLt).1 b
    · intro j
      exact (hdone j j.isLt).2
  · intro u _ b
    exact rangePart (K + 1) b u
  /- @proof-region region.target-node.session.6946ef3143b9e872 end -/

end

end Statlib.Imported
