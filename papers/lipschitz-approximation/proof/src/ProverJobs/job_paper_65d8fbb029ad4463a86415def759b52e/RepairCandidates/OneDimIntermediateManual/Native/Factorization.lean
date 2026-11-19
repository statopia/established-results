import Lean
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.Base
import ProverJobs.job_paper_65d8fbb029ad4463a86415def759b52e.ProvedNodes.Node_3239156933_e576e76a_fc7a00aa

namespace PaperProofTasks.job_paper_65d8fbb029ad4463a86415def759b52e
open scoped BigOperators Matrix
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
theorem inter_one_actual_first_component_factorization : ∀ (s : ℝ) (hs : 3/2<s)
    (f : (Fin 1→ℝ)→ℝ) (hf : f∈HolderClass 1 s 1) (J : ℕ) (hJ : 1≤J),
    let K : ℕ := 2^J
    let h : ℝ := 1/(K:ℝ)
    let Delta : ℕ→ℝ := fun k=>
      partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>(k:ℝ)*h)-
      partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>((k+1:ℕ):ℝ)*h)
    (∑k∈Finset.range K,|Delta k|^2)≤1 ∧
    ∀x : ℝ,x∈Set.Icc (0:ℝ) 1 →
      TKr 1 K f (fun _ : Fin 1=>x)=
        ((∑k∈Finset.range K,Statlib.Imported.OneDimIntermediateManual.relu (Delta k)*vTent h k x)-
          (∑k∈Finset.range K,Statlib.Imported.OneDimIntermediateManual.relu (-Delta k)*vTent h k x))*
          (1-(∑k∈Finset.range K,vTent h k x)/h) := by
  /- @proof-region region.native.InterOne.Factorization begin -/
  classical
  have tent_cell_bounds : ∀ (h : ℝ) (hh : 0<h) (k : ℕ) (x : ℝ)
    (hx0 : (k:ℝ)*h≤x) (hx1 : x≤((k:ℝ)+1)*h),
    0≤vTent h k x ∧ vTent h k x≤h/2 ∧
    vTent h k x*(1-vTent h k x/h)=h*((x-(k:ℝ)*h)/h)*(1-(x-(k:ℝ)*h)/h) := by
    intro h hh k x hx0 hx1
    have hb : 0≤h/2-|x-((k:ℝ)+1/2)*h| := by
      have ha : |x-((k:ℝ)+1/2)*h|≤h/2 := (abs_le).2 ⟨by nlinarith,by nlinarith⟩
      linarith
    have hv : vTent h k x=h/2-|x-((k:ℝ)+1/2)*h| := max_eq_left hb
    refine ⟨le_max_right ..,?_,?_⟩
    · rw [hv]
      linarith [abs_nonneg (x-((k:ℝ)+1/2)*h)]
    · rw [hv]
      by_cases hx : x≤((k:ℝ)+1/2)*h
      · rw [abs_of_nonpos (by linarith)]
        field_simp
        <;> ring
      · rw [abs_of_nonneg (by linarith)]
        field_simp
        <;> ring
  have tent_outside_cell : ∀ (h : ℝ) (hh : 0<h) (k j : ℕ) (hjk : j≠k) (x : ℝ)
    (hx0 : (k:ℝ)*h≤x) (hx1 : x≤((k:ℝ)+1)*h),
    vTent h j x=0 := by
    intro h hh k j hjk x hx0 hx1
    have hv : h/2-|x-((j:ℝ)+1/2)*h|≤0 := by
      rcases lt_or_gt_of_ne hjk with Statlib.Imported.OneDimIntermediateManual.hj | Statlib.Imported.OneDimIntermediateManual.hj
      · have hle : (j:ℝ)+1≤(k:ℝ) := by exact_mod_cast Statlib.Imported.OneDimIntermediateManual.hj
        have hlo := neg_le_abs (x-((j:ℝ)+1/2)*h)
        have hhi := le_abs_self (x-((j:ℝ)+1/2)*h)
        nlinarith
      · have hle : (k:ℝ)+1≤(j:ℝ) := by exact_mod_cast Statlib.Imported.OneDimIntermediateManual.hj
        have hlo := neg_le_abs (x-((j:ℝ)+1/2)*h)
        nlinarith
    exact max_eq_right hv
  have tent_cell_sums : ∀ (K k : ℕ) (hk : k<K) (h : ℝ) (hh : 0<h) (a : ℕ→ℝ)
    (x : ℝ) (hx0 : (k:ℝ)*h≤x) (hx1 : x≤((k:ℝ)+1)*h),
    (∑j∈Finset.range K,vTent h j x)=vTent h k x ∧
    (∑j∈Finset.range K,Statlib.Imported.OneDimIntermediateManual.relu (a j)*vTent h j x)-
      (∑j∈Finset.range K,Statlib.Imported.OneDimIntermediateManual.relu (-a j)*vTent h j x)=a k*vTent h k x := by
    intro K k hk h hh a x hx0 hx1
    have hsum : ∀b : ℕ→ℝ,(∑j∈Finset.range K,b j*vTent h j x)=b k*vTent h k x := by
      intro b
      apply Finset.sum_eq_single k
      · intro j Statlib.Imported.OneDimIntermediateManual.hj hjk
        rw [tent_outside_cell h hh k j hjk x hx0 hx1,mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hk))
    constructor
    · simpa using hsum (fun _=>1)
    · rw [hsum,hsum,←sub_mul]
      congr 1
      simp only [Statlib.Imported.OneDimIntermediateManual.relu]
      rcases le_total (a k) 0 with ha | ha
      · rw [max_eq_right ha,max_eq_left (by linarith)]
        ring
      · rw [max_eq_left ha,max_eq_right (by linarith)]
        ring
  have interval_grid_cover : ∀ (K : ℕ) (hK : 1≤K) (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1),
    ∃k : ℕ,k<K ∧ (k:ℝ)/(K:ℝ)≤x ∧ x≤((k:ℝ)+1)/(K:ℝ) := by
    intro K hK x hx
    have hKpos : (0:ℝ)<(K:ℝ) := by exact_mod_cast hK
    let n : ℕ := Nat.floor (x*(K:ℝ))
    let k := min n (K-1)
    have hnlow : (n:ℝ)≤x*(K:ℝ) := Nat.floor_le (mul_nonneg hx.1 hKpos.le)
    have hnhi : x*(K:ℝ)<(n:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨k,by dsimp only [k];omega,?_,?_⟩
    · apply (div_le_iff₀ hKpos).2
      have hk : (k:ℝ)≤(n:ℝ) := by exact_mod_cast (Nat.min_le_left n (K-1))
      exact hk.trans hnlow
    · apply (le_div_iff₀ hKpos).2
      by_cases hn : n≤K-1
      · have hk : k=n := min_eq_left hn
        rw [hk]
        exact hnhi.le
      · have hk : k=K-1 := min_eq_right (by omega)
        rw [hk]
        have hcast : ((K-1:ℕ):ℝ)+1=(K:ℝ) := by exact_mod_cast (show K-1+1=K by omega)
        rw [hcast]
        exact mul_le_of_le_one_left hKpos.le hx.2
  intro s hs f hf J hJ
  classical
  obtain ⟨hLocal,hTKr,hVR,hPN,hDelta,hEnergy,hScale,hExp⟩ :=
    statopia_math_node_3239156933_e576e76a s hs f hf J hJ
  dsimp only at hLocal hTKr hEnergy hScale hExp ⊢
  constructor
  · rw [hScale] at hEnergy
    exact hEnergy.trans hExp
  · intro x hx
    have hK : 1≤2^J := Nat.succ_le_of_lt (pow_pos (by norm_num) _)
    have hh : (0:ℝ)<1/((2^J:ℕ):ℝ) := by positivity
    obtain ⟨k,hk,hx0,hx1⟩ := interval_grid_cover (2^J) hK x hx
    have hx0' : (k:ℝ)*(1/((2^J:ℕ):ℝ))≤x := by simpa only [div_eq_mul_inv,one_mul] using hx0
    have hx1' : x≤((k:ℝ)+1)*(1/((2^J:ℕ):ℝ)) := by simpa only [div_eq_mul_inv,one_mul] using hx1
    obtain ⟨hS,hD⟩ := tent_cell_sums (2^J) k hk (1/((2^J:ℕ):ℝ)) hh
      (fun k=>partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>(k:ℝ)*(1/((2^J:ℕ):ℝ)))-
        partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>((k+1:ℕ):ℝ)*(1/((2^J:ℕ):ℝ)))) x hx0' hx1'
    rw [hS,hD]
    rw [hTKr k (Finset.mem_range.mpr hk) x hx0' hx1']
    have hV := (tent_cell_bounds _ hh k x hx0' hx1').2.2
    rw [show (1/((2^J:ℕ):ℝ))*(partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>(k:ℝ)*(1/((2^J:ℕ):ℝ)))-partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>((k+1:ℕ):ℝ)*(1/((2^J:ℕ):ℝ))))*((x-(k:ℝ)*(1/((2^J:ℕ):ℝ)))/(1/((2^J:ℕ):ℝ))*(1-(x-(k:ℝ)*(1/((2^J:ℕ):ℝ)))/(1/((2^J:ℕ):ℝ)))) =
      (partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>(k:ℝ)*(1/((2^J:ℕ):ℝ)))-partialDeriv f (fun _ : Fin 1=>1) (fun _ : Fin 1=>((k+1:ℕ):ℝ)*(1/((2^J:ℕ):ℝ))))*
      ((1/((2^J:ℕ):ℝ))*((x-(k:ℝ)*(1/((2^J:ℕ):ℝ)))/(1/((2^J:ℕ):ℝ)))*(1-(x-(k:ℝ)*(1/((2^J:ℕ):ℝ)))/(1/((2^J:ℕ):ℝ)))) from by ring]
    rw [←hV]
    ring
  /- @proof-region region.native.InterOne.Factorization end -/
end
end Statlib.Imported

