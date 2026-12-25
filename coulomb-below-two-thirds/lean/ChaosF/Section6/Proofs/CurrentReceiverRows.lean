module
public import ChaosF.Section6.Proofs.CurrentRowCaps
public import ChaosF.Section6.Proofs.CurrentInputs
public import ChaosF.Section6.Proofs.CurrentPrimitive
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory ChaosF.S6 ChaosF.S7

/-- Deterministic row certificate for a protected signed list.
The two individual displacement estimates are needed on this very
list, before the signed concentration step. The reference visit
condition is supplied by the pair cap and does not require a second
probabilistic degree estimate. -/
theorem current_receiver_rows_of_cap {N : ℕ}
    (F : Pred) (L : Restart N) (χ : ℝ→ℝ) (Zh Z : Config N)
    (A : ℝ) (hA : 20≤A) (m : ℕ) (S : Finset (Fin N))
    (hS : S⊆F.canon L.I.a Z A m) (Λ D K : ℝ) (hL : L.Ok F Λ)
    (hh : 0≤L.I.h) (hD : 0≤D) (hK : 0≤K)
    (hSmooth : ∀ i∈S,∀ j∈S,∃ g : ℝ→Pos,ContDiff ℝ 1 g ∧
      ∀ t∈Icc L.I.a L.I.b,g t=Tcur F L χ Zh i j t ∧
        deriv g t=deriv (Tcur F L χ Zh i j) t)
    (hReceiver : ∀ i∈S,∀ j∈S,∀ t∈Icc L.I.a L.I.b,
      ‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤D)
    (hCap : ∀ (i j : Fin N) (y : ℝ→Pos),ContDiff ℝ 1 y→
      (∀ t∈Icc L.I.a L.I.b,‖y t‖+L.I.h*‖deriv y t‖≤2*D)→
      |F.workAt L.I.a Z (fun t=>(F.rel L.I.a Z i j t).1+y t)
        (Icc L.I.a L.I.b) i j|≤K ∧
      ((∀ t∈Icc L.I.a L.I.b,20*scRf N < ‖(F.rel L.I.a Z i j t).1‖)→
        F.workAt L.I.a Z (fun t=>(F.rel L.I.a Z i j t).1+y t)
          (Icc L.I.a L.I.b) i j=0)) :
    ∀ i∈S,∑ j∈S.erase i,|currentSignedWeight F L χ Zh Z i j|≤(m:ℝ)*(2*K) := by
  classical
  let w := currentSignedWeight F L χ Zh Z
  have hPair (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S) :
      |w i j|≤2*K ∧
        (w i j≠0→∃ t∈Icc F.α F.θ,‖(F.rel L.I.a Z i j t).1‖≤A*scRf N) := by
    obtain ⟨g₁,hcd₁,hg₁⟩ := hSmooth i hi j hj
    obtain ⟨g₂,hcd₂,hg₂⟩ := hSmooth j hj i hi
    let y := fun t=>g₁ t-g₂ t
    have hcd : ContDiff ℝ 1 y := hcd₁.sub hcd₂
    have hy (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
        ‖y t‖+L.I.h*‖deriv y t‖≤2*D := by
      have hd₁ := hcd₁.differentiable (by norm_num) t
      have hd₂ := hcd₂.differentiable (by norm_num) t
      have hv := norm_sub_le (Tcur F L χ Zh i j t) (Tcur F L χ Zh j i t)
      have hder : deriv y t=deriv g₁ t-deriv g₂ t := deriv_sub hd₁ hd₂
      have hd := mul_le_mul_of_nonneg_left
        (norm_sub_le (deriv (Tcur F L χ Zh i j) t) (deriv (Tcur F L χ Zh j i) t)) hh
      rw [hder]
      change ‖g₁ t-g₂ t‖+L.I.h*‖deriv g₁ t-deriv g₂ t‖≤_
      rw [(hg₁ t ht).1,(hg₂ t ht).1,(hg₁ t ht).2,(hg₂ t ht).2]
      nlinarith only [hv,hd,hReceiver i hi j hj t ht,hReceiver j hj i hi t ht]
    have hz : ∀ t∈Icc L.I.a L.I.b,‖(0:Pos)‖+
        L.I.h*‖deriv (fun _ : ℝ=>(0:Pos)) t‖≤2*D := by
      intro t _
      simp only [norm_zero,deriv_const,mul_zero,zero_add]
      linarith
    obtain ⟨hcap₁,hzero₁⟩ := hCap i j y hcd hy
    obtain ⟨hcap₂,hzero₂⟩ := hCap i j (fun _=>0) contDiff_const hz
    have hEq : F.workAt L.I.a Z (fun t=>(F.rel L.I.a Z i j t).1+y t)
        (Icc L.I.a L.I.b) i j=F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j := by
      unfold Pred.workAt
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have he : (F.rel L.I.a Z i j t).1+y t=ycur F L χ Zh Z i j t := by
        dsimp [y,ycur]
        rw [(hg₁ t ht).1,(hg₂ t ht).1]
        abel
      rw [he]
    rw [hEq] at hcap₁ hzero₁
    simp only [add_zero] at hcap₂ hzero₂
    refine ⟨?_,?_⟩
    · unfold w currentSignedWeight
      exact (abs_sub _ _).trans ((add_le_add hcap₁ hcap₂).trans_eq (by ring))
    · intro hn
      have hv : ∃ t∈Icc L.I.a L.I.b,‖(F.rel L.I.a Z i j t).1‖≤20*scRf N := by
        by_contra! h
        apply hn
        dsimp only [w,currentSignedWeight]
        rw [hzero₁ h,hzero₂ h,sub_self]
      obtain ⟨t,ht,hvisit⟩ := hv
      have hRf : 0≤scRf N := by unfold scRf powScale; positivity
      exact ⟨t,⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩,
        hvisit.trans (mul_le_mul_of_nonneg_right hA hRf)⟩
  exact current_row_from_degree S w m (2*K) (by positivity)
    (current_canon_degree F L.I.a Z A m S w hS
      (fun i hi j hj=>(hPair i hi j (mem_of_mem_erase hj)).2))
    (fun i hi j hj=>(hPair i hi j (mem_of_mem_erase hj)).1)

end ChaosF.Proofs
