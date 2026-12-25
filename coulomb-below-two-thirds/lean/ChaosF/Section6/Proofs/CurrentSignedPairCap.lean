module
public import ChaosF.Section6.Proofs.CurrentSignedClip
public import ChaosF.Section6.Proofs.CurrentReceiverCertificate

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7

/-- The ordinary pair cap from cur_cap is uniform over the clipped
two-offset plane. A receiver bound is on the frozen marks, rather
than a property conditioned on the revealed offsets. -/
theorem current_signed_pair_cap (hCap : CurrentCapInput)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (C : ℝ) (hC : 0≤C) (m : ℕ) :
    ∃ K : ℝ,0<K ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→L.InnerL→
      ∀ (Zh : Config N) (i j : Fin N),
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤C*logScale N^m*dCur L)→
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh j i t‖+L.I.h*‖deriv (Tcur F L χ Zh j i) t‖≤C*logScale N^m*dCur L)→
      ∀ Z : Config N,
      |currentSignedWeight F L χ Zh Z i j|≤K*sStar2 F.E N ∧
        ((∀ t∈Icc L.I.a L.I.b,20*scRf N<‖(F.rel L.I.a Z i j t).1‖)→currentSignedWeight F L χ Zh Z i j=0) := by
  obtain ⟨K,hK,n₀,h⟩ := hCap P Bs T pad Cf cf hP χ hχ (2*C) m
  refine ⟨2*K,by positivity,n₀,?_⟩
  intro F N L Λ hn hF hL hInner Zh i j h₁ h₂ Z
  have ha : 0≤L.I.a := hF.ok.start.trans hL.start
  have hb : L.I.b≤F.E.T := hL.suffix.trans (hL.stop.trans hF.ok.stop)
  have hh : 0≤L.I.h := by rw [hInner.1]; unfold scH powScale; positivity
  have hw : 0≤logScale N := zero_le_one.trans (mid_logScale_one_le N hF.two)
  let D := C*logScale N^m*dCur L
  have hD : 0≤D := by unfold D dCur charge; positivity
  obtain ⟨g₁,hcd₁,hg₁⟩ := current_tcur_extension F L χ hχ Zh i j hF.env hF.two ha hb hL.order
  obtain ⟨g₂,hcd₂,hg₂⟩ := current_tcur_extension F L χ hχ Zh j i hF.env hF.two ha hb hL.order
  let y := fun t=>g₁ t-g₂ t
  have hcd : ContDiff ℝ 1 y := hcd₁.sub hcd₂
  have hy (t : ℝ) (ht : t∈Icc L.I.a L.I.b) :
      ‖y t‖+L.I.h*‖deriv y t‖≤ (2*C)*logScale N^m*dCur L := by
    have hd₁ := hcd₁.differentiable (by norm_num) t
    have hd₂ := hcd₂.differentiable (by norm_num) t
    have hv := norm_sub_le (Tcur F L χ Zh i j t) (Tcur F L χ Zh j i t)
    have hder : deriv y t=deriv g₁ t-deriv g₂ t := deriv_sub hd₁ hd₂
    have hd := mul_le_mul_of_nonneg_left
      (norm_sub_le (deriv (Tcur F L χ Zh i j) t) (deriv (Tcur F L χ Zh j i) t)) hh
    rw [hder]
    change ‖g₁ t-g₂ t‖+L.I.h*‖deriv g₁ t-deriv g₂ t‖≤_
    rw [(hg₁ t ht).1,(hg₂ t ht).1,(hg₁ t ht).2,(hg₂ t ht).2]
    nlinarith only [hv,hd,h₁ t ht,h₂ t ht]
  have hz : ∀ t∈Icc L.I.a L.I.b,‖(0:Pos)‖+L.I.h*‖deriv (fun _ : ℝ=>(0:Pos)) t‖≤(2*C)*logScale N^m*dCur L := by
    intro t _
    simp only [norm_zero,deriv_const,mul_zero,zero_add]
    exact (show 0≤2*D by positivity).trans_eq (by unfold D; ring)
  obtain ⟨hc₁,hz₁⟩ := h F N L Λ hn hF hL hInner Z i j y hcd hy
  obtain ⟨hc₂,hz₂⟩ := h F N L Λ hn hF hL hInner Z i j (fun _=>0) contDiff_const hz
  have hEq : F.workAt L.I.a Z (fun t=>(F.rel L.I.a Z i j t).1+y t)
      (Icc L.I.a L.I.b) i j=F.workAt L.I.a Z (ycur F L χ Zh Z i j) (Icc L.I.a L.I.b) i j := by
    unfold Pred.workAt
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have he : (F.rel L.I.a Z i j t).1+y t=ycur F L χ Zh Z i j t := by
      dsimp [y,ycur]
      rw [(hg₁ t ht).1,(hg₂ t ht).1]
      abel
    change inner ℝ (fineK F.E F.Kt N ((F.rel L.I.a Z i j t).1+y t)) (F.coef L.I.a Z i j t)=
      inner ℝ (fineK F.E F.Kt N (ycur F L χ Zh Z i j t)) (F.coef L.I.a Z i j t)
    rw [he]
  rw [hEq] at hc₁ hz₁
  simp only [add_zero] at hc₂ hz₂
  unfold currentSignedWeight
  refine ⟨(abs_sub _ _).trans ((add_le_add hc₁ hc₂).trans_eq (by ring)),?_⟩
  intro hfar
  rw [hz₁ hfar,hz₂ hfar,sub_self]

end ChaosF.Proofs
