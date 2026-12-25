module
public import ChaosF.Section6.Proofs.CurrentReceiverShiftBounds

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 750000 in
/-- The clipped pair variable has the sharp uniform work cap and
the smaller displacement-sensitive cap on the whole offset plane. -/
theorem current_pair_caps (hCap : CurrentCapInput)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (hCf : 0≤Cf)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (C : ℝ) (hC : 0≤C) (m : ℕ) :
    ∃ K B : ℝ,0<K ∧ 0<B ∧ ∃ N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),
      N₀≤N→F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→L.InnerL→
      Real.exp (max 1 Cf*scTau N)≤2→0<F.E.ε N→F.E.ε N≤scRho N→scRho N≤scRf N→
      0<scRf N→0<scBf N→scBf N≤1→8*scRf N≤scBf N→2*Cf*scTau N≤scBf N/2→
      ∀ Lω : ℝ≥0,LipschitzWith Lω P.ω→
      (2*C*logScale N^m*dCur L≤scRf N/8)→
      (2*Cf*scTau N+4*scRf N+(2*C*logScale N^m*dCur L)/L.I.h≤scBf N/4)→
      ∀ (Zh : Config N) (i j : Fin N),
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh i j t‖+L.I.h*‖deriv (Tcur F L χ Zh i j) t‖≤C*logScale N^m*dCur L)→
      (∀ t∈Icc L.I.a L.I.b,‖Tcur F L χ Zh j i t‖+L.I.h*‖deriv (Tcur F L χ Zh j i) t‖≤C*logScale N^m*dCur L)→
      ∀ xy,|currentClippedPairValue F L χ Zh i j xy|≤K*sStar2 F.E N ∧
        |currentClippedPairValue F L χ Zh i j xy|≤B*(charge N/(F.E.ε N)^2)*(2*C*logScale N^m*dCur L) := by
  obtain ⟨K,hK,N₀,hcap⟩ := current_signed_pair_cap hCap P Bs T pad Cf cf hP χ hχ C hC m
  obtain ⟨B,hB,hlinear⟩ := current_signed_pair_linear_cap Bs Cf hCf
  refine ⟨K,B,hK,hB,N₀,?_⟩
  intro F N L Λ hN hF hL hI hexp he heρ hρR hR hb hb1 hspace hvel Lω hω hsmall hvelsmall Zh i j h₁ h₂ xy
  let D := 2*C*logScale N^m*dCur L
  let ξ : Fin N→Pos := fun k=>if k=i then clip xy.1 else if k=j then clip xy.2 else 0
  have hξ (k : Fin N) : ‖ξ k‖≤1 := by
    unfold ξ
    by_cases hi : k=i
    · rw [if_pos hi]
      exact current_clip_norm xy.1
    · rw [if_neg hi]
      by_cases hj : k=j
      · rw [if_pos hj]
        exact current_clip_norm xy.2
      · rw [if_neg hj,norm_zero]
        norm_num
  have hPF : F.P.Ok := by rw [hF.prof]; exact hP
  have hωF : LipschitzWith Lω F.P.ω := by rw [hF.prof]; exact hω
  obtain ⟨hΔ,hΔD,hδ⟩ := current_receiver_shift_bounds (F:=F) L χ hχ Zh i j P Bs T pad Cf cf Λ hF hL hI C hC m h₁ h₂
  have hD : 0≤D := hΔ.trans hΔD
  have hh : 0<L.I.h := by rw [hI.1]; unfold scH powScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hR' : D≤scRf N := hsmall.trans (by linarith)
  have hA (t : ℝ) (ht : t∈Icc L.I.a L.I.b) := hδ t ht
  change |currentSignedWeight F L χ Zh (shift Zh ξ) i j|≤_ ∧ _
  refine ⟨(hcap F N L Λ hN hF hL hI Zh i j h₁ h₂ (shift Zh ξ)).1,?_⟩
  exact hlinear L χ hχ Zh ξ hξ i j P T pad cf Λ hF hL hPF hexp he heρ hρR hR hb hb1 hspace hvel
    Lω hωF D (D/L.I.h) hD (div_nonneg hD hh.le) hvelsmall
    (fun t ht=>(hA t ht).1.trans (hΔD.trans hR'))
    (fun t ht=>(hA t ht).2.1.trans (hΔD.trans hR'))
    (fun t ht=>(hA t ht).2.2.1.trans hΔD)
    (fun t ht=>(hA t ht).2.2.2)

end ChaosF.Proofs
