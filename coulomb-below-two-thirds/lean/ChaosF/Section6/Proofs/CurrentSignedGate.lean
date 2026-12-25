module
public import ChaosF.Section6.Proofs.CurrentSignedPairValue
public import ChaosF.Section6.Proofs.FrozenMeanConcreteScore

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace

/-- Both shifted and reference fine forces vanish outside the same
enlarged coarse visit. The two frozen displacements may each cost R,
and the two independent offset perturbations cost at most 4R. -/
theorem current_signed_coarse_gate {N : ℕ} (F : Pred) (L : Restart N) (χ : ℝ→ℝ)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hr : 0<scRf N)
    (he : 0<F.E.ε N) (heρ : F.E.ε N≤scRho N) (hρR : scRho N≤scRf N)
    (t : ℝ) (ht : t∈Icc L.I.a L.I.b)
    (h₁ : ‖Tcur F L χ Zh i j t‖≤scRf N) (h₂ : ‖Tcur F L χ Zh j i t‖≤scRf N) :
    7*scRf N<‖(F.rel L.I.a Zh i j t).1‖ →
      fineK F.E F.Kt N (ycur F L χ Zh (shift Zh ξ) i j t)=0 ∧
      fineK F.E F.Kt N (F.rel L.I.a (shift Zh ξ) i j t).1=0 := by
  intro hfar
  let R := scRf N
  let Z := shift Zh ξ
  let x := (F.rel L.I.a Zh i j t).1
  let y := (F.rel L.I.a Z i j t).1
  let z := ycur F L χ Zh Z i j t
  have ht' : t∈Icc F.α F.θ := ⟨hL.start.trans ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hrel : ‖y-x‖≤4*R := (norm_fst_le _).trans
    (nc_shift_bound L.I.a P Bs T pad Cf cf hF hexp Zh ξ hξ i j t ht')
  have hz : ‖z-x‖≤6*R := by
    have heq : z-x=(y-x)+(Tcur F L χ Zh i j t-Tcur F L χ Zh j i t) := by
      unfold z y x ycur
      abel
    rw [heq]
    exact ((norm_add_le _ _).trans (add_le_add hrel ((norm_sub_le _ _).trans (add_le_add h₁ h₂)))).trans_eq (by ring)
  have hxn : 7*R<‖x‖ := hfar
  have hy : scRho N≤‖y‖ := by
    have h := norm_add_le (x-y) y
    rw [sub_add_cancel,norm_sub_rev x y] at h
    linarith [hrel,hρR,hr.le]
  have hz' : scRho N≤‖z‖ := by
    have h := norm_add_le (x-z) z
    rw [sub_add_cancel,norm_sub_rev x z] at h
    linarith [hz,hρR,hr.le]
  exact ⟨cap_fine_support hF.env.cut hF.ok.smoothed he heρ hz',
    cap_fine_support hF.env.cut hF.ok.smoothed he heρ hy⟩

/-- Slow coarse pairs have zero current coefficient for all supported
offsets, before the matching is selected. -/
theorem current_signed_slow_gate {N : ℕ} (F : Pred) (L : Restart N)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (i j : Fin N)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hb : 0<scBf N)
    (hsmall : 8*scRf N≤scBf N)
    (hslow : ‖(F.rel L.I.a Zh i j F.α).2‖≤scBf N/2) :
    ∀ t,F.coef L.I.a (shift Zh ξ) i j t=0 := by
  intro t
  have hrel := nc_shift_bound L.I.a P Bs T pad Cf cf hF hexp Zh ξ hξ i j F.α
    (left_mem_Icc.mpr hF.ok.order)
  have hd : ‖(F.rel L.I.a (shift Zh ξ) i j F.α).2-(F.rel L.I.a Zh i j F.α).2‖≤4*scRf N :=
    (norm_snd_le _).trans hrel
  have h := norm_add_le ((F.rel L.I.a (shift Zh ξ) i j F.α).2-(F.rel L.I.a Zh i j F.α).2)
    (F.rel L.I.a Zh i j F.α).2
  rw [sub_add_cancel] at h
  have hvel : ‖(F.rel L.I.a (shift Zh ξ) i j F.α).2‖≤scBf N := by linarith
  unfold Pred.coef
  rw [hP.ω.2.2.1 _ ((div_le_one hb).mpr hvel),zero_smul]

end ChaosF.Proofs
