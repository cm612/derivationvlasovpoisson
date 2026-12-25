module
public import ChaosF.Section7.Proofs.SignedRepeatedGeometryRates
public import ChaosF.Section7.Proofs.SignedEdgeMassLog

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 700000 in
/-- The two mixed conditional edge costs and the two ordinary edge
costs share one logarithmic normalization, independently of the tree. -/
theorem signed_mixed_caps_log (A K Cf cf Dg : ℝ) (hA₀ : 0<A)
    (hK : 0 ≤ K) (hCf : 0 ≤ Cf) (hDg : 0 ≤ Dg) :
    ∃ U : ℝ, 0<U ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (hN : 2 ≤ N)
      (hOuter : L.Outer) {Λ : ℝ} (hL : L.Ok F Λ)
      (b δ : ℝ) (hb : 0 ≤ b) (hb₀ : b ≤ 1) (hδ : 0 < δ) (k l : ℕ)
      (hk' : (k:ℝ)+1 ≤ Dg*logScale N) (hl' : (l:ℝ)+1 ≤ Dg*logScale N)
      (hδ' : A*scRf N/δ ≤ Dg*logScale N^2),
      let q := charge N
      let τ := scTau N
      let R := scRf N
      let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
      let PV := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
        ((100*q)*(2*(A*R)/δ)*C*(2*(A*R))^2)
      let PH := ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T') *
        (((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)) +
        ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
      let D := U*logScale N^3
      PV ≤ ENNReal.ofReal (D*q*R^2) ∧ PH ≤ ENNReal.ofReal (D*q^2*τ) ∧
      ENNReal.ofReal (signedEdgeCost N A K Cf cf .visit) ≤ ENNReal.ofReal (D*τ*R^2) ∧
      ENNReal.ofReal (signedEdgeCost N A K Cf cf .suffix) ≤ ENNReal.ofReal (D*q*τ^2) := by
  let M := coarseMassK Cf cf
  let C := 4*K*(M+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  have hM : 0 ≤ M := coarseMassK_nonneg Cf cf hCf
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨Ce,hCe,hEdge⟩ := signed_edge_mass_log A K Cf cf hA₀.le hK hCf
  let U := 1+800*Dg^2*C*A^2+100*Dg*(K*M+8*Dg*C)+Ce
  have hU : 0<U := by unfold U; positivity
  refine ⟨U,hU,?_⟩
  intro F N L hN hOuter Λ hL b δ hb hb₀ hδ k l hk' hl' hδ'
  dsimp only
  have hA := hA₀
  let q := charge N
  let τ := scTau N
  let R₀ := scRf N
  let ℓ := logScale N
  have hn₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hq : 0<q := by unfold q charge; positivity
  have hτ : 0<τ := by unfold τ scTau powScale; positivity
  obtain ⟨_,_,_,hτ₁,_,_,_,_,_,_,_,hℓ,_⟩ := coarse_scale_bounds N hN
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hℓ₁ : 1 ≤ ℓ := hℓ
  have hℓ₂ : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
  have hℓ₃ : 1 ≤ ℓ^3 := one_le_pow₀ hℓ
  have hℓ₆ : 1 ≤ ℓ^6 := one_le_pow₀ hℓ
  have hb' : b∈Icc (0:ℝ) 1 := ⟨hb,hb₀⟩
  have hR : 0 < R₀ := by unfold R₀ scRf powScale; positivity
  let V := ((k:ℝ)+1)*((100*q)*(2*(A*R₀)/δ)*C*(2*(A*R₀))^2)
  let hI := L.I.b-L.I.a
  let hJ := L.T'-L.I.b
  let H := (q*τ)*hJ*(((k:ℝ)+1)*(100*q*K*M*b)*hI)+
      ((k:ℝ)+1)*((l:ℝ)+1)*(100*q*(8*(q*τ))*C)
  let j := signedEdgeCost N A K Cf cf .visit
  let h₀ := signedEdgeCost N A K Cf cf .suffix
  have hI₀ : 0 ≤ hI := sub_nonneg.mpr hL.order
  have hJ₀ : 0 ≤ hJ := sub_nonneg.mpr hL.suffix
  have hℓτ : L.ℓ=τ := hOuter.2.2.1
  have hTτ : L.T'-L.I.a ≤ τ := hL.suffix_len.trans_eq hℓτ
  have hI₁ : hI ≤ 1 := by unfold hI; linarith [hL.suffix]
  have hJ₁ : hJ ≤ 1 := by unfold hJ; linarith [hL.order]
  have hV₀ : 0 ≤ V := by unfold V; positivity
  have hH₀ : 0 ≤ H := by have hbR := hb'.1; unfold H; positivity
  have hJb := hEdge N hN SignedEdgeKind.visit
  have hHb := hEdge N hN SignedEdgeKind.suffix
  have hGeo := signed_repeated_geometry_rates q τ R₀ A C K M b δ (Dg*ℓ^2) hI hJ
    hq.le hτ.le hR hA hC hK hM hb' ⟨hI₀,hI₁⟩ ⟨hJ₀,hJ₁⟩ hδ hδ' k l
  have hU₁ : 800*Dg^2*C*A^2 ≤ U := by
    unfold U
    have ha' : 0 ≤ 100*Dg*(K*M+8*Dg*C) := by positivity
    linarith
  have hU₂ : 100*Dg*(K*M+8*Dg*C) ≤ U := by
    unfold U
    have ha' : 0 ≤ 800*Dg^2*C*A^2 := by positivity
    linarith
  have hU₃ : Ce ≤ U := by
    unfold U
    have ha' : 0 ≤ 800*Dg^2*C*A^2 := by positivity
    have ha'' : 0 ≤ 100*Dg*(K*M+8*Dg*C) := by positivity
    linarith
  have hV' : V ≤ (U*ℓ^3)*q*R₀^2 := by
    refine hGeo.1.trans ?_
    calc
      _  ≤  (800*(Dg*ℓ)*(Dg*ℓ^2)*C*A^2)*q*R₀^2 := by gcongr
      _ = (800*Dg^2*C*A^2)*ℓ^3*q*R₀^2 := by ring
      _  ≤  _ := by gcongr
  have hH' : H ≤ (U*ℓ^3)*q^2*τ := by
    refine hGeo.2.trans ?_
    calc
      _  ≤  (100*(Dg*ℓ)*(K*M*ℓ+8*(Dg*ℓ)*C))*q^2*τ := by
        have hKM : K*M ≤ K*M*ℓ := le_mul_of_one_le_right (by positivity) hℓ
        gcongr
      _ = (100*Dg*(K*M+8*Dg*C))*ℓ^2*q^2*τ := by ring
      _  ≤  (U*ℓ^3)*q^2*τ := by
        have hℓ₂₃ : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
        gcongr
  have hJ' : j ≤ (U*ℓ^3)*τ*R₀^2 := by
    refine hJb.2.2.trans ?_
    change Ce*ℓ^2*(τ*R₀^2) ≤ _
    rw [←mul_assoc]
    have hℓ₂₃ : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
    gcongr
  have hH'' : h₀ ≤ (U*ℓ^3)*q*τ^2 := by
    refine hHb.2.2.trans ?_
    change Ce*ℓ^2*(q*τ^2) ≤ _
    rw [←mul_assoc]
    have hℓ₂₃ : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
    gcongr
  have hVolI : (volume (Icc L.I.a L.I.b)).toReal=hI := by
    rw [Real.volume_Icc,ENNReal.toReal_ofReal hI₀]
  have hVolJ : (volume (Icc L.I.b L.T')).toReal=hJ := by
    rw [Real.volume_Icc,ENNReal.toReal_ofReal hJ₀]
  let PV := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
    ((100*q)*(2*(A*R₀)/δ)*C*(2*(A*R₀))^2)
  let PH := ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T') *
      (((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*M*b)*volume (Icc L.I.a L.I.b)) +
      ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
  have hcast (v : ℕ) : ((v:ℝ≥0∞)+1).toReal=(v:ℝ)+1 := by
    rw [ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_natCast,ENNReal.toReal_one]
  have hPV : PV.toReal=V := by
    simp only [PV,V,ENNReal.toReal_mul,Nat.cast_add,Nat.cast_one,hcast]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hPH : PH.toReal=H := by
    unfold PH H
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul,Nat.cast_add,Nat.cast_one,hcast,hVolI,hVolJ]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ q*τ),
      ENNReal.toReal_ofReal (by have := hb'.1; positivity : 0 ≤ 100*q*K*M*b),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 100*q*(8*(q*τ))*C)]
  have hvfin : PV≠∞ := by unfold PV; finiteness
  have hhfin : PH≠∞ := by unfold PH; finiteness
  change PV ≤ _ ∧ PH ≤ _ ∧ _ ∧ _
  refine ⟨?_,?_,ENNReal.ofReal_le_ofReal hJ',ENNReal.ofReal_le_ofReal hH''⟩
  · rw [←ENNReal.ofReal_toReal hvfin,hPV]
    exact ENNReal.ofReal_le_ofReal hV'
  · rw [←ENNReal.ofReal_toReal hhfin,hPH]
    exact ENNReal.ofReal_le_ofReal hH'

end ChaosF.S7
