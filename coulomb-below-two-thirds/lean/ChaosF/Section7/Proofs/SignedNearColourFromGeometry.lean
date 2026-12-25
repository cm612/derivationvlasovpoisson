module
public import ChaosF.Section7.Proofs.SignedNearFibreFromGeometry
public import ChaosF.Section7.Proofs.SignedRealColourTail

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 RepulsiveChaos ChaosF.Proofs Classical
open scoped ENNReal

/-- The three real conditional tails from the geometric near envelope
give the unconditioned grouped events on a prescribed good set.
Its support, selection, and trimmed tube hypotheses need be verified
only on that set, not on all completions of a receiver fibre. -/
theorem signed_near_colour_tails_from_geometry_uniform (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) 
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (Q : Set Phase) (hQ : MeasurableSet Q)
    (R : ℝ) (hQr : ∀ z∈Q, ‖z.2‖ ≤ R)
    (k₀ : ℕ) (hk₀ : b/rr L ≤ (2:ℝ)^k₀)
    (v : ℕ → ℕ) (hv : ∀ k∈Finset.range (k₀+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(v k)*(b/(2:ℝ)^k/L.I.h))
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    {κ : Type} [MeasurableSpace κ] (ρ : Measure κ) [IsProbabilityMeasure ρ]
    (col : κ → Fin N → Prop) [∀ c, DecidablePred (col c)],
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hW : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ (xa : ∀ c, ({i // col c i} → Phase) → Fin N → Phase)
        (π : ∀ c, ({i // col c i} → Phase) → Fin N → ℝ),
      ∀ W B p V t : ℝ, 0 ≤ W → 0 ≤ B → 0 < p → 0 < V → 0 < t →
      let r := fun k : ℕ => b/(2:ℝ)^k
      let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
      let J := (Finset.range (k₀+1)).sigma U
      let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
      let q := charge N
      4*(J.card:ℝ)^2*(1600^2*q*l*W*(W*l*b^2+B)) ≤ V →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let X := fun c v i => Q.indicator (signedKernelImpulse F L U₀ (xa c v i))
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      ∀ (G : Set (Config N)), MeasurableSet G →
      (∀ c (v : {i // col c i} → Phase),
        let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (col c)
        (∃ z : {i // ¬col c i} → Phase, e.symm (v,z)∈G) →
        (∀ i, ‖(xa c v i).2‖ ≤ R) ∧ (∀ i, 0≤π c v i) ∧ (∑ i, π c v i)≤W ∧
        (∀ k∈Finset.range (k₀+1), ∀ u∈U k, ∀ z∈Q,
          ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
            ‖(F.E.φ t L.I.a (xa c v i)).1-(F.E.φ t L.I.a z).1‖≤3*r k ∧
            ‖(F.E.φ t L.I.a (xa c v i)).2-(F.E.φ t L.I.a z).2‖≤3*u), π c v i ≤
          W*(l*(r k)^2*u*min 1 (u^3))+B)) →
      ∀ (A₁ A₂ A₃ : Config N → κ → ℝ≥0∞),
      (∀ c (v : {i // col c i} → Phase) (z : {i // ¬col c i} → Phase),
        let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (col c)
        e.symm (v,z)∈G →
        let H := fun i => ∑ j, (rproj p (X c v i (z j))-∫ w, rproj p (X c v i w) ∂μ)
        A₁ (e.symm (v,z)) c = ENNReal.ofReal (∑ i, π c v i*‖H i‖) ∧
        A₂ (e.symm (v,z)) c = ENNReal.ofReal (∑ i, π c v i*signedHuber p ‖H i‖) ∧
        A₃ (e.symm (v,z)) c = ENNReal.ofReal
          (∑ j, ∑ i, π c v i*(if p < ‖X c v i (z j)‖ then p else 0))) →
      ∀ (A₀ : (Config N → κ → ℝ≥0∞)) (θ : ℝ)
        (hcase : (A₀=A₁ ∧ W*(Real.sqrt 2*σ)+E≤θ) ∨
          (A₀=A₂ ∧ W*(2*σ^2)+(2*p)*E≤θ) ∨ (A₀=A₃ ∧ W*(σ^2/p)+E≤θ)),
      Measurable (Function.uncurry A₀) → ∀ (Y : Config N → ℝ≥0∞) (C₀ M δ : ℝ≥0∞),
      δ≠0 → δ≠∞ → (∀ Z∈G, ∀ c, A₀ Z c≤M) →
      (∀ Z∈G, Y Z≤C₀*(∫⁻ c, A₀ Z c ∂ρ)) →
      (Measure.pi fun _ : Fin N => μ) (G ∩ {Z | C₀*(ENNReal.ofReal θ+M*δ)<Y Z}) ≤
        ENNReal.ofReal (Real.exp (-t))/δ := by
  obtain ⟨C,u₀,hC,hu₀,hFibre⟩ := signed_near_fibre_from_geometry_uniform T pad Cf cf
  refine ⟨C,u₀,hC,hu₀,?_⟩
  classical
  intro F N L χ hχ P Bs h Λ hL b hb he hd μ hProb K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall κ hκ ρ hρ col hcol
  have hf := hFibre L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall
  intro ha hwin hr₁ hrh hh₀ hh₁ xa π W B p V t hW hB hp hV ht
  dsimp only
  intro hRate G hG hgeom A₁ A₂ A₃ hForm A₀ θ hcase hA₀ Y C₀ M δ hδ hδtop hcap havg
  apply signed_real_colour_tail μ ρ col G hG A₀ hA₀ Y C₀ M (ENNReal.ofReal (Real.exp (-t))) δ
    hδ hδtop θ hcap havg
  intro c z₀
  dsimp only
  intro hsome
  have hn : Fintype.card {i // ¬col c i} ≤ N := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (fun i : {i // ¬col c i} => i.val) Subtype.val_injective
  obtain ⟨hx,hπ,hWt,hTube⟩ := hgeom c z₀ hsome
  obtain ⟨hlin,hsq,hflag⟩ := hf ha hwin hr₁ hrh hh₀ hh₁ hn (xa c z₀) (π c z₀) hx hπ
    W B p hW hB hp hWt hTube V t hV ht hRate
  let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
  let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*charge N*l*b+B*p)))*t/3
  rcases hcase with ⟨rfl,hθ⟩ | ⟨rfl,hθ⟩ | ⟨rfl,hθ⟩
  · refine ⟨_,(∑ i, π c z₀ i)*(Real.sqrt 2*σ)+E,?_,fun z hz => (hForm c z₀ z hz).1,hlin⟩
    apply le_trans (b := W*(Real.sqrt 2*σ)+E) _ hθ
    gcongr
  · refine ⟨_,(∑ i, π c z₀ i)*(2*σ^2)+(2*p)*E,?_,fun z hz => (hForm c z₀ z hz).2.1,hsq⟩
    apply le_trans (b := W*(2*σ^2)+(2*p)*E) _ hθ
    gcongr
  · refine ⟨_,(∑ i, π c z₀ i)*(σ^2/p)+E,?_,fun z hz => (hForm c z₀ z hz).2.2,hflag⟩
    apply le_trans (b := W*(σ^2/p)+E) _ hθ
    gcongr

/-- Specialization of the uniform estimate to the given restart. -/
theorem signed_near_colour_tails_from_geometry {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (Q : Set Phase) (hQ : MeasurableSet Q)
    (R : ℝ) (hQr : ∀ z∈Q, ‖z.2‖ ≤ R)
    (k₀ : ℕ) (hk₀ : b/rr L ≤ (2:ℝ)^k₀)
    (v : ℕ → ℕ) (hv : ∀ k∈Finset.range (k₀+1),
      2*(R+Cf*L.I.h) ≤ (2:ℝ)^(v k)*(b/(2:ℝ)^k/L.I.h))
    (hsmall : Cf*L.I.h^2 ≤ 1/24)
    {κ : Type} [MeasurableSpace κ] (ρ : Measure κ) [IsProbabilityMeasure ρ]
    (col : κ → Fin N → Prop) [∀ c, DecidablePred (col c)] :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hW : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ (xa : ∀ c, ({i // col c i} → Phase) → Fin N → Phase)
        (π : ∀ c, ({i // col c i} → Phase) → Fin N → ℝ),
      ∀ W B p V t : ℝ, 0 ≤ W → 0 ≤ B → 0 < p → 0 < V → 0 < t →
      let r := fun k : ℕ => b/(2:ℝ)^k
      let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
      let J := (Finset.range (k₀+1)).sigma U
      let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
      let q := charge N
      4*(J.card:ℝ)^2*(1600^2*q*l*W*(W*l*b^2+B)) ≤ V →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let X := fun c v i => Q.indicator (signedKernelImpulse F L U₀ (xa c v i))
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      ∀ (G : Set (Config N)), MeasurableSet G →
      (∀ c (v : {i // col c i} → Phase),
        let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (col c)
        (∃ z : {i // ¬col c i} → Phase, e.symm (v,z)∈G) →
        (∀ i, ‖(xa c v i).2‖ ≤ R) ∧ (∀ i, 0≤π c v i) ∧ (∑ i, π c v i)≤W ∧
        (∀ k∈Finset.range (k₀+1), ∀ u∈U k, ∀ z∈Q,
          ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
            ‖(F.E.φ t L.I.a (xa c v i)).1-(F.E.φ t L.I.a z).1‖≤3*r k ∧
            ‖(F.E.φ t L.I.a (xa c v i)).2-(F.E.φ t L.I.a z).2‖≤3*u), π c v i ≤
          W*(l*(r k)^2*u*min 1 (u^3))+B)) →
      ∀ (A₁ A₂ A₃ : Config N → κ → ℝ≥0∞),
      (∀ c (v : {i // col c i} → Phase) (z : {i // ¬col c i} → Phase),
        let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (col c)
        e.symm (v,z)∈G →
        let H := fun i => ∑ j, (rproj p (X c v i (z j))-∫ w, rproj p (X c v i w) ∂μ)
        A₁ (e.symm (v,z)) c = ENNReal.ofReal (∑ i, π c v i*‖H i‖) ∧
        A₂ (e.symm (v,z)) c = ENNReal.ofReal (∑ i, π c v i*signedHuber p ‖H i‖) ∧
        A₃ (e.symm (v,z)) c = ENNReal.ofReal
          (∑ j, ∑ i, π c v i*(if p < ‖X c v i (z j)‖ then p else 0))) →
      ∀ (A₀ : (Config N → κ → ℝ≥0∞)) (θ : ℝ)
        (hcase : (A₀=A₁ ∧ W*(Real.sqrt 2*σ)+E≤θ) ∨
          (A₀=A₂ ∧ W*(2*σ^2)+(2*p)*E≤θ) ∨ (A₀=A₃ ∧ W*(σ^2/p)+E≤θ)),
      Measurable (Function.uncurry A₀) → ∀ (Y : Config N → ℝ≥0∞) (C₀ M δ : ℝ≥0∞),
      δ≠0 → δ≠∞ → (∀ Z∈G, ∀ c, A₀ Z c≤M) →
      (∀ Z∈G, Y Z≤C₀*(∫⁻ c, A₀ Z c ∂ρ)) →
      (Measure.pi fun _ : Fin N => μ) (G ∩ {Z | C₀*(ENNReal.ofReal θ+M*δ)<Y Z}) ≤
        ENNReal.ofReal (Real.exp (-t))/δ := by
  obtain ⟨C,u₀,hC,hu₀,hUniform⟩ := signed_near_colour_tails_from_geometry_uniform T pad Cf cf
  exact ⟨C,u₀,hC,hu₀,hUniform L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall ρ col⟩

end ChaosF.S7
