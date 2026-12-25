module

public import ChaosF.Section7.Proofs.SignedBoxedNearFibreTails
public import ChaosF.Section7.Proofs.SignedBoxedNearEnvelope

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

/-- The fixed-colour concentration estimates with the actual dyadic
replacement envelope supplied by retained tube counts. -/
theorem signed_near_fibre_from_geometry_uniform (T pad Cf cf : ℝ) :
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
    (hsmall : Cf*L.I.h^2 ≤ 1/24),
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hW : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Fintype.card κ ≤ N →
      ∀ (x : ι → Phase) (π : ι → ℝ), (∀ i, ‖(x i).2‖≤R) → (∀ i, 0 ≤ π i) →
      ∀ W B p : ℝ, 0 ≤ W → 0 ≤ B → 0 < p → (∑ i, π i) ≤ W →
      let r := fun k : ℕ => b/(2:ℝ)^k
      let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
      let J := (Finset.range (k₀+1)).sigma U
      let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
      let q := charge N
      (∀ k∈Finset.range (k₀+1), ∀ u∈U k, ∀ z∈Q,
        ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
          ‖(F.E.φ t L.I.a (x i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r k ∧
          ‖(F.E.φ t L.I.a (x i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*u), π i ≤
        W*(l*(r k)^2*u*min 1 (u^3))+B) →
      ∀ V t : ℝ, 0 < V → 0 < t →
      4*(J.card:ℝ)^2*(1600^2*q*l*W*(W*l*b^2+B)) ≤ V →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let X := fun i => Q.indicator (signedKernelImpulse F L U₀ (x i))
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let Y := fun i z => rproj p (X i z)
      let H := fun i (Z : κ → Phase) => ∑ j, (Y i (Z j)-∫ z, Y i z ∂μ)
      let G := fun Z : κ → Phase => ∑ j, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)
      let Wt := ∑ i, π i
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      let ν := Measure.pi fun _ : κ => μ
      ν {Z | Wt*(Real.sqrt 2*σ)+E ≤ ∑ i, π i*‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | Wt*(2*σ^2)+(2*p)*E ≤ ∑ i, π i*signedHuber p ‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | Wt*(σ^2/p)+E ≤ G Z} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨C,u₀,hC,hu₀,hBox⟩ := signed_boxed_near_fibre_tails_uniform T pad Cf cf
  refine ⟨C,u₀,hC,hu₀,?_⟩
  classical
  intro F N L χ hχ P Bs h Λ hL b hb he hd μ hProb K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall
  have hFibre := hBox L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ
  intro ha hW h₁ h₂ h₃ h₄ ι κ hι hκ hN x π hx hπ W B p hW0 hB hp hWt
  dsimp only
  intro hgeom V t hV ht hRate
  have hh : 0 < L.I.h := hd.trans_le h₂
  have hc : L.I.a+L.I.h∈paddedWindow F.E.T pad := hW ⟨by linarith,le_rfl⟩
  obtain ⟨D,hDm,hDcap,hDdom,hDVar⟩ := signed_boxed_near_envelope
    L χ hχ P Bs T pad Cf cf h hL ha hW hsmall he hh hd b hb k₀ hk₀ R v hv μ K hK hμ
    Q hQ hQr π hπ x hx W B p hW0 hB hp.le hWt hgeom
  let r := fun k : ℕ => b/(2:ℝ)^k
  let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
  let J := (Finset.range (k₀+1)).sigma U
  let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
  let B₀ := (J.card:ℝ)*(1600*W*charge N*l*b+B*p)
  have hB₀ : 0 ≤ B₀ := by
    unfold B₀ l
    have hb0 : 0 < b := by linarith
    have hq0 : 0 ≤ charge N := by unfold charge; positivity
    have hCf := h.env.data.C_pos
    have hK₀ := coarseMassK_nonneg Cf cf hCf.le
    positivity
  have hVar : (N:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V := by
    rw [show (N:ℝ)*(4*∫ z, D z^2 ∂μ)=4*((N:ℝ)*(∫ z, D z^2 ∂μ)) by ring]
    exact (mul_le_mul_of_nonneg_left hDVar (by norm_num)).trans (by simpa only [mul_assoc] using hRate)
  exact hFibre ha hc h₁ h₂ h₃ h₄ hN x π hπ p hp D hDm B₀ hB₀ hDcap hDdom V t hV ht hVar

/-- Specialization of the uniform estimate to the given restart. -/
theorem signed_near_fibre_from_geometry {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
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
    (hsmall : Cf*L.I.h^2 ≤ 1/24) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad)
        (hW : Icc L.I.a (L.I.a+L.I.h) ⊆ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Fintype.card κ ≤ N →
      ∀ (x : ι → Phase) (π : ι → ℝ), (∀ i, ‖(x i).2‖≤R) → (∀ i, 0 ≤ π i) →
      ∀ W B p : ℝ, 0 ≤ W → 0 ≤ B → 0 < p → (∑ i, π i) ≤ W →
      let r := fun k : ℕ => b/(2:ℝ)^k
      let U := fun k => (Finset.range (v k+1)).image (fun j => (2:ℝ)^j*(r k/L.I.h))
      let J := (Finset.range (k₀+1)).sigma U
      let l := (216*729)*K*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*L.I.h
      let q := charge N
      (∀ k∈Finset.range (k₀+1), ∀ u∈U k, ∀ z∈Q,
        ∑ i∈Finset.univ.filter (fun i => ∃ t∈Icc L.I.a (L.I.a+L.I.h),
          ‖(F.E.φ t L.I.a (x i)).1-(F.E.φ t L.I.a z).1‖ ≤ 3*r k ∧
          ‖(F.E.φ t L.I.a (x i)).2-(F.E.φ t L.I.a z).2‖ ≤ 3*u), π i ≤
        W*(l*(r k)^2*u*min 1 (u^3))+B) →
      ∀ V t : ℝ, 0 < V → 0 < t →
      4*(J.card:ℝ)^2*(1600^2*q*l*W*(W*l*b^2+B)) ≤ V →
      let U₀ := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let X := fun i => Q.indicator (signedKernelImpulse F L U₀ (x i))
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let Y := fun i z => rproj p (X i z)
      let H := fun i (Z : κ → Phase) => ∑ j, (Y i (Z j)-∫ z, Y i z ∂μ)
      let G := fun Z : κ → Phase => ∑ j, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)
      let Wt := ∑ i, π i
      let E := Real.sqrt (2*V*t)+(2*((J.card:ℝ)*(1600*W*q*l*b+B*p)))*t/3
      let ν := Measure.pi fun _ : κ => μ
      ν {Z | Wt*(Real.sqrt 2*σ)+E ≤ ∑ i, π i*‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | Wt*(2*σ^2)+(2*p)*E ≤ ∑ i, π i*signedHuber p ‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | Wt*(σ^2/p)+E ≤ G Z} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨C,u₀,hC,hu₀,hUniform⟩ := signed_near_fibre_from_geometry_uniform T pad Cf cf
  exact ⟨C,u₀,hC,hu₀,hUniform L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ R hQr k₀ hk₀ v hv hsmall⟩

end ChaosF.S7
