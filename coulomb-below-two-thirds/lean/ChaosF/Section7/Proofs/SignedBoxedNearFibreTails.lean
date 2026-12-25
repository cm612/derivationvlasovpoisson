module

public import ChaosF.Section7.Proofs.SignedNearSourceLaw
public import ChaosF.Section7.Proofs.SignedSourceFibre
public import ChaosF.Section7.Proofs.SignedBoxSourceLaw

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped ENNReal

/-- Fixed-colour conditional concentration for the boxed actual near source.
The retained first-colour weights and marks are arbitrary here. Their
geometry enters only through the supplied replacement envelope. -/
theorem signed_boxed_near_fibre_tails_uniform (T pad Cf cf : ℝ) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) 
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (Q : Set Phase) (hQ : MeasurableSet Q),
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad) (hc : L.I.a+L.I.h ∈ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Fintype.card κ ≤ N →
      ∀ (x : ι → Phase) (π : ι → ℝ), (∀ i, 0 ≤ π i) →
      ∀ p : ℝ, 0 < p → ∀ D : Phase → ℝ, Measurable D →
      ∀ B : ℝ, 0 ≤ B → (∀ z, 0 ≤ D z ∧ D z ≤ B) →
      let U := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let raw := fun i => signedKernelImpulse F L U (x i)
      let X := fun i => Q.indicator (raw i)
      (∀ z∈Q, (∑ i, π i*min p ‖raw i z‖) ≤ D z) →
      ∀ V t : ℝ, 0 < V → 0 < t → (N:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V →
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let Y := fun i z => rproj p (X i z)
      let H := fun i (Z : κ → Phase) => ∑ j, (Y i (Z j)-∫ z, Y i z ∂μ)
      let G := fun Z : κ → Phase => ∑ j, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)
      let W := ∑ i, π i
      let E := Real.sqrt (2*V*t)+(2*B)*t/3
      let ν := Measure.pi fun _ : κ => μ
      ν {Z | W*(Real.sqrt 2*σ)+E ≤ ∑ i, π i*‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | W*(2*σ^2)+(2*p)*E ≤ ∑ i, π i*signedHuber p ‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | W*(σ^2/p)+E ≤ G Z} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨C,u₀,hC,hu₀,hSource⟩ := signed_near_source_law_uniform T pad Cf cf
  refine ⟨C,u₀,hC,hu₀,?_⟩
  intro F N L χ hχ P Bs h Λ hL b hb he hd μ hProb K hK hμ Q hQ
  have hs := hSource L χ hχ P Bs h hL b hb he hd μ K hK hμ
  intro ha hc h1 h2 h3 h4 ι κ hι hκ hn x π hπ p hp D hD B hB hDB
  dsimp only
  intro hDom V t hV ht hVar
  let U := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
  let raw := fun i => signedKernelImpulse F L U (x i)
  let X := fun i => Q.indicator (raw i)
  let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
  have hRaw (i) := hs ha hc h1 h2 h3 h4 (x i) p hp
  have hX (i) := signed_box_source_law μ Q hQ (raw i) (hRaw i).1 (hRaw i).2.2.1 p hp.le
  have hDom' (z) : (∑ i, π i*min p ‖X i z‖) ≤ D z := by
    by_cases hz : z∈Q
    · simpa only [X,indicator_of_mem hz] using hDom z hz
    · simpa [X,hz,min_eq_right hp.le] using (hDB z).1
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hN : (Fintype.card κ:ℝ) ≤ N := by exact_mod_cast hn
  have hh : 0 < L.I.h := hd.trans_le h2
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hσ' (i) : (Fintype.card κ:ℝ)*(∫ z, ‖X i z‖^2 ∂μ) ≤ σ^2 := by
    unfold σ
    rw [Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hX i).2.2.1 (Nat.cast_nonneg _)).trans ?_
    exact (mul_le_mul_of_nonneg_right hN (integral_nonneg fun _ => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (hRaw i).2.2.2.2.1 (Nat.cast_nonneg _))
  have hV' : (Fintype.card κ:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V :=
    (mul_le_mul_of_nonneg_right hN (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))).trans hVar
  exact signed_source_fibre_tails μ X (fun i => (hX i).1) (fun i => (hX i).2.1)
    σ hσ hσ' π hπ p hp D hD B hB hDB hDom' V t hV ht hV'

/-- Specialization of the uniform estimate to the given restart. -/
theorem signed_boxed_near_fibre_tails {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (b : ℝ) (hb : 2*rr L ≤ b) (he : 0 < F.E.ε N) (hd : 0 < rr L)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (Q : Set Phase) (hQ : MeasurableSet Q) :
    ∃ C u₀ : ℝ, 0 ≤ C ∧ 0 < u₀ ∧
      ∀ (ha : L.I.a ∈ paddedWindow F.E.T pad) (hc : L.I.a+L.I.h ∈ paddedWindow F.E.T pad),
      rr L ≤ 1 → rr L ≤ L.I.h → L.I.h ≤ u₀ → L.I.h ≤ 1 →
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Fintype.card κ ≤ N →
      ∀ (x : ι → Phase) (π : ι → ℝ), (∀ i, 0 ≤ π i) →
      ∀ p : ℝ, 0 < p → ∀ D : Phase → ℝ, Measurable D →
      ∀ B : ℝ, 0 ≤ B → (∀ z, 0 ≤ D z ∧ D z ≤ B) →
      let U := fun w => outForce χ F.E.ζ (F.E.ε N) (rr L) w-outForce χ F.E.ζ (F.E.ε N) b w
      let raw := fun i => signedKernelImpulse F L U (x i)
      let X := fun i => Q.indicator (raw i)
      (∀ z∈Q, (∑ i, π i*min p ‖raw i z‖) ≤ D z) →
      ∀ V t : ℝ, 0 < V → 0 < t → (N:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V →
      let σ := Real.sqrt ((N:ℝ)*(K*C*charge N^2*L.I.h*(1+|Real.log (rr L)|)^3))
      let Y := fun i z => rproj p (X i z)
      let H := fun i (Z : κ → Phase) => ∑ j, (Y i (Z j)-∫ z, Y i z ∂μ)
      let G := fun Z : κ → Phase => ∑ j, ∑ i, π i*(if p < ‖X i (Z j)‖ then p else 0)
      let W := ∑ i, π i
      let E := Real.sqrt (2*V*t)+(2*B)*t/3
      let ν := Measure.pi fun _ : κ => μ
      ν {Z | W*(Real.sqrt 2*σ)+E ≤ ∑ i, π i*‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | W*(2*σ^2)+(2*p)*E ≤ ∑ i, π i*signedHuber p ‖H i Z‖} ≤ ENNReal.ofReal (Real.exp (-t)) ∧
      ν {Z | W*(σ^2/p)+E ≤ G Z} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  obtain ⟨C,u₀,hC,hu₀,hUniform⟩ := signed_boxed_near_fibre_tails_uniform T pad Cf cf
  exact ⟨C,u₀,hC,hu₀,hUniform L χ hχ P Bs h hL b hb he hd μ K hK hμ Q hQ⟩

end ChaosF.S7
