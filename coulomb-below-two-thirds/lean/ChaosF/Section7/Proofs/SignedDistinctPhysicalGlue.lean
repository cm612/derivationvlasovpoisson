module
public import ChaosF.Section7.Proofs.SignedDistinctPhysicalNear
public import ChaosF.Section7.Proofs.SignedPhysicalSquareRoot

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 Classical

set_option maxHeartbeats 1000000 in
/-- Apply the normalized quadratic assembly to one distinct-source orientation. -/
theorem signed_distinct_physical_glue {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (he : 0 < F.E.ε N) (Z : Config N) (S : Finset (Fin N)) (A : ℝ) (rev : Fin 3)
    (Q : Set Phase) (hZ : ∀ i, Z i∈Q) (μ : Measure Phase)
    (C : Set Phase) (W₀ W D₁ D₂ Drep Dflag E : ℝ)
    (hW₀ : W₀ ≤ W) (hE : 0 ≤ E)
    (hA : 0 < L.sq) (hΓ : 1 ≤ scGam N)
    (hw : ∀ t, 0 ≤ signedDistinctWeight (F:=F) L A Z S rev t) :
    let Bp := charge N/scRf N^2
    let B := outForce χ F.E.ζ (F.E.ε N) (signedNearRadius N)
    let K := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-B x
    let x := fun i => Q.indicator (signedKernelImpulse F L K (Z i))
    let X := fun i j => x i (Z j)
    let mean := fun i => ∫ z, signedKernelImpulse F L K (Z i) z ∂μ
    let clippedMean := fun i => ∫ z, rproj (T0 L) (x i z) ∂μ
    let farBias := fun i =>
      ((∑ j∈Finset.univ.erase i, signedKernelImpulse F L B (Z i) (Z j)) -
        signedFieldImpulse F L (Z i))+
        ((Finset.univ.erase i).card:ℝ) • mean i
    (∀ i : Fin N, (N:ℝ)*‖clippedMean i-mean i‖+3*‖mean i‖+‖farBias i‖ ≤ E*L.sq) →
    let I := Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t)
    let T := fun t : Fin 4 → Fin N => Finset.univ.image t
    let w := signedDistinctWeight (F:=F) L A Z S rev
    let w' := fun t => if Z (t 0)∈C then 0 else w t
    let Y := fun t => ∑ j∈Finset.univ \ T t, (rproj (T0 L) (X (t 0) j)-clippedMean (t 0))
    let R := fun t => ∑ j∈(T t).erase (t 0), min (T0 L) ‖X (t 0) j‖
    let G := fun t => ∑ j∈Finset.univ \ T t, if T0 L < ‖X (t 0) j‖ then T0 L else 0
    Bp*(∑ t∈I, w t) ≤ W →
    Bp*(scGam N)^2*(∑ t∈I, if Z (t 0)∈C then w t else 0) ≤ W₀ →
    Bp*(∑ t∈I, w' t*‖Y t‖) ≤ D₁ →
    Bp*(∑ t∈I, w' t*signedHuber (T0 L) ‖(2:ℝ) • Y t‖) ≤ D₂*L.sq^2 →
    T0 L*(Bp*(∑ t∈I, w t*R t)) ≤ Drep*L.sq^2 →
    T0 L*(Bp*(∑ t∈I, w' t*G t)) ≤ Dflag*L.sq^2 →
    Bp*(∑ t∈I, w t*‖Jhat F L χ Z (t 0)‖^2) ≤ (D₂/2+2*E^2*W+2*Drep+Dflag+W)*L.sq^2 := by
  classical
  dsimp only
  intro hErr hMass hCut hLin hHuber hRep hFlag
  let Bp := charge N/scRf N^2
  let w := signedDistinctWeight (F:=F) L A Z S rev
  have hBp : 0 ≤ Bp := by unfold Bp charge; positivity
  have hCutCommute : ∀ t : Fin 4 → Fin N,
      (if Z (t 0)∈C then 0 else Bp*w t)=Bp*(if Z (t 0)∈C then 0 else w t) := by
    intro t; split_ifs <;> simp
  have hCutCommute' : ∀ t : Fin 4 → Fin N,
      (if Z (t 0)∈C then Bp*w t else 0)=Bp*(if Z (t 0)∈C then w t else 0) := by
    intro t; split_ifs <;> simp
  have hG := signed_physical_square_root (m:=3) L χ hχ P Bs T pad Cf cf h ha hb he
    (signedNearRadius N) Z Q hZ μ (fun t => Bp*w t) (fun t => mul_nonneg hBp (hw t))
    C W D₁ D₂ Drep Dflag E hE hA hΓ
  have hI := hG (by simpa only [Nat.cast_ofNat] using hErr)
  simp only [hCutCommute,hCutCommute',mul_assoc,←Finset.mul_sum] at hI
  have hc := hCut.trans hW₀
  have hc' := (show scGam N^2*(Bp*(∑ t ∈ Finset.univ.filter (fun t : Fin 4 → Fin N => Function.Injective t),
      if Z (t 0)∈C then w t else 0)) ≤ W from by
      rw [←mul_assoc,mul_comm (scGam N^2) Bp]
      exact hc)
  simpa only [←mul_assoc (2:ℝ) (E^2) W] using hI hMass hc' hLin hHuber hRep hFlag

end ChaosF.S7
