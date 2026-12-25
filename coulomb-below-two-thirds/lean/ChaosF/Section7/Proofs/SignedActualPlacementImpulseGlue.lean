module
public import ChaosF.Section7.Proofs.SignedActualImpulseSplit
public import ChaosF.Section7.Proofs.SignedPlacementImpulseGlue

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- The weighted clipped cost for the literal `Jhat`, split at a chosen
radius. Every source is kept, whereas the box is used to estimate the
single-mark means and tails. -/
theorem signed_actual_placement_impulse_glue {F : Pred} {N m : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (he : 0 < F.E.ε N) (y : ℝ) (Z : Config N)
    (Q : Set Phase) (hZ : ∀ i, Z i∈Q) (μ : Measure Phase)
    (w : (Fin (m+1) → Fin N) → ℝ) (hw : ∀ t, 0 ≤ w t)
    (e : ℝ) (he₀ : 0 ≤ e) :
    open Classical in
    let B := outForce χ F.E.ζ (F.E.ε N) y
    let K := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-B x
    let x := fun i => Q.indicator (signedKernelImpulse F L K (Z i))
    let X := fun i j => x i (Z j)
    let mean := fun i => ∫ z, signedKernelImpulse F L K (Z i) z ∂μ
    let clippedMean := fun i => ∫ z, rproj (T0 L) (x i z) ∂μ
    let farBias := fun i =>
      ((∑ j∈Finset.univ.erase i, signedKernelImpulse F L B (Z i) (Z j)) -
        signedFieldImpulse F L (Z i))+
        ((Finset.univ.erase i).card:ℝ) • mean i
    (∀ i : Fin N, (N:ℝ)*‖clippedMean i-mean i‖+(m:ℝ)*‖mean i‖+‖farBias i‖≤e) →
    let E := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let Y := fun t => ∑ j∈Finset.univ \ T t, (rproj (T0 L) (X (t 0) j)-clippedMean (t 0))
    let R := fun t => ∑ j∈(T t).erase (t 0), min (T0 L) ‖X (t 0) j‖
    let G := fun t => ∑ j∈Finset.univ \ T t, if T0 L < ‖X (t 0) j‖ then T0 L else 0
    let J := Jhat F L χ Z
    (∑ t∈E, w t*‖J (t 0)‖) ≤
        (∑ t∈E, w t*‖Y t‖)+e*(∑ t∈E, w t)+(∑ t∈E, w t*R t)+(∑ t∈E, w t*G t) ∧
      (∑ t∈E, w t*‖J (t 0)‖^2) ≤
        ((∑ t∈E, w t*signedHuber (T0 L) ‖(2:ℝ) • Y t‖)+4*e^2*(∑ t∈E, w t))/2+
          (2*T0 L)*(∑ t∈E, w t*R t)+T0 L*(∑ t∈E, w t*G t) := by
  classical
  dsimp only
  intro hErr
  let B := outForce χ F.E.ζ (F.E.ε N) y
  let K := fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-B x
  let x := fun i => Q.indicator (signedKernelImpulse F L K (Z i))
  let X := fun i j => x i (Z j)
  let mean := fun i => ∫ z, signedKernelImpulse F L K (Z i) z ∂μ
  let clippedMean := fun i => ∫ z, rproj (T0 L) (x i z) ∂μ
  let farBias := fun i =>
      ((∑ j∈Finset.univ.erase i, signedKernelImpulse F L B (Z i) (Z j)) -
        signedFieldImpulse F L (Z i))+
        ((Finset.univ.erase i).card:ℝ) • mean i
  have hp : 0≤T0 L := by
    unfold T0 scGam powScale Restart.sq
    positivity
  have hJ (i) : Jhat F L χ Z i =
      rproj (T0 L) ((∑ j∈Finset.univ.erase i, (X i j-mean i))+farBias i) := by
    unfold Jhat
    congr 1
    rw [signed_actual_impulse_split L χ hχ P Bs T pad Cf cf h ha hb he y Z i]
    simp only [X,x,Set.indicator_of_mem (hZ _),Finset.sum_sub_distrib,Finset.sum_const,
      farBias,Nat.cast_smul_eq_nsmul]
    unfold K B
    abel
  have hb' := signed_placement_impulse_glue w hw X mean clippedMean farBias (T0 L) e hp he₀ hErr
  dsimp only at hb'
  simp_rw [←hJ] at hb'
  exact hb'

end ChaosF.S7
