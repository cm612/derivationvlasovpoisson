module
public import ChaosF.Section7.Proofs.SignedTrimmedImpulseAssembly

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

set_option maxHeartbeats 900000 in
/-- Squared rooted cost in physical units, keeping the mixed repeated-source
price separate from the flag and receiver-cut costs. -/
theorem signed_physical_square_root {F : Pred} {N m : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (he : 0 < F.E.ε N) (y : ℝ) (Z : Config N)
    (Q : Set Phase) (hZ : ∀ i, Z i∈Q) (μ : Measure Phase)
    (w : (Fin (m+1) → Fin N) → ℝ) (hw : ∀ t, 0 ≤ w t)
    (C : Set Phase) (W D₁ D₂ Drep Dflag E : ℝ)
    (hE : 0 ≤ E)
    (hA : 0 < L.sq) (hΓ : 1 ≤ scGam N) :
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
    (∀ i : Fin N, (N:ℝ)*‖clippedMean i-mean i‖+(m:ℝ)*‖mean i‖+‖farBias i‖ ≤ E*L.sq) →
    let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let w' := fun t => if Z (t 0)∈C then 0 else w t
    let Y := fun t => ∑ j∈Finset.univ \ T t, (rproj (T0 L) (X (t 0) j)-clippedMean (t 0))
    let R := fun t => ∑ j∈(T t).erase (t 0), min (T0 L) ‖X (t 0) j‖
    let G := fun t => ∑ j∈Finset.univ \ T t, if T0 L < ‖X (t 0) j‖ then T0 L else 0
    (∑ t∈I, w t) ≤ W →
    (scGam N)^2*(∑ t∈I, if Z (t 0)∈C then w t else 0) ≤ W →
    (∑ t∈I, w' t*‖Y t‖) ≤ D₁ →
    (∑ t∈I, w' t*signedHuber (T0 L) ‖(2:ℝ) • Y t‖) ≤ D₂*L.sq^2 →
    T0 L*(∑ t∈I, w t*R t) ≤ Drep*L.sq^2 →
    T0 L*(∑ t∈I, w' t*G t) ≤ Dflag*L.sq^2 →
    (∑ t∈I, w t*‖Jhat F L χ Z (t 0)‖^2) ≤ (D₂/2+2*E^2*W+2*Drep+Dflag+W)*L.sq^2 := by
  classical
  dsimp only
  intro hErr hMass hCut hLin hHuber hRep hFlag
  let γ := scGam N
  let p := T0 L
  let s := L.sq
  have hp : 0 < p := by change 0 < γ*s; positivity
  have hg : 0 < γ := by linarith
  have hcut := (le_div_iff₀ (sq_pos_of_pos hg)).mpr
    ((mul_comm _ (γ^2)).le.trans hCut)
  have hrep := (le_div_iff₀ hp).mpr ((mul_comm _ p).le.trans hRep)
  have hflag := (le_div_iff₀ hp).mpr ((mul_comm _ p).le.trans hFlag)
  have hassembly := (signed_actual_trimmed_impulse_assembly L χ hχ P Bs T pad Cf cf h ha hb he y Z Q hZ μ
    w hw (E*s) (mul_nonneg hE hA.le) C W (W/γ^2) D₁ (D₂*s^2) (Drep*s^2/p) (Dflag*s^2/p)
    hErr hMass hcut hLin hHuber hrep hflag).2
  convert hassembly using 1
  change (D₂/2+2*E^2*W+2*Drep+Dflag+W)*s^2 =
    (D₂*s^2+4*(E*s)^2*W)/2+(2*p)*(Drep*s^2/p)+p*(Dflag*s^2/p)+p^2*(W/γ^2)
  have hP : p=γ*s := rfl
  rw [hP]
  field_simp <;> ring

end ChaosF.S7
