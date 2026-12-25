module
public import ChaosF.Section7.Proofs.SignedActualPlacementImpulseGlue
public import ChaosF.Section7.Proofs.SignedPlacementCutLoss

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- Assemble the two full-placement impulse objectives. The colour
event bounds the retained linear, Huber, and flag costs; the repeated
cost can be estimated on uncut placements. The final term charges
exactly the removed receiver mass at the projection cap. -/
theorem signed_actual_trimmed_impulse_assembly {F : Pred} {N m : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (he : 0 < F.E.ε N) (y : ℝ) (Z : Config N)
    (Q : Set Phase) (hZ : ∀ i, Z i∈Q) (μ : Measure Phase)
    (w : (Fin (m+1) → Fin N) → ℝ) (hw : ∀ t, 0 ≤ w t)
    (e : ℝ) (he₀ : 0 ≤ e) (C : Set Phase) (W D L₁ L₂ Rep Flag : ℝ) :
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
    let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
    let T := fun t : Fin (m+1) → Fin N => Finset.univ.image t
    let w' := fun t => if Z (t 0)∈C then 0 else w t
    let Y := fun t => ∑ j∈Finset.univ \ T t, (rproj (T0 L) (X (t 0) j)-clippedMean (t 0))
    let R := fun t => ∑ j∈(T t).erase (t 0), min (T0 L) ‖X (t 0) j‖
    let G := fun t => ∑ j∈Finset.univ \ T t, if T0 L < ‖X (t 0) j‖ then T0 L else 0
    (∑ t∈I, w t) ≤ W →
    (∑ t∈I, if Z (t 0)∈C then w t else 0) ≤ D →
    (∑ t∈I, w' t*‖Y t‖) ≤ L₁ →
    (∑ t∈I, w' t*signedHuber (T0 L) ‖(2:ℝ) • Y t‖) ≤ L₂ →
    (∑ t∈I, w t*R t) ≤ Rep →
    (∑ t∈I, w' t*G t) ≤ Flag →
    (∑ t∈I, w t*‖Jhat F L χ Z (t 0)‖) ≤ L₁+e*W+Rep+Flag+T0 L*D ∧
    (∑ t∈I, w t*‖Jhat F L χ Z (t 0)‖^2) ≤
      (L₂+4*e^2*W)/2+(2*T0 L)*Rep+T0 L*Flag+(T0 L)^2*D := by
  classical
  dsimp only
  intro hErr hW hD hL₁ hL₂ hRep hFlag
  let I := Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t)
  let w' := fun t => if Z (t 0)∈C then 0 else w t
  have hw' t : 0≤w' t ∧ w' t≤w t := by unfold w'; split_ifs <;> simp [hw]
  have hW' : (∑ t∈I, w' t)≤W :=
    (Finset.sum_le_sum (fun t _ => (hw' t).2)).trans hW
  have hp : 0≤T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hR (t : Fin (m+1) → Fin N) : 0≤∑ j∈(Finset.univ.image t).erase (t 0),
      min (T0 L) ‖Q.indicator (signedKernelImpulse F L
        (fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) y x) (Z (t 0))) (Z j)‖ :=
    Finset.sum_nonneg fun _ _ => le_min hp (norm_nonneg _)
  have hRep' := (Finset.sum_le_sum (fun t (_ : t∈I) =>
    mul_le_mul_of_nonneg_right (hw' t).2 (hR t))).trans hRep
  obtain ⟨hl,hs⟩ := signed_actual_placement_impulse_glue L χ hχ P Bs T pad Cf cf h ha hb he y Z Q hZ
    μ w' (fun t => (hw' t).1) e he₀ hErr
  have hCut := signed_placement_cut_loss (F:=F) L χ Z C w hw D hD
  refine ⟨?_,?_⟩
  · have hC₁ := hCut 1
    simp only [pow_one] at hC₁
    refine hC₁.trans (add_le_add (hl.trans ?_) le_rfl)
    exact add_le_add (add_le_add (add_le_add hL₁ (mul_le_mul_of_nonneg_left hW' he₀)) hRep') hFlag
  · refine (hCut 2).trans (add_le_add (hs.trans ?_) le_rfl)
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right
      (add_le_add hL₂ (mul_le_mul_of_nonneg_left hW' (by positivity))) (by norm_num))
      (mul_le_mul_of_nonneg_left hRep' (by positivity))) (mul_le_mul_of_nonneg_left hFlag hp)

end ChaosF.S7
