module
public import ChaosF.Section7.Proofs.SignedCoarseComponentBias

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- Coordinatewise mean of the two impulse components. -/
noncomputable def signedImpulseMean (μ : Measure Phase) (A : Phase → Phase) : Phase :=
  (∫ y, (A y).1 ∂μ, ∫ y, (A y).2 ∂μ)

/-- The exact coarse impulse is the sum of centred near and far
impulses plus one deterministic coarse-law centering correction. -/
theorem signed_centred_impulse {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (hh : 0 < L.I.h)
    (ha : L.I.a∈paddedWindow F.E.T pad) (hb : L.I.b∈paddedWindow F.E.T pad)
    (χ : ℝ → ℝ) (hχ : RepulsiveChaos.RadialCutoff χ)
    (he : 0 < F.E.ε N) (hd : 0 < rr L) (he' : F.E.ε N ≤ rr L/16)
    (δ : ℝ) (hδ : 0 ≤ δ) (hprob : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w, 0 ≤ F.hatDens N L.I.a w)
    (hr : ∀ w, |F.hatDens N L.I.a w-F.E.f L.I.a w| ≤ δ*F.E.f L.I.a w)
    (y : ℝ) (Z : Config N) (i : Fin N)
    (hInt₁ : Integrable (fun w => (signedKernelImpulse F L (fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) y x) (Z i) w).1) (F.hatLaw N L.I.a) ∧
      Integrable (fun w => (signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) y) (Z i) w).1) (F.hatLaw N L.I.a))
    (hInt₂ : Integrable (fun w => (signedKernelImpulse F L (fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) y x) (Z i) w).2) (F.hatLaw N L.I.a) ∧
      Integrable (fun w => (signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) y) (Z i) w).2) (F.hatLaw N L.I.a)) :
    let μ := F.hatLaw N L.I.a
    let X := signedKernelImpulse F L
      (fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) y x) (Z i)
    let Y := signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) y) (Z i)
    let A := signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) (rr L)) (Z i)
    let C := δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rr L+charge N)
    let err := ((N:ℝ)-1) • signedImpulseMean μ A-signedFieldImpulse F L (Z i)
    jimp F L χ L.I.a Z i =
      (∑ j∈Finset.univ.erase i, (X (Z j)-signedImpulseMean μ X)) +
      (∑ j∈Finset.univ.erase i, (Y (Z j)-signedImpulseMean μ Y)) + err ∧
      ‖err‖ ≤ C*L.I.h := by
  classical
  let μ := F.hatLaw N L.I.a
  let X := signedKernelImpulse F L
      (fun x => outForce χ F.E.ζ (F.E.ε N) (rr L) x-outForce χ F.E.ζ (F.E.ε N) y x) (Z i)
  let Y := signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) y) (Z i)
  let A := signedKernelImpulse F L (outForce χ F.E.ζ (F.E.ε N) (rr L)) (Z i)
  let C := δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1) +
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rr L+charge N)
  let B := signedFieldImpulse F L (Z i)
  let S := Finset.univ.erase i
  have hW := ib_uIcc_sub ha hb
  have hφ (w : Phase) : ContinuousOn (fun t => (F.E.φ t L.I.a w).1) (uIcc L.I.a L.I.b) :=
    (show ContinuousOn (fun t => F.E.φ t L.I.a w) (uIcc L.I.a L.I.b) from fun u hu =>
      (h.env.flow.deriv L.I.a ha u (hW hu) w).continuousAt.continuousWithinAt).fst
  have hCore := pi_core_continuous h.env.cut he
  have hOut (d : ℝ) : Continuous (outForce χ F.E.ζ (F.E.ε N) d) := by
    unfold outForce RepulsiveChaos.radialForce
    exact hCore.sub ((hχ.smooth.continuous.comp (continuous_norm.div_const _)).smul hCore)
  have hInt (w : Phase) (d : ℝ) :
      let U := fun t => charge N • outForce χ F.E.ζ (F.E.ε N) d
        ((F.E.φ t L.I.a (Z i)).1-(F.E.φ t L.I.a w).1)
      IntervalIntegrable U volume L.I.a L.I.b ∧
        IntervalIntegrable (fun t => ((L.I.b-t)/L.I.h) • U t) volume L.I.a L.I.b := by
    have hU := (continuous_const_smul (charge N)).comp_continuousOn
      ((hOut d).comp_continuousOn ((hφ (Z i)).sub (hφ w)))
    have hv : Continuous (fun t : ℝ => (L.I.b-t)/L.I.h) :=
      (continuous_const.sub continuous_id).div_const _
    exact ⟨hU.intervalIntegrable,(hv.continuousOn.smul hU).intervalIntegrable⟩
  have hA (w) : A w = X w+Y w := by
    have heq := signed_kernel_impulse_diff (F:=F) L (outForce χ F.E.ζ (F.E.ε N) (rr L))
      (outForce χ F.E.ζ (F.E.ε N) y) (Z i) w (hInt w _) (hInt w _)
    change X w=A w-Y w at heq
    rw [heq,sub_add_cancel]
  have hmean : signedImpulseMean μ A = signedImpulseMean μ X+signedImpulseMean μ Y := by
    apply Prod.ext
    · simp only [signedImpulseMean,Prod.fst_add,hA]
      exact integral_add (show Integrable (fun w => (X w).1) μ from hInt₁.1)
        (show Integrable (fun w => (Y w).1) μ from hInt₁.2)
    · simp only [signedImpulseMean,Prod.snd_add,hA]
      exact integral_add (show Integrable (fun w => (X w).2) μ from hInt₂.1)
        (show Integrable (fun w => (Y w).2) μ from hInt₂.2)
  have hcard : (S.card:ℝ)=(N:ℝ)-1 := by
    have hN : 1 ≤ N := by have := h.two; omega
    unfold S
    rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin,Nat.cast_sub hN,
      Nat.cast_one]
  change jimp F L χ L.I.a Z i =
    (∑ j∈S, (X (Z j)-signedImpulseMean μ X)) +
    (∑ j∈S, (Y (Z j)-signedImpulseMean μ Y)) +
       (((N:ℝ)-1) • signedImpulseMean μ A-B) ∧
    ‖((N:ℝ)-1) • signedImpulseMean μ A-B‖ ≤ C*L.I.h
  constructor
  · rw [signed_actual_impulse_split L χ hχ P Bs T pad Cf cf h ha hb he y Z i]
    simp only [Finset.sum_sub_distrib,Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,hcard,hmean,smul_add]
    change (∑ j∈S,X (Z j))+(∑ j∈S,Y (Z j))-B = _
    abel
  · have hN : 0 < (N:ℝ)-1 := by
      have h₂ : (2:ℝ) ≤ N := by exact_mod_cast h.two
      linarith
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hq' : ((N:ℝ)-1)*charge N ≤ 1 := by
      unfold charge
      have hpos : 0 < (N:ℝ) := by linarith
      rw [←div_eq_mul_inv]
      exact (div_le_one hpos).mpr (by linarith)
    have hC : 0 ≤ C*L.I.h := by
      unfold C
      have := RepulsiveChaos.rhoBound_nonneg (cd:=cf) h.env.data.C_pos.le
      have := h.env.data.C_pos
      have : 0 ≤ RepulsiveChaos.ballVol := measureReal_nonneg
      positivity
    let e := signedImpulseMean μ A-((N:ℝ)-1)⁻¹ • B
    have heq : ((N:ℝ)-1) • signedImpulseMean μ A-B = ((N:ℝ)-1) • e := by
      unfold e
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hN.ne',one_smul]
    have hc := signed_coarse_component_bias L P Bs T pad Cf cf h hL hh ha hb χ hχ he hd he'
       (Z i) δ hδ hprob hm hn hr
    have hbound : ‖e‖ ≤ charge N*C*L.I.h := by
      rw [norm_prod_le_iff]
      exact hc
    rw [heq,norm_smul,Real.norm_of_nonneg hN.le]
    refine (mul_le_mul_of_nonneg_left hbound hN.le).trans ?_
    calc
      _ = (((N:ℝ)-1)*charge N)*(C*L.I.h) := by ring
      _ ≤ _ := mul_le_of_le_one_left hC hq'

end ChaosF.S7
