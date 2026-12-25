module

public import ChaosF.Section7.Proofs.SignedTripleRepeatedCosts
public import ChaosF.Section7.Proofs.SignedSuffixVisitKernel
public import ChaosF.Section7.Proofs.SignedNearVisitCost
public import ChaosF.Section7.Proofs.SignedNearSuffixCost
public import ChaosF.Section7.Proofs.SignedKernelImpulseMeas

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 400000 in
/-- The actual first weighted-impulse row, with either possible
receiver and either other tuple mark as the repeated source.
The label ordering in each term puts its final integrated leaf last. -/
theorem signed_first_repeated_moment {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ δ : ℝ} (hL : L.Ok F Λ)
    (hpad : scTau N ≤ pad/2) (hA : 0 < A) (ha : L.I.a∈paddedWindow F.E.T pad)
    (hW : Icc L.I.a (L.T'+δ) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'+δ-L.I.a)^2 ≤ 1/4)
    (hτsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (hδ : 0 < δ) (hδR : 2*(logScale N^2+Cf*(L.T'+δ-L.I.a))*δ ≤ A*scRf N)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L ≤ b) (k : ℕ) (hk : b/rr L ≤ (2:ℝ)^k)
    (hR : 0 < scRf N) (hR₁ : scRf N ≤ 1) (l : ℕ) (hl : 1/scRf N ≤ (2:ℝ)^l)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (cap : ℝ) (hcap : 0 ≤ cap) :
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let J := fun x y => ENNReal.ofReal (signedSuffixVisitKernel F L A x y)
    let H := fun x y => ENNReal.ofReal (signedSuffixH F L x y)
    let X := fun x y => ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x y‖)
    let j := ENNReal.ofReal (signedEdgeCost N A K Cf cf .visit)
    let h := ENNReal.ofReal (signedEdgeCost N A K Cf cf .suffix)
    let q := charge N
    let τ := scTau N
    let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
    let PV := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
      ((100*q)*(2*(A*scRf N)/δ)*C*(2*(A*scRf N))^2)
    let PH := ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T') *
      (((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)) +
      ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
    let ν := Measure.pi fun _ : Fin 3 => μ
    (∫⁻ Z, H (Z 0) (Z 1)*(J (Z 0) (Z 2)*X (Z 0) (Z 2)) ∂ν) ≤ PV*h ∧
    (∫⁻ Z, J (Z 0) (Z 1)*(H (Z 0) (Z 2)*X (Z 0) (Z 2)) ∂ν) ≤ PH*j ∧
    (∫⁻ Z, H (Z 0) (Z 1)*(J (Z 0) (Z 2)*X (Z 1) (Z 2)) ∂ν) ≤ PV*h ∧
    (∫⁻ Z, (H (Z 1) (Z 0)*X (Z 0) (Z 1))*J (Z 1) (Z 2) ∂ν) ≤ j*PH := by
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let J := fun x y => ENNReal.ofReal (signedSuffixVisitKernel F L A x y)
  let H := fun x y => ENNReal.ofReal (signedSuffixH F L x y)
  let X := fun x y => ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x y‖)
  have hw := signed_suffix_subset hL
  have hW' : Icc L.I.a L.T' ⊆ paddedWindow F.E.T pad :=
    (Icc_subset_Icc le_rfl (by linarith : L.T'≤L.T'+δ)).trans hW
  have hWb := (Icc_subset_Icc le_rfl hL.suffix).trans hW'
  have hWc := (Icc_subset_Icc hL.order le_rfl).trans hW'
  have hBm : Measurable B := (xt_out_meas hχ h.env.cut he (rr L)).sub (xt_out_meas hχ h.env.cut he b)
  have hXm : Measurable (Function.uncurry X) := ENNReal.measurable_ofReal.comp
    (measurable_const.min (signed_kernel_impulse_meas (F:=F) L h.env.flow ha hWb hL.order B hBm).norm)
  have hJm : Measurable (Function.uncurry J) :=
    ENNReal.measurable_ofReal.comp (signed_suffix_visit_kernel_meas L A pad h.env.flow ha hL.suffix hWc)
  have hHm : Measurable (Function.uncurry H) :=
    ENNReal.measurable_ofReal.comp (signed_suffixH_meas L P Bs T pad Cf cf h hpad hw)
  have hHsym (x y) : H x y=H y x := congrArg ENNReal.ofReal (signed_suffixH_symm F L x y)
  have hJmean (x) : (∫⁻ z, J x z ∂μ) ≤ ENNReal.ofReal (signedEdgeCost N A K Cf cf .visit) :=
    (lintegral_mono (fun z => ENNReal.ofReal_le_ofReal
      (signed_suffix_visit_kernel_le L P Bs T pad Cf cf A h hpad hw hA.le x z))).trans
      (signed_edge_kernel_mean L P Bs T pad Cf cf A h hpad hw hτsmall hscale hA.le μ K hK hμ .visit x)
  have hHmean (x) := signed_edge_kernel_mean L P Bs T pad Cf cf A h hpad hw hτsmall hscale hA.le
    μ K hK hμ .suffix x
  refine signed_triple_repeated_costs μ J H X hJm hHm hXm hHsym _ _ _ _ hJmean hHmean ?_ ?_
  · intro x y
    by_cases hx : ‖x.2‖ ≤ logScale N^2
    · have hrep := signed_near_visit_cost L χ hχ P Bs T pad Cf cf h hL ha hW hsmall he hh hd
        b hb k hk (A*scRf N) (logScale N^2) hδ (by positivity) (sq_nonneg _) hδR μ K hK hμ y x hx cap
      have hEq (z) : J x z =
          (if ‖z.2‖ ≤ logScale N^2 ∧
            (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a x).1‖ ≤ A*scRf N)
          then (1:ℝ≥0∞) else 0) := by
        unfold J signedSuffixVisitKernel
        simp only [hx,true_and,norm_sub_rev ((F.E.φ _ L.I.a x).1) ((F.E.φ _ L.I.a z).1)]
        split_ifs <;> simp
      refine (le_of_eq (lintegral_congr (fun z => ?_))).trans hrep
      rw [mul_comm (J x z),hEq]
    · have heq (z) : J x z = 0 := by
        unfold J signedSuffixVisitKernel
        have hn : ¬ (‖x.2‖ ≤ logScale N^2 ∧ ‖z.2‖ ≤ logScale N^2 ∧
            (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a x).1-(F.E.φ t L.I.a z).1‖ ≤ A*scRf N)) :=
          fun h' => hx h'.1
        rw [if_neg hn,ENNReal.ofReal_zero]
      simp only [heq,zero_mul,lintegral_zero]
      exact bot_le
  · intro x y
    have hCf := h.env.data.C_pos.le
    have hsmall' : Cf*(L.T'-L.I.a)^2 ≤ 1/4 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (sub_nonneg.mpr (hL.order.trans hL.suffix)) (show L.T'-L.I.a≤L.T'+δ-L.I.a by linarith) 2)
        hCf).trans hsmall
    have hrep := signed_near_suffix_cost L χ hχ P Bs T pad Cf cf h hL ha hW' hsmall' he hh hd
      b hb k hk hR hR₁ l hl μ K hK hμ y x cap hcap
    exact (le_of_eq (lintegral_congr fun z => mul_comm (H x z) (X y z))).trans hrep

end ChaosF.S7
