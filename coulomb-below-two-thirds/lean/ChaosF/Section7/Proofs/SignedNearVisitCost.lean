module

public import ChaosF.Section7.Proofs.SignedNearOccEnvelope
public import ChaosF.Section7.Proofs.SignedActualVisitOccupation
public import ChaosF.Section7.Proofs.SignedRepeatedLeafCost

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs S6 Classical
open scoped ENNReal

/-- Price an actual suffix visit incident to a repeated impulse source.
The forward extension is only on the suffix's right boundary. -/
theorem signed_near_visit_cost {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ δ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad) (hW : Icc L.I.a (L.T'+δ) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'+δ-L.I.a)^2 ≤ 1/4)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L ≤ b) (k : ℕ) (hk : b/rr L ≤ (2:ℝ)^k)
    (R U : ℝ) (hδ : 0 < δ) (hR : 0 < R) (hU : 0 ≤ U)
    (hUR : 2*(U+Cf*(L.T'+δ-L.I.a))*δ ≤ R)
    (μ : Measure Phase) [SFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (x y : Phase) (hy : ‖y.2‖ ≤ U) (cap : ℝ) :
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
    let V := fun z : Phase => if ‖z.2‖ ≤ U ∧
      (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1‖ ≤ R)
      then (1:ℝ≥0∞) else 0
    (∫⁻ z, ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖)*V z ∂μ) ≤
      ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal ((100*charge N)*(2*R/δ)*C*(2*R)^2) := by
  classical
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  let V := fun z : Phase => if ‖z.2‖ ≤ U ∧
    (∃ t∈Icc L.I.b L.T', ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1‖ ≤ R)
    then (1:ℝ≥0∞) else 0
  let q := 100*charge N
  let r := fun j : ℕ => b/(2:ℝ)^j
  let I := Finset.range (k+1)
  let A := fun j => signedOcc F.E.φ L.I.a L.I.a L.I.b x (r j)
  let D := signedOcc F.E.φ L.I.a L.I.b (L.T'+δ) y (2*R)
  let X := fun j z => ENNReal.ofReal (q/(r j)^2)*A j z
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hb0 : 0 < b := by linarith
  have hr (j) : 0 < r j := by unfold r; positivity
  have hC : 0 ≤ C := by
    unfold C
    have := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
    have := h.env.data.C_pos
    positivity
  have hW₁ := (Icc_subset_Icc le_rfl (show L.I.b≤L.T'+δ by linarith [hL.suffix])).trans hW
  have hW₂ := (Icc_subset_Icc hL.order le_rfl).trans hW
  have hbc : L.I.b ≤ L.T'+δ := by linarith [hL.suffix]
  have hAm (j) := (signed_occ_lintegral h.env.data h.env.flow ha hL.order hW₁ x (r j) (hr j) μ K hK hμ).1
  have hDm := (signed_occ_lintegral h.env.data h.env.flow ha hbc hW₂ y (2*R) (by positivity)
    μ K hK hμ).1
  have hV (z) : V z ≤ ENNReal.ofReal ((2*R/δ)/(2*R))*D z := by
    unfold V
    split_ifs with hhit
    · have hocc := signed_actual_visit_occupation h.env.data h.env.flow ha hL.order hL.suffix
        hδ hR hU hUR hW y z hy hhit.1 hhit.2
      have heq : ((2*R/δ)/(2*R)) = 1/δ := by field_simp [hR.ne',hδ.ne']
      rw [heq]
      refine le_trans ((le_of_eq ?_) : 1 ≤ ENNReal.ofReal (1/δ)*ENNReal.ofReal δ)
        (mul_le_mul_of_nonneg_left hocc bot_le)
      rw [← ENNReal.ofReal_mul (by positivity),one_div_mul_cancel hδ.ne',ENNReal.ofReal_one]
    · exact bot_le
  change (∫⁻ z, ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖)*V z ∂μ) ≤ _
  refine (lintegral_mono (fun z => mul_le_mul'
    (signed_near_occ_envelope L χ hχ P Bs T pad Cf cf h hL ha hW₁ he hh hd b hb k hk x z cap)
    (hV z))).trans ?_
  let Y := fun z => ENNReal.ofReal ((2*R/δ)/(2*R))*D z
  change (∫⁻ z, (∑ j∈I, X j z)*Y z ∂μ) ≤ _
  simp_rw [Finset.sum_mul]
  rw [lintegral_finsetSum I (f := fun j z => X j z*Y z)
    (fun j _ => (measurable_const.mul (hAm j)).mul (measurable_const.mul hDm))]
  refine (Finset.sum_le_sum (fun j _ => show (∫⁻ z, X j z*Y z ∂μ) ≤
      ENNReal.ofReal (q*(2*R/δ)*C*(2*R)^2) from ?_)).trans_eq ?_
  · exact signed_repeated_visit_leaf μ (A j) D (X j) Y q (2*R/δ) C (r j) (2*R)
      hq (by positivity) hC (hr j) (by positivity)
      (signed_adjacent_occupation h.env.data h.env.flow ha hL.order hbc hW hsmall μ K hK hμ
        x y (r j) (2*R) (hr j) (by positivity))
      (fun _ => le_rfl) (fun _ => le_rfl) ((hAm j).mul hDm)
  · simp [I,nsmul_eq_mul,q,C]

end ChaosF.S7
