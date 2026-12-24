module

public import ChaosF.Section7.Proofs.SignedRepeatedSuffixCost
public import ChaosF.Section7.Proofs.SignedSuffixShellEnvelope
public import ChaosF.Section7.Proofs.SignedCubeShellEnvelope
public import ChaosF.Section7.Proofs.SignedNearOccEnvelope

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ChaosF.Proofs S6
open scoped ENNReal

/-- The repeated-source price on the suffix, before capping its
inverse-cube weight. This also applies to the suffix piece of the full edge. -/
theorem signed_near_suffix_raw_cost {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad) (hW : Icc L.I.a L.T' ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'-L.I.a)^2 ≤ 1/4)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L ≤ b) (k : ℕ) (hk : b/rr L ≤ (2:ℝ)^k)
    (hR : 0 < scRf N) (hR₁ : scRf N ≤ 1) (l : ℕ) (hl : 1/scRf N ≤ (2:ℝ)^l)
    (μ : Measure Phase) [SFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (x y : Phase) (cap : ℝ) (hcap : 0 ≤ cap) :
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let q := charge N
    let τ := scTau N
    let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
    (∫⁻ z, ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖)*
      ENNReal.ofReal (q*τ*∫ t in Icc L.I.b L.T',
        ((scRf N+‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1‖)^3)⁻¹) ∂μ) ≤
      ENNReal.ofReal (q*τ) * volume (Icc L.I.b L.T') *
        ((k+1:ℕ) * ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)) +
      ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C) := by
  classical
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let q := charge N
  let τ := scTau N
  let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  let r := fun j : ℕ => b/(2:ℝ)^j
  let R := fun j : ℕ => 1/(2:ℝ)^j
  let I := Finset.range (k+1)
  let J := Finset.range (l+1)
  let A := fun j => signedOcc F.E.φ L.I.a L.I.a L.I.b x (r j)
  let D := fun j => signedOcc F.E.φ L.I.a L.I.b L.T' y (R j)
  let X := fun j z => ENNReal.ofReal (100*q/(r j)^2)*A j z
  let Y := fun j z => ENNReal.ofReal (8*(q*τ)/(R j)^3)*D j z
  let t₀ := ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T')
  have hb0 : 0 < b := by linarith
  have hr (j : ℕ) : 0 < r j := by unfold r; positivity
  have hRs (j : ℕ) : 0 < R j := by unfold R; positivity
  have hrr (j : ℕ) : r j ≤ b := div_le_self hb0.le (one_le_pow₀ (by norm_num))
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hτ : 0 ≤ τ := by unfold τ scTau powScale; positivity
  have h1 := (Icc_subset_Icc le_rfl hL.suffix).trans hW
  have h2 := (Icc_subset_Icc hL.order le_rfl).trans hW
  have hA (j) := signed_occ_lintegral h.env.data h.env.flow ha hL.order h1 x (r j) (hr j) μ K hK hμ
  have hD (j) := signed_occ_lintegral h.env.data h.env.flow ha hL.suffix h2 y (R j) (hRs j) μ K hK hμ
  have hX (z) : ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖) ≤ ∑ j∈I, X j z :=
    signed_near_occ_envelope L χ hχ P Bs T pad Cf cf h hL ha h1 he hh hd b hb k hk x z cap
  have hY (z) : ENNReal.ofReal (q*τ*∫ t in Icc L.I.b L.T',
      ((scRf N+‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1‖)^3)⁻¹) ≤ t₀ + ∑ j∈J, Y j z := by
    refine (signed_cube_shell_envelope h.env.flow ha hL.suffix h2 (scRf N) (q*τ)
      (by positivity) hR hR₁ l hl z y).trans_eq ?_
    rw [mul_add,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    change ENNReal.ofReal (q*τ)*(ENNReal.ofReal (8/(R j)^3)*D j z) = Y j z
    rw [←mul_assoc,←ENNReal.ofReal_mul (by positivity)]
    unfold Y
    congr 2
    ring
  refine (lintegral_mono (fun z => mul_le_mul' (hX z) (hY z))).trans ?_
  simp_rw [mul_add]
  have hXm : Measurable (fun z => ∑ j∈I, X j z) :=
    Finset.measurable_sum _ (fun j _ => measurable_const.mul (hA j).1)
  have htMeas : Measurable (fun z => (∑ j∈I, X j z)*t₀) := hXm.mul measurable_const
  rw [lintegral_add_left htMeas]
  have htail : (∫⁻ z, (∑ j∈I, X j z)*t₀ ∂μ) ≤
      t₀ * ((k+1:ℕ) * ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)) := by
    simp_rw [mul_comm _ t₀]
    rw [lintegral_const_mul _ hXm,lintegral_finsetSum I (f:=X) (fun j _ => measurable_const.mul (hA j).1)]
    apply mul_le_mul_of_nonneg_left _ bot_le
    refine (Finset.sum_le_sum (fun j _ => show (∫⁻ z, X j z ∂μ) ≤
        ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b) from ?_)).trans_eq ?_
    · unfold X
      rw [lintegral_const_mul _ (hA j).1]
      refine (mul_le_mul_of_nonneg_left (hA j).2 bot_le).trans ?_
      rw [←mul_assoc,← ENNReal.ofReal_mul (by positivity)]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply ENNReal.ofReal_le_ofReal
      have hC : 0 ≤ coarseMassK Cf cf := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
      have heq : (100*q/(r j)^2)*(K*coarseMassK Cf cf*(r j)^3) = 100*q*K*coarseMassK Cf cf*r j := by
        field_simp [(hr j).ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hrr j) (by positivity)
    · simp [I,nsmul_eq_mul,mul_assoc]
  refine add_le_add htail ?_
  simpa only [I,J,Finset.card_range,X,Y,A,D,C,q,τ,mul_add] using
    signed_repeated_suffix_cost h.env.data h.env.flow ha hL.order hL.suffix hW hsmall
      μ K (100*q) (8*(q*τ)) hK (by positivity) (by positivity) hμ x y I J r R
      (fun j _ => hr j) (fun j _ => hRs j)


/-- The actual near impulse times a suffix edge against a repeated mark.
The two prescribed centres need not be the same. The first term is the
unit-distance tail of the suffix kernel; the second is the mixed-shell
pair bound. -/
theorem signed_near_suffix_cost {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (ha : L.I.a ∈ paddedWindow F.E.T pad) (hW : Icc L.I.a L.T' ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'-L.I.a)^2 ≤ 1/4)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L ≤ b) (k : ℕ) (hk : b/rr L ≤ (2:ℝ)^k)
    (hR : 0 < scRf N) (hR₁ : scRf N ≤ 1) (l : ℕ) (hl : 1/scRf N ≤ (2:ℝ)^l)
    (μ : Measure Phase) [SFinite μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (x y : Phase) (cap : ℝ) (hcap : 0 ≤ cap) :
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let q := charge N
    let τ := scTau N
    let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
    (∫⁻ z, ENNReal.ofReal (min cap ‖signedKernelImpulse F L B x z‖)*
      ENNReal.ofReal (signedSuffixH F L y z) ∂μ) ≤
      ENNReal.ofReal (q*τ) * volume (Icc L.I.b L.T') *
        ((k+1:ℕ) * ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)) +
      ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C) := by
  let q := charge N
  let τ := scTau N
  refine (lintegral_mono (fun z => mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (show signedSuffixH F L y z ≤ q*τ*∫ t in Icc L.I.b L.T',
      ((scRf N+‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a y).1‖)^3)⁻¹ from
      (min_le_right _ _).trans_eq (by
        simp_rw [norm_sub_rev ((F.E.φ _ L.I.a y).1) ((F.E.φ _ L.I.a z).1)]
        rfl))) bot_le)).trans ?_
  exact signed_near_suffix_raw_cost L χ hχ P Bs T pad Cf cf h hL ha hW hsmall he hh hd b hb k hk
    hR hR₁ l hl μ K hK hμ x y cap hcap

end ChaosF.S7
