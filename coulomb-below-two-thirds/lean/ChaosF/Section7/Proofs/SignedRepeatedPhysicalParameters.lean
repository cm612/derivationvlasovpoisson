module
public import ChaosF.Section7.Proofs.SignedActualNearDyadics
public import ChaosF.Section7.Proofs.SignedRepeatedExtension
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- The logarithmic dyadic budget and right extension for the physical repeated-source tests. -/
theorem signed_repeated_physical_parameters {N : ℕ} (L : Restart N) (F : Pred) {Λ : ℝ}
    (hL : L.Ok F Λ) (hOuter : L.Outer) (hN : 16 ≤ N)
    (Cf A pad : ℝ) (hCf : 0 ≤ Cf) (hCfN : Cf ≤ N) (hA : 0 < A)
    (hAr : A*scRf N ≤ scTau N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (ha : L.I.a∈paddedWindow F.E.T pad) (hθ : F.θ ≤ F.E.T) :
    let k := (Nat.log 2 N).succ
    let b := signedNearRadius N
    let τ := scTau N
    let ℓ := logScale N
    let R := scRf N
    let δ := A*R/(8*(ℓ^2+Cf*(τ+1)+1))
    let D := 2/Real.log 2+8*(2+2*Cf)
    0 < δ ∧ Icc L.I.a (L.T'+δ)  ⊆  paddedWindow F.E.T pad ∧
    Cf*(L.T'+δ-L.I.a)^2 ≤ 1/4 ∧ 2*(ℓ^2+Cf*(L.T'+δ-L.I.a))*δ ≤ A*R ∧
    A*R/δ ≤ D*ℓ^2 ∧ b/rr L ≤ (2:ℝ)^k ∧ 1/R ≤ (2:ℝ)^k ∧
    (k:ℝ)+1 ≤ D*ℓ := by
  dsimp only
  let x : ℝ := N
  let τ := scTau N
  let R := scRf N
  let ℓ := logScale N
  let k := (Nat.log 2 N).succ
  let δ := A*R/(8*(ℓ^2+Cf*(τ+1)+1))
  let D := 2/Real.log 2+8*(2+2*Cf)
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast (show 1 ≤ N by omega)
  have hx₀ : 0 < x := by linarith
  have hτ : 0 < τ := by unfold τ scTau powScale; positivity
  have hR : 0 < R := by unfold R scRf powScale; positivity
  have hτ₁ : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num [eta])
  have hN₂ : 2 ≤ N := by omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hℓ,_⟩ := coarse_scale_bounds N hN₂
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hℓ₂ : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
  obtain ⟨hδ,hδτ,hRev,hShort,hRat⟩ := signed_repeated_extension (A*R) τ (ℓ^2) Cf
    (by positivity) hτ (sq_nonneg _) hCf hAr hτ₁ hsmall
  have hT : L.T'-L.I.a ≤ τ := hL.suffix_len.trans_eq hOuter.2.2.1
  have hT₀ : 0 ≤ L.T'+δ-L.I.a := by linarith [hL.order,hL.suffix]
  have hTδ : L.T'+δ-L.I.a ≤ τ+δ := by linarith
  have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨hb,_,_⟩ := signed_actual_near_dyadics L hOuter hN Cf hCf hCfN
  have hxk : x ≤ (2:ℝ)^k := by
    change (N:ℝ) ≤ (2:ℝ)^k
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have hklog : (k:ℝ) ≤ ℓ/Real.log 2 := by
    apply (le_div_iff₀ hln).mpr
    have hi : (Nat.log 2 N:ℝ)*Real.log 2 ≤ Real.log x := by
      rw [←Real.log_pow]
      apply Real.log_le_log (by positivity)
      change (2:ℝ)^Nat.log 2 N ≤ (N:ℝ)
      exact_mod_cast Nat.pow_log_le_self 2 (show N≠0 by omega)
    unfold ℓ logScale RepulsiveChaos.logScale
    rw [Real.log_mul (by norm_num) hx₀.ne']
    push_cast [k]
    linarith
  have hlndiv : 1 ≤ ℓ/Real.log 2 := by
    apply (le_div_iff₀ hln).mpr
    have hh : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))).trans_eq (by norm_num)
    linarith
  change 0 < δ ∧ Icc L.I.a (L.T'+δ)  ⊆  paddedWindow F.E.T pad ∧
    Cf*(L.T'+δ-L.I.a)^2 ≤ 1/4 ∧ 2*(ℓ^2+Cf*(L.T'+δ-L.I.a))*δ ≤ A*R ∧
    A*R/δ ≤ D*ℓ^2 ∧ signedNearRadius N/rr L ≤ (2:ℝ)^k ∧ 1/R ≤ (2:ℝ)^k ∧ (k:ℝ)+1 ≤ D*ℓ
  refine ⟨hδ,?_,?_,?_,?_,hb,?_,?_⟩
  · intro u hu
    change -pad < L.I.a ∧ L.I.a < F.E.T+pad at ha
    change -pad < u ∧ u < F.E.T+pad
    exact ⟨ha.1.trans_le hu.1,by linarith [hu.2,hL.stop]⟩
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT₀ hTδ 2) hCf).trans hShort
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (ℓ^2)) (mul_le_mul_of_nonneg_left hTδ hCf)) (by norm_num : 0 ≤ (2:ℝ))) hδ.le).trans hRev
  · rw [hRat]
    have ht : Cf*(τ+1) ≤ 2*Cf := by nlinarith [mul_le_mul_of_nonneg_left hτ₁ hCf]
    have hC : 2*Cf ≤ 2*Cf*ℓ^2 := le_mul_of_one_le_right (by positivity) hℓ₂
    have hD : 8*(2+2*Cf) ≤ D := by unfold D; linarith [show 0 ≤ 2/Real.log 2 by positivity]
    exact (show 8*(ℓ^2+Cf*(τ+1)+1) ≤ (8*(2+2*Cf))*ℓ^2 by nlinarith).trans
      (mul_le_mul_of_nonneg_right hD (sq_nonneg _))
  · refine le_trans ?_ hxk
    have hR' : R=x^(-0.501919:ℝ) := by norm_num [R,scRf,powScale,eta,x]
    rw [hR',one_div,←Real.rpow_neg hx₀.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (show -(-0.501919:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one x)
  · have hD : 2/Real.log 2 ≤ D := by unfold D; linarith
    exact (show (k:ℝ)+1 ≤ (2/Real.log 2)*ℓ by linarith [show (2/Real.log 2)*ℓ=2*(ℓ/Real.log 2) by ring]).trans
      (mul_le_mul_of_nonneg_right hD hℓ₀)

end ChaosF.S7
