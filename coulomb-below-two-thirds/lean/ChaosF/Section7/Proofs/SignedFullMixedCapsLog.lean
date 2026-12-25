module
public import ChaosF.Section7.Proofs.SignedNearFullCost
public import ChaosF.Section6.Proofs.CoarseScales

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ENNReal

set_option maxHeartbeats 800000 in
/-- The full-edge mixed moment pays one extra overlap term, with the
actual step length. This formula is before the physical scaling. -/
theorem signed_full_mixed_caps_log (K Cf cf Dg : ℝ)
    (hK : 0 ≤ K) (hCf : 0 ≤ Cf) (hDg : 0 ≤ Dg) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ → ℝ) (T pad : ℝ)
      (h : F.Setup L.I.a P Bs T pad Cf cf N) (hOuter : L.Outer)
      {Λ : ℝ} (hL : L.Ok F Λ) (b p : ℝ) (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hp : 0 ≤ p) (k l : ℕ)
      (hk : (k:ℝ)+1 ≤ Dg*logScale N) (hl : (l:ℝ)+1 ≤ Dg*logScale N),
      let q := charge N
      let τ := scTau N
      let C := 4*K*(coarseMassK Cf cf+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
      let M := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*coarseMassK Cf cf*b)*volume (Icc L.I.a L.I.b)
      let D := ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
      ENNReal.ofReal (q*τ)*volume (Icc F.α L.I.a)*M + D +
        ENNReal.ofReal p*(ENNReal.ofReal (q*τ)*volume (Icc L.I.a L.I.b) *
          (1+((l+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (8*K*coarseMassK Cf cf))) +
        (ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T')*M + D) ≤
        ENNReal.ofReal ((C₀*logScale N^3)*(q^2*τ+p*q*τ*L.I.h)) := by
  let M₀ := coarseMassK Cf cf
  let C := 4*K*(M₀+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  let c₁ := 100*Dg*K*M₀
  let c₂ := 800*Dg^2*C
  let c₃ := 1+8*Dg*K*M₀
  let C₀ := 2*c₁+2*c₂+c₃
  have hM₀ := coarseMassK_nonneg Cf cf hCf
  have hC : 0≤C := by unfold C; positivity
  have hc₁ : 0≤c₁ := by unfold c₁; positivity
  have hc₂ : 0≤c₂ := by unfold c₂; positivity
  have hc₃ : 0<c₃ := by unfold c₃; positivity
  refine ⟨C₀,by unfold C₀; positivity,?_⟩
  intro F N L P Bs T pad h hOuter Λ hL b p hb hb₁ hp k l hk hl
  dsimp only
  let ℓ := logScale N
  let q := charge N
  let τ := scTau N
  let h₁ := L.I.a-F.α
  let h₂ := L.I.b-L.I.a
  let h₃ := L.T'-L.I.b
  let V (x y : ℝ) := volume (Icc x y)
  let M := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*M₀*b)*V L.I.a L.I.b
  let D := ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
  let C' := ENNReal.ofReal (8*K*M₀)
  let A := ENNReal.ofReal (q*τ)*V F.α L.I.a*M
  let B := ENNReal.ofReal p*(ENNReal.ofReal (q*τ)*V L.I.a L.I.b*(1+((l+1:ℕ):ℝ≥0∞)*C'))
  let E := ENNReal.ofReal (q*τ)*V L.I.b L.T'*M
  have hℓ : 1 ≤ ℓ := (coarse_scale_bounds N h.two).2.2.2.2.2.2.2.2.2.2.2.1
  have hℓ₀ : 0≤ℓ := by linarith
  have hℓ₂ : ℓ^2≤ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
  have hℓ₃ : ℓ≤ℓ^3 := by simpa only [pow_one] using (pow_le_pow_right₀ hℓ (show 1≤(3:ℕ) by decide))
  have hq : 0≤q := by unfold q charge; positivity
  have hτ : 0≤τ := by unfold τ scTau powScale; positivity
  have hτ₁ : τ≤1 := (coarse_scale_bounds N h.two).2.2.2.1
  have h₁₀ : 0≤h₁ := sub_nonneg.mpr hL.start
  have h₂₀ : 0≤h₂ := sub_nonneg.mpr hL.order
  have h₃₀ : 0≤h₃ := sub_nonneg.mpr hL.suffix
  have h₁₁ : h₁≤1 := by unfold h₁; linarith [h.mem.2,h.ok.length]
  have h₂₁ : h₂≤1 := by unfold h₂; linarith [h.mem.1,hL.suffix,hL.stop,h.ok.length]
  have h₃₁ : h₃≤1 := by unfold h₃; linarith [hL.start,hL.order,hL.stop,h.ok.length]
  have hV₁ : (V F.α L.I.a).toReal=h₁ := by unfold V; rw [Real.volume_Icc,ENNReal.toReal_ofReal h₁₀]
  have hV₂ : (V L.I.a L.I.b).toReal=h₂ := by unfold V; rw [Real.volume_Icc,ENNReal.toReal_ofReal h₂₀]
  have hV₃ : (V L.I.b L.T').toReal=h₃ := by unfold V; rw [Real.volume_Icc,ENNReal.toReal_ofReal h₃₀]
  have hfin (x y : ℝ) : V x y ≠ ∞ := by unfold V; finiteness
  have hMfin : M≠∞ := by
    unfold M
    exact ENNReal.mul_ne_top (by finiteness) (hfin _ _)
  have hDfin : D≠∞ := by unfold D; finiteness
  have hAfin : A≠∞ := by unfold A; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (hfin _ _)) hMfin
  have hBfin : B≠∞ := by unfold B C'; finiteness
  have hEfin : E≠∞ := by unfold E; exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness) (hfin _ _)) hMfin
  have hcast (n : ℕ) : ((n:ℝ≥0∞)+1).toReal=(n:ℝ)+1 := by
    rw [ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_natCast,ENNReal.toReal_one]
  have hMr : M.toReal=((k:ℝ)+1)*(100*q*K*M₀*b)*h₂ := by
    simp only [M,ENNReal.toReal_mul,Nat.cast_add,Nat.cast_one,hcast,hV₂]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hDr : D.toReal=((k:ℝ)+1)*((l:ℝ)+1)*(800*q^2*τ*C) := by
    simp only [D,ENNReal.toReal_mul,Nat.cast_add,Nat.cast_one,hcast]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  have hMr' : M.toReal≤c₁*ℓ^3*q := by
    rw [hMr]
    calc
      _ ≤ (Dg*ℓ)*(100*q*K*M₀*1)*1 := by gcongr
      _ = c₁*ℓ*q := by unfold c₁; ring
      _ ≤ _ := by gcongr
  have hDr' : D.toReal≤c₂*ℓ^3*(q^2*τ) := by
    rw [hDr]
    calc
      _ ≤ (Dg*ℓ)*(Dg*ℓ)*(800*q^2*τ*C) := by gcongr
      _ = c₂*ℓ^2*(q^2*τ) := by unfold c₂; ring
      _ ≤ _ := by gcongr
  have hAr : A.toReal≤c₁*ℓ^3*(q^2*τ) := by
    simp only [A,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hq hτ),hV₁]
    calc
      _ ≤ (q*τ)*1*(c₁*ℓ^3*q) := by gcongr
      _ = _ := by ring
  have hEr : E.toReal≤c₁*ℓ^3*(q^2*τ) := by
    simp only [E,ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hq hτ),hV₃]
    calc
      _ ≤ (q*τ)*1*(c₁*ℓ^3*q) := by gcongr
      _ = _ := by ring
  have hBr : B.toReal≤c₃*ℓ^3*(p*q*τ*L.I.h) := by
    unfold B C'
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (mul_nonneg hq hτ),hV₂]
    rw [ENNReal.toReal_add (by norm_num) (by finiteness),ENNReal.toReal_one]
    simp only [ENNReal.toReal_mul,Nat.cast_add,Nat.cast_one,hcast]
    rw [ENNReal.toReal_ofReal (by positivity : 0≤8*K*M₀)]
    have h₂h : h₂≤L.I.h := hL.len
    have h₀h : 0 ≤ L.I.h := h₂₀.trans h₂h
    have hL3 : 1 ≤ ℓ^3 := one_le_pow₀ hℓ
    have hl3 := hl.trans (mul_le_mul_of_nonneg_left hℓ₃ hDg)
    calc
      _ ≤ p*((q*τ)*L.I.h*(ℓ^3+(Dg*ℓ^3)*(8*K*M₀))) := by gcongr <;> positivity
      _ = _ := by unfold c₃; ring
  change A+D+B+(E+D)≤ENNReal.ofReal ((C₀*ℓ^3)*(q^2*τ+p*q*τ*L.I.h))
  have hf : A+D+B+(E+D)≠∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hAfin,hDfin⟩,hBfin⟩,ENNReal.add_ne_top.mpr ⟨hEfin,hDfin⟩⟩
  rw [←ENNReal.ofReal_toReal hf]
  apply ENNReal.ofReal_le_ofReal
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) hBfin,ENNReal.toReal_add hAfin hDfin,ENNReal.toReal_add hEfin hDfin]
  have hhh : 0≤L.I.h := h₂₀.trans hL.len
  have hpos : 0≤p*q*τ*L.I.h := by positivity
  have hBig₁ : (2*c₁+2*c₂)*ℓ^3*(q^2*τ) ≤ C₀*ℓ^3*(q^2*τ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold C₀; linarith : 2*c₁+2*c₂≤C₀) (by positivity)) (by positivity)
  have hBig₂ : c₃*ℓ^3*(p*q*τ*L.I.h) ≤ C₀*ℓ^3*(p*q*τ*L.I.h) := by unfold C₀; gcongr; linarith
  linarith

end ChaosF.S7
