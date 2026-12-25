module

public import ChaosF.Section7.Proofs.SignedIncrRestoreProbeRows

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

/-- For a potentially translated row, the two endpoints only have to belong
to the coarse survivor on `Zh`. No signed matching budget is involved. -/
theorem hat_tests_translated_row_guard {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {ΛL : ℝ} (hL : L.Ok F ΛL)
    (Zh : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S)
    (M : Fin n → Fin N × Fin N) (e : Fin n)
    (hi : (M e).1 ∈ S) (hj : (M e).2 ∈ S) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (hm : 0 < F.mult L.I.a (shift Zh ξ) (M e).1 (M e).2)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (hbudget : (250000/gz 2 N)*Λ ≤ 1)
    (hbudget' : (4320*max 0 (Bs 1))*((250000/gz 2 N)*Λ) ≤ 1/4)
    (hshift : 2*(216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*(scTau N*T0 L) ≤ scRf N/2) :
    let s := L.I.a
    let i := (M e).1
    let j := (M e).2
    let I := Icc F.α F.θ
    let J := Icc L.I.b L.T'
    (∑ k ∈ (Finset.univ.erase i).erase j,F.Bw s Zh I i k) ≤ 1 ∧
    (∑ k ∈ (Finset.univ.erase j).erase i,F.Bw s Zh I j k) ≤ 1 ∧
    (4320*max 0 (Bs 1))*(∑ k ∈ (Finset.univ.erase i).erase j,
      (F.Bw s Zh J i k+F.Bw s Zh J j k)) ≤ 1/4 ∧
    (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*dpair F L χ Zh M e ≤ scRf N/2 := by
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let Y := shift Zh ξ
  let J := Icc L.I.b L.T'
  let A₀ := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
  have hm' : 0 < F.mult s Y j i := by rwa [cap_mult_symm]
  have h₁ := signed_incr_coarse_row_sum s Zh ξ P Bs T pad Cf cf A Λ h hP S hS i j hi
    hexp hξ hR hτ hf hy hu hm
  have h₂ := signed_incr_coarse_row_sum s Zh ξ P Bs T pad Cf cf A Λ h hP S hS j i hj
    hexp hξ hR hτ hf hy hu hm'
  have hb : (125000/gz 2 N)*Λ ≤ 1 := by
    linarith only [hbudget, show (250000/gz 2 N)*Λ = 2*((125000/gz 2 N)*Λ) by ring]
  have hJ := signed_restore_probe_row_sum L Zh ξ P Bs T pad Cf cf A Λ h hP hL
    S hS i j hi hj hexp hξ hR hτ hf hy hu hm
  have hQ := signed_restore_dpair_row (F:=F) L χ Zh M e
  dsimp only at hQ
  have ht : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hmul : 0 ≤ 2*(scTau N*T0 L) := by positivity
  have hQ' := hQ.trans (mul_le_of_le_one_right hmul (hJ.trans hbudget))
  refine ⟨h₁.trans hb,h₂.trans hb,(mul_le_mul_of_nonneg_left hJ (by positivity)).trans hbudget',?_⟩
  exact (mul_le_mul_of_nonneg_left hQ' (by positivity)).trans
    (by convert hshift using 1 <;> ring)

end ChaosF.Proofs
