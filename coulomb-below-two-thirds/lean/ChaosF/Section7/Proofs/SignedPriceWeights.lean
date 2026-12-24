module

public import ChaosF.Section7.Proofs.SignedDisjointPrices
public import ChaosF.Section7.Proofs.SignedSuffixKernel

@[expose] public section
namespace ChaosF.S7
open S6

/-- Kernel/impulse factor attached to one ordered pair of labels. -/
noncomputable def signedImpulseFactor {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (i k : Fin N) : ℝ :=
  Hw F L Zh i k*(‖Jhat F L χ Zh i‖+‖Jhat F L χ Zh k‖)

theorem signed_impulse_factor_nonneg {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (i k : Fin N) :
    0 ≤ signedImpulseFactor (F:=F) L χ Zh i k := by
  unfold signedImpulseFactor
  rw [signed_suffixH_eq]
  exact mul_nonneg (signed_suffixH_nonneg F L _ _) (by positivity)

theorem signed_first_price_weight {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (e d : Fin N × Fin N) (hd : SignedEdgeDisjoint e d) :
    let f := signedImpulseFactor (F:=F) L χ Zh
    signedDisjointWeight (fun e d => edgeCprime (F:=F) L χ Zh e d) e d =
      scTau N * ∑ l ∈ ({d.1,d.2} : Finset (Fin N)), (f e.1 l+f e.2 l) := by
  classical
  let f := signedImpulseFactor (F:=F) L χ Zh
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hc (l : Fin N) : 0 ≤ f e.1 l + f e.2 l :=
    add_nonneg (signed_impulse_factor_nonneg L χ Zh _ _) (signed_impulse_factor_nonneg L χ Zh _ _)
  have he : edgeCprime (F:=F) L χ Zh e d =
      scTau N * ∑ l ∈ ({d.1,d.2} : Finset (Fin N)), (f e.1 l+f e.2 l) := by
    unfold edgeCprime cpair
    simp [f,signedImpulseFactor]
  dsimp only
  rw [signedDisjointWeight,if_pos hd,he,max_eq_right]
  exact mul_nonneg hτ (Finset.sum_nonneg fun l _ => hc l)

theorem signed_second_price_weight {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ → ℝ) (Zh : Config N) (e d : Fin N × Fin N) (hd : SignedEdgeDisjoint e d) :
    let f := signedImpulseFactor (F:=F) L χ Zh
    let B := fun i j => min 1 (F.Bw L.I.a Zh (Set.Icc F.α F.θ) i j)
    let R := ((Finset.univ.erase e.1).erase e.2) \ ({d.1,d.2} : Finset (Fin N))
    signedDisjointWeight (fun e d => (edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d)*
      edgeBprime (F:=F) L.I.a Zh e d) e d =
      scTau N*(∑ l ∈ ({d.1,d.2} : Finset (Fin N)), ∑ k∈R, (B e.1 l+B e.2 l)*(f e.1 k+f e.2 k)) := by
  classical
  let f := signedImpulseFactor (F:=F) L χ Zh
  let B := fun i j => min 1 (F.Bw L.I.a Zh (Set.Icc F.α F.θ) i j)
  let D : Finset (Fin N) := {d.1,d.2}
  let R := ((Finset.univ.erase e.1).erase e.2) \ D
  have hB (i j) : 0 ≤ B i j := by
    unfold B Pred.Bw
    exact le_min zero_le_one (mul_nonneg (by unfold charge scTau powScale; positivity)
      (MeasureTheory.integral_nonneg fun _ => by unfold scRf powScale; positivity))
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hD : edgeDprime (F:=F) L χ Zh e-edgeCprime (F:=F) L χ Zh e d =
      scTau N*∑ k∈R, (f e.1 k+f e.2 k) := signed_disjoint_price_complement L χ Zh e d hd
  have hR (k) : 0 ≤ f e.1 k+f e.2 k :=
    add_nonneg (signed_impulse_factor_nonneg L χ Zh _ _) (signed_impulse_factor_nonneg L χ Zh _ _)
  have hBE : edgeBprime (F:=F) L.I.a Zh e d = ∑ l∈D, (B e.1 l + B e.2 l) := by
    unfold edgeBprime bpair
    simp [B,D]
  change _ = scTau N*(∑ l∈D, ∑ k∈R, (B e.1 l+B e.2 l)*(f e.1 k+f e.2 k))
  rw [signedDisjointWeight,if_pos hd,hD,hBE,max_eq_right]
  · rw [mul_assoc,mul_comm (∑ k∈R, (f e.1 k+f e.2 k)),Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  · exact mul_nonneg (mul_nonneg hτ (Finset.sum_nonneg fun k _ => hR k))
      (Finset.sum_nonneg fun l _ => add_nonneg (hB _ _) (hB _ _))

end ChaosF.S7
