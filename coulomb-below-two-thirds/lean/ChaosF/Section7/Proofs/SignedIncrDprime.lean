module
public import ChaosF.Section7.Proofs.SignedIncrQBound
public import ChaosF.Section7.Proofs.SignedIncrRowDensity

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs

/-- A single positive multiplier witness controls the entire suffix
impulse budget. The coarse logarithm is retained explicitly. -/
theorem signed_incr_dprime_bound {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf A Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok) {ΛL : ℝ} (hL : L.Ok F ΛL)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖≤1)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (hR : 0<scRf N) (hτ : 0<scTau N)
    (hf : 4*scRf N≤2*scYf N) (hy : 4*scRf N≤2*scYv N) (hu : 4*scRf N≤2*scUv N)
    (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S) (i j : Fin N) (hi : i∈S)
    (hm : 0<F.mult L.I.a (shift Zh ξ) i j) :
    dprime F L χ Zh i j ≤ (250000/gz 2 N*Λ)*(scTau N*T0 L) := by
  let s := L.I.a
  let J := Icc L.I.b L.T'
  let I := Icc F.α F.θ
  let U := (Finset.univ.erase i).erase j
  let B := 125000/gz 2 N*Λ
  have hJ : J⊆I := signed_suffix_subset hL
  have hT : 0≤T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hBudget := signed_incr_coarse_row_sum s Zh ξ P Bs T pad Cf cf A Λ
    h hP S hS i j hi hexp hξ hR hτ hf hy hu hm
  have hq : 0≤charge N*scTau N := by unfold charge; positivity
  have hrow (k : Fin N) : 0≤Hw F L Zh i k ∧ Hw F L Zh i k≤F.Bw s Zh I i k := by
    let W := fun u => ((scRf N+‖(F.rel s Zh i k u).1‖)^3)⁻¹
    have hi := guard_B_int s Zh P Bs T pad Cf cf h i k hR
    have h₀ (u : ℝ) : 0≤W u := by unfold W; positivity
    have hJi : 0≤∫ u in J,W u := integral_nonneg h₀
    have hmono : (∫ u in J,W u) ≤ ∫ u in I,W u :=
      setIntegral_mono_set hi (ae_of_all _ h₀) (ae_of_all _ fun _ hu => hJ hu)
    unfold Hw Pred.Bw
    exact ⟨le_min zero_le_one (mul_nonneg hq hJi), (min_le_right _ _).trans
      (mul_le_mul_of_nonneg_left hmono hq)⟩
  have hcap (k : Fin N) : ‖Jhat F L χ Zh k‖≤T0 L :=
    (signed_rproj_norm _ hT _).trans_le (min_le_left _ _)
  have hc : (∑ k∈U,Hw F L Zh i k)≤B :=
    (Finset.sum_le_sum (fun k _ => (hrow k).2)).trans hBudget
  unfold dprime
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun k _ =>
    mul_le_mul_of_nonneg_left (add_le_add (hcap i) (hcap k)) (hrow k).1)) hτ.le).trans
  change scTau N*(∑ k∈U,Hw F L Zh i k*(T0 L+T0 L)) ≤ _
  rw [←Finset.sum_mul]
  exact ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hτ.le)).trans_eq
    (by unfold B; ring)

end ChaosF.S7
