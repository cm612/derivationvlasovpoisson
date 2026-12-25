module

public import ChaosF.Section7.Proofs.PthSuffixPoint
public import ChaosF.Section7.Proofs.PthRegularWeight
public import ChaosF.Section7.Proofs.PthRegularIntegral
public import ChaosF.Section7.Proofs.PthCoefSupport

/-! # Regular third labels on the suffix -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_suffix_regular (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (_hχ : RadialCutoff χ) :
    AlongPath P Bs T pad Cf cf χ fun {N} F L Z U _ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → ∀ back, L.ℓ * sufDiff F L Z U S i j ≤
      Λ₂ * (L.ℓ ^ 2 / scTau N * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc L.I.b L.T') i k * (err F L Z U i + err F L Z U k)) := by
  intro c₀ Cl ml m₁ _
  refine ⟨0,1 / (8 * (1 + Real.exp (max 1 Cf))),by positivity,?_⟩
  intro K _ c' hc'
  refine ⟨0,0,0,?_⟩
  intro κ _ Ct _ mt _ c₁ C₁ m₂ hc₁
  obtain ⟨Ng,hg⟩ := pth_regular_gz
  obtain ⟨Nr,hr⟩ := pth_coef_radius 8
  refine ⟨8 * max 1 (Bs 1),1,by positivity,one_pos,0,max 2 (max Ng Nr),?_⟩
  intro F N L Z U S₀ S hN hsetup hdata i _ j _ _ hkeep back
  have hn : 2 ≤ N := by omega
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hJ : Icc L.I.b L.T' ⊆ Icc F.α F.θ :=
    Icc_subset_Icc (hdata.ok.start.trans hdata.ok.order) hdata.ok.stop
  have hlen := pth_regular_flow_scales hn L hdata.ok.level
  have hℓ := hlen.1.le.trans hlen.2.1
  have hgz := hg N (by omega) hn
  have hρ := hr N (by omega) hn
  simp only [pow_zero,mul_one,sufDiff,Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have hkj := Finset.mem_erase.mp hk
  have hk' : k ∈ (Finset.univ.erase i).erase j :=
    Finset.mem_erase.mpr ⟨hkj.1, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hkj.2).1, Finset.mem_univ _⟩⟩
  rw [pth_regular_weight back (hsetup back) hP hR hgz _ hJ (hkeep.2.1 back).1 hk']
  exact pth_regular_integral _ _ P Bs T pad Cf cf hn (hsetup back) i k
    hdata.ok.suffix hJ hℓ _ (pth_suffix_point F L Z U P Bs T pad Cf cf hn hρ
      hsetup hdata hc₁ hc'.2 hkeep.2.2 hk back)

end ChaosF.Proofs
