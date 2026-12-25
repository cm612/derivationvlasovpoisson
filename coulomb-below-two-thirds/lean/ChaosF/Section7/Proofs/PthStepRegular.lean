module

public import ChaosF.Section7.Proofs.PthStepPoint
public import ChaosF.Section7.Proofs.PthStepIntegral
public import ChaosF.Section7.Proofs.PthStepJoin
public import ChaosF.Section7.Proofs.PthRegularWeight

/-! # Regular third labels on the step -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_step_regular (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (hP : P.Ok) (_hχ : RadialCutoff χ) :
    AlongPath P Bs T pad Cf cf χ fun F L Z _ _ K c' Λ₂ _ _ S =>
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Kept F L Z K c' S (fun _ _ => False) i j → ∀ back, L.ℓ * (stepRem F L Z back S i j + pastDiff F L Z S i j) ≤
      Λ₂ * (L.Ltime * ∑ k ∈ (S.erase i).erase j, Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k * (dvv F L Z i + dvv F L Z k)) := by
  intro c₀ Cl ml m₁ _
  refine ⟨0,1/8,by norm_num,?_⟩
  intro K _ c' hc'
  refine ⟨0,0,0,?_⟩
  intro κ _ Ct _ mt _ c₁ C₁ m₂ _
  obtain ⟨Ng,hg⟩ := pth_regular_gz
  let C := 16 * max 1 (Bs 1)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨2*C,1,by positivity,one_pos,0,max 2 Ng,?_⟩
  intro F N L Z U S₀ S hN hsetup hdata i _ j _ _ hkeep back
  have hn : 2 ≤ N := by omega
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hgz := hg N (by omega) hn
  have hd (l : Fin N) : 0 ≤ dvv F L Z l := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨p,_,rfl⟩
    exact norm_nonneg _
  have hedge (k : Fin N) (hk : k ∈ (S.erase i).erase j) (f : ℝ → Pos)
      (hf : ∀ u ∈ Icc L.I.a L.I.b, ‖f u‖ ≤ C * (L.I.h * (dvv F L Z i + dvv F L Z k)) *
        ((scRf N + ‖(F.rel (L.I.from' back) (Z (L.I.from' back)) i k u).1‖)^3)⁻¹) :
      L.ℓ * (charge N * ∫ u in L.I.a..L.I.b, ‖f u‖) ≤
        C * (L.Ltime * (Tw F L back (Z (L.I.from' back)) (Icc F.α F.θ) i k *
          (dvv F L Z i + dvv F L Z k))) := by
    have hk' : k ∈ (Finset.univ.erase i).erase j := by
      obtain ⟨hkj,hki⟩ := Finset.mem_erase.mp hk
      exact Finset.mem_erase.mpr ⟨hkj,Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hki).1,Finset.mem_univ _⟩⟩
    rw [pth_regular_weight back (hsetup back) hP hR hgz _ (Set.Subset.rfl) (hkeep.2.1 back).1 hk']
    exact pth_step_integral L _ _ P Bs T pad Cf cf _ hn (hsetup back) hdata.ok i k
      hC.le (add_nonneg (hd i) (hd k)) f hf
  have hpt (k : Fin N) (hk : k ∈ (S.erase i).erase j) (t : ℝ) (ht : t ∈ Icc L.I.a L.I.b) :=
    pth_step_point F L Z P Bs T pad Cf cf _ hn hsetup hP hdata.ok hdata.sol hc'.2
      hkeep.2.1 hkeep.2.2 hk back t ht
  rw [pow_zero,mul_one]
  unfold stepRem pastDiff
  refine pth_step_join _ _ _ _ _ _ C _ ?_ ?_
  · exact fun k hk => hedge k hk _ (fun t ht => (hpt k hk t ht).1)
  · exact fun k hk => hedge k hk _ (fun t ht => (hpt k hk t ht).2)

end ChaosF.Proofs
