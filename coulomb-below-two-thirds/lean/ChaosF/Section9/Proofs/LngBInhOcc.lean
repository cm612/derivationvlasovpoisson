module

public import ChaosF.Section9.Proofs.LngAInhOutside
public import ChaosF.Section9.Proofs.LngAInhCube
public import ChaosF.Section9.Proofs.LngAExtTrack
public import ChaosF.Section9.Proofs.LngBOccupation
public import ChaosF.Section3.Proofs.VisitCounts

/-! # The cubic occupation bound for the long work parameters -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

theorem lngB_inh_occ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Current D H n t → ((before D H n).card : ℝ) ≤ D.k → ∀ C' : ℝ, C ≤ C' → ∀ i ∈ before D H n, ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t,
        ∫ u in t₁..t₂, ∑ j ∈ Finset.univ.filter (fun j => j ∉ before D H n), ((1 + D.r u i j / D.ε) ^ 3)⁻¹ ≤
          C' * (logScale N ^ 4 * (t₂ - t₁) + (N:ℝ) ^ (8/1000:ℝ) * (D.ε / sc eW N)) := by
  obtain ⟨m₁,κ₀,hκ,h⟩ := lngB_occupation
    (lngB_regular (lngB_strong sv_projected_virial)) ζ hζ T pad Cf cf
  refine ⟨m₁,κ₀,hκ,?_⟩
  intro P hP
  obtain ⟨C,hC,m,N₁,h₁⟩ := h P hP
  obtain ⟨N₂,h₂⟩ := lngA_inh_outside m
  refine ⟨C,hC,max N₁ N₂,?_⟩
  intro f N hn hN D he hR H hh n t ht hk C' hC' i hi a ha b hb
  have heps := block_eps_pos D hN
  have hbase := h₁ f N (by omega) hN D he hR H hh n t ht hk i hi a ha b hb
  have hcube := lngA_inh_cube hN D hR.physical
    (Finset.univ.filter (fun j => j ∉ before D H n)) i ha.1 hb.1 (hb.2.trans ht.2.2.1)
  have hlen : 0 ≤ b - a := sub_nonneg.mpr hb.1
  have hL : 1 ≤ logScale N ^ 4 := one_le_pow₀ (vc_L_ge_one hN)
  have hw : 0 ≤ sc eW N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine hcube.trans (hbase.trans ?_)
  exact (mul_le_mul_of_nonneg_left
    (add_le_add (le_mul_of_one_le_left hlen hL) (h₂ N (by omega) hN D.ε heps)) hC.le).trans
      (mul_le_mul_of_nonneg_right hC' (by positivity))

end ChaosF.Proofs
