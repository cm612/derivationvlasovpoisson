module

public import ChaosF.Section9.Proofs.LngBInhWork
public import ChaosF.Section9.Proofs.LngCCapVelocity
public import ChaosF.Section9.Proofs.LngCCapDefs

/-! # Work and velocity data for the capped refinement on a long prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

theorem lngC_cap_data (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ)
    (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C₀ Cv : ℝ, 0 < C₀ ∧ 0 < Cv ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          Work.Data ζ (lngB_inh_par D) (1/100000) C₀ 3 (before D H n) (entry D H) D.γ t ∧
          (∀ J : ℝ, rf_VelProp ζ (lngC_cap_par D J) (before D H n) D.γ t Cv
            (Cv * (charge N / D.ε ^ 2))
            (Cv * (charge N / D.ε ^ 2) * ((N:ℝ) ^ (8/1000:ℝ) * (D.ε / sc eW N)))) ∧
          (∀ u ∈ Icc 0 t, ∀ i, u ≤ entry D H i → ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ 2 * sc xf N) := by
  obtain ⟨mw, κw, hκw, hw⟩ := lngB_inh_work_data ζ hζ T pad Cf cf r hr
  obtain ⟨mv, κv, hκv, hv⟩ := lngC_cap_velocity ζ hζ T pad Cf cf
  obtain ⟨mr, κr, hκr, hreg⟩ := lngB_regular (lngB_strong sv_projected_virial) ζ hζ T pad Cf cf
  refine ⟨max mw (max mv mr), min κw (min κv κr), lt_min hκw (lt_min hκv hκr), ?_⟩
  intro P hP Cs hCs
  obtain ⟨C₀, hC₀, Nw, hNw⟩ := hw P
    (lngB_inh_big hP (le_max_left _ _) (min_le_left _ _)) Cs hCs
  obtain ⟨Cv, hCv, Nv, hNv⟩ := hv P
    (lngB_inh_big hP ((le_max_left _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨Cr, hCr, Nr, hNr⟩ := hreg P
    (lngB_inh_big hP ((le_max_right _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨C₀, Cv, hC₀, hCv, max Nw (max Nv Nr), ?_⟩
  intro E hEζ hET N hn hN R Z te g D ho hR H hh n t hp
  have hDζ : D.ζ = ζ := by rw [ho.eq]; exact hEζ
  have hwD := (hNw E hEζ hET N (by omega) hN R Z te g D ho hR H hh n t hp).1
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hweaken : (N : ℝ) ^ (-(1/10000) : ℝ) ≤ (N : ℝ) ^ (-(1/100000) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hDζ]
    exact ⟨hwD.pos, hwD.poly, hwD.card, hwD.small.trans hweaken, hwD.horizon, hwD.system,
      hwD.box, hwD.exterior, hwD.exteriorB, hwD.outside, hwD.outside_small.trans hweaken⟩
  · exact hNv E.f N (by omega) hN D hDζ hR H hh n t hp.1 hp.2.1
  · intro u hu i hi
    have htrack := (hNr E.f N (by omega) hN D hDζ hR H hh u ⟨hu.1, hu.2.trans hp.1.2.2.1⟩ i hi).1
    refine htrack.trans ?_
    unfold S9.guard
    split
    · linarith only [show 0 ≤ sc xf N from Real.rpow_nonneg (Nat.cast_nonneg N) xf]
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [xD, xf, eta])) (by norm_num)

end ChaosF.Proofs
