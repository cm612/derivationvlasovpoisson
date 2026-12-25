module

public import ChaosF.Section9.Proofs.LngBInhVelBound
public import ChaosF.Section9.Proofs.LngBMembers

/-! # Velocity centres at the fixed target scale -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set Classical

theorem lngC_target_centres (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ)
    (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (R' : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R' Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        (∀ i, ∀ u ∈ Icc 0 D.tf, ‖D.γ u i‖ ≤ (N : ℝ) ^ (3 : ℝ)) →
        let R := sc (-(7 / 100)) N
        ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c₂) * D.k ∧
          (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ (4 : ℝ)) ∧ ∀ u ∈ Ico 0 t, ∀ i ∈ cur D H u,
            (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * R) ∨
            ∃ l ∈ cur D H u, ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * R := by
  obtain ⟨m₁, κ₀, hκ, hvel⟩ := lngB_inh_vel_bound hB ζ hζ T pad Cf cf r hr (1 / 1000) (by norm_num)
  refine ⟨m₁, κ₀, hκ, ?_⟩
  intro P hP Cs hCs
  obtain ⟨c₂, hc₂, m, Nv, hNv⟩ := hvel P hP Cs hCs
  obtain ⟨Na, hNa⟩ := lp_absorb 100 1 (by norm_num)
  refine ⟨c₂, hc₂, max Nv Na, ?_⟩
  intro E hEζ hET N hN hN₂ R' Z te g D ho hR H hh n t hp hbox
  dsimp only
  let R := sc (-(7 / 100)) N
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast hN₂
  have hone : (1 : ℝ) ≤ N := by linarith
  have hpos : (0 : ℝ) < N := by linarith
  have hlo : (N : ℝ) ^ (1 / 1000 : ℝ) * sc eW N ≤ R := by
    change (N : ℝ) ^ (1 / 1000 : ℝ) * (N : ℝ) ^ eW ≤ (N : ℝ) ^ (-(7 / 100) : ℝ)
    rw [← Real.rpow_add hpos]
    exact Real.rpow_le_rpow_of_exponent_le hone (by norm_num [eW, eta])
  have hhi : R ≤ (N : ℝ) ^ (-(1 / 1000) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hone (by norm_num)
  have hRone : R ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hone (by norm_num)
  obtain ⟨Q, hQcard, _, hQ⟩ := hNv E hEζ hET N ((le_max_left _ _).trans hN) hN₂
    R' Z te g D ho hR H hh n t hp R hlo hhi
  let Q' := Q.filter (fun q => ‖q‖ ≤ (N : ℝ) ^ (4 : ℝ))
  have hfilter : (Q'.card : ℝ) ≤ Q.card := by
    have hcard : Q'.card ≤ Q.card := Finset.card_filter_le _ _
    exact_mod_cast hcard
  refine ⟨Q', hfilter.trans hQcard, fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
  intro u hu i hi
  have hu' : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.le.trans hp.1.2.2.1⟩
  rcases hQ u ⟨hu.1, hu.2.le⟩ i (lngB_cur_subset D H hh hp.1 hu.2 hi)
      ((lngB_mem_cur D H i hu').mp hi) with ⟨q, hq, hdist⟩ | ⟨l, _, hl, hdist⟩
  · refine Or.inl ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, hdist⟩
    have hsmall : (100 : ℝ) ≤ N := by
      simpa only [Real.rpow_one] using hNa N ((le_max_right _ _).trans hN)
    have hcub : (N : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hone (by norm_num : (1 : ℝ) ≤ 3)
    have hpow : 2 * (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = 1 + 3 by norm_num, Real.rpow_add hpos, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right hNreal (Real.rpow_nonneg hpos.le _)
    have hvelnorm := (norm_snd_le (D.γ u i)).trans (hbox i u hu')
    have hqnorm : ‖q‖ ≤ ‖(D.γ u i).2 - q‖ + ‖(D.γ u i).2‖ := by
      simpa only [sub_zero, norm_sub_rev q (D.γ u i).2] using
        norm_sub_le_norm_sub_add_norm_sub q (D.γ u i).2 (0 : Pos)
    exact (show ‖q‖ ≤ 2 * (N : ℝ) ^ (3 : ℝ) by
      linarith only [hqnorm, hdist, hvelnorm, hRone, hsmall, hcub]).trans hpow
  · exact Or.inr ⟨l, (lngB_mem_cur D H l hu').mpr hl, hdist⟩

end ChaosF.Proofs
