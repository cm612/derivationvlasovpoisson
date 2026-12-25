module

public import ChaosF.Section9.Proofs.LngBInhMarkTotal
public import ChaosF.Section9.Proofs.LngBInhSparse
public import ChaosF.Section9.Proofs.LngBInhEncBound
public import ChaosF.Section9.Proofs.LngBInhVelBound
public import ChaosF.Section9.Proofs.LngBInhPhaseBound
public import ChaosF.Section9.Proofs.LngBInhPhaseClaim

/-! # Common exponents and thresholds for the inherited estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set Classical

theorem lngB_long_inherited (hF : Work.FixedUnif) (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (mf : ℕ) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs → ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t (logScale N ^ mf * (par D).Rflat N) ≤ (N : ℝ) ^ (-c) * D.k ∧
          ((Finset.univ.filter fun j => Marked D H n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          ((enteredBy D H (ByEncounter D H) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          (∀ V : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ V → V ≤ (N : ℝ) ^ (-c₁) → ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧
            ∀ u ∈ Icc 0 t, ∀ i ∈ before D H n, entry D H i ≤ u →
              (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * V) ∨ ∃ l ∈ before D H n, entry D H l ≤ u ∧ ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * V) ∧
          ∃ Q : Finset Phase, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧ ∀ u ∈ Icc 0 t, ∀ i ∈ before D H n, entry D H i ≤ u →
            let z := Sparse.mark (sc xT N) 0 u (D.γ u i)
            (∃ q ∈ Q, ‖z - q‖ ≤ 300 * sc eW N) ∨ ∃ l ∈ before D H n, entry D H l ≤ u ∧ ‖z - Sparse.mark (sc xT N) 0 0 (D.γ 0 l)‖ ≤ 300 * sc eW N := by
  obtain ⟨m1,k1,hk1,h1⟩ := lngB_inh_sparse hF ζ hζ T pad Cf cf r hr mf
  obtain ⟨m2,k2,hk2,h2⟩ := lngB_inh_mark_total hB hF ζ hζ T pad Cf cf r hr
  obtain ⟨m3,k3,hk3,h3⟩ := lngB_inh_enc_bound hF ζ hζ T pad Cf cf r hr
  obtain ⟨m4,k4,hk4,h4⟩ := lngB_inh_vel_bound hB ζ hζ T pad Cf cf r hr c₁ hc₁
  obtain ⟨m5,k5,hk5,h5⟩ := lngB_inh_phase_bound hB ζ hζ T pad Cf cf r hr
    (lngB_inh_phase_claim hB ζ hζ T pad Cf cf r hr)
  refine ⟨m1 + m2 + m3 + m4 + m5, min (min (min (min k1 k2) k3) k4) k5,
    lt_min (lt_min (lt_min (lt_min hk1 hk2) hk3) hk4) hk5, ?_⟩
  intro P hp Cs hCs
  obtain ⟨c1,hc1,N1,hh1⟩ := h1 P (lngB_inh_big hp (by omega) ((min_le_left _ k5).trans ((min_le_left _ k4).trans ((min_le_left _ k3).trans (min_le_left k1 k2))))) Cs hCs
  obtain ⟨c2,hc2,N2,hh2⟩ := h2 P (lngB_inh_big hp (by omega) ((min_le_left _ k5).trans ((min_le_left _ k4).trans ((min_le_left _ k3).trans (min_le_right k1 k2))))) Cs hCs
  obtain ⟨c3,hc3,N3,hh3⟩ := h3 P (lngB_inh_big hp (by omega) ((min_le_left _ k5).trans ((min_le_left _ k4).trans (min_le_right _ k3)))) Cs hCs
  obtain ⟨c4,hc4,d4,N4,hh4⟩ := h4 P (lngB_inh_big hp (by omega) ((min_le_left _ k5).trans (min_le_right _ k4))) Cs hCs
  obtain ⟨c5,hc5,d5,N5,hh5⟩ := h5 P (lngB_inh_big hp (by omega) (min_le_right _ k5)) Cs hCs

  let c := min (min (min (min c1 c2) c3) c4) c5
  refine ⟨c, lt_min (lt_min (lt_min (lt_min hc1 hc2) hc3) hc4) hc5,
    max d4 d5, N1 + N2 + N3 + N4 + N5, ?_⟩
  intro E hζE htE N hn hN R Z te g D ho hR H hh n t hpre
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hk : 0 ≤ D.k := (Nat.cast_nonneg _).trans hpre.2.1
  have hpow {a : ℝ} (ha : c ≤ a) : (N : ℝ) ^ (-a) * D.k ≤ (N : ℝ) ^ (-c) * D.k :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN1 (neg_le_neg ha)) hk
  have hall : c ≤ min (min (min (min c1 c2) c3) c4) c5 := le_rfl
  simp only [le_min_iff] at hall
  have hb1 := hh1 E hζE htE N (by omega) hN R Z te g D ho hR H hh n t hpre
  have hb2 := hh2 E hζE htE N (by omega) hN R Z te g D ho hR H hh n t hpre
  have hb3 := hh3 E hζE htE N (by omega) hN R Z te g D ho hR H hh n t hpre
  have hb4 := hh4 E hζE htE N (by omega) hN R Z te g D ho hR H hh n t hpre
  have hb5 := hh5 E hζE htE N (by omega) hN R Z te g D ho hR H hh n t hpre
  refine ⟨hb1.trans (hpow hall.1.1.1.1), hb2.trans (hpow hall.1.1.1.2),
    hb3.trans (hpow hall.1.1.2), ?_, ?_⟩
  · intro V hv1 hv2
    obtain ⟨Q,hQ,hq,hcover⟩ := hb4 V hv1 hv2
    exact ⟨Q,hQ.trans (hpow hall.1.2),fun q h => (hq q h).trans
      (pow_le_pow_right₀ hN1 (le_max_left ..)),hcover⟩
  · obtain ⟨Q,hQ,hq,hcover⟩ := hb5
    exact ⟨Q,hQ.trans (hpow hall.2),fun q h => (hq q h).trans
      (pow_le_pow_right₀ hN1 (le_max_right ..)),hcover⟩

end ChaosF.Proofs
