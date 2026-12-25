module

public import ChaosF.Section9.Proofs.LngBCompareIntegral
public import ChaosF.Section9.Proofs.LngBCompareForward
public import ChaosF.Section9.Proofs.LngBCompareReverse
public import ChaosF.Section9.Proofs.LngBCompareGain
public import ChaosF.Section9.Proofs.LngAExtLengths

/-! # Work of the old selected sets compared with the long selected set -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc Block Entries)
open S9 MeasureTheory Set Classical

theorem lngB_long_compare
    (hconclusion : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f → (D.O.card : ℝ) ≤ P.γ / 4 * D.k →
        ∀ H : Entries N, IsHistory D H → ((before D H H.len).card : ℝ) ≤ D.k ∧ extB D H D.tf + extU D H H.len D.tf ≤ C * (D.k * sc xT N) ∧
          deferred R E Z te D H D.tf ≤ (N : ℝ) ^ (-c) * (D.k * sc xT N))
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f → (D.O.card : ℝ) ≤ P.γ / 4 * D.k →
        ∀ H : Entries N, IsHistory D H →
          |∑ l ∈ (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / longN T N = g), R.scoreWork E Z te l - setWork E D (before D H H.len)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N) := by
  obtain ⟨m,κ,hκ,𝒵,h𝒵,hcon⟩ := hconclusion ζ hζ T pad Cf cf r hr
  refine ⟨m,κ,hκ,𝒵,h𝒵,?_⟩
  intro P hp
  by_cases hpos : 0 < T ∧ 0 < Cf
  · obtain ⟨_,a,_,ha,Na,hA⟩ := hcon P hp
    obtain ⟨b,hb,Nb,hB⟩ := lngB_compare_reverse T pad Cf cf P hp.pos.2.1 r hr
    obtain ⟨Nf,hF⟩ := lngB_compare_forward P hp.pos.1 r hr
    obtain ⟨Nl,hL⟩ := lngA_ext_lengths T hpos.1
    obtain ⟨c,hc,Nc,hC⟩ := lngB_compare_gain r.CR P.CR Cf a b
      (zero_le_one.trans hr.1) (zero_le_one.trans hp.pos.2.1) hpos.2.le ha hb
    refine ⟨c,hc,Na + Nb + Nf + Nl + Nc,?_⟩
    intro E hz ht N hn hN R Z te g D ho hR hO H hh
    obtain ⟨hcard,_,hJ⟩ := hA E hz ht N (by omega) hN R Z te g D ho hR hO H hh
    have hlen : scBigH N / 2 ≤ blockLen E.T N := by
      rw [ht]
      exact (hL N (by omega) hN).2.1
    have hf := hF N (by omega) hN T pad Cf cf E R Z te g D ho hR hlen H hh
    have hg := hB N (by omega) hN E R Z te g D ht ho hlen _ (hcard.trans hR.k_up)
    have h := lngB_compare_integral hN ho hR.physical H _ _ hf hg
    rw [← ht]
    exact h.trans (hC N (by omega) hN _ _ _ _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR.k_up hJ)
  · refine ⟨1,one_pos,0,?_⟩
    intro E _ ht N _ _ R Z te g D ho
    exact False.elim (hpos ⟨ht ▸ ho.good.data.T_pos,ho.good.data.C_pos⟩)

end ChaosF.Proofs
