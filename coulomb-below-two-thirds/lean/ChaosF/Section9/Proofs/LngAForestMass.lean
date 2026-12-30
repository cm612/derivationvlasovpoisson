module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAForestChain
public import ChaosF.Section9.Proofs.LngAForestLoss
public import ChaosF.Section9.Proofs.LngAForestRoot
public import ChaosF.Section9.Proofs.TubeCounts

/-! # Part F, Section 9: conditional mass of forest witnesses -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set
open scoped ENNReal

theorem lngA_fmass (T pad Cf cf κ : ℝ) (hk : 0 < κ) (m₀ : ℕ) :
    ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ), BaseData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ t₀ ∈ Icc 0 T,
      ∀ (N m : ℕ), N₀ ≤ N → 2 ≤ N → ∀ σ ⊆ lngA_fgrid φ t₀ N m,
      (∀ e ∈ σ, 0 < e.2) →
      (N : ℝ) * (∑ e ∈ σ, cost e.1 * e.2 ^ 3) ≤ 128 * (N : ℝ) ^ (-(2 * κ)) →
      let ν := RepulsiveChaos.markLaw f t₀
      let E := lngA_ftree m₀ N (lngA_froot ν φ t₀ ((N : ℝ) ^ (κ / 20) + 1) σ)
      ∃ b : ℕ → ℝ≥0∞, (∀ s < m₀, ∀ v : Pos, Measure.pi (fun _ : Fin (s + 1) => ν)
        {y | (v, y) ∈ E s} ≤ b s) ∧
        ∑ s ∈ Finset.range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ ENNReal.ofReal (sc (-κ) N) := by
  by_cases hpad : 0 < pad
  swap
  · exact ⟨0, fun _ hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨C, hC, hroot⟩ := lngA_froot_mass T pad Cf cf
  obtain ⟨B, hB, hbox⟩ := lngA_box_cost T pad Cf cf (2 * m₀)
  obtain ⟨Nloss, hNloss⟩ := lngA_floss κ C B hk hC hB m₀
  let ε := min (pad / 8) (min (1 / 21) (1 / (84 * max 1 Cf)))
  have hA : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  obtain ⟨NH, hNH⟩ := tube_xT_small ε hε
  refine ⟨max NH Nloss, ?_⟩
  intro f hf φ hφ t₀ ht N m hN hN2 σ hσ hrad hsum
  let ν := RepulsiveChaos.markLaw f t₀
  let H := sc xT N
  let K := (N : ℝ) ^ (κ / 20)
  let S := lngA_froot ν φ t₀ (K + 1) σ
  let M := ∑ e ∈ σ, cost e.1 * e.2 ^ 3
  have hHε : H ≤ ε := hNH N (by omega)
  have hH4 : 4 * H ≤ pad / 2 := by
    have h := hHε.trans (min_le_left _ _)
    linarith
  have hH1 : H ≤ 1 / 21 := hHε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hHsmall : max 1 Cf * (4 * H) ≤ 1 / 21 := by
    have h := hHε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (le_div_iff₀ (show 0 < 84 * max 1 Cf by positivity)).mp h
    nlinarith
  have hK : 1 ≤ K :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  have htpad := vc_t0_win hpad ht
  let _ : IsProbabilityMeasure ν := (dns_markLaw_facts hf.toDensData t₀ htpad).1
  have hM0 : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro e he
    have hgrid := lngA_long_grid_mem_ok (Finset.mem_product.mp (hσ he)).1
    obtain ⟨hL, hU, _⟩ := lngA_grid_ok_facts hN2 hgrid
    have he0 := (hrad e he).le
    unfold cost
    positivity
  have ha (v : Pos) : ν {z | (v, z) ∈ S} ≤ ENNReal.ofReal (C * (K + 1) ^ 7 * M) :=
    hroot f hf φ hφ t₀ ht H hH4 hH1 hHsmall (K + 1) (by linarith) N m hN2 rfl σ hσ hrad v
  have hb (z : Phase) : ν {y | (z, y) ∈ lngA_B (2 * m₀) N} ≤ ENNReal.ofReal (B / N) := by
    simpa only [lngA_B, mem_ofPred_eq, norm_sub_rev] using hbox f hf φ hφ N hN2 t₀ ht z
  let b (s : ℕ) : ℝ≥0∞ := ENNReal.ofReal (C * (K + 1) ^ 7 * M) * (ENNReal.ofReal (B / N)) ^ s
  refine ⟨b, ?_, ?_⟩
  · intro s _ v
    exact lngA_ftree_bound ν S (lngA_froot_meas ν φ t₀ (K + 1) σ) _ _ ha hb s v
  · exact hNloss N (by omega) hN2 M hM0 hsum

end ChaosF.Proofs
