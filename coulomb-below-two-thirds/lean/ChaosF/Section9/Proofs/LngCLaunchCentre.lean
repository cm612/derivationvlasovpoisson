module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngALineMass
public import ChaosF.Section9.Proofs.LngCLaunchOne
public import ChaosF.Section9.Proofs.TubeCounts
public import ChaosF.Section3.Proofs.ForestTwo

/-! Uniform counts for launch marks near a centre that also visit the prescribed path. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical S3 S9

/-- A common exceptional set suffices for the source centre test. -/
theorem lngC_launch_centre (T pad Cf cf a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ f, BaseData T pad Cf cf f → ∀ φ, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ (2 * a + 2) * likelihoodScale N ∧
            ∀ (P : Pm) (D : Block N), P.m = m → P.κ ≤ 1 / 100000 → 4 ≤ P.mc → 17 ≤ P.C →
              D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z → O ⊆ D.O →
              ∀ z c : Phase, ‖z‖ ≤ (N : ℝ) ^ P.m → ‖c‖ ≤ (N : ℝ) ^ P.m →
                ∀ U ∈ Icc (sc xVd N) ((N : ℝ) ^ P.m),
                  (((live D.O fun _ => True).filter fun l =>
                    Near D z (P.Lv N * sc (xT + xD) N) (P.Lv N * U) l ∧
                    ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - c‖ ≤ P.Lv N * sc xVd N).card : ℝ) ≤ P.Lc N := by
  by_cases hdata : 0 < pad ∧ 0 < Cf
  swap
  · exact ⟨0, fun _ hf => (hdata ⟨hf.pad_pos, hf.C_pos⟩).elim⟩
  obtain ⟨hpad, hCf⟩ := hdata
  let C : ℝ := 1000 * Cf * sp_C0 ^ 2 + 1
  let d := (40 * (m + 1) + 62) + (40 * (m + 1) + 62)
  obtain ⟨N₁, h₁⟩ := lngC_line_scale C Cf (by dsimp [C]; positivity) hCf
  obtain ⟨N₂, h₂⟩ := tube_xT_small (pad / 4) (by positivity)
  obtain ⟨N₃, h₃⟩ := fo2_logScale_ge (d : ℝ)
  refine ⟨N₁ + N₂ + N₃, ?_⟩
  intro f hf φ hφ N hlarge hN t₀ ht
  let H := sc xT N
  let V := sc (-7 / 100) N
  let r := sc (-31 / 100) N
  let ε := sc (-1) N
  have hH : 0 < H := by dsimp [H, sc]; positivity
  have hV : 0 ≤ V := by dsimp [V, sc]; positivity
  have hr : 0 < r := by dsimp [r, sc]; positivity
  have hHpad : 2 * H < pad := by linarith [h₂ N (by omega)]
  obtain ⟨hrV, hmass, hscales⟩ := h₁ N (by omega) hN
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν, hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  let _ : IsProbabilityMeasure ν := hν
  let Γ := lngA_centre_grid N (m + 1)
  let A (σ : ↥Γ × ↥Γ) := lngA_line σ.1.1 (H • σ.2.1.1, σ.2.1.2) H r V
  have hcard : Fintype.card (↥Γ × ↥Γ) ≤ (2 * N) ^ d := by
    rw [Fintype.card_prod, Fintype.card_coe]
    dsimp only [d]
    rw [pow_add]
    exact Nat.mul_le_mul (lngA_centre_card N (m + 1) hN) (lngA_centre_card N (m + 1) hN)
  have hA (σ : ↥Γ × ↥Γ) : (N : ℝ) * (ν (A σ)).toReal ≤ 1 :=
    (mul_le_mul_of_nonneg_left (lngA_line_mass hf ht σ.1.1 (H • σ.2.1.1, σ.2.1.2)
      H r V hH.le hr hV hrV) (Nat.cast_nonneg N)).trans hmass
  obtain ⟨G, hG, hcount⟩ := lngC_launch_one a ha hN hcard (by dsimp [d]; omega)
    (h₃ N (by omega)) ν A hA
  refine ⟨G, by rw [hprod N]; exact hG, ?_⟩
  intro Z hZ
  obtain ⟨O, hO, hcut⟩ := hcount Z hZ
  refine ⟨O, hO, ?_⟩
  intro P D hPm hκ hmc hPC hDφ hDt hDZ hOD z c hz hc U _
  obtain ⟨w, hw, hzw⟩ := lngA_line_round hN z (by simpa only [hPm] using hz)
  obtain ⟨q, hq, hcq⟩ := lngA_line_round hN c (by simpa only [hPm] using hc)
  let σ : ↥Γ × ↥Γ := (⟨w, hw⟩, ⟨q, hq⟩)
  let S := (live D.O fun _ => True).filter fun i =>
    Near D z (P.Lv N * sc (xT + xD) N) (P.Lv N * U) i ∧
    ‖Sparse.mark H 0 0 (D.γ 0 i) - c‖ ≤ P.Lv N * sc xVd N
  have hs (i : Fin N) (hi : i ∈ S) : i ∉ O ∧ Z i ∈ A σ := by
    obtain ⟨hi', hnear, hmark⟩ := Finset.mem_filter.mp hi
    have hiO : i ∉ D.O := by simpa only [live, Finset.mem_filter, Finset.mem_univ, true_and, and_true] using hi'
    refine ⟨fun ho => hiO (hOD ho), ?_⟩
    obtain ⟨u, hu, hpos, _⟩ := hnear
    have hpos' : ‖(ref φ t₀ u z).1 - (ref φ t₀ u (Z i)).1‖ ≤ P.Lv N * sc (xT + xD) N := by
      simpa only [Block.bar, hDφ, hDt, hDZ] using hpos
    have hlin := lngC_launch_linear hf hφ ht hHpad z (Z i) hu hpos'
    have hscale := hscales P hκ
    exact lngA_line_mem z w c q (Z i) H r V ε (P.Lv N * sc xVd N)
      (P.Lv N * sc (xT + xD) N + 8 * Cf * H ^ 2) hH hzw hcq hscale.1 hscale.2
      (by simpa only [hDZ] using hmark) u hu hlin
  have h := hcut σ S (fun i hi => (hs i hi).1) (fun i hi => (hs i hi).2)
  refine h.trans ?_
  unfold Pm.Lc
  have hlog := st_logScale_one hN
  exact mul_le_mul hPC (pow_le_pow_right₀ hlog hmc) (pow_nonneg (zero_le_one.trans hlog) _)
    ((by norm_num : (0 : ℝ) ≤ 17).trans hPC)

end ChaosF.Proofs
