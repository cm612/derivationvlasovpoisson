module

public import ChaosF.Section7.Proofs.OutAffineSystem
public import ChaosF.Section7.Proofs.OutAffineMulti
public import ChaosF.Section7.Proofs.OutAffineDrift
public import ChaosF.Section7.Proofs.OutAffineGeom
public import ChaosF.Section7.Proofs.OutAffinePeak

/-! # The convex size profile of a subsystem around its affine path -/

@[expose] public section

namespace ChaosF.Proofs

open Set

theorem out_affine_profile {n : ℕ} {CK C₀ q d h M a b : ℝ} {K : Pos → Pos}
    {X V F : ℝ → Fin n → Pos} (hs : out_affine_System CK C₀ K q d h M a b X V F)
    (hn : 0 < n) (hC : 0 < C₀) {D : ℝ} (hd : 2 * d ≤ D) (hD : 4 * (C₀ * d) ≤ D) :
    ∃ (y w : Pos) (p : Fin 6 → Fin n → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ j, out_affine_RankData a b (p j)) ∧ ContinuousOn f (Icc a b) ∧ ConvexOn ℝ (Icc a b) f ∧
      (∀ t ∈ Icc a b, f t ≤ M * D) ∧
      (∀ t ∈ Icc a b, f t ≤ D → ∀ i, ‖X t i - (y + (t - a) • w)‖ ≤ 3 * D) ∧
      ∀ R ≥ D, ∀ t ∈ Icc a b, f t ∈ Icc R (2 * R) →
        (∀ j, ∃ i, p j i t ≤ R / 2) ∧ (∃ j i, R ≤ p j i t) ∧
          (∀ j i, |p j i t| ≤ 7 * R) ∧ ∀ j i k, p j i t - p j k t ≤ ‖X t i - X t k‖ := by
  obtain ⟨e, he, hax⟩ := out_affine_axis
  obtain ⟨y, w, hDr⟩ := out_affine_drift hn q hs.hq K hs.radial hs.hab X V F hs.deriv hs.ext
    hC hs.hd hs.hh hs.len hs.cost
  let p := fun j => out_affine_proj X F a y w (e j)
  have hp (j : Fin 6) : out_affine_RankData a b (p j) := by
    obtain ⟨hc, hr⟩ := out_affine_shift q hs.hq K hs.radial hs.hab X V F hs.deriv hs.ext
      (e j) (he j) y w
    exact ⟨hc, hr⟩
  obtain ⟨f, hf, hconv, hpeak⟩ := out_affine_peak hn p hp
  have hD₀ : 0 ≤ D := (mul_nonneg (by norm_num) hs.hd.le).trans hd
  have hsize : M * d + 2 * (C₀ * d) ≤ M * D := by
    have hM : 0 ≤ M := (by norm_num : (0 : ℝ) ≤ 3).trans hs.hM
    have hMD : D ≤ M * D := le_mul_of_one_le_left hD₀ ((by norm_num : (1 : ℝ) ≤ 3).trans hs.hM)
    have h := mul_le_mul_of_nonneg_left hd hM
    linarith only [hMD, h, hD]
  have hg (t : ℝ) (ht : t ∈ Icc a b) :=
    out_affine_geom hn X F a t y w e he hax (hDr t ht).1 (hDr t ht).2 (hs.diam t ht)
  refine ⟨y, w, p, f, hp, hf, hconv, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, i, hi⟩ := (hpeak t ht).2
    rw [hi]
    exact ((hg t ht).2.1 j i).trans hsize
  · intro t ht hft i
    exact ((hg t ht).2.2.1 D hD₀ (fun j k => ((hpeak t ht).1 j k).trans hft) i).1
  · intro R hR t ht hft
    have hR₀ := hD₀.trans hR
    obtain ⟨hsmall, _, hbound, hdiff⟩ := hg t ht
    refine ⟨?_, ?_, ?_, hdiff⟩
    · intro j
      obtain ⟨i, hi⟩ := hsmall j
      exact ⟨i, hi.trans (by linarith)⟩
    · obtain ⟨j, i, heq⟩ := (hpeak t ht).2
      exact ⟨j, i, heq ▸ hft.1⟩
    · intro j i
      have hb := (hbound (2 * R) (by positivity) (fun j i => ((hpeak t ht).1 j i).trans hft.2) i).2 j
      exact hb.trans (by linarith)

end ChaosF.Proofs
