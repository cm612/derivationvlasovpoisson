module

public import ChaosF.Section3.Proofs.VisitOne
public import ChaosF.Section4.Proofs.TestedProb

/-! # A time mesh for the centred far-row tests -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- A grid with spacing (N^{-10}), clamped at its right endpoint. -/
theorem out_mesh_cover {N : ℕ} (hN : 2 ≤ N) {l r : ℝ} (hlr : l ≤ r) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ (r - l + 2) * (N : ℝ) ^ (10 : ℕ) ∧
      (∀ s ∈ S, s ∈ Icc l r) ∧
      ∀ u ∈ Icc l r, ∃ s ∈ S, |u - s| ≤ (N : ℝ) ^ (-10 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  let σ := (N : ℝ) ^ (-10 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hNpos _
  let m := ⌈(r - l) / σ⌉₊
  let node := fun j : ℕ => min r (l + (j : ℝ) * σ)
  let S := (Finset.range (m + 1)).image node
  refine ⟨S, ?_, ?_, ?_⟩
  · have hcard : S.card ≤ m + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have hm : (m : ℝ) < (r - l) / σ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlr) hσ.le)
    have hσinv : (r - l) / σ = (r - l) * (N : ℝ) ^ (10 : ℕ) := by
      dsimp only [σ]
      rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hNpos.le, Real.rpow_natCast, div_inv_eq_mul]
    have hn10 : 1 ≤ (N : ℝ) ^ (10 : ℕ) := one_le_pow₀ hN1
    have hcardReal : (S.card : ℝ) ≤ m + 1 := by exact_mod_cast hcard
    rw [hσinv] at hm
    linarith
  · intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨le_min hlr (le_add_of_nonneg_right (by positivity : 0 ≤ (j : ℝ) * σ)),
      min_le_left _ _⟩
  · intro u hu
    obtain ⟨j, hj, huj, hju⟩ :=
      vp_mesh_index l (r - l) σ u hσ hu.1 (by linarith [hu.2])
    refine ⟨node j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, ?_⟩
    have hleft : u ≤ node j := le_min hu.2 huj
    have hright : node j ≤ u + σ := (min_le_right _ _).trans hju
    change |u - node j| ≤ σ
    rw [abs_of_nonpos (sub_nonpos.mpr hleft)]
    linarith

/-- The confidence margin of one likelihood scale pays for a polynomial number of tests
pulled back along measure-preserving maps from the launch law. -/
theorem out_mesh_good (a : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ S : Finset ℝ,
      (S.card : ℝ) ≤ (N : ℝ) ^ m →
      ∀ (μ : Measure (Config N)) (ν : ℝ → Measure (Config N))
        (F : ℝ → Config N → Config N) (G : ℝ → Set (Config N)),
        (∀ s ∈ S, MeasurePreserving (F s) μ (ν s)) →
        (∀ s ∈ S, SampleGood (a + 1) 1 (ν s) (G s)) →
        ∃ H : Set (Config N), SampleGood a 1 μ H ∧
          ∀ Z ∈ H, ∀ s ∈ S, F s Z ∈ G s := by
  obtain ⟨N₀, hN₀⟩ := polynomial_paid_by_confidence m 1 one_pos
  refine ⟨N₀, ?_⟩
  intro N hN S hcard μ ν F G hF hG
  let A := fun s => F s ⁻¹' G s
  let H := ⋂ s ∈ S, A s
  have hAm (s : ℝ) (hs : s ∈ S) : MeasurableSet (A s) :=
    (hG s hs).1.preimage (hF s hs).measurable
  refine ⟨H, ⟨Finset.measurableSet_biInter S hAm, ?_⟩, ?_⟩
  · have hAc (s : ℝ) (hs : s ∈ S) :
        μ (A s)ᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 1) * likelihoodScale N)) := by
      change μ (F s ⁻¹' G s)ᶜ ≤ _
      rw [← Set.preimage_compl, (hF s hs).measure_preimage (hG s hs).1.compl.nullMeasurableSet]
      simpa only [one_mul] using (hG s hs).2
    dsimp only [H]
    rw [Set.compl_iInter₂, one_mul]
    calc
      _ ≤ ∑ s ∈ S, μ (A s)ᶜ := measure_biUnion_finset_le S _
      _ ≤ ∑ _s ∈ S, ENNReal.ofReal (Real.exp (-(a + 1) * likelihoodScale N)) :=
        Finset.sum_le_sum hAc
      _ = ENNReal.ofReal ((S.card : ℝ) * Real.exp (-(a + 1) * likelihoodScale N)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp (likelihoodScale N) *
          Real.exp (-(a + 1) * likelihoodScale N)) := by
        apply ENNReal.ofReal_le_ofReal
        have hcard' : (S.card : ℝ) ≤ Real.exp (likelihoodScale N) :=
          hcard.trans (by simpa only [one_mul] using hN₀ N hN)
        exact mul_le_mul_of_nonneg_right hcard' (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 2; ring
  · intro Z hZ s hs
    exact Set.mem_iInter₂.mp hZ s hs

/-- A quantitative time modulus transfers a bound at the grid points to the interval. -/
theorem out_mesh_interpolate {V : Type*} [NormedAddCommGroup V]
    {N : ℕ} {l r L K : ℝ} (hL : 0 ≤ L) (S : Finset ℝ) (R : ℝ → V)
    (hS : ∀ s ∈ S, s ∈ Icc l r)
    (hcover : ∀ u ∈ Icc l r, ∃ s ∈ S, |u - s| ≤ (N : ℝ) ^ (-10 : ℝ))
    (hmod : ∀ u ∈ Icc l r, ∀ s ∈ Icc l r, ‖R u - R s‖ ≤ L * |u - s|)
    (hgrid : ∀ s ∈ S, ‖R s‖ ≤ K) :
    ∀ u ∈ Icc l r, ‖R u‖ ≤ K + L * (N : ℝ) ^ (-10 : ℝ) := by
  intro u hu
  obtain ⟨s, hs, hdist⟩ := hcover u hu
  calc
    ‖R u‖ = ‖(R u - R s) + R s‖ := by rw [sub_add_cancel]
    _ ≤ ‖R u - R s‖ + ‖R s‖ := norm_add_le _ _
    _ ≤ L * (N : ℝ) ^ (-10 : ℝ) + K :=
      add_le_add ((hmod u hu s (hS s hs)).trans (mul_le_mul_of_nonneg_left hdist hL))
        (hgrid s hs)
    _ = _ := add_comm _ _

end ChaosF.Proofs
