module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrSparseSections
public import ChaosF.Section7.Proofs.ArrTubeMass

/-! # Mean of a coarse pair with a third-mark tube visit -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

theorem arr_sparse_mean (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (s b T' : ℝ),
      n ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ y u : ℝ, scRf N ≤ y → y ≤ scTau N → y / scTau N ≤ u → u ≤ 16 * logScale N ^ 2 →
      ∀ V : Set Phase, MeasurableSet V →
      (Measure.pi fun _ : Fin 3 => RepulsiveChaos.markLaw F.E.f s)
        (arr_probe_coarse N (n:=1) F s b T' (fun w => w 2 ∈ V ∧
          (∃ t ∈ Icc F.α F.θ, ‖(F.E.φ t s (w 0) - F.E.φ t s (w 2)).1‖ ≤ y ∧
            ‖(F.E.φ t s (w 0) - F.E.φ t s (w 2)).2‖ ≤ u) ∧
          ‖(F.E.φ F.α s (w 0) - F.E.φ F.α s (w 1)).2‖ ≤ 8 * logScale N ^ 2)) ≤
      ENNReal.ofReal (C * logScale N ^ 4 * scTau N * scRf N ^ 2 *
        (scTau N * y ^ 2 * min 1 (u ^ 4))) * RepulsiveChaos.markLaw F.E.f s V := by
  obtain ⟨D, hD, n₁, htube⟩ := arr_tube_mass P Bs T pad Cf cf
  obtain ⟨n₂, hsc⟩ := pth_work_scales Cf
  refine ⟨400 * D ^ 2, by positivity, n₁+n₂, ?_⟩
  intro F N s b T' hn h y u hy hy' hyu hu V hV
  let μ := RepulsiveChaos.markLaw F.E.f s
  let l := logScale N
  let r := 20 * scRf N
  let U := 16 * l ^ 2
  have hL : 1 ≤ l := st_logScale_one h.two
  have hL₂ : 1 ≤ l ^ 2 := one_le_pow₀ hL
  have hNp : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hN₀ := zero_lt_one.trans_le hNp
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN₀ _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN₀ _
  have hCf := h.env.data.C_pos
  have hsum := (hsc N (by omega) h.two).1
  have hB₁ : scBf N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNp (by norm_num [eta])
  have hRat : 0 ≤ scRf N / scTau N := by positivity
  have hCfτ : 0 ≤ Cf * scTau N := by positivity
  have hvel : 2 * Cf * scTau N ≤ 1 := by linarith
  have hrτ : r / scTau N ≤ 1 := by dsimp [r]; rw [mul_div_assoc]; linarith
  have hr' : r ≤ scTau N := (div_le_one hτ).mp hrτ
  have hrU : r / scTau N ≤ U := hrτ.trans (by dsimp [U]; linarith)
  obtain ⟨E₁, h₁, hcover₁, hmass₁⟩ := htube F N s (by omega) h r U
    (by dsimp [r]; positivity) hr' hrU le_rfl
  obtain ⟨E₂, h₂, hcover₂, hmass₂⟩ := htube F N s (by omega) h y u
    (hR.trans_le hy) hy' hyu hu
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have : IsProbabilityMeasure μ := (dns_markLaw_facts h.env.data.toDensData s hs).1
  let A := D * l ^ 2 * scTau N * r ^ 2
  let B := D * l ^ 2 * scTau N * y ^ 2 * min 1 (u ^ 4)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hma (x : Phase) : μ (Prod.mk x ⁻¹' E₁) ≤ ENNReal.ofReal A :=
    (hmass₁ x).trans (ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_right hA (min_le_left _ _)))
  have hmb (x : Phase) : μ (Prod.mk x ⁻¹' E₂) ≤ ENNReal.ofReal B := hmass₂ x
  refine (measure_mono ?_).trans
    ((arr_sparse_sections μ E₁ E₂ h₁ h₂ V hV _ _ hma hmb).trans_eq ?_)
  · rintro w ⟨⟨hw, ⟨t₂, ht₂, hx₂, hv₂⟩, hspd⟩, _, t, ht, _, _, hx⟩
    refine ⟨hcover₁ _ _ ⟨t, ht, hx, ?_⟩, hcover₂ _ _ ⟨t₂, ht₂, ?_, ?_⟩, hw⟩
    · let a := (F.E.φ t s (w 0)-F.E.φ t s (w 1)).2
      let a₀ := (F.E.φ F.α s (w 0)-F.E.φ F.α s (w 1)).2
      have hd := arr_visit_velocity s P Bs T pad Cf cf h (w 0) (w 1) t ht
      change ‖a-a₀‖ ≤ 2*Cf*scTau N at hd
      change ‖a₀‖ ≤ 8*l^2 at hspd
      change ‖a‖ ≤ U
      have htri := norm_sub_le (a-a₀) (-a₀)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
      exact htri.trans (by dsimp [U]; linarith)
    · simpa only [Prod.fst_sub, norm_sub_rev] using hx₂
    · simpa only [Prod.snd_sub, norm_sub_rev] using hv₂
  · rw [← ENNReal.ofReal_mul hA]
    congr 2
    dsimp [A, B, r, l]
    ring

end ChaosF.Proofs
