module

public import ChaosF.Section7.Proofs.PthRegularIntegral
public import ChaosF.Section7.Proofs.PthRegularFlow
public import ChaosF.Section7.Proofs.PthInnerTw

/-! # Integral estimate for a separated regular pair on the step -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set MeasureTheory

lemma pth_step_length_le {N : ℕ} (hN : 2 ≤ N) (L : Restart N)
    (hlevel : L.Outer ∨ L.InnerL) : L.I.h ≤ sch1 N := by
  have hbound := (pth_regular_flow_scales hN L hlevel).2.1
  rcases hlevel with ⟨hh, _, _, _⟩ | ⟨_, _, hl, _⟩
  · rw [hh]
  · simpa only [hl] using hbound

theorem pth_step_integral {F : Pred} {N : ℕ} (L : Restart N) (s : ℝ) (Z : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ) (hN : 2 ≤ N)
    (h : F.Setup s P Bs T pad Cf cf N) (hok : L.Ok F Λ) (i k : Fin N)
    {C E : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (f : ℝ → Pos)
    (hf : ∀ u ∈ Icc L.I.a L.I.b, ‖f u‖ ≤
      C * (L.I.h * E) * ((scRf N + ‖(F.rel s Z i k u).1‖) ^ 3)⁻¹) :
    L.ℓ * (charge N * ∫ u in L.I.a..L.I.b, ‖f u‖) ≤
      C * (L.Ltime * (F.Bw s Z (Icc F.α F.θ) i k * E)) := by
  obtain ⟨hh, hhℓ, _, _⟩ := pth_regular_flow_scales hN L hok.level
  have hℓ := hh.le.trans hhℓ
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn _
  let B := F.Bw s Z (Icc L.I.a L.I.b) i k
  have hsub : Icc L.I.a L.I.b ⊆ Icc F.α F.θ :=
    Icc_subset_Icc hok.start (hok.suffix.trans hok.stop)
  have hint := pth_regular_integral s Z P Bs T pad Cf cf hN h i k hok.order hsub hh.le f hf
  have hB : 0 ≤ B := guard_B_nonneg s Z _ i k hR hτ
  have hb := pth_inner_bw_mono F s Z P Bs T pad Cf cf h hR _ hsub i k
  have htime : L.ℓ * L.I.h / scTau N ≤ L.Ltime :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pth_step_length_le hN L hok.level) hℓ) hτ.le
  have htime₀ : 0 ≤ L.Ltime := (div_nonneg (mul_nonneg hℓ hh.le) hτ.le).trans htime
  calc
    _ ≤ (L.ℓ / L.I.h) * (C * (L.I.h ^ 2 / scTau N * (B * E))) := by
      have hm := mul_le_mul_of_nonneg_left hint (div_nonneg hℓ hh.le)
      convert hm using 1
      field_simp [hh.ne']
    _ = C * (L.ℓ * L.I.h / scTau N * (B * E)) := by
      field_simp [hh.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul htime (mul_le_mul_of_nonneg_right hb hE) (mul_nonneg hB hE) htime₀) hC

end ChaosF.Proofs
