module

public import RieszChaos.ProofsB.Cut.MixJetGrowth
public import RieszChaos.ProofsB.Mid.MidShiftMeasure

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal NNReal

/-- Common velocity translation of the two marks in a midpoint fibre.
The bound uses only the density ratio over the actual displacement. -/
theorem cut_mix_small_translation_fibre (D : CutTrial) {R δ : ℝ}

    (hJ : ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ z w : Phase,
      ‖w‖ ≤ R*(N:ℝ)^(-δ) → D.F N t (z+w) ≤ 2*D.F N t z)
    (hpos : ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z, 0 < D.F N t z) :
    ∀ᶠ N : ℕ in atTop, ∀ t ∈ profileTimeInterval D.T, ∀ x y w : Pos,
      ∀ a : Pos → Pos, LipschitzWith (1/2 : ℝ≥0) a →
      (∀ v, ‖a v‖ ≤ R*(N:ℝ)^(-δ)) → ∀ H : Pos → ℝ≥0∞, Measurable H →
      (∫⁻ v, H (v+a v) * ENNReal.ofReal (D.F N t (x,v)*D.F N t (y,v+w))) ≤
        32*(∫⁻ v, H v * ENNReal.ofReal (D.F N t (x,v)*D.F N t (y,v+w))) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),hJ] with N hN HJ
  intro t ht x y w a hA ha H hH
  let F := D.F N t
  let g := fun v : Pos => ENNReal.ofReal (F (x,v) * F (y,v+w))
  have hF := D.meas N hN t ht
  have hg : Measurable g :=
    ((hF.comp (measurable_const.prodMk measurable_id)).mul
      (hF.comp (measurable_const.prodMk (measurable_id.add measurable_const)))).ennreal_ofReal
  have hp := hpos N hN t ht
  have hr (u v : Pos) : F (u,v) ≤ 2*F (u,v+a v) := by
    have hnorm : ‖((0:Pos),-a v)‖ ≤ R*(N:ℝ)^(-δ) := by
      rw [Prod.norm_def,norm_zero,norm_neg,max_eq_right (norm_nonneg _)]
      exact ha v
    have he : ((u,v+a v):Phase) + ((0:Pos),-a v) = (u,v) := by
      ext <;> simp
    exact he ▸ HJ t ht (u,v+a v) (0,-a v) hnorm
  have hratio (v : Pos) : g v ≤ ENNReal.ofReal 4*g (v+a v) := by
    have hr₂ : F (y,v+w) ≤ 2*F (y,(v+a v)+w) := by
      have hnorm : ‖((0:Pos),-a v)‖ ≤ R*(N:ℝ)^(-δ) := by
        rw [Prod.norm_def,norm_zero,norm_neg,max_eq_right (norm_nonneg _)]
        exact ha v
      have he : ((y,(v+a v)+w):Phase) + ((0:Pos),-a v) = (y,v+w) := by
        apply Prod.ext
        · simp
        · change v+a v+w+-a v = v+w
          abel
      exact he ▸ HJ t ht (y,(v+a v)+w) (0,-a v) hnorm
    unfold g
    rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul (hr x v) hr₂ (hp _).le (mul_nonneg (by norm_num) (hp _).le)).trans_eq (by ring)
  have h := mid_near_identity_weighted a hA g H hg hH _ hratio
  rw [show (8:ℝ≥0∞)*ENNReal.ofReal 4 = 32 by norm_num] at h
  simpa [g,F] using h

end RieszChaos.ProofsB
