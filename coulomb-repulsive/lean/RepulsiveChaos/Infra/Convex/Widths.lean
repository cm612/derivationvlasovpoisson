module
public import RepulsiveChaos.Infra.Convex.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # X5: determinant times volume is at most the product of the widths along the rows -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof
open MeasureTheory Set

/-- The image of `K` under `x ↦ (⟨y i, x⟩)_i` lies in a box whose sides are the widths. -/
theorem determinant_widths {d : ℕ} (K : Set (Space d)) (hK : IsCompact K)
    (_hK' : K.Nonempty) (y : Fin d → Space d) :
    ENNReal.ofReal |Matrix.det (fun i j => y i j : Matrix (Fin d) (Fin d) ℝ)| *
      volume K ≤ ENNReal.ofReal (∏ i, width K (y i)) := by
  set A : Matrix (Fin d) (Fin d) ℝ := fun i j => y i j with hA
  set K' : Set (Fin d → ℝ) := (WithLp.ofLp : Space d → Fin d → ℝ) '' K with hK'def
  have hvol : volume K' = volume K := by
    have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).symm
    have h2 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage_equiv K'
    rw [← h2]
    congr 1
    ext x
    simp only [hK'def, mem_preimage, mem_image]
    constructor
    · rintro ⟨z, hz, hzx⟩
      have : z = x := by
        apply (WithLp.ofLp_injective 2)
        simpa using hzx
      exact this ▸ hz
    · intro hx
      exact ⟨x, hx, by simp⟩
  have himg := Measure.addHaar_image_linearMap (volume : Measure (Fin d → ℝ)) (Matrix.toLin' A) K'
  rw [LinearMap.det_toLin'] at himg
  rw [← hvol, ← himg]
  have hc : ∀ i, ContinuousOn (fun x : Space d => inner ℝ x (y i)) K := fun i =>
    (continuous_id.inner continuous_const).continuousOn
  have hmin : ∀ i, ∃ a ∈ K, ∀ x ∈ K, inner ℝ a (y i) ≤ inner ℝ x (y i) := fun i =>
    (hK.exists_isMinOn _hK' (hc i)).imp fun a ha => ⟨ha.1, fun x hx => ha.2 hx⟩
  have hmax : ∀ i, ∃ b ∈ K, ∀ x ∈ K, inner ℝ x (y i) ≤ inner ℝ b (y i) := fun i =>
    (hK.exists_isMaxOn _hK' (hc i)).imp fun a ha => ⟨ha.1, fun x hx => ha.2 hx⟩
  choose a haK ha using hmin
  choose b hbK hb using hmax
  have hw : ∀ i, inner ℝ (b i) (y i) - inner ℝ (a i) (y i) ≤ width K (y i) := by
    intro i
    refine le_csSup ⟨inner ℝ (b i) (y i) - inner ℝ (a i) (y i), ?_⟩
      ⟨b i, hbK i, a i, haK i, (inner_sub_left _ _ _).symm⟩
    rintro r ⟨ξ, hξ, ζ, hζ, rfl⟩
    rw [inner_sub_left]
    exact sub_le_sub (hb i ξ hξ) (ha i ζ hζ)
  have h0 : ∀ i, 0 ≤ inner ℝ (b i) (y i) - inner ℝ (a i) (y i) := fun i =>
    sub_nonneg.2 (hb i _ (haK i))
  have hsub : (Matrix.toLin' A) '' K' ⊆
      Icc (fun i => inner ℝ (a i) (y i)) (fun i => inner ℝ (b i) (y i)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hx' : ∀ i, (Matrix.toLin' A) (WithLp.ofLp x) i = inner ℝ x (y i) := by
      intro i
      rw [Matrix.toLin'_apply, PiLp.inner_apply]
      simp [Matrix.mulVec, dotProduct, hA]
    exact ⟨fun i => by rw [hx' i]; exact ha i x hx, fun i => by rw [hx' i]; exact hb i x hx⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i]
  exact ENNReal.ofReal_le_ofReal (by
    gcongr with i _
    · exact fun i _ => h0 i
    · exact hw i)

end RepulsiveChaos.ConvexProof
