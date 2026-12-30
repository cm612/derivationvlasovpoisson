module

public import RieszChaos.ProofsB.SoftReverse.Sdv3Alg
public import RieszChaos.ProofsB.SoftReverse.SdvaConj

/-! # Isometric identifications of the Lp spaces for the time reversal (prefix `sdv3_`, G3 input)

* `sdv3_norm_of_mp`: a composition operator `F ↦ F ∘ θ` with `θ` measure-preserving is isometric.
* `sdv3_Eflip`: the flip `F ↦ F ∘ sdyFlip` identifies `L²(ν)` with `L²(μa)` isometrically, when
  `sdyFlip` pushes each measure to the other.
* `sdv3_EI`: a pair `(J, I)` of mutually inverse isometries gives a linear isometry equivalence. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

lemma sdv3_norm_of_mp {μ μ' : Measure Phase} (θ : Phase → Phase) (hθ : MeasurePreserving θ μ μ')
    (J : Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ) (hJ : ∀ F : Lp ℝ 2 μ', J F =ᵐ[μ] (F : Phase → ℝ) ∘ θ)
    (F : Lp ℝ 2 μ') : ‖J F‖ = ‖F‖ := by
  have h : J F = Lp.compMeasurePreserving θ hθ F :=
    Lp.ext ((hJ F).trans (Lp.coeFn_compMeasurePreserving F hθ).symm)
  rw [h, Lp.norm_compMeasurePreserving]

/-- Two flips: `F ↦ F ∘ sdyFlip` followed by its inverse is the identity on `L²`. -/
lemma sdv3_flip_comp_flip {ν μa : Measure Phase} (hf : MeasurePreserving sdyFlip μa ν)
    (hf' : MeasurePreserving sdyFlip ν μa) (F : Lp ℝ 2 ν) :
    Lp.compMeasurePreserving sdyFlip hf' (Lp.compMeasurePreserving sdyFlip hf F) = F := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving sdyFlip hf F) hf',
    hf'.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving F hf)] with w h1 h2
  rw [h1, Function.comp_apply, h2, Function.comp_apply, sdy_flip_flip]

/-- The flip identifies `L²(ν)` with `L²(μa)` isometrically. -/
noncomputable def sdv3_Eflip {ν μa : Measure Phase} (hf : MeasurePreserving sdyFlip μa ν)
    (hf' : MeasurePreserving sdyFlip ν μa) : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μa :=
  sdv3_ofMaps (Lp.compMeasurePreservingₗᵢ ℝ sdyFlip hf).toContinuousLinearMap
    (Lp.compMeasurePreservingₗᵢ ℝ sdyFlip hf').toContinuousLinearMap
    (fun F => sdv3_flip_comp_flip hf hf' F)
    (fun G => sdv3_flip_comp_flip hf' hf G)
    (fun F => (Lp.compMeasurePreservingₗᵢ ℝ sdyFlip hf).norm_map F)

/-- The isometric identification of `L²(μ)` with `L²(μR)` given by a pair of mutually inverse
isometries `J : L²(μR) → L²(μ)` and `I : L²(μ) → L²(μR)`. -/
noncomputable def sdv3_EI {μ μR : Measure Phase} (J : Lp ℝ 2 μR →L[ℝ] Lp ℝ 2 μ)
    (I : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μR) (hJI : ∀ F : Lp ℝ 2 μ, J (I F) = F)
    (hIJ : ∀ G : Lp ℝ 2 μR, I (J G) = G) (hJiso : ∀ G : Lp ℝ 2 μR, ‖J G‖ = ‖G‖) :
    Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μR :=
  sdv3_ofMaps I J hJI hIJ (fun F => by rw [← hJiso (I F), hJI F])

end RieszChaos.ProofsB
