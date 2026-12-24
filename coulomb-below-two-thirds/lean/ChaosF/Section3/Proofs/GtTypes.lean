module

public import ChaosF.Section3.GroupsDefs

/-! # The general one-mark test (`GtTypes`)

`GTest` is a one-mark test: a launch phase `z`, a time slab `[s, s + l]`, a spatial radius `B`
and a velocity radius `U`. The hit set `gS` collects the phases that meet the reference path of `z`
in the slab, and `gV` restricts it to a velocity ball. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3

/-- A one-mark test: launch phase, slab start and length, spatial radius, velocity radius. -/
structure GTest where
  z : Phase
  s : ℝ
  l : ℝ
  B : ℝ
  U : ℝ

/-- The hit set of a test at velocity multiplier `K`: the phases `y` whose reference path stays
within `B` in position and `K * U` in velocity of that of `g.z`, at some time of the slab. -/
def gS (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (g : GTest) (K : ℝ) : Set Phase :=
  {y | ∃ u ∈ Icc g.s (g.s + g.l), ‖(ref φ t₀ u g.z).1 - (ref φ t₀ u y).1‖ ≤ g.B ∧
    ‖(ref φ t₀ u g.z).2 - (ref φ t₀ u y).2‖ ≤ K * g.U}

/-- The hit set restricted to the velocity ball of radius `R` about `v`. -/
def gV (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (g : GTest) (K : ℝ) (v : Pos) (R : ℝ) : Set Phase :=
  gS φ t₀ g K ∩ {y | ‖y.2 - v‖ ≤ R}

lemma gS_mono (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (g : GTest) (hU : 0 ≤ g.U) {K K' : ℝ}
    (hK : K ≤ K') : gS φ t₀ g K ⊆ gS φ t₀ g K' := by
  rintro y ⟨u, hu, h1, h2⟩
  exact ⟨u, hu, h1, h2.trans (mul_le_mul_of_nonneg_right hK hU)⟩

lemma gV_subset (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (g : GTest) (K : ℝ) (v : Pos) (R : ℝ) :
    gV φ t₀ g K v R ⊆ gS φ t₀ g K := fun _ hy => hy.1

lemma gV_mono_R (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (g : GTest) (K : ℝ) (v : Pos) {R R' : ℝ}
    (hR : R ≤ R') : gV φ t₀ g K v R ⊆ gV φ t₀ g K v R' :=
  fun _ hy => ⟨hy.1, hy.2.trans hR⟩

end ChaosF.Proofs
