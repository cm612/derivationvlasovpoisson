module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.FlatCentring
public import RieszChaos.ProofsB.FlatVlasovFrame
public import RieszChaos.ProofsB.FlatRieszFlowPotential

/-!
# Basic data for the good event under the mixture law

Definitions and elementary consequences of `CutMixture`: the mixture weight
`η_N = min (1/2, N^{-2})`, the flat profile structure on the generating
density `g`, a uniform bounded-Lipschitz field for `g`, and the
measure-preserving characteristic flow (Lebesgue volume).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.ProofsB

open RieszChaos

/-- The mixture weight of `CutMixture.mixture`, kept as a definition. -/
noncomputable def mixEta (N : ℕ) : ℝ := min (1 / 2 : ℝ) ((N : ℝ) ^ (-2 : ℝ))

lemma mixEta_pos (N : ℕ) (hN : 1 ≤ N) : 0 < mixEta N := by
  unfold mixEta
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact lt_min (by norm_num) (Real.rpow_pos_of_pos hNpos _)

lemma mixEta_le_half (N : ℕ) : mixEta N ≤ (1 / 2 : ℝ) := min_le_left _ _

lemma mixEta_le_inv_sq (N : ℕ) : mixEta N ≤ (N : ℝ) ^ (-2 : ℝ) := min_le_right _ _

lemma one_sub_mixEta_pos (N : ℕ) : 0 < 1 - mixEta N := by
  linarith [mixEta_le_half N]

lemma one_sub_mixEta_ge_half (N : ℕ) : (1 / 2 : ℝ) ≤ 1 - mixEta N := by
  linarith [mixEta_le_half N]

/-- `CutMixture` plus positivity of `T` gives a `FlatProfile`. -/
theorem mixFlatProfile {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hT : 0 < T) (hMix : CutMixture α T g Φ F) : FlatProfile α T g where
  hT := hT
  nonnegative := hMix.nonnegative
  classical := hMix.classical
  schwartz := hMix.schwartz
  initial_mass_one := hMix.mass
  flat := hMix.flat

lemma mix_flat_value_decay {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hflat : FlatProfile α T g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      g t z ≤ C * (1 + phaseNormSq z) ^ (-4 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := FlatM4.schwartz_value_bound hflat
  refine ⟨C, hC0, fun t ht z => ?_⟩
  have h := hC t ht z
  rw [Real.norm_eq_abs, abs_of_nonneg (hflat.nonnegative t ht z)] at h
  exact h

/-- Uniform bounded-Lipschitz field for a `FlatProfile` with a Vlasov frame. -/
lemma mix_field_boundedLipschitz {α T : ℝ} {g : ℝ → Phase → ℝ}
    (hα : IsRieszExponent α) (hflat : FlatProfile α T g)
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T g Φ) :
    UniformBoundedLipschitzField α T g := by
  obtain ⟨C, hC0, hC⟩ := fc_field_bounded hflat hα hframe
  obtain ⟨K, hK⟩ := FlatM4.pr_G_lipschitz hα hflat
  refine ⟨⟨C, hC0, fun t ht z => ?_⟩, ⟨(K : ℝ), K.coe_nonneg, fun t ht z z' => ?_⟩⟩
  · simpa [position] using hC t ht (position z)
  · have h1 : FlatM4.pr_G α T g t = rieszField α g t := by
      funext x
      change rieszField α g (flowClamp T t) x = rieszField α g t x
      rw [flowClamp_eq_of_mem ht]
    have hpos : ‖position z - position z'‖ ≤ phaseDist z z' := by
      change ‖z.1 - z'.1‖ ≤ Real.sqrt (‖z.1 - z'.1‖ ^ 2 + ‖z.2 - z'.2‖ ^ 2)
      calc ‖z.1 - z'.1‖ = Real.sqrt (‖z.1 - z'.1‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z.2 - z'.2‖])
    have hL : dist (rieszField α g t (position z)) (rieszField α g t (position z')) ≤
        (K : ℝ) * dist (position z) (position z') := by
      have h := (hK t).dist_le_mul (position z) (position z')
      rw [h1] at h
      exact h
    rw [dist_eq_norm] at hL
    calc ‖rieszField α g t (position z) - rieszField α g t (position z')‖
        ≤ (K : ℝ) * ‖position z - position z'‖ := hL
      _ ≤ (K : ℝ) * phaseDist z z' :=
          mul_le_mul_of_nonneg_left hpos K.coe_nonneg


/-- The mixture component `G` of `CutMixture`, bundled with its properties. -/
structure MixGData (T : ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (F : ℕ → ℝ → Phase → ℝ) (G : Phase → ℝ) : Prop where
  pos : ∀ z : Phase, 0 < G z
  contDiff : ContDiff ℝ (⊤ : ℕ∞) G
  integrable : Integrable G (volume : Measure Phase)
  mass : (∫ z : Phase, G z) = 1
  schwartz : ∀ n k : ℕ, ∃ C : ℝ, ∀ z : Phase,
    (1 + ‖z‖) ^ k * ‖iteratedFDeriv ℝ n G z‖ ≤ C
  deriv_le : ∀ n : ℕ, ∃ C : ℝ, ∀ z : Phase,
    ‖iteratedFDeriv ℝ n G z‖ ≤ C * G z
  g_le_sq : ∃ C : ℝ, ∀ z : Phase, g 0 z ≤ C * G z ^ 2
  F_eq : ∀ (N : ℕ) (t : ℝ) (z : Phase), t ∈ profileTimeInterval T →
    F N t z = (1 - mixEta N) * g t z + mixEta N * G (Φ 0 t z)

theorem mixGData_of_cutMixture {α T : ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {F : ℕ → ℝ → Phase → ℝ}
    (hMix : CutMixture α T g Φ F) :
    ∃ G : Phase → ℝ, MixGData T g Φ F G := by
  rcases hMix.mixture with ⟨G, hpos, hcd, hint, hmass, hsch, hderiv, hg2, hFeq⟩
  refine ⟨G, ?_⟩
  refine
    { pos := hpos, contDiff := hcd, integrable := hint, mass := hmass,
      schwartz := hsch, deriv_le := hderiv, g_le_sq := hg2, F_eq := ?_ }
  intro N t z ht
  simpa only [mixEta] using hFeq N t z ht
end RieszChaos.ProofsB
