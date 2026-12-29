module

public import RieszChaos.ProofsB.VarSup.LocalIntegrability
public import RieszChaos.ProofsB.VarSup.LocalPairing
public import RieszChaos.ProofsB.VarSup.LocalCentring
public import RieszChaos.ProofsB.VarSup.EncounterLp
public import RieszChaos.ProofsB.VarSup.EncounterEntry
public import RieszChaos.ProofsB.VarSup.EncounterPairs

/-! # Physical encounters give large centred operator entries -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Metric Set
open scoped ENNReal

variable {α κ L H E S : ℝ} {f : ℝ → Phase → ℝ}

/-- The constants in both log-density derivatives cancel under the
integrated generator. The remaining entry uses the positive raw bumps. -/
theorem varSup_local_entry [IsFiniteMeasure (vlasovMeasure f 0)]
    (hf : VarSupLocal α κ L H E S f) (D : LinearisedPropagatorData α κ f)
    {t : ℝ} (ht : t ∈ profileTimeInterval κ)
    {R : ℝ≥0∞} (hR : ∀ s ∈ Icc 0 t,
      VarSupUniform (vlasovMeasure f 0) (varSupGenerator α κ f D.Φ s) R)
    (m : ℕ) (x y : Phase) :
    inner ℝ (varSupBumpLp (vlasovMeasure f 0) m x)
        (J_t D.Tfam t (varSupBumpLp (vlasovMeasure f 0) m y)) =
      ∫ p : Phase × Phase, J_kernel (pulledBackKernel α f D.Φ) t p.1 p.2 *
        varSupBumpAt m y p.2 * varSupBumpAt m x p.1
        ∂((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  unfold varSupBumpLp
  rw [varSup_local_centring D ht]
  refine varSup_J_test_pairing D ht ?_ (varSup_raw_coe _ m x) (varSup_raw_coe _ m y)
  have hb (a z : Phase) : ‖varSupBumpAt m a z‖ ≤ (m:ℝ)^3 := by
    rw [Real.norm_of_nonneg (varSup_bump_nonneg m a z)]
    exact varSup_bump_le m a z
  exact ((varSup_local_integrable hf D ht hR).mul_bdd
    ((varSup_bump_contDiff m y).continuous.comp continuous_snd.snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hb y p.2.2)).mul_bdd
    ((varSup_bump_contDiff m x).continuous.comp continuous_snd.fst).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hb x p.2.1)

/-- One scale of actual centred entries, with uniform constants across
all profiles, meshes and times on the observation slab. -/
theorem varSup_local_entries (hα : 2 < α ∧ α < 3)
    (d : VarSupDirections) (B c F T : ℝ) (hB : 1 ≤ B)
    (hc : 0 < c) (hF : 0 < F) (hT : 0 < T) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ m₀ : ℕ,
    ∀ m : ℕ, m₀ ≤ m → 1 ≤ m → ∀ C : Finset Phase,
    (∀ x ∈ C, x ∈ closedBall (0 : Phase) (2*10+4)) →
    (∀ p : Phase, ‖p‖ ≤ 10 → ∃ x ∈ C, dist p x ≤ 1/(m:ℝ)) →
    ∀ {κ L H E S t : ℝ} {f : ℝ → Phase → ℝ} [IsFiniteMeasure (vlasovMeasure f 0)]
      (D : LinearisedPropagatorData α κ f),
    VarSupLocal α κ L H E S f → T/2 ≤ t → t ∈ profileTimeInterval κ →
    VarSupWindow d α t E S B c F f D.Φ →
    (∀ z ∈ closedBall (0 : Phase) (2*10+5), c ≤ f 0 z) →
    ∀ {R : ℝ≥0∞}, (∀ s ∈ Icc 0 t,
      VarSupUniform (vlasovMeasure f 0) (varSupGenerator α κ f D.Φ s) R) →
    ∃ s : Finset (Phase × Phase), s ⊆ C ×ˢ C ∧ a*(m:ℝ)^10 ≤ s.card ∧
      ∀ p ∈ s, b*(m:ℝ)^(α-7) ≤ inner ℝ (varSupBumpLp (vlasovMeasure f 0) m p.1)
        (J_t D.Tfam t (varSupBumpLp (vlasovMeasure f 0) m p.2)) := by
  obtain ⟨a,b,ha,hb,m₀,h⟩ := varSup_crossing_pairs hα d B c F T hB hc hF hT
  have hw := varSupW_pos
  refine ⟨a, b*(c*varSupW^2/4^6)^2,ha,by positivity,m₀,?_⟩
  intro m hm₀ hm C hC hcov κ L H E S t f inst D hf ht ht' hwin hlow R hR
  obtain ⟨s,hs,hs',hsb⟩ := h m hm₀ hm C hC hcov ht hwin
  refine ⟨s,hs,hs',?_⟩
  intro p hp
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (hs hp)
  rw [varSup_local_entry hf D ht' hR]
  exact varSup_entry_lower hm hb hc hlow (hC _ hx) (hC _ hy)
    (J_kernel (pulledBackKernel α f D.Φ) t) (varSup_local_J_integrable hf D ht' hR) (hsb p hp)

end RieszChaos.ProofsB
