module
public import RieszChaos.ProofsB.InfoData.AffinityPullback

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory

/-- The sole remaining analytic step in the affinity modulus:
an L¹ time-Lipschitz estimate for the reference density composed
with the Newton flow, before taking square roots. -/
def W1AffinityTransportL1 (T : ℝ) (x : FixedDatumRaw) (choice : FixedQChoice) : Prop :=
  ∃ B : ℝ,0≤B ∧ ∀ N : ℕ,1≤N→∀ t u : ℝ,
    t∈fixedTimeInterval T→u∈fixedTimeInterval T→
    ∫ Z : Config N, |productDensity (fixedQ choice (fixedDatumProfile x) N t) (fixedDatumFlows x N t Z)-
      productDensity (fixedQ choice (fixedDatumProfile x) N u) (fixedDatumFlows x N u Z)|≤B*N*|t-u|

/-- Reduction with the exact frozen conclusion. No regularity beyond
the frozen datum is imposed except for the explicitly named analytic
L¹ estimate, proved as `w1_fixed_affinity_transport`. -/
theorem w1_fixed_affinity_modulus_of_transport {T : ℝ} (x : FixedDatumRaw)
    (hx : IsFiniteFixedDatum 1 T x) (choice : FixedQChoice)
    (htransport : W1AffinityTransportL1 T x choice) :
    ∃ C_aff : ℝ, 0 ≤ C_aff ∧
      ∀ N : ℕ, 1 ≤ N → ∀ t u : ℝ,
        t ∈ fixedTimeInterval T → u ∈ fixedTimeInterval T →
        |fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) t -
            fixedAffinity N choice (fixedDatumFlows x N) (fixedDatumProfile x) u| ≤
          C_aff * Real.sqrt ((N : ℝ) * |t - u|) := by
  obtain ⟨B,hB,hL⟩ := htransport
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,?_⟩
  intro N hN t u ht hu
  let f := fixedDatumProfile x
  let S := fixedDatumFlows x N
  let μ := (volume : Measure (Config N))
  let p := fun Z : Config N=>productDensity (f 0) Z
  let q := fun s : ℝ=>fixedQ choice f N s
  let Q := fun s Z=>productDensity (q s) (S s Z)
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hx.hT.le⟩
  have hf0 : Measurable (f 0) := (hx.contDiff_time 0 h0).continuous.measurable
  have hn0 : ∀ z,0≤f 0 z := fun z=>(hx.positive 0 h0 z).le
  have hq (s : ℝ) (hs : s∈fixedTimeInterval T) : Measurable (q s) := by
    cases choice
    · exact (hx.contDiff_time s hs).continuous.measurable
    · exact (measurable_const.mul (hx.contDiff_time s hs).continuous.measurable).add
        (measurable_const.mul fixedW_measurable)
  have hqn (s : ℝ) (hs : s∈fixedTimeInterval T) : ∀ z,0≤q s z :=
    fixedQ_nonneg choice (fun z=>(hx.positive s hs z).le)
  have hpm : Measurable p := Finset.measurable_prod _ fun i _=>hf0.comp (measurable_pi_apply i)
  have hpn : ∀ Z,0≤p Z := productDensity_nonneg hn0
  haveI : IsProbabilityMeasure (μ.withDensity (fun Z=>ENNReal.ofReal (p Z))) := by
    rw [←initialProductLaw_eq_withDensity_productDensity hf0 hn0]
    change IsProbabilityMeasure (initialProductLaw (fixedDatumProfile x 0) N)
    rw [hx.initial_eq]
    exact hx.toFixedDatumCore.initialProductLaw_isProbability N
  have hP := w1_affinity_density_mass μ p hpm hpn
  have hQ (s : ℝ) (hs : s∈fixedTimeInterval T) : Integrable (Q s) μ := by
    let G := fun Z : Config N=>productDensity (q s) Z
    have hm : Measurable G := Finset.measurable_prod _ fun i _=>(hq s hs).comp (measurable_pi_apply i)
    have hn : ∀ Z,0≤G Z := productDensity_nonneg (hqn s hs)
    haveI : IsProbabilityMeasure (μ.withDensity (fun Z=>ENNReal.ofReal (G Z))) := by
      rw [←initialProductLaw_eq_withDensity_productDensity (hq s hs) (hqn s hs)]
      exact hx.toFixedDatumCore.referenceLaw_isProbability choice N hs
    exact (hx.flows N).volume_preserving_global s |>.integrable_comp_of_integrable
      (w1_affinity_density_mass μ G hm hn).1
  rw [w1_affinity_pullback x hx choice N t ht,w1_affinity_pullback x hx choice N u hu]
  calc
    _ ≤ Real.sqrt (∫ Z,|Q t Z-Q u Z| ∂μ) :=
      w1_affinity_integral_modulus μ p (Q t) (Q u) hpn
        (fun Z=>productDensity_nonneg (hqn t ht) _) (fun Z=>productDensity_nonneg (hqn u hu) _)
        hP.1 (hQ t ht) (hQ u hu) hP.2
    _ ≤ Real.sqrt (B*((N:ℝ)*|t-u|)) := Real.sqrt_le_sqrt ((hL N hN t u ht hu).trans_eq (by ring))
    _ = _ := Real.sqrt_mul hB _

end RieszChaos.ProofsB
