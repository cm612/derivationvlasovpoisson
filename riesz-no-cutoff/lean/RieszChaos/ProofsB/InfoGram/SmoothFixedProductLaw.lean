module

public import RieszChaos.ProofsB.InfoGram.JointFixedEvent
public import RieszChaos.ProofsB.InfoGram.DistributionMean
public import RieszChaos.ProofsB.InfoGram.ProductDatum
public import RieszChaos.ProofsB.Dense.JointObservedAffinity
public import RieszChaos.ProofsB.VariantSub.GridBlockPosterior

/-! # The canonical fixed smooth profile ensemble is a genuine measurable law -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem fixed_smooth_canonical_law {A K R T : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (F : VariantCommonFrame A K χ)
    (hStab : VariantChartStabilityBudget K) (hT : 0<T) (hTF : T≤F.T)
    (S : ∀ N : ℕ,ℝ → Config N → Config N) (hS : ∀ N,IsRieszParticleFlow 2 (S N))
    {u : CbSmoothProfile} {V : Set CbSmoothProfile} {k : ℕ→ℕ} {r : ℕ→ℝ} {d : ℝ}
    (G : DenseLocalGridConstruction A R u V k r d) :
    let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (G.m j)}
    let X (p : DenseGridParams R G.m) : FixedDatumRaw :=
      (normalizedExpDensity (variantGridProfile G p),
        (F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl (variantGridProfile G p)).density,S)
    ∃ (L : FixedDataLaw T),
      (∀ n choice t,Measurable (fun p=>fixedAffinity n choice (S n) (fixedDatumProfile (X p)) t)) ∧
      ∀ (C d : ℝ),0<C → 0<d →
      (∀ᶠ N in atTop,∀ choice,∀ t ∈ fixedMidTimeInterval T,
        (∫⁻ p,ENNReal.ofReal (fixedAffinity N choice (S N) (fixedDatumProfile (X p)) t)
          ∂(Measure.infinitePi fun j=>uniformParameterMeasure (G.a j) (ell j)))
          ≤ ENNReal.ofReal (C*Real.exp (-(d*fixedLN N)))) →
      ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
        0<T ∧ 0<c ∧ 0<C ∧ 2≤N₀ ∧
        ∀ N,N₀≤N→∀ choice,
          fixedAveragedEventSupProbability L N choice (c*fixedLN N) ≤ C*Real.exp (-(c*fixedLN N)) := by
  intro ell X
  let f (p : DenseGridParams R G.m) := fixedDatumProfile (X p)
  have hC (p : DenseGridParams R G.m) := variant_frame_coulomb_smooth F S hS (variantGridProfile G p)
  have hData (p : DenseGridParams R G.m) : IsSmoothFixedDatum T (X p) :=
    variant_smooth_fixed_of_constant (variant_smooth_restrict hT hTF (hC p)) hS
  have hf (t : ℝ) : Measurable (fun p : DenseGridParams R G.m×Phase=>f p.1 t p.2) :=
    ((variant_frame_profile_continuity hχ F hStab (by norm_num : (1:ℝ)<2) le_rfl le_rfl t).comp
      (((variant_grid_profile_continuous G).comp continuous_fst).prodMk continuous_snd)).measurable
  have hp (p : DenseGridParams R G.m) (t : ℝ) (z : Phase) : 0<f p t z :=
    ((F.initial (variantGridProfile G p)).2.1 _)
  have hM₀ : Measurable (fun p=>fixedDatumInitial (X p)) := by
    apply measurable_pi_lambda
    intro z
    have h := (hf 0).comp (measurable_id.prodMk (measurable_const (a:=z)))
    have he : (fun p=>f p 0 z)=(fun p=>fixedDatumInitial (X p) z) := funext fun p=>
      congrFun (hData p).initial_eq z
    exact he ▸ h
  have hMf : Measurable f := by
    apply measurable_pi_lambda
    intro t
    apply measurable_pi_lambda
    intro z
    exact (hf t).comp (measurable_id.prodMk measurable_const)
  have hEvent N choice t b : Measurable (fun p=>fixedEventProbability N choice (S N) (f p) t b) :=
    infoGram_joint_fixed_event (hS N) choice f t b (hf 0) (hf t) (fun p z=>(hp p 0 z).le) (fun p z=>hp p t z)
  have hAff N choice t : Measurable (fun p=>fixedAffinity N choice (S N) (f p) t) := by
    have hq : Measurable (Function.uncurry (fun p=>fixedQ choice (f p) N t)) := by
      cases choice
      · exact hf t
      · exact ((hf t).const_mul _).add ((fixedW_measurable.comp measurable_snd).const_mul _)
    have h := dense_joint_observed_affinity (k:=N) le_rfl (hS N)
      (measurable_const (a:=t)) (hf 0) hq (fun p z=>(hp p 0 z).le)
    simp only [marginalLaw_self] at h
    exact h
  let L := infoGram_smooth_product_datum T ell G.a G.apos X (fun p _=>hData p) hM₀ hMf measurable_const hEvent
  refine ⟨L,hAff,?_⟩
  intro C d hC₀ hd hB
  exact infoGram_fixed_distribution_of_lintegral L hT hd hC₀ hAff hB

end RieszChaos.ProofsB
