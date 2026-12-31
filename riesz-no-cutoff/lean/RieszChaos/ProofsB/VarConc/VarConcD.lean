module

public import RieszChaos.ProofsB.VarConc.VarConcB
public import RieszChaos.ProofsB.EcSFlowMod

/-! # Helpers D: measurability of the widths in the time variable (TeX 2240-2250)

The width `s ↦ w(s,t)` is shown to be measurable through a countable infimum over rational
intervals; measurability of `s ↦ (particleLaw S (F s) (t-s)) B` comes from the density
representation of the product law and joint measurability of the modified flow. -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal BoundedContinuousFunction

namespace RieszChaos.ProofsB

open RieszChaos

/-- The volume on configurations is sigma-finite (product of sigma-finite factors). -/
instance conc_sigmaFinite_config (N : ℕ) : SigmaFinite (volume : Measure (Config N)) := by
  haveI : ∀ i : Fin N, SigmaFinite (volume : Measure Phase) := fun _ => inferInstance
  exact Measure.pi.sigmaFinite _

/-- The product density at time `p.1` of the configuration `p.2`. -/
noncomputable def concDens {N : ℕ} (F : ℝ → Phase → ℝ) (p : ℝ × Config N) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (F p.1 (p.2 i))

lemma conc_dens_measurable {N : ℕ} {F : ℝ → Phase → ℝ}
    (hF : Measurable (fun p : ℝ × Phase => F p.1 p.2)) :
    Measurable (concDens (N := N) F) := by
  unfold concDens
  refine Finset.measurable_prod _ fun i _ => ?_
  exact ENNReal.measurable_ofReal.comp
    (hF.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- The time-`t` modified flow, as a jointly measurable map of `(s, Z)`. -/
lemma conc_flow_joint_measurable {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) (t : ℝ) :
    Measurable (fun p : ℝ × Config N => ProofsB.EcS.ecsModFlow S (t - p.1) p.2) :=
  (ProofsB.EcS.ecs_measurable_uncurry_flowMod hS).comp
    ((measurable_const.sub measurable_fst).prodMk measurable_snd)

/-- The law `(S_{t-s})_# G_s` of a Borel set, as an integral over the product density. -/
lemma conc_law_apply {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {F : ℝ → Phase → ℝ}
    (hFm : Measurable (fun p : ℝ × Phase => F p.1 p.2)) (t s : ℝ)
    {B : Set (Config N)} (hB : MeasurableSet B) :
    particleLaw S (F s) (t - s) B
      = ∫⁻ Z, ({p : ℝ × Config N | ProofsB.EcS.ecsModFlow S (t - p.1) p.2 ∈ B}.indicator
          (concDens F)) (s, Z) := by
  have hmeasF : Measurable (F s) := hFm.comp (measurable_const.prodMk measurable_id)
  have hfree : (fun Z => ProofsB.EcS.ecsModFlow S (t - s) Z) =ᵐ[initialProductLaw (F s) N]
      S (t - s) := by
    filter_upwards [conc_ae_free (conc_init_null (N := N) hmeasF)] with Z hZ
    simp [ProofsB.EcS.ecsModFlow, hZ]
  have hmeasS : Measurable (ProofsB.EcS.ecsModFlow S (t - s)) :=
    ProofsB.EcS.ecs_measurable_flowMod hS.measurable (t - s)
  unfold particleLaw pushforwardLaw
  rw [← Measure.map_congr hfree, Measure.map_apply hmeasS hB]
  have hprod : initialProductLaw (F s) N
      = volume.withDensity (fun Z => ∏ i, ENNReal.ofReal (F s (Z i))) :=
    productLaw_eq_withDensity (N := N) (f := F) (t := s) hmeasF
  rw [hprod, withDensity_apply _ (hmeasS hB), ← lintegral_indicator (hmeasS hB)]
  congr 1

/-- Measurability in `s` of `(particleLaw S (F s) (t-s)) B` for a Borel set `B`. -/
lemma conc_law_measurable {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {F : ℝ → Phase → ℝ}
    (hFm : Measurable (fun p : ℝ × Phase => F p.1 p.2)) (t : ℝ)
    {B : Set (Config N)} (hB : MeasurableSet B) :
    Measurable (fun s : ℝ => particleLaw S (F s) (t - s) B) := by
  have hK : MeasurableSet {p : ℝ × Config N | ProofsB.EcS.ecsModFlow S (t - p.1) p.2 ∈ B} :=
    conc_flow_joint_measurable hS t hB
  have hG : Measurable ({p : ℝ × Config N | ProofsB.EcS.ecsModFlow S (t - p.1) p.2 ∈ B}.indicator
      (concDens F)) :=
    (conc_dens_measurable hFm).indicator hK
  have h1 : (fun s : ℝ => particleLaw S (F s) (t - s) B)
      = fun s => ∫⁻ Z, ({p : ℝ × Config N | ProofsB.EcS.ecsModFlow S (t - p.1) p.2 ∈ B}.indicator
          (concDens F)) (s, Z) :=
    funext fun s => conc_law_apply hS hFm t s hB
  rw [h1]
  exact hG.lintegral_prod_right'

/-- Measurability of the real-valued law of a Borel set in the time variable. -/
lemma conc_law_real_measurable {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : IsRieszParticleFlow 2 S) {F : ℝ → Phase → ℝ}
    (hFm : Measurable (fun p : ℝ × Phase => F p.1 p.2)) (t : ℝ)
    {B : Set (Config N)} (hB : MeasurableSet B) :
    Measurable (fun s : ℝ => (particleLaw S (F s) (t - s)).real B) := by
  simp only [measureReal_def]
  exact ENNReal.measurable_toReal.comp (conc_law_measurable hS hFm t hB)

open Classical in
/-- The rational representation of the width: the infimum over admissible rational pairs. -/
lemma conc_width_iInf {N : ℕ} (S : ℝ → Config N → Config N) (F : ℝ → Phase → ℝ)
    (φ : Phase →ᵇ ℝ) (hφ : ‖φ‖ ≤ 1) (lam t s : ℝ) (hlam : 0 ≤ lam)
    (hP : IsProbabilityMeasure (particleLaw S (F s) (t - s))) :
    ENNReal.ofReal (concWidth S F φ lam s t) = ⨅ p : ℚ × ℚ,
      (if 0 ≤ (p.2 : ℝ) ∧ 1 - lam ≤ (particleLaw S (F s) (t - s)).real
          {Z | |concMean φ Z - (p.1 : ℝ)| ≤ (p.2 : ℝ)}
        then ENNReal.ofReal (p.2 : ℝ) else ⊤) := by
  set P := particleLaw S (F s) (t - s) with hPdef
  set E := {r : ℝ | 0 ≤ r ∧ ∃ c : ℝ, 1 - lam ≤ P.real {Z | |concMean φ Z - c| ≤ r}} with hE
  have hne : E.Nonempty := by
    refine ⟨1, zero_le_one, 0, ?_⟩
    have huniv : {Z : Config N | |concMean φ Z - 0| ≤ 1} = univ := by
      ext Z
      simp only [sub_zero, mem_setOf_eq, mem_univ, iff_true]
      exact conc_mean_abs_le φ hφ Z
    rw [huniv, probReal_univ]
    linarith
  have hbdd : BddBelow E := ⟨0, fun r hr => hr.1⟩
  have hw : concWidth S F φ lam s t = sInf E := rfl
  have hw0 : 0 ≤ sInf E := le_csInf hne fun r hr => hr.1
  rw [hw]
  apply le_antisymm
  · refine le_iInf fun p => ?_
    split_ifs with hadm
    · apply ENNReal.ofReal_le_ofReal
      exact csInf_le hbdd ⟨hadm.1, (p.1 : ℝ), hadm.2⟩
    · exact le_top
  · have key : ∀ d : ℝ, 0 < d → ∃ p : ℚ × ℚ,
        (0 ≤ (p.2 : ℝ) ∧ 1 - lam ≤ P.real {Z | |concMean φ Z - (p.1 : ℝ)| ≤ (p.2 : ℝ)})
          ∧ (p.2 : ℝ) < sInf E + d := by
      intro d hd
      obtain ⟨r, hrE, hr_lt⟩ := exists_lt_of_csInf_lt hne
        (show sInf E < sInf E + d / 3 from lt_add_of_pos_right _ (by linarith))
      obtain ⟨hr0, c, hc⟩ := hrE
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - d / 3 < c + d / 3 by linarith)
      obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show r + d / 3 < r + 2 * d / 3 by linarith)
      have hcq : |c - q| ≤ d / 3 := by
        rw [abs_le]; constructor <;> linarith
      have hsub : {Z : Config N | |concMean φ Z - c| ≤ r}
          ⊆ {Z : Config N | |concMean φ Z - (q : ℝ)| ≤ (ρ : ℝ)} := by
        intro Z hZ
        simp only [mem_setOf_eq] at hZ ⊢
        calc |concMean φ Z - (q : ℝ)| = |(concMean φ Z - c) + (c - q)| := by congr 1; ring
          _ ≤ |concMean φ Z - c| + |c - q| := abs_add_le _ _
          _ ≤ r + d / 3 := add_le_add hZ hcq
          _ ≤ ρ := hρ1.le
      refine ⟨(q, ρ), ?_, ?_⟩
      · show 0 ≤ (ρ : ℝ) ∧ 1 - lam ≤ P.real {Z | |concMean φ Z - (q : ℝ)| ≤ (ρ : ℝ)}
        exact ⟨by linarith, le_trans hc (measureReal_mono hsub)⟩
      · show (ρ : ℝ) < sInf E + d
        linarith
    apply ENNReal.le_of_forall_pos_le_add
    intro δ hδ _
    have hδ' : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
    obtain ⟨p, hadm, hlt⟩ := key (δ : ℝ) hδ'
    refine le_trans (iInf_le _ p) ?_
    rw [if_pos hadm]
    calc ENNReal.ofReal (p.2 : ℝ) ≤ ENNReal.ofReal (sInf E + (δ : ℝ)) :=
          ENNReal.ofReal_le_ofReal hlt.le
      _ = ENNReal.ofReal (sInf E) + δ := by
          rw [ENNReal.ofReal_add hw0 hδ'.le, ENNReal.ofReal_coe_nnreal]

/-- The width `s ↦ w(s,t)` is measurable (countable infimum of measurable functions). -/
lemma conc_width_measurable {N : ℕ} (S : ℝ → Config N → Config N) {F : ℝ → Phase → ℝ}
    (hS : IsRieszParticleFlow 2 S) (hFm : Measurable (fun p : ℝ × Phase => F p.1 p.2))
    (φ : Phase →ᵇ ℝ) (hφ : ‖φ‖ ≤ 1) (lam t : ℝ) (hlam : 0 ≤ lam)
    (hP : ∀ s, IsProbabilityMeasure (particleLaw S (F s) (t - s))) :
    Measurable (fun s : ℝ => ENNReal.ofReal (concWidth S F φ lam s t)) := by
  have heq : (fun s : ℝ => ENNReal.ofReal (concWidth S F φ lam s t)) = fun s => ⨅ p : ℚ × ℚ,
      (if 0 ≤ (p.2 : ℝ) ∧ 1 - lam ≤ (particleLaw S (F s) (t - s)).real
          {Z | |concMean φ Z - (p.1 : ℝ)| ≤ (p.2 : ℝ)}
        then ENNReal.ofReal (p.2 : ℝ) else ⊤) :=
    funext fun s => conc_width_iInf S F φ hφ lam t s hlam (hP s)
  rw [heq]
  refine Measurable.iInf fun p => ?_
  have hg : Measurable (fun s : ℝ => (particleLaw S (F s) (t - s)).real
      {Z : Config N | |concMean φ Z - (p.1 : ℝ)| ≤ (p.2 : ℝ)}) :=
    conc_law_real_measurable hS hFm t (conc_set_measurable φ _ _)
  have hset : MeasurableSet {s : ℝ | 0 ≤ (p.2 : ℝ) ∧ 1 - lam ≤ (particleLaw S (F s) (t - s)).real
      {Z : Config N | |concMean φ Z - (p.1 : ℝ)| ≤ (p.2 : ℝ)}} := by
    rw [Set.setOf_and]
    exact (MeasurableSet.const _).inter (measurableSet_le measurable_const hg)
  exact Measurable.ite hset measurable_const measurable_const

end RieszChaos.ProofsB
