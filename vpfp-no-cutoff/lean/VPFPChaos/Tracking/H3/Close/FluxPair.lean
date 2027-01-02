module

public import VPFPChaos.Tracking.H3.Close.WeightMeas
public import VPFPChaos.Tracking.H3.Close.H3ClosingAux
public import VPFPChaos.Tracking.Support.SupportMeas
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exchangeability of the exterior H3 flux and the exterior profile

The weighted marginal is invariant under relabellings fixing the retained labels.
Consequently every tail label has the same `A`-flux integral as label `k`, and the
canonical exterior profile `trkH3_m6_extProfile` has exactly the velocity-gradient
pairing of the exterior flux.
-/

@[expose] public section

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X3
open VPFPChaos.Tracking.H3
open VPFPChaos.Tracking.Support

namespace VPFPChaos.Tracking.H3Close

/-- The phase box of the stopped region: positions `≤ N^J` and velocities `≤ N`. -/
noncomputable def trkH3Flux_box (N : ℕ) (m : ℝ) : Set Phase :=
  Metric.closedBall (0 : Pos) ((N : ℝ) ^ (trkH3_J m)) ×ˢ
    Metric.closedBall (0 : Pos) (N : ℝ)

/-- The stopped phase box is measurable. -/
lemma trkH3Flux_box_measurable (N : ℕ) (m : ℝ) :
    MeasurableSet (trkH3Flux_box N m) :=
  measurableSet_closedBall.prod measurableSet_closedBall

/-- The compact separated support of the `l`-particle stopped marginal. -/
def trkH3Flux_support (N : ℕ) (m : ℝ) (l : ℕ) : Set (Fin l → Phase) :=
  {z | (∀ i : Fin l, z i ∈ trkH3Flux_box N m) ∧
    ∀ i j : Fin l, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖}

/-- The stopped support is measurable. -/
lemma trkH3Flux_support_measurable (N : ℕ) (m : ℝ) (l : ℕ) :
    MeasurableSet (trkH3Flux_support N m l) := by
  have hbox : MeasurableSet {z : Fin l → Phase | ∀ i : Fin l, z i ∈ trkH3Flux_box N m} := by
    have hset : {z : Fin l → Phase | ∀ i : Fin l, z i ∈ trkH3Flux_box N m} =
        ⋂ i : Fin l, {z | z i ∈ trkH3Flux_box N m} := by ext z; simp
    rw [hset]
    exact MeasurableSet.iInter fun i =>
      (trkH3Flux_box_measurable N m).preimage (measurable_pi_apply i)
  have hsep : MeasurableSet {z : Fin l → Phase |
      ∀ i j : Fin l, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖} := by
    have hset : {z : Fin l → Phase |
        ∀ i j : Fin l, i ≠ j → (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖} =
        ⋂ i : Fin l, ⋂ j : Fin l,
          if i = j then Set.univ else
            {z : Fin l → Phase | (N : ℝ) ^ (-4 : ℝ) < ‖(z i).1 - (z j).1‖} := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_univ]
      constructor
      · intro h i j
        by_cases hij : i = j
        · simp only [hij, ↓reduceIte, Set.mem_univ, implies_true]
        · simp only [hij, ↓reduceIte, Set.mem_setOf_eq]
          exact h i j hij
      · intro h i j hij
        have := h i j
        simpa [hij] using this
    rw [hset]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]; exact MeasurableSet.univ
    · simp only [hij, ↓reduceIte]
      have hcont : Continuous (fun z : Fin l → Phase =>
          ‖(z i).1 - (z j).1‖) :=
        (((continuous_fst.comp (continuous_apply i)).sub
          (continuous_fst.comp (continuous_apply j))).norm)
      exact measurableSet_lt measurable_const hcont.measurable
  exact hbox.inter hsep

/-- On the stopped weighted space the stopping indicator is one almost everywhere. -/
lemma trkH3_m6_muW_chi_ae
    {φ : Pos → ℝ} {m : ℝ} {N n : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {k : ℕ} (hk : k ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hwt_ae : AEMeasurable (fun ω : Config n × Noise n =>
      ENNReal.ofReal (trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω))
      (sampleLaw n fIn W)) :
    ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s),
      trkH3_chi φ m N b M0 T E (Z ω) s = 1 := by
  unfold trkH3_m6_μw
  rw [ae_withDensity_iff' hwt_ae]
  filter_upwards with ω hne
  have hnn : 0 ≤ trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω :=
    trkH3_m6_weight_nonneg φ m N b M0 T E k hk α u Gfun mfun Z t s ω
  have hpos : 0 < trkH3_weight φ m N b M0 T E k hk α u Gfun mfun Z t s ω := by
    refine lt_of_le_of_ne hnn ?_
    intro h0
    exact hne (by rw [← h0]; simp)
  unfold trkH3_weight at hpos
  have hchi_ne : trkH3_chi φ m N b M0 T E (Z ω) s ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hpos
    exact lt_irrefl 0 hpos
  unfold trkH3_chi at hchi_ne
  split_ifs at hchi_ne with h
  · unfold trkH3_chi
    simp [h]
  · norm_num at hchi_ne

/-- The stopped `l`-particle marginal is supported on the compact separated set. -/
lemma trkH3_m6_hk_support
    {φ : Pos → ℝ} {m : ℝ} {N n : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hsT : s ∈ Icc (0 : ℝ) T)
    {l : ℕ} (hl : l ≤ n)
    (hchi_ae : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s),
      trkH3_chi φ m N b M0 T E (Z ω) s = 1)
    (hproj_ae : AEMeasurable
      (fun ω : Config n × Noise n => fun i : Fin l => Z ω s (Fin.castLE hl i))
      (trkH3_m6_μw φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s)) :
    (trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s)
        (trkH3Flux_support N m l)ᶜ = 0 := by
  rw [show trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s =
      Measure.map (fun ω : Config n × Noise n => fun i : Fin l => Z ω s (Fin.castLE hl i))
        (trkH3_m6_μw φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s) from rfl]
  have hS_meas : MeasurableSet (trkH3Flux_support N m l)ᶜ :=
    (trkH3Flux_support_measurable N m l).compl
  rw [Measure.map_apply_of_aemeasurable hproj_ae hS_meas]
  have hmem_ae : ∀ᵐ ω ∂(trkH3_m6_μw φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s),
      (fun i : Fin l => Z ω s (Fin.castLE hl i)) ∈ trkH3Flux_support N m l := by
    filter_upwards [hchi_ae] with ω hchi1
    have hnb := trkH3Close_not_bad_of_chi (φ := φ) (m := m) (N := N) (b := b)
      (M0 := M0) (T := T) (E := E) (Z := Z ω) hsT hchi1
    unfold trkH3_bad at hnb
    push_neg at hnb
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have hci : Fin.castLE hl i = (⟨i.val, lt_of_lt_of_le i.isLt hl⟩ : Fin n) := rfl
      refine ⟨mem_closedBall_zero_iff.mpr (le_of_lt (hnb.2.2.1 (Fin.castLE hl i))),
        mem_closedBall_zero_iff.mpr (le_of_lt (hnb.2.1 (Fin.castLE hl i)))⟩
    · have hij' : Fin.castLE hl i ≠ Fin.castLE hl j := by
        intro h
        apply hij
        ext
        simpa using congrArg Fin.val h
      simpa using hnb.2.2.2 (Fin.castLE hl i) (Fin.castLE hl j) hij' 
  have hnull := (ae_iff).mp hmem_ae
  simpa [Set.preimage, Set.mem_compl_iff] using hnull

end VPFPChaos.Tracking.H3Close

namespace VPFPChaos.Tracking.H3Close

/-- If `h_l` has density representation and is supported on the compact separated
set, then its density vanishes outside that set almost everywhere. -/
lemma trkH3_m6_hdens_support_from_rep
    {φ : Pos → ℝ} {m : ℝ} {N n : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {l : ℕ} (hl : l ≤ n) {α : ℝ}
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)}
    {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ}
    (hdens_rep : trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s =
      (volume : Measure (Fin l → Phase)).withDensity
        (fun z => ENNReal.ofReal
          (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z)))
    (hsupp : (trkH3_hk φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s)
        (trkH3Flux_support N m l)ᶜ = 0) :
    ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      z ∉ trkH3Flux_support N m l →
        trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun fIn W Z t s z = 0 := by
  have hS_meas : MeasurableSet (trkH3Flux_support N m l)ᶜ :=
    (trkH3Flux_support_measurable N m l).compl
  have hmeas : Measurable (fun z : Fin l → Phase =>
      ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
        fIn W Z t s z)) :=
    ENNReal.measurable_ofReal.comp
      (trkSupport_trkH3_hdens_measurable φ m N b M0 T E l hl α u Gfun mfun
        fIn W Z t s)
  have hzero : (∫⁻ z in (trkH3Flux_support N m l)ᶜ,
      ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
        fIn W Z t s z) ∂(volume : Measure (Fin l → Phase))) = 0 := by
    rw [← withDensity_apply _ hS_meas, ← hdens_rep, hsupp]
  have hae : ∀ᵐ z ∂((volume : Measure (Fin l → Phase)).restrict
      (trkH3Flux_support N m l)ᶜ),
      ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
        fIn W Z t s z) = 0 :=
    (lintegral_eq_zero_iff hmeas).mp hzero
  have hae' : ∀ᵐ z ∂(volume : Measure (Fin l → Phase)),
      z ∈ (trkH3Flux_support N m l)ᶜ →
        ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
          fIn W Z t s z) = 0 :=
    (ae_restrict_iff' hS_meas).mp hae
  filter_upwards [hae'] with z hz hzS
  have h0 : ENNReal.ofReal (trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
      fIn W Z t s z) = 0 := hz hzS
  have hnn : 0 ≤ trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
      fIn W Z t s z :=
    trkSupport_trkH3_hdens_nonneg φ m N b M0 T E l hl α u Gfun mfun
      fIn W Z t s z
  have hle0 : trkH3_hdens φ m N b M0 T E l hl α u Gfun mfun
      fIn W Z t s z ≤ 0 := ENNReal.ofReal_eq_zero.mp h0
  exact le_antisymm hle0 hnn

end VPFPChaos.Tracking.H3Close
