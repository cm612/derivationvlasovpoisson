module

public import ChaosF.Gen.DensBasicC
public import RepulsiveChaos.Step.Exterior.Mean
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Likelihood.Stop
public import RepulsiveChaos.Blocks.Launch.Cap

/-! # Density copies of Part D lemmas (`dns_`, part 1): `DensData` in place of `RepulsiveData`.

Bodies as in RepulsiveChaos; only the hypothesis type (and the names of the density copies used) change.
Mean and row lemmas, the mark identity, the stopping-time tails and the phase cap tail.
The two-time and reference-flow lemmas (which need the field Lipschitz bound) are in `DensBasicE`. -/

@[expose] public section

namespace ChaosF

section
open RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

variable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}

lemma dns_phaseLaw_integral (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Phase → E) :
    ∫ w, g w ∂(phaseLaw f t) = ∫ w, f t w • g w := by
  unfold phaseLaw
  have hm : Measurable (fun z => ENNReal.ofReal (f t z)) :=
    ENNReal.measurable_ofReal.comp (dns_density_continuous hf ht).measurable
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) g]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le]

lemma dns_spatial_integrable (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    Integrable (CoulombCutoff.spatialDensity f t) := by
  have hint : Integrable (f t) (volume.prod volume : Measure (Pos × Pos)) := by
    rw [← Measure.volume_eq_prod]; exact (hf.probability t ht).1
  exact hint.integral_prod_left

lemma dns_spatial_integral (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) :
    ∫ x : Pos, CoulombCutoff.spatialDensity f t x = 1 := by
  have hint : Integrable (f t) (volume.prod volume : Measure (Pos × Pos)) := by
    rw [← Measure.volume_eq_prod]; exact (hf.probability t ht).1
  have h1 : ∫ z : Phase, f t z ∂(volume.prod volume : Measure (Pos × Pos)) = 1 := by
    rw [← Measure.volume_eq_prod]; exact (hf.probability t ht).2
  rw [← h1]
  exact (integral_prod (f t) hint).symm

lemma dns_phaseLaw_mean (hf : DensData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
    (y : Pos) {g : Pos → E} (hgm : Measurable g) {B : ℝ} (hgB : ∀ z, ‖g z‖ ≤ B) :
    ∫ w : Phase, g (y - w.1) ∂(phaseLaw f t) =
      ∫ x : Pos, CoulombCutoff.spatialDensity f t x • g (y - x) := by
  rw [dns_phaseLaw_integral hf ht]
  have hfi : Integrable (f t) (volume : Measure Phase) := (hf.probability t ht).1
  have hmeas : Measurable (fun w : Phase => f t w • g (y - w.1)) :=
    (dns_density_continuous hf ht).measurable.smul (hgm.comp (measurable_const.sub measurable_fst))
  have hint : Integrable (fun w : Phase => f t w • g (y - w.1)) (volume : Measure Phase) := by
    refine Integrable.mono' (hfi.norm.const_mul B) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    have hw := (hf.positive t ht w).le
    calc ‖f t w • g (y - w.1)‖ = f t w * ‖g (y - w.1)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      _ ≤ f t w * B := mul_le_mul_of_nonneg_left (hgB _) hw
      _ = B * ‖f t w‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hw]; ring
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [CoulombCutoff.spatialDensity]
  rw [integral_smul_const]

end

section
open RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- The self-field is bounded by the field constant `Cd`: a clause of `BaseData` (the `field_derivatives` bound at order 0). -/
lemma dns_E_norm_le {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (x : Pos) : ‖E f t x‖ ≤ Cd := by
  have h := hf.field_derivatives t ht (x, 0) 0 (by norm_num)
  simp only [norm_iteratedFDeriv_zero] at h
  exact h

lemma dns_mark_integral_eq_vec {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ paddedWindow T pad) (g : Phase → Pos) :
    ∫ z, g z ∂(markLaw f t) = ∫ z, f t z • g z := by
  unfold markLaw CoulombCutoff.initialMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (dns_dens_contDiff hf ht).continuous.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) g]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hf.positive t ht z).le]

end

section
open RepulsiveChaos
open MeasureTheory Set Filter Topology
open Classical
open scoped ENNReal
theorem dns_stop_mark_tail (T pad C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → Phase → ℝ, DensData T pad C c f →
      ∀ t ∈ Icc 0 T, ∀ R : ℝ,
        markLaw f t {z | R < ‖z‖} ≤ ENNReal.ofReal (K * Real.exp (-(c/2)*R)) := by
  let w : Phase → ℝ := fun z => Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))
  have hw : Integrable w := phase_exp_integrable (by positivity : 0 < c/2)
  let I := ∫ z, w z
  have hI : 0 ≤ I := integral_nonneg fun _ => (Real.exp_pos _).le
  let K := 1 + C*I
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro f hf t ht R
  let S : Set Phase := {z | R < ‖z‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  rw [markLaw,CoulombCutoff.initialMeasure,withDensity_apply _ hS]
  have hpt (z : Phase) (hz : z ∈ S) :
      f t z ≤ (C * Real.exp (-(c/2)*R)) * w z := by
    refine ((dns_density_bound hf (dns_stop_padded hf ht) z).2).trans ?_
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
    have hnorm : ‖z‖ ≤ ‖z.1‖ + ‖z.2‖ := by
      rw [Prod.norm_def]
      exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
    have hR : R ≤ ‖z.1‖ + ‖z.2‖ := (le_of_lt hz).trans hnorm
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hR)]
  have hi : Integrable (fun z => (C*Real.exp (-(c/2)*R))*w z) := hw.const_mul _
  have hm : Measurable (fun z => ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) := by
    dsimp [w]; fun_prop
  calc _ ≤ (∫⁻ z in S, ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) :=
          setLIntegral_mono hm (fun z hz => ENNReal.ofReal_le_ofReal (hpt z hz))
    _ ≤ (∫⁻ z, ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) := by
      simpa only [Measure.restrict_univ] using (lintegral_mono_set (μ := volume) (f := fun z : Phase => ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*w z)) (subset_univ S))
    _ = ENNReal.ofReal ((C*Real.exp (-(c/2)*R))*I) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => by positivity),
        integral_const_mul]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by dsimp [K]; nlinarith [Real.exp_pos (-(c/2)*R)])

theorem dns_stop_product_tail (T pad C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ f : ℝ → Phase → ℝ, DensData T pad C c f →
      ∀ t ∈ Icc 0 T, ∀ (N : ℕ) (R : ℝ),
        productLaw f t N {Z | ∃ i, R < ‖Z i‖} ≤
          ENNReal.ofReal ((N:ℝ)*K*Real.exp (-(c/2)*R)) := by
  obtain ⟨K,hK,hb⟩ := dns_stop_mark_tail T pad C c hC hc
  refine ⟨K,hK,?_⟩
  intro f hf t ht N R
  let S : Set Phase := {z | R < ‖z‖}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  haveI : IsProbabilityMeasure (markLaw f t) := (dns_markLaw_facts hf t (dns_stop_padded hf ht)).1
  have hP (i : Fin N) : productLaw f t N {Z | R < ‖Z i‖} = markLaw f t S := by
    have h := measurePreserving_eval (μ := fun _ : Fin N => markLaw f t) i
    exact h.measure_preimage hS.nullMeasurableSet
  have hset : {Z : Config N | ∃ i, R < ‖Z i‖} =
      ⋃ i ∈ (Finset.univ : Finset (Fin N)), {Z | R < ‖Z i‖} := by
    ext Z; simp
  rw [hset]
  calc _ ≤ ∑ i : Fin N, productLaw f t N {Z | R < ‖Z i‖} := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i : Fin N, ENNReal.ofReal (K*Real.exp (-(c/2)*R)) :=
      Finset.sum_le_sum fun i _ => (hP i).trans_le (hb f hf t ht R)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
                rw [mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ))]
                simp

end

section
open RepulsiveChaos
open MeasureTheory Set Classical Filter Topology
open scoped ENNReal
theorem dns_repulsive_density_exp_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    0 ≤ f t z ∧ f t z ≤ |C| * Real.exp (-c * (‖z.1‖+‖z.2‖)) := by
  have hd := hf.density_derivatives t (paddedWindow_of_Icc hf.pad_pos ht) z 0 (by omega)
  rw [norm_iteratedFDeriv_zero] at hd
  have hpos := hf.positive t (paddedWindow_of_Icc hf.pad_pos ht) z
  refine ⟨hpos.le, ?_⟩
  have hnorm : ‖f t z‖ = f t z := Real.norm_of_nonneg hpos.le
  have h1 : f t z ≤ C * Real.exp (-c * (‖z.1‖+‖z.2‖)) := by rw [← hnorm]; exact hd
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)

theorem dns_repulsive_isProb {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ Icc 0 T) :
    IsProbabilityMeasure (volume.withDensity fun z => ENNReal.ofReal (f t z)) := by
  have hw := paddedWindow_of_Icc hf.pad_pos ht
  have hint := (hf.probability t hw).1
  have hnn : 0 ≤ᵐ[volume] (f t) := Filter.Eventually.of_forall fun z => (hf.positive t hw z).le
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hnn, (hf.probability t hw).2, ENNReal.ofReal_one]

theorem dns_repulsive_single_tail {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : DensData T pad C c f) {t : ℝ} (ht : t ∈ Icc 0 T) {N : ℝ} :
    (volume.withDensity fun z => ENNReal.ofReal (f t z)) {z : Phase | N < ‖z.1‖+‖z.2‖} ≤
      ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
        ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := by
  have hA : MeasurableSet {z : Phase | N < ‖z.1‖+‖z.2‖} :=
    measurableSet_lt measurable_const (by fun_prop)
  rw [withDensity_apply _ hA]
  have hpt : ∀ z ∈ {z : Phase | N < ‖z.1‖+‖z.2‖},
      ENNReal.ofReal (f t z) ≤ ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
        ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := by
    intro z hz
    have hz' : N < ‖z.1‖+‖z.2‖ := hz
    have h1 := (dns_repulsive_density_exp_bound hf ht z).2
    have h2 : Real.exp (-c * (‖z.1‖+‖z.2‖)) ≤
        Real.exp (-(c/2)*N) * Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [hf.c_pos])
    have h3 : f t z ≤ |C| * (Real.exp (-(c/2)*N) * Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg C))
    have h4 : ENNReal.ofReal (|C| * (Real.exp (-(c/2)*N) * Real.exp (-(c/2)*(‖z.1‖+‖z.2‖)))) =
        ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
          ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg C) (Real.exp_pos _).le), mul_assoc]
    exact (ENNReal.ofReal_le_ofReal h3).trans h4.le
  calc ∫⁻ z in {z : Phase | N < ‖z.1‖+‖z.2‖}, ENNReal.ofReal (f t z)
      ≤ ∫⁻ z in {z : Phase | N < ‖z.1‖+‖z.2‖},
          ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
            ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) :=
        setLIntegral_mono' hA hpt
    _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
            ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (|C| * Real.exp (-(c/2)*N)) *
        ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(c/2)*(‖z.1‖+‖z.2‖))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

theorem dns_phase_cap_tail (δ T pad Cdata cdata : ℝ) (hδ : 0 ≤ δ) :
    ∀ a : ℝ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, DensData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Icc 0 T,
        productLaw f t N {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} ≤
          ENNReal.ofReal (Real.exp (-a*RepulsiveChaos.likelihoodScale δ N)) := by
  intro a
  by_cases hc : 0 < cdata
  · have hIt := phase_exp_lintegral_lt_top (κ := cdata/2) (by linarith)
    simp only [← neg_mul] at hIt
    set I := ∫⁻ z : Phase, ENNReal.ofReal (Real.exp (-(cdata/2)*(‖z.1‖+‖z.2‖))) with hI
    obtain ⟨N₀, hN₀⟩ := real_exp_tail (K := |Cdata| * I.toReal) (c := cdata) (a := max a 0)
      (s := 1/6 - δ/8) hc (le_max_right _ _) (by linarith)
    refine ⟨N₀, fun f hf N hN t ht => ?_⟩
    have := dns_repulsive_isProb hf ht
    unfold RepulsiveChaos.likelihoodScale
    have hNn : (0:ℝ) ≤ (N:ℝ) := Nat.cast_nonneg N
    have hE : {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} ⊆
        ⋃ i : Fin N, {Z : Config N | (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} :=
      fun Z hZ => by
        obtain ⟨i, hi⟩ := hZ
        exact mem_iUnion.2 ⟨i, hi⟩
    have hsum : productLaw f t N {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} ≤
        ∑ i : Fin N, ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) * I := by
      calc productLaw f t N {Z : Config N | ∃ i, (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖}
          ≤ productLaw f t N (⋃ i : Fin N, {Z : Config N | (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖}) :=
            measure_mono hE
        _ ≤ ∑ i : Fin N, productLaw f t N {Z : Config N | (N:ℝ) < ‖(Z i).1‖+‖(Z i).2‖} :=
            measure_iUnion_fintype_le _ _
        _ = ∑ i : Fin N, (volume.withDensity fun z => ENNReal.ofReal (f t z))
              {z : Phase | (N:ℝ) < ‖z.1‖+‖z.2‖} :=
            Finset.sum_congr rfl fun i _ =>
              pi_coord_marginal (volume.withDensity fun z => ENNReal.ofReal (f t z)) i
                {z : Phase | (N:ℝ) < ‖z.1‖+‖z.2‖}
        _ ≤ ∑ i : Fin N, ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) * I :=
            Finset.sum_le_sum fun i _ => dns_repulsive_single_tail hf ht
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    refine hsum.trans ?_
    have hIt' : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hIt.ne).symm
    have hB0 : (0:ℝ) ≤ |Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) :=
      mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hIr : (0:ℝ) ≤ I.toReal := ENNReal.toReal_nonneg
    have hx' : 0 ≤ (N:ℝ)^(1/6 - δ/8) := Real.rpow_nonneg hNn _
    have hbound : (N:ℝ) * (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) * I.toReal) ≤
        Real.exp (-a * (N:ℝ)^(1/6 - δ/8)) := by
      have hK := hN₀ N hN
      have hmono : Real.exp (-(max a 0) * (N:ℝ)^(1/6 - δ/8)) ≤
          Real.exp (-a * (N:ℝ)^(1/6 - δ/8)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_right (le_max_left a 0) hx'
        linarith
      calc (N:ℝ) * (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) * I.toReal)
          = (|Cdata| * I.toReal) * (N:ℝ) * Real.exp (-(cdata/2)*(N:ℝ)) := by ring
        _ ≤ Real.exp (-(max a 0) * (N:ℝ)^(1/6 - δ/8)) := hK
        _ ≤ Real.exp (-a * (N:ℝ)^(1/6 - δ/8)) := hmono
    calc (N:ℝ≥0∞) * (ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) * I)
        = ENNReal.ofReal (N:ℝ) * (ENNReal.ofReal (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ))) *
            ENNReal.ofReal I.toReal) := by
          rw [ENNReal.ofReal_natCast, ← hIt']
      _ = ENNReal.ofReal ((N:ℝ) * (|Cdata| * Real.exp (-(cdata/2)*(N:ℝ)) * I.toReal)) := by
          rw [ENNReal.ofReal_mul hNn, ENNReal.ofReal_mul hB0]
      _ ≤ ENNReal.ofReal (Real.exp (-a * (N:ℝ)^(1/6 - δ/8))) := ENNReal.ofReal_le_ofReal hbound
  · exact ⟨0, fun f hf => absurd hf.c_pos hc⟩

end

end ChaosF
