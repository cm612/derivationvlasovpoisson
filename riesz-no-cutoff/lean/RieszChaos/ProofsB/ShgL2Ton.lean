module

public import RieszChaos.ProofsB.ShgL2Pair

/-!
# Tonelli and mass ingredients for the M1 L² estimate

* `shg_mass`: `μ_s(univ) = 1` on the profile interval.
* `shg_tonelli`: `∫ (∫_0^h 1_{A_u}(w) du)² dμ_s(w) = ∫∫ μ_s(A_u ∩ A_v) du dv`.
* `shg_J_ofReal`: the real occupation time as a lower integral.
* `shg_integral_bound`: `|∫_0^h ω b| ≤ c_A ∫_0^h ind + c_C h` from pointwise bounds.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- The total mass of the time-`s` law is one on the profile interval. -/
lemma shg_mass {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) : vlasovMeasure f s Set.univ = 1 := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hpm := hframe.pushes_measure s hs
  have hu := hpm.measure_preimage (MeasurableSet.univ.nullMeasurableSet)
  rw [Set.preimage_univ] at hu
  rw [← hu]
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable (f 0) (volume : Measure Phase) := hbase.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact le_of_lt (hbase.positive 0 h0 z)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hbase.initial_mass_one]
  simp

/-- Measurability of a generic visit-indicator family in the time variable. -/
lemma shg_visit_joint_comp {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {s r : ℝ} (hs : s ∈ profileTimeInterval T)
    (z : Phase) {X : Type*} [MeasurableSpace X] (t : X → ℝ) (g : X → Phase)
    (ht : Measurable t) (hg : Measurable g) :
    Measurable (fun x : X => (shgVis T Φ s r z (t x)).indicator (fun _ => (1 : ℝ≥0∞)) (g x)) := by
  have hset : MeasurableSet ((fun x : X => ((t x, g x) : ℝ × Phase)) ⁻¹'
      {q : ℝ × Phase | ‖position (Φ (micClamp T (s + q.1)) s z) -
        position (Φ (micClamp T (s + q.1)) s q.2)‖ ≤ 2 * r}) :=
    (shgVis_joint hT hframe hs z).preimage (ht.prodMk hg)
  exact measurable_const.indicator hset

/-- Tonelli for the squared occupation time of the visit sets. -/
lemma shg_tonelli {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {s r h : ℝ}
    (hs : s ∈ profileTimeInterval T) (z : Phase) :
    ∫⁻ w, (∫⁻ u in Ioc (0 : ℝ) h, (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ≥0∞)) w) ^ 2
        ∂(vlasovMeasure f s)
      = ∫⁻ q, vlasovMeasure f s (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2)
        ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) := by
  set I : ℝ → Phase → ℝ≥0∞ := fun u w => (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ≥0∞)) w
    with hI
  have hmeasU : ∀ w : Phase, Measurable (fun u : ℝ => I u w) := fun w =>
    shg_visit_joint_comp (r := r) hT hframe hs z (fun u : ℝ => u) (fun _ => w) measurable_id
      measurable_const
  have hAEM : AEMeasurable (fun p : Phase × (ℝ × ℝ) => I p.2.1 p.1 * I p.2.2 p.1)
      ((vlasovMeasure f s).prod ((volume.restrict (Ioc (0 : ℝ) h)).prod
        (volume.restrict (Ioc (0 : ℝ) h)))) := by
    have h1 := shg_visit_joint_comp (r := r) hT hframe hs z (fun p : Phase × (ℝ × ℝ) => p.2.1)
      (fun p : Phase × (ℝ × ℝ) => p.1) (measurable_fst.comp measurable_snd) measurable_fst
    have h2 := shg_visit_joint_comp (r := r) hT hframe hs z (fun p : Phase × (ℝ × ℝ) => p.2.2)
      (fun p : Phase × (ℝ × ℝ) => p.1) (measurable_snd.comp measurable_snd) measurable_fst
    exact (h1.mul h2).aemeasurable
  have step1 : ∀ w : Phase, (∫⁻ u in Ioc (0 : ℝ) h, I u w) ^ 2 =
      ∫⁻ q, I q.1 w * I q.2 w ∂((volume.restrict (Ioc (0 : ℝ) h)).prod
        (volume.restrict (Ioc (0 : ℝ) h))) := by
    intro w
    rw [sq]
    exact (lintegral_prod_mul (hmeasU w).aemeasurable (hmeasU w).aemeasurable).symm
  have step4 : ∀ q : ℝ × ℝ, ∫⁻ w, I q.1 w * I q.2 w ∂(vlasovMeasure f s) =
      vlasovMeasure f s (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2) := by
    intro q
    have hpt : ∀ w : Phase, I q.1 w * I q.2 w =
        (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2).indicator (fun _ => (1 : ℝ≥0∞)) w := by
      intro w
      by_cases h1 : w ∈ shgVis T Φ s r z q.1 <;> by_cases h2 : w ∈ shgVis T Φ s r z q.2 <;>
        simp [hI, Set.indicator, h1, h2]
    have hmeasI : MeasurableSet (shgVis T Φ s r z q.1 ∩ shgVis T Φ s r z q.2) :=
      (shgVis_measurable hT hframe hs z q.1).inter (shgVis_measurable hT hframe hs z q.2)
    rw [lintegral_congr hpt, lintegral_indicator_const hmeasI, one_mul]
  calc ∫⁻ w, (∫⁻ u in Ioc (0 : ℝ) h, I u w) ^ 2 ∂(vlasovMeasure f s)
      = ∫⁻ w, ∫⁻ q, I q.1 w * I q.2 w ∂((volume.restrict (Ioc (0 : ℝ) h)).prod
          (volume.restrict (Ioc (0 : ℝ) h))) ∂(vlasovMeasure f s) :=
        lintegral_congr fun w => step1 w
    _ = ∫⁻ q, ∫⁻ w, I q.1 w * I q.2 w ∂(vlasovMeasure f s)
          ∂((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) h))) :=
        lintegral_lintegral_swap hAEM
    _ = _ := lintegral_congr fun q => step4 q

/-- The set of offsets `u` at which a fixed phase `w` is in the visit set. -/
lemma shg_offset_set {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {s r : ℝ} (hs : s ∈ profileTimeInterval T)
    (z w : Phase) : MeasurableSet {u : ℝ | w ∈ shgVis T Φ s r z u} := by
  have hm : MeasurableSet ((fun u : ℝ => ((u, w) : ℝ × Phase)) ⁻¹'
      {q : ℝ × Phase | ‖position (Φ (micClamp T (s + q.1)) s z) -
        position (Φ (micClamp T (s + q.1)) s q.2)‖ ≤ 2 * r}) :=
    (shgVis_joint hT hframe hs z).preimage
      ((measurable_id : Measurable fun u : ℝ => u).prodMk
        (measurable_const : Measurable fun _ : ℝ => w))
  convert hm using 1
  ext u
  simp only [shgVis, mem_setOf_eq, mem_preimage]

/-- The real occupation time as a lower integral. -/
lemma shg_J_ofReal {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hframe : IsVlasovFrame α T f Φ) {s r h : ℝ}
    (hs : s ∈ profileTimeInterval T) (hh0 : 0 ≤ h) (z w : Phase) :
    ENNReal.ofReal (∫ u in (0 : ℝ)..h,
        (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ)) w)
      = ∫⁻ u in Ioc (0 : ℝ) h, (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ≥0∞)) w := by
  rw [intervalIntegral.integral_of_le hh0]
  have hset : MeasurableSet {u : ℝ | w ∈ shgVis T Φ s r z u} :=
    shg_offset_set hT hframe hs z w
  have hint : Integrable (fun u : ℝ => (shgVis T Φ s r z u).indicator (fun _ => (1 : ℝ)) w)
      (volume.restrict (Ioc (0 : ℝ) h)) :=
    (integrable_const (1 : ℝ)).indicator hset
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => indicator_nonneg (fun _ _ => zero_le_one) _)]
  refine lintegral_congr fun u => ?_
  by_cases hw : w ∈ shgVis T Φ s r z u <;> simp [hw, Set.indicator]

/-- Lower bound for `|∫_0^h ω b|` by the occupation integral. -/
lemma shg_integral_bound {h cA cC : ℝ} {ω b ind : ℝ → ℝ} (hh0 : 0 ≤ h) (hcA : 0 ≤ cA)
    (hcC : 0 ≤ cC) (hind_int : IntervalIntegrable ind volume 0 h)
    (hω : ∀ u ∈ Ioc (0 : ℝ) h, |ω u| ≤ 1)
    (hb : ∀ u ∈ Ioc (0 : ℝ) h, |b u| ≤ cA * ind u + cC) :
    |∫ u in (0 : ℝ)..h, ω u * b u| ≤ cA * (∫ u in (0 : ℝ)..h, ind u) + cC * h := by
  have hg : IntervalIntegrable (fun u => cA * ind u + cC) volume 0 h :=
    (hind_int.const_mul cA).add intervalIntegrable_const
  have hbound := intervalIntegral.norm_integral_le_of_norm_le (f := fun u => ω u * b u) hh0
    (Eventually.of_forall fun u (hu : u ∈ Ioc (0 : ℝ) h) => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_mul (hω u hu) (hb u hu) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hg
  rw [intervalIntegral.integral_add (hind_int.const_mul cA) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hbound
  rw [Real.norm_eq_abs] at hbound
  simp only [smul_eq_mul] at hbound
  linarith [hbound, mul_comm h cC]

end RieszChaos.ProofsB
