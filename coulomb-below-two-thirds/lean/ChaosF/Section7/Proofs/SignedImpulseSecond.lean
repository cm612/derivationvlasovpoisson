module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section2.Proofs.ImpEncSum

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory ChaosF.Proofs
open scoped ENNReal

/-- Second moment of the positive time-occupation envelope itself.
Unlike the vector integral, this majorant supports arbitrary subintervals
and time weights bounded by one, without using cancellation. -/
theorem signed_dyadic_envelope_square_explicit
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3))) :
    ∀ {d q : ℝ}, 0 < d → d ≤ 1 → 0 ≤ q →
      ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad →
      c < e → e - c ≤ u₀ → e - c ≤ 1 → d ≤ e - c → ∀ z : Phase,
        ∃ K : ℕ, 4/d ≤ (2:ℝ)^K ∧
          (∫ z', (q*((e-c) + ∫ u in Ioc c e, iq_Ac K φ a c e z z' u))^2
            ∂(RepulsiveChaos.markLaw f a)) ≤
              (2 * (1 + 18432 * B))*q^2*(e-c)*(1+|Real.log d|)^3 := by
  intro d q hd hd1 hq a c e ha hc he hce hl hl1 hdl z
  obtain ⟨K, hK1, hK2, hK3⟩ := ie_K_exists hd hd1
  refine ⟨K,hK1,?_⟩
  haveI hprob : IsProbabilityMeasure (RepulsiveChaos.markLaw f a) :=
    (dns_markLaw_facts hf.toDensData a ha).1
  haveI : IsFiniteMeasure (volume.restrict (Ioc c e)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hce' : c ≤ e := hce.le
  have hAm : Measurable (fun p : ℝ × Phase => iq_Ac K φ a c e z p.2 p.1) :=
    iq_Ac_meas (K := K) hφ ha hc he hce' z
  have hAM : ∀ (u : ℝ) (z' : Phase), iq_Ac K φ a c e z z' u ≤ ∑ k ∈ Finset.range K, (4 : ℝ) ^ (k + 1) :=
    fun u z' => iq_Ac_le K φ a c e z z' u
  have hA0 : ∀ (u : ℝ) (z' : Phase), 0 ≤ iq_Ac K φ a c e z z' u :=
    fun u z' => iq_Ac_nonneg K φ a c e z z' u
  have hL0 : 0 < e - c := by linarith
  -- the Fubini step: `∫ Y² dμ ≤ ∫∫ Gb`
  have hGi := ic_Gb_int (c := c) (e := e) hd (k1 := 256 * B * (K : ℝ) ^ 2 / d) (k2 := 16 * B * (K : ℝ) ^ 2)
    (by positivity) (by positivity)
  have hYsq := iq_sq_fubini (RepulsiveChaos.markLaw f a) (Ioc c e) (fun u z' => iq_Ac K φ a c e z z' u)
    (fun u z' => hA0 u z') (fun u z' => hAM u z') hAm
    (fun p : ℝ × ℝ => (if |p.1 - p.2| < d then 256 * B * (K : ℝ) ^ 2 / d else 0) +
      16 * B * (K : ℝ) ^ 2 * (if d ≤ |p.1 - p.2| then |p.1 - p.2|⁻¹ else 0)) hGi
    (iq_G_ae hf hφ hB H2 ha hc he hd hK2 hl z)
  have hprod := ic_prod_bound (c := c) (e := e) hd hdl (k1 := 256 * B * (K : ℝ) ^ 2 / d)
    (k2 := 16 * B * (K : ℝ) ^ 2) (by positivity) (by positivity)
  have hlog : Real.log ((e - c) / d) ≤ |Real.log d| := by
    rw [Real.log_div hL0.ne' hd.ne']
    have h1 : Real.log (e - c) ≤ 0 := Real.log_nonpos hL0.le hl1
    have h2 : -Real.log d ≤ |Real.log d| := neg_le_abs _
    linarith
  have hS := (hprod.trans (iq_S_bound hB (Nat.cast_nonneg K) hd hL0 hlog))
  have hUI : ∫ z', (q*((e-c) + ∫ u in Ioc c e, iq_Ac K φ a c e z z' u))^2 ∂(RepulsiveChaos.markLaw f a) ≤
      ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2)
        ∂(RepulsiveChaos.markLaw f a) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun z' => by positivity)
      ((integrable_const _).add ((iq_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _))
      (ae_of_all _ fun z' => ?_)
    have h := sq_nonneg (q*((e-c) - ∫ u in Ioc c e, iq_Ac K φ a c e z z' u))
    nlinarith only [h]
  have hsplit : ∫ z', (2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 * (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2)
      ∂(RepulsiveChaos.markLaw f a) =
      2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := by
    rw [integral_add (integrable_const _)
      ((iq_Y_sq_int (μ := RepulsiveChaos.markLaw f a) hce' hAm hAM hA0).const_mul _), integral_const,
      integral_const_mul]
    simp
  have key := iq_arith hB (Nat.cast_nonneg K) hK3 (abs_nonneg _) hL0 hl1 hq
    (S := ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a))
    (hYsq.trans hS)
  calc ∫ z', (q*((e-c) + ∫ u in Ioc c e, iq_Ac K φ a c e z z' u))^2 ∂(RepulsiveChaos.markLaw f a)
      ≤ _ := hUI
    _ = 2 * q ^ 2 * (e - c) ^ 2 + 2 * q ^ 2 *
        ∫ z', (∫ u in Ioc c e, iq_Ac K φ a c e z z' u) ^ 2 ∂(RepulsiveChaos.markLaw f a) := hsplit
    _ ≤ 2 * (1 + 18432 * B) * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3 := key


/-- Existential form of the dyadic envelope moment. -/
theorem signed_dyadic_envelope_square
    {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {B u₀ : ℝ} (hB : 0 ≤ B)
    (H2 : ∀ (t s : ℝ) (w : Phase) (y r : ℝ), t ∈ paddedWindow T pad → s ∈ paddedWindow T pad →
      0 < s - t → s - t ≤ u₀ → 0 < y → 0 < r →
      CoulombCutoff.initialMeasure (f t)
        {w' | ‖w.1 - w'.1‖ ≤ y ∧ ‖(φ s t w).1 - (φ s t w').1‖ ≤ r} ≤
        ENNReal.ofReal (B * min (min (y ^ 3) (r ^ 3)) (y ^ 3 * r ^ 3 / (s - t) ^ 3))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d q : ℝ}, 0 < d → d ≤ 1 → 0 ≤ q →
      ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad →
      c < e → e - c ≤ u₀ → e - c ≤ 1 → d ≤ e - c → ∀ z : Phase,
        ∃ K : ℕ, 4/d ≤ (2:ℝ)^K ∧
          (∫ z', (q*((e-c) + ∫ u in Ioc c e, iq_Ac K φ a c e z z' u))^2
            ∂(RepulsiveChaos.markLaw f a)) ≤
              C*q^2*(e-c)*(1+|Real.log d|)^3 := by
  exact ⟨2*(1+18432*B),by positivity,signed_dyadic_envelope_square_explicit hf hφ hB H2⟩

end ChaosF.S7
