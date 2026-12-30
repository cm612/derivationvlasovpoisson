module

public import RieszChaos.ProofsB.ZeroSub.ZskLift
public import RieszChaos.ProofsB.ZeroSub.ZsbDefs
public import RieszChaos.ProofsB.Zero.ZmoInt

/-! # Bounded tensor approximants have the same Lebesgue lift in the limit -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

theorem zsc_bounded_lift {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    (hlim : ∀ z, Tendsto (fun n => F n 0 z) atTop (𝓝 (f 0 z)))
    {K : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry K))
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ x y, ‖K x y‖ ≤ M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      eLpNorm (zsbLift (F n 0) K - zsbLift (f 0) K) 2 volume ≤ ENNReal.ofReal ε := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  obtain ⟨A,hA,hdec⟩ := H.decay 28
  let b (z : Phase) := max A 1 * (1 + ‖z‖)^(-(14:ℝ))
  have hb₀ (z : Phase) : 0 ≤ b z := by
    unfold b
    exact mul_nonneg (le_trans zero_le_one (le_max_right _ _)) (Real.rpow_nonneg (by positivity) _)
  have hb : Integrable b := Zmo.zmo_integrable_14.const_mul _
  have hprod : Integrable (fun p : Phase × Phase => 4*M^2*(b p.1*b p.2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (hb.mul_prod hb).const_mul _
  have hF n (hn : 1 ≤ n) (z : Phase) : F n 0 z ≤ b z := by
    simpa only [sub_zero, Real.rpow_one] using
      (Zmo.zmo_majorant (q := 0) hA
        ((H.trans n hn).positive 0 h0)
        (hdec n hn 0 h0) le_rfl (by norm_num) z)
  have hf' (z : Phase) : f 0 z ≤ b z :=
    le_of_tendsto_of_tendsto (hlim z) tendsto_const_nhds
      ((eventually_ge_atTop (1 : ℕ)).mono fun n hn => hF n hn z)
  let seq (n : ℕ) := zsbLift (F (n+1) 0) K - zsbLift (f 0) K
  have hmeas (u : Phase → ℝ) (hu : Measurable u) : Measurable (zsbLift u K) :=
    (Real.continuous_sqrt.measurable.comp ((hu.comp measurable_fst).mul
      (hu.comp measurable_snd))).mul hm
  have hG : ∀ n u, u ∈ (Set.univ : Set ℝ) → Measurable (seq n) := fun n _ _ =>
    (hmeas _ (H.meas (n+1) 0 h0)).sub
      (hmeas _ (hf.schwartz.contDiff 0 h0).continuous.measurable)
  have hnorm {u : Phase → ℝ} (hu₀ : ∀ z, 0 ≤ u z) (hu : ∀ z, u z ≤ b z)
      (p : Phase × Phase) : ‖zsbLift u K p‖ ≤ Real.sqrt (b p.1 * b p.2) * M := by
    rw [zsbLift,norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul (hu _) (hu _) (hu₀ _) (hb₀ _)))
      (hK _ _) (norm_nonneg _) (Real.sqrt_nonneg _)
  have hbound (n : ℕ) (p : Phase × Phase) :
      ‖seq n p‖ₑ ^ 2 ≤ ENNReal.ofReal (4*M^2*(b p.1*b p.2)) := by
    have hu := hnorm (fun z => ((H.trans (n+1) (by omega)).positive 0 h0 z).le)
      (hF (n+1) (by omega)) p
    have hv := hnorm (hf.nonnegative 0 h0) hf' p
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2 * (Real.sqrt (b p.1 * b p.2) * M)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
      _ = _ := by
        ring_nf
        rw [Real.sq_sqrt (mul_nonneg (hb₀ _) (hb₀ _))]
  have hfin : (∫⁻ p : Phase × Phase, ENNReal.ofReal (4*M^2*(b p.1*b p.2)) ∂volume) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hprod
      (Eventually.of_forall fun p => mul_nonneg (by positivity) (mul_nonneg (hb₀ _) (hb₀ _)))]
    exact ENNReal.ofReal_ne_top
  have hpoint (p : Phase × Phase) : Tendsto (fun n => seq n p) atTop (𝓝 0) := by
    have hFn (z : Phase) : Tendsto (fun n : ℕ => F (n + 1) 0 z) atTop (𝓝 (f 0 z)) :=
      (hlim z).comp (tendsto_add_atTop_nat 1)
    have hs : Tendsto (fun n : ℕ => Real.sqrt (F (n+1) 0 p.1 * F (n+1) 0 p.2))
        atTop (𝓝 (Real.sqrt (f 0 p.1 * f 0 p.2))) :=
      (Real.continuous_sqrt.tendsto (f 0 p.1 * f 0 p.2)).comp ((hFn p.1).mul (hFn p.2))
    have ht := (hs.mul_const (K p.1 p.2)).sub
      (tendsto_const_nhds (x := Real.sqrt (f 0 p.1 * f 0 p.2) * K p.1 p.2) (f := atTop))
    simpa [seq, zsbLift] using ht
  intro ε hε
  have h := zsk_uniform_eLpNorm (I := Set.univ) (G := fun n _ => seq n)
    hG (fun n _ _ => hbound n) hfin
    (fun p r hr => ((Metric.tendsto_nhds.mp (hpoint p) r hr)).mono fun n hn _ _ =>
      by simpa only [dist_zero_right] using hn) ε hε
  rw [eventually_atTop] at h ⊢
  obtain ⟨n,hn⟩ := h
  refine ⟨n+1,fun j hj => ?_⟩
  have he := hn (j-1) (by omega) 0 (mem_univ _)
  simpa only [seq, show j - 1 + 1 = j by omega] using he

#print axioms zsc_bounded_lift

end RieszChaos.ProofsB
