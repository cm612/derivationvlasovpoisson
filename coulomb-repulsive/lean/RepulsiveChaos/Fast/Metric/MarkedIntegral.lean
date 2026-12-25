module
public import RepulsiveChaos.Fast.Metric.MarkedAlgebra
public import RepulsiveChaos.Stress.Pressure.Action

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- Exact real representation of the finite action family. -/
theorem marked_actionFamily_toReal {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (H s : ℝ) (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (c : FrameTests d) (hc : c.Valid) :
    (actionFamily p a P H s c).toReal =
      ∫ τ in Icc 0 (H*s), ∑ b ∈ c.frames, actionDensity p a P H τ b (c.test b) := by
  obtain ⟨hf,hfin⟩ := action_facts p a ha P H s hH hs c hc
  have hb (b : Frame) (hmem : b ∈ c.frames) :
      actionFrame p a P H s b (c.test b) =
        ENNReal.ofReal (∫ τ in Icc 0 (H*s), actionDensity p a P H τ b (c.test b)) := by
    unfold actionFrame
    rw [ofReal_integral_eq_lintegral_ofReal (hf b hmem).1 (ae_restrict_of_forall_mem measurableSet_Icc (hf b hmem).2)]
  unfold actionFamily
  rw [ENNReal.toReal_sum (fun b hb' => by rw [hb b hb']; exact ENNReal.ofReal_ne_top)]
  rw [integral_finsetSum _ (fun b hb' => (hf b hb').1)]
  apply Finset.sum_congr rfl
  intro b hmem
  rw [hb b hmem, ENNReal.toReal_ofReal]
  exact setIntegral_nonneg measurableSet_Icc (hf b hmem).2

/-- M4.9: the full family at each scale is bounded by the same stress supremum. -/
theorem marked_integral_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) (H s : ℝ) (hd : d = 1 ∨ d = 2) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (hJ : stressJ p a s < ⊤) (c : FrameTests d) (hc : ∀ b ∈ c.frames, ConvexLip (c.test b)) :
    (∫ τ in Icc 0 (H * s), 2 * Real.exp 3 *
        ∑ j ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)),
          ∑ b ∈ c.frames, actionDensity p a P H τ b
            (softmaxTest (c.test b) (frameCenter a P H b) (metricRadius p)
              ((2 : ℝ) ^ j * metricKappa p))) ≤
      2 * Real.exp 3 * (metricScaleCount (metricRadius p) (metricKappa p) : ℝ) * stressJReal p a s := by
  have hN : 0 < (p.N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) ha.valid.1)
  have hR : 0 < metricRadius p := by unfold metricRadius; positivity
  have hκ : 0 < metricKappa p := by unfold metricKappa; positivity
  let F (j : ℕ) : FrameTests d := ⟨c.frames, fun b => softmaxTest (c.test b) (frameCenter a P H b)
      (metricRadius p) ((2:ℝ)^j*metricKappa p)⟩
  have hF (j : ℕ) : (F j).Valid := softmax_frameTests_valid p a P H _ _ hR (by positivity) c hc
  change (∫ τ in Icc 0 (H*s), 2*Real.exp 3 *
    ∑ j ∈ Finset.range _, ∑ b ∈ (F j).frames, actionDensity p a P H τ b ((F j).test b)) ≤ _
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun b hb => ((action_facts p a ha P H s hH hs (F j) (hF j)).1 b hb).1))]
  simp_rw [← marked_actionFamily_toReal p a ha P H s hH hs (F _) (hF _)]
  rw [show 2 * Real.exp 3 * (metricScaleCount (metricRadius p) (metricKappa p) : ℝ) * stressJReal p a s =
    (2 * Real.exp 3) * ((metricScaleCount (metricRadius p) (metricKappa p) : ℝ) * stressJReal p a s) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ∑ j ∈ Finset.range (metricScaleCount (metricRadius p) (metricKappa p)), stressJReal p a s :=
      Finset.sum_le_sum (fun j _ => ENNReal.toReal_mono hJ.ne (pressure_actionFamily_le p a P hd H s hH (F j) (hF j)))
    _ = _ := by simp

end RepulsiveChaos
