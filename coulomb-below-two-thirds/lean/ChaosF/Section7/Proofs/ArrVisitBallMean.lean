module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrVisitMean

/-! # A two-label mean with restricted receiver positions -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 MeasureTheory Filter
open scoped ENNReal Topology

theorem arr_visit_first_mark_ball {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseData T pad Cf cf f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    (x : Pos) {H : ℝ} (hH : 0 ≤ H) :
    RepulsiveChaos.markLaw f s {w | ‖w.1-x‖ ≤ H} ≤
      ENNReal.ofReal (coarseMassK Cf cf * H^3) := by
  have hh (r : ℝ) (hr : 0 < r) :
      RepulsiveChaos.markLaw f s {w | ‖w.1-x‖ ≤ r} ≤
        ENNReal.ofReal (coarseMassK Cf cf * r^3) := by
    rw [show {w : Phase | ‖w.1-x‖ ≤ r} = {w | ‖x-w.1‖ ≤ r} from by
      ext w; simp only [mem_setOf_eq, norm_sub_rev x w.1]]
    exact dns_repulsive_position_mass h.toDensData hs x r hr
  rcases hH.eq_or_lt with rfl | hp
  · have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (coarseMassK Cf cf*r^3))
        (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (coarseMassK Cf cf*0^3))) :=
      ((ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_id.pow 3))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall ?_)
    intro r hr
    have hm : {w : Phase | ‖w.1-x‖ ≤ 0} ⊆ {w | ‖w.1-x‖ ≤ r} :=
      fun _ hw => le_trans hw (mem_Ioi.mp hr).le
    exact (measure_mono hm).trans (hh r (mem_Ioi.mp hr))
  · exact hh H hp

theorem arr_visit_ball_mean (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s b T' : ℝ),
      N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (U H : ℝ), scBf N/4 ≤ U → 0 ≤ H →
      ∀ G : Finset Pos,
        (Measure.pi fun _ : Fin 2 => RepulsiveChaos.markLaw F.E.f s)
          (arr_probe_coarse N F s b T' (fun w => (∃ x ∈ G, ‖(w 0).1-x‖ ≤ H) ∧
            ‖(F.E.φ F.α s (w 0)-F.E.φ F.α s (w 1)).2‖ ≤ 4*U)) ≤
          ENNReal.ofReal (C * G.card * H^3 * scTau N * scRf N^2 * U^4) := by
  obtain ⟨D,hD,N₀,hh⟩ := arr_visit_mean_restrict P hP Bs T pad Cf cf
  let M := max 1 (coarseMassK Cf cf)
  refine ⟨D*M,mul_pos hD (zero_lt_one.trans_le (le_max_left _ _)),N₀,?_⟩
  intro F N s b T' hN h U H hU hH G
  let μ := RepulsiveChaos.markLaw F.E.f s
  let V := {w : Phase | ∃ x ∈ G, ‖w.1-x‖ ≤ H}
  have hV' : V = ⋃ x ∈ G, {w : Phase | ‖w.1-x‖ ≤ H} := by ext w; simp [V]
  have hV : MeasurableSet V := by
    rw [hV']
    exact G.measurableSet_biUnion fun x _ =>
      measurableSet_le (measurable_fst.sub measurable_const).norm measurable_const
  have hs : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hμV : μ V ≤ ENNReal.ofReal (G.card * M * H^3) := by
    rw [hV']
    calc
      _ ≤ ∑ x ∈ G, μ {w : Phase | ‖w.1-x‖ ≤ H} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ G, ENNReal.ofReal (M * H^3) := Finset.sum_le_sum fun x _ =>
        (arr_visit_first_mark_ball h.env.data hs x hH).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  refine (hh F N s b T' hN h U hU V hV).trans ?_
  have hτ : 0 ≤ scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine (show _ ≤ ENNReal.ofReal (D*scTau N*scRf N^2*U^4) *
    ENNReal.ofReal (G.card*M*H^3) from by gcongr).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end ChaosF.Proofs
