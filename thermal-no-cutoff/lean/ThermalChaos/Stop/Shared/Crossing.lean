module
public import ThermalChaos.Stop.Shared.Path
public import ThermalChaos.Stop.Shared.LastExit
public import ThermalChaos.Infra.Flow.Events

/-! Deterministic pair crossing (plan lemma `pair_crossing`, shared helper of the tagged bound).
A pair alive on `[0,t]` with initial distance `> 2b` and distance `≤ b` at time `t` has, integrated over
the times in `[0,t]` at which its distance lies in `[b, 2b]`, relative speed at least `b`.
Route: `last_exit` on `r = pairDist` (levels `2b`, `b`) gives `s₁` with `r(s₁) = 2b` and `r ≤ 2b` on `[s₁,t]`;
`c = sInf {u ∈ [s₁,t] | r u ≤ b}` (compact, nonempty) has `r(c) ≤ b` and `r > b` on `[s₁,c)`;
`pair_path_length` on `[s₁,c]` gives `∫_{s₁}^{c} |w| ≥ b`; the indicator equals `|w|` on `[s₁,c)`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem pair_crossing (g : Geometry) (hg : ValidGeometry g) (s : Sign) {N : ℕ} (hN : 2 ≤ N)
    (Z : Config g N) (t b : ℝ) (ht : 0 ≤ t) (hb : 0 < b) (hs : survives g s t Z) (i j : Fin N)
    (h0 : 2 * b < pairDist g (configPos Z) i j)
    (h1 : pairDist g (configPos (liveFlow g s t Z)) i j ≤ b) :
    ENNReal.ofReal b ≤ ∫⁻ u in Icc 0 t, if b ≤ pairDist g (configPos (liveFlow g s u Z)) i j ∧
        pairDist g (configPos (liveFlow g s u Z)) i j ≤ 2 * b then
        ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ else 0 := by
  rcases eq_or_lt_of_le ht with ht0 | htpos
  · subst ht0
    rw [liveFlow_zero g hg s Z hs] at h1
    linarith
  have hc : ContinuousOn (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) (Icc 0 t) :=
    pairDist_liveFlow_continuousOn g hg s Z t htpos hs i j
  have hs0 : survives g s 0 Z := FlowProofs.fe_survives_mono g s t 0 Z hs ⟨le_rfl, ht⟩
  have hr0 : 2 * b ≤ pairDist g (configPos (liveFlow g s 0 Z)) i j := by
    rw [liveFlow_zero g hg s Z hs0]; exact h0.le
  obtain ⟨s₁, hs₁0, hs₁t, hfs₁, hle⟩ :=
    last_exit (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) ht hc hr0 h1 (by linarith)
  have hfs₁' : pairDist g (configPos (liveFlow g s s₁ Z)) i j = 2 * b := hfs₁
  have hcS : ContinuousOn (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) (Icc s₁ t) :=
    hc.mono (Icc_subset_Icc hs₁0 le_rfl)
  have hSc : IsClosed (Icc s₁ t ∩ (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) ⁻¹' Iic b) :=
    hcS.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hScpt : IsCompact (Icc s₁ t ∩ (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) ⁻¹' Iic b) :=
    isCompact_Icc.of_isClosed_subset hSc (fun u hu => hu.1)
  have htS : t ∈ Icc s₁ t ∩ (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) ⁻¹' Iic b :=
    ⟨⟨hs₁t, le_rfl⟩, h1⟩
  have hcmem := hScpt.sInf_mem ⟨t, htS⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = sInf (Icc s₁ t ∩ (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) ⁻¹' Iic b) :=
    ⟨_, rfl⟩
  rw [← hcdef] at hcmem
  have hc1 : s₁ ≤ c := hcmem.1.1
  have hc2 : c ≤ t := hcmem.1.2
  have hcb : pairDist g (configPos (liveFlow g s c Z)) i j ≤ b := hcmem.2
  have hc0 : 0 ≤ c := hs₁0.trans hc1
  have hgt : ∀ u ∈ Ico s₁ c, b < pairDist g (configPos (liveFlow g s u Z)) i j := by
    intro u hu
    by_contra hcon
    push Not at hcon
    have huS : u ∈ Icc s₁ t ∩ (fun u => pairDist g (configPos (liveFlow g s u Z)) i j) ⁻¹' Iic b :=
      ⟨⟨hu.1, hu.2.le.trans hc2⟩, hcon⟩
    have hcu : c ≤ u := by
      rw [hcdef]
      exact csInf_le hScpt.bddBelow huS
    linarith [hu.2]
  have hle' : ∀ u ∈ Ico s₁ c, pairDist g (configPos (liveFlow g s u Z)) i j ≤ 2 * b := fun u hu =>
    hle u ⟨hu.1, hu.2.le.trans hc2⟩
  have hpl := pair_path_length g hg s hN Z s₁ c hs₁0 hc1
    (FlowProofs.fe_survives_mono g s t c Z hs ⟨hc0, hc2⟩) i j
  have hbint : b ≤ ∫ u in Icc s₁ c, ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ := by
    have h := (abs_le.1 hpl).1
    linarith
  have hT := FlowProofs.fb_trajectory_restrict g hg s N Z t htpos hs
  have hv : ContinuousOn (fun u => (liveLift g s u Z i).2 - (liveLift g s u Z j).2) (Icc 0 t) :=
    (traj_vel_continuousOn g s (FlowProofs.liftConfig g Z) t (fun t => liveLift g s t Z) hT i).sub
      (traj_vel_continuousOn g s (FlowProofs.liftConfig g Z) t (fun t => liveLift g s t Z) hT j)
  have hcont : ContinuousOn (fun u => ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖) (Icc s₁ c) :=
    (hv.norm).mono (Icc_subset_Icc hs₁0 hc2)
  have hint : IntegrableOn (fun u => ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖) (Icc s₁ c) :=
    hcont.integrableOn_Icc
  have hlow : ENNReal.ofReal b ≤
      ∫⁻ u in Icc s₁ c, ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ := by
    calc ENNReal.ofReal b
        ≤ ENNReal.ofReal (∫ u in Icc s₁ c, ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖) :=
          ENNReal.ofReal_le_ofReal hbint
      _ = _ := ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (fun u => norm_nonneg _))
  have hIco : ∫⁻ u in Icc s₁ c, ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ =
      ∫⁻ u in Ico s₁ c, ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ :=
    (setLIntegral_congr (Ico_ae_eq_Icc' Real.volume_singleton)).symm
  have hsub : Ico s₁ c ⊆ Icc 0 t := fun u hu => ⟨le_trans hs₁0 hu.1, hu.2.le.trans hc2⟩
  calc ENNReal.ofReal b ≤ _ := hlow
    _ = ∫⁻ u in Ico s₁ c, ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ := hIco
    _ = ∫⁻ u in Ico s₁ c, (if b ≤ pairDist g (configPos (liveFlow g s u Z)) i j ∧
          pairDist g (configPos (liveFlow g s u Z)) i j ≤ 2 * b then
          ENNReal.ofReal ‖(liveFlow g s u Z i).2 - (liveFlow g s u Z j).2‖ else 0) :=
        setLIntegral_congr_fun measurableSet_Ico (fun u hu => (if_pos ⟨(hgt u hu).le, hle' u hu⟩).symm)
    _ ≤ _ := lintegral_mono_set hsub

end ThermalChaos.StopProofs
