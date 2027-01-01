module

public import VPFPChaos.Tracking.X2.X2MeshCondAuxBase

/-!
# X2: auxiliary facts for the cutoff mesh argument (continued)

This module continues the deterministic facts relating the canonical solution,
the regularised stopped processes and the increasing good events used in
`X2MeshCond.lean`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff MeasureTheory
  ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- The rate coefficient `if live ζ s then rate (Zr s) (forceReg (Zr s)) else 0` is
continuous at every real time except (possibly) the exit time. -/
lemma trkX2_rateCut_continuousAt
    {N : ℕ} (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    {ζ : Samp (Config N) N → ℝ≥0∞}
    {Zr : ℝ≥0 → Samp (Config N) N → Config N}
    (hZr : ∀ p, Continuous fun t : ℝ≥0 => Zr t p)
    {rate : Config N → (Fin N → Pos) → ℝ}
    (hrate : Continuous fun q : Config N × (Fin N → Pos) => rate q.1 q.2)
    (p : Samp (Config N) N) :
    ∀ u : ℝ, u ≠ (if ζ p = ⊤ then -1 else (ζ p).toReal) →
      ContinuousAt (fun s : ℝ =>
        if live (ζ p) s then
          rate (Zr (Real.toNNReal s) p) (forceReg I N ρ (Zr (Real.toNNReal s) p))
        else 0) u := by
  intro u hu
  obtain ⟨L, hL⟩ := forceReg_lipschitz (N := N) I hρ
  let g : ℝ → ℝ := fun s =>
    rate (Zr (Real.toNNReal s) p) (forceReg I N ρ (Zr (Real.toNNReal s) p))
  have hgcont : Continuous g := by
    have hpair : Continuous (fun s : ℝ =>
        (Zr (Real.toNNReal s) p, forceReg I N ρ (Zr (Real.toNNReal s) p))) := by
      refine Continuous.prodMk ?_ ?_
      · exact (hZr p).comp continuous_real_toNNReal
      · exact hL.continuous.comp ((hZr p).comp continuous_real_toNNReal)
    exact hrate.comp hpair
  have hg : ContinuousAt g u := hgcont.continuousAt
  by_cases htop : ζ p = ⊤
  · have hlive_all : ∀ s : ℝ, live (ζ p) s := by
      intro s
      unfold live
      rw [htop]
      exact ENNReal.coe_lt_top
    have hfun : (fun s : ℝ => if live (ζ p) s then
        rate (Zr (Real.toNNReal s) p) (forceReg I N ρ (Zr (Real.toNNReal s) p))
          else 0) = g := by
      funext s
      rw [ite_eq_left (hlive_all s)]
    rw [hfun]
    exact hg
  · have hu' : u ≠ (ζ p).toReal := by simpa [htop] using hu
    set r : ℝ := (ζ p).toReal with hrdef
    by_cases hr : r = 0
    · have hNN : (ζ p).toNNReal = 0 := by
        have hcoeeq : ((ζ p).toNNReal : ℝ) = 0 := by
          simpa [ENNReal.toReal, hrdef] using hr
        exact NNReal.coe_eq_zero.mp hcoeeq
      have hζ0 : ζ p = 0 := by
        rw [← ENNReal.coe_toNNReal htop, hNN]
        simp
      have hfalse : ∀ s : ℝ, ¬ live (ζ p) s := by
        intro s
        unfold live
        rw [hζ0]
        simp
      have hfun : (fun s : ℝ => if live (ζ p) s then
          rate (Zr (Real.toNNReal s) p) (forceReg I N ρ (Zr (Real.toNNReal s) p))
            else 0) = fun _ => 0 := by
        funext s
        exact ite_eq_right (hfalse s)
      rw [hfun]
      exact continuousAt_const
    · have hrpos : 0 < r := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr)
      have hlive_iff : ∀ s : ℝ, live (ζ p) s ↔ s < r := by
        intro s
        unfold live
        have hlt := ENNReal.toReal_lt_toReal
          (a := (s.toNNReal : ℝ≥0∞)) (b := ζ p) (by simp) htop
        rw [← hlt]
        change ((s.toNNReal : ℝ≥0) : ℝ) < r ↔ s < r
        by_cases hs : 0 ≤ s
        · simp [Real.coe_toNNReal, hs]
        · have hs' : s < 0 := not_le.mp hs
          have hto : ((s.toNNReal : ℝ≥0) : ℝ) = 0 := by
            simp [Real.toNNReal_of_nonpos hs'.le]
          rw [hto]
          constructor <;> intro _ <;> linarith
      rcases lt_or_gt_of_ne hu' with hlt | hgt
      · have hev : ∀ᶠ s in 𝓝 u, live (ζ p) s := by
          filter_upwards [Iio_mem_nhds hlt] with s hs
          exact (hlive_iff s).2 hs
        have hEq : (fun s : ℝ => if live (ζ p) s then
            rate (Zr (Real.toNNReal s) p) (forceReg I N ρ (Zr (Real.toNNReal s) p))
              else 0) =ᶠ[𝓝 u] g := by
          filter_upwards [hev] with s hs
          exact ite_eq_left hs
        exact hg.congr_of_eventuallyEq hEq
      · have hev : ∀ᶠ s in 𝓝 u, ¬ live (ζ p) s := by
          filter_upwards [Ioi_mem_nhds hgt] with s hs
          exact fun h => not_lt_of_ge hs.le ((hlive_iff s).1 h)
        have hEq : (fun s : ℝ => if live (ζ p) s then
            rate (Zr (Real.toNNReal s) p) (forceReg I N ρ (Zr (Real.toNNReal s) p))
              else 0) =ᶠ[𝓝 u] fun _ => 0 := by
          filter_upwards [hev] with s hs
          exact ite_eq_right hs
        exact continuousAt_const.congr_of_eventuallyEq hEq

/-- Adaptedness of the cumulative cutoff rate integral in the stopped cutoff setup. -/
lemma trkX2_A_adapted_of_stopProc
    {N : ℕ} {μ : Measure (Config N)} [IsProbabilityMeasure μ]
    {W : Measure C(ℝ≥0, Pos)}
    {I : Interaction} {ρ : ℝ} (hρ : 0 < ρ)
    {ζ : Samp (Config N) N → ℝ≥0∞}
    {Zr : ℝ≥0 → Samp (Config N) N → Config N}
    (hZr_ad : ∀ t, Measurable[filt (U := Config N) (N := N) t] (Zr t))
    (hZr_cont : ∀ p, Continuous fun t : ℝ≥0 => Zr t p)
    {C Mv : ℝ}
    (hS : StoppedSys (le_refl N) I.σ μ W ζ
       (fun t p i => Zr (stopT (ζ p) t) p i)
       (fun t p i => if live (ζ p) (t : ℝ) then forceReg I N ρ (Zr t p) i else 0)
       C Mv)
    {rate : Config N → (Fin N → Pos) → ℝ}
    (hrate : Continuous fun q : Config N × (Fin N → Pos) => rate q.1 q.2)
    {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hc_bd : ∀ (u : ℝ≥0) (p : Samp (Config N) N), live (ζ p) u →
       |rate (Zr u p) (forceReg I N ρ (Zr u p))| ≤ Cc) :
    ∀ t : ℝ≥0, Measurable[filt (U := Config N) (N := N) t]
      (fun p => ∫ u in (0 : ℝ)..(t : ℝ),
        if live (ζ p) u then
          rate (Zr (Real.toNNReal u) p) (forceReg I N ρ (Zr (Real.toNNReal u) p))
        else 0) := by
  obtain ⟨L, hL⟩ := forceReg_lipschitz (N := N) I hρ
  intro t
  refine (trkX2_adapted_intervalIntegral (U := Config N) (N := N) (t := t)
    (F := fun u p => if live (ζ p) u then
      rate (Zr (Real.toNNReal u) p) (forceReg I N ρ (Zr (Real.toNNReal u) p))
      else 0) ?_ ?_ ?_ (fun p => if ζ p = ⊤ then -1 else (ζ p).toReal) ?_).measurable
  · intro s
    have hEq : (fun p : Config N × Noise N =>
          if live (ζ p) (s : ℝ) then
            rate (Zr (Real.toNNReal (s : ℝ)) p) (forceReg I N ρ (Zr (Real.toNNReal (s : ℝ)) p))
          else 0)
        = fun p => if live (ζ p) (s : ℝ) then
            rate (Zr s p) (forceReg I N ρ (Zr s p)) else 0 := by
      funext p
      rw [Real.toNNReal_coe]
    rw [hEq]
    have hZm : Measurable[filt (U := Config N) (N := N) s] (Zr s) := hZr_ad s
    have hFm : Measurable[filt (U := Config N) (N := N) s]
        (fun p => (Zr s p, forceReg I N ρ (Zr s p))) :=
      hZm.prodMk ((hL.continuous.measurable).comp hZm)
    have hrateM : Measurable[filt (U := Config N) (N := N) s]
        (fun p => rate (Zr s p) (forceReg I N ρ (Zr s p))) :=
      hrate.measurable.comp hFm
    have hliveM : MeasurableSet[filt (U := Config N) (N := N) s]
        {p : Config N × Noise N | live (ζ p) (s : ℝ)} := by
      have heq : {p : Config N × Noise N | live (ζ p) (s : ℝ)} =
          {p : Config N × Noise N | ζ p ≤ (s : ℝ≥0∞)}ᶜ := by
        ext p
        unfold live
        rw [Real.toNNReal_coe]
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff]
        constructor
        · intro h; exact not_le.mpr h
        · intro h; exact not_le.mp h
      rw [heq]
      exact (hS.stop s).compl
    have hite : Measurable[filt (U := Config N) (N := N) s]
        (fun p => if live (ζ p) (s : ℝ) then
          rate (Zr s p) (forceReg I N ρ (Zr s p)) else 0) :=
      Measurable.ite hliveM hrateM measurable_const
    exact hite.stronglyMeasurable
  · have hlive := trkX2_measurableSet_live_real hS.stop
    have hcont_u : ∀ p : Config N × Noise N, Continuous fun u : ℝ =>
        rate (Zr (Real.toNNReal u) p) (forceReg I N ρ (Zr (Real.toNNReal u) p)) := by
      intro p
      have hpair : Continuous fun u : ℝ =>
          (Zr (Real.toNNReal u) p, forceReg I N ρ (Zr (Real.toNNReal u) p)) := by
        refine Continuous.prodMk ?_ ?_
        · exact (hZr_cont p).comp continuous_real_toNNReal
        · exact hL.continuous.comp ((hZr_cont p).comp continuous_real_toNNReal)
      exact hrate.comp hpair
    have hmeas_p : ∀ u : ℝ, Measurable fun p : Config N × Noise N =>
        rate (Zr (Real.toNNReal u) p) (forceReg I N ρ (Zr (Real.toNNReal u) p)) := by
      intro u
      have hZm : Measurable (Zr (Real.toNNReal u)) :=
        (hZr_ad (Real.toNNReal u)).mono
          (VPFPChaos.Dynkin.filt_le (U := Config N) (N := N) (Real.toNNReal u)) le_rfl
      have hFm : Measurable fun p : Config N × Noise N =>
          (Zr (Real.toNNReal u) p, forceReg I N ρ (Zr (Real.toNNReal u) p)) :=
        hZm.prodMk ((hL.continuous.measurable).comp hZm)
      exact hrate.measurable.comp hFm
    have hjoint : Measurable fun q : ℝ × Config N × Noise N =>
        rate (Zr (Real.toNNReal q.1) q.2) (forceReg I N ρ (Zr (Real.toNNReal q.1) q.2)) :=
      Dynkin.joint_of_cont hcont_u hmeas_p
    exact Measurable.ite hlive hjoint measurable_const
  · refine ⟨Cc, fun u p => ?_⟩
    by_cases hl : live (ζ p) u
    · rw [if_pos hl]
      have hl' : live (ζ p) ((Real.toNNReal u : ℝ≥0)) := by
        unfold live at hl ⊢
        rwa [Real.toNNReal_coe]
      exact hc_bd (Real.toNNReal u) p hl'
    · rw [if_neg hl]
      simpa using hCc
  · intro p u hu
    exact trkX2_rateCut_continuousAt I hρ hZr_cont (rate := rate) hrate p u hu

/-- Exponential-martingale corollary of the stopped signed Dynkin identity for the
specific `N`-particle stopped system used in the cutoff argument. -/
theorem trkX2_weighted_identity_of_stopped
    {N : ℕ} {ν : ℝ} (hν : 0 ≤ ν)
    {μ : Measure (Config N)} [IsProbabilityMeasure μ]
    {W : Measure C(ℝ≥0, Pos)} (hW : IsWienerMeasure W)
    {ζ : Samp (Config N) N → ℝ≥0∞}
    {Z : ℝ≥0 → Samp (Config N) N → Fin N → Phase}
    {b : ℝ≥0 → Samp (Config N) N → Fin N → Pos} {C M : ℝ}
    (hS : StoppedSys (le_refl N) ν μ W ζ Z b C M)
    {ψ : Config N → ℝ} {K : ℝ} (hψ : Dynkin.IsC3b ψ K)
    {c : ℝ≥0 → Samp (Config N) N → ℝ} {Cc : ℝ} (hCc : 0 ≤ Cc)
    (hcm : Measurable fun q : ℝ≥0 × Samp (Config N) N => c q.1 q.2)
    (hcb : ∀ u p, |c u p| ≤ Cc)
    {A : ℝ≥0 → Samp (Config N) N → ℝ}
    (hAdef : ∀ p (t : ℝ≥0), A t p =
      ∫ u in (0 : ℝ)..(t : ℝ), if live (ζ p) u then c u.toNNReal p else 0)
    (hAad : ∀ t, Measurable[filt (U := Config N) (N := N) t] (A t))
    {s t : ℝ≥0} (hst : s ≤ t)
    {G : Samp (Config N) N → ℝ}
    (hG : Measurable[filt (U := Config N) (N := N) s] G)
    {B : ℝ} (hB : ∀ p, |G p| ≤ B)
    (hgen : ∀ (u : ℝ≥0) (p : Samp (Config N) N), live (ζ p) u →
      Dynkin.genK ν ψ (Z u p) (b u p) = c u p * ψ (Z u p)) :
    ∫ p, G p * (Real.exp (-A t p) * ψ (Z t p)) ∂(Dynkin.Pr μ W)
      = ∫ p, G p * (Real.exp (-A s p) * ψ (Z s p)) ∂(Dynkin.Pr μ W) := by
  have h := trkX2_dynkin_killed_signed_stopped
    (U := Config N) (k := N) (N := N) (hk := le_refl N)
    hW hS hν hψ hCc hcm hcb hAdef hAad hst hG hB
  have hzero : (∫ p, G p * (∫ u in (s : ℝ)..(t : ℝ),
      if live (ζ p) u then Real.exp (-A u.toNNReal p) *
        (Dynkin.genK ν ψ (Z u.toNNReal p) (b u.toNNReal p)
          - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0) ∂(Dynkin.Pr μ W)) = 0 := by
    have hfun : (fun p : Samp (Config N) N => G p * (∫ u in (s : ℝ)..(t : ℝ),
        if live (ζ p) u then Real.exp (-A u.toNNReal p) *
          (Dynkin.genK ν ψ (Z u.toNNReal p) (b u.toNNReal p)
            - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0)) = fun _ => 0 := by
      funext p
      have hinner : (∫ u in (s : ℝ)..(t : ℝ),
          if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (Dynkin.genK ν ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0) = 0 := by
        have hz : (fun u : ℝ => if live (ζ p) u then Real.exp (-A u.toNNReal p) *
            (Dynkin.genK ν ψ (Z u.toNNReal p) (b u.toNNReal p)
              - c u.toNNReal p * ψ (Z u.toNNReal p)) else 0) = fun _ => 0 := by
          funext u
          by_cases hu : live (ζ p) u
          · have hu' : live (ζ p) ((Real.toNNReal u : ℝ≥0)) := by
              unfold live at hu ⊢
              rwa [Real.toNNReal_coe]
            rw [ite_eq_left hu, hgen (Real.toNNReal u) p hu', sub_self, mul_zero]
          · rw [ite_eq_right hu]
        rw [hz]
        simp
      rw [hinner, mul_zero]
    rw [hfun]
    simp
  rw [hzero] at h
  exact sub_eq_zero.mp h

end VPFPChaos.Tracking.X2
