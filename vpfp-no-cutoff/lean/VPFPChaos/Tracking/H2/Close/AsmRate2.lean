module

public import VPFPChaos.Tracking.H2.Close.AsmRate

/-!
# H2 closing, Asm4 (second part): adaptedness of the killing integral

Continuity off the killing time of the switched rate, adaptedness of `cQ` at fixed time, and the
final Asm4 statement `trkH2a_rate_facts` (bounded, jointly measurable, adapted killing integral).
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- A function which is the continuous `G` switched by the event `{s.toNNReal < ζ0}` is
continuous at every point other than `ζ0.toReal`. -/
lemma trkH2a_indicator_cont {ζ0 : ℝ≥0∞} {G : ℝ → ℝ} (hG : Continuous G) {u : ℝ}
    (hu : u ≠ ζ0.toReal) :
    ContinuousAt (fun s : ℝ => if (s.toNNReal : ℝ≥0∞) < ζ0 then G s else 0) u := by
  have hg : Continuous fun s : ℝ => (s.toNNReal : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp continuous_real_toNNReal
  by_cases hP : (u.toNNReal : ℝ≥0∞) < ζ0
  · have hev : ∀ᶠ s in 𝓝 u, (s.toNNReal : ℝ≥0∞) < ζ0 :=
      (hg.tendsto u).eventually (Iio_mem_nhds hP)
    refine (hG.continuousAt (x := u)).congr ?_
    filter_upwards [hev] with s hs
    exact (if_pos hs).symm
  · have hle : ζ0 ≤ (u.toNNReal : ℝ≥0∞) := not_lt.mp hP
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hev : ∀ᶠ s in 𝓝 u, ζ0 < (s.toNNReal : ℝ≥0∞) :=
        (hg.tendsto u).eventually_const_lt hlt
      refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [hev] with s hs
      exact (if_neg (not_lt.mpr hs.le)).symm
    · have hu0 : u < 0 := by
        by_contra hnn
        push_neg at hnn
        apply hu
        rw [heq, ENNReal.coe_toReal, Real.coe_toNNReal u hnn]
      have hz : u.toNNReal = 0 := Real.toNNReal_of_nonpos hu0.le
      have h0 : ζ0 = 0 := by rw [heq, hz, ENNReal.coe_zero]
      refine ContinuousAt.congr (continuousAt_const (y := (0 : ℝ))) ?_
      filter_upwards [eventually_lt_nhds hu0] with s hs
      have hs0 : s.toNNReal = 0 := Real.toNNReal_of_nonpos hs.le
      rw [if_neg (by rw [hs0, h0]; exact lt_irrefl _)]

/-- The minimum of a nonnegative time with `t` lies in `[0,t]`. -/
lemma trkH2a_min_mem {t : ℝ} (ht : 0 ≤ t) (c : ℝ≥0) :
    ((min c t.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) t := by
  refine ⟨NNReal.coe_nonneg _, ?_⟩
  have h1 : min c t.toNNReal ≤ t.toNNReal := min_le_right _ _
  have h2 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht
  exact (NNReal.coe_le_coe.2 h1).trans h2.le

/-- The rate at the clamped time `min c t` equals the clamped-field rate at `max 0 (min t ·)`. -/
lemma trkH2a_rate_clamp_min {φ : Pos → ℝ} {N n : ℕ} {T t : ℝ} {E : ℝ → Pos → Pos}
    (Gfun : ℝ → Phase → Pos) (α : ℝ) (ht : 0 ≤ t) (htT : t ≤ T) (c : ℝ≥0)
    (z : Fin n → Phase) :
    trkH2_rate φ N E Gfun α ((min c t.toNNReal : ℝ≥0) : ℝ) z =
      trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α
        (max 0 (min t ((min c t.toNNReal : ℝ≥0) : ℝ))) z := by
  have hmem := trkH2a_min_mem ht c
  rw [trkH2a_clamp_id hmem]
  exact trkH2a_rate_eq_clamp (T := T) (φ := φ) (N := N) (n := n) Gfun α
    ⟨hmem.1, hmem.2.trans htT⟩ z

/-- The killed rate `cQ` at fixed time is `ℱ_s`-measurable. -/
lemma trkH2a_cQ_adapted {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (α : ℝ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (s : ℝ≥0) :
    Measurable[filt (U := Config n) (N := n) s] (fun p : Config n × Noise n =>
      trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t s p) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hst := trkH2c_zeta_isStopTime hφ hN m b M0 T hE (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hP := trkX2_regSolProc_isRegProcess (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
    (z0 := id) measurable_id
  have hmin : min s t.toNNReal ≤ s := min_le_left _ _
  have hRm : Measurable[filt (U := Config n) (N := n) s]
      (fun p : Config n × Noise n => trkH2a_R N n hN0 hn ν hν p (min s t.toNNReal)) :=
    Measurable.mono (hP.adapted (min s t.toNNReal)) (filt_mono hmin) le_rfl
  have hcz : Continuous fun z : Fin n → Phase =>
      (((min s t.toNNReal : ℝ≥0) : ℝ), z) :=
    Continuous.prodMk continuous_const continuous_id
  have hz := (trkH2a_rate_cont (T := T) (n := n) hφ hN hE hB ht α).comp hcz
  have hX : Measurable[filt (U := Config n) (N := n) s] (fun p : Config n × Noise n =>
      trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α
        (max 0 (min t ((min s t.toNNReal : ℝ≥0) : ℝ)))
        (trkH2a_R N n hN0 hn ν hν p (min s t.toNNReal))) :=
    hz.measurable.comp hRm
  have hset : MeasurableSet[filt (U := Config n) (N := n) s]
      {p : Config n × Noise n | (s : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p} := by
    have hcomp : {p : Config n × Noise n | (s : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p}
        = {p | trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p
            ≤ (s : ℝ≥0∞)}ᶜ := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
      rfl
    rw [hcomp]
    exact (hst s).compl
  have hcq : (fun p : Config n × Noise n => trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t s p)
      = fun p => if (s : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α
            (max 0 (min t ((min s t.toNNReal : ℝ≥0) : ℝ)))
            (trkH2a_R N n hN0 hn ν hν p (min s t.toNNReal))
        else 0 := by
    funext p
    unfold trkH2a_cQ
    by_cases h : (s : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p
    · rw [if_pos h, if_pos h, trkH2a_rate_clamp_min Gfun α ht.le htT s]
    · rw [if_neg h, if_neg h]
  rw [hcq]
  exact Measurable.ite hset hX measurable_const

/-- The integrand of the killing integral `trkH2a_A` as a function of the time. -/
noncomputable def trkH2a_Fint (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) (n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν)
    (Gfun : ℝ → Phase → Pos) (α t : ℝ) (u : ℝ) (p : Config n × Noise n) : ℝ :=
  if live (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p) u then
    trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t u.toNNReal p
  else 0

/-- The killing integral `trkH2a_A` is `ℱ_s`-measurable for every `s`. -/
lemma trkH2a_A_adapted {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (α : ℝ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) (s : ℝ≥0) :
    Measurable[filt (U := Config n) (N := n) s] (fun p : Config n × Noise n =>
      trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (s : ℝ) p) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hζ := trkH2a_zeta_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE
    (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hP := trkX2_regSolProc_isRegProcess (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
    (z0 := id) measurable_id
  obtain ⟨Cc, hCc0, hCc⟩ := trkH2a_cQ_bound (m := m) (b := b) (M0 := M0) (T := T) hφ hN hN0 hn
    hν hE hB ht htT α
  have hFmeas : Measurable fun q : ℝ × (Config n × Noise n) =>
      trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t q.1 q.2 := by
    have hset : MeasurableSet {q : ℝ × (Config n × Noise n) |
        ((q.1.toNNReal : ℝ≥0) : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν q.2} :=
      measurableSet_lt (measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp
        measurable_fst)) (hζ.comp measurable_snd)
    have hcomp : Measurable fun q : ℝ × (Config n × Noise n) => (q.1.toNNReal, q.2) :=
      (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
    exact Measurable.ite hset
      ((trkH2a_cQ_measurable (m := m) (b := b) (M0 := M0) (T := T) (t := t) hφ hN hE hN0 hn hν
        hB ht htT α μ W hW).comp hcomp) measurable_const
  have hFad : ∀ s' : ℝ≥0, StronglyMeasurable[filt (U := Config n) (N := n) s']
      (fun p => trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t (s' : ℝ) p) := by
    intro s'
    apply Measurable.stronglyMeasurable
    have hc := trkH2a_cQ_adapted (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE hN0 hn hν hB
      ht htT α μ W hW s'
    have heq : (fun p => trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t (s' : ℝ) p) =
        fun p => trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t s' p := by
      funext p
      unfold trkH2a_Fint live
      rw [Real.toNNReal_coe]
      by_cases h : (s' : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p
      · rw [if_pos h, trkH2a_cQ, if_pos h]
      · rw [if_neg h, trkH2a_cQ, if_neg h]
    rw [heq]
    exact hc
  have hFbd : ∃ B : ℝ, ∀ (u : ℝ) (p : Config n × Noise n),
      |trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t u p| ≤ B := by
    refine ⟨Cc, fun u p => ?_⟩
    unfold trkH2a_Fint live
    split_ifs with h
    · exact hCc _ _
    · rw [abs_zero]
      exact hCc0
  have hFcont : ∀ p : Config n × Noise n, ∀ u : ℝ,
      u ≠ (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p).toReal →
      ContinuousAt (fun u' : ℝ => trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t u' p) u := by
    intro p u hu
    have hmc : Continuous fun s' : ℝ => min s'.toNNReal t.toNNReal :=
      continuous_real_toNNReal.min continuous_const
    have hRc : Continuous fun s' : ℝ => trkH2a_R N n hN0 hn ν hν p (min s'.toNNReal t.toNNReal) :=
      (hP.cont p).comp hmc
    have hm2 : Continuous fun s' : ℝ => ((min s'.toNNReal t.toNNReal : ℝ≥0) : ℝ) :=
      NNReal.continuous_coe.comp hmc
    have hGc := (trkH2a_rate_cont (T := T) (n := n) hφ hN hE hB ht α).comp (hm2.prodMk hRc)
    have heq : (fun u' : ℝ => trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t u' p) =
        fun u' => if (u'.toNNReal : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p then
          trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α
            (max 0 (min t ((min u'.toNNReal t.toNNReal : ℝ≥0) : ℝ)))
            (trkH2a_R N n hN0 hn ν hν p (min u'.toNNReal t.toNNReal))
        else 0 := by
      funext u'
      by_cases h : (u'.toNNReal : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p
      · simp only [trkH2a_Fint, live, trkH2a_cQ, h, if_true]
        rw [trkH2a_rate_clamp_min Gfun α ht.le htT]
      · simp only [trkH2a_Fint, live, trkH2a_cQ, h, if_false]
    rw [heq]
    exact trkH2a_indicator_cont (G := fun s' : ℝ => trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α
      (max 0 (min t ((min s'.toNNReal t.toNNReal : ℝ≥0) : ℝ)))
      (trkH2a_R N n hN0 hn ν hν p (min s'.toNNReal t.toNNReal))) hGc hu
  have hmain := trkX2_adapted_intervalIntegral (U := Config n) (N := n) (t := s)
    (F := fun u p => trkH2a_Fint φ m N b M0 T E n hN0 hn ν hν Gfun α t u p) hFad hFmeas hFbd
    (fun p => (trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p).toReal) hFcont
  exact hmain.measurable

/-- Asm4: the clamped killing rate is bounded, jointly measurable, and its killing integral is
adapted to the terminal past filtration. -/
theorem trkH2a_rate_facts {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (α : ℝ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧
      (∀ (q : ℝ≥0) (p : Config n × Noise n),
        |trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t q p| ≤ Cc) ∧
      Measurable (fun x : ℝ≥0 × (Config n × Noise n) =>
        trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t x.1 x.2) ∧
      ∀ s : ℝ≥0, Measurable[filt (U := Config n) (N := n) s] (fun p : Config n × Noise n =>
        trkH2a_A φ m N b M0 T E n hN0 hn ν hν Gfun α t (s : ℝ) p) := by
  obtain ⟨Cc, hCc0, hCc⟩ := trkH2a_cQ_bound (m := m) (b := b) (M0 := M0) (T := T) hφ hN hN0 hn
    hν hE hB ht htT α
  exact ⟨Cc, hCc0, hCc, trkH2a_cQ_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE hN0
    hn hν hB ht htT α μ W hW, fun s => trkH2a_A_adapted (m := m) (b := b) (M0 := M0) (T := T) hφ
    hN hE hN0 hn hν hB ht htT α μ W hW s⟩

end VPFPChaos.Tracking.H2.Close
