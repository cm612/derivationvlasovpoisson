module

public import VPFPChaos.Tracking.H2.Close.AsmSlab
public import VPFPChaos.Tracking.H2.Close.AsmTransfer
public import VPFPChaos.Tracking.X2.X2MeshAdaptedIntegral

/-!
# H2 closing, Asm4: the clamped killing rate

Joint continuity of the clamped rate on `[0,t]`, joint measurability of the regular process
`(s,p) ↦ R p s`, measurability of the stopping time `ζ`, and measurability of the killed rate
`cQ`. Further parts (bound, adaptedness of the killing integral) are in the same file.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

/-- On `[0,t]` the clamp `max 0 (min t s)` is the identity. -/
lemma trkH2a_clamp_id {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) : max 0 (min t s) = s := by
  rw [min_eq_right hs.2, max_eq_right hs.1]

/-- The clamp `max 0 (min t s)` lies in `[0,t]`. -/
lemma trkH2a_clamp_mem_t {t : ℝ} (ht : 0 ≤ t) (r : ℝ) : max 0 (min t r) ∈ Icc (0 : ℝ) t :=
  ⟨le_max_left _ _, max_le ht (min_le_left _ _)⟩

/-- On `[0,T]` the rate may use the clamped field `trkH2c_Eclamp`. -/
lemma trkH2a_rate_eq_clamp {φ : Pos → ℝ} {N n : ℕ} {T : ℝ} {E : ℝ → Pos → Pos}
    (Gfun : ℝ → Phase → Pos) (α : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (z : Fin n → Phase) :
    trkH2_rate φ N E Gfun α s z = trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α s z := by
  unfold trkH2_rate
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold trkH2_c trkH2_D
  rw [trkH2c_clamp_eq T E hs]

/-- Joint continuity of the rate with clamped time `max 0 (min t s)` and clamped field. -/
lemma trkH2a_rate_cont {φ : Pos → ℝ} {N n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    {T t ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (α : ℝ) :
    Continuous (fun x : ℝ × (Fin n → Phase) =>
      trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α (max 0 (min t x.1)) x.2) := by
  have hG : ContinuousOn (fun p : ℝ × Phase => Gfun p.1 p.2) (trkH2s_Sl t) :=
    trkH2s_Gfun_continuousOn ht hB
  have hGj : ∀ j : Fin n, Continuous fun x : ℝ × (Fin n → Phase) =>
      Gfun (max 0 (min t x.1)) (x.2 j) := by
    intro j
    have hc : Continuous fun x : ℝ × (Fin n → Phase) =>
        ((max 0 (min t x.1) : ℝ), x.2 j) :=
      (continuous_const.max (continuous_const.min continuous_fst)).prodMk
        ((continuous_apply j).comp continuous_snd)
    exact hG.comp_continuous hc (fun x => ⟨trkH2a_clamp_mem_t ht.le x.1, mem_univ _⟩)
  have hcj : ∀ j : Fin n, Continuous fun x : ℝ × (Fin n → Phase) =>
      trkH2_c φ (trkH2_a N) N (trkH2c_Eclamp T E) (fun _ => x.2) (max 0 (min t x.1)) j := by
    intro j
    have hcl : Continuous fun x : ℝ × (Fin n → Phase) =>
        ((max 0 (min t x.1) : ℝ), x.2) :=
      (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
    exact (trkH2c_continuous_c hφ hN hE j).comp hcl
  unfold trkH2_rate
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => (hcj j).inner (hGj j))

/-- The regular process `(s,p) ↦ R p s` is jointly measurable. -/
lemma trkH2a_R_joint {n : ℕ} (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    Measurable (fun x : ℝ≥0 × (Config n × Noise n) => trkX2_regSolProc I n ρ x.2 x.1) := by
  have hP := trkX2_regSolProc_isRegProcess I hρ μ W hW (z0 := id) measurable_id
  have hcont : ∀ x : Config n × Noise n, Continuous fun t : ℝ≥0 => trkX2_regSolProc I n ρ x t :=
    fun x => hP.cont x
  have hmeas : ∀ t : ℝ≥0, Measurable (fun x : Config n × Noise n => trkX2_regSolProc I n ρ x t) :=
    fun t => Measurable.mono (hP.adapted t) (filt_le t) le_rfl
  exact measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ≥0)
    (x : Config n × Noise n) => trkX2_regSolProc I n ρ x t) hcont hmeas

/-- The stopping time `ζ` is measurable. -/
lemma trkH2a_zeta_measurable {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × Pos => E p.1 p.2)) (I : Interaction) {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    Measurable (trkH2c_zeta φ m N b M0 T E I n ρ) := by
  have hst := trkH2c_zeta_isStopTime hφ hN m b M0 T hE I hρ μ W hW
  refine measurable_of_Iic fun x => ?_
  rcases eq_or_ne x ⊤ with rfl | hx
  · simp
  · rw [← ENNReal.coe_toNNReal hx]
    exact (filt_le _) _ (hst _)

/-- The killed rate `cQ` is jointly measurable in `(q,p)`. -/
lemma trkH2a_cQ_measurable {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t ν : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν)
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (α : ℝ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ] (W : Measure C(ℝ≥0, Pos))
    (hW : IsWienerMeasure W) :
    Measurable (fun x : ℝ≥0 × (Config n × Noise n) =>
      trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t x.1 x.2) := by
  have hρ : (0 : ℝ) < (N : ℝ) ^ (-4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hN0) _
  have hζ := trkH2a_zeta_measurable (m := m) (b := b) (M0 := M0) (T := T) hφ hN hE
    (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hR := trkH2a_R_joint (n := n) (trkH2c_I N n hN0 hn ν hν) hρ μ W hW
  have hrc := (trkH2a_rate_cont (T := T) (n := n) hφ hN hE hB ht α).measurable
  have hc : Measurable fun x : ℝ≥0 × (Config n × Noise n) => min x.1 t.toNNReal :=
    measurable_fst.min measurable_const
  have hG : Measurable fun x : ℝ≥0 × (Config n × Noise n) =>
      (((min x.1 t.toNNReal : ℝ≥0) : ℝ),
        trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) x.2
          (min x.1 t.toNNReal)) :=
    (NNReal.continuous_coe.measurable.comp hc).prodMk (hR.comp (hc.prodMk measurable_snd))
  have hΦ := hrc.comp hG
  have hset : MeasurableSet {x : ℝ≥0 × (Config n × Noise n) |
      (x.1 : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν x.2} :=
    measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_fst) (hζ.comp measurable_snd)
  have hkey : ∀ x : ℝ≥0 × (Config n × Noise n),
      trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t x.1 x.2 =
        if (x.1 : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν x.2 then
          trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α
            (max 0 (min t (((min x.1 t.toNNReal : ℝ≥0) : ℝ))))
            (trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) x.2
              (min x.1 t.toNNReal))
        else 0 := by
    intro x
    unfold trkH2a_cQ
    split_ifs with h
    · have hmem : (((min x.1 t.toNNReal : ℝ≥0) : ℝ)) ∈ Icc (0 : ℝ) t := by
        refine ⟨NNReal.coe_nonneg _, ?_⟩
        have h1 : min x.1 t.toNNReal ≤ t.toNNReal := min_le_right _ _
        have h2 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
        calc (((min x.1 t.toNNReal : ℝ≥0) : ℝ)) ≤ ((t.toNNReal : ℝ≥0) : ℝ) :=
              NNReal.coe_le_coe.2 h1
          _ = t := h2
      rw [trkH2a_rate_eq_clamp (T := T) Gfun α (⟨hmem.1, hmem.2.trans htT⟩) _,
        trkH2a_clamp_id hmem]
      rfl
    · rfl
  have hfun : (fun x : ℝ≥0 × (Config n × Noise n) =>
      trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t x.1 x.2) =
      fun x => if (x.1 : ℝ≥0∞) < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν x.2 then
          trkH2_rate φ N (trkH2c_Eclamp T E) Gfun α
            (max 0 (min t (((min x.1 t.toNNReal : ℝ≥0) : ℝ))))
            (trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) x.2
              (min x.1 t.toNNReal))
        else 0 := funext hkey
  rw [hfun]
  exact Measurable.ite hset hΦ measurable_const

/-- The stop-time regularised path is the regular process. -/
lemma trkH2a_R_eq_X (N n : ℕ) (hN0 : 0 < N) (hn : 0 < n) (ν : ℝ) (hν : 0 < ν) (ρ : ℝ)
    (z0 : Config n) (w : Noise n) (r : ℝ≥0) :
    trkH2c_R N n hN0 hn ν hν ρ z0 w (r : ℝ) = trkX2_regSolProc (trkH2c_I N n hN0 hn ν hν) n ρ
      (z0, w) r := by
  rfl

/-- The killed rate is bounded before the stop, uniformly in the configuration. -/
lemma trkH2a_cQ_bound {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T t : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} (hφ : trkH2_Mollifier φ) (hN : 1 ≤ N)
    (hN0 : 0 < N) (hn : 0 < n) {ν : ℝ} (hν : 0 < ν)
    (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (α : ℝ) :
    ∃ Cc : ℝ, 0 ≤ Cc ∧ ∀ (q : ℝ≥0) (p : Config n × Noise n),
      |trkH2a_cQ φ m N b M0 T E n hN0 hn ν hν Gfun α t q p| ≤ Cc := by
  obtain ⟨Mg, hMg⟩ := hB.grad_bounded
  refine ⟨|α| * ((n : ℝ) * (|trkH2_B b N| * |Mg|)), by positivity, fun q p => ?_⟩
  unfold trkH2a_cQ
  split_ifs with h
  · have hinit := trkH2c_init_of_lt hN0 hn hν p h
    have hr0 : (0 : ℝ) ≤ ((min q t.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    have hrt : ((min q t.toNNReal : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) t := by
      refine ⟨hr0, ?_⟩
      have h1 : min q t.toNNReal ≤ t.toNNReal := min_le_right _ _
      have h2 : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t ht.le
      exact (NNReal.coe_le_coe.2 h1).trans h2.le
    have hlt : ENNReal.ofReal ((min q t.toNNReal : ℝ≥0) : ℝ) <
        trkH2c_zeta φ m N b M0 T E (trkH2c_I N n hN0 hn ν hν) n ((N : ℝ) ^ (-4 : ℝ)) p := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) h
    have hnb := trkH2c_notBad_of_lt hN0 hn hν (ρ := (N : ℝ) ^ (-4 : ℝ)) p.1 p.2 hinit hr0 hlt
    rw [trkH2a_R_eq_X N n hN0 hn ν hν] at hnb
    have hnb' : ¬ trkH2_bad φ m N b (trkH2c_Eclamp T E)
        (fun _ => trkH2a_R N n hN0 hn ν hν p (min q t.toNNReal)) ((min q t.toNNReal : ℝ≥0) : ℝ) :=
      hnb
    rw [trkH2a_rate_eq_clamp (T := T) Gfun α (⟨hrt.1, hrt.2.trans htT⟩) _]
    unfold trkH2_rate
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    calc |∑ j : Fin n, inner ℝ (trkH2_c φ (trkH2_a N) N (trkH2c_Eclamp T E)
            (fun _ => trkH2a_R N n hN0 hn ν hν p (min q t.toNNReal))
            ((min q t.toNNReal : ℝ≥0) : ℝ) j)
            (Gfun ((min q t.toNNReal : ℝ≥0) : ℝ) (trkH2a_R N n hN0 hn ν hν p (min q t.toNNReal) j))|
        ≤ ∑ j : Fin n, |inner ℝ (trkH2_c φ (trkH2_a N) N (trkH2c_Eclamp T E)
            (fun _ => trkH2a_R N n hN0 hn ν hν p (min q t.toNNReal))
            ((min q t.toNNReal : ℝ≥0) : ℝ) j)
            (Gfun ((min q t.toNNReal : ℝ≥0) : ℝ) (trkH2a_R N n hN0 hn ν hν p (min q t.toNNReal) j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, |trkH2_B b N| * |Mg| := by
          refine Finset.sum_le_sum fun j _ => ?_
          refine (abs_real_inner_le_norm _ _).trans ?_
          refine mul_le_mul ?_ ?_ (norm_nonneg _) (abs_nonneg _)
          · exact (trkH2_norm_c_le_of_not_bad hnb' j).trans (le_abs_self _)
          · exact (hMg _ hrt _).trans (le_abs_self _)
      _ = (n : ℝ) * (|trkH2_B b N| * |Mg|) := by simp [mul_comm]
  · rw [abs_zero]
    positivity

end VPFPChaos.Tracking.H2.Close
