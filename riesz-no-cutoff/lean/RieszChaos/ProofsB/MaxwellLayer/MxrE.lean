module

public import RieszChaos.ProofsB.MaxwellLayer.MxrD

/-! # Time integrals of jets

The phase derivatives of `z ↦ ∫_0^s G_r z dr` are the integrals of the phase derivatives of `G_r`
(differentiation under the integral sign on small balls), and their joint continuity in `(s,z)`
follows from the continuity of the primitive of a jointly continuous integrand. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace RieszChaos.ProofsB.Mxw

/-- Clamping the time to the interval `[0,T+1]`. -/
noncomputable def mxrClamp (T : ℝ) (t : ℝ) : ℝ := max 0 (min t (T + 1))

theorem mxrClamp_mem {T : ℝ} (hT : 0 < T) (t : ℝ) : mxrClamp T t ∈ profileTimeInterval T := by
  unfold mxrClamp profileTimeInterval
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem mxrClamp_eq {T : ℝ} {t : ℝ} (ht : t ∈ profileTimeInterval T) : mxrClamp T t = t := by
  unfold mxrClamp
  rw [min_eq_left ht.2, max_eq_right ht.1]

/-- Hypotheses shared by the integration lemmas: smoothness in phase, joint continuity of all
phase derivatives, and bounds of the form `r^j` times a polynomial weight. -/
structure MxrIntHyp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (j : ℕ)
    (G : ℝ → Phase → F) : Prop where
  smooth : ∀ r ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (G r)
  cont : ∀ n : ℕ, MxrCont T n G
  bound : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r ∈ profileTimeInterval T, ∀ z : Phase,
    ‖iteratedFDeriv ℝ n (G r) z‖ ≤ C * r ^ j * japaneseBracket z ^ k

theorem mxrIntHyp_of_jet {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {j : ℕ}
    {G : ℝ → Phase → F} (h : MxrJet T j G) : MxrIntHyp T j G :=
  ⟨h.smooth, h.cont, h.bound⟩

/-- Bracket comparison on a ball: `⟨z⟩ ≤ 3 ⟨z₀⟩` for `z` in the unit ball around `z₀`. -/
theorem mxr_bracket_ball {z₀ z : Phase} (hz : z ∈ Metric.ball z₀ 1) :
    japaneseBracket z ≤ 3 * japaneseBracket z₀ := by
  have hd : ‖z - z₀‖ < 1 := by simpa [dist_eq_norm] using hz
  have h1 : ‖z.1‖ ≤ ‖z₀.1‖ + 1 := by
    have := norm_sub_norm_le z.1 z₀.1
    have h2 : ‖z.1 - z₀.1‖ ≤ ‖z - z₀‖ := by
      have := norm_fst_le (z - z₀)
      simpa using this
    linarith
  have h1' : ‖z.2‖ ≤ ‖z₀.2‖ + 1 := by
    have := norm_sub_norm_le z.2 z₀.2
    have h2 : ‖z.2 - z₀.2‖ ≤ ‖z - z₀‖ := by
      have := norm_snd_le (z - z₀)
      simpa using this
    linarith
  have hsq : japaneseBracket z ^ 2 ≤ (3 * japaneseBracket z₀) ^ 2 := by
    rw [japaneseBracket_sq, mul_pow, japaneseBracket_sq]
    have e1 : ‖z.1‖ ^ 2 ≤ (‖z₀.1‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have e2 : ‖z.2‖ ^ 2 ≤ (‖z₀.2‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1' 2
    unfold phaseNormSq
    nlinarith [sq_nonneg (‖z₀.1‖ - 1), sq_nonneg (‖z₀.2‖ - 1), sq_nonneg ‖z₀.1‖,
      sq_nonneg ‖z₀.2‖, norm_nonneg z₀.1, norm_nonneg z₀.2]
  have hb0 : 0 ≤ japaneseBracket z₀ := (japaneseBracket_pos z₀).le
  nlinarith [japaneseBracket_pos z, japaneseBracket_pos z₀]


/-- Taylor series of a time integral on a ball: the coefficients are the integrals of the
coefficients. -/
theorem mxr_int_taylor_ball {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {j : ℕ} {G : ℝ → Phase → F} (h : MxrIntHyp T j G)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z₀ : Phase) (N : ℕ) :
    HasFTaylorSeriesUpToOn (N : WithTop ℕ∞) (fun z => ∫ r in (0 : ℝ)..s, G r z)
      (fun z i => ∫ r in (0 : ℝ)..s, iteratedFDeriv ℝ i (G r) z) (Metric.ball z₀ 1) := by
  have hs0 : 0 ≤ s := hs.1
  have hsub : Ioc (0 : ℝ) s ⊆ Icc 0 (T + 1) := fun r hr => ⟨hr.1.le, le_trans hr.2 hs.2⟩
  have hIoc : ∀ r ∈ Ioc (0 : ℝ) s, r ∈ profileTimeInterval T := fun r hr => hsub hr
  choose k C hC0 hC using h.bound
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) s) with hμ
  have key := hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μ) (n := (N : WithTop ℕ∞))
    (s := Metric.ball z₀ 1)
    (F := fun z r => G r z)
    (p := fun z r i => ftaylorSeries ℝ (G r) z i)
    (bound := fun i r => (C i * 3 ^ k i * japaneseBracket z₀ ^ k i) * r ^ j)
    Metric.isOpen_ball ?_ ?_ ?_ ?_
  · have e1 : (fun z => ∫ r in (0 : ℝ)..s, G r z) = fun z => ∫ r, G r z ∂μ :=
      funext fun z => intervalIntegral.integral_of_le hs0
    have e2 : (fun z i => ∫ r in (0 : ℝ)..s, iteratedFDeriv ℝ i (G r) z) =
        fun z i => ∫ r, ftaylorSeries ℝ (G r) z i ∂μ :=
      funext fun z => funext fun i => intervalIntegral.integral_of_le hs0
    rw [e1, e2]
    exact key
  · intro z _ i _
    have hc : ContinuousOn (fun r : ℝ => iteratedFDeriv ℝ i (G r) z) (Icc 0 (T + 1)) := by
      have h1 : ContinuousOn (fun r : ℝ => (r, z)) (Icc 0 (T + 1)) :=
        continuousOn_id.prodMk continuousOn_const
      exact (h.cont i).comp h1 (fun r hr => ⟨hr, mem_univ _⟩)
    exact (hc.mono hsub).aestronglyMeasurable measurableSet_Ioc
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr z hz i hi => ?_
    have hrI := hIoc r hr
    have hb := hC i r hrI z
    have hz' := mxr_bracket_ball hz
    have hbz : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
    have hpow : japaneseBracket z ^ k i ≤ (3 * japaneseBracket z₀) ^ k i :=
      pow_le_pow_left₀ hbz hz' _
    have hr0 : 0 ≤ r ^ j := pow_nonneg hr.1.le _
    have hr0' : 0 ≤ r := hrI.1
    show ‖iteratedFDeriv ℝ i (G r) z‖ ≤ (C i * 3 ^ k i * japaneseBracket z₀ ^ k i) * r ^ j
    calc ‖iteratedFDeriv ℝ i (G r) z‖ ≤ C i * r ^ j * japaneseBracket z ^ k i := hb
      _ ≤ C i * r ^ j * ((3 * japaneseBracket z₀) ^ k i) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (hC0 i) hr0)
      _ = (C i * 3 ^ k i * japaneseBracket z₀ ^ k i) * r ^ j := by ring
  · intro i _
    exact ((by fun_prop : Continuous fun r : ℝ =>
      (C i * 3 ^ k i * japaneseBracket z₀ ^ k i) * r ^ j).integrableOn_Icc (a := 0) (b := s)).mono_set
        Ioc_subset_Icc_self
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun r hr => ?_
    have hrI := hIoc r hr
    exact (h.smooth r hrI).ftaylorSeries.of_le (by exact_mod_cast le_top)
      |>.hasFTaylorSeriesUpToOn _


/-- The phase derivatives of a time integral are the integrals of the phase derivatives. -/
theorem mxr_int_deriv_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {j : ℕ} {G : ℝ → Phase → F} (h : MxrIntHyp T j G)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) (z₀ : Phase) (n : ℕ) :
    iteratedFDeriv ℝ n (fun z => ∫ r in (0 : ℝ)..s, G r z) z₀ =
      ∫ r in (0 : ℝ)..s, iteratedFDeriv ℝ n (G r) z₀ := by
  have hN := mxr_int_taylor_ball h hs z₀ n
  have hx : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self one_pos
  have hcoef := hN.eq_iteratedFDerivWithin_of_uniqueDiffOn (le_rfl : (n : WithTop ℕ∞) ≤ n)
    Metric.isOpen_ball.uniqueDiffOn hx
  rw [iteratedFDerivWithin_of_isOpen n Metric.isOpen_ball hx] at hcoef
  exact hcoef.symm

/-- The time integral is smooth in the phase variable. -/
theorem mxr_int_contDiff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {j : ℕ} {G : ℝ → Phase → F} (h : MxrIntHyp T j G)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => ∫ r in (0 : ℝ)..s, G r z) := by
  rw [contDiff_infty]
  intro n
  rw [contDiff_iff_contDiffAt]
  intro z₀
  exact ((mxr_int_taylor_ball h hs z₀ n).contDiffOn).contDiffAt (Metric.ball_mem_nhds z₀ one_pos)

/-- The time integral is jointly continuous in time and phase, for every order. -/
theorem mxr_int_cont {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {T : ℝ} {j : ℕ} {G : ℝ → Phase → F} (hT : 0 < T) (h : MxrIntHyp T j G) (n : ℕ) :
    MxrCont T n (fun s z => ∫ r in (0 : ℝ)..s, G r z) := by
  have hcl : Continuous (fun t : ℝ => mxrClamp T t) := by
    unfold mxrClamp
    fun_prop
  have hjoint : Continuous (Function.uncurry fun (x : ℝ × Phase) (t : ℝ) =>
      iteratedFDeriv ℝ n (G (mxrClamp T t)) x.2) := by
    have hm : Continuous (fun q : (ℝ × Phase) × ℝ =>
        ((mxrClamp T q.2, q.1.2) : ℝ × Phase)) :=
      (hcl.comp continuous_snd).prodMk (continuous_snd.comp continuous_fst)
    exact (h.cont n).comp_continuous hm (fun q => ⟨mxrClamp_mem hT q.2, mem_univ _⟩)
  have hc := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hjoint (s := fun x : ℝ × Phase => x.1) continuous_fst
  unfold MxrCont
  refine hc.continuousOn.congr ?_
  rintro ⟨s, z⟩ ⟨hs, -⟩
  have hs' : s ∈ profileTimeInterval T := hs
  simp only
  rw [mxr_int_deriv_eq h hs' z n]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le hs'.1] at hr
  have hrI : r ∈ profileTimeInterval T := ⟨hr.1, le_trans hr.2 hs'.2⟩
  simp only
  rw [mxrClamp_eq hrI]

/-- The integral of a bound `C r^j` is at most `C s^(j+1)`. -/
theorem mxr_integral_pow_le {C : ℝ} (hC : 0 ≤ C) {s : ℝ} (hs0 : 0 ≤ s) (j : ℕ) :
    ∫ r in (0 : ℝ)..s, C * r ^ j ≤ C * s ^ (j + 1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero j), sub_zero]
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have h1 : s ^ (j + 1) / ((j : ℝ) + 1) ≤ s ^ (j + 1) := div_le_self (pow_nonneg hs0 _) hj
  calc C * (s ^ (j + 1) / ((j : ℝ) + 1)) ≤ C * s ^ (j + 1) := mul_le_mul_of_nonneg_left h1 hC
    _ = C * s ^ (j + 1) := rfl

/-- Norm of an interval integral against a continuous majorant. -/
theorem mxr_norm_integral_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : ℝ}
    (hs0 : 0 ≤ s) (f : ℝ → V) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ r ∈ Icc (0 : ℝ) s, ‖f r‖ ≤ g r) :
    ‖∫ r in (0 : ℝ)..s, f r‖ ≤ ∫ r in (0 : ℝ)..s, g r := by
  apply intervalIntegral.norm_integral_le_of_norm_le hs0
  · exact Filter.Eventually.of_forall fun t ht => h t ⟨ht.1.le, ht.2⟩
  · exact hg.intervalIntegrable _ _

/-- Time integrals of jets are jets of one order more (TeX: `∫_0^s`). -/
theorem mxr_int : MxrInt := by
  intro F _ _ _ T j G hT hG
  have h := mxrIntHyp_of_jet hG
  refine ⟨fun s hs => mxr_int_contDiff h hs, fun n => mxr_int_cont hT h n, fun n => ?_⟩
  obtain ⟨k, C, hC0, hC⟩ := h.bound n
  refine ⟨k, C, hC0, fun s hs z => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  rw [mxr_int_deriv_eq h hs z n]
  have hle := mxr_norm_integral_le hs0 (fun r => iteratedFDeriv ℝ n (G r) z)
    (fun r => C * r ^ j * japaneseBracket z ^ k)
    (by fun_prop)
    (fun r hr => hC r ⟨hr.1, le_trans hr.2 hs.2⟩ z)
  have hsplit : ∫ r in (0 : ℝ)..s, C * r ^ j * japaneseBracket z ^ k =
      ∫ r in (0 : ℝ)..s, (C * japaneseBracket z ^ k) * r ^ j :=
    intervalIntegral.integral_congr (fun r _ => by ring)
  have hpow := mxr_integral_pow_le (C := C * japaneseBracket z ^ k)
    (mul_nonneg hC0 (pow_nonneg (zero_le_one.trans (mxr_one_le_bracket z)) _)) hs0 j
  calc ‖∫ r in (0 : ℝ)..s, iteratedFDeriv ℝ n (G r) z‖
      ≤ ∫ r in (0 : ℝ)..s, C * r ^ j * japaneseBracket z ^ k := hle
    _ = ∫ r in (0 : ℝ)..s, (C * japaneseBracket z ^ k) * r ^ j := hsplit
    _ ≤ (C * japaneseBracket z ^ k) * s ^ (j + 1) := hpow
    _ = C * s ^ (j + 1) * japaneseBracket z ^ k := by ring

/-- Time integrals of rapidly decaying families decay, with one more power of time. -/
theorem mxr_int_decay : MxrIntDecay := by
  intro F _ _ _ T j G hT hG
  have h : MxrIntHyp T j G :=
    ⟨hG.smooth, hG.cont, fun n => by
      obtain ⟨C, hC0, hC⟩ := hG.bound n 0
      refine ⟨0, C, hC0, fun r hr z => ?_⟩
      simpa using hC r hr z⟩
  refine ⟨fun s hs => mxr_int_contDiff h hs, fun n => mxr_int_cont hT h n, fun n k => ?_⟩
  obtain ⟨C, hC0, hC⟩ := hG.bound n k
  refine ⟨C, hC0, fun s hs z => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  have hc0 : (0 : ℝ) ≤ japaneseBracket z ^ k := pow_nonneg (zero_le_one.trans (mxr_one_le_bracket z)) _
  rw [mxr_int_deriv_eq h hs z n]
  have hsmul : ∫ r in (0 : ℝ)..s, japaneseBracket z ^ k • iteratedFDeriv ℝ n (G r) z =
      japaneseBracket z ^ k • ∫ r in (0 : ℝ)..s, iteratedFDeriv ℝ n (G r) z :=
    intervalIntegral.integral_smul (japaneseBracket z ^ k) (fun r => iteratedFDeriv ℝ n (G r) z)
  have hle := mxr_norm_integral_le hs0 (fun r => japaneseBracket z ^ k • iteratedFDeriv ℝ n (G r) z)
    (fun r => C * r ^ j) (by fun_prop)
    (fun r hr => by
      rw [norm_smul, Real.norm_of_nonneg hc0]
      exact hC r ⟨hr.1, le_trans hr.2 hs.2⟩ z)
  rw [hsmul, norm_smul, Real.norm_of_nonneg hc0] at hle
  have hpow := mxr_integral_pow_le hC0 hs0 j
  calc japaneseBracket z ^ k * ‖∫ r in (0 : ℝ)..s, iteratedFDeriv ℝ n (G r) z‖
      ≤ ∫ r in (0 : ℝ)..s, C * r ^ j := hle
    _ ≤ C * s ^ (j + 1) := hpow


end RieszChaos.ProofsB.Mxw
