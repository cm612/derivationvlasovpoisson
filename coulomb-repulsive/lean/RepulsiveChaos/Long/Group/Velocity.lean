module
public import RepulsiveChaos.Long.Group.Mass
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- The external force norm `‖a.f (τ/H) i‖` is integrable on `[0, H s]`. -/
theorem ext_norm_integrableOn {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    IntegrableOn (fun τ => ‖a.f (τ / H) i‖) (Icc 0 (H * s)) := by
  have hH0 : 0 < H := speed_pos hH
  set g : ℝ → Pos := (Icc 0 p.T).indicator (fun u => a.f u i) with hgdef
  have hg : Integrable g := (ha.ext_int i).integrable_indicator measurableSet_Icc
  have hgH : Integrable (fun x => g (x / H)) := hg.comp_div hH0.ne'
  have hnorm : Integrable (fun x => ‖g (x / H)‖) := hgH.norm
  refine hnorm.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Icc
  have hxT : x / H ∈ Icc 0 p.T := by
    refine ⟨div_nonneg hx.1 hH0.le, ?_⟩
    have : x / H ≤ s := (div_le_iff₀ hH0).2 (by linarith [hx.2, mul_comm H s])
    exact this.trans hs.2
  simp only [hgdef, Set.indicator_of_mem hxT]

/-- Velocity increment as an integral of the scaled acceleration. -/
theorem scaledV_sub_eq {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) {t u : ℝ}
    (ht : t ∈ Icc 0 (H * s)) (hu : u ∈ Icc 0 (H * s)) :
    scaledV a H u i - scaledV a H t i = ∫ σ in t..u, scaledAccel p a H σ i := by
  have hHs0 : 0 ≤ H * s := by linarith [ht.1, ht.2]
  have h0 := StressChord.scaledAccel_intervalIntegrable p a ha hH hs i
  have ivI : ∀ x ∈ Icc 0 (H * s), IntervalIntegrable (fun σ => scaledAccel p a H σ i) volume 0 x :=
    fun x hx => h0.mono_set (by
      rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hHs0]; exact Set.Icc_subset_Icc le_rfl hx.2)
  have hsub := intervalIntegral.integral_interval_sub_left (ivI u hu) (ivI t ht)
  rw [StressChord.scaledV_repr p a ha hH hs i u hu, StressChord.scaledV_repr p a ha hH hs i t ht]
  rw [← hsub]
  abel

/-- Norm bound for the velocity increment against an integrable majorant of the acceleration. -/
theorem scaledV_sub_norm_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) {t u : ℝ}
    (ht : t ∈ Icc 0 (H * s)) (hu : u ∈ Icc 0 (H * s)) (htu : t ≤ u) (bound : ℝ → ℝ)
    (hb : IntervalIntegrable bound volume t u)
    (hbnd : ∀ σ ∈ Icc t u, ‖scaledAccel p a H σ i‖ ≤ bound σ) :
    ‖scaledV a H u i - scaledV a H t i‖ ≤ ∫ σ in t..u, bound σ := by
  rw [scaledV_sub_eq p a ha hH hs i ht hu]
  exact intervalIntegral.norm_integral_le_of_norm_le htu
    (Filter.Eventually.of_forall fun σ hσ => hbnd σ ⟨hσ.1.le, hσ.2⟩) hb


theorem div_mem_Tw {p : StressParams} {H s σ : ℝ} (hH0 : 0 < H) (hs : s ∈ Icc 0 p.T)
    (hσ : σ ∈ Icc 0 (H * s)) : σ / H ∈ Icc 0 p.T :=
  ⟨div_nonneg hσ.1 hH0.le, ((div_le_iff₀ hH0).2 (by linarith [hσ.2, mul_comm H s])).trans hs.2⟩

/-- Window bound for the velocity of an anchor `A` over `[t,u]` inside the group interior:
the mass term is controlled by conjunct 7, the inverse depth term by `inverse_depth_integral`,
and the external term by the cleanLong cell bound. -/
theorem anchor_window_bound {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (A : Fin n)
    (lo hi L2 X : ℝ) (E : Set ℝ) (hL2 : 0 < L2)
    (hbase : Icc lo hi ⊆ Icc 0 (H * s)) (hEcov : Icc lo hi ⊆ E) (hEsub : E ⊆ Icc 0 (H * s))
    (hmass : ell p H * (∫ τ in Icc lo hi, min (τ - lo) (hi - τ) * (1 + localCountM a H τ A))
      ≤ X * tentEta p)
    (hEcl : ∫ τ in E, ‖a.f (τ / H) A‖ / H ^ 2 ≤ negativeLimit p)
    {t u : ℝ} (ht : t ∈ Icc (lo + L2) (hi - L2)) (hu : u ∈ Icc (lo + L2) (hi - L2)) (htu : t ≤ u) :
    ‖scaledV a H u A - scaledV a H t A‖ ≤
      2 * ProfileFamily.Cg * (X * tentEta p) + 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (2 * (Real.log ((hi - lo) / L2) + 1)))
        + negativeLimit p := by
  have hH0 : 0 < H := speed_pos hH
  have hH1 : 1 ≤ H := by obtain ⟨j, -, h1, -⟩ := hH; exact h1
  have hL : 0 < ell p H := ell_pos ha H hH0
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  have hD : ∀ σ ∈ Icc (lo + L2) (hi - L2), 0 < min (σ - lo) (hi - σ) :=
    fun σ hσ => lt_min (by linarith [hσ.1]) (by linarith [hσ.2])
  have hsubI : Icc t u ⊆ Icc (lo + L2) (hi - L2) := Set.Icc_subset_Icc ht.1 hu.2
  have hsubB : Icc t u ⊆ Icc lo hi := fun σ hσ => ⟨by linarith [(hsubI hσ).1], by linarith [(hsubI hσ).2]⟩
  have hsubHs : Icc t u ⊆ Icc 0 (H * s) := hsubB.trans hbase
  have ht0 : t ∈ Icc 0 (H * s) := hsubHs ⟨le_refl t, htu⟩
  have hu0 : u ∈ Icc 0 (H * s) := hsubHs ⟨htu, le_refl u⟩
  have hMc : ContinuousOn (fun σ => localCountM a H σ A) (Icc 0 (H * s)) :=
    localCountM_continuousOn p a ha H s hH0 hs A
  have hDc : Continuous (fun σ : ℝ => min (σ - lo) (hi - σ)) := by fun_prop
  have hDnn : ∀ σ ∈ Icc lo hi, 0 ≤ min (σ - lo) (hi - σ) :=
    fun σ hσ => le_min (by linarith [hσ.1]) (by linarith [hσ.2])
  -- integrability of the three pieces on [t,u]
  have hi1 : IntervalIntegrable (fun σ => min (σ - lo) (hi - σ) * localCountM a H σ A) volume t u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htu]
    exact (hDc.continuousOn.mul (hMc.mono hsubHs)).integrableOn_Icc
  have hi2 : IntervalIntegrable (fun σ => (min (σ - lo) (hi - σ))⁻¹) volume t u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htu]
    exact (ContinuousOn.inv₀ hDc.continuousOn (fun σ hσ => (hD σ (hsubI hσ)).ne')).integrableOn_Icc
  have hi3 : IntervalIntegrable (fun σ => ‖a.f (σ / H) A‖ / H ^ 2) volume t u := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htu]
    exact ((ext_norm_integrableOn p a ha hH hs A).mono_set hsubHs).div_const _
  -- pointwise majorant of the acceleration
  have hbnd : ∀ σ ∈ Icc t u, ‖scaledAccel p a H σ A‖ ≤
      2 * ProfileFamily.Cg * ell p H * (min (σ - lo) (hi - σ) * localCountM a H σ A)
        + 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (min (σ - lo) (hi - σ))⁻¹) + ‖a.f (σ / H) A‖ / H ^ 2 := by
    intro σ hσ
    have h := accel_localCount_young p a ha H σ (min (σ - lo) (hi - σ)) hH1 (hD σ (hsubI hσ))
      (div_mem_Tw hH0 hs (hsubHs hσ)) A
    exact le_of_le_of_eq h (by ring)
  have hvel := scaledV_sub_norm_le p a ha hH hs A ht0 hu0 htu
    (fun σ => 2 * ProfileFamily.Cg * ell p H * (min (σ - lo) (hi - σ) * localCountM a H σ A)
        + 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (min (σ - lo) (hi - σ))⁻¹) + ‖a.f (σ / H) A‖ / H ^ 2)
    (((hi1.const_mul _).add ((hi2.const_mul _).const_mul _)).add hi3) hbnd
  have e1 : (∫ σ in t..u, (2 * ProfileFamily.Cg * ell p H * (min (σ - lo) (hi - σ) * localCountM a H σ A)
        + 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (min (σ - lo) (hi - σ))⁻¹) + ‖a.f (σ / H) A‖ / H ^ 2))
      = (∫ σ in t..u, 2 * ProfileFamily.Cg * ell p H * (min (σ - lo) (hi - σ) * localCountM a H σ A))
        + (∫ σ in t..u, 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (min (σ - lo) (hi - σ))⁻¹))
        + ∫ σ in t..u, ‖a.f (σ / H) A‖ / H ^ 2 := by
    rw [intervalIntegral.integral_add (((hi1.const_mul _).add ((hi2.const_mul _).const_mul _)))
      hi3, intervalIntegral.integral_add (hi1.const_mul _) ((hi2.const_mul _).const_mul _)]
  have hnnD : ∀ σ ∈ Icc lo hi, 0 ≤ min (σ - lo) (hi - σ) * (1 + localCountM a H σ A) :=
    fun σ hσ => mul_nonneg (hDnn σ hσ) (by linarith [localCountM_nonneg' a H σ A])
  have hMass : ∫ σ in t..u, 2 * ProfileFamily.Cg * ell p H * (min (σ - lo) (hi - σ) * localCountM a H σ A)
      ≤ 2 * ProfileFamily.Cg * (X * tentEta p) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le htu,
      ← integral_Icc_eq_integral_Ioc]
    have h1 : ∫ σ in Icc t u, min (σ - lo) (hi - σ) * localCountM a H σ A
        ≤ ∫ σ in Icc t u, min (σ - lo) (hi - σ) * (1 + localCountM a H σ A) := by
      refine setIntegral_mono_on ?_ ?_ measurableSet_Icc (fun σ hσ => ?_)
      · exact (intervalIntegrable_iff_integrableOn_Icc_of_le htu).1 hi1
      · exact (hDc.continuousOn.mul (continuousOn_const.add (hMc.mono hsubHs))).integrableOn_Icc
      · exact mul_le_mul_of_nonneg_left (by linarith [localCountM_nonneg' a H σ A])
          (hDnn σ (hsubB hσ))
    have h2 : ∫ σ in Icc t u, min (σ - lo) (hi - σ) * (1 + localCountM a H σ A)
        ≤ ∫ σ in Icc lo hi, min (σ - lo) (hi - σ) * (1 + localCountM a H σ A) := by
      refine MeasureTheory.setIntegral_mono_set ?_ ?_ (Filter.Eventually.of_forall fun σ hσ => hsubB hσ)
      · exact (hDc.continuousOn.mul (continuousOn_const.add (hMc.mono hbase))).integrableOn_Icc
      · exact (ae_restrict_iff' measurableSet_Icc).2
          (Filter.Eventually.of_forall fun σ hσ => hnnD σ hσ)
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0:ℝ) ≤ 2 * ProfileFamily.Cg * ell p H)
    linarith [h4, mul_le_mul_of_nonneg_left hmass (by positivity : (0:ℝ) ≤ 2 * ProfileFamily.Cg)]
  have hInv : ∫ σ in t..u, 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (min (σ - lo) (hi - σ))⁻¹)
      ≤ 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (2 * (Real.log ((hi - lo) / L2) + 1))) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le htu, ← integral_Icc_eq_integral_Ioc]
    have hlen : lo + L2 ≤ hi - L2 := le_trans ht.1 (le_trans htu hu.2)
    have hsetI : ∫ σ in Icc t u, (min (σ - lo) (hi - σ))⁻¹
        ≤ ∫ σ in Icc (lo + L2) (hi - L2), (min (σ - lo) (hi - σ))⁻¹ := by
      refine MeasureTheory.setIntegral_mono_set ?_ ?_ (Filter.Eventually.of_forall fun σ hσ => hsubI hσ)
      · exact (ContinuousOn.inv₀ hDc.continuousOn (fun σ hσ => (hD σ hσ).ne')).integrableOn_Icc
      · exact (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall fun σ hσ =>
          inv_nonneg.2 (hD σ hσ).le)
    have hinv := inverse_depth_integral (lo := lo) (hi := hi) hL2 hlen
    have hk := mul_le_mul_of_nonneg_left (hsetI.trans hinv) (Nat.cast_nonneg (α := ℝ) p.k)
    have h2ell := mul_le_mul_of_nonneg_left hk (by positivity : (0:ℝ) ≤ 2 * ProfileFamily.Cg * ell p H)
    linarith [h2ell]
  have hExt : ∫ σ in t..u, ‖a.f (σ / H) A‖ / H ^ 2 ≤ negativeLimit p := by
    rw [intervalIntegral.integral_of_le htu, ← integral_Icc_eq_integral_Ioc]
    refine le_trans (MeasureTheory.setIntegral_mono_set ?_ ?_
      (Filter.Eventually.of_forall fun σ hσ => hsubB.trans hEcov hσ)) hEcl
    · exact ((ext_norm_integrableOn p a ha hH hs A).mono_set hEsub).div_const _
    · exact Filter.Eventually.of_forall fun σ => div_nonneg (norm_nonneg _) (by positivity)
  have hvel' : ‖scaledV a H u A - scaledV a H t A‖ ≤ ∫ σ in t..u, (2 * ProfileFamily.Cg * ell p H * (min (σ - lo) (hi - σ) * localCountM a H σ A)
        + 2 * ProfileFamily.Cg * ell p H * ((p.k : ℝ) * (min (σ - lo) (hi - σ))⁻¹) + ‖a.f (σ / H) A‖ / H ^ 2) := hvel
  rw [e1] at hvel'
  linarith [hvel', hMass, hInv, hExt]


theorem log_term_bound (D Delta : ℝ) (hD : 0 < D) (hDelta : 0 < Delta) :
    ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ N : ℕ, 2 ≤ N →
      (N:ℝ) ^ (-Delta) * (2 * (Real.log 8 + 2 * D * Real.log (2 * N) + 1)) ≤ K1 := by
  have h8 : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
  have hp : 0 < (2:ℝ) ^ (Delta / 2) := by positivity
  have hq : 0 < 2 / Delta := by positivity
  refine ⟨2 * (Real.log 8 + 1) + 4 * D * ((2:ℝ) ^ (Delta / 2) * (2 / Delta)), ?_, ?_⟩
  · have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hD.le) (mul_nonneg hp.le hq.le)
    linarith
  · intro N hN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    have hNpos : (0:ℝ) < N := by linarith
    have hw0 : 0 ≤ (N:ℝ) ^ (-Delta) := Real.rpow_nonneg hNpos.le _
    have hw1 : (N:ℝ) ^ (-Delta) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hΛ : Real.log (2 * N) ≤ (2 * (N:ℝ)) ^ (Delta / 2) / (Delta / 2) :=
      Real.log_le_rpow_div (by positivity) (by positivity)
    have key : (N:ℝ) ^ (-Delta) * (N:ℝ) ^ (Delta / 2) ≤ 1 := by
      rw [← Real.rpow_add hNpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
    have hmul : (2 * (N:ℝ)) ^ (Delta / 2) = (2:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (Delta / 2) :=
      Real.mul_rpow (by norm_num) hNpos.le
    have hwΛ : (N:ℝ) ^ (-Delta) * Real.log (2 * N) ≤ (2:ℝ) ^ (Delta / 2) * (2 / Delta) := by
      have h1 := mul_le_mul_of_nonneg_left hΛ hw0
      have h2 : (N:ℝ) ^ (-Delta) * ((2 * (N:ℝ)) ^ (Delta / 2) / (Delta / 2))
          = (2 / Delta) * ((2:ℝ) ^ (Delta / 2) * ((N:ℝ) ^ (-Delta) * (N:ℝ) ^ (Delta / 2))) := by
        rw [hmul]; field_simp
      have h3 : (2 / Delta) * ((2:ℝ) ^ (Delta / 2) * ((N:ℝ) ^ (-Delta) * (N:ℝ) ^ (Delta / 2)))
          ≤ (2 / Delta) * (2:ℝ) ^ (Delta / 2) := by
        apply mul_le_mul_of_nonneg_left _ hq.le
        exact mul_le_of_le_one_right hp.le key
      linarith [h1, h2, h3]
    have hA : (N:ℝ) ^ (-Delta) * (2 * (Real.log 8 + 1)) ≤ 2 * (Real.log 8 + 1) :=
      mul_le_of_le_one_left (by linarith) hw1
    have hB : 4 * D * ((N:ℝ) ^ (-Delta) * Real.log (2 * N))
        ≤ 4 * D * ((2:ℝ) ^ (Delta / 2) * (2 / Delta)) :=
      mul_le_mul_of_nonneg_left hwΛ (by positivity)
    have e : (N:ℝ) ^ (-Delta) * (2 * (Real.log 8 + 2 * D * Real.log (2 * N) + 1))
        = (N:ℝ) ^ (-Delta) * (2 * (Real.log 8 + 1)) + 4 * D * ((N:ℝ) ^ (-Delta) * Real.log (2 * N)) := by
      ring
    rw [e]
    linarith [hA, hB]

theorem power_small (Delta : ℝ) (hDelta : 0 < Delta) :
    ∃ Ns : ℕ, ∀ N : ℕ, Ns ≤ N → (196 / 25 : ℝ) * (Real.log (2 * N)) ^ 12 * (N:ℝ) ^ (-Delta) ≤ 1 := by
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (196 / 25 : ℝ) * (2:ℝ) ^ (Delta / 2) / (Delta / 24) ^ 12 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hAdef]; positivity
  refine ⟨⌈A ^ (2 / Delta)⌉₊ + 1, fun N hN => ?_⟩
  have hNge : A ^ (2 / Delta) ≤ (N:ℝ) := by
    have h1 : A ^ (2 / Delta) ≤ (⌈A ^ (2 / Delta)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈A ^ (2 / Delta)⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hN1 : (1:ℝ) ≤ N := by
    have : (1:ℝ) ≤ (⌈A ^ (2 / Delta)⌉₊ : ℝ) + 1 := by
      have := Nat.cast_nonneg (α := ℝ) ⌈A ^ (2 / Delta)⌉₊; linarith
    have h2 : ((⌈A ^ (2 / Delta)⌉₊ + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hNpos : (0:ℝ) < N := by linarith
  have hP0 : 0 ≤ (N:ℝ) ^ (Delta / 2) := Real.rpow_nonneg hNpos.le _
  have hw0 : 0 ≤ (N:ℝ) ^ (-Delta) := Real.rpow_nonneg hNpos.le _
  have hAle : A ≤ (N:ℝ) ^ (Delta / 2) := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hA0.le _) hNge (by positivity : (0:ℝ) ≤ Delta / 2)
    rw [← Real.rpow_mul hA0.le] at h
    have e2 : 2 / Delta * (Delta / 2) = 1 := by field_simp
    rw [e2, Real.rpow_one] at h
    exact h
  have hΛ : Real.log (2 * N) ≤ (2 * (N:ℝ)) ^ (Delta / 24) / (Delta / 24) :=
    Real.log_le_rpow_div (by positivity) (by positivity)
  have hΛ0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by linarith)
  have hpow12 : (Real.log (2 * N)) ^ 12 ≤ ((2 * (N:ℝ)) ^ (Delta / 24) / (Delta / 24)) ^ 12 :=
    pow_le_pow_left₀ hΛ0 hΛ 12
  have hpw : ((2 * (N:ℝ)) ^ (Delta / 24)) ^ 12 = (2 * (N:ℝ)) ^ (Delta / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hsimp : ((2 * (N:ℝ)) ^ (Delta / 24) / (Delta / 24)) ^ 12
      = (2 * (N:ℝ)) ^ (Delta / 2) / (Delta / 24) ^ 12 := by
    rw [div_pow, hpw]
  have hmul : (2 * (N:ℝ)) ^ (Delta / 2) = (2:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (Delta / 2) :=
    Real.mul_rpow (by norm_num) hNpos.le
  have hPPQ : (N:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (-Delta) = 1 := by
    rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, show Delta / 2 + Delta / 2 + -Delta = 0 by ring,
      Real.rpow_zero]
  have hpow12' : (Real.log (2 * N)) ^ 12 ≤ (2 * (N:ℝ)) ^ (Delta / 2) / (Delta / 24) ^ 12 := by
    rw [← hsimp]; exact hpow12
  have hcore : (196 / 25 : ℝ) * (Real.log (2 * N)) ^ 12 * (N:ℝ) ^ (-Delta)
      ≤ (196 / 25 : ℝ) * ((2 * (N:ℝ)) ^ (Delta / 2) / (Delta / 24) ^ 12) * (N:ℝ) ^ (-Delta) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow12' (by norm_num)) hw0
  have heq : (196 / 25 : ℝ) * ((2 * (N:ℝ)) ^ (Delta / 2) / (Delta / 24) ^ 12) * (N:ℝ) ^ (-Delta)
      = A * (N:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (-Delta) := by
    rw [hAdef, hmul]; ring
  calc (196 / 25 : ℝ) * (Real.log (2 * N)) ^ 12 * (N:ℝ) ^ (-Delta)
      ≤ (196 / 25 : ℝ) * ((2 * (N:ℝ)) ^ (Delta / 2) / (Delta / 24) ^ 12) * (N:ℝ) ^ (-Delta) := hcore
    _ = A * (N:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (-Delta) := heq
    _ ≤ (N:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (Delta / 2) * (N:ℝ) ^ (-Delta) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAle hP0) hw0
    _ = 1 := hPPQ



theorem vel_log_bound (D : ℝ) (hD : 0 ≤ D) (N : ℝ) (hN : 0 < N) (x : ℝ) (hpos : 0 < x)
    (hdiv : x ≤ 8 * N ^ D * N ^ D) :
    Real.log x ≤ Real.log 8 + 2 * D * Real.log (2 * N) := by
  have h1 := Real.log_le_log hpos hdiv
  have hND : (N ^ D : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN D).ne'
  have h8 : (8 : ℝ) ≠ 0 := by norm_num
  have h2 : Real.log (8 * N ^ D * N ^ D) = Real.log 8 + 2 * (D * Real.log N) := by
    rw [Real.log_mul (mul_ne_zero h8 hND) hND, Real.log_mul h8 hND, Real.log_rpow hN]
    ring
  have h3 : Real.log N ≤ Real.log (2 * N) := Real.log_le_log hN (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 hD
  linarith

theorem vel_rhs_arith (Cg Cm tent ell k X Y Q K1 nl : ℝ) (hCg : 0 ≤ Cg) (hCm : 0 ≤ Cm) (ht1 : tent ≤ 1)
    (ht0 : 0 ≤ tent) (hnl : nl ≤ 1) (hek : ell * k ≤ Q) (hX0 : 0 ≤ X) (hXY : X ≤ Y)
    (hQ0 : 0 ≤ Q) (hQY : Q * Y ≤ K1) :
    2 * Cg * (Cm * tent) + 2 * Cg * ell * (k * X) + nl ≤ 2 * Cg * Cm + 2 * Cg * K1 + 1 := by
  have h1 : ell * k * X ≤ Q * Y := mul_le_mul hek hXY hX0 hQ0
  have h2 : Cm * tent ≤ Cm * 1 := mul_le_mul_of_nonneg_left ht1 hCm
  have h1' := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * Cg)
  have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * Cg)
  nlinarith [h1', h2']

/-- (GT12) Velocity variation over the interior of a group: uniform in `n`, `N ≥ N₀`. -/
theorem group_velocity_facts (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a → ∀ H s rho : ℝ, speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → negativeTentBudget p a full H s rho →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam,
      ∀ i ∈ groupLabels p a H s fam K, ∀ u ∈ groupInterior p a H s fam K,
        ‖scaledV a H u i - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i‖ ≤ C := by
  obtain ⟨Cm, hCm, Nm, hm⟩ := group_mass_facts D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Cp, hCp, Np, hp⟩ := group_pair_comparison D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ni, hi⟩ := group_inner_contains D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨Ns, hsm⟩ := power_small Delta hDelta
  obtain ⟨K1, hK1, hK1'⟩ := log_term_bound D Delta hD hDelta
  have hCg0 : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  refine ⟨2 * Cp + 2 * ProfileFamily.Cg * Cm + 2 * ProfileFamily.Cg * K1 + 1, by positivity, max (max (max Np Nm) Ni) (max Ns 2), ?_⟩
  intro n p a hfix hN hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK i hiL u hu
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNp, hNm⟩, hNi⟩, hNs, hN2⟩ := hN
  have hv := hsd.valid
  unfold StressParams.Valid at hv
  obtain ⟨-, hk1, -, -, hdel, -, -, hlam, -, hT, hkl⟩ := hv
  have hdelta : p.delta = Delta := hfix.2.1
  have hDp : p.D = D := hfix.1
  rw [hdelta] at hkl
  obtain ⟨hH0, hH1, hH8⟩ : 0 < H ∧ 1 ≤ H ∧ H ≤ 8 * (p.N:ℝ)^p.D := by
    obtain ⟨j, -, h1, h8⟩ := hspeed
    exact ⟨by linarith, h1, h8⟩
  rw [hDp] at hH8 hT
  have hN2r : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < p.N := by linarith
  have hlog1 : 1 ≤ logScale p.N := by
    unfold logScale
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hL1 : (1:ℝ) ≤ (logScale p.N)^2 := one_le_pow₀ hlog1
  have hL2pos : (0:ℝ) < (logScale p.N)^2 := by linarith
  have hnl : negativeLimit p ≤ 1 := by
    unfold negativeLimit
    have hLpos : 0 < logScale p.N := by linarith
    have := mul_inv_cancel₀ hLpos.ne'
    nlinarith [inv_pos.2 hLpos]
  have htE : tentEta p ≤ 1 := by
    unfold tentEta
    exact Real.rpow_le_one_of_one_le_of_nonpos hlog1 (by norm_num)
  have htE0 : 0 ≤ tentEta p := by
    unfold tentEta
    exact Real.rpow_nonneg (by linarith) _
  -- the centre and its anchor
  unfold groupKeys at hK
  obtain ⟨q0, -, hq0K⟩ := Finset.mem_image.1 hK
  have hc := centre_key_facts p a H s fam K q0 hq0K
  have hq0C : q0 ∈ groupCentres p a H s fam K := by
    unfold groupCentres
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hq0K⟩
  have hAL : (fam.centre q0).anchor ∈ groupLabels p a H s fam K := by
    unfold groupLabels
    rw [Finset.mem_biUnion]
    exact ⟨q0, hq0C, by simp⟩
  obtain ⟨hbase, hlo1, hhi1, hlo3, hhi3, hsub0⟩ :=
    group_base_bounds p a hsd H s rho hspeed hs0 fam hfam K hK
  obtain ⟨-, -, -, hclean, hmem⟩ := hfam.2.1 q0
  have hE := (hclean.2 (fam.centre q0).time hmem).2.1
  rw [← hc.1, ← hc.2] at hE
  have hEsub := group_cell_extended p a hsd H s rho fam hfam K hK
  set lo := groupLo p a H s fam K with hlodef
  set hiG := groupHi p a H s fam K with hhidef
  set t := longCellMid (heightUnit K.scale) K.cell with htdef
  have hU : 0 < heightUnit K.scale := by unfold heightUnit; positivity
  have hcL : 0 ≤ cellLength (heightUnit K.scale) := by
    unfold cellLength longTheta; positivity
  have hmid : t = (K.cell + 1/2) * cellLength (heightUnit K.scale) := by
    rw [htdef]; unfold longCellMid; rfl
  -- interior membership of the centre time
  have hsub : Icc (t - heightUnit K.scale / 2) (t + heightUnit K.scale / 2) ⊆
      groupInterior p a H s fam K :=
    hi p a hfix hNi full H s rho ⟨hsd, hfv, hspeed, hs0, hrho, hNTB⟩ fam hfam K hK
  have htI : t ∈ groupInterior p a H s fam K :=
    hsub ⟨by linarith, by linarith⟩
  have hIsub : groupInterior p a H s fam K ⊆ Icc lo hiG := by
    unfold groupInterior
    exact Set.Icc_subset_Icc (by linarith) (by linarith)
  have hbI : ∀ x ∈ groupInterior p a H s fam K, x ∈ groupBase p a H s fam K := by
    intro x hx
    rw [hbase]
    exact hIsub hx
  have hdep : ∀ x ∈ groupInterior p a H s fam K, 1 ≤ groupDepth p a H s fam K x := by
    intro x hx
    have hx' := hx
    unfold groupInterior at hx'
    obtain ⟨h1, h2⟩ := hx'
    show 1 ≤ min (x - lo) (hiG - x)
    exact le_min (by linarith) (by linarith)
  -- pair bound for the label i against the anchor
  have hWb : ∀ x ∈ groupInterior p a H s fam K, ‖scaledW a H x i (fam.centre q0).anchor‖ ≤ Cp := by
    intro x hx
    have h := hp p a hfix hNp hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK
      i hiL _ hAL x (hbI x hx)
    have hR := scaledR_nonneg a H x i (fam.centre q0).anchor
    have hn := norm_nonneg (scaledW a H x i (fam.centre q0).anchor)
    linarith [le_mul_of_one_le_left hn (hdep x hx)]
  -- mass bound for the anchor
  have hmass : ell p H * (∫ τ in Icc lo hiG, min (τ - lo) (hiG - τ) *
      (1 + localCountM a H τ (fam.centre q0).anchor)) ≤ Cm * tentEta p := by
    have := (hm p a hfix hNm hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK).1
      (fam.centre q0).anchor hAL
    rw [hbase] at this
    exact this
  have hEcov : Icc lo hiG ⊆ longCellExtended (heightUnit K.scale) K.cell := by
    unfold longCellExtended
    intro x hx
    rw [Set.mem_Icc] at hx ⊢
    rw [hmid] at hlo3 hhi3
    constructor <;> nlinarith [hcL, hx.1, hx.2, hlo3, hhi3]
  have hL2' : (logScale p.N)^2 = (logScale p.N)^2 := rfl
  have hWin : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K, y ≤ x →
      ‖scaledV a H x (fam.centre q0).anchor - scaledV a H y (fam.centre q0).anchor‖ ≤
        2 * ProfileFamily.Cg * (Cm * tentEta p) + 2 * ProfileFamily.Cg * ell p H * ((p.k:ℝ) * (2 * (Real.log ((hiG - lo) / (logScale p.N)^2) + 1)))
          + negativeLimit p := fun x hx y hy h =>
    anchor_window_bound p a hsd hspeed hs0 (fam.centre q0).anchor lo hiG ((logScale p.N)^2) Cm
      (longCellExtended (heightUnit K.scale) K.cell) hL2pos hsub0 hEcov hEsub hmass hE hy hx h
  -- logarithmic bound
  have hpos1 : 1 ≤ (hiG - lo) / (logScale p.N)^2 := by
    rw [one_le_div hL2pos]
    linarith [htI.1, htI.2]
  have hLnn : 0 ≤ Real.log ((hiG - lo) / (logScale p.N)^2) := Real.log_nonneg hpos1
  have hdiff : hiG - lo ≤ 8 * (p.N:ℝ)^D * (p.N:ℝ)^D := by
    have hiS : hiG ≤ H * s := (hsub0 (show hiG ∈ Icc lo hiG from ⟨by linarith [htI.1, htI.2], le_rfl⟩)).2
    have hloS : 0 ≤ lo := (hsub0 (show lo ∈ Icc lo hiG from ⟨le_rfl, by linarith [htI.1, htI.2]⟩)).1
    have hsT : s ≤ (p.N:ℝ)^D := by linarith [hs0.2, hT, hk1]
    have hs0' : 0 ≤ s := hs0.1
    have hHs : H * s ≤ 8 * (p.N:ℝ)^D * (p.N:ℝ)^D :=
      mul_le_mul hH8 hsT hs0' (by positivity)
    linarith
  have hLog : Real.log ((hiG - lo) / (logScale p.N)^2) ≤ Real.log 8 + 2 * D * Real.log (2 * p.N) := by
    have hpos : 0 < (hiG - lo) / (logScale p.N)^2 := by linarith [htI.1, htI.2]
    have hdivle : (hiG - lo) / (logScale p.N)^2 ≤ hiG - lo :=
      div_le_self (by linarith [htI.1, htI.2]) hL1
    exact vel_log_bound D hD.le (p.N:ℝ) hNpos _ hpos (hdivle.trans hdiff)
  have hX0 : 0 ≤ 2 * (Real.log ((hiG - lo) / (logScale p.N)^2) + 1) := by linarith
  have hXY : 2 * (Real.log ((hiG - lo) / (logScale p.N)^2) + 1)
      ≤ 2 * (Real.log 8 + 2 * D * Real.log (2 * p.N) + 1) := by linarith
  have hek : ell p H * (p.k:ℝ) ≤ (p.N:ℝ)^(-Delta) := by
    have hell : ell p H ≤ p.lam := by
      unfold ell
      exact div_le_self hlam.le (one_le_pow₀ hH1)
    have := mul_le_mul_of_nonneg_right hell (by positivity : (0:ℝ) ≤ p.k)
    linarith [hkl]
  have hRHS : 2 * ProfileFamily.Cg * (Cm * tentEta p) + 2 * ProfileFamily.Cg * ell p H * ((p.k:ℝ) * (2 * (Real.log ((hiG - lo) / (logScale p.N)^2) + 1)))
      + negativeLimit p ≤ 2 * ProfileFamily.Cg * Cm + 2 * ProfileFamily.Cg * K1 + 1 :=
    vel_rhs_arith ProfileFamily.Cg Cm (tentEta p) (ell p H) (p.k:ℝ) _ _ ((p.N:ℝ)^(-Delta)) K1 (negativeLimit p)
      (zero_le_one.trans ProfileFamily.one_le) hCm.le htE htE0 hnl hek hX0 hXY (by positivity) (hK1' p.N hN2)
  have hAb : ∀ x ∈ groupInterior p a H s fam K, ∀ y ∈ groupInterior p a H s fam K,
      ‖scaledV a H x (fam.centre q0).anchor - scaledV a H y (fam.centre q0).anchor‖ ≤ 2 * ProfileFamily.Cg * Cm + 2 * ProfileFamily.Cg * K1 + 1 := by
    intro x hx y hy
    rcases le_total y x with h | h
    · exact (hWin x hx y hy h).trans hRHS
    · rw [norm_sub_rev]
      exact (hWin y hy x hx h).trans hRHS
  have hWu := hWb u hu
  have hWt := hWb t htI
  have hAu := hAb u hu t htI
  rw [show scaledW a H u i (fam.centre q0).anchor
      = scaledV a H u i - scaledV a H u (fam.centre q0).anchor from rfl] at hWu
  rw [show scaledW a H t i (fam.centre q0).anchor
      = scaledV a H t i - scaledV a H t (fam.centre q0).anchor from rfl] at hWt
  have key : scaledV a H u i - scaledV a H t i
      = ((scaledV a H u i - scaledV a H u (fam.centre q0).anchor)
          - (scaledV a H t i - scaledV a H t (fam.centre q0).anchor))
        + (scaledV a H u (fam.centre q0).anchor - scaledV a H t (fam.centre q0).anchor) := by
    abel
  rw [key]
  have h1 := norm_add_le ((scaledV a H u i - scaledV a H u (fam.centre q0).anchor)
    - (scaledV a H t i - scaledV a H t (fam.centre q0).anchor))
    (scaledV a H u (fam.centre q0).anchor - scaledV a H t (fam.centre q0).anchor)
  have h2 := norm_sub_le (scaledV a H u i - scaledV a H u (fam.centre q0).anchor)
    (scaledV a H t i - scaledV a H t (fam.centre q0).anchor)
  linarith

end RepulsiveChaos
