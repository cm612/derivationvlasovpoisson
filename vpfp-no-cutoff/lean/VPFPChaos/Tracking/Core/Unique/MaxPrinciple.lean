module

public import VPFPChaos.Tracking.Core.Unique.MaxContra

/-!
# Maximum principle for the backward equation

`trkCU_maxPrinciple`: let `w : ℝ → Phase → ℝ` be continuous on `[0,t] × Phase`, bounded by `M`
there, with `w t ≤ 0`, `w s` of class `C²` in the phase and differentiable in `s` on `(0,t)`,
and satisfying the backward equation `∂_s w + v·∇_x w + E·∇_v w + ν Δ_v w = 0` on `(0,t)`.
Then `w ≤ 0` on `[0,t]`.

The proof uses `F_δ(s,z) = w(s,z) − δ e^{K(t−s)} V(z) − δ/s` with `K = 9 + C₀²`, which is
negative on `(0,t) × Phase` for every `δ > 0` (`trkCU_F_neg`), by a compactness argument and
`trkCU_interior_false`; then `δ → 0` and the closedness of `{w ≤ 0}` give the conclusion.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-- Sublevel sets of the weight `V(z) = 1 + ‖x‖² + ‖v‖²` are compact in phase space. -/
theorem trkCU_sublevel_compact (R : ℝ) :
    IsCompact {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R} := by
  refine (isCompact_closedBall (0 : Phase) R).of_isClosed_subset ?_ ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · intro z hz
    simp only [mem_setOf_eq] at hz
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    have h1 : ‖z.1‖ ≤ R := by nlinarith [sq_nonneg (‖z.1‖ - 1 / 2), sq_nonneg ‖z.2‖]
    have h2 : ‖z.2‖ ≤ R := by nlinarith [sq_nonneg (‖z.2‖ - 1 / 2), sq_nonneg ‖z.1‖]
    exact max_le h1 h2

/-- Below the threshold `s ≤ δ/(M+1)`, `F < 0`. -/
theorem trkCU_F_lt_small {w : ℝ → Phase → ℝ} {K δ t M s : ℝ} {z : Phase} (hM0 : 0 ≤ M)
    (hδ : 0 < δ) (hs : 0 < s) (hwv : w s z ≤ M) (hsmall : s ≤ δ / (M + 1)) :
    trkCU_F w K δ t s z < 0 := by
  unfold trkCU_F
  have h1 : M + 1 ≤ δ / s := by
    rw [le_div_iff₀ hs]
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < M + 1)).mp hsmall
    linarith
  have h2 : 0 ≤ δ * Real.exp (K * (t - s)) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by positivity
  linarith

/-- Where the weight is large, `δ V ≥ M + 1`, `F < 0`. -/
theorem trkCU_F_lt_big {w : ℝ → Phase → ℝ} {K δ t M s : ℝ} {z : Phase} (hK : 0 ≤ K)
    (hδ : 0 < δ) (hs : 0 < s) (hst : s ≤ t) (hwv : w s z ≤ M)
    (hbig : M + 1 ≤ δ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :
    trkCU_F w K δ t s z < 0 := by
  unfold trkCU_F
  have he1 : 1 ≤ Real.exp (K * (t - s)) := Real.one_le_exp (mul_nonneg hK (by linarith))
  have hV : 0 ≤ 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by positivity
  have h3 : δ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)
      ≤ δ * Real.exp (K * (t - s)) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hδ.le he1) hV
  have h4 : 0 ≤ δ / s := by positivity
  linarith

/-- `F_δ < 0` on `(0,t) × Phase` for every `δ > 0`. -/
theorem trkCU_F_neg {w : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos} {ν C₀ t M δ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hE : ∀ s ∈ Icc 0 t, ∀ x, ‖E s x‖ ≤ C₀)
    (hcont : ContinuousOn (fun p : ℝ × Phase => w p.1 p.2) (Icc 0 t ×ˢ univ))
    (hM : ∀ s ∈ Icc 0 t, ∀ z, |w s z| ≤ M)
    (hend : ∀ z, w t z ≤ 0)
    (hdiff : ∀ s ∈ Ioo 0 t, ∀ z, DifferentiableAt ℝ (fun r => w r z) s)
    (hC2 : ∀ s ∈ Ioo 0 t, ContDiff ℝ 2 (fun z => w s z))
    (hpde : ∀ s ∈ Ioo 0 t, ∀ z : Phase,
      fderiv ℝ (fun r => w r z) s 1
        + inner ℝ z.2 (gradient (fun x => w s (x, z.2)) z.1)
        + inner ℝ (E s z.1) (gradient (fun v => w s (z.1, v)) z.2)
        + ν * Laplacian.laplacian (fun v => w s (z.1, v)) z.2 = 0)
    {s₁ : ℝ} (hs₁ : s₁ ∈ Ioo 0 t) (z₁ : Phase) :
    trkCU_F w (9 + C₀ ^ 2) δ t s₁ z₁ < 0 := by
  by_contra hcon
  push_neg at hcon
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM t ⟨ht.le, le_rfl⟩ 0)
  have hwle : ∀ s ∈ Icc 0 t, ∀ z, w s z ≤ M := fun s hs z => (abs_le.mp (hM s hs z)).2
  have hK0 : (0 : ℝ) ≤ 9 + C₀ ^ 2 := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (M + 1) := ⟨_, rfl⟩
  have hM1 : (0 : ℝ) < M + 1 := by linarith
  have hη : 0 < η := by rw [hηdef]; exact div_pos hδ hM1
  have hη2 : 0 < η / 2 := by linarith
  have hA : ∀ s z, 0 < s → s ≤ η → s ≤ t → trkCU_F w (9 + C₀ ^ 2) δ t s z < 0 :=
    fun s z hs hsη hst => trkCU_F_lt_small hM0 hδ hs (hwle s ⟨hs.le, hst⟩ z)
      (by rw [← hηdef]; exact hsη)
  have hB : ∀ s z, 0 < s → s ≤ t → M + 1 ≤ δ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) →
      trkCU_F w (9 + C₀ ^ 2) δ t s z < 0 :=
    fun s z hs hst hbig => trkCU_F_lt_big hK0 hδ hs hst (hwle s ⟨hs.le, hst⟩ z) hbig
  have hs₁η : η < s₁ := by
    by_contra h
    push_neg at h
    linarith [hA s₁ z₁ hs₁.1 h hs₁.2.le]
  have hV₁ : δ * (1 + ‖z₁.1‖ ^ 2 + ‖z₁.2‖ ^ 2) < M + 1 := by
    by_contra h
    push_neg at h
    linarith [hB s₁ z₁ hs₁.1 hs₁.2.le h]
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = (M + 1) / δ + 1 := ⟨_, rfl⟩
  have hVlt : ∀ z : Phase, δ * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) < M + 1 →
      1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < R := by
    intro z hz
    rw [hRdef]
    have : 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < (M + 1) / δ := by
      rw [lt_div_iff₀ hδ]
      linarith
    linarith
  -- the compact set and its maximum
  have hKc : IsCompact (Icc (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R}) :=
    isCompact_Icc.prod (trkCU_sublevel_compact R)
  have hz₁K : (s₁, z₁) ∈ Icc (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R} :=
    ⟨⟨by linarith, hs₁.2.le⟩, (hVlt z₁ hV₁).le⟩
  have hwKc : ContinuousOn (fun p : ℝ × Phase => w p.1 p.2)
      (Icc (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R}) :=
    hcont.mono (fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2⟩, mem_univ _⟩)
  have hc2 : Continuous (fun p : ℝ × Phase =>
      δ * Real.exp ((9 + C₀ ^ 2) * (t - p.1)) * (1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2)) := by
    fun_prop
  have hc3 : ContinuousOn (fun p : ℝ × Phase => δ / p.1)
      (Icc (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R}) :=
    ContinuousOn.div continuousOn_const continuous_fst.continuousOn
      (fun p hp => (lt_of_lt_of_le hη2 hp.1.1).ne')
  have hFc : ContinuousOn (fun p : ℝ × Phase => trkCU_F w (9 + C₀ ^ 2) δ t p.1 p.2)
      (Icc (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R}) :=
    (hwKc.sub hc2.continuousOn).sub hc3
  obtain ⟨⟨s₀, z₀⟩, hp₀, hmaxOn⟩ :=
    (isCompact_Icc.prod (trkCU_sublevel_compact R)).exists_isMaxOn ⟨(s₁, z₁), hz₁K⟩ hFc
  have hmaxOn' : ∀ p ∈ Icc (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R},
      trkCU_F w (9 + C₀ ^ 2) δ t p.1 p.2 ≤ trkCU_F w (9 + C₀ ^ 2) δ t s₀ z₀ :=
    isMaxOn_iff.mp hmaxOn
  have hFs₀ : 0 ≤ trkCU_F w (9 + C₀ ^ 2) δ t s₀ z₀ :=
    le_trans hcon (hmaxOn' (s₁, z₁) hz₁K)
  have hs₀lo : η / 2 ≤ s₀ := hp₀.1.1
  have hs₀hi : s₀ ≤ t := hp₀.1.2
  have hz₀R : 1 + ‖z₀.1‖ ^ 2 + ‖z₀.2‖ ^ 2 ≤ R := hp₀.2
  have hs₀t : s₀ < t := by
    rcases hs₀hi.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h] at hFs₀
      have hFt : trkCU_F w (9 + C₀ ^ 2) δ t t z₀ < 0 := by
        unfold trkCU_F
        rw [sub_self, mul_zero, Real.exp_zero]
        have h1 : 0 ≤ δ * 1 * (1 + ‖z₀.1‖ ^ 2 + ‖z₀.2‖ ^ 2) := by positivity
        have h2 : 0 < δ / t := div_pos hδ ht
        linarith [hend z₀]
      linarith
  have hs₀η : η < s₀ := by
    by_contra h
    push_neg at h
    linarith [hA s₀ z₀ (by linarith) h hs₀t.le]
  have hVz₀ : δ * (1 + ‖z₀.1‖ ^ 2 + ‖z₀.2‖ ^ 2) < M + 1 := by
    by_contra h
    push_neg at h
    linarith [hB s₀ z₀ (by linarith) hs₀t.le h]
  -- the maximum is a local maximum on an open neighbourhood
  have hUo : IsOpen (Ioo (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < R}) :=
    isOpen_Ioo.prod (isOpen_lt (by fun_prop) continuous_const)
  have hmemU : (s₀, z₀) ∈ Ioo (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < R} :=
    ⟨⟨by linarith, hs₀t⟩, hVlt z₀ hVz₀⟩
  have hsub : Ioo (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < R}
      ⊆ Icc (η / 2) t ×ˢ {z : Phase | 1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 ≤ R} :=
    fun p hp => ⟨⟨hp.1.1.le, hp.1.2.le⟩,
      (show 1 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 < R from hp.2).le⟩
  have hnhds : ∀ᶠ p in 𝓝 (s₀, z₀),
      trkCU_F w (9 + C₀ ^ 2) δ t p.1 p.2 ≤ trkCU_F w (9 + C₀ ^ 2) δ t s₀ z₀ :=
    Filter.eventually_of_mem (hUo.mem_nhds hmemU) (fun p hp => hmaxOn' p (hsub hp))
  have hs0 : 0 < s₀ := by linarith
  exact trkCU_interior_false (K := 9 + C₀ ^ 2) (z₀ := z₀) hδ hs0 hν0 hν1 le_rfl (hE s₀ ⟨hs0.le, hs₀t.le⟩)
    (hC2 s₀ ⟨hs0, hs₀t⟩) (hdiff s₀ ⟨hs0, hs₀t⟩ z₀) (hpde s₀ ⟨hs0, hs₀t⟩ z₀) hnhds

/-- **Maximum principle.** `w ≤ 0` on `[0,t] × Phase`. -/
theorem trkCU_maxPrinciple {w : ℝ → Phase → ℝ} {E : ℝ → Pos → Pos} {ν C₀ t M : ℝ}
    (ht : 0 < t) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hE : ∀ s ∈ Icc 0 t, ∀ x, ‖E s x‖ ≤ C₀)
    (hcont : ContinuousOn (fun p : ℝ × Phase => w p.1 p.2) (Icc 0 t ×ˢ univ))
    (hM : ∀ s ∈ Icc 0 t, ∀ z, |w s z| ≤ M)
    (hend : ∀ z, w t z ≤ 0)
    (hdiff : ∀ s ∈ Ioo 0 t, ∀ z, DifferentiableAt ℝ (fun r => w r z) s)
    (hC2 : ∀ s ∈ Ioo 0 t, ContDiff ℝ 2 (fun z => w s z))
    (hpde : ∀ s ∈ Ioo 0 t, ∀ z : Phase,
      fderiv ℝ (fun r => w r z) s 1
        + inner ℝ z.2 (gradient (fun x => w s (x, z.2)) z.1)
        + inner ℝ (E s z.1) (gradient (fun v => w s (z.1, v)) z.2)
        + ν * Laplacian.laplacian (fun v => w s (z.1, v)) z.2 = 0) :
    ∀ s ∈ Icc 0 t, ∀ z, w s z ≤ 0 := by
  have hint : ∀ s ∈ Ioo 0 t, ∀ z : Phase, w s z ≤ 0 := by
    intro s hs z
    by_contra h
    push_neg at h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp ((9 + C₀ ^ 2) * (t - s))
        * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) + 1 / s := ⟨_, rfl⟩
    have hcpos : 0 < c := by
      rw [hc]
      have h1 : 0 < 1 / s := one_div_pos.mpr hs.1
      have h2 : 0 ≤ Real.exp ((9 + C₀ ^ 2) * (t - s)) * (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
        positivity
      linarith
    have hδ : 0 < w s z / (2 * c) := div_pos h (by linarith)
    have hF := trkCU_F_neg (E := E) (ν := ν) (C₀ := C₀) (t := t) (M := M) ht hδ hν0 hν1 hE hcont
      hM hend hdiff hC2 hpde hs z
    have hFeq : trkCU_F w (9 + C₀ ^ 2) (w s z / (2 * c)) t s z
        = w s z - (w s z / (2 * c)) * c := by
      unfold trkCU_F
      rw [hc]
      ring
    have hδc : (w s z / (2 * c)) * c = w s z / 2 := by
      field_simp
    linarith
  intro s hs z
  have hcz : ContinuousOn (fun r => w r z) (Icc 0 t) :=
    hcont.comp (continuousOn_id.prodMk continuousOn_const) (fun r hr => ⟨hr, mem_univ z⟩)
  have hcl : IsClosed (Icc 0 t ∩ (fun r => w r z) ⁻¹' Iic 0) :=
    hcz.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ioo 0 t ⊆ Icc 0 t ∩ (fun r => w r z) ⁻¹' Iic 0 :=
    fun r hr => ⟨Ioo_subset_Icc_self hr, hint r hr z⟩
  have hcl2 := hcl.closure_subset_iff.mpr hsub
  rw [closure_Ioo ht.ne] at hcl2
  exact (hcl2 hs).2

end VPFPChaos.Tracking.Core
