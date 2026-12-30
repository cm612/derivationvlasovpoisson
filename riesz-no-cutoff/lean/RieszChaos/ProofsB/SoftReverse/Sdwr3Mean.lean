module

public import RieszChaos.ProofsB.SoftReverse.SdwrStmt
public import RieszChaos.ProofsB.SoftReverse.Sde4C
public import RieszChaos.ProofsB.SoftReverse.SdkWk2
public import RieszChaos.ProofsB.SoftReverse.SdkBound

/-! # R3 `sdwr_mean_cont`: continuity of `t ↦ m(A_t)` on `[0,T]` and `m(A_0) = 0` (prefix `sdwr_`)

Trace identity (`sde4_trace`): `m(A_t) = ∫_0^t K(s,t) ds` with `K(s,t) = ∫∫ P_{s,t} W_s`.
`K` is jointly continuous on `[0,T]²` (dominated convergence on `μ ⊗ μ`, bounded kernels), and
`∫_0^t K(s,t) ds = ∫_0^1 t K(tu,t) du`, which is continuous in `t` by dominated convergence on `[0,1]`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {C₁ d T : ℝ} {W : ℝ → Phase → Phase → ℝ}

/-- General form: continuity of `t ↦ m(A_t)` on `[0,T]` for an operator family `O` with bounded kernels. -/
theorem sdwr_mean_gen (O : SdyOps C₁ d T μ W) {B M0 : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M0)
    (h0 : (0 : ℝ) ∈ softTimeInterval T)
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    (hPb : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      |O.P s t z z'| ≤ M0) :
    ContinuousOn (fun t => RieszChaos.m (A_t_R O.U t)) (softTimeInterval T) ∧
      RieszChaos.m (A_t_R O.U 0) = 0 := by
  have hTn : 0 ≤ T := h0.2
  have hWs : ∀ s ∈ softTimeInterval T, Continuous (fun q : Phase × Phase => W s q.1 q.2) := by
    intro s hs
    have h1 : ContinuousOn (fun q : Phase × Phase => (s, q)) univ :=
      (continuous_const.prodMk continuous_id).continuousOn
    exact continuousOn_univ.1 (hWc.comp h1 (fun q _ => ⟨hs, mem_univ _⟩))
  have hPs : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T,
      Continuous (fun q : Phase × Phase => O.P s t q.1 q.2) :=
    fun s hs t ht => (O.P_C1 s hs t ht).continuous
  -- the integrand `F p q = P_{s,t}(z,z') W_s(z,z')` on `p = (s,t)`, `q = (z,z')`
  let F : ℝ × ℝ → Phase × Phase → ℝ := fun p q => O.P p.1 p.2 q.1 q.2 * W p.1 q.1 q.2
  let Kf : ℝ × ℝ → ℝ := fun p => ∫ q, F p q ∂(μ.prod μ)
  have hFq : ∀ p ∈ softTimeInterval T ×ˢ softTimeInterval T,
      Continuous (fun q : Phase × Phase => F p q) := by
    intro p hp
    exact (hPs p.1 hp.1 p.2 hp.2).mul (hWs p.1 hp.1)
  have hFbd : ∀ p ∈ softTimeInterval T ×ˢ softTimeInterval T, ∀ q : Phase × Phase,
      ‖F p q‖ ≤ M0 * B := by
    intro p hp q
    rw [show F p q = O.P p.1 p.2 q.1 q.2 * W p.1 q.1 q.2 from rfl, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hPb p.1 hp.1 p.2 hp.2 q.1 q.2) (hWb p.1 hp.1 q.1 q.2) (abs_nonneg _) hM0
  have hFc : ∀ q : Phase × Phase, ContinuousOn (fun p : ℝ × ℝ => F p q)
      (softTimeInterval T ×ˢ softTimeInterval T) := by
    intro q
    have hP : ContinuousOn (fun p : ℝ × ℝ => O.P p.1 p.2 q.1 q.2)
        (softTimeInterval T ×ˢ softTimeInterval T) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (p, q))
          (softTimeInterval T ×ˢ softTimeInterval T) :=
        continuousOn_id.prodMk continuousOn_const
      exact O.P_cont.comp h1 (fun p hp => ⟨⟨hp.1, hp.2⟩, mem_univ _⟩)
    have hW : ContinuousOn (fun p : ℝ × ℝ => W p.1 q.1 q.2)
        (softTimeInterval T ×ˢ softTimeInterval T) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (p.1, (q.1, q.2)))
          (softTimeInterval T ×ˢ softTimeInterval T) :=
        (continuous_fst.prodMk continuous_const).continuousOn
      exact hWc.comp h1 (fun p hp => ⟨hp.1, mem_univ _⟩)
    exact hP.mul hW
  have hFint : ∀ p ∈ softTimeInterval T ×ˢ softTimeInterval T,
      Integrable (F p) (μ.prod μ) := by
    intro p hp
    exact (integrable_const (M0 * B)).mono' (hFq p hp).aestronglyMeasurable
      (ae_of_all _ (fun q => hFbd p hp q))
  -- joint continuity of `K` on `[0,T]²`
  have hKc : ContinuousOn Kf (softTimeInterval T ×ˢ softTimeInterval T) := by
    apply continuousOn_of_dominated (bound := fun _ => M0 * B)
    · intro p hp
      exact (hFq p hp).aestronglyMeasurable
    · intro p hp
      exact ae_of_all _ (fun q => hFbd p hp q)
    · exact integrable_const _
    · exact ae_of_all _ (fun q => hFc q)
  have hKb : ∀ p ∈ softTimeInterval T ×ˢ softTimeInterval T, ‖Kf p‖ ≤ M0 * B := by
    intro p hp
    have := norm_integral_le_of_norm_le_const (μ := μ.prod μ) (ae_of_all _ (fun q => hFbd p hp q))
    simpa only [probReal_univ, mul_one] using this
  -- the trace identity and the substitution `s = t u`
  have hKeq : ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T,
      (∫ z, (∫ z', O.P s t z z' * W s z z' ∂μ) ∂μ) = Kf (s, t) := by
    intro s hs t ht
    exact (integral_prod (F (s, t)) (hFint (s, t) ⟨hs, ht⟩)).symm
  have hsub : ∀ t ∈ softTimeInterval T,
      (∫ s in (0 : ℝ)..t, Kf (s, t)) = ∫ u in (0 : ℝ)..1, t * Kf (t * u, t) := by
    intro t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1) (fun s => Kf (s, t)) ht0
      simp only [mul_zero, mul_one] at h
      rw [intervalIntegral.integral_const_mul, h, smul_eq_mul, mul_inv_cancel_left₀ ht0]
  have hmul : ∀ x ∈ softTimeInterval T, ∀ u ∈ Icc (0 : ℝ) 1,
      x * u ∈ softTimeInterval T := by
    intro x hx u hu
    exact ⟨mul_nonneg hx.1 hu.1, (mul_le_of_le_one_right hx.1 hu.2).trans hx.2⟩
  -- continuity of `t ↦ ∫_0^1 t K(tu, t) du` on `[0,T]`
  have hG : ContinuousOn (fun t => ∫ u in (0 : ℝ)..1, t * Kf (t * u, t))
      (softTimeInterval T) := by
    intro t₀ ht₀
    apply intervalIntegral.continuousWithinAt_of_dominated_interval
      (F := fun t u => t * Kf (t * u, t)) (bound := fun _ => T * (M0 * B))
    · apply eventually_nhdsWithin_of_forall
      intro x hx
      have hc : ContinuousOn (fun u : ℝ => x * Kf (x * u, x)) (Icc (0 : ℝ) 1) := by
        apply ContinuousOn.mul continuousOn_const
        apply hKc.comp (f := fun u : ℝ => (x * u, x))
        · exact ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
        · intro u hu
          exact ⟨hmul x hx u hu, hx⟩
      refine (hc.aestronglyMeasurable measurableSet_Icc).mono_set ?_
      rw [uIoc_of_le zero_le_one]
      exact Ioc_subset_Icc_self
    · apply eventually_nhdsWithin_of_forall
      intro x hx
      refine ae_of_all _ (fun u hu => ?_)
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
      exact mul_le_mul hx.2 (by
          have := hKb (x * u, x) ⟨hmul x hx u hu', hx⟩
          simpa [Real.norm_eq_abs] using this)
        (abs_nonneg _) hTn
    · exact intervalIntegrable_const
    · refine ae_of_all _ (fun u hu => ?_)
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hK' : ContinuousWithinAt (fun x : ℝ => Kf (x * u, x)) (softTimeInterval T) t₀ := by
        have hc : ContinuousWithinAt (fun x : ℝ => (x * u, x)) (softTimeInterval T) t₀ :=
          ((continuous_id.mul continuous_const).prodMk continuous_id).continuousWithinAt
        refine ContinuousWithinAt.comp (g := Kf) (f := fun x : ℝ => (x * u, x))
          (hKc (t₀ * u, t₀) ⟨hmul t₀ ht₀ u hu', ht₀⟩) hc ?_
        intro x hx
        exact ⟨hmul x hx u hu', hx⟩
      exact ContinuousWithinAt.mul continuousWithinAt_id hK'
  -- `m(A_t)` is the integral, for `t ∈ [0,T]`
  have hmeq : ∀ t ∈ softTimeInterval T,
      RieszChaos.m (A_t_R O.U t) = ∫ u in (0 : ℝ)..1, t * Kf (t * u, t) := by
    intro t ht
    have htr := (sde4_trace O hWc hWb ht).2
    calc RieszChaos.m (A_t_R O.U t)
        = ∫ s in (0 : ℝ)..t, ∫ z, (∫ z', O.P s t z z' * W s z z' ∂μ) ∂μ := htr.symm
      _ = ∫ s in (0 : ℝ)..t, Kf (s, t) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [uIcc_of_le ht.1] at hs
          exact hKeq s ⟨hs.1, hs.2.trans ht.2⟩ t ht
      _ = ∫ u in (0 : ℝ)..1, t * Kf (t * u, t) := hsub t ht
  refine ⟨ContinuousOn.congr hG (fun t ht => hmeq t ht), ?_⟩
  have hP0 : P_R O.U 0 0 = 0 := by
    unfold P_R
    rw [O.prop.identity 0 h0]
    ext x
    simp
  have hA0 : A_t_R O.U 0 = 0 := by
    unfold A_t_R
    rw [hP0, neg_zero]
  rw [hA0]
  exact RieszChaos.m_zero

/-- **R3 `sdwr_mean_cont`.** Family form (see `SdwrMeanStmt`). -/
theorem sdwr_mean_cont : SdwrMeanStmt := by
  intro σ hσ0 hσ χ C C₁ hC₁ T fd Φ O hD N hN
  have hD' := hD N hN
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD'.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure (fd N) 0) := hD'.prob 0 h0
  obtain ⟨Bc, hBc0, hBc⟩ := sdk_W_bound C
  refine sdwr_mean_gen (O N) (B := Bc / (softCutoffScale σ N) ^ 2)
    (M0 := C₁ / softCutoffScale σ N) (div_nonneg hBc0 (sq_nonneg _))
    (div_nonneg hC₁ hD'.d_pos.le) h0 (sdk_W_jointCont hD') ?_ ?_
  · intro u hu a b
    exact (hBc _ _ _ _ _ hD' u hu a b).2
  · intro s hs t ht z z'
    exact (O N).P_sup s hs t ht z z'

end RieszChaos.ProofsB
