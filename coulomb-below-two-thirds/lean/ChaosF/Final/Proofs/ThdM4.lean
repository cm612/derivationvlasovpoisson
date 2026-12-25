module

public import ChaosF.Final.Proofs.ThdM3

/-! # Thermal Hessian bound, step M4: the derivative of `Phi(u) = <E_u(x_u), e>` along a characteristic.

For a reference characteristic `u ↦ (x_u, v_u) = phi u 0 z`:
`d/du <E_u(x_u), e> = <DE_s(x) v, e> - D_s(x) e` (`thd_Phi_hasDeriv`), with `D` the functional of `ThdM3`.
Proof: `thd_pathD` on `tau ↦ (tau, x_tau)` and `thd_rep_shift`; the integrand of the derivative splits by the
Vlasov equation `d_t f = -fderiv (f s) z (z.2, E)` into `fderiv (f s) z (v,0) - fderiv (f s) z (z.2,0)
- fderiv (f s) z (0, E z.1)`; the first part is `<DE v, e>` (a line in the position), the last part is zero by the
velocity integration (`thd_vel_zero`). -/

@[expose] public section

namespace ChaosF.Thd

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {γ T pad C c : ℝ} {f : ℝ → Phase → ℝ}

/-- The derivative of `tau ↦ int <K, e> f_s(x + tau v - q.1, q.2)` at `0` (a line in the position). -/
lemma thd_line_rep (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x v e : Pos) :
    HasDerivAt (fun τ : ℝ => ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        f s ((x + τ • v) - q.1, q.2))
      (∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        fderiv ℝ (f s) (x - q.1, q.2) (v, 0)) 0 := by
  have hpos : (0 : ℝ) < 1 / (‖v‖ + 1) := by positivity
  have hl : ∀ τ : ℝ, HasDerivAt (fun τ' : ℝ => (s, x + τ' • v)) ((0 : ℝ), v) τ := by
    intro τ
    have h2 : HasDerivAt (fun τ' : ℝ => x + τ' • v) v τ := by
      simpa using ((hasDerivAt_id τ).smul_const v).const_add x
    exact (hasDerivAt_const τ s).prodMk h2
  have hpos' : (0 : ℝ) < 1 / (‖v‖ + 1) := hpos
  have key := thd_pathD hf (p := fun τ' : ℝ => (s, x + τ' • v)) (p' := fun _ => ((0 : ℝ), v))
    (τ0 := 0) (δ := 1 / (‖v‖ + 1)) (L := ‖v‖) e hpos' (norm_nonneg v)
    (fun _ _ => hs) (fun τ _ => hl τ)
    (by
      intro τ hτ
      rw [Metric.mem_ball, dist_zero_right] at hτ
      have hsub : (x + τ • v) - (x + (0:ℝ) • v) = τ • v := by simp
      show ‖(x + τ • v) - (x + (0:ℝ) • v)‖ ≤ 1
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have h2 : |τ| * (‖v‖ + 1) < 1 := by
        rw [Real.norm_eq_abs] at hτ
        exact (lt_div_iff₀ (by positivity)).1 hτ
      nlinarith [abs_nonneg τ, norm_nonneg v])
    (fun τ _ => ⟨by simp, le_rfl⟩)
  have hfun : (fun τ : ℝ => ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        f s ((x + τ • v) - q.1, q.2)) =
      (fun τ : ℝ => ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        f ((fun τ' : ℝ => ((s, x + τ' • v) : ℝ × Pos)) τ).1 (((fun τ' : ℝ => ((s, x + τ' • v) : ℝ × Pos)) τ).2 - q.1, q.2)) := rfl
  rw [hfun]
  refine key.congr_deriv ?_
  congr 1
  funext q
  dsimp only
  have hx0 : x + (0 : ℝ) • v = x := by simp
  rw [hx0, ← thd_fdf_apply hf hs]

/-- The line derivative: `int <K, e> fderiv (f s) (x - q.1, q.2) (v,0) = <DE_s(x) v, e>`. -/
lemma thd_line_val (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x v e : Pos) :
    ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        fderiv ℝ (f s) (x - q.1, q.2) (v, 0) = inner ℝ (fderiv ℝ (E f s) x v) e := by
  have hE : ContDiff ℝ 2 (E f s) := thd_E_c2 hf.toDensData hs
  have hEd : HasFDerivAt (E f s) (fderiv ℝ (E f s) x) x :=
    ((hE.differentiable (by norm_num)) x).hasFDerivAt
  have hl0 : HasDerivAt (fun τ : ℝ => x + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hcomp : HasDerivAt (fun τ : ℝ => E f s (x + τ • v)) (fderiv ℝ (E f s) x v) 0 :=
    hEd.comp_hasDerivAt_of_eq (0:ℝ) hl0 (by simp)
  have hin : HasDerivAt (fun τ : ℝ => inner ℝ (E f s (x + τ • v)) e) (inner ℝ (fderiv ℝ (E f s) x v) e) 0 := by
    have h := HasDerivAt.inner ℝ hcomp (hasDerivAt_const (0:ℝ) e)
    simpa using h
  have hline := thd_line_rep hf hs x v e
  have hfun : (fun τ : ℝ => ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        f s ((x + τ • v) - q.1, q.2)) = (fun τ : ℝ => inner ℝ (E f s (x + τ • v)) e) := by
    funext τ
    exact (thd_rep_shift hf hs (x + τ • v) e).symm
  rw [hfun] at hline
  exact hline.unique hin

/-- Splitting of the Vlasov equation at a point: `d_t f` against the test direction `(1,(v,0))`. -/
lemma thd_pt_split (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (z : Phase) (v : Pos) :
    fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, z) (1, (v, 0))
      = fderiv ℝ (f s) z (v, 0) - fderiv ℝ (f s) z (z.2, 0) - fderiv ℝ (f s) z (0, E f s z.1) := by
  have h1 : fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, z) (1, (v, 0))
      = fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, z) (1, 0)
        + fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, z) (0, (v, 0)) := by
    rw [← map_add]
    congr 1
    ext <;> simp
  rw [h1, thd_dt_eq hf hs z, ← thd_fdf_apply hf hs z (v, 0)]
  have hsplit : ((z.2, E f s z.1) : Phase) = (z.2, 0) + (0, E f s z.1) := by
    ext <;> simp
  rw [hsplit, map_add]
  ring

/-- The velocity-divergence part integrates to zero. -/
lemma thd_I2_zero (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x e : Pos) :
    ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        fderiv ℝ (f s) (x - q.1, q.2) (0, E f s (x - q.1)) = 0 := by
  have hEm : Measurable (fun q : Phase => E f s (x - q.1)) :=
    ((thd_E_c2 hf.toDensData hs).continuous.measurable).comp (measurable_const.sub measurable_fst)
  have hint : Integrable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (0, E f s (x - q.1))) := by
    refine thd_DD_int hf hs x e (w := fun q : Phase => ((0 : Pos), E f s (x - q.1)))
      (measurable_const.prodMk hEm) hf.C_pos.le ?_
    intro q
    have h := thd_E_bound hf hs (x - q.1)
    have h2 : ‖(((0 : Pos), E f s (x - q.1)) : Phase)‖ = ‖E f s (x - q.1)‖ := by simp
    rw [h2]
    nlinarith [norm_nonneg q.2, hf.C_pos.le]
  rw [thd_prod_int hint]
  have hz : ∀ y : Pos, ∫ v : Pos, inner ℝ (CoulombCutoff.coulombKernel 1 y) e *
      fderiv ℝ (f s) (x - y, v) (0, E f s (x - y)) = 0 := by
    intro y
    rw [integral_const_mul, thd_vel_zero hf hs hf.c_pos (x - y) (E f s (x - y)), mul_zero]
  simp only [hz, integral_zero]

/-- The value of the test-direction integral: `int <K,e> fderiv F (s,(x - q.1,q.2)) (1,(v,0)) = <DE v, e> - D`. -/
lemma thd_Phi_val (hf : ThermalData γ T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) (x v e : Pos) :
    ∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, (x - q.1, q.2)) (1, (v, 0))
      = inner ℝ (fderiv ℝ (E f s) x v) e - thdDD f s x e := by
  have hEm : Measurable (fun q : Phase => E f s (x - q.1)) :=
    ((thd_E_c2 hf.toDensData hs).continuous.measurable).comp (measurable_const.sub measurable_fst)
  have intA : Integrable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (v, 0)) := by
    refine thd_DD_int hf hs x e (w := fun _ : Phase => ((v, (0 : Pos)) : Phase)) measurable_const
      (norm_nonneg v) (fun q => ?_)
    have h : ‖((v, (0 : Pos)) : Phase)‖ = ‖v‖ := by simp
    rw [h]
    nlinarith [norm_nonneg v, norm_nonneg q.2]
  have intB := thd_DDx_int hf hs x e
  have intC : Integrable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (0, E f s (x - q.1))) := by
    refine thd_DD_int hf hs x e (w := fun q : Phase => ((0 : Pos), E f s (x - q.1)))
      (measurable_const.prodMk hEm) hf.C_pos.le ?_
    intro q
    have h := thd_E_bound hf hs (x - q.1)
    have h2 : ‖(((0 : Pos), E f s (x - q.1)) : Phase)‖ = ‖E f s (x - q.1)‖ := by simp
    rw [h2]
    nlinarith [norm_nonneg q.2, hf.C_pos.le]
  have hsplit : ∀ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, (x - q.1, q.2)) (1, (v, 0))
      = (inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x - q.1, q.2) (v, 0)
          - inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0))
        - inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e * fderiv ℝ (f s) (x - q.1, q.2) (0, E f s (x - q.1)) := by
    intro q
    rw [thd_pt_split hf hs]
    dsimp only
    ring
  have hAB : Integrable (fun q : Phase => inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (v, 0) - inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
      fderiv ℝ (f s) (x - q.1, q.2) (q.2, 0)) := intA.sub intB
  rw [integral_congr_ae (Eventually.of_forall hsplit), integral_sub hAB intC,
    integral_sub intA intB, thd_I2_zero hf hs x e, thd_line_val hf hs x v e]
  unfold thdDD
  ring

/-- **Derivative of `Phi`** along a reference characteristic (thermal data). -/
theorem thd_Phi_hasDeriv (hf : ThermalData γ T pad C c f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {s : ℝ} (hs : s ∈ paddedWindow T pad) (z : Phase) (e : Pos) :
    HasDerivAt (fun u : ℝ => inner ℝ (E f u (φ u 0 z).1) e)
      (inner ℝ (fderiv ℝ (E f s) (φ s 0 z).1 (φ s 0 z).2) e - thdDD f s (φ s 0 z).1 e) s := by
  have h0 : (0:ℝ) ∈ paddedWindow T pad := ⟨by linarith [hf.pad_pos], by linarith [hf.T_pos, hf.pad_pos]⟩
  have hopen : IsOpen (paddedWindow T pad) := isOpen_Ioo
  have hcont : ContinuousAt (fun u => φ u 0 z) s := (hφ.deriv 0 h0 s hs z).continuousAt
  have hc1 : Tendsto (fun u => (φ u 0 z).1) (𝓝 s) (𝓝 (φ s 0 z).1) :=
    (continuous_fst.tendsto _).comp hcont
  have hc2 : Tendsto (fun u => (φ u 0 z).2) (𝓝 s) (𝓝 (φ s 0 z).2) :=
    (continuous_snd.tendsto _).comp hcont
  have e1 : ∀ᶠ u in 𝓝 s, dist (φ u 0 z).1 (φ s 0 z).1 < 1 := Metric.tendsto_nhds.1 hc1 1 one_pos
  have e2 : ∀ᶠ u in 𝓝 s, dist (φ u 0 z).2 (φ s 0 z).2 < 1 := Metric.tendsto_nhds.1 hc2 1 one_pos
  have hw : ∀ᶠ u in 𝓝 s, u ∈ paddedWindow T pad := hopen.mem_nhds hs
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hw.and (e1.and e2))
  have hin : ∀ τ ∈ Metric.ball s δ, ((fun u : ℝ => ((u, (φ u 0 z).1) : ℝ × Pos)) τ).1 ∈ paddedWindow T pad :=
    fun τ hτ => (hball (Metric.mem_ball.1 hτ)).1
  have hd : ∀ τ ∈ Metric.ball s δ, HasDerivAt (fun u : ℝ => ((u, (φ u 0 z).1) : ℝ × Pos))
      ((fun u : ℝ => ((1 : ℝ), (φ u 0 z).2)) τ) τ := by
    intro τ hτ
    have hτw := (hball (Metric.mem_ball.1 hτ)).1
    have h1 : HasDerivAt (fun u : ℝ => u) 1 τ := hasDerivAt_id' τ
    have h2 := thd_fst_hasDeriv (hφ.deriv 0 h0 τ hτw z)
    exact h1.prodMk h2
  have hball' : ∀ τ ∈ Metric.ball s δ,
      ‖((fun u : ℝ => ((u, (φ u 0 z).1) : ℝ × Pos)) τ).2
        - ((fun u : ℝ => ((u, (φ u 0 z).1) : ℝ × Pos)) s).2‖ ≤ 1 := by
    intro τ hτ
    have h := (hball (Metric.mem_ball.1 hτ)).2.1
    rw [dist_eq_norm] at h
    exact h.le
  have hLb : ∀ τ ∈ Metric.ball s δ, ‖((fun u : ℝ => ((1 : ℝ), (φ u 0 z).2)) τ).1‖ ≤ ‖(φ s 0 z).2‖ + 1 ∧
      ‖((fun u : ℝ => ((1 : ℝ), (φ u 0 z).2)) τ).2‖ ≤ ‖(φ s 0 z).2‖ + 1 := by
    intro τ hτ
    have h2 := (hball (Metric.mem_ball.1 hτ)).2.2
    rw [dist_eq_norm] at h2
    have h3 := norm_sub_norm_le (φ τ 0 z).2 (φ s 0 z).2
    constructor
    · show ‖(1 : ℝ)‖ ≤ _
      simp
    · show ‖(φ τ 0 z).2‖ ≤ _
      linarith
  have key := thd_pathD hf (p := fun u : ℝ => ((u, (φ u 0 z).1) : ℝ × Pos))
    (p' := fun u : ℝ => ((1 : ℝ), (φ u 0 z).2)) (τ0 := s) (δ := δ) (L := ‖(φ s 0 z).2‖ + 1) e hδ
    (by positivity) hin hd hball' hLb
  have hA : HasDerivAt (fun u : ℝ => inner ℝ (E f u (φ u 0 z).1) e)
      (∫ q : Phase, inner ℝ (CoulombCutoff.coulombKernel 1 q.1) e *
        fderiv ℝ (fun r : ℝ × Phase => f r.1 r.2) (s, ((φ s 0 z).1 - q.1, q.2)) (1, ((φ s 0 z).2, 0))) s := by
    refine key.congr_of_eventuallyEq ?_
    filter_upwards [hw] with u hu
    exact thd_rep_shift hf hu (φ u 0 z).1 e
  exact hA.congr_deriv (thd_Phi_val hf hs (φ s 0 z).1 (φ s 0 z).2 e)

end ChaosF.Thd
