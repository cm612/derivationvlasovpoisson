module

public import ChaosF.Final.Proofs.WeaChain
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Job W3, step (b): calculus helpers for the Vlasov integration by parts (prefix `wbt_`)

Partial derivatives of `G : ℝ × Phase → ℝ` (in time, in `x`, in `v`), the Vlasov splitting of `∂_t f`,
the velocity inner product, and the exponential integrability of the majorants on `Phase`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set intervalIntegral
open scoped ENNReal ContDiff

/-- The window is open and `G` is differentiable at `(t,z)` for `t` in the padded window. -/
theorem wbt_diff {G : ℝ × Phase → ℝ} {T pad : ℝ} {n : WithTop ℕ∞}
    (hG : ContDiffOn ℝ n G (paddedWindow T pad ×ˢ (univ : Set Phase))) (hn : n ≠ 0)
    {t : ℝ} (ht : t ∈ paddedWindow T pad) (z : Phase) : DifferentiableAt ℝ G (t, z) := by
  have hmem : paddedWindow T pad ×ˢ (univ : Set Phase) ∈ nhds (t, z) := by
    apply IsOpen.mem_nhds _ (mk_mem_prod ht (mem_univ _))
    unfold paddedWindow
    exact isOpen_Ioo.prod isOpen_univ
  exact ((hG.contDiffAt hmem).differentiableAt hn)

/-- Continuity in `z` of the partial derivatives of `G` (for fixed time in the window). -/
theorem wbt_fderiv_cont {G : ℝ × Phase → ℝ} {T pad : ℝ} {n : WithTop ℕ∞}
    (hG : ContDiffOn ℝ n G (paddedWindow T pad ×ˢ (univ : Set Phase))) (hn : 1 ≤ n)
    {s : ℝ} (hs : s ∈ paddedWindow T pad) (d : ℝ × Phase) :
    Continuous fun z : Phase => fderiv ℝ G (s, z) d := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) := by
    unfold paddedWindow
    exact isOpen_Ioo.prod isOpen_univ
  have hc := hG.continuousOn_fderiv_of_isOpen hopen hn
  have hmap : Continuous fun z : Phase => ((s, z) : ℝ × Phase) := continuous_const.prodMk continuous_id
  have h1 : Continuous fun z : Phase => fderiv ℝ G (s, z) :=
    hc.comp_continuous hmap (fun z => ⟨hs, mem_univ z⟩)
  exact h1.clm_apply continuous_const

/-- Derivative in the time variable at `(t,z)`. -/
theorem wbt_time {G : ℝ × Phase → ℝ} {t : ℝ} {z : Phase} (hG : DifferentiableAt ℝ G (t, z)) :
    HasDerivAt (fun s => G (s, z)) (fderiv ℝ G (t, z) (1, 0)) t := by
  have hc : HasDerivAt (fun s : ℝ => ((s, z) : ℝ × Phase)) ((1 : ℝ), (0 : Phase)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  exact hG.hasFDerivAt.comp_hasDerivAt t hc

/-- The `Phase`-directional derivative in direction `(0,w)` is the derivative of the slice `z ↦ G(t,z)`. -/
theorem wbt_snd {G : ℝ × Phase → ℝ} {t : ℝ} {z : Phase} (hG : DifferentiableAt ℝ G (t, z)) (w : Phase) :
    fderiv ℝ G (t, z) (0, w) = fderiv ℝ (fun z' : Phase => G (t, z')) z w := by
  have hL : HasFDerivAt (fun z' : Phase => ((t, z') : ℝ × Phase))
      ((0 : Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Phase)) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have h := (hG.hasFDerivAt.comp z hL).fderiv
  have h2 := congrArg (fun A => A w) h
  simp at h2
  exact h2.symm

/-- Line derivative in the `x`-variable, direction `w`, of the slice `x ↦ G(t,x,v)`. -/
theorem wbt_line_x {G : ℝ × Phase → ℝ} {t : ℝ} {x v : Pos} (hG : DifferentiableAt ℝ G (t, (x, v)))
    (w : Pos) :
    HasLineDerivAt ℝ (fun x' : Pos => G (t, (x', v))) (fderiv ℝ G (t, (x, v)) (0, (w, 0))) x w := by
  have hL : HasFDerivAt (fun x' : Pos => ((t, (x', v)) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Pos).prod (0 : Pos →L[ℝ] Pos))) x :=
    (hasFDerivAt_const t x).prodMk ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
  exact (HasFDerivAt.comp x hG.hasFDerivAt hL).hasLineDerivAt w

/-- Line derivative in the `v`-variable, direction `w`, of the slice `v ↦ G(t,x,v)`. -/
theorem wbt_line_v {G : ℝ × Phase → ℝ} {t : ℝ} {x v : Pos} (hG : DifferentiableAt ℝ G (t, (x, v)))
    (w : Pos) :
    HasLineDerivAt ℝ (fun v' : Pos => G (t, (x, v'))) (fderiv ℝ G (t, (x, v)) (0, (0, w))) v w := by
  have hL : HasFDerivAt (fun v' : Pos => ((t, (x, v')) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) v :=
    (hasFDerivAt_const t v).prodMk ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
  exact (HasFDerivAt.comp v hG.hasFDerivAt hL).hasLineDerivAt w

/-- The velocity gradient is the `v`-slice derivative. -/
theorem wbt_inner_vel {φ : ℝ → Phase → ℝ} {T pad K : ℝ} (hφ : WeakTest T pad K φ) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) (F : Pos) :
    inner ℝ (velocityGrad φ t z) F = fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) (0, (0, F)) := by
  have hΦ : DifferentiableAt ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z) :=
    wbt_diff hφ.time_C1 (by norm_num) ht z
  have hL : HasFDerivAt (fun v' : Pos => ((t, (z.1, v')) : ℝ × Phase))
      ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) z.2 :=
    (hasFDerivAt_const t z.2).prodMk ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hΦ' : HasFDerivAt (fun p : ℝ × Phase => φ p.1 p.2) (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z))
      (t, (z.1, z.2)) := hΦ.hasFDerivAt
  have hD := HasFDerivAt.comp z.2 hΦ' hL
  have hfd : fderiv ℝ (fun v' : Pos => φ t (z.1, v')) z.2 =
      (fderiv ℝ (fun p : ℝ × Phase => φ p.1 p.2) (t, z)).comp
        ((0 : Pos →L[ℝ] ℝ).prod ((0 : Pos →L[ℝ] Pos).prod (ContinuousLinearMap.id ℝ Pos))) :=
    hD.fderiv
  unfold velocityGrad gradient
  rw [InnerProductSpace.toDual_symm_apply, hfd]
  simp

/-- Splitting of the Vlasov equation: `∂_t f = -(∂_x f·v + ∂_v f·E)` at `(t,z)`. -/
theorem wbt_vlasov_split {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (1, 0) =
      -(fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, (z.2, 0)) +
        fderiv ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) (0, (0, E f t z.1))) := by
  have h := hf.equation t ht z
  have hsplit : ((1 : ℝ), (z.2, E f t z.1)) = (1, (0 : Phase)) + ((0 : ℝ), (z.2, (0 : Pos))) +
      ((0 : ℝ), ((0 : Pos), E f t z.1)) := by
    ext <;> simp
  rw [hsplit, map_add, map_add] at h
  linarith

/-- The majorant of the density and its derivative on `Phase`. -/
noncomputable def wbt_e (c : ℝ) (z : Phase) : ℝ :=
  Real.exp (-(c * ‖z.1‖)) * Real.exp (-(c * ‖z.2‖))

/-- Bound of the density `f_t` by the majorant. -/
theorem wbt_f_bd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) : ‖f t z‖ ≤ C * wbt_e c z := by
  have h := hf.density_derivatives t ht z 0 (by norm_num)
  rw [norm_iteratedFDeriv_zero] at h
  calc ‖f t z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := h
    _ = C * wbt_e c z := by
      unfold wbt_e
      rw [← Real.exp_add]
      ring_nf

/-- Bound of the derivative of `f_t` on `Phase` by the majorant. -/
theorem wbt_df_bd {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) : ‖fderiv ℝ (f t) z‖ ≤ C * wbt_e c z := by
  have h := hf.density_derivatives t ht z 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  calc ‖fderiv ℝ (f t) z‖ ≤ C * Real.exp (-c * (‖z.1‖ + ‖z.2‖)) := h
    _ = C * wbt_e c z := by
      unfold wbt_e
      rw [← Real.exp_add]
      ring_nf

theorem wbt_int_e {c : ℝ} (hc : 0 < c) : Integrable (fun z : Phase => wbt_e c z) volume := by
  have h1 : Integrable (fun x : Pos => Real.exp (-(c * ‖x‖))) volume :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm hc
  have h2 := h1.mul_prod h1
  exact h2

/-- `(1 + |v|) e^{-c|v|}` is integrable (bounded by `(1 + 2/c) e^{-c|v|/2}`). -/
theorem wbt_int_v {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => (1 + ‖v‖) * Real.exp (-(c * ‖v‖))) volume := by
  have hI : Integrable (fun v : Pos => Real.exp (-((c / 2) * ‖v‖))) volume :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm (by linarith)
  refine Integrable.mono' (hI.const_mul (1 + 2 / c)) ?_ ?_
  · exact (by fun_prop : Continuous fun v : Pos => (1 + ‖v‖) * Real.exp (-(c * ‖v‖))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun v => ?_
    have hr0 : 0 ≤ ‖v‖ := norm_nonneg v
    have hpos : 0 ≤ (1 + ‖v‖) * Real.exp (-(c * ‖v‖)) := by positivity
    rw [Real.norm_of_nonneg hpos]
    generalize ‖v‖ = r at hr0 ⊢
    obtain ⟨y, hy⟩ : ∃ y, y = (c / 2) * r := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (-y) := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = Real.exp y := ⟨_, rfl⟩
    have hab : a * b = 1 := by
      rw [ha, hb, ← Real.exp_add]; simp
    have ha0 : 0 < a := by rw [ha]; exact Real.exp_pos _
    have ha1 : a ≤ 1 := by rw [ha]; exact Real.exp_le_one_iff.2 (by linarith)
    have hyb : y ≤ b := by
      have := Real.add_one_le_exp y
      rw [hb]; linarith
    have hexp : Real.exp (-(c * r)) = a * a := by
      rw [ha, ← Real.exp_add]; congr 1; rw [hy]; ring
    have hexp2 : Real.exp (-((c / 2) * r)) = a := by rw [ha, hy]
    have hcpos : 0 < c := hc
    have hya : y * a ≤ 1 := by nlinarith
    have hr' : r = 2 * y / c := by rw [hy]; field_simp
    have key : (1 + r) * (a * a) ≤ (1 + 2 / c) * a := by
      have h2 : (1 + r) * (a * a) = a * a + (2 / c) * ((y * a) * a) := by
        rw [hr']; field_simp
      have h3 : (2 / c) * ((y * a) * a) ≤ (2 / c) * a := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
      have h4 : a * a ≤ a := by nlinarith
      nlinarith
    rw [hexp, hexp2]
    exact key

end ChaosF
