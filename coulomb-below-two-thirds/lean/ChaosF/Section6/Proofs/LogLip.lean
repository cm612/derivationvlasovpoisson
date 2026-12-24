module

public import ChaosF.Setting.Basic
public import RepulsiveChaos.Restart.Shell.Taylor.FlowLip
public import RepulsiveChaos.Infra.Flow.Reference

/-! # Part F, Section 6: the logarithm of the density is Lipschitz in the position (`log_lip_x`)

Route.  For a datum `f` of `ChaosData` with the reference flow `φ`, the density is constant along the flow
(`ll_conserv`), and its logarithm is `Cf`-Lipschitz in the velocity (`ll_score_lip`, from the bounded score).
Moving the position by `x - x'` at fixed velocity changes the flow map `z ↦ φ(t+δ,t) z` only by `O(δ²)`
(`ll_gap`); for a short time `δ` (depending on `Cf` and `pad` only) a fixed point (`ll_solve`) matches the
positions at time `t+δ`, and the two comparisons add up.
Helper names carry the prefix `ll_`.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology

/-- The datum is smooth (in particular differentiable) at every point of the open window times `Phase`. -/
theorem ll_open_diff {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (z : Phase) :
    DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (t, z) := by
  have hopen : IsOpen (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hmem : (t, z) ∈ paddedWindow T pad ×ˢ (univ : Set Phase) := ⟨ht, mem_univ _⟩
  exact (hf.smooth.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)

/-- The density is constant along the reference characteristics. -/
theorem ll_conserv {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t s : ℝ}
    (ht : t ∈ paddedWindow T pad) (hs : s ∈ paddedWindow T pad) (z : Phase) :
    f s (φ s t z) = f t z := by
  have hconst : ∀ u ∈ paddedWindow T pad,
      HasDerivWithinAt (fun u => f u (φ u t z)) 0 (paddedWindow T pad) u := by
    intro u hu
    have hγ : HasDerivAt (fun u : ℝ => (u, φ u t z))
        (1, ((φ u t z).2, RepulsiveChaos.E f u (φ u t z).1)) u :=
      (hasDerivAt_id' u).prodMk (hφ.deriv t ht u hu z)
    have key := (ll_open_diff hf hu (φ u t z)).hasFDerivAt.comp_hasDerivAt u hγ
    rw [hf.equation u hu (φ u t z)] at key
    exact key.hasDerivWithinAt
  have hcs : ‖f s (φ s t z) - f t (φ t t z)‖ ≤ 0 * ‖s - t‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun u => f u (φ u t z))
      (f' := fun _ => (0 : ℝ)) hconst (fun _ _ => by simp) (convex_Ioo (-pad) (T + pad)) ht hs
  rw [zero_mul, hφ.self t ht z] at hcs
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hcs)

/-- The logarithm of the density is `C`-Lipschitz in the velocity, at every time of the window. -/
theorem ll_score_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) (y a b : Pos) :
    |Real.log (f s (y, a)) - Real.log (f s (y, b))| ≤ C * ‖a - b‖ := by
  have hdiff : ∀ v : Pos, DifferentiableAt ℝ (fun v : Pos => f s (y, v)) v := by
    intro v
    have hin : DifferentiableAt ℝ (fun v : Pos => ((s, (y, v)) : ℝ × Phase)) v :=
      (differentiableAt_const s).prodMk ((differentiableAt_const y).prodMk differentiableAt_id)
    have h1 : DifferentiableAt ℝ (fun p : ℝ × Phase => f p.1 p.2) (s, (y, v)) :=
      ll_open_diff hf hs (y, v)
    show DifferentiableAt ℝ ((fun p : ℝ × Phase => f p.1 p.2) ∘ (fun v : Pos => ((s, (y, v)) : ℝ × Phase))) v
    exact h1.comp v hin
  have hlog : ∀ v : Pos, DifferentiableAt ℝ (fun v : Pos => Real.log (f s (y, v))) v :=
    fun v => (hdiff v).log (hf.positive s hs (y, v)).ne'
  have hgrad : ∀ v : Pos, ‖fderiv ℝ (fun v : Pos => Real.log (f s (y, v))) v‖ ≤ C := by
    intro v
    have hsc : ‖score f s (y, v)‖ ≤ C := by
      have h := hf.field_score_derivatives s hs (y, v) 0 (by norm_num)
      rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_zero] at h
      linarith [norm_nonneg (RepulsiveChaos.E f s (y, v).1)]
    have hneg : gradient (fun v : Pos => Real.log (f s (y, v))) v = -score f s (y, v) := by
      simp only [score, neg_neg]
    rw [← toDual_gradient, LinearIsometryEquiv.norm_map, hneg, norm_neg]
    exact hsc
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun v : Pos => Real.log (f s (y, v)))
    (s := univ) (fun v _ => hlog v) (fun v _ => hgrad v) convex_univ (mem_univ b) (mem_univ a)
  simpa [Real.norm_eq_abs] using key

/-- The velocity component of a differentiable path. -/
theorem ll_snd_hasDeriv {g : ℝ → Phase} {D : Phase} {u : ℝ} (h : HasDerivAt g D u) :
    HasDerivAt (fun x => (g x).2) D.2 u :=
  (show HasFDerivAt (Prod.snd : Pos × Pos → Pos) (ContinuousLinearMap.snd ℝ Pos Pos) (g u) from
    hasFDerivAt_snd).comp_hasDerivAt u h

/-- The position component of a differentiable path. -/
theorem ll_fst_hasDeriv {g : ℝ → Phase} {D : Phase} {u : ℝ} (h : HasDerivAt g D u) :
    HasDerivAt (fun x => (g x).1) D.1 u :=
  (show HasFDerivAt (Prod.fst : Pos × Pos → Pos) (ContinuousLinearMap.fst ℝ Pos Pos) (g u) from
    hasFDerivAt_fst).comp_hasDerivAt u h

/-- The reference characteristic from `t`, as a function of the lag `x`. -/
theorem ll_path_deriv {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {t : ℝ} (ht : t ∈ paddedWindow T pad) {u : ℝ}
    (hu : t + u ∈ paddedWindow T pad) (z : Phase) :
    HasDerivAt (fun x => φ (t + x) t z)
      ((φ (t + u) t z).2, RepulsiveChaos.E f (t + u) (φ (t + u) t z).1) u :=
  (hφ.deriv t ht (t + u) hu z).comp_const_add t u

/-- The field `E f r` is `C`-Lipschitz at every time of the window. -/
theorem ll_E_lip {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f) {r : ℝ}
    (hr : r ∈ paddedWindow T pad) (a b : Pos) :
    ‖RepulsiveChaos.E f r a - RepulsiveChaos.E f r b‖ ≤ C * ‖a - b‖ := by
  have h := (RepulsiveChaos.reference_field_lip hf.toRepulsive r hr).dist_le_mul a b
  rw [dist_eq_norm, dist_eq_norm] at h
  exact h

/-- **Displacement of the flow** (Taylor estimate for the position): the position deviation after time `δ`,
corrected by the free motion `x + δ v`, is `O(δ²)` in the initial phase difference. -/
theorem ll_gap {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t δ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hδ : 0 < δ) (hcov : Icc t (t + δ) ⊆ paddedWindow T pad)
    (z1 z2 : Phase) :
    ‖((φ (t + δ) t z1).1 - z1.1 - δ • z1.2) - ((φ (t + δ) t z2).1 - z2.1 - δ • z2.2)‖ ≤
      C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖z1 - z2‖ := by
  have hC : 0 ≤ C := hf.C_pos.le
  have hW : ∀ u ∈ Icc (0 : ℝ) δ, t + u ∈ paddedWindow T pad := fun u hu =>
    hcov ⟨by linarith [hu.1], by linarith [hu.2]⟩
  -- the velocity deviation `h u` is bounded by `K δ ‖z₁ - z₂‖`
  have hbound1 : ∀ u ∈ Icc (0 : ℝ) δ,
      ‖RepulsiveChaos.E f (t + u) (φ (t + u) t z1).1 - RepulsiveChaos.E f (t + u) (φ (t + u) t z2).1‖ ≤
        C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ := by
    intro u hu
    have h1 := ll_E_lip hf (hW u hu) (φ (t + u) t z1).1 (φ (t + u) t z2).1
    have h2 := RepulsiveChaos.shell_flow_lip hf.toRepulsive hφ ht hcov hδ.le z1 z2 u hu
    have h3 : ‖(φ (t + u) t z1).1 - (φ (t + u) t z2).1‖ ≤ ‖φ (t + u) t z1 - φ (t + u) t z2‖ := by
      rw [← Prod.fst_sub]; exact norm_fst_le _
    have h4 : Real.exp ((1 + C) * u) ≤ Real.exp ((1 + C) * δ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by linarith))
    calc ‖RepulsiveChaos.E f (t + u) (φ (t + u) t z1).1 - RepulsiveChaos.E f (t + u) (φ (t + u) t z2).1‖
        ≤ C * ‖(φ (t + u) t z1).1 - (φ (t + u) t z2).1‖ := h1
      _ ≤ C * (Real.exp ((1 + C) * u) * ‖z1 - z2‖) := mul_le_mul_of_nonneg_left (h3.trans h2) hC
      _ ≤ C * (Real.exp ((1 + C) * δ) * ‖z1 - z2‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) hC
      _ = C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ := by ring
  set h : ℝ → Pos := fun u => (φ (t + u) t z1).2 - (φ (t + u) t z2).2 - (z1.2 - z2.2) with hh
  have hderivh : ∀ u ∈ Icc (0 : ℝ) δ, HasDerivWithinAt h
      (RepulsiveChaos.E f (t + u) (φ (t + u) t z1).1 - RepulsiveChaos.E f (t + u) (φ (t + u) t z2).1)
      (Icc (0 : ℝ) δ) u := by
    intro u hu
    have d1 := ll_snd_hasDeriv (ll_path_deriv hφ ht (hW u hu) z1)
    have d2 := ll_snd_hasDeriv (ll_path_deriv hφ ht (hW u hu) z2)
    exact ((d1.sub d2).sub_const _).hasDerivWithinAt
  have hh0 : h 0 = 0 := by
    simp only [hh, add_zero, hφ.self t ht z1, hφ.self t ht z2, sub_self]
  have hhb : ∀ u ∈ Icc (0 : ℝ) δ, ‖h u‖ ≤ C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ * δ := by
    intro u hu
    have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderivh
      (fun x hx => hbound1 x hx) (convex_Icc (0 : ℝ) δ) (left_mem_Icc.mpr hδ.le) hu
    rw [hh0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (by linarith [hu.1] : (0 : ℝ) ≤ u)] at key
    have hK : 0 ≤ C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ := by positivity
    exact key.trans (mul_le_mul_of_nonneg_left hu.2 hK)
  -- the position deviation minus the free motion `k u`
  set k : ℝ → Pos := fun u => ((φ (t + u) t z1).1 - (φ (t + u) t z2).1) - (z1.1 - z2.1) - u • (z1.2 - z2.2)
    with hk
  have hderivk : ∀ u ∈ Icc (0 : ℝ) δ, HasDerivWithinAt k (h u) (Icc (0 : ℝ) δ) u := by
    intro u hu
    have d1 := ll_fst_hasDeriv (ll_path_deriv hφ ht (hW u hu) z1)
    have d2 := ll_fst_hasDeriv (ll_path_deriv hφ ht (hW u hu) z2)
    have dd : HasDerivAt (fun x : ℝ => x • (z1.2 - z2.2)) (z1.2 - z2.2) u := by
      simpa using (hasDerivAt_id' u).smul_const (z1.2 - z2.2)
    exact ((((d1.sub d2).sub_const _).sub dd)).hasDerivWithinAt
  have hk0 : k 0 = 0 := by
    simp only [hk, add_zero, hφ.self t ht z1, hφ.self t ht z2, sub_self, zero_smul]
  have hkδ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderivk
    (fun x hx => hhb x hx) (convex_Icc (0 : ℝ) δ) (left_mem_Icc.mpr hδ.le) (right_mem_Icc.mpr hδ.le)
  rw [hk0, sub_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hδ] at hkδ
  have hgoal : ((φ (t + δ) t z1).1 - z1.1 - δ • z1.2) - ((φ (t + δ) t z2).1 - z2.1 - δ • z2.2) = k δ := by
    simp only [hk, smul_sub]
    abel
  rw [hgoal]
  calc ‖k δ‖ ≤ C * Real.exp ((1 + C) * δ) * ‖z1 - z2‖ * δ * δ := hkδ
    _ = C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖z1 - z2‖ := by ring

/-- Norm of a pair difference in the sum bound. -/
theorem ll_norm_prod_le (a b : Pos) : ‖((a, b) : Phase)‖ ≤ ‖a‖ + ‖b‖ := by
  rw [Prod.norm_def]
  exact max_le (le_add_of_nonneg_right (norm_nonneg b)) (le_add_of_nonneg_left (norm_nonneg a))

theorem ll_phase_sub_norm (a b c d : Pos) : ‖((a, b) : Phase) - ((c, d) : Phase)‖ ≤ ‖a - c‖ + ‖b - d‖ := by
  rw [Prod.mk_sub_mk]
  exact ll_norm_prod_le _ _

theorem ll_snd_sub_le (a b : Phase) : ‖a.2 - b.2‖ ≤ ‖a - b‖ := by
  rw [← Prod.snd_sub]
  exact norm_snd_le _

/-- The fixed point: the position at time `t + δ` of a point `(x', w)` can be matched to that of `(x, v)`. -/
theorem ll_solve {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad C c f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t δ : ℝ}
    (ht : t ∈ paddedWindow T pad) (hδ : 0 < δ) (hcov : Icc t (t + δ) ⊆ paddedWindow T pad)
    (hK : C * Real.exp ((1 + C) * δ) * δ ≤ 1 / 4) (x x' v : Pos) :
    ∃ w : Pos, (φ (t + δ) t (x', w)).1 = (φ (t + δ) t (x, v)).1 := by
  obtain ⟨G, hG⟩ : ∃ G : Pos → Pos, ∀ w, G w = (φ (t + δ) t (x', w)).1 - x' - δ • w :=
    ⟨fun w => (φ (t + δ) t (x', w)).1 - x' - δ • w, fun w => rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : Pos → Pos, ∀ w, F w = δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w) :=
    ⟨fun w => δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w), fun w => rfl⟩
  have hgap : ∀ w1 w2 : Pos, ‖G w1 - G w2‖ ≤ C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖w1 - w2‖ := by
    intro w1 w2
    have hg := ll_gap hf hφ ht hδ hcov (x', w1) (x', w2)
    have hd : ‖((x', w1) : Phase) - (x', w2)‖ ≤ ‖w1 - w2‖ := by
      have := ll_phase_sub_norm x' w1 x' w2
      rwa [sub_self, norm_zero, zero_add] at this
    rw [hG, hG]
    exact hg.trans (mul_le_mul_of_nonneg_left hd (mul_nonneg (mul_nonneg (hf.C_pos.le) (Real.exp_pos _).le) (sq_nonneg δ)))
  have hlip : ∀ w1 w2 : Pos, ‖F w1 - F w2‖ ≤ (1 / 4) * ‖w1 - w2‖ := by
    intro w1 w2
    have hFd : F w1 - F w2 = δ⁻¹ • (G w2 - G w1) := by
      rw [hF, hF, ← smul_sub]
      congr 1
      abel
    calc ‖F w1 - F w2‖ = δ⁻¹ * ‖G w1 - G w2‖ := by
          rw [hFd, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le), norm_sub_rev]
      _ ≤ δ⁻¹ * (C * Real.exp ((1 + C) * δ) * δ ^ 2 * ‖w1 - w2‖) :=
          mul_le_mul_of_nonneg_left (hgap w1 w2) (inv_nonneg.mpr hδ.le)
      _ = (C * Real.exp ((1 + C) * δ) * δ) * ‖w1 - w2‖ := by
          field_simp
      _ ≤ (1 / 4) * ‖w1 - w2‖ := mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  have hc : ContractingWith (1 / 4 : NNReal) F := by
    unfold ContractingWith
    refine ⟨by norm_num, ?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro w1 w2
    rw [dist_eq_norm, dist_eq_norm]
    have h14 : ((1 / 4 : NNReal) : ℝ) = 1 / 4 := by norm_num
    rw [h14]
    exact hlip w1 w2
  obtain ⟨w, hw⟩ : ∃ w, F w = w := ⟨_, hc.fixedPoint_isFixedPt⟩
  refine ⟨w, ?_⟩
  have hw' : δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w) = w := by rw [← hF]; exact hw
  have h1 : δ • (δ⁻¹ • ((φ (t + δ) t (x, v)).1 - x' - G w)) = δ • w := by rw [hw']
  rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, hG] at h1
  rw [← sub_eq_zero]
  have e : (φ (t + δ) t (x', w)).1 - (φ (t + δ) t (x, v)).1 =
      -((φ (t + δ) t (x, v)).1 - x' - ((φ (t + δ) t (x', w)).1 - x' - δ • w) - δ • w) := by abel
  rw [e, h1, sub_self, neg_zero]

/-- The tail estimate: the velocity difference of the matched points is `≤ (2/δ)` times the position difference. -/
theorem ll_tail {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (K : ℝ) (hKd : K * δ ^ 2 ≤ δ / 4)
    (x x' v w A B C0 : Pos) (hid : δ • (w - v) = (x - x') + (A - B))
    (h1 : ‖A - C0‖ ≤ K * δ ^ 2 * ‖x - x'‖) (h2 : ‖C0 - B‖ ≤ K * δ ^ 2 * ‖v - w‖) :
    ‖w - v‖ ≤ 2 / δ * ‖x - x'‖ := by
  have hK1 : K * δ ^ 2 * ‖x - x'‖ ≤ δ / 4 * ‖x - x'‖ := mul_le_mul_of_nonneg_right hKd (norm_nonneg _)
  have hK2 : K * δ ^ 2 * ‖v - w‖ ≤ δ / 4 * ‖v - w‖ := mul_le_mul_of_nonneg_right hKd (norm_nonneg _)
  have hvw : ‖v - w‖ = ‖w - v‖ := norm_sub_rev _ _
  have hn : δ * ‖w - v‖ ≤ ‖x - x'‖ + δ / 4 * ‖x - x'‖ + δ / 4 * ‖w - v‖ := by
    have e1 : ‖δ • (w - v)‖ = δ * ‖w - v‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
    have tri : ‖A - B‖ ≤ ‖A - C0‖ + ‖C0 - B‖ := by
      rw [show A - B = (A - C0) + (C0 - B) by abel]
      exact norm_add_le _ _
    calc δ * ‖w - v‖ = ‖δ • (w - v)‖ := e1.symm
      _ = ‖(x - x') + (A - B)‖ := by rw [hid]
      _ ≤ ‖x - x'‖ + ‖A - B‖ := norm_add_le _ _
      _ ≤ ‖x - x'‖ + (‖A - C0‖ + ‖C0 - B‖) := by linarith
      _ ≤ ‖x - x'‖ + (K * δ ^ 2 * ‖x - x'‖ + K * δ ^ 2 * ‖v - w‖) := by linarith
      _ ≤ ‖x - x'‖ + (δ / 4 * ‖x - x'‖ + δ / 4 * ‖v - w‖) := by linarith
      _ = ‖x - x'‖ + δ / 4 * ‖x - x'‖ + δ / 4 * ‖w - v‖ := by rw [hvw]; ring
  have hdb : δ * ‖x - x'‖ ≤ ‖x - x'‖ := mul_le_of_le_one_left (norm_nonneg _) hδ1
  have h2b : δ * ‖w - v‖ ≤ 2 * ‖x - x'‖ := by
    linarith [norm_nonneg (x - x')]
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-- The time step: a short time `δ` with `δ ≤ pad/2`, `δ ≤ 1` and `Cf e^{(1+Cf)δ} δ ≤ 1/4`. -/
theorem ll_step_exists (pad Cf : ℝ) (hpad : 0 < pad) (hCf : 0 < Cf) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ pad / 2 ∧ δ ≤ 1 ∧ Cf * Real.exp ((1 + Cf) * δ) * δ ≤ 1 / 4 := by
  have hE : 0 < Real.exp (1 + Cf) := Real.exp_pos _
  have hδa : 0 < 1 / (4 * Cf * Real.exp (1 + Cf)) := by positivity
  refine ⟨min (pad / 2) (min 1 (1 / (4 * Cf * Real.exp (1 + Cf)))), lt_min (by linarith)
    (lt_min one_pos hδa), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have hδpos : 0 < min (pad / 2) (min 1 (1 / (4 * Cf * Real.exp (1 + Cf)))) :=
    lt_min (by linarith) (lt_min one_pos hδa)
  have hδ1 : min (pad / 2) (min 1 (1 / (4 * Cf * Real.exp (1 + Cf)))) ≤ 1 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : min (pad / 2) (min 1 (1 / (4 * Cf * Real.exp (1 + Cf)))) ≤ 1 / (4 * Cf * Real.exp (1 + Cf)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  generalize min (pad / 2) (min 1 (1 / (4 * Cf * Real.exp (1 + Cf)))) = δ at hδpos hδ1 hδ2 ⊢
  have hexp : Real.exp ((1 + Cf) * δ) ≤ Real.exp (1 + Cf) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by linarith) hδ1)
  calc Cf * Real.exp ((1 + Cf) * δ) * δ ≤ Cf * Real.exp (1 + Cf) * δ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hCf.le) hδpos.le
    _ ≤ Cf * Real.exp (1 + Cf) * (1 / (4 * Cf * Real.exp (1 + Cf))) :=
        mul_le_mul_of_nonneg_left hδ2 (by positivity)
    _ = 1 / 4 := by field_simp

/-- **The log-Lipschitz bound in the position** (for positive `Cf`, `pad`). -/
theorem ll_main (T pad Cf cf : ℝ) (hpad : 0 < pad) (hCf : 0 < Cf) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ t ∈ Icc (0 : ℝ) T,
      ∀ x x' v : Pos, |Real.log (f t (x, v)) - Real.log (f t (x', v))| ≤ C₁ * ‖x - x'‖ := by
  obtain ⟨δ, hδpos, hδpad, hδ1, hK⟩ := ll_step_exists pad Cf hpad hCf
  have hWpos : 0 < 2 / δ := div_pos two_pos hδpos
  refine ⟨Cf * (Real.exp ((1 + Cf) * δ) * (1 + 2 / δ) + 2 / δ), ?_, ?_⟩
  · exact mul_pos hCf (add_pos (mul_pos (Real.exp_pos _) (by linarith)) hWpos)
  intro f hf t ht x x' v
  obtain ⟨φ, hφ, -⟩ := RepulsiveChaos.referenceFlow_exists hf.toRepulsive
  obtain ⟨ht0, htT⟩ := ht
  have hpadW : ∀ u : ℝ, -pad < u → u < T + pad → u ∈ paddedWindow T pad := fun u h1 h2 => by
    simp only [paddedWindow, Set.mem_Ioo]
    exact ⟨h1, h2⟩
  have ht' : t ∈ paddedWindow T pad := hpadW t (by linarith) (by linarith)
  have hs' : t + δ ∈ paddedWindow T pad := hpadW (t + δ) (by linarith) (by linarith)
  have hcov : Icc t (t + δ) ⊆ paddedWindow T pad := fun u hu =>
    hpadW u (by linarith [hu.1]) (by linarith [hu.2])
  obtain ⟨w, hw⟩ := ll_solve hf hφ ht' hδpos hcov hK x x' v
  -- the velocity bound for the matched points
  have hd1 : ‖((x, v) : Phase) - (x', v)‖ ≤ ‖x - x'‖ := by
    have := ll_phase_sub_norm x v x' v
    rwa [sub_self, norm_zero, add_zero] at this
  have hd2 : ‖((x', v) : Phase) - (x', w)‖ ≤ ‖v - w‖ := by
    have := ll_phase_sub_norm x' v x' w
    rwa [sub_self, norm_zero, zero_add] at this
  have hKc : 0 ≤ Cf * Real.exp ((1 + Cf) * δ) * δ ^ 2 :=
    mul_nonneg (mul_nonneg hCf.le (Real.exp_pos _).le) (sq_nonneg δ)
  have hKd : Cf * Real.exp ((1 + Cf) * δ) * δ ^ 2 ≤ δ / 4 := by
    have e : Cf * Real.exp ((1 + Cf) * δ) * δ ^ 2 = (Cf * Real.exp ((1 + Cf) * δ) * δ) * δ := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hK hδpos.le
    linarith
  have hgap1 := ll_gap hf hφ ht' hδpos hcov (x, v) (x', v)
  have hgap2 := ll_gap hf hφ ht' hδpos hcov (x', v) (x', w)
  dsimp only at hgap1 hgap2
  have hid : δ • (w - v) = (x - x') + (((φ (t + δ) t (x, v)).1 - x - δ • v) - ((φ (t + δ) t (x', w)).1 - x' - δ • w)) := by
    simp only [smul_sub]
    rw [hw]
    abel
  have hwv : ‖w - v‖ ≤ 2 / δ * ‖x - x'‖ := by
    refine ll_tail hδpos hδ1 (Cf * Real.exp ((1 + Cf) * δ)) hKd x x' v w
      ((φ (t + δ) t (x, v)).1 - x - δ • v) ((φ (t + δ) t (x', w)).1 - x' - δ • w)
      ((φ (t + δ) t (x', v)).1 - x' - δ • v) hid ?_ ?_
    · exact (le_trans hgap1 (mul_le_mul_of_nonneg_left hd1 hKc))
    · exact (le_trans hgap2 (mul_le_mul_of_nonneg_left hd2 hKc))
  -- the velocities at time `t + δ`
  have hsh := RepulsiveChaos.shell_flow_lip hf.toRepulsive hφ ht' hcov hδpos.le (x, v) (x', w) δ
    ⟨hδpos.le, le_rfl⟩
  have hsd := ll_phase_sub_norm x v x' w
  have hvel : ‖(φ (t + δ) t (x, v)).2 - (φ (t + δ) t (x', w)).2‖ ≤
      Real.exp ((1 + Cf) * δ) * (‖x - x'‖ + ‖w - v‖) := by
    refine (ll_snd_sub_le _ _).trans (hsh.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le))
    rw [norm_sub_rev v w] at hsd
    exact hsd
  -- conservation and the two score bounds
  have hA : Real.log (f t (x, v)) = Real.log (f (t + δ) ((φ (t + δ) t (x, v)).1, (φ (t + δ) t (x, v)).2)) := by
    rw [← ll_conserv hf hφ ht' hs' (x, v)]
  have hB : Real.log (f t (x', w)) = Real.log (f (t + δ) ((φ (t + δ) t (x, v)).1, (φ (t + δ) t (x', w)).2)) := by
    rw [← ll_conserv hf hφ ht' hs' (x', w)]
    exact congrArg (fun p => Real.log (f (t + δ) p)) (Prod.ext hw rfl)
  have S1 : |Real.log (f t (x, v)) - Real.log (f t (x', w))| ≤
      Cf * ‖(φ (t + δ) t (x, v)).2 - (φ (t + δ) t (x', w)).2‖ := by
    rw [hA, hB]
    exact ll_score_lip hf hs' _ _ _
  have S2 : |Real.log (f t (x', w)) - Real.log (f t (x', v))| ≤ Cf * ‖w - v‖ :=
    ll_score_lip hf ht' x' w v
  have tri := abs_sub_le (Real.log (f t (x, v))) (Real.log (f t (x', w))) (Real.log (f t (x', v)))
  have hCe : 0 ≤ Cf * Real.exp ((1 + Cf) * δ) := mul_nonneg hCf.le (Real.exp_pos _).le
  have hfin1 : Cf * ‖(φ (t + δ) t (x, v)).2 - (φ (t + δ) t (x', w)).2‖ ≤
      Cf * (Real.exp ((1 + Cf) * δ) * (‖x - x'‖ + ‖w - v‖)) :=
    mul_le_mul_of_nonneg_left hvel hCf.le
  have hfin2 := mul_le_mul_of_nonneg_left hwv hCe
  have hfin3 := mul_le_mul_of_nonneg_left hwv hCf.le
  nlinarith [hfin1, hfin2, hfin3, S1, S2, tri]

/-- **The logarithm of the density is Lipschitz in the position** (`log_lip_x`, L5381-5404 for the coarse marks). -/
theorem log_lip_x (T pad Cf cf : ℝ) : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x x' v : Pos, |Real.log (f t (x, v)) - Real.log (f t (x', v))| ≤ C₁ * ‖x - x'‖ := by
  by_cases h : 0 < pad ∧ 0 < Cf
  · exact ll_main T pad Cf cf h.1 h.2
  · exact ⟨1, one_pos, fun f hf => (h ⟨hf.pad_pos, hf.C_pos⟩).elim⟩

end ChaosF.Proofs
