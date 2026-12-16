module

public import CoulombCutoff.Short.S4Average.Caps

/-!
# Lipschitz bounds in the first velocity, in explicit form (`eq:rows` support)

Support file of `Rows.lean` (`eq:rows`, A.S4.5).  `caps_g_lip` of `Caps.lean` gives the local
Lipschitz bound of the uncentred shell primitive in the first velocity, but with an existentially
quantified visit time `V`.  Here `V` is the explicit `visitTime`, the Lebesgue measure of
`{s ∈ (0, l] : |R_s| ≤ 3 r_k}`, and the shell kernel's Lipschitz constant is the fixed `lipConst χ`,
so that the bound can be integrated in the second variable (`shell_L1_g`).  Also the extracted
local Lipschitz bound of the centring cost.
Differs from the paper: this level of detail (kink of `K_ε` handled by Lipschitz bounds) is not in
the paper.

Main declarations: `visitTime`, `lipConst`, `caps_g_lip_explicit`, `caps_centre_grad_lip`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Lipschitz constant `L_Q` of the shell kernels (`shellKernel_lipschitz`), chosen once per
profile. -/
noncomputable def lipConst (χ : ℝ → ℝ) : ℝ := by
  classical
  exact if h : IsCutoffProfile χ then Classical.choose (shellKernel_lipschitz h) else 0

/-- Specification of `lipConst`. -/
theorem lipConst_spec {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) :
    0 ≤ lipConst χ ∧ ∀ c : AvgCtx, c.χ = χ → ∀ ω ∈ ({1, -1} : Set ℝ), c.ω = ω →
      ∀ N : ℕ, 1 ≤ N → ∀ k : ℕ, k ≤ shellCount N → ∀ x y : Pos,
        ‖c.shellKernel N k x - c.shellKernel N k y‖ ≤
          lipConst χ / shellScale N k ^ 3 * ‖x - y‖ := by
  unfold lipConst
  simp only [hχ, ↓reduceDIte]
  exact Classical.choose_spec (shellKernel_lipschitz hχ)

/-- The visit time of shell `k`: the measure of `{s ∈ (0, l] : |R_s| ≤ 3 r_k}`. -/
noncomputable def visitTime (c : AvgCtx) (N k : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  (volume ({s : ℝ | ‖c.relPos t s z z'‖ ≤ 3 * shellScale N k} ∩ Set.Ioc 0 l)).toReal

/-- `caps_g_lip` with the explicit visit time and kernel constant (the proof is that of
`caps_g_lip`, with `W := 2 |Ψ|`). -/
theorem caps_g_lip_explicit :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx,
    c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase,
      ∀ᶠ v in nhds z.2,
          ‖c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
              c.primPUncQ (c.shellKernel N k) N l t (z.1, z.2) z'‖ ≤
            (N : ℝ)⁻¹ * ((8 * |Ψ| / shellScale N k ^ 2 +
              2 * lipConst χ * l * (2 * |Ψ|) / shellScale N k ^ 3) * visitTime c N k l t z z') *
              ‖v - z.2‖ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨hLQ0, hLQ⟩ := lipConst_spec hχ
  set LQ := lipConst χ with hLQdef
  obtain ⟨N₄, hN₄⟩ := tauScale_eventually_le (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨max N₄ 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z'
  unfold visitTime
  have hΛ0 : 0 ≤ |Ψ| := abs_nonneg _
  have hN4 : N₄ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hc0 := hc
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hlτ : l ≤ tauScale N := by
    rcases hl with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hl1 : l ≤ 1 := hlτ.trans (tauScale_le_one hN1)
  have hLl : |C| * l ^ 2 ≤ 1 / 4 := by
    have h1 : l ≤ 1 / (4 * (|C| + 1)) := hlτ.trans (hN₄ N hN4)
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 ≤ |C| := abs_nonneg _
    have : l ^ 2 ≤ l := by nlinarith
    nlinarith
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN1 k
  set u := ‖z.2 - z'.2‖ with hu
  have hu0 : 0 ≤ u := norm_nonneg _
  have hQb : ∀ x, ‖c.shellKernel N k x‖ ≤ 4 / r ^ 2 := shellKernel_norm_le hχ hc1 hω hc2 hN1 k
  have hQl : ∀ x y, ‖c.shellKernel N k x - c.shellKernel N k y‖ ≤ LQ / r ^ 3 * ‖x - y‖ :=
    hLQ c hc1 ω hω hc2 N hN1 k hk
  have hQc : Continuous (c.shellKernel N k) :=
    (LipschitzWith.of_dist_le' (K := LQ / r ^ 3) (fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hQl x y)).continuous
  have hRcont : Continuous fun s => c.relPos t s z z' :=
    (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z)).sub
      (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))
  set S : Set ℝ := {s | ‖c.relPos t s z z'‖ ≤ 3 * r} with hS
  have hSm : MeasurableSet S := (isClosed_le hRcont.norm continuous_const).measurableSet
  set V := (volume (S ∩ Set.Ioc 0 l)).toReal with hV
  set V := (volume (S ∩ Set.Ioc 0 l)).toReal with hV
  set W : ℝ := 2 * |Ψ| with hW
  have hW0 : 0 ≤ W := by positivity
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  -- `ψ` on visits
  have hψW : ∀ s ∈ Set.Icc (0 : ℝ) l, s ∈ S →
      ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ W := by
    intro s hs _
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have a1 := adm.psi.bound _ hmem (c.pathAt t s z)
    have a2 := adm.psi.bound _ hmem (c.pathAt t s z')
    have := norm_sub_le (c.ψ (t + s) (c.pathAt t s z)) (c.ψ (t + s) (c.pathAt t s z'))
    have : Ψ ≤ |Ψ| := le_abs_self _
    rw [hW]; linarith
  -- the local Lipschitz bound
  have hball : Metric.ball z.2 (r / 2) ∈ nhds z.2 := Metric.ball_mem_nhds _ (by positivity)
  refine Filter.eventually_of_mem hball (fun v hv => ?_)
  have hvd : ‖v - z.2‖ ≤ r / 2 := by rw [Metric.mem_ball, dist_eq_norm] at hv; exact hv.le
  have hd0 : 0 ≤ ‖v - z.2‖ := norm_nonneg _
  rw [Prod.mk.eta]
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Phase → ℝ, ∀ s w, G s w =
      hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s w) (c.pathAt t s z') := ⟨_, fun _ _ => rfl⟩
  have hpd : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ ≤ 2 * l * ‖v - z.2‖ ∧
      ‖(c.pathAt t s (z.1, v)).2 - (c.pathAt t s z).2‖ ≤ 2 * ‖v - z.2‖ := by
    intro s hs
    have := AvgCtx.pathAt_sub_le_of_vel adm ht hl0.le hl1 hLl z.1 v z.2 hs
    rwa [Prod.mk.eta] at this
  set M := 8 * |Ψ| / r ^ 2 + 2 * LQ * l * W / r ^ 3 with hM
  have hM0 : 0 ≤ M := add_nonneg (by positivity)
    (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hLQ0) hl0.le) hW0) (by positivity))
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖(1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z‖ ≤ S.indicator (fun _ => M * ‖v - z.2‖) s := by
    intro s hs
    obtain ⟨hp1, hp2⟩ := hpd s hs
    have h2l : 2 * l * ‖v - z.2‖ ≤ r := by nlinarith
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
      constructor <;> linarith
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hG, hG]
    by_cases hsS : s ∈ S
    · rw [Set.indicator_of_mem hsS]
      have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
        ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      have t1 : ‖c.ψ (t + s) (c.pathAt t s (z.1, v)) - c.ψ (t + s) (c.pathAt t s z)‖ ≤
          |Ψ| * (2 * ‖v - z.2‖) := by
        refine (psi_lipschitz adm.psi hmem _ _).trans (mul_le_mul_of_nonneg_left ?_ hΛ0)
        rw [Prod.norm_def]
        refine max_le ?_ hp2
        have : 2 * l * ‖v - z.2‖ ≤ 2 * ‖v - z.2‖ := by nlinarith
        exact hp1.trans this
      have t2 := hψW s hs hsS
      have t3 := hQb ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
      have t4 := hQl ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
        ((c.pathAt t s z).1 - (c.pathAt t s z').1)
      have hRR : (c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1 -
          ((c.pathAt t s z).1 - (c.pathAt t s z').1) =
          (c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1 := by abel
      rw [hRR] at t4
      have t5 : LQ / r ^ 3 * ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ ≤
          LQ / r ^ 3 * (2 * l * ‖v - z.2‖) :=
        mul_le_mul_of_nonneg_left hp1 (div_nonneg hLQ0 (by positivity))
      have hbound : |hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s (z.1, v)) (c.pathAt t s z') -
          hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s z) (c.pathAt t s z')| ≤
          M * ‖v - z.2‖ := by
        rw [hQ_sub_first]
        refine (abs_add_le _ _).trans ?_
        have e1 := abs_real_inner_le_norm
          (c.ψ (t + s) (c.pathAt t s (z.1, v)) - c.ψ (t + s) (c.pathAt t s z))
          (c.shellKernel N k ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1))
        have e2 := abs_real_inner_le_norm
          (c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z'))
          (c.shellKernel N k ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1) -
            c.shellKernel N k ((c.pathAt t s z).1 - (c.pathAt t s z').1))
        have f1 := mul_le_mul t1 t3 (norm_nonneg _) (by positivity)
        have f2 := mul_le_mul t2 (t4.trans t5) (norm_nonneg _) hW0
        have : |Ψ| * (2 * ‖v - z.2‖) * (4 / r ^ 2) + W * (LQ / r ^ 3 * (2 * l * ‖v - z.2‖)) =
            M * ‖v - z.2‖ := by rw [hM]; ring
        linarith
      calc |1 - s / l| * |_| ≤ 1 * (M * ‖v - z.2‖) :=
            mul_le_mul hcoef hbound (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [Set.indicator_of_notMem hsS]
      have hfar : 3 * r < ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖ := not_le.1 hsS
      have hfar' : 2 * r < ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1‖ := by
        have h1 := norm_sub_norm_le ((c.pathAt t s z).1 - (c.pathAt t s z').1)
          ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)
        have e : ‖(c.pathAt t s z).1 - (c.pathAt t s z').1 -
            ((c.pathAt t s (z.1, v)).1 - (c.pathAt t s z').1)‖ =
            ‖(c.pathAt t s (z.1, v)).1 - (c.pathAt t s z).1‖ := by
          rw [← norm_neg]; congr 1; abel
        linarith
      have q1 := (shellKernel_le hχ hc1 hω hc2 hN1 k _).2 hfar'
      have q2 := (shellKernel_le hχ hc1 hω hc2 hN1 k _).2
        (by linarith : 2 * r < ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖)
      simp only [hQ, q1, q2, inner_zero_right, sub_self, abs_zero, mul_zero, le_refl]
  have hint1 : IntervalIntegrable (fun s => (1 - s / l) * G s (z.1, v)) volume 0 l := by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc _ z'
  have hint2 : IntervalIntegrable (fun s => (1 - s / l) * G s z) volume 0 l := by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc _ z'
  have hmain := norm_intervalIntegral_le_indicator hl0 S hSm _ hpt
  have e : c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
      c.primPUncQ (c.shellKernel N k) N l t z z' =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, ((1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z) := by
    rw [intervalIntegral.integral_sub hint1 hint2]
    simp only [AvgCtx.primPUncQ, hG]
    ring
  rw [e, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, ((1 - s / l) * G s (z.1, v) - (1 - s / l) * G s z)‖ ≤
        (N : ℝ)⁻¹ * (M * ‖v - z.2‖ * V) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ = _ := by ring

/-- The Lipschitz constant `C_g` of `Π₂h` of a shell (`projSecond_shell_lip`), chosen once per
`(c', C)`. -/
noncomputable def centreLip (c' C : ℝ) : ℝ := by
  classical
  exact if h : 0 < c' then Classical.choose (projSecond_shell_lip (C := C) h) else 0

/-- Specification of `centreLip`. -/
theorem centreLip_spec {c' C : ℝ} (hc' : 0 < c') :
    0 ≤ centreLip c' C ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ) (σ : ℝ), VPBounds ω f σ c' C →
      ∀ (ψ : Phase → Pos) (Λ : ℝ), ContDiff ℝ 1 ψ → (∀ z, ‖ψ z‖ ≤ Λ) →
      (∀ z, ‖fderiv ℝ ψ z‖ ≤ Λ) →
      ∀ (Q : Pos → Pos) (r : ℝ), 0 < r → Continuous Q → (∀ x, ‖Q x‖ ≤ 4 / r ^ 2) →
      (∀ x, 2 * r < ‖x‖ → Q x = 0) → ∀ a a' : Phase,
        |projSecond (vlasovMeasure f σ) (hQ ψ Q) a - projSecond (vlasovMeasure f σ) (hQ ψ Q) a'| ≤
          centreLip c' C * |Λ| * r * ‖a - a'‖ := by
  unfold centreLip
  simp only [hc', ↓reduceDIte]
  exact Classical.choose_spec (projSecond_shell_lip (C := C) hc')

/-- The centring cost constant of the gradient, `C₄ = 2 C_g |Ψ|`. -/
noncomputable def centreConst (c' C Ψ : ℝ) : ℝ := 2 * centreLip c' C * |Ψ|

/-- `caps_centre_grad` as a local Lipschitz bound (for every `v`, not through the gradient):
`‖(P - P_unc)(z.1, v) - (P - P_unc)(z)‖ ≤ C₄ l r_k N⁻¹ ‖v - z.2‖`.  The proof is that of
`caps_centre_grad`, before the application of `norm_gradient_le_of_lip`. -/
theorem caps_centre_grad_lip :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ (z z' : Phase) (v : Pos),
      ‖(c.primPQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z') -
        (c.primPQ (c.shellKernel N k) N l t z z' -
          c.primPUncQ (c.shellKernel N k) N l t z z')‖ ≤
        centreConst c' C Ψ * l * shellScale N k / N * ‖v - z.2‖ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨hCg0, hCg⟩ := centreLip_spec (C := C) hc'
  set Cg := centreLip c' C with hCgdef
  obtain ⟨N₄, hN₄⟩ := tauScale_eventually_le (1 / (4 * (|C| + 1))) (by positivity)
  refine ⟨max N₄ 1, ?_⟩
  intro N hN c hc t ht l hl k hk z z' v
  unfold centreConst
  have hN4 : N₄ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hlτ : l ≤ tauScale N := by
    rcases hl with rfl | rfl
    · exact mScale_le_tauScale hN1
    · exact le_rfl
  have hl1 : l ≤ 1 := hlτ.trans (tauScale_le_one hN1)
  have hLl : |C| * l ^ 2 ≤ 1 / 4 := by
    have h1 : l ≤ 1 / (4 * (|C| + 1)) := hlτ.trans (hN₄ N hN4)
    rw [le_div_iff₀ (by positivity)] at h1
    have : 0 ≤ |C| := abs_nonneg _
    have : l ^ 2 ≤ l := by nlinarith
    nlinarith
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN1 k
  have hQb := shellKernel_norm_le hχ hc1 hω hc2 hN1 k
  have hQc := shellKernel_continuous hχ hc1 hω hc2 hN1 hk
  have hQ0 : ∀ x, 2 * r < ‖x‖ → c.shellKernel N k x = 0 := fun x hx =>
    (shellKernel_le hχ hc1 hω hc2 hN1 k x).2 hx
  have hK0 : 0 ≤ Cg * |Ψ| * r := mul_nonneg (mul_nonneg hCg0 (abs_nonneg _)) hr0.le
  obtain ⟨Uf, hUf⟩ : ∃ Uf : ℝ → Phase → ℝ, ∀ s w, Uf s w =
      c.Ukernel (c.shellKernel N k) (t + s) (c.pathAt t s w) (c.pathAt t s z') :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Phase → ℝ, ∀ s w, G s w =
      hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s w) (c.pathAt t s z') :=
    ⟨_, fun _ _ => rfl⟩
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have iU : ∀ w, IntervalIntegrable (fun s => (1 - s / l) * Uf s w) volume 0 l := fun w => by
    simp only [hUf]
    exact (AvgCtx.intervalIntegrable_Ukernel_path adm ht hl0.le hl1 hQc ⟨_, hQb⟩ w
      z').continuousOn_mul hw
  have iG : ∀ w, IntervalIntegrable (fun s => (1 - s / l) * G s w) volume 0 l := fun w => by
    simp only [hG]; exact AvgCtx.intervalIntegrable_hQ_path adm ht hl0.le hl1 hQc w z'
  have e : (c.primPQ (c.shellKernel N k) N l t (z.1, v) z' -
        c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z') -
      (c.primPQ (c.shellKernel N k) N l t z z' - c.primPUncQ (c.shellKernel N k) N l t z z') =
      (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, (((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * G s (z.1, v)) -
        ((1 - s / l) * Uf s z - (1 - s / l) * G s z)) := by
    rw [intervalIntegral.integral_sub ((iU _).sub (iG _)) ((iU _).sub (iG _)),
      intervalIntegral.integral_sub (iU _) (iG _), intervalIntegral.integral_sub (iU _) (iG _)]
    simp only [AvgCtx.primPQ, AvgCtx.primPUncQ, hUf, hG]
    ring
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) l,
      ‖((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * G s (z.1, v)) -
        ((1 - s / l) * Uf s z - (1 - s / l) * G s z)‖ ≤ Cg * |Ψ| * r * (2 * ‖v - z.2‖) := by
    intro s hs
    rw [Set.uIoc_of_le hl0.le] at hs
    have hs' : s ∈ Set.Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
      have : 0 ≤ s / l := div_nonneg hs.1.le hl0.le
      constructor <;> linarith
    have ealg : ((1 - s / l) * Uf s (z.1, v) - (1 - s / l) * G s (z.1, v)) -
        ((1 - s / l) * Uf s z - (1 - s / l) * G s z) =
        (1 - s / l) * -(projSecond (vlasovMeasure c.f (t + s))
          (hQ (c.ψ (t + s)) (c.shellKernel N k)) (c.pathAt t s (z.1, v)) -
          projSecond (vlasovMeasure c.f (t + s))
          (hQ (c.ψ (t + s)) (c.shellKernel N k)) (c.pathAt t s z)) := by
      simp only [hUf, hG, AvgCtx.Ukernel]
      rw [← UQ_sub_hQ_sub_first]
      ring
    rw [ealg, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
    have hlip := hCg c.ω c.f (t + s) (adm.bounds _ hmem) (c.ψ (t + s)) Ψ
      (adm.psi.contDiff _ hmem) (adm.psi.bound _ hmem) (adm.psi.bound_fderiv _ hmem)
      (c.shellKernel N k) r hr0 hQc hQb hQ0 (c.pathAt t s (z.1, v)) (c.pathAt t s z)
    have hpd := AvgCtx.pathAt_sub_le_of_vel adm ht hl0.le hl1 hLl z.1 v z.2 hs'
    rw [Prod.mk.eta] at hpd
    have hzz : ‖c.pathAt t s (z.1, v) - c.pathAt t s z‖ ≤ 2 * ‖v - z.2‖ := by
      rw [Prod.norm_def]
      refine max_le (hpd.1.trans ?_) hpd.2
      nlinarith [norm_nonneg (v - z.2)]
    calc |1 - s / l| * |_| ≤ 1 * (Cg * |Ψ| * r * (2 * ‖v - z.2‖)) :=
          mul_le_mul hcoef (hlip.trans (mul_le_mul_of_nonneg_left hzz hK0)) (abs_nonneg _)
            zero_le_one
      _ = _ := one_mul _
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_pos hl0] at hb
  rw [e, norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hNpos)]
  calc (N : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..l, (((1 - s / l) * Uf s (z.1, v) -
        (1 - s / l) * G s (z.1, v)) - ((1 - s / l) * Uf s z - (1 - s / l) * G s z))‖ ≤
        (N : ℝ)⁻¹ * (Cg * |Ψ| * r * (2 * ‖v - z.2‖) * l) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 2 * Cg * |Ψ| * l * r / N * ‖v - z.2‖ := by field_simp


/-- Finite-sum linearity of `Q ↦ U^Q` (from `UQ_add`, sorry in `Defs`). -/
theorem UQ_finset_sum (μ : Measure Phase) [IsProbabilityMeasure μ] (ψ : Phase → Pos)
    (Q : ℕ → Pos → Pos) (S : Finset ℕ) (hψ : Measurable ψ) (hψb : ∃ B, ∀ z, ‖ψ z‖ ≤ B)
    (hm : ∀ k ∈ S, Measurable (Q k)) (hb : ∀ k ∈ S, ∃ B, ∀ x, ‖Q k x‖ ≤ B) (z z' : Phase) :
    UQ μ ψ (fun x => ∑ k ∈ S, Q k x) z z' = ∑ k ∈ S, UQ μ ψ (Q k) z z' := by
  induction S using Finset.induction_on with
  | empty => simp [UQ, hQ, projFirst, projSecond]
  | insert a S ha ih =>
    have hm' : ∀ k ∈ S, Measurable (Q k) := fun k hk => hm k (Finset.mem_insert_of_mem hk)
    have hb' : ∀ k ∈ S, ∃ B, ∀ x, ‖Q k x‖ ≤ B := fun k hk => hb k (Finset.mem_insert_of_mem hk)
    have ih' := ih hm' hb'
    choose! B hB using hb'
    have := UQ_add μ ψ (Q a) (fun x => ∑ k ∈ S, Q k x) hψ hψb
      (hm a (Finset.mem_insert_self _ _))
      (hb a (Finset.mem_insert_self _ _))
      (Finset.measurable_sum _ fun k hk => hm' k hk)
      ⟨∑ k ∈ S, B k, fun x => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k hk => hB k hk x)⟩ z z'
    simp only [Finset.sum_insert ha]
    rw [this, ih']

/-- Linearity of the primitives in the kernel: `P^l = ∑_k P^l_{S_k}`, `B^l = ∑_k B^l_{S_k}`
(`shellKernel_sum`, `UQ_finset_sum`). -/
theorem AvgCtx.primPB_eq_sum {c : AvgCtx} {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ} (hχ : IsCutoffProfile χ)
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (z z' : Phase) :
    c.primP N l t z z' =
        ∑ k ∈ Finset.range (shellCount N + 1), c.primPQ (c.shellKernel N k) N l t z z' ∧
      c.primB N l t z z' =
        ∑ k ∈ Finset.range (shellCount N + 1), c.primBQ (c.shellKernel N k) N l t z z' := by
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hχc : IsCutoffProfile c.χ := hc1 ▸ hχ
  have hQc : ∀ k ∈ Finset.range (shellCount N + 1), Continuous (c.shellKernel N k) := fun k hk =>
    shellKernel_continuous hχ hc1 hω hc2 hN (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hQb : ∀ k, ∀ x, ‖c.shellKernel N k x‖ ≤ 4 / shellScale N k ^ 2 :=
    fun k => shellKernel_norm_le hχ hc1 hω hc2 hN k
  have hU : ∀ s ∈ Set.Icc (0 : ℝ) l, c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z)
      (c.pathAt t s z') = ∑ k ∈ Finset.range (shellCount N + 1),
        c.Ukernel (c.shellKernel N k) (t + s) (c.pathAt t s z) (c.pathAt t s z') := by
    intro s hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have := vlasovMeasure_isProbability (adm.bounds _ hmem)
    have hK : c.Ktau N = fun x => ∑ k ∈ Finset.range (shellCount N + 1), c.shellKernel N k x :=
      funext fun x => (shellKernel_sum hχc hN x).symm
    unfold AvgCtx.Ukernel
    rw [hK]
    exact UQ_finset_sum _ _ _ _ (adm.psi.contDiff _ hmem).continuous.measurable
      ⟨Ψ, adm.psi.bound _ hmem⟩ (fun k hk => (hQc k hk).measurable)
      (fun k hk => ⟨_, hQb k⟩) _ _
  have hw : ContinuousOn (fun s : ℝ => 1 - s / l) (Set.uIcc 0 l) := by fun_prop
  have iU : ∀ k ∈ Finset.range (shellCount N + 1), IntervalIntegrable
      (fun s => c.Ukernel (c.shellKernel N k) (t + s) (c.pathAt t s z) (c.pathAt t s z'))
      volume 0 l := fun k hk =>
    AvgCtx.intervalIntegrable_Ukernel_path adm ht hl0.le hl1 (hQc k hk) ⟨_, hQb k⟩ z z'
  have eU : ∫ s in (0 : ℝ)..l, c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z) (c.pathAt t s z') =
      ∑ k ∈ Finset.range (shellCount N + 1), ∫ s in (0 : ℝ)..l,
        c.Ukernel (c.shellKernel N k) (t + s) (c.pathAt t s z) (c.pathAt t s z') := by
    rw [← intervalIntegral.integral_finsetSum iU]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl0.le] at hs
    exact hU s hs
  have eP : ∫ s in (0 : ℝ)..l, (1 - s / l) *
        c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z) (c.pathAt t s z') =
      ∑ k ∈ Finset.range (shellCount N + 1), ∫ s in (0 : ℝ)..l, (1 - s / l) *
        c.Ukernel (c.shellKernel N k) (t + s) (c.pathAt t s z) (c.pathAt t s z') := by
    rw [← intervalIntegral.integral_finsetSum (fun k hk => (iU k hk).continuousOn_mul hw)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hl0.le] at hs
    simp only [hU s hs, Finset.mul_sum]
  constructor
  · simp only [AvgCtx.primP, AvgCtx.primPQ, eP, Finset.mul_sum]
  · simp only [AvgCtx.primB, AvgCtx.primBQ, eU, Finset.mul_sum]

/-- Majorant of `|P_unc| + l |B_unc|` of shell `k` (`eq:rows`): the minimum of the visit-time
bound `N⁻¹ (16 |Ψ| / r_k²) V` (`V` the visit time; integrable in `z'`, `L¹` norm `≲ l r_k / N`) and
the pointwise cap `|Cs| / (N r_k ⟨u⟩)` of `caps_P` (sup bound `≲ 1 / (N r_k)`). -/
noncomputable def rowAMaj (c : AvgCtx) (Ψ Cs : ℝ) (N k : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  min ((N : ℝ)⁻¹ * (16 * |Ψ| / shellScale N k ^ 2) * visitTime c N k l t z z')
    (|Cs| / (N * shellScale N k * angleBr (z.2 - z'.2)))

/-- Lipschitz constant of the uncentred shell primitive in `v` (`caps_g_lip_explicit`):
`N⁻¹ (8|Ψ|/r² + 2 L_Q l (2|Ψ|)/r³) V`. -/
noncomputable def rowG (c : AvgCtx) (Ψ : ℝ) (N k : ℕ) (l t : ℝ) (z z' : Phase) : ℝ :=
  (N : ℝ)⁻¹ * ((8 * |Ψ| / shellScale N k ^ 2 +
    2 * lipConst c.χ * l * (2 * |Ψ|) / shellScale N k ^ 3) * visitTime c N k l t z z')

/-- `visitTime ≥ 0`. -/
theorem visitTime_nonneg (c : AvgCtx) (N k : ℕ) (l t : ℝ) (z z' : Phase) :
    0 ≤ visitTime c N k l t z z' := ENNReal.toReal_nonneg

/-- `lipConst ≥ 0`. -/
theorem lipConst_nonneg (χ : ℝ → ℝ) : 0 ≤ lipConst χ := by
  by_cases h : IsCutoffProfile χ
  · exact (lipConst_spec h).1
  · unfold lipConst; simp [h]

/-- `rowG ≥ 0`. -/
theorem rowG_nonneg (c : AvgCtx) (Ψ : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (l : ℝ) (hl : 0 ≤ l)
    (t : ℝ) (z z' : Phase) : 0 ≤ rowG c Ψ N k l t z z' := by
  have := lipConst_nonneg c.χ
  have := visitTime_nonneg c N k l t z z'
  have := shellScale_pos hN k
  unfold rowG
  positivity

/-- `rowAMaj ≥ 0`. -/
theorem rowAMaj_nonneg (c : AvgCtx) (Ψ Cs : ℝ) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (l t : ℝ)
    (z z' : Phase) : 0 ≤ rowAMaj c Ψ Cs N k l t z z' := by
  have := visitTime_nonneg c N k l t z z'
  have := shellScale_pos hN k
  have := one_le_angleBr (z.2 - z'.2)
  unfold rowAMaj
  exact le_min (by positivity) (by positivity)

/-- The uncentred primitives of a shell are dominated by `rowAMaj`. -/
theorem unc_le_rowAMaj {c : AvgCtx} {χ : ℝ → ℝ} {ω T c' C Ψ : ℝ} (hχ : IsCutoffProfile χ)
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {k : ℕ}
    (hk : k ≤ shellCount N) {Cs : ℝ} (z z' : Phase)
    (hcap : |c.primPUncQ (c.shellKernel N k) N l t z z'| +
        l * |c.primBUncQ (c.shellKernel N k) N l t z z'| ≤
        Cs / (N * shellScale N k * angleBr (z.2 - z'.2))) :
    |c.primPUncQ (c.shellKernel N k) N l t z z'| +
        l * |c.primBUncQ (c.shellKernel N k) N l t z z'| ≤ rowAMaj c Ψ Cs N k l t z z' := by
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set r := shellScale N k with hr
  have hr0 : 0 < r := shellScale_pos hN k
  have hQb : ∀ x, ‖c.shellKernel N k x‖ ≤ 4 / r ^ 2 := shellKernel_norm_le hχ hc1 hω hc2 hN k
  have hQ0 : ∀ x, 2 * r < ‖x‖ → c.shellKernel N k x = 0 := fun x hx =>
    (shellKernel_le hχ hc1 hω hc2 hN k x).2 hx
  have hQc := shellKernel_continuous hχ hc1 hω hc2 hN hk
  have hRcont : Continuous fun s => c.relPos t s z z' :=
    (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z)).sub
      (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))
  set S : Set ℝ := {s | ‖c.relPos t s z z'‖ ≤ 3 * r} with hS
  have hSm : MeasurableSet S := (isClosed_le hRcont.norm continuous_const).measurableSet
  set M : ℝ := 8 * |Ψ| / r ^ 2 with hM
  have hM0 : 0 ≤ M := by positivity
  set F : ℝ → ℝ := fun s =>
    hQ (c.ψ (t + s)) (c.shellKernel N k) (c.pathAt t s z) (c.pathAt t s z') with hF
  have hFb : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖F s‖ ≤ S.indicator (fun _ => M) s := by
    intro s hs
    by_cases hsS : s ∈ S
    · rw [Set.indicator_of_mem hsS]
      have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
        ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
      have a1 := adm.psi.bound _ hmem (c.pathAt t s z)
      have a2 := adm.psi.bound _ hmem (c.pathAt t s z')
      have h1 : ‖c.ψ (t + s) (c.pathAt t s z) - c.ψ (t + s) (c.pathAt t s z')‖ ≤ 2 * |Ψ| := by
        have := norm_sub_le (c.ψ (t + s) (c.pathAt t s z)) (c.ψ (t + s) (c.pathAt t s z'))
        have : Ψ ≤ |Ψ| := le_abs_self _
        linarith
      have h2 := hQb ((c.pathAt t s z).1 - (c.pathAt t s z').1)
      rw [Real.norm_eq_abs, hF]
      refine (abs_real_inner_le_norm _ _).trans ?_
      calc _ ≤ 2 * |Ψ| * (4 / r ^ 2) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = M := by rw [hM]; ring
    · rw [Set.indicator_of_notMem hsS]
      have hfar : 3 * r < ‖(c.pathAt t s z).1 - (c.pathAt t s z').1‖ := not_le.1 hsS
      have := hQ0 _ (by linarith)
      simp [hF, hQ, this]
  have hcoef : ∀ s ∈ Set.Icc (0 : ℝ) l, |1 - s / l| ≤ 1 := by
    intro s hs
    rw [abs_le]
    have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
    have : 0 ≤ s / l := div_nonneg hs.1 hl0.le
    constructor <;> linarith
  have bP := norm_intervalIntegral_le_indicator hl0 S hSm (fun s => (1 - s / l) * F s) (by
    intro s hs
    rw [norm_mul, Real.norm_eq_abs]
    calc |1 - s / l| * ‖F s‖ ≤ 1 * S.indicator (fun _ => M) s :=
          mul_le_mul (hcoef s hs) (hFb s hs) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _)
  have bB := norm_intervalIntegral_le_indicator hl0 S hSm F hFb
  have eV : visitTime c N k l t z z' = (volume (S ∩ Set.Ioc 0 l)).toReal := rfl
  refine le_min ?_ (hcap.trans (div_le_div_of_nonneg_right (le_abs_self _) (by
    have := one_le_angleBr (z.2 - z'.2)
    positivity)))
  unfold AvgCtx.primPUncQ AvgCtx.primBUncQ
  rw [eV, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hNpos), abs_of_pos (inv_pos.2 (mul_pos hNpos hl0))]
  simp only [Real.norm_eq_abs] at bP bB
  have e2 : l * (((N : ℝ) * l)⁻¹ * |∫ s in (0 : ℝ)..l, F s|) =
      (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, F s| := by field_simp
  rw [e2, ← mul_add]
  have e3 : (N : ℝ)⁻¹ * (16 * |Ψ| / r ^ 2) * (volume (S ∩ Set.Ioc 0 l)).toReal =
      (N : ℝ)⁻¹ * (M * (volume (S ∩ Set.Ioc 0 l)).toReal + M * (volume (S ∩ Set.Ioc 0 l)).toReal) := by
    rw [hM]; ring
  rw [e3]
  exact mul_le_mul_of_nonneg_left (add_le_add bP bB) (by positivity)

end CoulombCutoff
