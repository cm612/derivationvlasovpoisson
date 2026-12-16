module

public import CoulombCutoff.Short.S4Average.Defs
public import CoulombCutoff.Short.S4Average.Caps
public import CoulombCutoff.Short.S4Average.Rows

/-!
# The kernel `Γ`

Realises the definition and bounds at rev4 L603-610 (node A.S4.11; R4.4.11): with `g := g^τ`,
`Γ(y,y') := N ∫ |g(y,z)| |g(y',z)| dμ(z)`; by `eq:caps` and `eq:rows`,
`‖Γ‖_∞ ≲ τ³ M` and `N ‖Γ‖_{row,1} ≲ τ⁴`.
Lean form: `AvgCtx.Gamma`; the bounds are `≤ C (log N)^κ τ³ M` and `≤ C (log N)^κ τ⁴`
(row in the first variable; `Γ` is symmetric by definition).
Differs from the paper: none.

Main declarations: `AvgCtx.Gamma`, `Gamma_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `Γ(y,y') = N ∫ |g^τ(y,z)| |g^τ(y',z)| dμ_t(z)` (A.S4.11). -/
noncomputable def AvgCtx.Gamma (c : AvgCtx) (N : ℕ) (t : ℝ) (y y' : Phase) : ℝ :=
  N * ∫ z, ‖c.gP N (tauScale N) t y z‖ * ‖c.gP N (tauScale N) t y' z‖ ∂(vlasovMeasure c.f t)

/-- `1 ≤ log N` for `N ≥ 3`. -/
theorem Gamma_one_le_log {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- Continuity of `(a, b) ↦ U^Q(a, b)` for a probability measure, a bounded continuous `ψ` and a
bounded continuous `Q`. -/
theorem UQ_continuous (μ : Measure Phase) [IsProbabilityMeasure μ] {ψ : Phase → Pos}
    {Q : Pos → Pos} {Λ B : ℝ} (hψc : Continuous ψ) (hψb : ∀ z, ‖ψ z‖ ≤ Λ) (hQc : Continuous Q)
    (hQb : ∀ x, ‖Q x‖ ≤ B) : Continuous (fun p : Phase × Phase => UQ μ ψ Q p.1 p.2) := by
  have hh : Continuous (fun p : Phase × Phase => hQ ψ Q p.1 p.2) := by
    unfold hQ
    exact ((hψc.comp continuous_fst).sub (hψc.comp continuous_snd)).inner
      (hQc.comp ((continuous_fst.fst).sub (continuous_snd.fst)))
  have hmeas : ∀ (u : Phase), Measurable (fun w => hQ ψ Q w u) := fun u =>
    (hh.comp (continuous_id.prodMk continuous_const)).measurable
  have hmeas' : ∀ (u : Phase), Measurable (fun w => hQ ψ Q u w) := fun u =>
    (hh.comp (continuous_const.prodMk continuous_id)).measurable
  have h1 : Continuous (fun b : Phase => projFirst μ (hQ ψ Q) b) := by
    unfold projFirst
    refine continuous_of_dominated (bound := fun _ => (Λ + Λ) * B) (fun b => (hmeas b).aestronglyMeasurable)
      (fun b => Filter.Eventually.of_forall fun w => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun w => ?_)
    · simpa [Real.norm_eq_abs] using abs_hQ_le ψ Q hψb hQb w b
    · exact hh.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous (fun a : Phase => projSecond μ (hQ ψ Q) a) := by
    unfold projSecond
    refine continuous_of_dominated (bound := fun _ => (Λ + Λ) * B) (fun a => (hmeas' a).aestronglyMeasurable)
      (fun a => Filter.Eventually.of_forall fun w => ?_) (integrable_const _)
      (Filter.Eventually.of_forall fun w => ?_)
    · simpa [Real.norm_eq_abs] using abs_hQ_le ψ Q hψb hQb a w
    · exact hh.comp (continuous_id.prodMk continuous_const)
  unfold UQ
  exact ((hh.sub (h1.comp continuous_snd)).sub (h2.comp continuous_fst)).add continuous_const

/-- Joint continuity in `(z, z')` of a weighted time integral of `U^Q_{t+s}(z_s, z'_s)`
(the common form of `primPQ`, `primBQ`), for bounded continuous `Q` and continuous weight. -/
theorem AvgCtx.continuous_weighted_Ukernel {c : AvgCtx} {T c' C Ψ ω : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hcω : c.ω = ω) (adm : c.Admissible T c' C Ψ) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {Q : Pos → Pos}
    (hQc : Continuous Q) {B : ℝ} (hQb : ∀ x, ‖Q x‖ ≤ B) (w : ℝ → ℝ) (hw : Continuous w) :
    Continuous (fun p : Phase × Phase => ∫ s in (0 : ℝ)..l,
      w s * c.Ukernel Q (t + s) (c.pathAt t s p.1) (c.pathAt t s p.2)) := by
  have hmem : ∀ s ∈ Set.Icc (0 : ℝ) l, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  refine intervalIntegral.continuous_of_dominated_interval
    (F := fun (p : Phase × Phase) (s : ℝ) =>
      w s * c.Ukernel Q (t + s) (c.pathAt t s p.1) (c.pathAt t s p.2))
    (μ := volume) (a := 0) (b := l) (bound := fun s => |w s| * (8 * Ψ * B))
    (fun p => ?_) (fun p => ?_) ?_ ?_
  · have hI := AvgCtx.intervalIntegrable_Ukernel_path adm ht hl0.le hl1 hQc ⟨B, hQb⟩ p.1 p.2
    rw [intervalIntegrable_iff] at hI
    rw [Set.uIoc_of_le hl0.le] at hI ⊢
    exact hw.aestronglyMeasurable.mul hI.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hl0.le] at hs
    have hm := hmem s ⟨hs.1.le, hs.2⟩
    have := vlasovMeasure_isProbability (adm.bounds _ hm)
    have h := UQ_abs_le (vlasovMeasure c.f (t + s)) (adm.psi.bound _ hm) hQb
      (c.pathAt t s p.1) (c.pathAt t s p.2)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by simpa [AvgCtx.Ukernel] using h) (abs_nonneg _)
  · exact (hw.abs.mul continuous_const).intervalIntegrable _ _
  · refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le hl0.le] at hs
    have hm := hmem s ⟨hs.1.le, hs.2⟩
    have := vlasovMeasure_isProbability (adm.bounds _ hm)
    have hU : Continuous (fun q : Phase × Phase => c.Ukernel Q (t + s) q.1 q.2) :=
      UQ_continuous (vlasovMeasure c.f (t + s)) (adm.psi.contDiff _ hm).continuous
        (adm.psi.bound _ hm) hQc hQb
    have hp : Continuous fun z : Phase => c.pathAt t s z :=
      (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp (continuous_const.prodMk continuous_id)
    have hq : Continuous fun x : Phase × Phase => (c.pathAt t s x.1, c.pathAt t s x.2) :=
      (hp.comp continuous_fst).prodMk (hp.comp continuous_snd)
    have h3 := hU.comp hq
    simp only [Function.comp_def] at h3
    show Continuous fun x : Phase × Phase =>
      w s * c.Ukernel Q (t + s) (c.pathAt t s x.1) (c.pathAt t s x.2)
    exact h3.const_mul (w s)

/-- Continuity and a uniform bound of `K^τ`, from `Ktau_bound_lipschitz`. -/
theorem Ktau_continuous_bdd {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (c.Ktau N) ∧ ∀ x, ‖c.Ktau N x‖ ≤ 1 / shortCutoff N ^ 2 := by
  obtain ⟨LK, hLK0, hLK⟩ := Ktau_bound_lipschitz hχ
  obtain ⟨hKb, hKl⟩ := hLK c hc.1 ω hω hc.2.1 N hN
  refine ⟨(LipschitzWith.of_dist_le' (K := LK / shortCutoff N ^ 3) (fun x y => by
      rw [dist_eq_norm, dist_eq_norm]; exact hKl x y)).continuous, hKb⟩

/-- `P^l` and `B^l` (kernel `K^τ`) are jointly continuous in `(z, z')`. -/
theorem primPB_continuous {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    Continuous (fun p : Phase × Phase => c.primP N l t p.1 p.2) ∧
      Continuous (fun p : Phase × Phase => c.primB N l t p.1 p.2) := by
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  constructor
  · have := AvgCtx.continuous_weighted_Ukernel hω hc.2.1 hc.2.2 ht hl0 hl1 hKc hKb
      (fun s => 1 - s / l) (by fun_prop)
    exact this.const_mul (N : ℝ)⁻¹
  · have := AvgCtx.continuous_weighted_Ukernel hω hc.2.1 hc.2.2 ht hl0 hl1 hKc hKb
      (fun _ => 1) continuous_const
    simp only [one_mul] at this
    exact this.const_mul ((N : ℝ) * l)⁻¹

/-- `(z, z') ↦ P^l(z, z')` is jointly continuous in `(x, v, z')`, in the form needed for
`measurable_fderiv_with_param`. -/
theorem gP_measurable_aux {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    Measurable (fun p : Phase × Phase => c.gP N l t p.1 p.2) := by
  have hP := (primPB_continuous hχ hω hc hN ht hl0 hl1).1
  let f : Pos × Phase → Pos → ℝ := fun a v => c.primP N l t (a.1, v) a.2
  have hf : Continuous f.uncurry := by
    have : Continuous fun q : (Pos × Phase) × Pos => ((q.1.1, q.2), q.1.2) :=
      ((continuous_fst.fst).prodMk continuous_snd).prodMk (continuous_fst.snd)
    have h4 := hP.comp this
    simp only [Function.comp_def] at h4
    exact h4
  have h1 := measurable_fderiv_with_param ℝ hf
  have h2 : Measurable fun p : (Pos × Phase) × Pos => gradient (f p.1) p.2 := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h1
  have h3 : Measurable fun p : Phase × Phase => ((p.1.1, p.2), p.1.2) :=
    ((measurable_fst.fst).prodMk measurable_snd).prodMk (measurable_fst.snd)
  have h5 := h2.comp h3
  unfold AvgCtx.gP gradV
  exact h5

/-- The local Lipschitz bound of the uncentred shell primitive in `v` with the sharp constant
`C₄ l / (N r_k²)` (the Lipschitz form of `caps_g`: `caps_g_lip` and `caps_g_arith`). -/
theorem caps_g_lip_sharp :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ l : ℝ, (l = mScale N ∨ l = tauScale N) →
    ∀ k : ℕ, k ≤ shellCount N → ∀ z z' : Phase, ∀ᶠ v in nhds z.2,
      ‖c.primPUncQ (c.shellKernel N k) N l t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N l t (z.1, z.2) z'‖ ≤
        C₄ * l / (N * shellScale N k ^ 2) * ‖v - z.2‖ := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨A, LQ, hA0, hLQ0, N₀, h⟩ := caps_g_lip χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨8 * |Ψ| + 20 * LQ * |Ψ| * (A + 2) ^ 2, ?_, max N₀ 1, ?_⟩
  · exact add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLQ0) (abs_nonneg _)) (sq_nonneg _))
  intro N hN c hc t ht l hl k hk z z'
  have hN0 : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨V, W, hV0, hV1, hV2, hW0, hW1, hW2, hev⟩ := h N hN0 c hc t ht l hl k hk z z'
  have hl0 : 0 < l := by
    rcases hl with rfl | rfl
    · exact mScale_pos hN1
    · exact tauScale_pos hN1
  have hl1 : l ≤ 1 := by
    rcases hl with rfl | rfl
    · exact (mScale_le_tauScale hN1).trans (tauScale_le_one hN1)
    · exact tauScale_le_one hN1
  have harith := caps_g_arith (abs_nonneg Ψ) hA0 hLQ0 (shellScale_pos hN1 k)
    (shellScale_le_four hN1 hk) (norm_nonneg (z.2 - z'.2)) hl0 hl1 hNpos hV0 hV1 hV2 hW0 hW1 hW2
  filter_upwards [hev] with v hv
  exact hv.trans (mul_le_mul_of_nonneg_right harith (norm_nonneg _))

/-- `∑_k r_k⁻² ≤ 2 ε⁻²`. -/
theorem shellScale_inv_sq_sum_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k ^ 2)⁻¹ ≤ 2 * (shortCutoff N ^ 2)⁻¹ := by
  have hε := shortCutoff_pos hN
  have e : ∑ k ∈ Finset.range (shellCount N + 1), (shellScale N k ^ 2)⁻¹ =
      (shortCutoff N ^ 2)⁻¹ * ∑ k ∈ Finset.range (shellCount N + 1), (1 / 4 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold shellScale
    rw [mul_pow, ← pow_mul, mul_inv, mul_comm]
    congr 1
    rw [show (2 : ℝ) ^ (k * 2) = 4 ^ k by rw [mul_comm, pow_mul]; norm_num]
    simp
  rw [e]
  have h2 : ∑ k ∈ Finset.range (shellCount N + 1), (1 / 4 : ℝ) ^ k ≤ 2 := by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_geometric_two_le (shellCount N + 1))
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  calc _ ≤ (shortCutoff N ^ 2)⁻¹ * 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-- **Sup bound of `g^τ`** (the `‖Γ‖_∞` half of `eq:caps`): `‖g^τ_{zz'}‖ ≤ C (log N)^κ τ M`.
Hint (Lipschitz route, never `gradient` of a sum): `P^τ = ∑_{k ≤ K} P^τ_k`
(`shellKernel_sum`, linearity of `Q ↦ U^Q` (`UQ_add` by induction on `k`), `primPQ`); for each
`k` and `v` near `z.2`, `‖P_k(v) - P_k(z.2)‖ ≤ (L^unc_k + L^cen_k) ‖v - z.2‖` where `L^unc_k` is the
`caps_g_lip` + `caps_g_arith` Lipschitz constant (`≤ C₄ τ/(N r_k²)`, as in the proof of `caps_g`) and
`L^cen_k = C₄ τ r_k/N` is the Lipschitz form of `caps_centre_grad` (its proof gives the `∀ᶠ`
Lipschitz bound before applying `norm_gradient_le_of_lip`); intersect the finitely many
`∀ᶠ` (`Filter.eventually_all_finset`), sum, and conclude by `norm_gradient_le_of_lip`.
`∑_k r_k^{-2} ≤ (4/3) ε⁻²`, `r_k ≤ 4τ`, `K + 1 ≲ log N`, `τ ε² ≤ 1`, `ε⁻² = N M`. -/
theorem gP_sup_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ Cs κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ z z' : Phase,
      ‖c.gP N (tauScale N) t z z'‖ ≤ Cs * Real.log N ^ κ * tauScale N * Mscale N := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₄, hC₄, N₁, hlip⟩ := caps_g_lip_sharp χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨N₂, hCG⟩ := caps_centre_grad_lip χ hχ ω hω T hT c' hc' C Ψ
  have hCG0 : 0 ≤ centreConst c' C Ψ := by
    unfold centreConst; have := (centreLip_spec (C := C) hc').1; positivity
  refine ⟨2 * C₄ + 8 * centreConst c' C Ψ, 0, max (max N₁ N₂) 1, ?_⟩
  intro N hN c hc t ht z z'
  have hN1' : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2' : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hl : tauScale N = mScale N ∨ tauScale N = tauScale N := Or.inr rfl
  have hl0 := tauScale_pos hN1
  have hl1 := tauScale_le_one hN1
  set τ := tauScale N with hτ
  have hsum := AvgCtx.primPB_eq_sum hχ hω hc hN1 ht hl0 hl1
  set K := Finset.range (shellCount N + 1) with hK
  set L : ℝ := ∑ k ∈ K, (C₄ * τ / (N * shellScale N k ^ 2) +
    centreConst c' C Ψ * τ * shellScale N k / N) with hL
  have hL0 : 0 ≤ L := by
    refine Finset.sum_nonneg fun k hk => add_nonneg ?_ ?_
    · have := shellScale_pos hN1 k
      positivity
    · have := shellScale_pos hN1 k
      positivity
  have hLip : ∀ k ∈ K, ∀ᶠ v in nhds z.2,
      ‖c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t (z.1, z.2) z'‖ ≤
        C₄ * τ / (N * shellScale N k ^ 2) * ‖v - z.2‖ := by
    intro k hk
    exact hlip N hN1' c hc t ht τ hl k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) z z'
  have hev := (Filter.eventually_all_finset K).2 hLip
  have hmain : ‖c.gP N τ t z z'‖ ≤ L := by
    unfold AvgCtx.gP gradV
    refine norm_gradient_le_of_lip hL0 ?_
    filter_upwards [hev] with v hv
    rw [Prod.mk.eta, (hsum (z.1, v) z').1, (hsum z z').1, ← Finset.sum_sub_distrib]
    rw [hL, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := hv k hk
    have h2 := hCG N hN2' c hc t ht τ hl k hk' z z' v
    have e : c.primPQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPQ (c.shellKernel N k) N τ t z z' =
        (c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t z z') +
        ((c.primPQ (c.shellKernel N k) N τ t (z.1, v) z' -
          c.primPUncQ (c.shellKernel N k) N τ t (z.1, v) z') -
        (c.primPQ (c.shellKernel N k) N τ t z z' -
          c.primPUncQ (c.shellKernel N k) N τ t z z')) := by ring
    rw [e]
    rw [Prod.mk.eta] at h1
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add h1 h2
  refine hmain.trans ?_
  -- arithmetic
  have hε := shortCutoff_pos hN1
  have hM : Mscale N = (N : ℝ)⁻¹ * (shortCutoff N ^ 2)⁻¹ := by
    unfold Mscale; rw [mul_inv]
  have hε1 := shortCutoff_le_one hN1
  have hM1 : (N : ℝ)⁻¹ ≤ Mscale N := by
    rw [hM]
    have : 1 ≤ (shortCutoff N ^ 2)⁻¹ := by
      rw [one_le_inv₀ (by positivity)]; nlinarith
    calc (N : ℝ)⁻¹ = (N : ℝ)⁻¹ * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have hS1 := shellScale_inv_sq_sum_le hN1
  have hS2 := shellScale_sum_le hN1
  have hM0 : 0 ≤ Mscale N := by rw [hM]; positivity
  have e1 : ∑ k ∈ K, C₄ * τ / (N * shellScale N k ^ 2) =
      C₄ * τ * (N : ℝ)⁻¹ * ∑ k ∈ K, (shellScale N k ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv, mul_inv]; ring
  have e2 : ∑ k ∈ K, centreConst c' C Ψ * τ * shellScale N k / N =
      centreConst c' C Ψ * τ * (N : ℝ)⁻¹ * ∑ k ∈ K, shellScale N k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_mul_inv]; ring
  have t1 : ∑ k ∈ K, C₄ * τ / (N * shellScale N k ^ 2) ≤ 2 * C₄ * τ * Mscale N := by
    rw [e1]
    calc C₄ * τ * (N : ℝ)⁻¹ * ∑ k ∈ K, (shellScale N k ^ 2)⁻¹
        ≤ C₄ * τ * (N : ℝ)⁻¹ * (2 * (shortCutoff N ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hS1 (by positivity)
      _ = 2 * C₄ * τ * Mscale N := by rw [hM]; ring
  have t2 : ∑ k ∈ K, centreConst c' C Ψ * τ * shellScale N k / N ≤
      8 * centreConst c' C Ψ * τ * Mscale N := by
    rw [e2]
    calc centreConst c' C Ψ * τ * (N : ℝ)⁻¹ * ∑ k ∈ K, shellScale N k
        ≤ centreConst c' C Ψ * τ * (N : ℝ)⁻¹ * (8 * τ) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = 8 * centreConst c' C Ψ * τ * (τ * (N : ℝ)⁻¹) := by ring
      _ ≤ 8 * centreConst c' C Ψ * τ * Mscale N := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc τ * (N : ℝ)⁻¹ ≤ 1 * (N : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right hl1 (by positivity)
            _ ≤ Mscale N := by linarith
  rw [hL, Finset.sum_add_distrib, Real.rpow_zero]
  nlinarith

/-- `P^l` and `l B^l` (kernel `K^τ`) are bounded: `|P^l| + l |B^l| ≤ 16 |Ψ| ε⁻² l / N`. -/
theorem primPB_bdd {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) (z z' : Phase) :
    |c.primP N l t z z'| + l * |c.primB N l t z z'| ≤
      2 * ((N : ℝ)⁻¹ * l * (8 * |Ψ| * (1 / shortCutoff N ^ 2))) := by
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  obtain ⟨hc1, hc2, adm⟩ := hc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hB0 : 0 ≤ 1 / shortCutoff N ^ 2 := by positivity
  have hU : ∀ s ∈ Set.Icc (0 : ℝ) l,
      |c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z) (c.pathAt t s z')| ≤
        8 * |Ψ| * (1 / shortCutoff N ^ 2) := by
    intro s hs
    have hm : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have := vlasovMeasure_isProbability (adm.bounds _ hm)
    have h := UQ_abs_le (vlasovMeasure c.f (t + s)) (adm.psi.bound _ hm) hKb
      (c.pathAt t s z) (c.pathAt t s z')
    have hΨ : Ψ ≤ |Ψ| := le_abs_self _
    have : 8 * Ψ * (1 / shortCutoff N ^ 2) ≤ 8 * |Ψ| * (1 / shortCutoff N ^ 2) := by gcongr
    simp only [AvgCtx.Ukernel] at *
    linarith
  set Bd := 8 * |Ψ| * (1 / shortCutoff N ^ 2) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hP : |c.primP N l t z z'| ≤ (N : ℝ)⁻¹ * l * Bd := by
    unfold AvgCtx.primP AvgCtx.primPQ
    rw [abs_mul, abs_of_pos (inv_pos.2 hNpos)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l)
      (f := fun s => (1 - s / l) *
        c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z) (c.pathAt t s z')) (C := Bd) (by
      intro s hs
      rw [Set.uIoc_of_le hl0.le] at hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hcoef : |1 - s / l| ≤ 1 := by
        rw [abs_le]
        have : s / l ≤ 1 := (div_le_one hl0).2 hs.2
        have : 0 ≤ s / l := div_nonneg hs.1.le hl0.le
        constructor <;> linarith
      calc |1 - s / l| * _ ≤ 1 * Bd :=
            mul_le_mul hcoef (hU s ⟨hs.1.le, hs.2⟩) (abs_nonneg _) zero_le_one
        _ = Bd := one_mul _)
    rw [sub_zero, abs_of_pos hl0, Real.norm_eq_abs] at this
    calc (N : ℝ)⁻¹ * |∫ s in (0 : ℝ)..l, (1 - s / l) *
          c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z) (c.pathAt t s z')| ≤ (N : ℝ)⁻¹ * (Bd * l) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hB : l * |c.primB N l t z z'| ≤ (N : ℝ)⁻¹ * l * Bd := by
    unfold AvgCtx.primB AvgCtx.primBQ
    rw [abs_mul, abs_of_pos (inv_pos.2 (mul_pos hNpos hl0))]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l)
      (f := fun s => c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z) (c.pathAt t s z')) (C := Bd) (by
      intro s hs
      rw [Set.uIoc_of_le hl0.le] at hs
      rw [Real.norm_eq_abs]
      exact hU s ⟨hs.1.le, hs.2⟩)
    rw [sub_zero, abs_of_pos hl0, Real.norm_eq_abs] at this
    calc l * (((N : ℝ) * l)⁻¹ * |∫ s in (0 : ℝ)..l,
          c.Ukernel (c.Ktau N) (t + s) (c.pathAt t s z) (c.pathAt t s z')|) ≤
        l * (((N : ℝ) * l)⁻¹ * (Bd * l)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hl0.le
      _ = _ := by field_simp
  linarith

/-- Joint measurability of `(z, z') ↦ g^τ_{zz'}`.  Hint: `P^τ(z, z')` is continuous in
`(x, v, z')` (continuity of `φ`, of the integrand `U^{K^τ}`, dominated convergence), so
`measurable_fderiv_with_param`-type results for `v ↦ P^τ((x,v), z')` give measurability of the
gradient (`gradient = (toDual).symm ∘ fderiv`). -/
theorem gP_measurable :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      Measurable (fun p : Phase × Phase => c.gP N (tauScale N) t p.1 p.2) := by
  intro χ hχ ω hω T hT c' hc' C Ψ N c hc t ht
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h0 : ∀ z z' : Phase, c.gP 0 (tauScale 0) t z z' = 0 := by
      intro z z'
      have : (fun v : Pos => c.primP 0 (tauScale 0) t (z.1, v) z') = fun _ => 0 := by
        funext v; simp [AvgCtx.primP, AvgCtx.primPQ]
      simp only [AvgCtx.gP, gradV, this]
      unfold gradient
      simp
    simp only [h0]
    exact measurable_const
  · exact gP_measurable_aux hχ hω hc hN ht (tauScale_pos hN) (tauScale_le_one hN)

/-- **Row and column `L¹` bounds of `|g^τ|` with integrability** (the `g` part of `rows_bound`
for `l = τ`).  Hint: `rows_bound` bounds `∫ (|P| + l|B| + ‖g‖)`; the integrand is measurable
(`gP_measurable` and the same for `primP`, `primB`) and `|P|, |B|` are bounded (`UQ_abs_le`:
`|U^{K^τ}| ≤ 8 |Ψ| ε⁻²`), so it is integrable for the probability measure and
`∫ ‖g‖ ≤ ∫ (|P| + l|B| + ‖g‖)`; `‖g‖` is bounded by `gP_crude_bound`. -/
theorem gP_row_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ Cr κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ z, Integrable (fun z' => ‖c.gP N (tauScale N) t z z'‖) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z', ‖c.gP N (tauScale N) t z z'‖ ∂(vlasovMeasure c.f t) ≤
          Cr * Real.log N ^ κ * tauScale N ^ 2) ∧
      (∀ z', Integrable (fun z => ‖c.gP N (tauScale N) t z z'‖) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ z, ‖c.gP N (tauScale N) t z z'‖ ∂(vlasovMeasure c.f t) ≤
          Cr * Real.log N ^ κ * tauScale N ^ 2) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨C₅, κ, N₅, h5⟩ := rows_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cs, κs, Ns, hs⟩ := gP_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨C₅, κ, max (max N₅ Ns) 1, ?_⟩
  intro N hN c hc t ht
  have hN5 : N₅ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNs : Ns ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hl0 := tauScale_pos hN1
  have hl1 := tauScale_le_one hN1
  obtain ⟨hrow, hcol, -, -⟩ := h5 N hN5 c hc t ht (tauScale N) (Or.inr rfl)
  have hsup := hs N hNs c hc t ht
  have hgm := gP_measurable χ hχ ω hω T hT c' hc' C Ψ N c hc t ht
  obtain ⟨hPc, hBc⟩ := primPB_continuous hχ hω hc hN1 ht hl0 hl1
  set τ := tauScale N with hτ
  set S : ℝ := Cs * Real.log N ^ κs * τ * Mscale N with hS
  set Kb : ℝ := 2 * ((N : ℝ)⁻¹ * τ * (8 * |Ψ| * (1 / shortCutoff N ^ 2))) with hKb
  have gen : ∀ pr : Phase → Phase × Phase, Continuous pr →
      (N : ℝ) * ∫ x, (|c.primP N τ t (pr x).1 (pr x).2| + τ * |c.primB N τ t (pr x).1 (pr x).2| +
          ‖c.gP N τ t (pr x).1 (pr x).2‖) ∂(vlasovMeasure c.f t) ≤
        C₅ * Real.log N ^ κ * (τ * τ) →
      Integrable (fun x => ‖c.gP N τ t (pr x).1 (pr x).2‖) (vlasovMeasure c.f t) ∧
        (N : ℝ) * ∫ x, ‖c.gP N τ t (pr x).1 (pr x).2‖ ∂(vlasovMeasure c.f t) ≤
          C₅ * Real.log N ^ κ * τ ^ 2 := by
    intro pr hpr hbd
    have hg1 : Measurable fun x => ‖c.gP N τ t (pr x).1 (pr x).2‖ :=
      (hgm.comp hpr.measurable).norm
    have hgi : Integrable (fun x => ‖c.gP N τ t (pr x).1 (pr x).2‖) (vlasovMeasure c.f t) :=
      Integrable.of_bound (C := S) hg1.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [norm_norm]; exact hsup _ _)
    have hPm : Measurable fun x => |c.primP N τ t (pr x).1 (pr x).2| +
        τ * |c.primB N τ t (pr x).1 (pr x).2| :=
      (((hPc.comp hpr).abs).add (continuous_const.mul (hBc.comp hpr).abs)).measurable
    have hPi : Integrable (fun x => |c.primP N τ t (pr x).1 (pr x).2| +
        τ * |c.primB N τ t (pr x).1 (pr x).2|) (vlasovMeasure c.f t) :=
      Integrable.of_bound (C := Kb) hPm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact primPB_bdd hχ hω hc hN1 ht hl0 hl1 _ _)
    refine ⟨hgi, ?_⟩
    have hle : ∫ x, ‖c.gP N τ t (pr x).1 (pr x).2‖ ∂(vlasovMeasure c.f t) ≤
        ∫ x, (|c.primP N τ t (pr x).1 (pr x).2| + τ * |c.primB N τ t (pr x).1 (pr x).2| +
          ‖c.gP N τ t (pr x).1 (pr x).2‖) ∂(vlasovMeasure c.f t) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
        (hPi.add hgi) (Filter.Eventually.of_forall fun x => by
          have : 0 ≤ |c.primP N τ t (pr x).1 (pr x).2| + τ * |c.primB N τ t (pr x).1 (pr x).2| := by
            positivity
          linarith)
    calc (N : ℝ) * ∫ x, ‖c.gP N τ t (pr x).1 (pr x).2‖ ∂(vlasovMeasure c.f t)
        ≤ N * ∫ x, (|c.primP N τ t (pr x).1 (pr x).2| +
            τ * |c.primB N τ t (pr x).1 (pr x).2| +
            ‖c.gP N τ t (pr x).1 (pr x).2‖) ∂(vlasovMeasure c.f t) :=
          mul_le_mul_of_nonneg_left hle hNpos.le
      _ ≤ C₅ * Real.log N ^ κ * (τ * τ) := hbd
      _ = _ := by ring
  refine ⟨fun z => gen (fun w => (z, w)) (by fun_prop) (hrow z),
    fun z' => gen (fun w => (w, z')) (by fun_prop) (hcol z')⟩

/-- **Bounds on `Γ`** (A.S4.11; R4.4.11): `0 ≤ Γ ≤ C (log N)^κ τ³ M` and
`N ∫ Γ(y, y') dμ(y') ≤ C (log N)^κ τ⁴`.  Route as the paper: first bound
`Γ ≤ N sup|g| ∫|g|`, second by Tonelli and the column bound. -/
theorem Gamma_bound :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ C₁₁ κ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      (∀ y y', 0 ≤ c.Gamma N t y y' ∧
        c.Gamma N t y y' ≤ C₁₁ * Real.log N ^ κ * tauScale N ^ 3 * Mscale N) ∧
      (∀ y, (N : ℝ) * ∫ y', c.Gamma N t y y' ∂(vlasovMeasure c.f t) ≤
        C₁₁ * Real.log N ^ κ * tauScale N ^ 4) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cs, κs, Ns, hs⟩ := gP_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cr, κr, Nr, hr⟩ := gP_row_bound χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨|Cs * Cr| + |Cr * Cr|, max (κs + κr) (max (2 * κr) 0), max (max Ns Nr) 3, ?_⟩
  intro N hN c hc t ht
  have hNs : Ns ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNr : Nr ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hlog := Gamma_one_le_log hN3
  have hlog0 : 0 < Real.log N := by linarith
  have hmeas := gP_measurable χ hχ ω hω T hT c' hc' C Ψ N c hc t ht
  obtain ⟨hrow, hcol⟩ := hr N hNr c hc t ht
  have hsup := hs N hNs c hc t ht
  set μ := vlasovMeasure c.f t with hμ
  set τ := tauScale N with hτ
  set a : Phase → Phase → ℝ := fun y z => ‖c.gP N τ t y z‖ with ha
  set S : ℝ := Cs * Real.log N ^ κs * τ * Mscale N with hS
  set Br : ℝ := Cr * Real.log N ^ κr * τ ^ 2 with hBr
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hsup (0 : Phase) (0 : Phase))
  have hBr0 : 0 ≤ Br := by
    have := (hrow (0 : Phase)).2
    have h0 : 0 ≤ (N : ℝ) * ∫ z', ‖c.gP N τ t (0 : Phase) z'‖ ∂μ :=
      mul_nonneg hNpos.le (integral_nonneg fun _ => norm_nonneg _)
    linarith
  have haS : ∀ y z, a y z ≤ S := fun y z => hsup y z
  -- the constant
  have hκ1 : Real.log N ^ (κs + κr) ≤ Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_max_left _ _)
  have hκ2 : Real.log N ^ (2 * κr) ≤ Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
    Real.rpow_le_rpow_of_exponent_le hlog (le_trans (le_max_left (2 * κr) 0) (le_max_right _ _))
  have hlpos : ∀ e : ℝ, 0 ≤ Real.log N ^ e := fun e => Real.rpow_nonneg hlog0.le _
  have hτ0 : 0 ≤ τ := (tauScale_pos hN1).le
  have hM0 : 0 ≤ Mscale N := by
    unfold Mscale; exact inv_nonneg.2 (mul_nonneg hNpos.le (sq_nonneg _))
  have hCγ : ∀ y y', c.Gamma N t y y' = N * ∫ z, a y z * a y' z ∂μ := fun y y' => rfl
  refine ⟨fun y y' => ⟨?_, ?_⟩, fun y => ?_⟩
  · rw [hCγ]
    exact mul_nonneg hNpos.le (integral_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [hCγ]
    have hi : ∫ z, a y z * a y' z ∂μ ≤ S * ∫ z, a y z ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
        mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((hrow y).1.const_mul S)
        (Filter.Eventually.of_forall fun z => ?_)
      beta_reduce
      rw [mul_comm S]
      exact mul_le_mul_of_nonneg_left (haS y' z) (norm_nonneg _)
    have h2 : (N : ℝ) * ∫ z, a y z * a y' z ∂μ ≤ S * Br := by
      calc (N : ℝ) * ∫ z, a y z * a y' z ∂μ ≤ N * (S * ∫ z, a y z ∂μ) :=
            mul_le_mul_of_nonneg_left hi hNpos.le
        _ = S * (N * ∫ z, a y z ∂μ) := by ring
        _ ≤ S * Br := mul_le_mul_of_nonneg_left (hrow y).2 hS0
    refine h2.trans ?_
    have e1 : S * Br = (Cs * Cr) * Real.log N ^ (κs + κr) * τ ^ 3 * Mscale N := by
      rw [hS, hBr, Real.rpow_add hlog0]; ring
    rw [e1]
    have : (Cs * Cr) * Real.log N ^ (κs + κr) ≤
        (|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) := by
      calc (Cs * Cr) * Real.log N ^ (κs + κr) ≤ |Cs * Cr| * Real.log N ^ (κs + κr) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hlpos _)
        _ ≤ |Cs * Cr| * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
            mul_le_mul_of_nonneg_left hκ1 (abs_nonneg _)
        _ ≤ _ := by
            have := mul_nonneg (abs_nonneg (Cr * Cr)) (hlpos (max (κs + κr) (max (2 * κr) 0)))
            nlinarith
    have h3 : 0 ≤ τ ^ 3 * Mscale N := mul_nonneg (pow_nonneg hτ0 3) hM0
    calc (Cs * Cr) * Real.log N ^ (κs + κr) * τ ^ 3 * Mscale N
        = ((Cs * Cr) * Real.log N ^ (κs + κr)) * (τ ^ 3 * Mscale N) := by ring
      _ ≤ ((|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0))) *
          (τ ^ 3 * Mscale N) := mul_le_mul_of_nonneg_right this h3
      _ = _ := by ring
  · -- second bound
    have hfy : Measurable fun p : Phase × Phase => a y p.2 :=
      (hmeas.comp (measurable_const.prodMk measurable_snd)).norm
    have hfp : Measurable fun p : Phase × Phase => a p.1 p.2 := hmeas.norm
    have hint : Integrable (Function.uncurry fun y' z => a y z * a y' z) (μ.prod μ) := by
      refine Integrable.of_bound (hfy.mul hfp).aestronglyMeasurable (S * S)
        (Filter.Eventually.of_forall fun p => ?_)
      show ‖a y p.2 * a p.1 p.2‖ ≤ S * S
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul (haS y p.2) (haS p.1 p.2) (norm_nonneg _) hS0
    have hswap : ∫ y', ∫ z, a y z * a y' z ∂μ ∂μ = ∫ z, ∫ y', a y z * a y' z ∂μ ∂μ :=
      integral_integral_swap hint
    have hin : ∀ z, ∫ y', a y z * a y' z ∂μ = a y z * ∫ y', a y' z ∂μ :=
      fun z => integral_const_mul _ _
    have hcolz : ∀ z, ∫ y', a y' z ∂μ ≤ Br / N := fun z => by
      rw [le_div_iff₀ hNpos, mul_comm]; exact (hcol z).2
    have hz : ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ ≤ ∫ z, a y z * (Br / N) ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
        mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
        ((hrow y).1.mul_const _) (Filter.Eventually.of_forall fun z =>
          mul_le_mul_of_nonneg_left (hcolz z) (norm_nonneg _))
    have hlhs : ∫ y', c.Gamma N t y y' ∂μ = N * ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ := by
      simp only [hCγ]
      rw [integral_const_mul, hswap]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => hin z)
    rw [hlhs]
    have hfin : (N : ℝ) * (N * ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ) ≤ Br * Br := by
      calc (N : ℝ) * (N * ∫ z, a y z * ∫ y', a y' z ∂μ ∂μ)
          ≤ N * (N * ∫ z, a y z * (Br / N) ∂μ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hNpos.le) hNpos.le
        _ = Br * (N * ∫ z, a y z ∂μ) := by
            rw [integral_mul_const]; field_simp
        _ ≤ Br * Br := mul_le_mul_of_nonneg_left (hrow y).2 hBr0
    refine hfin.trans ?_
    have e1 : Br * Br = (Cr * Cr) * Real.log N ^ (2 * κr) * τ ^ 4 := by
      have : Real.log N ^ (2 * κr) = Real.log N ^ κr * Real.log N ^ κr := by
        rw [two_mul, Real.rpow_add hlog0]
      rw [hBr, this]; ring
    rw [e1]
    have h4 : 0 ≤ τ ^ 4 := pow_nonneg hτ0 4
    have : (Cr * Cr) * Real.log N ^ (2 * κr) ≤
        (|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) := by
      calc (Cr * Cr) * Real.log N ^ (2 * κr) ≤ |Cr * Cr| * Real.log N ^ (2 * κr) :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (hlpos _)
        _ ≤ |Cr * Cr| * Real.log N ^ (max (κs + κr) (max (2 * κr) 0)) :=
            mul_le_mul_of_nonneg_left hκ2 (abs_nonneg _)
        _ ≤ _ := by
            have := mul_nonneg (abs_nonneg (Cs * Cr)) (hlpos (max (κs + κr) (max (2 * κr) 0)))
            nlinarith
    calc (Cr * Cr) * Real.log N ^ (2 * κr) * τ ^ 4
        ≤ ((|Cs * Cr| + |Cr * Cr|) * Real.log N ^ (max (κs + κr) (max (2 * κr) 0))) * τ ^ 4 :=
          mul_le_mul_of_nonneg_right this h4
      _ = _ := by ring

end CoulombCutoff
