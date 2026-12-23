module

public import CoulombCutoff.Long.S4Pair.CapCentreAux
public import CoulombCutoff.Long.S4Pair.CapAux
public import CoulombCutoff.Short.S4Average.Centring
public import CoulombCutoff.Short.S4Average.Translation
public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Infra.Flow.JointC1

/-!
# rev3 `eq:cap` (B.4.3): differentiability of the centring part of a primitive

Rev3 L1140-1141 differentiates the one-body terms of `P^l` without comment.  For a general context
`AvgCtx` whose observable `ψ` is bounded, Lipschitz and differentiable in the phase variable, the
centred-minus-uncentred primitive is differentiable in its first phase variable
(`cap_centre_prim_diff`): the projection is an integral against the fixed probability `μ_t`
(transport of the reference density, `cap_map_density`), and the time integral is differentiated
under the integral sign (`cap_time_integral_diff`).  Used in `Cap.lean`.

Main declarations: `cap_time_integral_diff`, `cap_map_density`, `cap_flow_lipschitz`,
`cap_centre_prim_diff`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Dominated differentiation over a finite time interval, for a jointly continuous,
uniformly spatially Lipschitz integrand (copy of `fluct_time_integral_diff`). -/
theorem cap_time_integral_diff {F : ℝ → Phase → ℝ}
    (hF : Continuous (Function.uncurry F)) {l : ℝ} (hl : 0 < l)
    {M : NNReal} (hLip : ∀ s ∈ Ioc (0 : ℝ) l, LipschitzWith M (F s))
    (z : Phase) (hd : ∀ s ∈ Ioc (0 : ℝ) l, DifferentiableAt ℝ (F s) z) :
    DifferentiableAt ℝ (fun a => ∫ s in (0 : ℝ)..l, F s a) z := by
  have hcont (a : Phase) : Continuous (fun s => F s a) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hm : Measurable (fun s => fderiv ℝ (F s) z) :=
    (measurable_fderiv_with_param ℝ hF).comp (measurable_id.prodMk measurable_const)
  have hlip : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      LipschitzOnWith (Real.nnabs (M : ℝ)) (F s) univ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs => by
      simpa only [Real.nnabs_coe] using (hLip s hs).lipschitzOnWith
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      HasFDerivAt (F s) (fderiv ℝ (F s) z) z := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun s hs => (hd s hs).hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := volume.restrict (Ioc (0 : ℝ) l)) (F := fun a s => F s a)
    (F' := fun s => fderiv ℝ (F s) z) (x₀ := z) (s := univ) (bound := fun _ => (M : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun a => (hcont a).aestronglyMeasurable)
    ((hcont z).integrableOn_Ioc) hm.aestronglyMeasurable hlip (integrable_const _) hdiff
  simpa only [intervalIntegral.integral_of_le hl.le] using key.2.differentiableAt

/-- Liouville for the reference density: if `g` satisfies `g s z = g t (φ_{t,s} z)` on
`[a, b]`, then `φ_{s,t}` pushes `g_t dz` to `g_s dz` (copy of `map_characteristic_eq_of_lipschitzOn`
with an arbitrary density). -/
theorem cap_map_density {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {K : NNReal} {a b : ℝ}
    (hLip : ∀ t ∈ Set.Icc a b, LipschitzWith K (selfField ω f t)) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) {g : ℝ → Phase → ℝ}
    (hg : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ∀ z, g s z = g t (φ t s z))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (volume.withDensity fun z => ENNReal.ofReal (g t z)).map (φ s t) =
      volume.withDensity fun z => ENNReal.ofReal (g s z) := by
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf h).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf h b a b z, h.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ s t, invFun := φ t s, left_inv := hinv s t, right_inv := hinv t s,
      continuous_toFun := hcont s t, continuous_invFun := hcont t s }
  rw [map_withDensity_of_measurePreserving
    (measurePreserving_characteristic_of_lipschitzOn hω hf hLip h hs ht)
    e.measurableEmbedding (hinv s t)]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [hg s hs t ht z]

/-- Uniform Lipschitz bound for the characteristics on `[-1, T+1]` (Gronwall for the clamped
field; the field is `L`-Lipschitz on `[-1, T+1]`). -/
theorem cap_flow_lipschitz {ω T L : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (_hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (h : IsVlasovCharacteristic ω f φ)
    (hT : 0 < T) (hL0 : 0 ≤ L)
    (hlip : ∀ σ ∈ Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
      ‖selfField ω f σ x - selfField ω f σ y‖ ≤ L * ‖x - y‖) :
    ∃ Kφ : NNReal, ∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ t ∈ Icc (-1 : ℝ) (T + 1),
      LipschitzWith Kφ (φ s t) := by
  have hGL' : ∀ σ ∈ Icc (-1 : ℝ) (T + 1), LipschitzWith (Real.toNNReal L) (selfField ω f σ) :=
    fun σ hσ => LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL0]
      exact hlip σ hσ x y
  let G : ℝ → Pos → Pos := fun τ x => selfField ω f (max (-1) (min (T + 1) τ)) x
  have hmem : ∀ τ : ℝ, max (-1) (min (T + 1) τ) ∈ Icc (-1 : ℝ) (T + 1) := fun τ =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hGL : ∀ τ, LipschitzWith (Real.toNNReal L) (G τ) := fun τ => hGL' _ (hmem τ)
  have hGc : Continuous (fun p : ℝ × Pos => G p.1 p.2) :=
    hf.field_continuous.comp
      ((by fun_prop : Continuous fun p : ℝ × Pos => max (-1) (min (T + 1) p.1)).prodMk
        continuous_snd)
  have hFL : ∀ τ, LipschitzWith (max 1 (Real.toNNReal L)) (vlasovField G τ) :=
    lipschitzWith_vlasovField hGL
  have hEq : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), vlasovField G τ = vlasovField (selfField ω f) τ :=
    fun τ hτ => by
      have : max (-1) (min (T + 1) τ) = τ := by rw [min_eq_right hτ.2, max_eq_right hτ.1]
      funext z
      simp only [vlasovField, G, this]
  refine ⟨Real.toNNReal (Real.exp (((max 1 (Real.toNNReal L) : NNReal) : ℝ) * (T + 2))),
    fun s hs t ht => ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have key := dist_le_of_solutions_Icc (F := vlasovField (selfField ω f)) (S := Set.univ)
      (K := max 1 (Real.toNNReal L)) (c := -1) (d := T + 1)
      (fun τ hτ => by
        have := (hFL τ).lipschitzOnWith (s := Set.univ)
        rwa [hEq τ hτ] at this)
      (f := fun r => φ r t x) (g := fun r => φ r t y)
      (fun r _ => h.deriv t x r) (fun _ _ => trivial)
      (fun r _ => h.deriv t y r) (fun _ _ => trivial) (a := t) (t := s) ht hs
  simp only [h.self] at key
  have hst : |s - t| ≤ T + 2 := by
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hK0 : (0 : ℝ) ≤ ((max 1 (Real.toNNReal L) : NNReal) : ℝ) := NNReal.coe_nonneg _
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  calc dist (φ s t x) (φ s t y)
      ≤ dist x y * Real.exp (((max 1 (Real.toNNReal L) : NNReal) : ℝ) * |s - t|) := key
    _ ≤ dist x y * Real.exp (((max 1 (Real.toNNReal L) : NNReal) : ℝ) * (T + 2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hst hK0))
          dist_nonneg
    _ = Real.exp (((max 1 (Real.toNNReal L) : NNReal) : ℝ) * (T + 2)) * dist x y := mul_comm _ _

/-- Differentiability of the centred-minus-uncentred primitive `a ↦ P^l(a, z') - P^l_unc(a, z')` at
`z`, for a general context `c` (copy of `fluct_centre_primitive_diff` with the score hypotheses). -/
theorem cap_centre_prim_diff (c : AvgCtx) {T Λ t l : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (hl : 0 < l) (hl1 : l < 1) {N : ℕ} {Q : Pos → Pos} {B : ℝ} {KQ Kφ : NNReal}
    (hQb : ∀ x, ‖Q x‖ ≤ B) (hQL : LipschitzWith KQ Q) (hΛ : 0 ≤ Λ)
    (hgc : Continuous (fun p : ℝ × Phase => c.f p.1 p.2))
    (hg0 : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∀ z, 0 ≤ c.f τ z)
    (hprob : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), IsProbabilityMeasure (vlasovMeasure c.f τ))
    (hψd : ∀ τ ∈ Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      DifferentiableAt ℝ (fun p : ℝ × Phase => c.ψ p.1 p.2) (τ, z))
    (hψb : ∀ τ ∈ Icc (-1 : ℝ) (T + 1), ∀ z : Phase, ‖c.ψ τ z‖ ≤ Λ)
    (hψL : ∀ τ ∈ Ioo (-1 : ℝ) (T + 1), ∀ a b : Phase, ‖c.ψ τ a - c.ψ τ b‖ ≤ Λ * ‖a - b‖)
    (hφc : Continuous (fun p : ℝ × Phase => c.φ (t + p.1) t p.2))
    (hφd : ∀ s ∈ Icc (0 : ℝ) l, Differentiable ℝ (c.φ (t + s) t))
    (hφlip : ∀ s ∈ Icc (0 : ℝ) l, LipschitzWith Kφ (c.φ (t + s) t))
    (hmap : ∀ s ∈ Icc (0 : ℝ) l,
      (vlasovMeasure c.f t).map (c.φ (t + s) t) = vlasovMeasure c.f (t + s))
    (z z' : Phase) :
    DifferentiableAt ℝ (fun a => c.primPQ Q N l t a z' - c.primPUncQ Q N l t a z') z := by
  have hB := (norm_nonneg _).trans (hQb 0)
  have hQc := hQL.continuous
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) : t + s ∈ Ioo (-1 : ℝ) (T + 1) :=
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hmemI (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) : t + s ∈ Icc (-1 : ℝ) (T + 1) :=
    Ioo_subset_Icc_self (hmem s hs)
  haveI : IsProbabilityMeasure (vlasovMeasure c.f t) :=
    hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let sc : ℝ → ℝ := fun s => max 0 (min l s)
  have hscc : Continuous sc := by dsimp [sc]; fun_prop
  have hscm (s : ℝ) : sc s ∈ Icc (0 : ℝ) l :=
    ⟨le_max_left _ _, max_le hl.le (min_le_left _ _)⟩
  have hscid (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) : sc s = s := by
    dsimp [sc]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have hmem' (s : ℝ) : t + sc s ∈ Ioo (-1 : ℝ) (T + 1) := hmem _ (hscm s)
  let ψ : ℝ → Phase → Pos := fun s a => c.ψ (t + sc s) a
  have hψc : Continuous (Function.uncurry ψ) := by
    apply continuous_iff_continuousAt.2
    intro p
    exact ((hψd _ (hmem' p.1) p.2).continuousAt).comp
      (f := fun q : ℝ × Phase => (t + sc q.1, q.2))
      ((continuous_const.add (hscc.comp continuous_fst)).prodMk continuous_snd).continuousAt
  let Φ : ℝ → Phase → Phase := fun s a => c.φ (t + sc s) t a
  have hΦc : Continuous (Function.uncurry Φ) :=
    hφc.comp ((hscc.comp continuous_fst).prodMk continuous_snd)
  let H : ℝ × Phase → Phase → ℝ := fun p w => hQ (ψ p.1) Q (Φ p.1 p.2) (Φ p.1 w)
  have hHc : Continuous (Function.uncurry H) := by
    let F₁ : (ℝ × Phase) × Phase → Phase := fun p => Φ p.1.1 p.1.2
    let F₂ : (ℝ × Phase) × Phase → Phase := fun p => Φ p.1.1 p.2
    have h1 : Continuous F₁ := hΦc.comp continuous_fst
    have h2 : Continuous F₂ := hΦc.comp (continuous_fst.fst.prodMk continuous_snd)
    have h3 : Continuous (fun p : (ℝ × Phase) × Phase => ψ p.1.1 (F₁ p)) :=
      hψc.comp (continuous_fst.fst.prodMk h1)
    have h4 : Continuous (fun p : (ℝ × Phase) × Phase => ψ p.1.1 (F₂ p)) :=
      hψc.comp (continuous_fst.fst.prodMk h2)
    exact (h3.sub h4).inner (hQc.comp (h1.fst.sub h2.fst))
  have hHb (p : ℝ × Phase) (w : Phase) : |H p w| ≤ (Λ + Λ) * B :=
    abs_hQ_le (ψ p.1) Q (fun z => hψb (t + sc p.1) (Ioo_subset_Icc_self (hmem' p.1)) z) hQb _ _
  let F : ℝ → Phase → ℝ := fun s a => (1 - s / l) * ∫ w, H (s, a) w ∂(vlasovMeasure c.f t)
  have hFc : Continuous (Function.uncurry F) := by
    have hh := continuous_integral_param (vlasovMeasure c.f t) H hHc hHb
    exact (by fun_prop : Continuous fun p : ℝ × Phase => 1 - p.1 / l).mul hh
  have hdψ (τ : ℝ) (hτ : τ ∈ Ioo (-1 : ℝ) (T + 1)) : Differentiable ℝ (c.ψ τ) := fun a =>
    (hψd τ hτ a).comp a ((differentiableAt_const τ).prodMk differentiableAt_id)
  have heq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) (a : Phase) :
      F s a = (1 - s / l) * projSecond (vlasovMeasure c.f (t + s))
        (hQ (c.ψ (t + s)) Q) (c.pathAt t s a) := by
    have hφs : Continuous (c.φ (t + s) t) := hφc.comp (continuous_const.prodMk continuous_id)
    have hcs : Continuous (c.ψ (t + s)) := (hdψ _ (hmem s hs)).continuous
    unfold F projSecond
    rw [← hmap s hs, integral_map hφs.measurable.aemeasurable]
    · simp only [H, ψ, Φ, hscid s hs, AvgCtx.pathAt]
    · exact ((continuous_const.sub hcs).inner
        (hQc.comp (continuous_const.sub continuous_fst))).aestronglyMeasurable
  have hd (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) l) : DifferentiableAt ℝ (F s) z := by
    have hs' : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    haveI := hprob _ (hmemI s hs')
    have hh := projSecond_hQ_differentiableAt (vlasovMeasure c.f (t + s))
      (withDensity_absolutelyContinuous _ _) (Lψ := Λ) hΛ (hdψ _ (hmem s hs'))
      (hψb _ (hmemI s hs')) (hψL _ (hmem s hs')) hQb hQL (c.pathAt t s z)
    rw [show F s = fun a => (1 - s / l) * projSecond (vlasovMeasure c.f (t + s))
      (hQ (c.ψ (t + s)) Q) (c.pathAt t s a) from funext (heq s hs')]
    exact (hh.comp z (hφd s hs' z)).const_mul _
  let M : ℝ := (Λ * B + 2 * Λ * (KQ : ℝ)) * (Kφ : ℝ)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hLip (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) l) : LipschitzWith (Real.nnabs M) (F s) := by
    have hs' : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hτ := hmem s hs'
    have hψb' : ∀ z, ‖c.ψ (t + s) z‖ ≤ Λ := fun z => hψb _ (hmemI s hs') z
    have hψL' := hψL _ hτ
    have hQl (a a' : Pos) : ‖Q a - Q a'‖ ≤ (KQ : ℝ) * ‖a - a'‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact hQL.dist_le_mul _ _
    have hQd := hQ_dist_le hΛ KQ.2 hψb' hψL' hQb hQl
    refine LipschitzWith.of_dist_le_mul fun a a' => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_nnabs, abs_of_nonneg hM]
    have hhd (w : Phase) : |H (s, a) w - H (s, a') w| ≤ M * ‖a - a'‖ := by
      simp only [H, ψ, Φ, hscid s hs']
      have hh := hQd (c.φ (t + s) t a) (c.φ (t + s) t w) (c.φ (t + s) t a') (c.φ (t + s) t w)
      rw [sub_self, norm_zero, add_zero] at hh
      have hφ' := (hφlip s hs').dist_le_mul a a'
      rw [dist_eq_norm, dist_eq_norm] at hφ'
      have hC : 0 ≤ Λ * B + 2 * Λ * (KQ : ℝ) := by positivity
      exact hh.trans ((mul_le_mul_of_nonneg_left hφ' hC).trans_eq (by dsimp [M]; ring))
    have hi (a : Phase) : Integrable (H (s, a)) (vlasovMeasure c.f t) :=
      Integrable.of_bound (hHc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        ((Λ + Λ) * B) (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hHb _ _)
    have hiD : |(∫ w, H (s, a) w ∂(vlasovMeasure c.f t)) -
        (∫ w, H (s, a') w ∂(vlasovMeasure c.f t))| ≤ M * ‖a - a'‖ := by
      rw [← integral_sub (hi a) (hi a')]
      have hh := norm_integral_le_of_norm_le_const (μ := vlasovMeasure c.f t)
        (f := fun w => H (s, a) w - H (s, a') w)
        (C := M * ‖a - a'‖) (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hhd w)
      rw [Real.norm_eq_abs] at hh
      simpa [measureReal_def] using hh
    have hcoef : |1 - s / l| ≤ 1 := by
      rw [abs_le]
      have := (div_le_one hl).2 hs.2
      have := div_nonneg hs.1.le hl.le
      constructor <;> linarith
    unfold F
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hcoef hiD (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hFd := cap_time_integral_diff hFc hl hLip z (fun s hs => hd s hs)
  have hpc (a : Phase) : Continuous (fun s => c.pathAt t s a) :=
    hφc.comp (continuous_id.prodMk continuous_const)
  have hψjoint : ∀ τ ∈ Ioo (-1 : ℝ) (T + 1), ∀ a : Phase,
      ContinuousAt (fun p : ℝ × Phase => c.ψ p.1 p.2) (τ, a) :=
    fun τ hτ a => (hψd τ hτ a).continuousAt
  have hW : ContinuousOn (fun s : ℝ => 1 - s / l) (uIcc 0 l) := by fun_prop
  have iU (a : Phase) := capAux_intervalIntegrable_Ukernel (c := c) hpc hgc hg0 hprob hψjoint
    (fun τ hτ z => hψb τ hτ z) ht hl.le hl1 hQc hQb a z'
  have iG (a : Phase) : IntervalIntegrable
      (fun s => hQ (c.ψ (t + s)) Q (c.pathAt t s a) (c.pathAt t s z')) volume 0 l := by
    have hc (w : Phase) : ContinuousOn (fun s => c.ψ (t + s) (c.pathAt t s w)) (Icc 0 l) := by
      intro s hs
      exact ((hψjoint _ (hmem s hs) _).comp (f := fun s : ℝ => (t + s, c.pathAt t s w))
        ((continuous_const.add continuous_id).prodMk (hpc w)).continuousAt).continuousWithinAt
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hl.le]
    exact ((hc a).sub (hc z')).inner
      (hQc.comp ((continuous_fst.comp (hpc a)).sub (continuous_fst.comp (hpc z')))).continuousOn
  have iU' (a : Phase) := (iU a).continuousOn_mul hW
  have iG' (a : Phase) := (iG a).continuousOn_mul hW
  let Dint : Phase → ℝ := fun a => ∫ s in (0 : ℝ)..l,
    ((1 - s / l) * c.Ukernel Q (t + s) (c.pathAt t s a) (c.pathAt t s z') -
      (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s a) (c.pathAt t s z'))
  have hDint (a : Phase) : IntervalIntegrable (fun s => (1 - s / l) *
      c.Ukernel Q (t + s) (c.pathAt t s a) (c.pathAt t s z') -
      (1 - s / l) * hQ (c.ψ (t + s)) Q (c.pathAt t s a) (c.pathAt t s z')) volume 0 l :=
    (iU' a).sub (iG' a)
  have hPD (a : Phase) : c.primPQ Q N l t a z' - c.primPUncQ Q N l t a z' =
      (N : ℝ)⁻¹ * Dint a := by
    unfold AvgCtx.primPQ AvgCtx.primPUncQ Dint
    rw [intervalIntegral.integral_sub (iU' a) (iG' a), mul_sub]
  have hFint (a : Phase) : IntervalIntegrable (fun s => F s a) volume 0 l :=
    (hFc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  have hDz (a : Phase) : Dint a - Dint z =
      -((∫ s in (0 : ℝ)..l, F s a) - ∫ s in (0 : ℝ)..l, F s z) := by
    have hsub : Dint a - Dint z = ∫ s in (0 : ℝ)..l, -(F s a - F s z) := by
      simp only [Dint]
      rw [← intervalIntegral.integral_sub (hDint a) (hDint z)]
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hl.le] at hs
      dsimp only
      rw [heq s hs a, heq s hs z]
      have hU := UQ_sub_hQ_sub_first (vlasovMeasure c.f (t + s)) (c.ψ (t + s)) Q
        (c.pathAt t s a) (c.pathAt t s z) (c.pathAt t s z')
      simp only [AvgCtx.Ukernel]
      linear_combination (1 - s / l) * hU
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_sub (hFint a) (hFint z)] at hsub
    linarith
  have hPeq (a : Phase) : c.primPQ Q N l t a z' - c.primPUncQ Q N l t a z' =
      (c.primPQ Q N l t z z' - c.primPUncQ Q N l t z z') -
        (N : ℝ)⁻¹ * ((∫ s in (0 : ℝ)..l, F s a) - ∫ s in (0 : ℝ)..l, F s z) := by
    have := hDz a
    rw [hPD a, hPD z]
    linear_combination (N : ℝ)⁻¹ * this
  change DifferentiableAt ℝ (fun a => c.primPQ Q N l t a z' - c.primPUncQ Q N l t a z') z
  rw [show (fun a => c.primPQ Q N l t a z' - c.primPUncQ Q N l t a z') = fun a =>
      (c.primPQ Q N l t z z' - c.primPUncQ Q N l t z z') -
        (N : ℝ)⁻¹ * ((∫ s in (0 : ℝ)..l, F s a) - ∫ s in (0 : ℝ)..l, F s z) from funext hPeq]
  exact (differentiableAt_const _).sub ((hFd.sub_const _).const_mul _)

end CoulombCutoff
