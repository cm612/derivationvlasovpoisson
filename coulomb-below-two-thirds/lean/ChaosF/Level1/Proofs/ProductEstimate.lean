module

public import ChaosF.MathlibImports

@[expose] public section

/-! Helpers for `product_estimate` (Part F, Level 1, 1.1b). Frozen statement: `ChaosF/Level1/Shells.lean`.
The near-identity change of variables is proved on the space `Fin n → Fin 3 → ℝ` (dimension `3 n`),
copied from the Level 0 argument `ChaosF/Level0/Proofs/NearIdentity.lean`. -/

namespace ChaosF.Proofs

universe v

open MeasureTheory Set Metric
open scoped ENNReal

private theorem near_id_linear_det_E {n : ℕ} (A : (Fin n → Fin 3 → ℝ) →L[ℝ] (Fin n → Fin 3 → ℝ))
    {δ : ℝ} (hδ : δ < 1) (hA : ‖A - ContinuousLinearMap.id ℝ (Fin n → Fin 3 → ℝ)‖ ≤ δ) :
    (1 - δ) ^ (n * 3) ≤ |A.det| := by
  have hl (z : Fin n → Fin 3 → ℝ) : (1 - δ) * ‖z‖ ≤ ‖A z‖ := by
    have h := (A - ContinuousLinearMap.id ℝ (Fin n → Fin 3 → ℝ)).le_opNorm z
    have h' := h.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg z))
    simp at h'
    have ht := norm_sub_le (A z) (A z - z)
    have ht' : A z - (A z - z) = z := by abel
    rw [ht'] at ht
    linarith
  have hinj : Function.Injective A.toLinearMap := by
    intro x y h
    have hzero : A (x - y) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hh := hl (x - y)
    rw [hzero, norm_zero] at hh
    have hz : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hz)
  have hsurj := LinearMap.injective_iff_surjective.mp hinj
  have hsub : ball (0 : Fin n → Fin 3 → ℝ) (1 - δ) ⊆ A.toLinearMap '' ball 0 1 := by
    intro y hy
    obtain ⟨z, hz⟩ := hsurj y
    have h := hl z
    change A z = y at hz
    rw [hz] at h
    rw [mem_ball, dist_zero_right] at hy
    refine ⟨z, ?_, hz⟩
    rw [mem_ball, dist_zero_right]
    by_contra! hh
    nlinarith
  have h := measure_mono (μ := volume) hsub
  rw [Measure.addHaar_ball_of_pos volume _ (by linarith : 0 < 1 - δ),
    Measure.addHaar_image_linearMap] at h
  simp [Module.finrank_pi_fintype] at h
  have hv : volume (ball (0 : Fin n → Fin 3 → ℝ) 1) ≠ 0 := (measure_ball_pos volume _ zero_lt_one).ne'
  have ht : volume (ball (0 : Fin n → Fin 3 → ℝ) 1) ≠ ∞ := measure_ball_lt_top.ne
  have h2 : volume (ball (0 : Fin n → Fin 3 → ℝ) 1) * ENNReal.ofReal ((1 - δ) ^ (n * 3)) ≤
      volume (ball (0 : Fin n → Fin 3 → ℝ) 1) * ENNReal.ofReal |A.det| := by
    simpa only [mul_comm] using h
  have hh := (ENNReal.mul_le_mul_iff_right hv ht).mp h2
  exact (ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)).mp hh


/-- Near-identity change of variables on `Fin n → Fin 3 → ℝ` (copy of the Level 0 argument). -/
theorem near_id_pushforward_E {n : ℕ} {Ω : Set (Fin n → Fin 3 → ℝ)} (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    {Φ : (Fin n → Fin 3 → ℝ) → (Fin n → Fin 3 → ℝ)} (hΦ : ContDiffOn ℝ 1 Φ Ω) {δ : ℝ} (h0 : 0 ≤ δ)
    (h1 : δ < 1)
    (hD : ∀ x ∈ Ω, ‖fderiv ℝ Φ x - ContinuousLinearMap.id ℝ (Fin n → Fin 3 → ℝ)‖ ≤ δ)
    (π : (Fin n → Fin 3 → ℝ) → ℝ≥0∞) {M : ℝ≥0∞} (hM : ∀ x ∈ Ω, π x ≤ M)
    (g : (Fin n → Fin 3 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in Ω, g (Φ x) * π x ≤ M * ENNReal.ofReal (((1 - δ) ^ (n * 3))⁻¹) * ∫⁻ y, g y := by
  have hd (x : Fin n → Fin 3 → ℝ) (hx : x ∈ Ω) : DifferentiableAt ℝ Φ x :=
    (hΦ.differentiableOn (by norm_num) x hx).differentiableAt (ho.mem_nhds hx)
  let f := fun x => Φ x - x
  have hf (x : Fin n → Fin 3 → ℝ) (hx : x ∈ Ω) :
      HasFDerivAt f (fderiv ℝ Φ x - ContinuousLinearMap.id ℝ _) x :=
    (hd x hx).hasFDerivAt.sub (hasFDerivAt_id x)
  have hinj : InjOn Φ Ω := by
    intro x hx y hy hxy
    have h := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hf z hz).hasFDerivWithinAt) hD hx hy
    have he : f y - f x = x - y := by dsimp [f]; rw [hxy]; abel
    rw [he, norm_sub_rev] at h
    have hz : ‖y - x‖ = 0 := by nlinarith [norm_nonneg (y - x)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  refine ?_
  let c := (1 - δ) ^ (n * 3)
  let J := fun x => ENNReal.ofReal |(fderiv ℝ Φ x).det|
  have hc0 : 0 < c := by positivity
  have hJ (x : Fin n → Fin 3 → ℝ) (hx : x ∈ Ω) : ENNReal.ofReal c ≤ J x :=
    ENNReal.ofReal_le_ofReal (near_id_linear_det_E _ h1 (hD x hx))
  have hinv : ENNReal.ofReal c⁻¹ * ENNReal.ofReal c = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one]
  have hpt (x : Fin n → Fin 3 → ℝ) (hx : x ∈ Ω) :
      g (Φ x) * π x ≤ (M * ENNReal.ofReal c⁻¹) * (J x * g (Φ x)) := by
    calc
      _ ≤ g (Φ x) * M := by gcongr; exact hM x hx
      _ = (M * ENNReal.ofReal c⁻¹) * (ENNReal.ofReal c * g (Φ x)) := by
          rw [← mul_assoc, mul_assoc M, hinv, mul_one, mul_comm]
      _ ≤ _ := by gcongr; exact hJ x hx
  have hF' (x : Fin n → Fin 3 → ℝ) (hx : x ∈ Ω) := (hd x hx).hasFDerivAt.hasFDerivWithinAt (s := Ω)
  have hJm : AEMeasurable J (volume.restrict Ω) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume ho.measurableSet hF'
  have hGm : AEMeasurable (fun x => g (Φ x)) (volume.restrict Ω) :=
    hg.comp_aemeasurable (hΦ.continuousOn.aemeasurable ho.measurableSet)
  calc
    _ ≤ ∫⁻ x in Ω, (M * ENNReal.ofReal c⁻¹) * (J x * g (Φ x)) :=
      lintegral_mono_ae ((ae_restrict_mem ho.measurableSet).mono hpt)
    _ = (M * ENNReal.ofReal c⁻¹) * ∫⁻ x in Ω, J x * g (Φ x) := lintegral_const_mul'' _ (hJm.mul hGm)
    _ = (M * ENNReal.ofReal c⁻¹) * ∫⁻ y in Φ '' Ω, g y := by
      rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ho.measurableSet hF' hinj g]
    _ ≤ _ := by gcongr; exact Measure.restrict_le_self

/-- Product formula for lower integrals over a finite product of copies of a σ-finite measure. -/
theorem lintegral_pi_prod_eq {α : Type*} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] :
    ∀ {m : ℕ} (f : Fin m → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin m → α, ∏ i, f i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ a, f i a ∂μ
  | 0, f, _ => by simp
  | m + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    have hG : Measurable (fun x : Fin (m + 1) → α => ∏ i, f i (x i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
    have hS := (hmp.symm e).lintegral_comp hG
    rw [← hS]
    have hpt : ∀ p : α × (Fin m → α), ∏ i, f i ((e.symm p) i) = f 0 p.1 * ∏ j, f ((0 : Fin (m + 1)).succAbove j) (p.2 j) := by
      intro p
      rw [Fin.prod_univ_succAbove _ 0]
      simp [e]
    simp_rw [hpt]
    have hP : Measurable (fun r : Fin m → α => ∏ j, f ((0 : Fin (m + 1)).succAbove j) (r j)) :=
      Finset.measurable_prod _ (fun j _ => (hf _).comp (measurable_pi_apply j))
    have hprod := lintegral_prod_mul (μ := μ) (ν := Measure.pi fun _ => μ) (f := f 0)
      (g := fun r => ∏ j, f ((0 : Fin (m + 1)).succAbove j) (r j)) (hf 0).aemeasurable
      hP.aemeasurable
    rw [show (∫⁻ a : α × (Fin m → α), f 0 a.1 * ∏ j, f ((0 : Fin (m + 1)).succAbove j) (a.2 j)
        ∂(μ.prod (Measure.pi fun _ => μ))) = _ from hprod]
    rw [lintegral_pi_prod_eq μ (fun j => f ((0 : Fin (m + 1)).succAbove j)) (fun j => hf _)]
    rw [Fin.prod_univ_succAbove _ 0]

theorem inv_pow_three_le (n : ℕ) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    ENNReal.ofReal (((1 - δ) ^ (n * 3))⁻¹) ≤ (8 : ℝ≥0∞) ^ n := by
  have hh : (1 / 2 : ℝ) ≤ 1 - δ := by linarith
  have hp : (1 / 2 : ℝ) ^ (n * 3) ≤ (1 - δ) ^ (n * 3) :=
    pow_le_pow_left₀ (by norm_num) hh _
  have hpos : 0 < (1 / 2 : ℝ) ^ (n * 3) := by positivity
  have h8 : ((1 / 2 : ℝ) ^ (n * 3))⁻¹ = (8 : ℝ) ^ n := by
    rw [mul_comm, pow_mul, show ((1 / 2 : ℝ)) ^ 3 = (8 : ℝ)⁻¹ by norm_num, inv_pow, inv_inv]
  have hle : ((1 - δ) ^ (n * 3))⁻¹ ≤ (8 : ℝ) ^ n := by
    rw [← h8]; exact inv_anti₀ hpos hp
  calc ENNReal.ofReal (((1 - δ) ^ (n * 3))⁻¹) ≤ ENNReal.ofReal ((8 : ℝ) ^ n) :=
        ENNReal.ofReal_le_ofReal hle
    _ = (8 : ℝ≥0∞) ^ n := by rw [ENNReal.ofReal_pow (by norm_num)]; simp

/-- Near-identity bound with a constant weight `M` (the form used for each fixed choice of
full/frozen labels and shells). -/
theorem near_block {n : ℕ} (Ω : Set (Fin n → Fin 3 → ℝ)) (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) {M : ℝ≥0∞}
    {Φ : (Fin n → Fin 3 → ℝ) → (Fin n → Fin 3 → ℝ)} (hΦ : ContDiffOn ℝ 1 Φ Ω)
    (hD : ∀ x ∈ Ω, ‖fderiv ℝ Φ x - ContinuousLinearMap.id ℝ (Fin n → Fin 3 → ℝ)‖ ≤ δ)
    (g : (Fin n → Fin 3 → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x in Ω, g (Φ x) * M ≤ M * (8 : ℝ≥0∞) ^ n * ∫⁻ y, g y := by
  have h := near_id_pushforward_E hc ho hΦ h0 (by linarith) hD (fun _ => M) (fun _ _ => le_rfl) g hg
  refine h.trans ?_
  gcongr
  exact inv_pow_three_le n h0 h1

/-- Selected full (`true`) or frozen (`false`) offset of pair `e`. -/
abbrev Ysel {n : ℕ} (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (b : Bool) (e : Fin n)
    (x : Fin n → Fin 3 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  if b then yF e x s else yZ e x s

/-- Summand for the label pair `p = (full/frozen, shell)` of pair `e`. -/
abbrev Tf {n : ℕ} {κT : Type*} (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (d : Fin n → ℝ)
    (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (e : Fin n) (p : Bool × κT)
    (x : Fin n → Fin 3 → ℝ) (s : ℝ) : ℝ≥0∞ :=
  G p.2 (d e) (Ysel yF yZ p.1 e x s)

/-- The time weight of pair `e` restricted to its interval. -/
noncomputable abbrev cI {n : ℕ} (I : Fin n → Set ℝ) (w : Fin n → ℝ → ℝ≥0∞) (e : Fin n) (s : ℝ) : ℝ≥0∞ :=
  (I e).indicator (w e) s

lemma sum_pair_expand {κT : Type*} [Fintype κT] (A B : κT → ℝ≥0∞) :
    ∑ z, (A z + B z) = ∑ p : Bool × κT, (if p.1 then A p.2 else B p.2) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Finset.sum_add_distrib]

lemma prod_sum_expand {n : ℕ} {κT : Type*} [Fintype κT] (T : Fin n → Bool × κT → ℝ≥0∞) :
    ∏ e, ∑ p, T e p = ∑ ρ : Fin n → Bool × κT, ∏ e, T e (ρ e) := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset (Bool × κT))) T
  simpa [Fintype.piFinset_univ] using this

lemma meas_Y {n : ℕ} (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e))) (b : Bool) (e : Fin n) :
    Measurable (fun q : (Fin n → Fin 3 → ℝ) × (Fin n → ℝ) => Ysel yF yZ b e q.1 (q.2 e)) := by
  have h := (measurable_pi_apply e).comp (hmeas (fun _ => b))
  exact h.comp measurable_swap

lemma meas_Ys {n : ℕ} (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e))) (b : Bool) (e : Fin n) :
    Measurable (fun q : (Fin n → Fin 3 → ℝ) × ℝ => Ysel yF yZ b e q.1 q.2) := by
  have hT : Measurable (fun q : (Fin n → Fin 3 → ℝ) × ℝ => fun e' : Fin n => if e' = e then q.2 else 0) := by
    refine measurable_pi_iff.2 (fun e' => ?_)
    by_cases h : e' = e
    · simp only [h, if_true]; exact measurable_snd
    · simp only [h, if_false]; exact measurable_const
  have h := (meas_Y yF yZ hmeas b e).comp (measurable_fst.prodMk hT)
  have hfun : (fun q : (Fin n → Fin 3 → ℝ) × ℝ => Ysel yF yZ b e q.1 q.2) =
      (fun q : (Fin n → Fin 3 → ℝ) × ℝ => (fun q' : (Fin n → Fin 3 → ℝ) × (Fin n → ℝ) =>
        Ysel yF yZ b e q'.1 (q'.2 e)) (q.1, fun e' => if e' = e then q.2 else 0)) := by
    funext q; simp
  rw [hfun]; exact h

lemma S_expand {n : ℕ} {κT : Type*} [Fintype κT] (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (d : Fin n → ℝ)
    (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ)) (e : Fin n) (x : Fin n → Fin 3 → ℝ) (s : ℝ) :
    ∑ z, (G z (d e) (yF e x s) + G z (d e) (yZ e x s)) = ∑ p : Bool × κT, Tf G d yF yZ e p x s := by
  rw [sum_pair_expand (fun z => G z (d e) (yF e x s)) (fun z => G z (d e) (yZ e x s))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rcases p with ⟨b, z⟩
  cases b <;> rfl

lemma Tf_meas_s {n : ℕ} {κT : Type*} (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (hG : ∀ z r, Measurable (G z r))
    (d : Fin n → ℝ) (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e)))
    (e : Fin n) (p : Bool × κT) (x : Fin n → Fin 3 → ℝ) :
    Measurable (fun s : ℝ => Tf G d yF yZ e p x s) := by
  have h := meas_Ys yF yZ hmeas p.1 e
  exact (hG _ _).comp (h.comp (measurable_const.prodMk measurable_id))

lemma Tf_meas_q {n : ℕ} {κT : Type*} (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (hG : ∀ z r, Measurable (G z r))
    (d : Fin n → ℝ) (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e)))
    (e : Fin n) (p : Bool × κT) :
    Measurable (fun q : (Fin n → Fin 3 → ℝ) × (Fin n → ℝ) => Tf G d yF yZ e p q.1 (q.2 e)) :=
  (hG _ _).comp (meas_Y yF yZ hmeas p.1 e)

/-- Bound for one label choice `ρ` and an admissible time `t`. -/
theorem fixed_bound {n : ℕ} {κT : Type*} [Fintype κT] (Ω : Set (Fin n → Fin 3 → ℝ))
    (hc : Convex ℝ Ω) (ho : IsOpen Ω) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (I : Fin n → Set ℝ) (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (hG : ∀ z r, Measurable (G z r))
    (d : Fin n → ℝ) (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hΦ : ∀ (σ : Fin n → Bool) (t : Fin n → ℝ), (∀ e, t e ∈ I e) →
      ContDiffOn ℝ 1 (fun x => fun e => if σ e then yF e x (t e) else yZ e x (t e)) Ω ∧
      ∀ x ∈ Ω, ‖fderiv ℝ (fun x => fun e => if σ e then yF e x (t e) else yZ e x (t e)) x -
        ContinuousLinearMap.id ℝ (Fin n → Fin 3 → ℝ)‖ ≤ δ)
    {M : ℝ≥0∞} (ρ : Fin n → Bool × κT) (t : Fin n → ℝ) (ht : ∀ e, t e ∈ I e) :
    ∫⁻ x in Ω, (∏ e, Tf G d yF yZ e (ρ e) x (t e)) * M ≤
      M * (8 : ℝ≥0∞) ^ n * ∏ e, ∫⁻ y, G (ρ e).2 (d e) y := by
  have hΦ' := hΦ (fun e => (ρ e).1) t ht
  have hg : Measurable (fun y : Fin n → Fin 3 → ℝ => ∏ e, G (ρ e).2 (d e) (y e)) :=
    Finset.measurable_prod _ (fun e _ => (hG _ _).comp (measurable_pi_apply e))
  have key := near_block Ω hc ho h0 h1 (M := M) hΦ'.1 hΦ'.2
    (fun y : Fin n → Fin 3 → ℝ => ∏ e, G (ρ e).2 (d e) (y e)) hg
  have hint : ∫⁻ y : Fin n → Fin 3 → ℝ, (∏ e, G (ρ e).2 (d e) (y e)) = ∏ e, ∫⁻ y, G (ρ e).2 (d e) y :=
    lintegral_pi_prod_eq volume (fun (e : Fin n) (y : Fin 3 → ℝ) => G (ρ e).2 (d e) y) (fun e => hG _ _)
  rw [hint] at key
  exact key

lemma sum_p_const {κT : Type*} [Fintype κT] (f : κT → ℝ≥0∞) :
    ∑ p : Bool × κT, f p.2 = 2 * ∑ z, f z := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]

lemma final_alg {n : ℕ} {κT : Type*} [Fintype κT] (I : Fin n → ℝ≥0∞) (J : Fin n → κT → ℝ≥0∞)
    (M₀ : ℝ≥0∞) :
    (∏ e, I e) * ∑ ρ : Fin n → Bool × κT, (M₀ ^ n * (8 : ℝ≥0∞) ^ n * ∏ e, J e (ρ e).2) =
      ∏ e, (16 * M₀ * I e * ∑ z, J e z) := by
  have hA : ∑ ρ : Fin n → Bool × κT, ∏ e, J e (ρ e).2 = ∏ e, (2 * ∑ z, J e z) := by
    have := prod_sum_expand (fun (e : Fin n) (p : Bool × κT) => J e p.2)
    rw [← this]
    exact Finset.prod_congr rfl (fun e _ => sum_p_const (J e))
  have hB : M₀ ^ n * (8 : ℝ≥0∞) ^ n = ∏ _e : Fin n, (M₀ * 8) := by
    rw [Finset.prod_mul_distrib]; simp
  rw [← Finset.mul_sum, hA, hB, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  ring

/-- The integrand after expanding the time products: `(∏ c_e(t_e)) · Σ_ρ ∏_e T_e(ρ_e)`. -/
noncomputable abbrev Fx {n : ℕ} {κT : Type*} [Fintype κT] (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞)
    (d : Fin n → ℝ) (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (I : Fin n → Set ℝ) (w : Fin n → ℝ → ℝ≥0∞) (x : Fin n → Fin 3 → ℝ) (t : Fin n → ℝ) : ℝ≥0∞ :=
  (∏ e, cI I w e (t e)) * ∑ ρ : Fin n → Bool × κT, ∏ e, Tf G d yF yZ e (ρ e) x (t e)

lemma cI_meas {n : ℕ} (I : Fin n → Set ℝ) (hI : ∀ e, MeasurableSet (I e)) (w : Fin n → ℝ → ℝ≥0∞)
    (hw : ∀ e, Measurable (w e)) (e : Fin n) : Measurable (cI I w e) :=
  (hw e).indicator (hI e)

lemma Fx_meas {n : ℕ} {κT : Type*} [Fintype κT] (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞)
    (hG : ∀ z r, Measurable (G z r)) (d : Fin n → ℝ)
    (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e)))
    (I : Fin n → Set ℝ) (hI : ∀ e, MeasurableSet (I e)) (w : Fin n → ℝ → ℝ≥0∞)
    (hw : ∀ e, Measurable (w e)) :
    Measurable (fun q : (Fin n → Fin 3 → ℝ) × (Fin n → ℝ) => Fx G d yF yZ I w q.1 q.2) := by
  have h1 : Measurable (fun q : (Fin n → Fin 3 → ℝ) × (Fin n → ℝ) => ∏ e, cI I w e (q.2 e)) :=
    Finset.measurable_prod _ (fun e _ => (cI_meas I hI w hw e).comp ((measurable_pi_apply e).comp measurable_snd))
  have h2 : Measurable (fun q : (Fin n → Fin 3 → ℝ) × (Fin n → ℝ) =>
      ∑ ρ : Fin n → Bool × κT, ∏ e, Tf G d yF yZ e (ρ e) q.1 (q.2 e)) :=
    Finset.measurable_sum _ (fun ρ _ => Finset.measurable_prod _ (fun e _ =>
      Tf_meas_q G hG d yF yZ hmeas e (ρ e)))
  exact h1.mul h2

lemma Fx_meas_x {n : ℕ} {κT : Type*} [Fintype κT] (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞)
    (hG : ∀ z r, Measurable (G z r)) (d : Fin n → ℝ)
    (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e)))
    (I : Fin n → Set ℝ) (hI : ∀ e, MeasurableSet (I e)) (w : Fin n → ℝ → ℝ≥0∞)
    (hw : ∀ e, Measurable (w e)) (t : Fin n → ℝ) :
    Measurable (fun x : Fin n → Fin 3 → ℝ => Fx G d yF yZ I w x t) :=
  (Fx_meas G hG d yF yZ hmeas I hI w hw).comp (measurable_id.prodMk measurable_const)

/-- Pointwise identity: the product of the time integrals equals the time integral of `Fx`. -/
lemma prod_time_eq {n : ℕ} {κT : Type*} [Fintype κT] (G : κT → ℝ → (Fin 3 → ℝ) → ℝ≥0∞)
    (hG : ∀ z r, Measurable (G z r)) (d : Fin n → ℝ)
    (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e)))
    (I : Fin n → Set ℝ) (hI : ∀ e, MeasurableSet (I e)) (w : Fin n → ℝ → ℝ≥0∞)
    (hw : ∀ e, Measurable (w e)) (x : Fin n → Fin 3 → ℝ) :
    ∏ e, ∫⁻ t in I e, w e t * ∑ z, (G z (d e) (yF e x t) + G z (d e) (yZ e x t)) =
      ∫⁻ t, Fx G d yF yZ I w x t := by
  have hint : ∀ e, ∫⁻ t in I e, w e t * ∑ z, (G z (d e) (yF e x t) + G z (d e) (yZ e x t)) =
      ∫⁻ s, cI I w e s * ∑ p : Bool × κT, Tf G d yF yZ e p x s := by
    intro e
    have hfun : (fun s => cI I w e s * ∑ p : Bool × κT, Tf G d yF yZ e p x s) =
        (I e).indicator (fun t => w e t * ∑ z, (G z (d e) (yF e x t) + G z (d e) (yZ e x t))) := by
      funext s
      by_cases hs : s ∈ I e
      · simp only [cI, Set.indicator_of_mem hs, S_expand]
      · simp only [cI, Set.indicator_of_notMem hs, zero_mul]
    rw [hfun, lintegral_indicator (hI e)]
  simp_rw [hint]
  have hmeasf : ∀ e, Measurable (fun s => cI I w e s * ∑ p : Bool × κT, Tf G d yF yZ e p x s) := by
    intro e
    refine (cI_meas I hI w hw e).mul (Finset.measurable_sum _ (fun p _ => Tf_meas_s G hG d yF yZ hmeas e p x))
  refine (lintegral_pi_prod_eq volume (fun e s => cI I w e s * ∑ p : Bool × κT, Tf G d yF yZ e p x s)
    hmeasf).symm.trans (lintegral_congr (fun t => ?_))
  show (∏ e, cI I w e (t e) * ∑ p : Bool × κT, Tf G d yF yZ e p x (t e)) = Fx G d yF yZ I w x t
  unfold Fx
  rw [Finset.prod_mul_distrib, prod_sum_expand (fun e p => Tf G d yF yZ e p x (t e))]

/-- **1.1b `product_estimate`** (proof; frozen statement in `ChaosF/Level1/Shells.lean`). -/
theorem product_estimate_proof {n : ℕ} {κ : Type v} [Fintype κ]
    (Ω : Set (Fin n → Fin 3 → ℝ)) (hc : Convex ℝ Ω) (ho : IsOpen Ω)
    {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (π : (Fin n → Fin 3 → ℝ) → ℝ≥0∞) {M₀ : ℝ≥0∞} (hπ : ∀ x ∈ Ω, π x ≤ M₀ ^ n)
    (I : Fin n → Set ℝ) (hI : ∀ e, MeasurableSet (I e)) (w : Fin n → ℝ → ℝ≥0∞) (hw : ∀ e, Measurable (w e))
    (d : Fin n → ℝ) (G : κ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (hG : ∀ z r, Measurable (G z r))
    (yF yZ : Fin n → (Fin n → Fin 3 → ℝ) → ℝ → (Fin 3 → ℝ))
    (hmeas : ∀ σ : Fin n → Bool, Measurable (fun p : (Fin n → ℝ) × (Fin n → Fin 3 → ℝ) =>
      fun e => if σ e then yF e p.2 (p.1 e) else yZ e p.2 (p.1 e)))
    (hΦ : ∀ (σ : Fin n → Bool) (t : Fin n → ℝ), (∀ e, t e ∈ I e) →
      ContDiffOn ℝ 1 (fun x => fun e => if σ e then yF e x (t e) else yZ e x (t e)) Ω ∧
      ∀ x ∈ Ω, ‖fderiv ℝ (fun x => fun e => if σ e then yF e x (t e) else yZ e x (t e)) x -
        ContinuousLinearMap.id ℝ (Fin n → Fin 3 → ℝ)‖ ≤ δ) :
    ∫⁻ x in Ω, (∏ e, ∫⁻ t in I e, w e t * ∑ z, (G z (d e) (yF e x t) + G z (d e) (yZ e x t))) * π x ≤
      ∏ e, (16 * M₀ * (∫⁻ t in I e, w e t) * ∑ z, ∫⁻ y, G z (d e) y) := by
  have hFt : ∀ x : Fin n → Fin 3 → ℝ, Measurable (fun t : Fin n → ℝ => Fx G d yF yZ I w x t) :=
    fun x => (Fx_meas G hG d yF yZ hmeas I hI w hw).comp (measurable_const.prodMk measurable_id)
  set K : ℝ≥0∞ := ∑ ρ : Fin n → Bool × κ, (M₀ ^ n * (8 : ℝ≥0∞) ^ n * ∏ e, ∫⁻ y, G (ρ e).2 (d e) y)
    with hK
  have hPt : ∀ t : Fin n → ℝ, ∫⁻ x in Ω, Fx G d yF yZ I w x t * M₀ ^ n ≤
      (∏ e, cI I w e (t e)) * K := by
    intro t
    by_cases hz : (∏ e, cI I w e (t e)) = 0
    · simp [Fx, hz]
    · have ht : ∀ e, t e ∈ I e := by
        intro e
        by_contra hne
        have h0' : cI I w e (t e) = 0 := Set.indicator_of_notMem hne _
        exact hz (Finset.prod_eq_zero (Finset.mem_univ e) h0')
      have hsplit : ∀ x, Fx G d yF yZ I w x t * M₀ ^ n =
          (∏ e, cI I w e (t e)) * ∑ ρ : Fin n → Bool × κ, (∏ e, Tf G d yF yZ e (ρ e) x (t e)) * M₀ ^ n := by
        intro x
        simp only [Fx, mul_assoc, Finset.sum_mul]
      simp_rw [hsplit]
      have hmX : ∀ ρ : Fin n → Bool × κ, Measurable (fun x : Fin n → Fin 3 → ℝ =>
          (∏ e, Tf G d yF yZ e (ρ e) x (t e)) * M₀ ^ n) := by
        intro ρ
        refine Measurable.mul_const (Finset.measurable_prod _ (fun e _ => ?_)) _
        exact (Tf_meas_q G hG d yF yZ hmeas e (ρ e)).comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun ρ _ => hmX ρ)),
        lintegral_finsetSum _ (fun ρ _ => (hmX ρ))]
      rw [hK]
      gcongr with ρ
      exact fixed_bound Ω hc ho h0 h1 I G hG d yF yZ hΦ ρ t ht
  have hmeasP : Measurable (fun t : Fin n → ℝ => ∏ e, cI I w e (t e)) :=
    Finset.measurable_prod _ (fun e _ => (cI_meas I hI w hw e).comp (measurable_pi_apply e))
  have hprodI : ∫⁻ t : Fin n → ℝ, ∏ e, cI I w e (t e) = ∏ e, ∫⁻ t in I e, w e t := by
    have h := lintegral_pi_prod_eq volume (fun e s => cI I w e s) (fun e => cI_meas I hI w hw e)
    refine h.trans (Finset.prod_congr rfl (fun e _ => ?_))
    exact lintegral_indicator (hI e) (w e)
  calc ∫⁻ x in Ω, (∏ e, ∫⁻ t in I e, w e t * ∑ z, (G z (d e) (yF e x t) + G z (d e) (yZ e x t))) * π x
      ≤ ∫⁻ x in Ω, (∫⁻ t, Fx G d yF yZ I w x t) * M₀ ^ n := by
        refine setLIntegral_mono' ho.measurableSet (fun x hx => ?_)
        rw [prod_time_eq G hG d yF yZ hmeas I hI w hw x]
        gcongr
        exact hπ x hx
    _ = ∫⁻ x in Ω, ∫⁻ t, Fx G d yF yZ I w x t * M₀ ^ n :=
        lintegral_congr (fun x => (lintegral_mul_const _ (hFt x)).symm)
    _ = ∫⁻ t, ∫⁻ x in Ω, Fx G d yF yZ I w x t * M₀ ^ n :=
        lintegral_lintegral_swap
          ((((Fx_meas G hG d yF yZ hmeas I hI w hw).mul_const _)).aemeasurable)
    _ ≤ ∫⁻ t, (∏ e, cI I w e (t e)) * K := lintegral_mono hPt
    _ = (∏ e, ∫⁻ t in I e, w e t) * K := by
        rw [lintegral_mul_const _ hmeasP, hprodI]
    _ = ∏ e, (16 * M₀ * (∫⁻ t in I e, w e t) * ∑ z, ∫⁻ y, G z (d e) y) :=
        final_alg (fun e => ∫⁻ t in I e, w e t) (fun e z => ∫⁻ y, G z (d e) y) M₀

end ChaosF.Proofs
