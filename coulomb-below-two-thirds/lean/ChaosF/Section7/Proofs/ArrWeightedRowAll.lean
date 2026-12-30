module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrWeightedRowShort
public import ChaosF.Section7.Proofs.ArrWeightedSource

/-! # Uniform row estimates on the full time range -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- Extend a row source by clamping the flow clock to its integration interval. -/
theorem arr_weighted_source_clamped {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q)
    {a c e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hce : c ≤ e)
    (x : ℝ → Pos) (hx : Continuous x) :
    ∃ g : ℝ → Phase → Pos, Measurable (Function.uncurry g) ∧
      (∀ t z, ‖g t z‖ ≤ q * (16/d^2)) ∧
      ∀ t ∈ Icc c e, ∀ z, g t z = q • outForce χ ζ ε d (x t - (φ t a z).1) := by
  let τ := fun t : ℝ => max c (min t e)
  have hτ (t : ℝ) : τ t ∈ Icc c e := ⟨le_max_left _ _, max_le hce (min_le_right _ _)⟩
  have hW : Icc c e ⊆ paddedWindow T pad := fun u hu => ordConnected_Ioo.out hc he hu
  have hJ : Continuous (fun p : ℝ × Phase => φ (τ p.1) a p.2) :=
    (im_cont_var hφ ha hW).comp_continuous
      ((continuous_const.max (continuous_fst.min continuous_const)).prodMk continuous_snd)
      (fun p => ⟨hτ p.1, mem_univ _⟩)
  have hX : Continuous (fun p : ℝ × Phase => x p.1) := hx.comp continuous_fst
  have hdiff : Measurable (fun p : ℝ × Phase => x p.1 - (φ (τ p.1) a p.2).1) :=
    (hX.sub (continuous_fst.comp hJ)).measurable
  let g := fun t (z : Phase) => q • outForce χ ζ ε d (x t - (φ (τ t) a z).1)
  refine ⟨g, ((xt_out_meas hχ hζ hε d).comp hdiff).const_smul q, ?_, ?_⟩
  · intro t z
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hζ hε hd _).2 hq
  · intro t ht z
    simp only [g, τ, min_eq_left ht.2, max_eq_right ht.1]

private theorem arr_weighted_row_split {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    {ε d q : ℝ} (hε : 0 < ε) (hd : 0 < d) (hq : 0 ≤ q)
    {a c m e : ℝ} (ha : a ∈ paddedWindow T pad) (hc : c ∈ paddedWindow T pad)
    (he : e ∈ paddedWindow T pad) (hcm : c ≤ m) (hme : m ≤ e)
    (x : ℝ → Pos) (hx : Continuous x)
    (μ : Measure Phase) [IsProbabilityMeasure μ] :
    let R (l r : ℝ) := ∫ z, ‖∫ t in l..r, q • outForce χ ζ ε d (x t - (φ t a z).1)‖^2 ∂μ
    R c e ≤ 2 * (R c m + R m e) := by
  intro R
  obtain ⟨g,hg,hcap,heq⟩ :=
    arr_weighted_source_clamped hφ hχ hζ hε hd hq ha hc he (hcm.trans hme) x hx
  have hcongr {l r : ℝ} (hl : c ≤ l) (hr : r ≤ e) (hlr : l ≤ r) (z : Phase) :
      (∫ t in l..r, q • outForce χ ζ ε d (x t - (φ t a z).1)) =
        arr_weighted_ui g l r z := by
    unfold arr_weighted_ui
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlr] at ht
    exact (heq t ⟨hl.trans ht.1, ht.2.trans hr⟩ z).symm
  let P := fun z => arr_weighted_ui g c m z
  let Q := fun z => arr_weighted_ui g m e z
  have hPc : Integrable (fun z => ‖P z‖^2) μ :=
    (arr_weighted_ui_mem g μ hg hcm (fun t _ => hcap t)).norm.integrable_sq
  have hQc : Integrable (fun z => ‖Q z‖^2) μ :=
    (arr_weighted_ui_mem g μ hg hme (fun t _ => hcap t)).norm.integrable_sq
  have hadd (z : Phase) : arr_weighted_ui g c e z = P z + Q z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (arr_weighted_ui_integrable g hg hcm (fun t _ => hcap t) z)
      (arr_weighted_ui_integrable g hg hme (fun t _ => hcap t) z)).symm
  have hnorm (z : Phase) : ‖P z+Q z‖^2 ≤ 2 * (‖P z‖^2 + ‖Q z‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans (by
      nlinarith [sq_nonneg (‖P z‖ - ‖Q z‖)])
  dsimp only [R]
  simp_rw [hcongr le_rfl le_rfl (hcm.trans hme), hadd,
    hcongr le_rfl hme hcm, hcongr hcm le_rfl hme]
  change (∫ z, ‖P z+Q z‖^2 ∂μ) ≤
    2 * ((∫ z, ‖P z‖^2 ∂μ) + ∫ z, ‖Q z‖^2 ∂μ)
  rw [← integral_add hPc hQc, ← integral_const_mul]
  exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((hPc.add hQc).const_mul 2) (Filter.Eventually.of_forall hnorm)

theorem arr_weighted_row_all (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {χ ζ : ℝ → ℝ}, RadialCutoff χ → Cutoff ζ →
        ∀ {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase},
        BaseData T pad Cf cf f → ReferenceFlow T pad f φ →
        ∀ {ε d q : ℝ}, 0 < ε → 0 < d → d ≤ 1 → 0 ≤ q →
        ∀ {a c e : ℝ}, a ∈ paddedWindow T pad → c ∈ paddedWindow T pad →
          e ∈ paddedWindow T pad → c ≤ e → e-c ≤ 1 →
          ∀ x : ℝ → Pos, Continuous x →
          (∫ z', ‖(∫ u in c..e, q • outForce χ ζ ε d (x u - (φ u a z').1))‖^2
            ∂(RepulsiveChaos.markLaw f a)) ≤ C*q^2*(e-c)*(1+|Real.log d|)^3 := by
  obtain ⟨C,u₀,hC,hu₀,hshort⟩ := arr_weighted_row_short T pad Cf cf
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/u₀) (show (1:ℝ) < 2 by norm_num)
  have hspan : 1 ≤ (2:ℝ)^K*u₀ := ((div_lt_iff₀ hu₀).mp hK).le
  refine ⟨(2:ℝ)^K*C, mul_pos (by positivity) hC, ?_⟩
  intro χ ζ hχ hζ f φ hf hφ ε d q hε hd hd₁ hq a c e ha hc he hce hlen x hx
  let μ := RepulsiveChaos.markLaw f a
  have : IsProbabilityMeasure μ := (dns_markLaw_facts hf.toDensData a ha).1
  let R (l r : ℝ) :=
    ∫ z, ‖∫ t in l..r, q • outForce χ ζ ε d (x t - (φ t a z).1)‖^2 ∂μ
  let A := C*q^2*(1+|Real.log d|)^3
  have hlevels (k : ℕ) : ∀ l r : ℝ, l ∈ paddedWindow T pad → r ∈ paddedWindow T pad →
      l ≤ r → r-l ≤ 1 → r-l ≤ (2:ℝ)^k*u₀ → R l r ≤ (2:ℝ)^k*A*(r-l) := by
    induction k with
    | zero =>
      intro l r hl hr hlr h₁ h₂
      have hu : r-l ≤ u₀ := by simpa only [pow_zero,one_mul] using h₂
      refine (hshort hχ hζ hf hφ hε hd hd₁ hq ha hl hr hlr hu h₁ x hx).trans_eq ?_
      dsimp [A]
      rw [pow_zero]
      ring
    | succ k ih =>
      intro l r hl hr hlr h₁ h₂
      let m := (l+r)/2
      have hlm : l ≤ m := by dsimp [m]; linarith
      have hmr : m ≤ r := by dsimp [m]; linarith
      have hm := ordConnected_Ioo.out hl hr (show m ∈ Icc l r from ⟨hlm,hmr⟩)
      rw [pow_succ] at h₂
      have hℓ : m-l ≤ (2:ℝ)^k*u₀ := by dsimp [m]; nlinarith
      have hr' : r-m ≤ (2:ℝ)^k*u₀ := by dsimp [m]; nlinarith
      calc
        _ ≤ 2 * (R l m + R m r) :=
          arr_weighted_row_split hφ hχ hζ hε hd hq ha hl hr hlm hmr x hx μ
        _ ≤ 2 * ((2:ℝ)^k*A*(m-l) + (2:ℝ)^k*A*(r-m)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (ih l m hl hm hlm (by linarith) hℓ)
              (ih m r hm hr hmr (by linarith) hr')) (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  exact (hlevels K c e hc he hce hlen (hlen.trans hspan)).trans_eq (by dsimp [A]; ring)

end ChaosF.Proofs
