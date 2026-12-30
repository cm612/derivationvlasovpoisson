module

public import RieszChaos.ProofsB.SoftReverse.SdfcovA
public import RieszChaos.ProofsB.SoftReverse.SdtRowMain
public import RieszChaos.ProofsB.SoftReverse.SdkWk2

/-! # Basic objects of the `J`-comparison (prefix `sdfj_`)

For a regularised profile `g` with characteristics `Φ` at scale `d`, `μ = vlasovMeasure g 0`, and `p = (z,z')`:
`A_t p = ∫_0^t E_2(X_r p)`, `B_t p = ∫_0^t d E_3(X_r p)`, `F_t p = ∫_0^t (W r z z' + W r z' z)`.
This file: boundedness, measurability, integrability, and the fibre (Fubini) bound on `μ.prod μ`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- `A_t(p) = ∫_0^t E_2(X_r(p.1,p.2)) dr`. -/
noncomputable def sdfj_A (d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (p : Phase × Phase) : ℝ :=
  ∫ r in (0:ℝ)..t, sdyE 2 d (sdyX Φ r p.1 p.2)

/-- `B_t(p) = ∫_0^t d E_3(X_r(p.1,p.2)) dr`. -/
noncomputable def sdfj_B (d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (p : Phase × Phase) : ℝ :=
  ∫ r in (0:ℝ)..t, d * sdyE 3 d (sdyX Φ r p.1 p.2)

/-- `F_t(p) = ∫_0^t (W r p.1 p.2 + W r p.2 p.1) dr` for a kernel `W`. -/
noncomputable def sdfj_F (W : ℝ → Phase → Phase → ℝ) (t : ℝ) (p : Phase × Phase) : ℝ :=
  ∫ r in (0:ℝ)..t, (W r p.1 p.2 + W r p.2 p.1)

/-- Bounded measurable functions on `Phase × Phase`. -/
def sdfj_Bdd (f : Phase × Phase → ℝ) : Prop := Measurable f ∧ ∃ B : ℝ, ∀ p, |f p| ≤ B

lemma sdfj_Bdd_const (c : ℝ) : sdfj_Bdd (fun _ => c) :=
  ⟨measurable_const, ⟨|c|, fun _ => le_refl _⟩⟩

lemma sdfj_Bdd_mul {f g : Phase × Phase → ℝ} (hf : sdfj_Bdd f) (hg : sdfj_Bdd g) :
    sdfj_Bdd (fun p => f p * g p) := by
  obtain ⟨hfm, Bf, hfB⟩ := hf
  obtain ⟨hgm, Bg, hgB⟩ := hg
  refine ⟨hfm.mul hgm, |Bf| * |Bg|, fun p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul ((hfB p).trans (le_abs_self _)) ((hgB p).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)

lemma sdfj_Bdd_add {f g : Phase × Phase → ℝ} (hf : sdfj_Bdd f) (hg : sdfj_Bdd g) :
    sdfj_Bdd (fun p => f p + g p) := by
  obtain ⟨hfm, Bf, hfB⟩ := hf
  obtain ⟨hgm, Bg, hgB⟩ := hg
  refine ⟨hfm.add hgm, Bf + Bg, fun p => ?_⟩
  exact (abs_add_le _ _).trans (add_le_add (hfB p) (hgB p))

lemma sdfj_Bdd_smul (c : ℝ) {f : Phase × Phase → ℝ} (hf : sdfj_Bdd f) :
    sdfj_Bdd (fun p => c * f p) := by
  obtain ⟨hfm, Bf, hfB⟩ := hf
  refine ⟨measurable_const.mul hfm, |c| * |Bf|, fun p => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hfB p).trans (le_abs_self _)) (abs_nonneg _)

lemma sdfj_integrable {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase × Phase → ℝ}
    (hf : sdfj_Bdd f) : Integrable f (μ.prod μ) := by
  obtain ⟨hfm, B, hB⟩ := hf
  exact sdfcov_integrable_of_bdd hfm hB

/-- Fibre bound: a uniform bound on the inner `z'`-integrals bounds the double integral. -/
lemma sdfj_fiber {μ : Measure Phase} [IsProbabilityMeasure μ] {φ : Phase × Phase → ℝ}
    (hφ : sdfj_Bdd φ) {c : ℝ} (h : ∀ z : Phase, ∫ z', φ (z, z') ∂μ ≤ c) :
    ∫ p, φ p ∂(μ.prod μ) ≤ c := by
  have hint : Integrable φ (μ.prod μ) := sdfj_integrable hφ
  rw [integral_prod φ hint]
  calc ∫ x, ∫ y, φ (x, y) ∂μ ∂μ ≤ ∫ _x, c ∂μ :=
        integral_mono hint.integral_prod_left (integrable_const c) h
    _ = c := by simp

/-- Clamped measurability of a parametric time integral on `[0,t]`. -/
lemma sdfj_meas_clamp {X : Type*} [MeasurableSpace X] (H : ℝ → X → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hc : Measurable (fun q : ℝ × X => H (max 0 (min t q.1)) q.2)) :
    Measurable (fun x => ∫ r in (0:ℝ)..t, H r x) := by
  have e : (fun x => ∫ r in (0:ℝ)..t, H r x) =
      fun x => ∫ r in (0:ℝ)..t, H (max 0 (min t r)) x := by
    funext x
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [Set.uIcc_of_le ht] at hr
    simp only [min_eq_right hr.2, max_eq_right hr.1]
  rw [e]
  exact sdfcov_meas_int (fun r x => H (max 0 (min t r)) x) hc ht

/-- The clamped kernel `W` is jointly continuous when `W` is continuous on `[0,T] × Phase × Phase`. -/
lemma sdfj_clamp_cont_W {T t : ℝ} (W : ℝ → Phase → Phase → ℝ)
    (hW : ContinuousOn (fun P : ℝ × (Phase × Phase) => W P.1 P.2.1 P.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (ht : 0 ≤ t) (htT : t ≤ T) :
    Continuous (fun q : ℝ × (Phase × Phase) => W (max 0 (min t q.1)) q.2.1 q.2.2) := by
  have hf : Continuous (fun q : ℝ × (Phase × Phase) =>
      ((max 0 (min t q.1), (q.2.1, q.2.2)) : ℝ × (Phase × Phase))) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_snd)
  have hmem : ∀ q : ℝ × (Phase × Phase),
      ((max 0 (min t q.1), (q.2.1, q.2.2)) : ℝ × (Phase × Phase)) ∈
        softTimeInterval T ×ˢ (univ : Set (Phase × Phase)) := by
    intro q
    exact ⟨⟨le_max_left _ _, max_le (ht.trans htT) ((min_le_left _ _).trans htT)⟩,
      Set.mem_univ _⟩
  exact hW.comp_continuous hf hmem

/-- Joint measurability of `r ↦ (W r z z' + W r z' z)` after clamping; the clamp does not change `[0,t]`. -/
lemma sdfj_meas_F {T t : ℝ} (W : ℝ → Phase → Phase → ℝ)
    (hW : ContinuousOn (fun P : ℝ × (Phase × Phase) => W P.1 P.2.1 P.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (ht : 0 ≤ t) (htT : t ≤ T) :
    Measurable (sdfj_F W t) := by
  have h1 := sdfj_clamp_cont_W W hW ht htT
  have hsw : Continuous (fun q : ℝ × (Phase × Phase) => W (max 0 (min t q.1)) q.2.2 q.2.1) :=
    (sdfj_clamp_cont_W W hW ht htT).comp
      (continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk
        (continuous_fst.comp continuous_snd)))
  have hc : Continuous (fun q : ℝ × (Phase × Phase) =>
      W (max 0 (min t q.1)) q.2.1 q.2.2 + W (max 0 (min t q.1)) q.2.2 q.2.1) := h1.add hsw
  have hm := sdfj_meas_clamp (X := Phase × Phase)
    (fun r p => W r p.1 p.2 + W r p.2 p.1) ht hc.measurable
  exact hm

/-- Measurability of `A_t`. -/
lemma sdfj_A_meas {T t d : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {K : Pos → Pos} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) (hd : 0 < d)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    Measurable (sdfj_A d Φ t) := by
  have hc := sdfcov_clamp_cont hfr 2 hd ht htT
  exact sdfj_meas_clamp (X := Phase × Phase) (fun r p => sdyE 2 d (sdyX Φ r p.1 p.2)) ht hc.measurable

/-- Measurability of `B_t`. -/
lemma sdfj_B_meas {T t d : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {K : Pos → Pos} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) (hd : 0 < d)
    (ht : 0 ≤ t) (htT : t ≤ T) :
    Measurable (sdfj_B d Φ t) := by
  have hc := (sdfcov_clamp_cont hfr 3 hd ht htT).const_mul d
  exact sdfj_meas_clamp (X := Phase × Phase) (fun r p => d * sdyE 3 d (sdyX Φ r p.1 p.2)) ht hc.measurable

lemma sdfj_E_bound {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (x : Pos) :
    |sdyE a d x| ≤ d ^ (-a) := sdt_E_abs ha hd x

lemma sdfj_time_bound {H : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t) (hB : ∀ r ∈ Icc (0:ℝ) t, |H r| ≤ B) :
    |∫ r in (0:ℝ)..t, H r| ≤ B * t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := H) (C := B)
    (fun r hr => by
      rw [Set.uIoc_of_le ht] at hr
      rw [Real.norm_eq_abs]
      exact hB r ⟨hr.1.le, hr.2⟩)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht] at h
  exact h

end RieszChaos.ProofsB
