module

public import ChaosF.Section7.Proofs.TwoVisit
public import ChaosF.Section7.Proofs.TwoVisitOverlapKernel

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set
open RepulsiveChaos (paddedWindow markLaw spatialBallConstant spatialBallConstant_pos markLaw_facts)
open scoped ENNReal

theorem overlap_visit_proof (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ (s a b : ℝ), 0 ≤ a → a < b → b ≤ T → b - a ≤ 1 / C → (s = a ∨ s = b) → ∀ (w₁ w₂ : Phase) (v w y : ℝ), 0 < v → 0 < y → v ≤ (b - a) * w → w ≤ 1 →
      ∫⁻ t' in Icc a b, RepulsiveChaos.markLaw E.f s {ζ | (∃ t ∈ Icc a b, ‖(E.φ t s ζ - E.φ t s w₁).1‖ ≤ v ∧ ‖(E.φ t s ζ - E.φ t s w₁).2‖ ≤ w) ∧ ‖(E.φ t' s ζ - E.φ t' s w₂).1‖ ≤ y} ≤
        ENNReal.ofReal (C * (w / v * min y v ^ 3 * ((b - a) * w ^ 2 * max y v))) := by
  let D := 32768 * |Cf| * spatialBallConstant^2
  let C := 1 + 4 * |Cf| + 324*D
  have hball := spatialBallConstant_pos
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC0 : 0 < C := by dsimp [C]; positivity
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [abs_nonneg Cf]
  have hC2 : 4 * |Cf| ≤ C := by dsimp [C]; linarith
  have hC3 : 324*D ≤ C := by dsimp [C]; linarith [abs_nonneg Cf]
  refine ⟨C,hC0,?_⟩
  intro E hE hET s a b ha hab hb hshort hs z₁ z₂ v w y hv hy hvw hw₁
  have hf := hE.data.toRepulsive
  have hφ := hE.flow
  have hCf : 0 < Cf := hf.C_pos
  have hpad : 0 < pad := hf.pad_pos
  have hb' : b ≤ E.T := hET ▸ hb
  have hI : Icc a b ⊆ paddedWindow E.T pad := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hs' : s ∈ Icc a b := by rcases hs with rfl | rfl <;> constructor <;> linarith
  have hsI := hI hs'
  obtain ⟨φD, hφD, hDflow⟩ := RepulsiveChaos.referenceFlow_exists hf
  have hm (t : ℝ) (ht : t ∈ paddedWindow E.T pad) (q : ℝ)
      (hq : q ∈ paddedWindow E.T pad) : (markLaw E.f t).map (E.φ q t) = markLaw E.f q := by
    rw [ChaosF.Proofs.lk_ct_eq_reference hf hφ hφD hq ht]
    exact (hDflow q hq t ht).2
  haveI : IsProbabilityMeasure (markLaw E.f s) := (markLaw_facts hf s hsI).1
  let L := b-a
  have hL0 : 0 < L := sub_pos.mpr hab
  have hL1 : L ≤ 1 := by
    apply (show L ≤ 1 / C from hshort).trans
    rw [div_le_one hC0]
    exact hC1
  have hLC : L*C ≤ 1 := (le_div_iff₀ hC0).mp hshort
  have hsmall : Cf*L^2 ≤ 1/4 := by
    have hh := mul_le_mul_of_nonneg_right hC2 hL0.le
    have hs' := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ Cf*L by positivity)
    rw [abs_of_pos hCf] at hh
    nlinarith
  have hw : 0 < w := by
    by_contra! h
    exact hv.not_ge (hvw.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hab.le) h))
  have hδ : v/w ≤ L := (div_le_iff₀ hw).mpr hvw
  let τ (t : ℝ) := max a (min b t)
  have hτI (t : ℝ) : τ t ∈ Icc a b := ⟨le_max_left _ _,max_le hab.le (min_le_left _ _)⟩
  have hτeq (t : ℝ) (ht : t ∈ Icc a b) : τ t = t := by simp [τ, min_eq_right ht.2, max_eq_right ht.1]
  have hcτ : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hc := visit_flow_continuous_on_clock hφ hsI τ hcτ (fun t => hI (hτI t))
  let B (q : ℝ) : Set Phase := {z | (∃ t ∈ Icc a b,
    ‖(E.φ t s z).1-(E.φ t s z₁).1‖ ≤ v ∧ ‖(E.φ t s z).2-(E.φ t s z₁).2‖ ≤ w) ∧
    ‖(E.φ q s z).1-(E.φ q s z₂).1‖ ≤ y}
  let A (q : ℝ) : Set (Phase × ℝ) := {p |
    ‖(E.φ (τ p.2) s p.1).1-(E.φ (τ p.2) s z₁).1‖ ≤ 3*v ∧
    ‖(E.φ (τ q) s p.1).1-(E.φ (τ q) s z₂).1‖ ≤ y ∧
    ‖(E.φ (τ p.2) s p.1).2-(E.φ (τ p.2) s z₁).2‖ ≤ 2*w ∧
    ‖(E.φ (τ q) s p.1).2-(E.φ (τ q) s z₁).2‖ ≤ 2*w}
  have hA (q : ℝ) : MeasurableSet (A q) := by
    have h₁ : Continuous (fun p : Phase × ℝ => E.φ (τ p.2) s z₁) :=
      hc.comp (continuous_const.prodMk continuous_snd)
    have h₂ : Continuous (fun p : Phase × ℝ => E.φ (τ q) s p.1) :=
      hc.comp (continuous_fst.prodMk continuous_const)
    exact (measurableSet_le (hc.fst.sub h₁.fst).norm.measurable measurable_const).inter
      ((measurableSet_le (h₂.fst.sub continuous_const).norm.measurable measurable_const).inter
      ((measurableSet_le (hc.snd.sub h₁.snd).norm.measurable measurable_const).inter
      (measurableSet_le (h₂.snd.sub continuous_const).norm.measurable measurable_const)))
  have hB (q : ℝ) (hq : q ∈ Icc a b) : ENNReal.ofReal (v/w) * markLaw E.f s (B q) ≤
      ∫⁻ t in Icc a b, markLaw E.f s ((fun z => (z,t)) ⁻¹' A q) := by
    apply visit_occupation_mass (markLaw E.f s) (volume.restrict (Icc a b)) (A q) (hA q)
    intro z hz
    obtain ⟨⟨t,ht,hx,hv'⟩,hqpos⟩ := hz
    have ho := visit_flow_occupation hf hφ hsI hI le_rfl hL0.le hw hvw hsmall z z₁ ht hx hv'
    let J := Icc a b ∩ Icc (t-v/w) (t+v/w)
    have hJ : J ⊆ Icc a b := inter_subset_left
    have hjm := visit_window_volume a b t (v/w) ht (by positivity) hδ
    have hsub : J ⊆ (fun t => (z,t)) ⁻¹' A q := by
      intro p hp
      have hd : |p-t| ≤ v/w := abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
      change (z,p) ∈ A q
      simp only [A, mem_ofPred_eq, hτeq p hp.1, hτeq q hq]
      exact ⟨ho.2 p hp.1 hd, hqpos, ho.1 p hp.1, ho.1 q hq⟩
    exact hjm.trans (by
      have hEq : volume J = (volume.restrict (Icc a b)) J := by
        rw [Measure.restrict_apply' measurableSet_Icc, inter_eq_left.mpr hJ]
      rw [hEq]
      exact measure_mono hsub)
  let m := min (3*v) y
  let R := max (3*v) y
  let K := D*m^3*R^3
  have hm0 : 0 < m := lt_min (by positivity) hy
  have hR0 : 0 < R := hy.trans_le (le_max_right _ _)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hcap' (q : ℝ) (hq : q ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      markLaw E.f s ((fun z => (z,t)) ⁻¹' A q) ≤
        ENNReal.ofReal (K * (R/(2*w)+|q-t|)^(-3:ℝ)) := by
    have hl : |q-t| ≤ L := abs_le.mpr ⟨by dsimp [L]; linarith [ht.2,hq.1],
      by dsimp [L]; linarith [hq.2,ht.1]⟩
    have hs' : Cf*|q-t|^2 ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hl _) hCf.le).trans hsmall
    have he := visit_capped_kernel hf hφ hm hsI (hI ht) (hI hq) hs'
      (E.φ t s z₁).1 (E.φ q s z₂).1 (E.φ t s z₁).2 (E.φ q s z₁).2
      (r:=3*v) (R:=y) (W:=2*w) (by positivity) hy (by positivity)
    simpa only [A, preimage_setOf_eq, hτeq t ht, hτeq q hq, K, D, m, R, abs_of_pos hCf] using he
  have hini : ENNReal.ofReal (v/w) * (∫⁻ q in Icc a b, markLaw E.f s (B q)) ≤
      ∫⁻ q in Icc a b, ∫⁻ t in Icc a b, markLaw E.f s ((fun z => (z,t)) ⁻¹' A q) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
    exact hB q hq
  have hI' := visit_overlap_weighted a b (R/(2*w)) K hab.le (by positivity) hK0
    (fun q t => markLaw E.f s ((fun z => (z,t)) ⁻¹' A q)) hcap'
  have hm' := visit_bound_of_mass (show 0 < v/w by positivity)
    (show 0 ≤ (b-a)*K/(R/(2*w))^2 by positivity) (hini.trans hI')
  refine hm'.trans (ENNReal.ofReal_le_ofReal ?_)
  have hef : (b-a)*K/(R/(2*w))^2/(v/w) = 4*D*(w/v)*m^3*((b-a)*w^2*R) := by
    dsimp [K]
    field_simp
    ring
  rw [hef]
  have hmin : m ≤ 3*min y v := by
    dsimp [m]
    rcases le_total y v with h | h
    · rw [min_eq_left h]
      exact (min_le_right _ _).trans (by linarith)
    · rw [min_eq_right h]
      exact min_le_left _ _
  have hmax : R ≤ 3*max y v := by
    dsimp [R]
    rcases le_total y v with h | h
    · rw [max_eq_right h]
      exact max_le le_rfl (by linarith)
    · rw [max_eq_left h]
      exact max_le (by linarith) (by linarith)
  calc
    _ ≤ 4*D*(w/v)*(3*min y v)^3*((b-a)*w^2*(3*max y v)) := by gcongr
    _ = (324*D)*(w/v*(min y v)^3*((b-a)*w^2*max y v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hC3 (by positivity)

end ChaosF.S7
