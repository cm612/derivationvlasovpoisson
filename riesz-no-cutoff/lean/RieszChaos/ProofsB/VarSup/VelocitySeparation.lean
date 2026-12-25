module

public import RieszChaos.Setting.Linearised

@[expose] public section

namespace RieszChaos.ProofsB

open Set

private theorem varSup_phaseDist_le (z w : Phase) : phaseDist z w ≤ 2 * ‖z - w‖ := by
  let u := z - w
  change Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ≤ 2 * ‖u‖
  have h₁ : ‖u.1‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖u.2‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [← Real.sqrt_sq (show 0 ≤ 2 * ‖u‖ by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith [pow_le_pow_left₀ (norm_nonneg u.1) h₁ 2, pow_le_pow_left₀ (norm_nonneg u.2) h₂ 2]

set_option maxHeartbeats 350000 in
/-- Nearby Vlasov characteristics with a common starting position separate at
a rate proportional to their initial velocity gap. -/
theorem varSup_velocity_separation {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T ∧ δ ≤ 1 ∧ ∀ s ∈ Set.Icc 0 δ, ∀ t ∈ Set.Icc 0 δ, ∀ y : Pos,
      Measurable (fun v : Pos => (Φ t s (y,v)).1) ∧ ∀ v w : Pos,
        |s-t|/2 * ‖v-w‖ ≤ ‖(Φ t s (y,v)).1 - (Φ t s (y,w)).1‖ := by
  obtain ⟨L, hL, hlip⟩ := hf.field_boundedLipschitz.lipschitz
  let K : ℝ := max 1 (2 * L)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let δ := min T (1 / (4 * K))
  have hδ : 0 < δ := lt_min hf.hT (by positivity)
  have hδT : δ ≤ T := min_le_left _ _
  have hδK : δ * K ≤ 1 / 4 := by
    have H := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp (min_le_right T (1/(4*K)))
    linarith
  have hδ1 : δ ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hK hδ.le
    linarith
  let I := Set.Icc 0 δ
  have hI : I ⊆ profileTimeInterval T := fun _ hx => ⟨hx.1, by linarith [hx.2]⟩
  refine ⟨δ, hδ, hδT, hδ1, fun s hs t ht y => ⟨?_, ?_⟩⟩
  · have hzero : 0 ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
    have hm : Measurable (Φ t s) := by
      have he : Φ t s = Φ t 0 ∘ Φ 0 s := by
        funext z
        exact (hΦ.characteristics.composition t (hI ht) 0 hzero s (hI hs) z).symm
      rw [he]
      exact (hΦ.pushes_measure t (hI ht)).measurable.comp
        (hΦ.pushes_measure_backward s (hI hs)).measurable
    exact measurable_fst.comp (hm.comp (measurable_const.prodMk measurable_id))
  · intro v w
    let D := fun r => Φ r s (y,v) - Φ r s (y,w)
    let A := fun r => vlasovField α f r (Φ r s (y,v)) -
      vlasovField α f r (Φ r s (y,w))
    have hDer (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt D (A r) I r :=
      (((hΦ.characteristics.deriv r (hI hr) s (hI hs) (y,v)).sub
        (hΦ.characteristics.deriv r (hI hr) s (hI hs) (y,w))).mono hI)
    have hAn (r : ℝ) (hr : r ∈ I) : ‖A r‖ ≤ K * ‖D r‖ := by
      have hv : ‖(D r).2‖ ≤ ‖D r‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      change ‖((D r).2, rieszField α f r (Φ r s (y,v)).1 -
        rieszField α f r (Φ r s (y,w)).1)‖ ≤ _
      rw [Prod.norm_def]
      refine max_le (hv.trans ?_) ?_
      · exact le_mul_of_one_le_left (norm_nonneg _) hK
      · calc
          _ ≤ L * phaseDist (Φ r s (y,v)) (Φ r s (y,w)) :=
            hlip r (hI hr) _ _
          _ ≤ L * (2 * ‖D r‖) := mul_le_mul_of_nonneg_left (varSup_phaseDist_le _ _) hL
          _ = (2 * L) * ‖D r‖ := by ring
          _ ≤ K * ‖D r‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    have hcont : ContinuousOn (fun r => ‖D r‖) I :=
      (fun r hr => (hDer r hr).continuousWithinAt.norm)
    obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨s, hs⟩ hcont
    let M := ‖D u‖
    have hM (r : ℝ) (hr : r ∈ I) : ‖D r‖ ≤ M := hmax hr
    have hSpan (r : ℝ) (hr : r ∈ I) : ‖r - s‖ ≤ δ := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hr.1,hr.2,hs.1,hs.2]
    have hmove (r : ℝ) (hr : r ∈ I) : ‖D r - D s‖ ≤ (K * M) * ‖r-s‖ :=
      (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le hDer
        (fun r hr => (hAn r hr).trans (mul_le_mul_of_nonneg_left (hM r hr) hK₀.le)) hs hr
    have hDs : D s = (0, v-w) := by
      unfold D
      rw [hΦ.characteristics.identity s (hI hs), hΦ.characteristics.identity s (hI hs)]
      simp
    have hDn : ‖D s‖ = ‖v-w‖ := by rw [hDs, Prod.norm_def]; simp
    have hquarter (r : ℝ) (hr : r ∈ I) : ‖D r - D s‖ ≤ M / 4 := by
      calc
        _ ≤ (K * M) * ‖r-s‖ := hmove r hr
        _ ≤ (K * M) * δ := mul_le_mul_of_nonneg_left (hSpan r hr) (by unfold M; positivity)
        _ = (δ * K) * M := by ring
        _ ≤ M/4 := (mul_le_mul_of_nonneg_right hδK (norm_nonneg _)).trans_eq (by ring)
    have hMbound : M ≤ 2 * ‖v-w‖ := by
      have H : M ≤ ‖D u - D s‖ + ‖D s‖ := by
        simpa using norm_add_le (D u - D s) (D s)
      linarith [hquarter u hu, norm_nonneg (v-w)]
    have hvel (r : ℝ) (hr : r ∈ I) : ‖(D r).2 - (v-w)‖ ≤ ‖v-w‖ / 2 := by
      have H : ‖(D r - D s).2‖ ≤ ‖D r - D s‖ := by
        rw [Prod.norm_def]
        exact le_max_right _ _
      have he : (D s).2 = v-w := by rw [hDs]
      rw [← he, ← Prod.snd_sub]
      have hb : ‖(D r - D s).2‖ ≤ ‖v-w‖ / 2 := by linarith [hquarter r hr]
      simpa only [he] using hb
    let P := fun r : ℝ => (D r).1 - (r-s) • (v-w)
    have hP (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt P ((D r).2 - (v-w)) I r := by
      have H := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r (hDer r hr)
      have H' : HasDerivWithinAt (fun q : ℝ => (D q).1) (D r).2 I r := H
      have hs' := (hasDerivWithinAt_id (s := I) (x := r)).sub_const s
      exact H'.sub (by simpa using hs'.smul_const (v-w))
    have hPdiff := (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le hP hvel hs ht
    have hPs : P s = 0 := by simp [P, hDs]
    rw [hPs, sub_zero, Real.norm_eq_abs] at hPdiff
    have htri : |t-s| * ‖v-w‖ ≤ ‖(D t).1‖ + ‖P t‖ := by
      have H := norm_add_le (D t).1 (-P t)
      have he : (D t).1 + -P t = (t-s) • (v-w) := by unfold P; abel
      rw [he, norm_smul, Real.norm_eq_abs, norm_neg] at H
      exact H
    rw [abs_sub_comm s t]
    change |t-s|/2 * ‖v-w‖ ≤ ‖(D t).1‖
    linarith

end RieszChaos.ProofsB
