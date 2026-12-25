module

public import RieszChaos.Setting.Linearised

@[expose] public section

namespace RieszChaos.ProofsB

open Set

private theorem dense_phaseDist_le (z w : Phase) : phaseDist z w ≤ 2 * ‖z - w‖ := by
  let u := z - w
  change Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ≤ 2 * ‖u‖
  have h₁ : ‖u.1‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖u.2‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [← Real.sqrt_sq (show 0 ≤ 2 * ‖u‖ by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith [pow_le_pow_left₀ (norm_nonneg u.1) h₁ 2, pow_le_pow_left₀ (norm_nonneg u.2) h₂ 2]

noncomputable def denseFrameHorizon (T L : ℝ) : ℝ := min T (1 / (16 * max 1 (2*L)))

set_option maxHeartbeats 350000 in
/-- A common Lipschitz bound gives an explicit common interval and a
small free-transport error for any two characteristics. -/
theorem dense_frame_relative_position_error_on {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T)
    (hId : ∀ s ∈ Icc 0 T, ∀ z : Phase, Φ s s z = z)
    (hDeriv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ z : Phase,
      HasDerivWithinAt (fun r : ℝ => Φ r s z)
        (vlasovField α f t (Φ t s z)) (Icc 0 T) t)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ Icc 0 T, ∀ z z' : Phase,
      ‖rieszField α f t z.1-rieszField α f t z'.1‖ ≤ L*phaseDist z z') :
    let δ := denseFrameHorizon T L
    0 < δ ∧ δ ≤ T ∧ δ ≤ 1 ∧
      ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, ∀ x y v w : Pos,
        ‖(Φ t s (x,v)).1 - (Φ t s (y,w)).1 - ((x-y)+(t-s) • (v-w))‖ ≤
          |t-s| * max ‖x-y‖ ‖v-w‖ / 8 := by
  let K : ℝ := max 1 (2 * L)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let δ := min T (1 / (16 * K))
  have hδ : 0 < δ := lt_min hT (by positivity)
  have hδT : δ ≤ T := min_le_left _ _
  have hδK : δ * K ≤ 1 / 16 := by
    have H := (le_div_iff₀ (show 0 < 16 * K by positivity)).mp (min_le_right T (1/(16*K)))
    linarith
  have hδ1 : δ ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hK hδ.le
    linarith
  let I := Icc 0 δ
  have hI : I ⊆ Icc 0 T := Icc_subset_Icc_right hδT
  change 0 < δ ∧ δ ≤ T ∧ δ ≤ 1 ∧ _
  refine ⟨hδ,hδT,hδ1,?_⟩
  intro s hs t ht x y v w
  change s ∈ I at hs
  change t ∈ I at ht
  let D := fun r => Φ r s (x,v) - Φ r s (y,w)
  let A := fun r => vlasovField α f r (Φ r s (x,v)) -
    vlasovField α f r (Φ r s (y,w))
  have hDer (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt D (A r) I r :=
    (((hDeriv r (hI hr) s (hI hs) (x,v)).sub
      (hDeriv r (hI hr) s (hI hs) (y,w))).mono hI)
  have hAn (r : ℝ) (hr : r ∈ I) : ‖A r‖ ≤ K * ‖D r‖ := by
    have hv : ‖(D r).2‖ ≤ ‖D r‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    change ‖((D r).2, rieszField α f r (Φ r s (x,v)).1 -
      rieszField α f r (Φ r s (y,w)).1)‖ ≤ _
    rw [Prod.norm_def]
    refine max_le (hv.trans ?_) ?_
    · exact le_mul_of_one_le_left (norm_nonneg _) hK
    · calc
        _ ≤ L * phaseDist (Φ r s (x,v)) (Φ r s (y,w)) :=
          hlip r (hI hr) _ _
        _ ≤ L * (2 * ‖D r‖) := mul_le_mul_of_nonneg_left (dense_phaseDist_le _ _) hL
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
  have hDs : D s = (x-y, v-w) := by
    unfold D
    rw [hId s (hI hs), hId s (hI hs)]
    rfl
  have hDn : ‖D s‖ = max ‖x-y‖ ‖v-w‖ := by rw [hDs,Prod.norm_def]
  have hsmall (r : ℝ) (hr : r ∈ I) : ‖D r - D s‖ ≤ M/16 := by
    calc
      _ ≤ (K*M)*‖r-s‖ := hmove r hr
      _ ≤ (K*M)*δ := mul_le_mul_of_nonneg_left (hSpan r hr) (by unfold M; positivity)
      _ = (δ*K)*M := by ring
      _ ≤ M/16 := (mul_le_mul_of_nonneg_right hδK (norm_nonneg _)).trans_eq (by ring)
  have hMbound : M ≤ 2 * ‖D s‖ := by
    have H : M ≤ ‖D u-D s‖+‖D s‖ := by simpa using norm_add_le (D u-D s) (D s)
    linarith [hsmall u hu, norm_nonneg (D s)]
  have hvel (r : ℝ) (hr : r ∈ I) : ‖(D r).2 - (v-w)‖ ≤ ‖D s‖/8 := by
    have H : ‖(D r - D s).2‖ ≤ ‖D r - D s‖ := by
      rw [Prod.norm_def]
      exact le_max_right _ _
    have he : (D s).2 = v-w := by rw [hDs]
    rw [← he, ← Prod.snd_sub]
    linarith [hsmall r hr]
  let P := fun r : ℝ => (D r).1 - ((x-y)+(r-s) • (v-w))
  have hP (r : ℝ) (hr : r ∈ I) : HasDerivWithinAt P ((D r).2 - (v-w)) I r := by
    have H := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt r (hDer r hr)
    have H' : HasDerivWithinAt (fun q : ℝ => (D q).1) (D r).2 I r := H
    have hs' := (hasDerivWithinAt_id (s := I) (x := r)).sub_const s
    exact H'.sub (by simpa using (hs'.smul_const (v-w)).const_add (x-y))
  have hPdiff := (convex_Icc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le hP hvel hs ht
  have hPs : P s = 0 := by simp [P,hDs]
  rw [hPs, sub_zero, Real.norm_eq_abs,hDn] at hPdiff
  exact hPdiff.trans_eq (by ring)

theorem dense_frame_relative_position_error_uniform {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hT : 0 < T) (hΦ : IsVlasovFrame α T f Φ)
    (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖rieszField α f t z.1-rieszField α f t z'.1‖ ≤ L*phaseDist z z') :
    let δ := denseFrameHorizon T L
    0 < δ ∧ δ ≤ T ∧ δ ≤ 1 ∧
      ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, ∀ x y v w : Pos,
        ‖(Φ t s (x,v)).1 - (Φ t s (y,w)).1 - ((x-y)+(t-s) • (v-w))‖ ≤
          |t-s| * max ‖x-y‖ ‖v-w‖ / 8 := by
  have hs : Icc 0 T ⊆ profileTimeInterval T := fun _ hx => ⟨hx.1,by linarith [hx.2]⟩
  exact dense_frame_relative_position_error_on hT
    (fun s h=>hΦ.characteristics.identity s (hs h))
    (fun t ht s hₛ z=>(hΦ.characteristics.deriv t (hs ht) s (hs hₛ) z).mono hs)
    L hL (fun t ht=>hlip t (hs ht))

theorem dense_frame_relative_position_error {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T ∧ δ ≤ 1 ∧
      ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, ∀ x y v w : Pos,
        ‖(Φ t s (x,v)).1 - (Φ t s (y,w)).1 - ((x-y)+(t-s) • (v-w))‖ ≤
          |t-s| * max ‖x-y‖ ‖v-w‖ / 8 := by
  obtain ⟨L,hL,hLip⟩ := hf.field_boundedLipschitz.lipschitz
  exact ⟨denseFrameHorizon T L, dense_frame_relative_position_error_uniform hf.hT hΦ L hL hLip⟩

end RieszChaos.ProofsB
