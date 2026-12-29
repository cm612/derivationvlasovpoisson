module

public import RieszChaos.ProofsB.VarSup.Physical
public import RieszChaos.ProofsB.VarSup.DecayEnvelope
public import RieszChaos.ProofsB.VarSup.LocalMeas

/-! # Two-edge bounds on a local interval with common decay and Lipschitz bounds -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Function Set
open scoped ENNReal

private theorem varSup_local_phaseDist_le (z w : Phase) : phaseDist z w ≤ 2 * ‖z - w‖ := by
  let u := z - w
  change Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) ≤ 2 * ‖u‖
  have h₁ : ‖u.1‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖u.2‖ ≤ ‖u‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rw [← Real.sqrt_sq (show 0 ≤ 2 * ‖u‖ by positivity)]
  apply Real.sqrt_le_sqrt
  nlinarith [pow_le_pow_left₀ (norm_nonneg u.1) h₁ 2, pow_le_pow_left₀ (norm_nonneg u.2) h₂ 2]

set_option maxHeartbeats 350000 in
private theorem varSup_local_velocity {α T : ℝ} (hT : 0 < T + 1) (L : ℝ) (hL : 0 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ T + 1 ∧ δ ≤ 1 ∧
      ∀ {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase},
        IsVlasovFrame α T f Φ →
        (∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
          ‖rieszField α f s (position x) - rieszField α f s (position y)‖ ≤ L * phaseDist x y) →
        ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, ∀ y v w : Pos,
          |s-t|/2 * ‖v-w‖ ≤ ‖(Φ t s (y,v)).1 - (Φ t s (y,w)).1‖ := by
  let K : ℝ := max 1 (2 * L)
  have hK : 1 ≤ K := le_max_left _ _
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let δ := min (T + 1) (1 / (4 * K))
  have hδ : 0 < δ := lt_min hT (by positivity)
  have hδT : δ ≤ T + 1 := min_le_left _ _
  have hδK : δ * K ≤ 1 / 4 := by
    have H := (le_div_iff₀ (show 0 < 4 * K by positivity)).mp (min_le_right (T + 1) (1 / (4 * K)))
    linarith
  have hδ1 : δ ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left hK hδ.le
    linarith
  let I := Set.Icc 0 δ
  have hI : I ⊆ profileTimeInterval T := fun _ hx => ⟨hx.1, hx.2.trans hδT⟩
  refine ⟨δ, hδ, hδT, hδ1, ?_⟩
  intro f Φ hΦ hlip s hs t ht y v w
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
        _ ≤ L * (2 * ‖D r‖) := mul_le_mul_of_nonneg_left (varSup_local_phaseDist_le _ _) hL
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

section
variable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

private theorem varSup_local_frame_lintegral (hΦ : IsVlasovFrame α T f Φ) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) (G : Phase → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ z, G (Φ s 0 z) ∂vlasovMeasure f 0) = ∫⁻ z, G z ∂vlasovMeasure f s := by
  have hp := hΦ.pushes_measure s hs
  rw [← lintegral_map hG hp.measurable, hp.map_eq]

end

set_option maxHeartbeats 480000 in
/-- The row and two-edge bounds are uniform on a short interval for frames
with common field Lipschitz and density decay bounds. -/
theorem varSup_local_rows {α T : ℝ} (hα : 2 < α ∧ α < 3) (hT : 0 < T + 1)
    (L C : ℝ) (hL : 0 ≤ L) (hC : 0 ≤ C) :
    ∃ δ ∈ Ioc 0 (T + 1), ∃ R : ℝ≥0∞, R < ⊤ ∧
      ∀ {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase},
        (∀ s ∈ profileTimeInterval T, ∀ z, 0 < f s z) → IsVlasovFrame α T f Φ →
        (∀ s ∈ profileTimeInterval T, ∀ x y : Phase,
          ‖rieszField α f s (position x) - rieszField α f s (position y)‖ ≤ L * phaseDist x y) →
        (∀ s ∈ profileTimeInterval T, ∀ z, japaneseBracket z ^ 8 * ‖f s z‖ ≤ C) →
        ∀ r ∈ Icc 0 δ, VarSupRows (vlasovMeasure f 0) (varSupFrameKernel α T Φ) α r R := by
  obtain ⟨δ,hδ,hδT,h1,hsep⟩ := varSup_local_velocity (α:=α) hT L hL
  obtain ⟨D,g,hD,hg,hg1,hgm,hen⟩ := varSup_decay_envelope C hC
  obtain ⟨R,hR,hpos,hb⟩ := varSup_physical_bound α hα hD g hg hg1 hgm
  refine ⟨δ,⟨hδ,hδT⟩,R,hR,?_⟩
  intro f Φ hf hΦ hlip hdecay r hr
  have hen' (s : ℝ) (hs : s ∈ profileTimeInterval T) := hen (f s) (hf s hs) (hdecay s hs)
  have hδ' {s} (hs : s ∈ Icc 0 r) : s ∈ Icc 0 δ := ⟨hs.1, hs.2.trans hr.2⟩
  have hi {s} (hs : s ∈ Icc 0 r) : s ∈ profileTimeInterval T :=
    ⟨hs.1, (hδ' hs).2.trans hδT⟩
  have symm (s : ℝ) (x y : Phase) :
      varSupFrameKernel α T Φ s x y = varSupFrameKernel α T Φ s y x := by
    unfold varSupFrameKernel varSupSing
    rw [norm_sub_rev]
  have hm (x : Pos) : Measurable (varSupSing α x) := by
    unfold varSupSing
    exact measurable_const.add ((continuous_const.sub continuous_id).norm.measurable.pow_const (-α)).ennreal_ofReal
  refine ⟨varSup_local_frame_meas hT.le hΦ,symm,?_,?_⟩
  · intro s hs x
    simp_rw [varSupFrameKernel_eq (hi hs)]
    exact (varSup_local_frame_lintegral hΦ (hi hs) (fun z => varSupSing α (Φ s 0 x).1 z.1)
      ((hm (Φ s 0 x).1).comp measurable_fst)).le.trans ((hb f s (hen' s (hi hs))).1 _)
  · intro s hs t ht x w
    by_cases he : s = t
    · rw [varSupWeight, he, sub_self, abs_zero, ENNReal.ofReal_zero,
        ENNReal.zero_rpow_of_neg (by linarith [hα.1]), ENNReal.mul_top hpos.ne']
      exact le_top
    have h0 : (0 : ℝ) ∈ profileTimeInterval T := hi (left_mem_Icc.mpr hr.1)
    have hY : Measurable (fun z => (Φ t s z).1) := by
      have hts : Φ t s = (Φ t 0) ∘ (Φ 0 s) :=
        funext fun z => (hΦ.characteristics.composition t (hi ht) 0 h0 s (hi hs) z).symm
      rw [hts]
      exact ((hΦ.pushes_measure t (hi ht)).measurable.comp
        (hΦ.pushes_measure_backward s (hi hs)).measurable).fst
    have hd : |s-t| ≤ 1 := abs_le.mpr (by constructor <;> linarith [hs.1, hs.2, ht.1, ht.2, hr.2])
    have hu := (hb f s (hen' s (hi hs))).2 |s-t| (abs_pos.mpr (sub_ne_zero.mpr he)) hd
      _ hY (hsep hΦ hlip s (hδ' hs) t (hδ' ht)) (Φ s 0 x).1 (Φ t 0 w).1
    refine le_trans ?_ hu
    have hiG : Measurable (fun z : Phase =>
        varSupSing α (Φ s 0 x).1 z.1 * varSupSing α (Φ t 0 w).1 (Φ t s z).1) :=
      ((hm (Φ s 0 x).1).comp measurable_fst).mul ((hm (Φ t 0 w).1).comp hY)
    rw [← varSup_local_frame_lintegral hΦ (hi hs) _ hiG]
    exact lintegral_mono fun z => by
      rw [symm t z w, varSupFrameKernel_eq (hi hs), varSupFrameKernel_eq (hi ht),
        hΦ.characteristics.composition t (hi ht) s (hi hs) 0 h0 z]

end RieszChaos.ProofsB
