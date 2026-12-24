module
public import RepulsiveChaos.Restart.Repeated.Slice
public import RepulsiveChaos.Restart.Repeated.Fubini

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Joint continuity of `(u, z') ↦ φ (τ u) t z'` for a continuous reparametrisation `τ` whose
values stay in `[lo, hi] ⊂ paddedWindow`. -/
lemma flow_tau_joint {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {lo hi t : ℝ} {τ : ℝ → ℝ} (hτ : Continuous τ)
    (hlo : lo ∈ paddedWindow T pad) (hhi : hi ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad)
    (hI : ∀ u, lo ≤ τ u ∧ τ u ≤ hi) :
    Continuous (fun p : ℝ × Phase => φ (τ p.1) t p.2) := by
  have hF := hφ.joint_continuous
  have hG : Continuous (fun p : ℝ × Phase => ((τ p.1, t, p.2) : ℝ × ℝ × Phase)) :=
    (hτ.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
  refine hF.comp_continuous hG ?_
  intro p
  refine ⟨⟨lt_of_lt_of_le hlo.1 (hI p.1).1, lt_of_le_of_lt (hI p.1).2 hhi.2⟩, ht, mem_univ _⟩

/-- The clamped integrand of the singular weight: on `[a, b]` the clamp is the identity. -/
noncomputable def kerK (φ : ℝ → ℝ → Phase → Phase) (ε a b t : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  (ε + ‖(φ (max a (min b u)) t z).1 - (φ (max a (min b u)) t z').1‖)^(-2:ℝ)

lemma kerK_eq_of_mem {φ : ℝ → ℝ → Phase → Phase} {ε a b t : ℝ} {z z' : Phase} {u : ℝ}
    (hu : u ∈ Icc a b) : kerK φ ε a b t z z' u =
      (ε + ‖(φ u t z).1 - (φ u t z').1‖)^(-2:ℝ) := by
  simp only [kerK, min_eq_right hu.2, max_eq_right hu.1]

lemma kerK_nonneg {φ : ℝ → ℝ → Phase → Phase} {ε a b t : ℝ} (hε : 0 < ε) (z z' : Phase) (u : ℝ) :
    0 ≤ kerK φ ε a b t z z' u :=
  Real.rpow_nonneg (by linarith [norm_nonneg ((φ (max a (min b u)) t z).1 - (φ (max a (min b u)) t z').1)]) _

lemma kerK_le {φ : ℝ → ℝ → Phase → Phase} {ε a b t : ℝ} (hε : 0 < ε) (z z' : Phase) (u : ℝ) :
    kerK φ ε a b t z z' u ≤ ε^(-2:ℝ) := by
  unfold kerK
  exact Real.rpow_le_rpow_of_nonpos hε (by linarith [norm_nonneg ((φ (max a (min b u)) t z).1 - (φ (max a (min b u)) t z').1)]) (by norm_num)

/-- Measurability of the clamped kernel in `(u, z')`, for fixed first mark `z`. -/
lemma kerK_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {ε a b t : ℝ} (ha : a ∈ paddedWindow T pad)
    (hb : b ∈ paddedWindow T pad) (ht : t ∈ paddedWindow T pad) (hab : a ≤ b) (z : Phase) :
    Measurable (fun p : ℝ × Phase => kerK φ ε a b t z p.2 p.1) := by
  set τ : ℝ → ℝ := fun u => max a (min b u) with hτdef
  have hτc : Continuous τ := continuous_const.max (continuous_const.min continuous_id)
  have hτI : ∀ u, a ≤ τ u ∧ τ u ≤ b := fun u =>
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hJ : Continuous (fun p : ℝ × Phase => φ (τ p.1) t p.2) :=
    flow_tau_joint hφ hτc ha hb ht hτI
  have hX : Continuous (fun u : ℝ => (φ (τ u) t z).1) :=
    continuous_fst.comp ((flow_tau_joint hφ hτc ha hb ht hτI).comp
      (continuous_id.prodMk continuous_const))
  have hXp : Continuous (fun p : ℝ × Phase => (φ (τ p.1) t z).1) :=
    hX.comp continuous_fst
  have hYp : Continuous (fun p : ℝ × Phase => (φ (τ p.1) t p.2).1) :=
    continuous_fst.comp hJ
  have hnorm : Measurable (fun p : ℝ × Phase => ‖(φ (τ p.1) t z).1 - (φ (τ p.1) t p.2).1‖) :=
    ((hXp.sub hYp).norm).measurable
  exact (measurable_const.add hnorm).pow_const _

/-- Mean of the clamped singular kernel over the past interval: `∫_z' ∫_{[a,b]} (ε+|rel_u|)^{-2} ≤ (b-a)(2V+1)`. -/
lemma K_slice_mean_le {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {ε a b : ℝ} (hε : 0 < ε) (ha : a ∈ paddedWindow T pad) (hb : b ∈ paddedWindow T pad)
    (hab : a ≤ b) (z : Phase) :
    ∫ z', (∫ u in Icc a b, kerK φ ε a b b z z' u) ∂(markLaw f b) ≤
      (b-a) * (2 * visitK Cd cd 1 + 1) := by
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b hb).1
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hG := kerK_meas (ε := ε) hφ.1 ha hb hb hab z
  have hswap : ∫ z', (∫ u in Icc a b, kerK φ ε a b b z z' u) ∂(markLaw f b) =
      ∫ u in Icc a b, ∫ z', kerK φ ε a b b z z' u ∂(markLaw f b) :=
    integral_swap_bdd a b (markLaw f b) (fun p => kerK φ ε a b b z p.2 p.1) hG (ε^(-2:ℝ))
      (fun p => by
        rw [abs_of_nonneg (kerK_nonneg hε _ _ _)]
        exact kerK_le hε _ _ _)
  rw [hswap]
  have hper : ∀ u ∈ Icc a b, ∫ z', kerK φ ε a b b z z' u ∂(markLaw f b) ≤ 2 * visitK Cd cd 1 + 1 := by
    intro u hu
    have hu' : u ∈ paddedWindow T pad :=
      ⟨lt_of_lt_of_le ha.1 hu.1, lt_of_le_of_lt hu.2 hb.2⟩
    have hfun : (fun z' => kerK φ ε a b b z z' u) =
        fun z' => (ε + ‖(φ u b z).1 - (φ u b z').1‖)^(-2:ℝ) :=
      funext fun z' => kerK_eq_of_mem hu
    rw [hfun]
    exact slice_inv_sq_bound hf hφ hb hu' z hε
  calc ∫ u in Icc a b, ∫ z', kerK φ ε a b b z z' u ∂(markLaw f b)
      ≤ ∫ _u in Icc a b, (2 * visitK Cd cd 1 + 1) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun u => integral_nonneg fun z' => kerK_nonneg hε _ _ _)
          (integrable_const _)
          ((ae_restrict_mem measurableSet_Icc).mono fun u hu => hper u hu)
    _ = (b-a) * (2 * visitK Cd cd 1 + 1) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        simp only [smul_eq_mul]

/-- Visit indicator along the lag, clamped to `[b, b+M]`. -/
noncomputable def jInd (φ : ℝ → ℝ → Phase → Phase) (b M ball r : ℝ) (z z' : Phase) (u' : ℝ) : ℝ :=
  if ‖(φ (max b (min (b+M) (b+u'))) b z).1 - (φ (max b (min (b+M) (b+u'))) b z').1‖ ≤ ball * r
  then 1 else 0

lemma jInd_eq_of_mem {φ : ℝ → ℝ → Phase → Phase} {b M ball r : ℝ} {z z' : Phase} {u' : ℝ}
    (hu : u' ∈ Icc 0 M) : jInd φ b M ball r z z' u' =
      if ‖(φ (b+u') b z).1 - (φ (b+u') b z').1‖ ≤ ball * r then 1 else 0 := by
  simp only [jInd, min_eq_right (by linarith [hu.2] : b+u' ≤ b+M), max_eq_right (by linarith [hu.1] : b ≤ b+u')]

lemma jInd_nonneg {φ : ℝ → ℝ → Phase → Phase} {b M ball r : ℝ} (z z' : Phase) (u' : ℝ) :
    0 ≤ jInd φ b M ball r z z' u' := by
  unfold jInd; split_ifs <;> norm_num

lemma jInd_le_one {φ : ℝ → ℝ → Phase → Phase} {b M ball r : ℝ} (z z' : Phase) (u' : ℝ) :
    |jInd φ b M ball r z z' u'| ≤ 1 := by
  unfold jInd; split_ifs <;> norm_num

/-- Joint measurability of the clamped visit indicator in `(u', z')`. -/
lemma jInd_meas {T pad : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hφ : ReferenceFlow T pad f φ) {b M ball r : ℝ} (hb : b ∈ paddedWindow T pad)
    (hbM : b + M ∈ paddedWindow T pad) (hbM' : b ≤ b + M) (z : Phase) :
    Measurable (fun p : ℝ × Phase => jInd φ b M ball r z p.2 p.1) := by
  set τ : ℝ → ℝ := fun u' => max b (min (b+M) (b+u')) with hτdef
  have hτc : Continuous τ :=
    continuous_const.max (continuous_const.min (continuous_const.add continuous_id))
  have hτI : ∀ u', b ≤ τ u' ∧ τ u' ≤ b + M := fun u' =>
    ⟨le_max_left _ _, max_le hbM' (min_le_left _ _)⟩
  have hJ : Continuous (fun p : ℝ × Phase => φ (τ p.1) b p.2) :=
    flow_tau_joint hφ hτc hb hbM hb hτI
  have hX : Continuous (fun u' : ℝ => (φ (τ u') b z).1) :=
    continuous_fst.comp ((flow_tau_joint hφ hτc hb hbM hb hτI).comp
      (continuous_id.prodMk continuous_const))
  have hXp : Continuous (fun p : ℝ × Phase => (φ (τ p.1) b z).1) := hX.comp continuous_fst
  have hYp : Continuous (fun p : ℝ × Phase => (φ (τ p.1) b p.2).1) := continuous_fst.comp hJ
  have hS : MeasurableSet {p : ℝ × Phase | ‖(φ (τ p.1) b z).1 - (φ (τ p.1) b p.2).1‖ ≤ ball * r} :=
    measurableSet_le ((hXp.sub hYp).norm).measurable measurable_const
  exact Measurable.ite hS measurable_const measurable_const

/-- Mean of the lagged visit indicator: `∫_z' ∫_{[ls,L]} 1[|rel_{b+u'}| ≤ ball r] ≤ (L-ls) V r³`. -/
lemma J_slice_mean_le {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : RepulsiveData T pad Cd cd f) (hφ : TransportsReference T pad f φ)
    {b M ball r ls L : ℝ} (hball : 0 < ball) (hr : 0 < r) (hb : b ∈ paddedWindow T pad)
    (hbM : b + M ∈ paddedWindow T pad) (hls : 0 ≤ ls) (hL : L ≤ M) (hsl : ls ≤ L) (z : Phase) :
    ∫ z', (∫ u' in Icc ls L, jInd φ b M ball r z z' u') ∂(markLaw f b) ≤
      (L-ls) * (visitK Cd cd ball * r^3) := by
  haveI : IsProbabilityMeasure (markLaw f b) := (markLaw_facts hf b hb).1
  haveI : IsFiniteMeasure (volume.restrict (Icc ls L)) := ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hM0 : 0 ≤ M := by linarith [hls, hL]
  have hG := jInd_meas (ball := ball) (r := r) hφ.1 hb hbM (by linarith) z
  have hswap : ∫ z', (∫ u' in Icc ls L, jInd φ b M ball r z z' u') ∂(markLaw f b) =
      ∫ u' in Icc ls L, ∫ z', jInd φ b M ball r z z' u' ∂(markLaw f b) :=
    integral_swap_bdd ls L (markLaw f b) (fun p => jInd φ b M ball r z p.2 p.1) hG 1
      (fun p => jInd_le_one z p.2 p.1)
  rw [hswap]
  have hper : ∀ u' ∈ Icc ls L, ∫ z', jInd φ b M ball r z z' u' ∂(markLaw f b) ≤
      visitK Cd cd ball * r^3 := by
    intro u' hu
    have hu0 : u' ∈ Icc 0 M := ⟨le_trans hls hu.1, le_trans hu.2 hL⟩
    have hbu' : b + u' ∈ paddedWindow T pad :=
      ⟨lt_of_lt_of_le hb.1 (by linarith [hu0.1]), lt_of_le_of_lt (by linarith [hu0.2]) hbM.2⟩
    have hfun : (fun z' => jInd φ b M ball r z z' u') =
        fun z' => ({z'' : Phase | ‖(φ (b+u') b z).1 - (φ (b+u') b z'').1‖ ≤ ball * r}).indicator 1 z' := by
      funext z'
      rw [jInd_eq_of_mem hu0]
      simp only [Set.indicator_apply, mem_setOf_eq, Pi.one_apply]
    have hSm : MeasurableSet {z'' : Phase | ‖(φ (b+u') b z).1 - (φ (b+u') b z'').1‖ ≤ ball * r} :=
      measurableSet_le ((continuous_const.sub (continuous_fst.comp
        (flow_slice_continuous hφ.1 hbu' hb))).norm).measurable measurable_const
    rw [hfun, integral_indicator_one hSm]
    exact visit_set_mass hf hφ hb hbu' ball r hball hr z
  calc ∫ u' in Icc ls L, ∫ z', jInd φ b M ball r z z' u' ∂(markLaw f b)
      ≤ ∫ _u' in Icc ls L, (visitK Cd cd ball * r^3) :=
        integral_mono_of_nonneg
          (ae_of_all _ fun u' => integral_nonneg fun z' => jInd_nonneg z z' u')
          (integrable_const _)
          ((ae_restrict_mem measurableSet_Icc).mono fun u' hu => hper u' hu)
    _ = (L-ls) * (visitK Cd cd ball * r^3) := by
        rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
        simp only [smul_eq_mul]

end RepulsiveChaos
