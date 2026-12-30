module

public import RieszChaos.ProofsB.Lead.CrsFlow

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology

lemma crs_spatial_diff {T0 : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × Phase → E} (hF : ContDiffOn ℝ 1 F (softTimeInterval T0 ×ˢ (univ : Set Phase)))
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (w : Phase) :
    DifferentiableAt ℝ (fun v : Phase => F (t, v)) w := by
  have h1 : DifferentiableWithinAt ℝ F (softTimeInterval T0 ×ˢ (univ : Set Phase)) (t, w) :=
    hF.differentiableOn (by norm_num) (t, w) ⟨ht, mem_univ _⟩
  have h2 : DifferentiableWithinAt ℝ (fun v : Phase => ((t, v) : ℝ × Phase)) univ w :=
    ((differentiableAt_const t).prodMk differentiableAt_id).differentiableWithinAt
  have hmaps : MapsTo (fun v : Phase => ((t, v) : ℝ × Phase)) univ
      (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
    fun v _ => ⟨ht, mem_univ _⟩
  exact differentiableWithinAt_univ.mp (h1.comp w h2 hmaps)

lemma crs_bracket_nonneg (z : Phase) : 0 ≤ japaneseBracket z := by
  unfold japaneseBracket
  exact Real.sqrt_nonneg _

lemma crs_f_pos {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) :
    ∀ t ∈ softTimeInterval T0, ∀ z : Phase, 0 < f t z := by
  intro t ht z
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [ht.1, ht.2]⟩
  have h1 := crs_density_transport hb hΦ hT0 0 h0 t ht ht.1 (Φ 0 t z)
  have h2 := hΦ.composition t ht 0 h0 t ht z
  rw [h2, hΦ.identity t ht z] at h1
  rw [h1]
  exact hb.positive _

lemma crs_slice_fderiv {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (w : Phase) :
    fderiv ℝ (fun u : Pos => f t (w.1, u)) w.2 =
      (fderiv ℝ (f t) w).comp (ContinuousLinearMap.inr ℝ Pos Pos) := by
  have hd : DifferentiableAt ℝ (f t) w := crs_spatial_diff hb.classical.contDiffOn ht w
  have hl := hd.hasFDerivAt.comp w.2 (hasFDerivAt_prodMk_right w.1 w.2)
  exact hl.fderiv

lemma crs_fscore_eq {T0 : ℝ} {f : ℝ → Phase → ℝ} (hb : SoftProfileCoulomb T0 f)
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (z : Phase) (hz : f t z ≠ 0) :
    f t z • velocityScore f t z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => f t (z.1, u)) z.2) := by
  have hF : DifferentiableAt ℝ (fun v : Phase => f t v) (z.1, z.2) :=
    crs_spatial_diff hb.classical.contDiffOn ht (z.1, z.2)
  have hsl : DifferentiableAt ℝ (fun u : Pos => f t (z.1, u)) z.2 :=
    hF.comp z.2 ((differentiableAt_const z.1).prodMk differentiableAt_id)
  have hlog : HasFDerivAt (fun u : Pos => Real.log (f t (z.1, u)))
      ((f t (z.1, z.2))⁻¹ • fderiv ℝ (fun u : Pos => f t (z.1, u)) z.2) z.2 :=
    hsl.hasFDerivAt.log hz
  rw [velocityScore, if_neg hz, gradient, hlog.fderiv, map_smul, smul_smul]
  simp [hz]

lemma crs_flow_diffAt {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) {r s : ℝ} (hr : r ∈ softTimeInterval T0)
    (hs : s ∈ softTimeInterval T0) (z : Phase) :
    DifferentiableAt ℝ (Φ s r) z := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hc : Φ s r = (fun w => Φ s 0 w) ∘ (fun v => Φ 0 r v) :=
    funext fun v => (hΦ.composition s hs 0 h0 r hr v).symm
  rw [hc]
  have h1 : DifferentiableAt ℝ (fun w => Φ s 0 w) (Φ 0 r z) :=
    crs_spatial_diff hΦ.contDiffOn hs (Φ 0 r z)
  have h2 : DifferentiableAt ℝ (fun v => Φ 0 r v) z :=
    crs_spatial_diff hΦ.contDiffOn_backward hr z
  exact h1.comp z h2

lemma crs_flow_deriv_bound {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : SoftVlasovFrameFields T0 f Φ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ r s : ℝ, r ∈ softTimeInterval T0 → s ∈ softTimeInterval T0 → r ≤ s →
      ∀ z z' : Phase, ‖(Φ s r z - z) - (Φ s r z' - z')‖ ≤ C * (s - r) * ‖z - z'‖)
    {r s : ℝ} (hr : r ∈ softTimeInterval T0) (hs : s ∈ softTimeInterval T0) (hrs : r ≤ s)
    (z : Phase) :
    ‖ContinuousLinearMap.id ℝ Phase - fderiv ℝ (Φ s r) z‖ ≤ C * (s - r) := by
  have hK : 0 ≤ C * (s - r) := mul_nonneg hC0 (sub_nonneg.2 hrs)
  have hlip : LipschitzWith (Real.toNNReal (C * (s - r)))
      (fun v => Φ s r v - v) :=
    LipschitzWith.of_dist_le' (fun a b => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hC r s hr hs hrs a b)
  have hL : HasFDerivAt (Φ s r) (fderiv ℝ (Φ s r) z) z :=
    (crs_flow_diffAt hΦ hr hs z).hasFDerivAt
  have hd : HasFDerivAt (fun v => Φ s r v - v)
      (fderiv ℝ (Φ s r) z - ContinuousLinearMap.id ℝ Phase) z :=
    hL.sub (hasFDerivAt_id z)
  have hn : ‖fderiv ℝ (fun v => Φ s r v - v) z‖ ≤ ↑(Real.toNNReal (C * (s - r))) :=
    norm_fderiv_le_of_lipschitz ℝ hlip
  rw [hd.fderiv, Real.coe_toNNReal _ hK, ← norm_neg,  neg_sub] at hn
  exact hn

lemma crs_score_diff_eq {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {r s : ℝ} (hr : r ∈ softTimeInterval T0) (hs : s ∈ softTimeInterval T0) (hrs : r ≤ s)
    (z : Phase) :
    f r z * ‖velocityScore f s (Φ s r z) - velocityScore f r z‖ ≤
      ‖fderiv ℝ (f s) (Φ s r z)‖ *
        ‖ContinuousLinearMap.id ℝ Phase - fderiv ℝ (Φ s r) z‖ := by
  have hpos : 0 < f r z := crs_f_pos hb hΦ hT0 r hr z
  have hfs : f s (Φ s r z) = f r z := crs_density_transport hb hΦ hT0 r hr s hs hrs z
  have hsz : f s (Φ s r z) ≠ 0 := by rw [hfs]; exact hpos.ne'
  have hL : HasFDerivAt (Φ s r) (fderiv ℝ (Φ s r) z) z :=
    (crs_flow_diffAt hΦ hr hs z).hasFDerivAt
  have hDs : DifferentiableAt ℝ (f s) (Φ s r z) :=
    crs_spatial_diff hb.classical.contDiffOn hs (Φ s r z)
  have heq : f s ∘ Φ s r = f r := funext fun v => crs_density_transport hb hΦ hT0 r hr s hs hrs v
  have hchain : HasFDerivAt (f r) ((fderiv ℝ (f s) (Φ s r z)).comp (fderiv ℝ (Φ s r) z)) z := by
    rw [← heq]
    exact hDs.hasFDerivAt.comp z hL
  have hfd : fderiv ℝ (f r) z = (fderiv ℝ (f s) (Φ s r z)).comp (fderiv ℝ (Φ s r) z) :=
    hchain.fderiv
  have e1 : f r z • velocityScore f s (Φ s r z) =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => f s ((Φ s r z).1, u)) (Φ s r z).2) := by
    rw [← crs_fscore_eq hb hs (Φ s r z) hsz, hfs]
  have e2 : f r z • velocityScore f r z =
      (InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun u : Pos => f r (z.1, u)) z.2) :=
    crs_fscore_eq hb hr z hpos.ne'
  have hA := crs_slice_fderiv hb hs (Φ s r z)
  have hB := crs_slice_fderiv hb hr z
  have hfinal : f r z • (velocityScore f s (Φ s r z) - velocityScore f r z) =
      (InnerProductSpace.toDual ℝ Pos).symm
        ((fderiv ℝ (f s) (Φ s r z)).comp (ContinuousLinearMap.inr ℝ Pos Pos) -
          (fderiv ℝ (f r) z).comp (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    rw [smul_sub, e1, e2, map_sub, hA, hB]
  have hsub : (fderiv ℝ (f s) (Φ s r z)).comp (ContinuousLinearMap.inr ℝ Pos Pos) -
      (fderiv ℝ (f r) z).comp (ContinuousLinearMap.inr ℝ Pos Pos) =
      (fderiv ℝ (f s) (Φ s r z)).comp
        ((ContinuousLinearMap.id ℝ Phase - fderiv ℝ (Φ s r) z).comp
          (ContinuousLinearMap.inr ℝ Pos Pos)) := by
    rw [hfd]
    ext v
    simp
  have hn : ‖f r z • (velocityScore f s (Φ s r z) - velocityScore f r z)‖ =
      f r z * ‖velocityScore f s (Φ s r z) - velocityScore f r z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hpos.le]
  rw [← hn, hfinal, LinearIsometryEquiv.norm_map, hsub]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ Pos Pos)

/-- Score transport along the characteristics, weighted by the density and a polynomial weight. -/
theorem crs_score_transport {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hb : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ softTimeInterval T0, ∀ s ∈ softTimeInterval T0, r ≤ s →
      ∀ z : Phase,
        japaneseBracket z ^ k * (f r z * ‖velocityScore f s (Φ s r z) - velocityScore f r z‖)
          ≤ C * (s - r) := by
  obtain ⟨Cb, hCb1, hCb⟩ := crs_bracket hb hΦ hT0
  obtain ⟨Cf, hCf0, hCf⟩ := crs_flow_sub_id_lip hb hΦ hT0
  obtain ⟨Ck, hCk0, hCk⟩ := hb.regularity.rapid_decay 1 (by norm_num) k
  refine ⟨Cb ^ k * Ck * Cf, mul_nonneg (mul_nonneg (pow_nonneg (by linarith) k) hCk0) hCf0, ?_⟩
  intro r hr s hs hrs z
  have hD := crs_score_diff_eq hb hΦ hT0 hr hs hrs z
  have hL := crs_flow_deriv_bound hΦ Cf hCf0 hCf hr hs hrs z
  have hDb := hCk s hs (Φ s r z)
  rw [norm_iteratedFDeriv_one] at hDb
  have hbr := hCb r s hr hs hrs z
  have hpowb : japaneseBracket z ^ k ≤ Cb ^ k * japaneseBracket (Φ s r z) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (crs_bracket_nonneg z) hbr k
  have hbnn : 0 ≤ japaneseBracket z ^ k := pow_nonneg (crs_bracket_nonneg z) k
  have hprod : japaneseBracket (Φ s r z) ^ k * ‖fderiv ℝ (f s) (Φ s r z)‖ ≤ Ck := hDb
  have hpos : 0 < f r z := crs_f_pos hb hΦ hT0 r hr z
  have hfactor : 0 ≤ Cf * (s - r) := mul_nonneg hCf0 (sub_nonneg.2 hrs)
  calc japaneseBracket z ^ k * (f r z * ‖velocityScore f s (Φ s r z) - velocityScore f r z‖)
      ≤ japaneseBracket z ^ k * (‖fderiv ℝ (f s) (Φ s r z)‖ *
          ‖ContinuousLinearMap.id ℝ Phase - fderiv ℝ (Φ s r) z‖) :=
        mul_le_mul_of_nonneg_left hD hbnn
    _ ≤ japaneseBracket z ^ k * (‖fderiv ℝ (f s) (Φ s r z)‖ * (Cf * (s - r))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL (norm_nonneg _)) hbnn
    _ = (Cf * (s - r)) * (japaneseBracket z ^ k * ‖fderiv ℝ (f s) (Φ s r z)‖) := by ring
    _ ≤ (Cf * (s - r)) * ((Cb ^ k * japaneseBracket (Φ s r z) ^ k) * ‖fderiv ℝ (f s) (Φ s r z)‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpowb (norm_nonneg _)) hfactor
    _ = (Cf * (s - r) * Cb ^ k) * (japaneseBracket (Φ s r z) ^ k * ‖fderiv ℝ (f s) (Φ s r z)‖) := by
        ring
    _ ≤ (Cf * (s - r) * Cb ^ k) * Ck :=
        mul_le_mul_of_nonneg_left hprod
          (mul_nonneg hfactor (pow_nonneg (by linarith) k))
    _ = Cb ^ k * Ck * Cf * (s - r) := by ring

end RieszChaos.ProofsB
