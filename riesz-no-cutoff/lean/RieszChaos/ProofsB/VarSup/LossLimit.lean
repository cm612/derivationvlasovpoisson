module

public import RieszChaos.Proofs.PulledBackContinuity

@[expose] public section

open Set Filter Topology

namespace RieszChaos.ProofsB

/-- Uniform acceleration bounds give a quadratic error in free transport. -/
theorem varSup_loss_quadratic_error {α T E : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    (hE : 0 ≤ E) (hb : ∀ s ∈ profileTimeInterval T, ∀ y : Pos, ‖rieszField α f s y‖ ≤ E)
    {s σ : ℝ} (hs : s ∈ profileTimeInterval T) (hσ : σ ∈ profileTimeInterval T)
    (x v : Pos) :
    ‖position (Φ s σ (x, v)) - (x + (s - σ) • v)‖ ≤ E * |s - σ| * |s - σ| := by
  let I := uIcc σ s
  let X := fun q : ℝ => Φ q σ (x,v)
  have hsub : I ⊆ profileTimeInterval T := uIcc_subset_Icc hσ hs
  have hσI : σ ∈ I := left_mem_uIcc
  have hsI : s ∈ I := right_mem_uIcc
  have hconv : Convex ℝ I := convex_Icc _ _
  have hinit : X σ = (x,v) := hframe.characteristics.identity σ hσ _
  have hD (q : ℝ) (hq : q ∈ I) :
      HasDerivWithinAt X (vlasovField α f q (X q)) I q :=
    (hframe.characteristics.deriv q (hsub hq) σ hσ (x,v)).mono hsub
  have hV (q : ℝ) (hq : q ∈ I) : HasDerivWithinAt (fun a => (X a).2)
      (rieszField α f q (position (X q))) I q :=
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt q (hD q hq)
  have hVel (q : ℝ) (hq : q ∈ I) : ‖(X q).2 - v‖ ≤ E * |s - σ| := by
    have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hV
      (fun a ha => hb a (hsub ha) _) hσI hq
    rw [hinit, Real.norm_eq_abs] at h
    apply h.trans (mul_le_mul_of_nonneg_left _ hE)
    change q ∈ uIcc σ s at hq
    rcases le_total σ s with hle | hle
    · rw [uIcc_of_le hle] at hq
      rw [abs_of_nonneg (sub_nonneg.mpr hq.1), abs_of_nonneg (sub_nonneg.mpr hle)]
      linarith [hq.2]
    · rw [uIcc_of_ge hle] at hq
      rw [abs_of_nonpos (sub_nonpos.mpr hq.2), abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith [hq.1]
  have hPos (q : ℝ) (hq : q ∈ I) :
      HasDerivWithinAt (fun a => (X a).1 - (a - σ) • v) ((X q).2 - v) I q := by
    have h := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt q (hD q hq)
    exact h.sub (by simpa using (((hasDerivWithinAt_id q I).sub_const σ).smul_const v))
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hPos hVel hσI hsI
  rw [hinit, Real.norm_eq_abs] at h
  change ‖(X s).1 - (x + (s - σ) • v)‖ ≤ _
  simpa only [sub_self, zero_smul, sub_zero, sub_sub, add_comm] using h

/-- At time `σ + r*u`, the scaled separation tends to the transverse affine trajectory
and the score difference tends to the score difference of the marked pair. -/
theorem varSup_loss_limit {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {σ : ℝ} (hσ : σ ∈ Ioo 0 T)
    (x v v' e : Pos) (u : ℝ) :
    Tendsto (fun r : ℝ => r⁻¹ • (position (Φ (σ + r*u) σ (x,v)) -
        position (Φ (σ + r*u) σ (x-r • e,v')))) (𝓝[>] 0) (𝓝 (e + u • (v-v'))) ∧
    Tendsto (fun r : ℝ => velocityScore f (σ + r*u) (Φ (σ + r*u) σ (x,v)) -
        velocityScore f (σ + r*u) (Φ (σ + r*u) σ (x-r • e,v'))) (𝓝[>] 0)
      (𝓝 (velocityScore f σ (x,v) - velocityScore f σ (x,v'))) := by
  let S := profileTimeInterval T
  let L := 𝓝[>] (0 : ℝ)
  let t (r : ℝ) := σ + r*u
  have hr : Tendsto (fun r : ℝ => r) L (𝓝 0) := nhdsWithin_le_nhds
  have htime : Tendsto t L (𝓝 σ) := by
    simpa [t] using tendsto_const_nhds.add (hr.mul_const u)
  have hσS : S ∈ 𝓝 σ := Icc_mem_nhds hσ.1 (by linarith [hσ.2])
  have hσin : σ ∈ S := mem_of_mem_nhds hσS
  have htS : ∀ᶠ r in L, t r ∈ S := htime hσS
  refine ⟨?_, ?_⟩
  · obtain ⟨E, hE, hb⟩ := hbase.field_boundedLipschitz.bounded
    have hbound (s : ℝ) (hs : s ∈ S) (y : Pos) : ‖rieszField α f s y‖ ≤ E :=
      hb s hs (y,0)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hrate : Tendsto (fun r : ℝ => (2 * E * |u| * |u|) * r) L (𝓝 0) := by
      simpa using hr.const_mul (2 * E * |u| * |u|)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hrate
    filter_upwards [htS, self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with r hs hrpos
    have hr0 : 0 < r := hrpos
    let Y := position (Φ (t r) σ (x,v)) - position (Φ (t r) σ (x-r • e,v'))
    let A := r • e + (r*u) • (v-v')
    have hts : t r - σ = r*u := by dsimp [t]; ring
    have ha : r⁻¹ • A = e + u • (v-v') := by
      simp [A, smul_add, smul_smul, hr0.ne']
    have hsplit : Y - A =
        (position (Φ (t r) σ (x,v)) - (x + (t r - σ) • v)) -
        (position (Φ (t r) σ (x-r • e,v')) - (x-r • e + (t r - σ) • v')) := by
      dsimp only [Y, A]
      simp only [hts, smul_sub]
      abel
    have herr : ‖Y - A‖ ≤ 2 * E * |r*u| * |r*u| := by
      rw [hsplit]
      have h₁ := varSup_loss_quadratic_error hframe hE hbound hs hσin x v
      have h₂ := varSup_loss_quadratic_error hframe hE hbound hs hσin (x-r • e) v'
      have htri := norm_sub_le
        (position (Φ (t r) σ (x,v)) - (x + (t r - σ) • v))
        (position (Φ (t r) σ (x-r • e,v')) - (x-r • e + (t r - σ) • v'))
      rw [hts] at h₁ h₂ htri ⊢
      linarith
    change ‖r⁻¹ • Y - (e + u • (v-v'))‖ ≤ _
    rw [← ha, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]
    calc
      r⁻¹ * ‖Y - A‖ ≤ r⁻¹ * (2 * E * |r*u| * |r*u|) :=
        mul_le_mul_of_nonneg_left herr (inv_nonneg.mpr hr0.le)
      _ = _ := by rw [abs_mul, abs_of_pos hr0]; field_simp
  · have hflow : ContinuousOn (fun p : ℝ × Phase => Φ p.1 σ p.2) (S ×ˢ univ) := by
      have hzero : 0 ∈ S := ⟨le_rfl, by linarith [hbase.hT]⟩
      have hback : Continuous (Φ 0 σ) := by
        rw [← continuousOn_univ]
        exact hframe.characteristics.contDiffOn_backward.continuousOn.comp
          (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hσin, mem_univ _⟩)
      have h := hframe.characteristics.contDiffOn.continuousOn.comp
        (continuousOn_fst.prodMk (hback.comp continuous_snd).continuousOn)
        (fun p (hp : p ∈ S ×ˢ (univ : Set Phase)) => ⟨hp.1, mem_univ _⟩)
      refine h.congr ?_
      intro p hp
      exact (hframe.characteristics.composition p.1 hp.1 0 hzero σ hσin p.2).symm
    have hscore : ContinuousOn (fun p : ℝ × Phase => velocityScore f p.1 (Φ p.1 σ p.2))
        (S ×ˢ univ) :=
      (Proofs.pr_score_continuousOn hbase.toC2).comp (continuousOn_fst.prodMk hflow)
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hlim (z : Phase) (g : ℝ → Phase) (hg : Tendsto g L (𝓝 z)) :
        Tendsto (fun r => velocityScore f (t r) (Φ (t r) σ (g r))) L
          (𝓝 (velocityScore f σ z)) := by
      have hdom : Tendsto (fun r => (t r, g r)) L (𝓝[S ×ˢ univ] (σ, z)) :=
        tendsto_nhdsWithin_iff.mpr ⟨htime.prodMk_nhds hg,
          htS.mono fun r hs => ⟨hs, mem_univ _⟩⟩
      have h := (hscore (σ,z) ⟨hσin, mem_univ _⟩).tendsto.comp hdom
      change Tendsto (fun r => velocityScore f (t r) (Φ (t r) σ (g r))) L
        (𝓝 (velocityScore f σ (Φ σ σ z))) at h
      rwa [hframe.characteristics.identity σ hσin z] at h
    have hz : Tendsto (fun r : ℝ => (x-r • e, v')) L (𝓝 (x,v')) := by
      simpa using (tendsto_const_nhds.sub (hr.smul_const e)).prodMk_nhds
        (tendsto_const_nhds (x := v') (f := L))
    exact (hlim (x,v) (fun _ => (x,v)) tendsto_const_nhds).sub (hlim _ _ hz)

end RieszChaos.ProofsB
