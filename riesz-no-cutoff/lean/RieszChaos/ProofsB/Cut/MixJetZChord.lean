module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveFixed
public import RieszChaos.ProofsB.Cut.SubMixtureIntegral
public import RieszChaos.ProofsB.Cut.PathFlat
public import RieszChaos.ProofsB.Cut.MixJetRetainedFirst
public import RieszChaos.ProofsB.Mid.MidZChordMoment
public import RieszChaos.ProofsB.Mid.MidRawCertificate

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 Set MeasureTheory

set_option maxHeartbeats 620000 in
theorem cut_mix_A_eq (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {c B ν L s : ℝ} (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν) (hL : 0 ≤ L) (hL1 : L ≤ 1)
    (hs : s ∈ Icc 0 D.T) :
    midAClamped D.α D.T D.χ c B ν L (D.F N) D.flow.Φ s =
      n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ := by
  have hs' := profileTimeInterval_subset hs
  funext x y
  unfold midAClamped n2A
  rw [micClamp_of_mem hs']
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hL] at hu
  have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1,add_le_add hs.2 (hu.2.trans hL1)⟩
  rw [micClamp_of_mem ht]
  unfold midAnnulusClamped centredKernel
  rw [micClamp_of_mem ht,mid_N2_raw_eq,cut_mix_N2_mean_eq D hm hN ht hs' hc hcB hν]

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 380000 in
set_option maxHeartbeats 740000 in
theorem cut_mix_Z_of_chord (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D)
    {N : ℕ} (hN : 2 ≤ N) {r h c B ν L s : ℝ}
    (hr : 0 < r) (hrh : r ≤ h) (hh1 : h ≤ 1)
    (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν)
    (hL : 0 < L) (hL1 : L ≤ 1) (hs : s ∈ Icc 0 D.T) :
    let p := cut_mix_p D h r N s
    let A := midAClamped D.α D.T D.χ c B ν L (D.F N) D.flow.Φ s
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => p (q.1.1,v) q.2) q.1.2) →
    (∀ x : Pos, ∀ j : Phase, ContDiff ℝ 1
      (fun v : Pos => fderiv ℝ (fun w : Pos => p (x,w) j) v)) →
    ∀ R : ℝ, 0 ≤ R →
      (∀ lam ∈ Icc (0:ℝ) 1,
        midRawL2 (D.F N) s (fun X : Config N =>
          ((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k =>
            fderiv ℝ (fun v : Pos => p ((X i).1,v) (X j))
              ((X i).2+(lam/(N:ℝ))•A (X i) (X k)) (A (X i) (X k)))) ≤ R) →
      midRawL2 (D.F N) s (fun X : Config N => (N:ℝ)⁻¹ * midTripleSum (fun i j k =>
        p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j))) ≤ R := by
  intro p A hgM hgdiff R hR H
  have hN₁ : 1 ≤ N := by omega
  have hs' := profileTimeInterval_subset hs
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := D.prob N hN₁ s hs'
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  obtain ⟨hpd,_,hgm,Q,hQ,_,hgb,_⟩ := cut_mix_primitive_fixed D hm ha hN hr hrh hh1 hs hgM
  have hp (x : Pos) (j : Phase) : ContDiff ℝ 1 (fun v : Pos => p (x,v) j) :=
    contDiff_one_iff_fderiv.mpr ⟨hpd x j,(hgdiff x j).continuous⟩
  have hAm : Measurable (Function.uncurry A) := by
    have hA := (cut_sub_mix_A_smooth D (cut_path_flow_all D) hm hN₁ hc hcB hν L).continuousOn
    have H' : Continuous (fun q : Phase × Phase => (s,q)) := continuous_const.prodMk continuous_id
    exact (hA.comp_continuous H' (fun _ => ⟨hs',mem_univ _⟩)).measurable
  have hAeq : A = n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ :=
    cut_mix_A_eq D hm hN₁ hc hcB hν hL.le hL1 hs
  have hb (i k : Phase) : ‖A i k‖ ≤ 2*L*c^(-D.α) := by
    rw [hAeq]
    unfold n2A
    have hh : ‖∫ u in (0:ℝ)..L, (1-u/L) • centredKernel D.α (D.F N) D.χ B c ν D.flow.Φ
        (s+u) s i k‖ ≤ (2*c^(-D.α)) * |L-0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro u hu
      rw [uIoc_of_le hL.le] at hu
      have ht : s+u ∈ profileTimeInterval D.T := ⟨add_nonneg hs.1 hu.1.le,add_le_add hs.2 (hu.2.trans hL1)⟩
      have hz : 0 ≤ 1-u/L := sub_nonneg.mpr ((div_le_one hL).mpr hu.2)
      have ho : 1-u/L ≤ 1 := sub_le_self _ (div_nonneg hu.1.le hL.le)
      let V := rawKernel D.α D.χ B c ν D.flow.Φ (s+u) s
      have hv : Measurable (Function.uncurry V) :=
        measurable_rawKernel_fixed D.frame ht hs' D.hχ (hc.trans_le hcB) hc hν
      have hV := norm_rawKernel_le_cpow D.hα.pos D.hχ (hc.trans_le hcB) hc hν hcB D.flow.Φ (s+u) s
      have hmean : ‖∫ y,V i y ∂μ‖ ≤ c^(-D.α) :=
        (norm_integral_le_integral_norm _).trans (by
          simpa using integral_mono_of_nonneg (μ := μ) (ae_of_all _ fun _ => norm_nonneg _)
            (integrable_const _) (ae_of_all _ (hV i)))
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
      exact (mul_le_of_le_one_left (norm_nonneg _) ho).trans
        ((norm_sub_le _ _).trans ((add_le_add (hV i k) hmean).trans_eq (by ring)))
    exact hh.trans_eq (by rw [sub_zero,abs_of_pos hL]; ring)
  let C := max Q (2*L*c^(-D.α))
  have hC : 0 ≤ C := hQ.trans (le_max_left _ _)
  have H' lam (hlam : lam ∈ Icc (0:ℝ) 1) :=
    (Real.sqrt_le_iff.mp (H lam hlam)).2
  have HZ := mid_Z_chord_moment (μ := μ) (by omega : 0 < N) p A hp hgm hAm hC hR
    (fun i j => (hgb i j).trans (le_max_left _ _)) (fun i k => (hb i k).trans (le_max_right _ _)) H'
  exact (Real.sqrt_le_iff.mpr ⟨hR,HZ⟩)

end RieszChaos.ProofsB
