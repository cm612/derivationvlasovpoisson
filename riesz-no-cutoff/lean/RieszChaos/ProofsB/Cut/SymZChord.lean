module

public import RieszChaos.ProofsB.Cut.SymShiftFixed
public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Mid.MidZChordMoment
public import RieszChaos.ProofsB.Mid.MidN3Final
public import RieszChaos.ProofsB.Mid.MidImpulseUniform

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 Set MeasureTheory

set_option synthInstance.maxHeartbeats 380000 in
set_option maxHeartbeats 740000 in
theorem cut_sym_Z_of_chord (D : CutTrial) (R₀ : ℕ → ℝ) (hsy : cut_sym_data D R₀)
    (hfixed : cut_sym_fixed D R₀)
    {N : ℕ} (hN : 2 ≤ N) {r h c B ν L s : ℝ}
    (hr : 0 < r) (hh₀ : 0 < h) (hh1 : h ≤ 1)
    (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν)
    (hL : 0 < L) (hL1 : L ≤ 1) (hs : s ∈ Icc 0 D.T) :
    let p := cut_sym_p D R₀ N r h s
    let A := midAClamped 2 D.T D.χ c B ν L D.g D.flow.Φ s
    (∀ x : Pos, ∀ j : Phase, ContDiff ℝ 1
      (fun v : Pos => fderiv ℝ (fun w : Pos => p (x,w) j) v)) →
    ∀ R : ℝ, 0 ≤ R →
      (∀ lam ∈ Icc (0:ℝ) 1,
        midRawL2 D.g s (fun X : Config N =>
          ((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k =>
            fderiv ℝ (fun v : Pos => p ((X i).1,v) (X j))
              ((X i).2+(lam/(N:ℝ))•A (X i) (X k)) (A (X i) (X k)))) ≤ R) →
      midRawL2 D.g s (fun X : Config N => (N:ℝ)⁻¹ * midTripleSum (fun i j k =>
        p ((X i).1,(X i).2+(N:ℝ)⁻¹•A (X i) (X k)) (X j)-p (X i) (X j))) ≤ R := by
  intro p A hgdiff R hR H
  have hs' := profileTimeInterval_subset hs
  let μ := vlasovMeasure D.g s
  let _ : IsProbabilityMeasure μ := hsy.base.isProbabilityMeasure_vlasovMeasure hsy.frame hs'
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  obtain ⟨hpd,_,hgm,_,⟨Q,hQ,_,hgb⟩,_,_⟩ := hfixed N r h s hr hh₀ hh1 hs
  have hp (x : Pos) (j : Phase) : ContDiff ℝ 1 (fun v : Pos => p (x,v) j) :=
    contDiff_one_iff_fderiv.mpr ⟨hpd x j,(hgdiff x j).continuous⟩
  have hAeq : A = n2A 2 D.g D.χ B c ν L s D.flow.Φ :=
    funext₂ (mid_A_clamped_eq_N2 (by norm_num : (1:ℝ)<2) hsy.base hsy.frame D.hχ hc hcB hν hL hL1 hs)
  have hAm : Measurable (Function.uncurry A) := by
    rw [hAeq]
    exact mid_N2_A_measurable hsy.frame hs hL.le hL1 D.hχ hc (hc.trans_le hcB) hν
  obtain ⟨C₀,hC₀,HA⟩ := mid_impulse_uniform (by norm_num : (1:ℝ)<2) hsy.base hsy.frame D.hχ
  let w (u : ℝ) := 1-u/L
  have hw : Measurable w := measurable_const.sub (measurable_id.div_const _)
  have hwb := cut_mix_complement_tri_weight hL
  have hb (i k : Phase) : ‖A i k‖ ≤ 2*L*c^(-(2:ℝ)) := by
    rw [hAeq]
    exact (HA s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1
  let C := max Q (2*L*c^(-(2:ℝ)))
  have hC : 0 ≤ C := hQ.trans (le_max_left _ _)
  have H' lam (hlam : lam ∈ Icc (0:ℝ) 1) :=
    (Real.sqrt_le_iff.mp (H lam hlam)).2
  have HZ := mid_Z_chord_moment (μ := μ) (by omega : 0 < N) p A hp hgm hAm hC hR
    (fun i j => (hgb i j).trans (le_max_left _ _)) (fun i k => (hb i k).trans (le_max_right _ _)) H'
  exact (Real.sqrt_le_iff.mpr ⟨hR,HZ⟩)

end RieszChaos.ProofsB
