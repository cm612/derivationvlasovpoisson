module

public import RieszChaos.ProofsB.Cut.SwcMixInterval
public import RieszChaos.ProofsB.Cut.SwcMixPointwise

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set S11
open scoped ENNReal

set_option maxHeartbeats 650000 in
/-- The E3 switch cost for the transported mixture. -/
theorem cut_swc_mix_E3 (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hg : cut_mix_good_at D)
    (hscore : ∀ ε : ℝ, 0 < ε → ∃ L ≥ 0, ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ profileTimeInterval D.T, ∀ z, ‖D.a N t z‖ ≤ L*(N:ℝ)^ε) :
    cut_uniform D (cut_swc_scale D.row) fun n N s B =>
      let Δ := fun (Z : Config N) (i : Fin N) =>
        ((0 : Pos), S10.newtonAccel D.α N Z i - rieszField D.α D.g s (position (Z i)))
      (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in (0 : ℝ)..signH D.row N, ∫ Z : Config N,
          |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
            fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)| ∂productLaw (D.F N) s N) ≤ B := by
  unfold cut_uniform
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  intro η hη
  have hη₂ : 0 < η/2 := half_pos hη
  obtain ⟨A,hA,HA⟩ := cut_swc_mix_pointwise D hm hg hscore hη₂
  obtain ⟨C,hC,HC⟩ := cut_swc_time_budget D.row D.hrow hη
  obtain ⟨_,_,_,Hmom⟩ := cut_swc_mix_crude_moment D hm
  obtain ⟨L,hL,HL⟩ := hscore 1 one_pos
  refine ⟨2*(C*A), by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_scale_small D.row D.hrow,HA,HC,HL]
    with N hN hsmall HA HC HL
  intro s hs
  let M := C*A*(N : ℝ)^η*cut_swc_edge_scale D.row N
  have hM : 0 ≤ M := by
    unfold M cut_swc_edge_scale signM signH signRstar signB signm lengthScale
    dsimp only
    positivity
  have hI (i j : Fin N) := cut_swc_mix_interval D n hN (by positivity : 0 ≤ L*(N:ℝ))
    (by simpa only [Real.rpow_one] using HL) hsmall.1 s hs (Hmom N hN s hs).2 i j
  have hX (i j : Fin N) (_ : i < j) := (hI i j).1
  have H := cut_swc_sum_edges D n hN s hM hX
  refine (H ?_).trans_eq ?_
  · intro i j hij e he
    obtain ⟨hi,hJ⟩ := (hI i j).2 e
    refine ⟨hi,hJ,?_⟩
    refine HC A hA _ hJ ?_
    intro u hu
    have hu' : u ∈ Ioc 0 (signH D.row N) := ⟨hu.1,hu.2.le⟩
    have hiv := hi u ⟨hu.1.le,hu.2.le⟩
    rw [integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun Z => by unfold cut_swc_edge; positivity) hiv.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (by
      have hR := signRstar_pos D.row hN
      have hB := signB_pos D.row hN
      have hm := signm_pos D.row hN
      have ha' := signA_pos D.row hN
      have huu : 0 < u := hu.1
      unfold signM
      positivity) (HA s hs n hn i j hij.ne e he u hu')
  · rw [cut_swc_scale_eq_edge D.row hN]
    unfold M
    ring

end RieszChaos.ProofsB
