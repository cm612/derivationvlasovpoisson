module

public import RieszChaos.ProofsB.Cut.MixComplementImpulse
public import RieszChaos.ProofsB.Cut.MixJetImpulseFixed
public import RieszChaos.ProofsB.Cut.NineTransferRow

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 Set MeasureTheory

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 670000 in
theorem cut_mix_complement_transfer (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα2 : D.α ≤ 2)
    {d : ℝ} (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α) :
    ∃ H C : ℝ, 0 < H ∧ H ≤ 1 ∧ 0 ≤ C ∧
    ∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℝ}, s ∈ Icc 0 D.T →
    ∀ {K : ℝ}, cut_nine_slice (D.F N) s K →
    ∀ L : ℝ, 0 < L → L ≤ H → ∀ c B ν : ℝ, 0 < c → c ≤ B → B ≤ L →
      4*B ≤ 1 → 0 < ν → ν ≤ 1 →
      let U := n2A D.α (D.F N) D.χ B c ν L s D.flow.Φ
      ∀ k : Phase, (∫ i,|midVelocityTransfer (D.F N) s (fun z => U z k) i|
        ∂vlasovMeasure (D.F N) s) ≤ C*(K+1)*(shellJ B c+1:ℕ)*L^2*B^d := by
  obtain ⟨C,hC,H,hH,hH1,HC⟩ := cut_mix_impulse_norm_rows D hm hα2
  obtain ⟨E,hE,HE⟩ := cut_mix_impulse_derivative_rows D hm hα2
  refine ⟨H,3*(C+E),hH,hH1,by positivity,?_⟩
  intro N hN s hs K S L hL hLH c B ν hc hcB hBL hB4 hν hν1 U
  let μ := vlasovMeasure (D.F N) s
  let _ : IsProbabilityMeasure μ := S.prob
  let w (u : ℝ) := 1-u/L
  have hw : Measurable w := measurable_const.sub (measurable_id.div_const L)
  have hwb := cut_mix_complement_tri_weight hL
  have hL1 := hLH.trans hH1
  obtain ⟨_,hUm,hUD,_,_,_⟩ := cut_mix_impulse_fixed D hm hN hs hL hL1 hc hcB hν w hw hwb
  obtain ⟨hU₁,_⟩ := HC N hN s hs L hL hLH c B ν d hc hcB hB4 hν hd hdhalf hdα w hw hwb
  let J : ℝ := shellJ B c+1
  intro k
  have hW : (∫ i,|midVelocityTransfer (D.F N) s (fun z=>U z k) i| ∂μ)≤
      3*(C+E)*(K+1)*J*L^2*B^d := by
    have HD (k : Phase) := HE N hN s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb k
    have HR := cut_nine_velocity_transfer_row S U hUm hUD (C*L*(shellJ B c:ℝ)*B^(1+d))
      (E*J*L^2*B^d) hU₁ (fun k=>⟨(HD k).2.1,by simpa [J,U,n2A,w] using (HD k).2.2.2⟩)
    refine (HR k).2.trans ?_
    have hRK : 0≤K := S.nonneg
    have hB := hc.trans_le hcB
    have hBL' : C*L*(shellJ B c:ℝ)*B^(1+d) ≤ C*J*L^2*B^d := by
      rw [Real.rpow_add hB,Real.rpow_one]
      calc
        _ = C*L*(shellJ B c:ℝ)*B*B^d := by ring
        _ ≤ C*L*J*L*B^d := by
          gcongr
          exact le_add_of_nonneg_right zero_le_one
        _ = _ := by ring
    calc
      _ ≤ 3*(K+1)*(C*J*L^2*B^d+E*J*L^2*B^d) := by gcongr
      _ = _ := by ring
  simpa only [J,Nat.cast_add,Nat.cast_one] using hW

end RieszChaos.ProofsB
