module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.MatrixFourMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 800000 in
/-- Four labels with the near price on the fine partner and the encounter
on the receiver: shift the receiver while keeping the actual weights. -/
theorem matrix_four_event (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      let U := matrixFourActual F L back κ z
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin 4→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
          (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
          ∑ a,w a*U a Z≤2*Real.exp 1*(C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N))+2*(k:ℝ)*4*J := by
  obtain ⟨Cp,hCp,N₁,hprobe⟩ := matrix_probe_stable_test P Bs T pad Cf cf κ hκ 2
  obtain ⟨N₃,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨Cn,hCn,m,N₂,hnear⟩ := matrix_near_price_mean T pad Cf cf
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let B := 32*coarseMassK Cf cf+1
  let K := 1+27*Cp * |A| * |B| *Cn
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,m+3,N₁+N₂+N₃+2,?_⟩
  intro F N L back Λ hN hF hL hpad z hz k hk μ U
  let s := L.I.from' back
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ : 0<z := hε.trans_le hz.1
  have hq : 0≤charge N := by unfold charge; positivity
  have hL' : 1≤logScale N := prc_logScale_ge_one hF.two
  have hlog : 0≤logScale N := zero_le_one.trans hL'
  have ht : L.I.InTime T := ⟨hF.ok.start.trans hL.start,hL.order,
    hL.suffix.trans (hL.stop.trans (hF.ok.stop.trans_eq hF.time)),hL.len⟩
  have hI : L.I.Scales := by
    rcases hL.level with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inl ⟨h.1,h.2.1⟩
  have hh : 0<L.I.h := (miss_step_scales L.I hF.two hI).1
  have hdp : 0<dPlus L.I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  let Dn := Cn*logScale N^m*(charge N*L.I.h*dPlus L.I.h N)
  have hDn : 0≤Dn := by unfold Dn; positivity
  have ht' : L.I.InTime F.E.T := hF.time ▸ ht
  let μ₀ := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure μ₀ := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  obtain ⟨hBm,hB₀,_⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=μ₀) rfl
  have hDm := matrix_near_price_meas L.I F.E back hF.env ht'
  obtain ⟨hQm,hQ₀⟩ := matrix_four_weight_facts (logScale N^2) (matrixTheta F N s)
    (matrixNearPrice L.I F.E back) hBm hDm hB₀ (matrix_near_price_nonneg L.I F.E back hh hL.order)
  have hQmean := matrix_four_coarse_mean F L back P Bs T pad Cf cf hF hpad ht' Dn
    (fun z=>hnear F.E N (by omega) hF.two hF.env hF.time L.I hI ht back z)
  let Q := fun w : Fin 4→Phase=>charge N/z^2*matrixFourAux F L back w
  have hQ : Measurable Q := measurable_const.mul hQm
  have hQ0 (w : Fin 4→Phase) : 0≤Q w := mul_nonneg (div_nonneg hq (sq_nonneg _)) (hQ₀ w)
  let Hq := fun w : Fin 4→Phase=>27*Q w
  have hHq : Measurable Hq := measurable_const.mul hQ
  have hQf (w : Fin 4→Phase) (x : Pos) (hx : ‖x‖≤1) :
      Q (Function.update w 1 ((w 1).1+(-scRf N) • x,(w 1).2))≤Hq w := by
    have H := matrix_four_shift F L back (hwin N (by omega) F s hF) hL w x hx
    exact (mul_le_mul_of_nonneg_left H (div_nonneg hq (sq_nonneg _))).trans_eq (by unfold Hq Q; ring)
  let m₀ := (27*(charge N/z^2))*(|A| *scTau N*scRf N^2*logScale N^2)*
    (|B| *charge N*scTau N^2*logScale N)*Dn
  have hm₀ : 0≤m₀ := by unfold m₀; positivity
  have hmean : (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 4→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (Hq w)) w ∂(Measure.pi fun _ : Fin 4=>μ₀))≤ENNReal.ofReal m₀ := by
    have hA : 0≤A := by unfold A; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
    have hB : 0≤B := by unfold B; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
    rw [←ENNReal.ofReal_mul (show 0≤A*scTau N*scRf N^2*logScale N^2 by positivity),
      ←ENNReal.ofReal_mul (show 0≤(A*scTau N*scRf N^2*logScale N^2)*(B*charge N*scTau N^2*logScale N) by positivity)] at hQmean
    have H := matrix_scale_indicator_mean (Measure.pi fun _ : Fin 4=>μ₀)
      (arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 4→Phase=>True))
      (arr_probe_coarse_meas s P Bs T pad Cf cf hF hpad L.I.b L.T' _ (by simp))
      (matrixFourAux F L back) hQm (27*(charge N/z^2)) _ (by positivity) hQmean
    simpa only [Hq,Q,m₀,abs_of_nonneg hA,abs_of_nonneg hB,mul_assoc] using H
  obtain ⟨G,hGm,hGp,hG⟩ := hprobe F N L back (by omega) hF hL.order hL.stop Q Hq hQ hHq hQ0 hQf m₀ hm₀ hmean z hz k hk
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ w hw J hJ hj
  have H := hG Z hZ w hw J hJ hj
  refine H.trans ?_
  have hscale : (N:ℝ)^4*(Cp*(z/scRf N)^2*m₀)=
      27*Cp * |A| * |B| *Cn*logScale N^(m+3)*(N*scTau N^3*L.I.h*dPlus L.I.h N) := by
    unfold m₀ Dn charge
    rw [pow_add]
    field_simp [hn.ne',hR.ne',hz₀.ne']

  rw [hscale]
  have hK' : 27*Cp * |A| * |B| *Cn≤K := by unfold K; linarith
  gcongr <;> norm_num

end ChaosF.Proofs
