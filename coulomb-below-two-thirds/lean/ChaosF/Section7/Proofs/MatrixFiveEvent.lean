module
public import ChaosF.Section7.Proofs.MatrixFiveMean
public import ChaosF.Section7.Proofs.MatrixFractionalTrim

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- All five distinct marks, with the fine weight q/z² included. -/
noncomputable def matrixFiveActual {N : ℕ} (F : Pred) (L : Restart N)
    (back third : Bool) (κ z : ℝ) :=
  matrixProbeTuple F L back κ z (fun w : Fin 5→Phase=>charge N/z^2*matrixFiveAux F L back third w)

set_option maxHeartbeats 750000 in
/-- Fixed radius test for both five-label step matrix placements,
with the full uncapped step matrix. The leading term is precisely
O_L(N τ³ h dPlus), and the test supports adaptive lists and trims. -/
theorem matrix_five_event (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back third : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      let U := matrixFiveActual F L back third κ z
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
          (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
          ∑ a,w a*U a Z≤2*Real.exp 1*(C*logScale N^m*(N*scTau N^3*L.I.h*dPlus L.I.h N))+2*(k:ℝ)*5*J := by
  obtain ⟨Cp,hCp,N₁,hprobe⟩ := matrix_probe_weighted_test_pos P Bs T pad Cf cf κ hκ 3
  obtain ⟨Cn,hCn,m,N₂,hnear⟩ := matrix_near_price_mean T pad Cf cf
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let B := 32*coarseMassK Cf cf+1
  let D := 256*coarseMassK Cf cf+8
  let K := 1+Cp * |A|  * |B|  * |D| *Cn
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,m+4,N₁+N₂+2,?_⟩
  intro F N L back third Λ hN hF hL hpad z hz k hk μ U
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
  obtain ⟨hQm,hQ₀,hQ',hQmean⟩ := matrix_five_mean F L back third P Bs T pad Cf cf Λ hF hL hpad Dn hDn
    (fun z=>hnear F.E N (by omega) hF.two hF.env hF.time L.I hI ht back z)
  let Q := fun w : Fin 5→Phase=>charge N/z^2*matrixFiveAux F L back third w
  have hQ : Measurable Q := measurable_const.mul hQm
  have hQ0 (w : Fin 5→Phase) : 0≤Q w := mul_nonneg (div_nonneg hq (sq_nonneg _)) (hQ₀ w)
  have hQf (w : Fin 5→Phase) (x : Pos) : Q (Function.update w 1 (x,(w 1).2))=Q w :=
    congrArg (fun t=>charge N/z^2*t) (hQ' w x)
  let m₀ := (charge N/z^2)*(|A| *scTau N*scRf N^2*logScale N^2)*
    (|B| *charge N*scTau N^2*logScale N)*(|D| *logScale N*charge N)*Dn
  have hm₀ : 0≤m₀ := by unfold m₀; positivity
  have hmean : (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 5→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (Q w)) w ∂(Measure.pi fun _ : Fin 5=>RepulsiveChaos.markLaw F.E.f s))≤ENNReal.ofReal m₀ := by
    let E := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 5→Phase=>True)
    have hE : MeasurableSet E := arr_probe_coarse_meas s P Bs T pad Cf cf hF hpad L.I.b L.T' _ (by simp)
    have hcoef : 0≤charge N/z^2 := div_nonneg hq (sq_nonneg _)
    have he : E.indicator (fun w=>ENNReal.ofReal (Q w))=
        fun w=>ENNReal.ofReal (charge N/z^2)*E.indicator (fun w=>ENNReal.ofReal (matrixFiveAux F L back third w)) w := by
      funext w
      by_cases hw : w∈E
      · rw [indicator_of_mem hw,indicator_of_mem hw]; exact ENNReal.ofReal_mul hcoef
      · rw [indicator_of_notMem hw,indicator_of_notMem hw,mul_zero]
    change (∫⁻ w,E.indicator (fun w=>ENNReal.ofReal (Q w)) w ∂_)≤_
    rw [he,lintegral_const_mul _ (hQm.ennreal_ofReal.indicator hE)]
    refine (mul_le_mul_right hQmean _).trans ?_
    have hA : 0≤A := by unfold A; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le,hF.env.data.C_pos.le]
    have hB : 0≤B := by unfold B; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
    have hD : 0≤D := by unfold D; positivity [coarseMassK_nonneg Cf cf hF.env.data.C_pos.le]
    rw [show m₀=(charge N/z^2)*(A*scTau N*scRf N^2*logScale N^2)*
      (B*charge N*scTau N^2*logScale N)*(D*logScale N*charge N)*Dn by
      unfold m₀; rw [abs_of_nonneg hA,abs_of_nonneg hB,abs_of_nonneg hD]]
    simp only [ENNReal.ofReal_mul (show 0≤(charge N/z^2)*(A*scTau N*scRf N^2*logScale N^2)*
        (B*charge N*scTau N^2*logScale N)*(D*logScale N*charge N) by positivity),
      ENNReal.ofReal_mul (show 0≤(charge N/z^2)*(A*scTau N*scRf N^2*logScale N^2)*
        (B*charge N*scTau N^2*logScale N) by positivity),
      ENNReal.ofReal_mul (show 0≤(charge N/z^2)*(A*scTau N*scRf N^2*logScale N^2) by positivity),
      ENNReal.ofReal_mul hcoef]
    unfold A B D
    ac_nf
  obtain ⟨G,hGm,hGp,hG⟩ := hprobe F N L back (by omega) hF hL.order hL.stop Q hQ hQ0 hQf m₀ hm₀ hmean z hz k hk
  refine ⟨G,hGm,hGp,?_⟩
  intro Z hZ w hw J hJ hj
  have H := hG Z hZ w hw J hJ hj
  refine H.trans ?_
  have hscale : (N:ℝ)^5*(Cp*(z/scRf N)^2*m₀)=
      Cp * |A|  * |B|  * |D| *Cn*logScale N^(m+4)*(N*scTau N^3*L.I.h*dPlus L.I.h N) := by
    unfold m₀ Dn charge
    rw [pow_add]
    field_simp [hn.ne',hR.ne',hz₀.ne']

  rw [hscale]
  have hK' : Cp * |A|  * |B|  * |D| *Cn≤K := by unfold K; linarith
  gcongr <;> norm_num

end ChaosF.Proofs
