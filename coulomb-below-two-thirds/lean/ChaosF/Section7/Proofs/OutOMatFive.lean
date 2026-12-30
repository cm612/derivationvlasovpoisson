module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOMatKernel
public import ChaosF.Section7.Proofs.OutONearSum
public import ChaosF.Section7.Proofs.MatrixFiveEvent

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def out_o_mat_near {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (x z : Phase) : ℝ :=
  if L.I.pr F.E b x z ≤ rr L then L.I.pb F.E b x z else 0

theorem out_o_mat_near_meas {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    {pad Cf cf : ℝ} (hE : F.E.Good pad Cf cf) (ht : L.I.InTime F.E.T) :
    Measurable (Function.uncurry (out_o_mat_near F L b)) := by
  unfold out_o_mat_near
  exact Measurable.ite (measurableSet_le (prc_pr_measurable hE L.I ht b) measurable_const)
    (measurable_const.div ((prc_pr_measurable hE L.I ht b).mul (prc_pu_measurable hE L.I ht b)))
    measurable_const

theorem out_o_mat_near_nonneg {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (x z : Phase) : 0 ≤ out_o_mat_near F L b x z := by
  unfold out_o_mat_near
  split
  · exact out_o_pb_nonneg ..
  · exact le_rfl

theorem out_o_mat_price_symm {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (x z : Phase) : (if L.I.pr F.E b x z ≤ rr L then L.I.pb F.E b x z else 0) =
        (if L.I.pr F.E b z x ≤ rr L then L.I.pb F.E b z x else 0) := by
  have hr : L.I.pr F.E b x z = L.I.pr F.E b z x := by unfold Step.pr; simp only [norm_sub_rev]
  have hu : L.I.pu F.E b x z = L.I.pu F.E b z x := by unfold Step.pu; rw [hr,norm_sub_rev]
  simp only [Step.pb,hr,hu]

noncomputable def out_o_mat_five_aux {N : ℕ} (F : Pred) (L : Restart N) (b third : Bool) :=
  matrixFiveWeight (logScale N^2) (matrixTheta F N (L.I.from' b))
    (L.I.Bker F.E b (rr L)) (out_o_mat_near F L b) third

set_option maxHeartbeats 750000 in
/-- The coarse mean for the actual five distinct labels. Near prices
and the full uncapped step matrix are integrated against the same
reference product law; all absolute speeds are restricted only where
the frozen list already requires it. -/
theorem out_o_mat_five_mean {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (hpad : scTau N≤pad/2) (hO : L.Outer) (Dn : ℝ) (_hn : 0≤Dn)
    (hNear : ∀ z,∫⁻ w,ENNReal.ofReal (out_o_mat_near F L back z w)
      ∂RepulsiveChaos.markLaw F.E.f (L.I.from' back)≤ENNReal.ofReal Dn) :
    let s := L.I.from' back
    let μ := RepulsiveChaos.markLaw F.E.f s
    let U := out_o_mat_five_aux F L back third
    Measurable U ∧ (∀ w,0≤U w) ∧ (∀ w (x : Pos),U (Function.update w 1 (x,(w 1).2))=U w) ∧
    (∫⁻ w,(arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 5→Phase=>True)).indicator
      (fun w=>ENNReal.ofReal (U w)) w ∂(Measure.pi fun _ : Fin 5=>μ))≤
      ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) *
      ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N*charge N)*ENNReal.ofReal Dn := by
  intro s μ U
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  let C := L.I.Bker F.E back (rr L)
  let D := out_o_mat_near F L back
  obtain ⟨hAm,hA₀,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=μ) rfl
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  obtain ⟨hCm,hC₀,_,hCmean⟩ := out_o_mat_kernel F L back hF.env ht hF.two hL hO
  have hDm := out_o_mat_near_meas F L back hF.env ht
  have hD₀ := out_o_mat_near_nonneg F L back
  obtain ⟨hUm,hU₀,hU'⟩ := matrix_five_weight_facts (logScale N^2) B C D third
    hBm hCm hDm hB₀ (fun z w=>(hC₀ z w).1) hD₀
  refine ⟨hUm,hU₀,hU',?_⟩
  have H := matrix_tree_five_mean μ (fun z w=>ENNReal.ofReal (A z w)) (fun z w=>ENNReal.ofReal (B z w))
    (fun z w=>ENNReal.ofReal (C z w)) (fun z w=>ENNReal.ofReal (D z w))
    hAm.ennreal_ofReal hBm.ennreal_ofReal hCm.ennreal_ofReal hDm.ennreal_ofReal _ _ _ _
    hAmean hBmean hCmean hNear third
  refine (lintegral_mono (g:=fun w : Fin 5→Phase=>ENNReal.ofReal (A (w 0) (w 1))*ENNReal.ofReal (B (w 0) (w 2))*
    ENNReal.ofReal (C (w (if third then 2 else 0)) (w 3))*ENNReal.ofReal (D (w 3) (w 4))) ?_).trans H
  intro w
  let G := arr_probe_coarse N F s L.I.b L.T' (fun _ : Fin 5→Phase=>True)
  change G.indicator (fun w=>ENNReal.ofReal (U w)) w≤_
  by_cases hg : w∈G
  swap
  · rw [indicator_of_notMem hg]; exact bot_le
  rw [indicator_of_mem hg]
  by_cases hspeed : ‖(w 0).2‖≤logScale N^2 ∧ ‖(w 1).2‖≤logScale N^2
  swap
  · simp [U,out_o_mat_five_aux,matrixFiveWeight,hspeed]
  have hA : A (w 0) (w 1)=1 := matrix_coarse_weight_dom s P Bs T pad Cf cf hF hpad L.I.b L.T' w hg hspeed.1 hspeed.2
  change ENNReal.ofReal (U w)≤ENNReal.ofReal (A (w 0) (w 1))*ENNReal.ofReal (B (w 0) (w 2))*ENNReal.ofReal (C (w (if third then 2 else 0)) (w 3))*ENNReal.ofReal (D (w 3) (w 4))
  rw [hA,ENNReal.ofReal_one,one_mul]
  change ENNReal.ofReal (matrixFiveWeight (logScale N^2) B C D third w)≤_
  unfold matrixFiveWeight
  rw [ite_eq_left hspeed,ENNReal.ofReal_mul (mul_nonneg (hB₀ _ _) (hC₀ _ _).1),ENNReal.ofReal_mul (hB₀ _ _)]

/-- All five distinct marks, with the fine weight q/z² included. -/
noncomputable def out_o_mat_five_actual {N : ℕ} (F : Pred) (L : Restart N)
    (back third : Bool) (κ z : ℝ) :=
  matrixProbeTuple F L back κ z (fun w : Fin 5→Phase=>charge N/z^2*out_o_mat_five_aux F L back third w)

set_option maxHeartbeats 750000 in
/-- Fixed radius test for both five-label step matrix placements,
with the full uncapped step matrix. The leading term is precisely
O_L(N τ³ h r), and the test supports adaptive lists and trims. -/
theorem out_o_mat_five_event (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf κ : ℝ) (hκ : 0<κ) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ (F : Pred) (N : ℕ) (L : Restart N) (back third : Bool)
      (Λ : ℝ),N₀≤N→F.Setup (L.I.from' back) P Bs T pad Cf cf N→L.Ok F Λ→
      L.Outer→scTau N≤pad/2→∀ z∈Icc (F.E.ε N) (scRho N),∀ k : ℕ,1≤k→
      let μ := productLaw F.E.f (L.I.from' back) N
      let U := out_o_mat_five_actual F L back third κ z
      ∃ G : Set (Config N),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(k:ℝ))) ∧
        ∀ Z∈G,∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
          (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
          ∑ a,w a*U a Z≤2*Real.exp 1*(C*logScale N^m*(N*scTau N^3*L.I.h*rr L))+2*(k:ℝ)*5*J := by
  obtain ⟨Cp,hCp,N₁,hprobe⟩ := matrix_probe_weighted_test_pos P Bs T pad Cf cf κ hκ 3
  obtain ⟨Cn,hCn,hnear⟩ := out_o_past_mean pad Cf cf
  obtain ⟨N₂,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  let A := 16*coarseMassK Cf cf*(8000+400*(1+Cf))
  let B := 32*coarseMassK Cf cf+1
  let D := 256*coarseMassK Cf cf+8
  let K := 1+Cp * |A|  * |B|  * |D| *Cn
  have hK : 0<K := by unfold K; positivity
  refine ⟨K,hK,4,N₁+N₂+2,?_⟩
  intro F N L back third Λ hN hF hL hO hpad z hz k hk μ U
  let s := L.I.from' back
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hn _
  have hz₀ : 0<z := hε.trans_le hz.1
  have hq : 0≤charge N := by unfold charge; positivity
  have hL' : 1≤logScale N := prc_logScale_ge_one hF.two
  have hlog : 0≤logScale N := zero_le_one.trans hL'
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,
    hL.suffix.trans (hL.stop.trans (hF.ok.stop)),hL.len⟩
  have hI : L.I.Scales := by
    rcases hL.level with h|h
    · exact Or.inr (Or.inl ⟨h.1,h.2.1⟩)
    · exact Or.inl ⟨h.1,h.2.1⟩
  have hh : 0<L.I.h := (miss_step_scales L.I hF.two hI).1
  have hdp : 0<rr L := (out_o_mat_radius hn L hO) ▸ Real.rpow_pos_of_pos hn _
  have hw := hwin N (by omega) F _ hF
  obtain ⟨hh',htau⟩ := arr_rep_time hF.two hL
  have hp : L.I.h ≤ pad := htau.trans (by linarith [hF.env.data.pad_pos])
  have hsmall : Cf*(2*L.I.h)^2 ≤ 1/4 := by
    calc
      _ ≤ Cf*(2*scTau N)^2 := by gcongr; exact hF.env.data.C_pos.le
      _ ≤ ((1+Cf)*scTau N)^2 := by linarith only [sq_nonneg ((Cf-1)*scTau N)]
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_left₀ (by positivity [hF.env.data.C_pos]) hw.small 2
      _ = _ := by norm_num
  let Dn := Cn*charge N*L.I.h*rr L
  have hDn : 0≤Dn := by unfold Dn; positivity
  obtain ⟨hQm,hQ₀,hQ',hQmean⟩ := out_o_mat_five_mean F L back third P Bs T pad Cf cf Λ hF hL hpad hO Dn hDn (fun x => by
      simpa only [out_o_mat_near, out_o_mat_price_symm F L back x] using
        hnear hF.two F.E L.I hF.env ht hh hp hsmall back x _ hdp)
  let Q := fun w : Fin 5→Phase=>charge N/z^2*out_o_mat_five_aux F L back third w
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
        fun w=>ENNReal.ofReal (charge N/z^2)*E.indicator (fun w=>ENNReal.ofReal (out_o_mat_five_aux F L back third w)) w := by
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
      Cp * |A|  * |B|  * |D| *Cn*logScale N^(4)*(N*scTau N^3*L.I.h*rr L) := by
    unfold m₀ Dn charge
    field_simp [hn.ne',hR.ne',hz₀.ne']

  rw [hscale]
  have hK' : Cp * |A|  * |B|  * |D| *Cn≤K := by unfold K; linarith
  gcongr <;> norm_num

end ChaosF.Proofs
