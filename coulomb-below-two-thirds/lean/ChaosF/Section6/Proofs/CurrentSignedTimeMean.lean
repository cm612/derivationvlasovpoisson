module
public import ChaosF.Section6.Proofs.CurrentSignedScoredForce
public import ChaosF.Section6.Proofs.CurrentSignedGate
public import ChaosF.Section6.Proofs.CurrentSignedReferenceJets
public import ChaosF.Section6.Proofs.CurrentSignedPairMeasurable

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace ENNReal NNReal
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

set_option maxHeartbeats 600000 in
/-- Signed fixed-time conditional mean of either fine force in the
current comparison. The same score and density replacement is made
at both endpoints of the fixed translation. -/
theorem current_signed_fixed_time_mean (M : ℝ) (hM : 2≤M) :
    ∃ K : ℝ,0<K ∧ ∀ {F : Pred} {N : ℕ} {Bs : ℕ→ℝ},
      ∀ (L : Restart N) (χ : ℝ→ℝ) (Zh : Config N) (i j : Fin N),i≠j →
      ∀ (P : Prof) (T pad Cf cf Λ : ℝ),F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→F.P.Ok →
      ∀ (t : ℝ),t∈Icc L.I.a L.I.b→
      Real.exp (max 1 Cf*scTau N)≤2→0<F.E.ε N→F.E.ε N≤scRho N→
      scRho N≤scRf N→0<scRf N→0<scBf N→scBf N≤1→8*scRf N≤scBf N→
      2*Cf*scTau N≤scBf N/2→
      ‖Tcur F L χ Zh i j t‖≤scRf N→‖Tcur F L χ Zh j i t‖≤scRf N→
      ∀ (y : Pos),‖y‖≤1→
      ∀ (b p : Pos→ℝ) (H D₀ : ℝ),0≤H→0≤D₀→D₀*scRf N≤1/2→9*H*scRf N≤1/16→
      (let X := frozenLeftPath F (N:=N) L.I.a (Zh i) t;
        ContDiff ℝ 2 X ∧
        (∀ x,‖iteratedFDeriv ℝ 2 X x‖≤H*scRf N^2) ∧
        ∀ x,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16)→
      ContDiffOn ℝ ∞ₛ b (ball (0:Pos) 3)→Measurable b→Integrable b→
      (∀ x,0≤b x)→(∀ x,1<‖x‖→b x=0)→
      (∀ x∈ball (0:Pos) 3,∀ j≤8,‖iteratedFDeriv ℝ j b x‖≤M)→
      Measurable p→(∀ x,0≤p x)→(∀ x,|p x-b x|≤D₀*scRf N*b x)→
      ∀ Lω : ℝ≥0,LipschitzWith Lω F.P.ω→
      ∀ shifted : Bool,
      let Z := fun x=>currentPairArray Zh i j (x,y)
      let Y := fun x=>if shifted then ycur F L χ Zh (Z x) i j t else (F.rel L.I.a (Z x) i j t).1
      let μ := volume.withDensity (fun x=>ENNReal.ofReal (p x))
      let w := if ‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N then min 1 ‖(F.rel L.I.a Zh i j F.α).2‖ else 0
      let B := (4*Real.pi*(2+max 0 (Bs 0)))*scRho N*K*scRf N^(-(3:ℝ))
      let C := 2*Cf+4*(3*Cf*D₀+8*Cf+8*(Lω:ℝ)*Cf)
      |∫ x,inner ℝ (fineK F.E F.Kt N (Y x)) (F.coef L.I.a (Z x) i j t) ∂μ|≤
        w*B*C*((scRho N/scRf N)^8+9*H*scRf N+scRf N/scBf N) := by
  obtain ⟨K,hK,hmean⟩ := current_signed_scored_force M hM
  refine ⟨K,hK,?_⟩
  intro F N Bs L χ Zh i j hij P T pad Cf cf Λ hF hL hP t ht hexp he heρ hρR hr hb hf₁ hsmall hvel
    hcur₁ hcur₂ y hy b p H D₀ hH hD₀ hε hη hX hbs hbm hbi hbn hb₀ hbJ hpm hpn hpb Lω hLω shifted Z Y μ w B C
  let R := scRf N
  let bf := scBf N
  let U := frozenLeftPath F (N:=N) L.I.a (Zh i) t
  let V := frozenLeftPath F (N:=N) L.I.a (Zh j) t y
  let δ := if shifted then Tcur F L χ Zh i j t-Tcur F L χ Zh j i t else 0
  let S := fun x=>F.coef L.I.a (Z x) i j t
  let v := min 1 ‖(F.rel L.I.a Zh i j F.α).2‖
  have hCf := hF.env.data.C_pos.le
  have hv : 0≤v := by unfold v; positivity
  have hB : 0≤B := by unfold B; have := he.le.trans heρ; positivity
  have hC : 0≤C := by unfold C; positivity
  have hLoss : 0≤(scRho N/scRf N)^8+9*H*scRf N+scRf N/scBf N := by positivity
  have ht' : t∈Icc L.I.a F.θ := ⟨ht.1,ht.2.trans (hL.suffix.trans hL.stop)⟩
  have hT : t∈Icc 0 F.E.T := ⟨hF.ok.start.trans (hL.start.trans ht.1),ht'.2.trans hF.ok.stop⟩
  have hZm : Measurable Z := Measurable.of_eval fun k=>
    (current_pair_array_continuous Zh i j k).measurable.comp (measurable_id.prodMk measurable_const)
  have hSm : Measurable S := by
    have h := (frozen_score_ext_meas L.I.a i j P Bs T pad Cf cf hF hP).comp
      (hZm.prodMk (measurable_const (a:=t)))
    convert h using 1
    funext x
    exact (frozen_score_ext_eq L.I.a i j (Z x,t) hT).symm
  have hY (x : Pos) : Y x=U x+δ-V := by
    have hZi : Z x i=((Zh i).1-R • x,(Zh i).2) := by simp [Z,currentPairArray,shift,R]
    have hZj : Z x j=((Zh j).1-R • y,(Zh j).2) := by
      simp [Z,currentPairArray,shift,R,Ne.symm hij]
    unfold Y δ
    split_ifs <;> simp only [ycur,Pred.rel,Pred.path,hZi,hZj,Prod.fst_sub,U,V,frozenLeftPath,R] <;> abel
  have hξ (x : Pos) (hx : ‖x‖≤1) :
      ∃ ξ : Fin N→Pos,(∀ k,‖ξ k‖≤1) ∧ Z x=shift Zh ξ := by
    refine ⟨fun k=>if k=i then x else if k=j then y else 0,?_ ,rfl⟩
    intro k
    change ‖if k=i then x else if k=j then y else 0‖≤1
    by_cases hi : k=i
    · simpa only [if_pos hi] using hx
    · by_cases hj : k=j
      · simpa only [if_neg hi,if_pos hj] using hy
      · simp only [if_neg hi,if_neg hj,norm_zero,zero_le_one]
  have hZero (hzero : ∀ x,‖x‖≤1→inner ℝ (fineK F.E F.Kt N (Y x)) (S x)=0) :
      (∫ x,inner ℝ (fineK F.E F.Kt N (Y x)) (S x) ∂μ)=0 := by
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul hpm.ennreal_ofReal
      (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
    have heq : (fun x=> (ENNReal.ofReal (p x)).toReal • inner ℝ (fineK F.E F.Kt N (Y x)) (S x))=0 := by
      funext x
      by_cases hx : ‖x‖≤1
      · simp [hzero x hx]
      · have hbz := hb₀ x (lt_of_not_ge hx)
        have hh := hpb x
        rw [hbz,mul_zero,sub_zero,abs_nonpos_iff] at hh
        simp [hh]
    rw [heq]
    exact integral_zero _ _
  by_cases hnear : ‖(F.rel L.I.a Zh i j t).1‖≤7*R
  swap
  · have hz := hZero (fun x hx=>by
      obtain ⟨ξ,hξ,hZ⟩ := hξ x hx
      have h := current_signed_coarse_gate F L χ Zh ξ hξ i j P Bs T pad Cf cf Λ hF hL hexp hr he heρ hρR
        t ht hcur₁ hcur₂ (lt_of_not_ge hnear)
      unfold Y
      split_ifs
      · rw [hZ,h.1,inner_zero_left]
      · rw [hZ,h.2,inner_zero_left])
    rw [hz,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by unfold w; split_ifs <;> positivity) hB) hC) hLoss
  by_cases hfast : bf/2≤‖(F.rel L.I.a Zh i j F.α).2‖
  swap
  · have hz := hZero (fun x hx=>by
      obtain ⟨ξ,hξ,hZ⟩ := hξ x hx
      unfold S
      rw [hZ,current_signed_slow_gate F L Zh ξ hξ i j P Bs T pad Cf cf hF hP hexp hb hsmall
        (le_of_not_ge hfast),inner_zero_right])
    rw [hz,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by unfold w; split_ifs <;> positivity) hB) hC) hLoss
  have hscore (x : Pos) (hx : ‖x‖≤1) :
      ‖F.coef L.I.a Zh i j t‖≤2*Cf*v ∧ ‖S x‖≤3*Cf*v ∧
      ‖S x-F.coef L.I.a Zh i j t‖≤(8*Cf+8*(Lω:ℝ)*Cf)*(R/bf)*v := by
    obtain ⟨ξ,hξ,hZ⟩ := hξ x hx
    have h := frozen_mean_concrete_score L.I.a Zh ξ hξ i j t ht' P Bs T pad Cf cf hF hP Lω hLω
      hexp hr hb hf₁ hsmall hvel hfast hnear
    simpa only [S,hZ,v,R,bf] using h
  have hS₀ := (hscore 0 (by simp)).1
  obtain ⟨hU,hU₂,hUn⟩ := hX
  have h := hmean hF.env.cut he heρ hF.ok.smoothed hr U b p H hH hU
    (fun x _=>hU₂ x) hUn hη hbs hbm hbi hbn hb₀ hbJ hpm hpn
    (D₀*R) ((8*Cf+8*(Lω:ℝ)*Cf)*(R/bf)*v) (3*Cf*v) (2*Cf*v)
    (by positivity) hε (by positivity) (by positivity) (by nlinarith [mul_nonneg hCf hv])
    hpb S (F.coef L.I.a Zh i j t) V δ hSm hS₀ (fun x hx=>(hscore x hx).2.1) (fun x hx=>(hscore x hx).2.2)
  have hEq : (fun x=>inner ℝ (fineK F.E F.Kt N (Y x)) (S x)) =
      fun x=>inner ℝ (fineK F.E F.Kt N (U x+δ-V)) (S x) := by funext x; rw [hY x]
  change |∫ x,inner ℝ (fineK F.E F.Kt N (Y x)) (S x) ∂μ|≤_
  rw [hEq]
  refine h.trans ?_
  have hw : w=v := by
    unfold R at hnear
    unfold w v
    rw [if_pos hnear]
  rw [hw]
  have hrc : R≤R/bf := (le_div_iff₀ hb).mpr (mul_le_of_le_one_right hr.le hf₁)
  have hErr := mul_le_mul_of_nonneg_left hrc (show 0≤D₀*(3*Cf*v) by positivity)
  change B*((scRho N/scRf N)^8+9*H*scRf N)*(2*Cf*v)+
    4*(D₀*R*(3*Cf*v)+(8*Cf+8*(Lω:ℝ)*Cf)*(R/bf)*v)*B≤
      v*B*C*((scRho N/scRf N)^8+9*H*scRf N+R/bf)
  unfold C R bf at hErr ⊢
  nlinarith only [hErr, mul_le_mul_of_nonneg_right hErr (show 0≤4*B by positivity),
    mul_nonneg (by positivity : 0≤(2*Cf)*v*B) (show 0≤scRf N/scBf N by positivity),
    mul_nonneg (by positivity : 0≤4*(3*Cf*D₀+8*Cf+8*(Lω:ℝ)*Cf)*B*v)
      (show 0≤(scRho N/scRf N)^8+9*H*scRf N by positivity)]

end ChaosF.Proofs
