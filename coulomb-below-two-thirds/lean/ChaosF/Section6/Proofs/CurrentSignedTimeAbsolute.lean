module
public import ChaosF.Section6.Proofs.CurrentSignedTimeMean
public import ChaosF.Section7.Proofs.SignedIncrOffsetMoment

@[expose] public section
namespace ChaosF.Proofs
open Set Metric MeasureTheory ChaosF.S6 ChaosF.S7
open scoped RealInnerProductSpace ENNReal NNReal

/-- The absolute conditional increment on one time slice is linear in
the frozen shift. Integration with the differentiated force loses only
the existing logarithm; the coarse velocity and visit supply the
occupation factor later. -/
theorem current_signed_fixed_time_absolute (Bs : ℕ→ℝ) :
    ∃ K K₀ K₁ : ℝ,0<K ∧ 0<K₀ ∧ 0<K₁ ∧ ∀ {F : Pred} {N : ℕ},
      ∀ (L : Restart N) (χ : ℝ→ℝ) (Zh : Config N) (i j : Fin N),i≠j →
      ∀ (P : Prof) (T pad Cf cf Λ : ℝ),F.Setup L.I.a P Bs T pad Cf cf N→L.Ok F Λ→F.P.Ok →
      ∀ t∈Icc L.I.a L.I.b,
      Real.exp (max 1 Cf*scTau N)≤2→0<F.E.ε N→F.E.ε N≤scRho N→
      scRho N≤scRf N→0<scRf N→0<scBf N→scBf N≤1→8*scRf N≤scBf N→
      2*Cf*scTau N≤scBf N/2→
      ‖Tcur F L χ Zh i j t‖≤scRf N→‖Tcur F L χ Zh j i t‖≤scRf N→
      ∀ (y : Pos),‖y‖≤1→∀ (p : Pos→ℝ) (B Δ : ℝ),0≤B→0≤Δ→
      ‖Tcur F L χ Zh i j t-Tcur F L χ Zh j i t‖≤Δ→Δ≤scRf N/8→
      Measurable p→(∀ x,0≤p x ∧ p x≤B)→(∀ x,1<‖x‖→p x=0)→
      (let X := frozenLeftPath F (N:=N) L.I.a (Zh i) t;
        ContDiff ℝ 2 X ∧ ∀ x,‖fderiv ℝ X x+scRf N • ContinuousLinearMap.id ℝ Pos‖≤scRf N/16)→
      ∀ Lω : ℝ≥0,LipschitzWith Lω F.P.ω→
      let Z := fun x=>currentPairArray Zh i j (x,y)
      let μ := volume.withDensity (fun x=>ENNReal.ofReal (p x))
      let w := if ‖(F.rel L.I.a Zh i j t).1‖≤7*scRf N then min 1 ‖(F.rel L.I.a Zh i j F.α).2‖ else 0
      let G := fun x=>inner ℝ (fineK F.E F.Kt N (ycur F L χ Zh (Z x) i j t)-
          fineK F.E F.Kt N (F.rel L.I.a (Z x) i j t).1) (F.coef L.I.a (Z x) i j t)
      Integrable G μ ∧ (∫ x,|G x| ∂μ)≤
        (3*Cf*w)*(Δ*(K*B*scRf N^(-(3:ℝ))*(K₀+K₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)))) := by
  obtain ⟨K,K₀,K₁,hK,hK₀,hK₁,habs⟩ := signed_incr_fine_weighted_offset Bs
  refine ⟨K,K₀,K₁,hK,hK₀,hK₁,?_⟩
  intro F N L χ Zh i j hij P T pad Cf cf Λ hF hL hP t ht hexp he heρ hρR hr hb hf₁ hsmall hvel hcur₁ hcur₂
    y hy p B Δ hB hΔ hδ hΔR hpm hpb hp₀ hX Lω hLω Z μ w G
  let R := scRf N
  let U := frozenLeftPath F (N:=N) L.I.a (Zh i) t
  let V := frozenLeftPath F (N:=N) L.I.a (Zh j) t y
  let Y := fun x=>U x-V
  let Q := fun _ : Pos=>Tcur F L χ Zh i j t-Tcur F L χ Zh j i t
  let S := fun x=>F.coef L.I.a (Z x) i j t
  let D := fun x=>fineK F.E F.Kt N (Y x+Q x)-fineK F.E F.Kt N (Y x)
  have hCf := hF.env.data.C_pos.le
  have hw : 0≤w := by unfold w; split_ifs <;> positivity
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
  have hY (x : Pos) : Y x=(F.rel L.I.a (Z x) i j t).1 := by
    have hi : Z x i=((Zh i).1-R • x,(Zh i).2) := by simp [Z,currentPairArray,shift,R]
    have hj : Z x j=((Zh j).1-R • y,(Zh j).2) := by simp [Z,currentPairArray,shift,R,Ne.symm hij]
    simp only [Y,U,V,frozenLeftPath,Pred.rel,Pred.path,hi,hj,Prod.fst_sub,R]
  have hYQ (x : Pos) : Y x+Q x=ycur F L χ Zh (Z x) i j t := by rw [hY]; unfold Q ycur; abel
  have hξ (x : Pos) (hx : ‖x‖≤1) :
      ∃ ξ : Fin N→Pos,(∀ k,‖ξ k‖≤1) ∧ Z x=shift Zh ξ := by
    refine ⟨fun k=>if k=i then x else if k=j then y else 0,?_ ,rfl⟩
    intro k
    change ‖if k=i then x else if k=j then y else 0‖≤1
    by_cases hi : k=i
    · simp only [if_pos hi]; exact hx
    · by_cases hj : k=j
      · simp only [if_neg hi,if_pos hj]; exact hy
      · simp only [if_neg hi,if_neg hj,norm_zero,zero_le_one]
  obtain ⟨hU,hUn⟩ := hX
  have hYc : ContDiff ℝ 2 Y := hU.sub contDiff_const
  have hYd (x : Pos) : DifferentiableAt ℝ Y x := hYc.differentiable (by norm_num) x
  have hYd' (x : Pos) : fderiv ℝ Y x=fderiv ℝ U x := ((hU.differentiable (by norm_num) x).hasFDerivAt.sub_const V).fderiv
  have hYn (x : Pos) (_ : x∈ball (0:Pos) 3) : ‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖≤1/8 := by
    have h := hUn x
    rw [←hYd' x,signed_incr_normalize_derivative Y R hr x (hYd x)] at h
    have h' : R*‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖≤R*(1/16:ℝ) := h.trans_eq (by unfold R; ring)
    exact (le_of_mul_le_mul_left h' hr).trans (by norm_num)
  have hScore (x : Pos) : 1<‖x‖ ∨ (1:ℝ)=0 ∨ D x=0 ∨ ‖S x‖≤3*Cf*w := by
    by_cases hx : ‖x‖≤1
    swap; exact Or.inl (lt_of_not_ge hx)
    obtain ⟨ξ,hξ,hZ⟩ := hξ x hx
    by_cases hnear : ‖(F.rel L.I.a Zh i j t).1‖≤7*R
    swap
    · have hg := current_signed_coarse_gate F L χ Zh ξ hξ i j P Bs T pad Cf cf Λ hF hL hexp hr he heρ hρR
        t ht hcur₁ hcur₂ (lt_of_not_ge hnear)
      have hD : D x=0 := by unfold D; rw [hYQ,hY,hZ,hg.1,hg.2,sub_self]
      exact Or.inr (Or.inr (Or.inl hD))
    by_cases hfast : scBf N/2≤‖(F.rel L.I.a Zh i j F.α).2‖
    swap
    · have hzero := current_signed_slow_gate F L Zh ξ hξ i j P Bs T pad Cf cf hF hP hexp hb hsmall
        (le_of_not_ge hfast) t
      refine Or.inr (Or.inr (Or.inr ?_))
      unfold S
      rw [hZ,hzero,norm_zero]
      positivity
    have h := frozen_mean_concrete_score L.I.a Zh ξ hξ i j t ht' P Bs T pad Cf cf hF hP Lω hLω
      hexp hr hb hf₁ hsmall hvel hfast hnear
    refine Or.inr (Or.inr (Or.inr ?_))
    unfold S w R at *
    rw [if_pos hnear,hZ]
    exact h.2.1
  have h := habs hF.env.cut he heρ hF.ok.smoothed Y Q S p (fun _=>1) R B Δ (3*Cf*w) hr hB hΔ
    (by positivity) hYc.continuous.measurable measurable_const hSm hpm measurable_const hpb hp₀
    (fun _=>⟨zero_le_one,le_rfl⟩) (fun _ _=>hδ) (fun x _=>hYd x)
    (fun _ _=>differentiableAt_const _) hYn (fun x _=>by rw [show fderiv ℝ Q x=0 from (hasFDerivAt_const (Tcur F L χ Zh i j t-Tcur F L χ Zh j i t) x).fderiv,norm_zero]; positivity)
    (hδ.trans hΔR) hScore
  have heq : (fun x=>(1:ℝ)*inner ℝ (D x) (S x))=G := by
    funext x
    unfold G D S
    rw [one_mul,hYQ,hY]
  rw [heq] at h
  exact h

end ChaosF.Proofs
