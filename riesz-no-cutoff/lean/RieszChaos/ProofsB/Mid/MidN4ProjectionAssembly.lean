module

public import RieszChaos.ProofsB.Mid.MidProjectionNorm

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

/-- Combine actual shifted full row, unshifted proper i row and
shifted-difference projections, keeping every combinatorial N power.
The unshifted k row is exactly zero, so the double row is entirely
the translated difference. -/
theorem mid_N4_projection_assembly {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 0<N) (V V₀ : X→X→X→ℝ)
    (hm : Measurable (fun q : X×X×X=>V q.1 q.2.1 q.2.2))
    (hm₀ : Measurable (fun q : X×X×X=>V₀ q.1 q.2.1 q.2.2))
    {B F I S J : ℝ} (hB : 0≤B) (hF : 0≤F) (hI : 0≤I) (hS : 0≤S) (hJ : 0≤J)
    (hb : ∀ i j k,|V i j k|≤B) (hb₀ : ∀ i j k,|V₀ i j k|≤B)
    (hj : ∀ i k,∫ j,V i j k ∂μ=0)
    (hk₀ : ∀ i j,midProjK μ V₀ i j=0)
    (hfull : (∫ q : X×X×X,V q.1 q.2.1 q.2.2^2 ∂(μ.prod (μ.prod μ)))≤F^2)
    (hi₀ : (∫ q : X×X,midProjI μ V₀ q.1 q.2^2 ∂(μ.prod μ))≤I^2)
    (hiD : (∫ q : X×X,midProjI μ (fun i j k=>V i j k-V₀ i j k) q.1 q.2^2 ∂(μ.prod μ))≤S^2)
    (hkD : (∫ q : X×X,midProjK μ (fun i j k=>V i j k-V₀ i j k) q.1 q.2^2 ∂(μ.prod μ))≤S^2)
    (hjD : (∫ j,midProjIK μ (fun i j k=>V i j k-V₀ i j k) j^2 ∂μ)≤J^2) :
    (∫ Z : Fin N→X,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤720*(F/Real.sqrt N+I+S+Real.sqrt N*J)^2 := by
  let D (i j k : X) := V i j k-V₀ i j k
  let ρ := μ.prod μ
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hs : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos_of_pos hn
  have hmD : Measurable (fun q : X×X×X=>D q.1 q.2.1 q.2.2) := hm.sub hm₀
  have hbD (i j k : X) : |D i j k|≤2*B := (abs_sub _ _).trans (by linarith [hb i j k,hb₀ i j k])
  have hbounded {Y : Type} [MeasurableSpace Y] (ρ : Measure Y) [IsProbabilityMeasure ρ]
      (F : Y→ℝ) (hm : Measurable F) (B : ℝ) (hb : ∀ x,|F x|≤B) : Integrable F ρ :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun x=>by simpa [Real.norm_eq_abs] using hb x)
  have hIeq (j k : X) : midProjI μ V j k=midProjI μ V₀ j k+midProjI μ D j k := by
    have hV := hbounded μ (fun i=>V i j k) (hm.comp (measurable_id.prodMk (measurable_const (a:=(j,k))))) B (fun i=>hb i j k)
    have hV₀ := hbounded μ (fun i=>V₀ i j k) (hm₀.comp (measurable_id.prodMk (measurable_const (a:=(j,k))))) B (fun i=>hb₀ i j k)
    unfold midProjI D
    rw [integral_sub hV hV₀]
    ring
  have hKeq (i j : X) : midProjK μ V i j=midProjK μ D i j := by
    have hV := hbounded μ (fun k=>V i j k) (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) B (fun k=>hb i j k)
    have hV₀ := hbounded μ (fun k=>V₀ i j k) (hm₀.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))) B (fun k=>hb₀ i j k)
    have he := hk₀ i j
    unfold midProjK at he
    unfold midProjK D
    rw [integral_sub hV hV₀,he,sub_zero]
  have hJeq (j : X) : midProjIK μ V j=midProjIK μ D j := by unfold midProjIK; simp_rw [hKeq]
  have hmI₀ : Measurable (fun q : X×X=>midProjI μ V₀ q.1 q.2) :=
    (hm₀.comp (measurable_swap : Measurable (fun q : (X×X)×X=>(q.2,q.1)))).stronglyMeasurable.integral_prod_right'.measurable
  have hmID : Measurable (fun q : X×X=>midProjI μ D q.1 q.2) :=
    (hmD.comp (measurable_swap : Measurable (fun q : (X×X)×X=>(q.2,q.1)))).stronglyMeasurable.integral_prod_right'.measurable
  have hboundI (W : X→X→X→ℝ) (hw : Measurable (fun q : X×X×X=>W q.1 q.2.1 q.2.2))
      {b : ℝ} (hWb : ∀ i j k,|W i j k|≤b) (j k : X) : |midProjI μ W j k|≤b := by
    have h := hbounded μ (fun i=>W i j k) (hw.comp (measurable_id.prodMk (measurable_const (a:=(j,k))))) b (fun i=>hWb i j k)
    exact abs_integral_le_integral_abs.trans ((integral_mono h.abs (integrable_const _) (fun i=>hWb i j k)).trans_eq (by simp))
  have hSq0 : Integrable (fun q : X×X=>midProjI μ V₀ q.1 q.2^2) ρ :=
    hbounded ρ _ (hmI₀.pow_const 2) (B^2) (fun q=>by rw [abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hboundI V₀ hm₀ hb₀ q.1 q.2) 2)
  have hSqD : Integrable (fun q : X×X=>midProjI μ D q.1 q.2^2) ρ :=
    hbounded ρ _ (hmID.pow_const 2) ((2*B)^2) (fun q=>by rw [abs_of_nonneg (sq_nonneg _),←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hboundI D hmD hbD q.1 q.2) 2)
  have hIbound : (∫ q : X×X,midProjI μ V q.1 q.2^2 ∂ρ)≤2*I^2+2*S^2 := by
    have H := integral_mono_of_nonneg (μ:=ρ) (ae_of_all _ fun q=>sq_nonneg (midProjI μ V q.1 q.2))
      ((hSq0.const_mul 2).add (hSqD.const_mul 2)) (ae_of_all _ fun q=>by
        change midProjI μ V q.1 q.2^2≤2*midProjI μ V₀ q.1 q.2^2+2*midProjI μ D q.1 q.2^2
        rw [hIeq]
        nlinarith [sq_nonneg (midProjI μ V₀ q.1 q.2-midProjI μ D q.1 q.2)])
    change _ ≤ ∫ q : X×X,2*midProjI μ V₀ q.1 q.2^2+2*midProjI μ D q.1 q.2^2 ∂ρ at H
    rw [integral_add (hSq0.const_mul 2) (hSqD.const_mul 2),integral_const_mul,integral_const_mul] at H
    exact H.trans (by linarith [hi₀,hiD])
  have H := mid_projection_raw_moment (show 1≤N by omega) hm hB hb hj
  refine H.trans ?_
  rw [show (fun q : X×X=>midProjK μ V q.1 q.2^2)=(fun q : X×X=>midProjK μ D q.1 q.2^2) from funext fun q=>by rw [hKeq],
    show (fun j=>midProjIK μ V j^2)=(fun j=>midProjIK μ D j^2) from funext fun j=>by rw [hJeq]]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hfull (inv_nonneg.mpr hn.le)) hIbound) hkD) (mul_le_mul_of_nonneg_left hjD hn.le)) (by norm_num : (0:ℝ)≤240)).trans ?_
  have he1 : (N:ℝ)⁻¹*F^2=(F/Real.sqrt (N:ℝ))^2 := by field_simp; rw [Real.sq_sqrt hn.le]; ring
  have he2 : (N:ℝ)*J^2=(Real.sqrt (N:ℝ)*J)^2 := by rw [mul_pow,Real.sq_sqrt hn.le]
  rw [he1,he2]
  let a := F/Real.sqrt (N:ℝ)
  let b := Real.sqrt (N:ℝ)*J
  have ha : 0≤a := by unfold a; positivity
  have hb : 0≤b := by unfold b; positivity
  change 240*(a^2+(2*I^2+2*S^2)+S^2+b^2)≤720*(a+I+S+b)^2
  nlinarith [mul_nonneg ha hI,mul_nonneg ha hS,mul_nonneg ha hb,mul_nonneg hI hS,mul_nonneg hI hb,mul_nonneg hS hb]

end RieszChaos.ProofsB
