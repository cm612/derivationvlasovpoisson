module
public import ChaosF.Section7.Proofs.SignedIncrConditionalFiber
public import ChaosF.Section7.Proofs.SignedIncrSignedSlice
public import ChaosF.Section7.Proofs.SignedIncrReferenceJets

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped NNReal ENNReal RealInnerProductSpace
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- Actual conditional signed fibre, with the two smooth weight
proxies supplied separately. The coarse score is paid only on a
slice with a nonzero fine difference. -/
theorem signed_incr_conditional_signed_fiber (Bs : ℕ → ℝ) (J₀ : ℝ) (hJ₀ : 1 ≤ J₀) :
    ∃ C : ℝ, 0<C ∧
    ∀ {F : Pred} {N n : ℕ} (L : Restart N) (χ : ℝ → ℝ) (Zh : Config N)
    (P : Prof) (T pad Cf cf : ℝ) (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (hP : F.P.Ok) {Λ : ℝ} (hL : L.Ok F Λ) (hρ : F.E.ε N ≤ scRho N)
    (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (ξ : Fin N → Pos)
    (A : Finset (Fin n)) (ω : Fin n → Pos × Pos) (e : Fin n) (y : Pos)
    (hne : (M e).1 ≠ (M e).2) (t : ℝ) (ht : t ∈ Icc L.I.b L.T')
    (p b u v : Pos → ℝ) (B B₁ B₂ B₃ V E δp δm : ℝ)
    (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hV : 0 ≤ V) (hE : 0 ≤ E) (hδp : 0 ≤ δp) (hδm : 0 ≤ δm)
    (hp : Measurable p) (hb : Measurable b)
    (hpb : ∀ x,0 ≤ p x ∧ 0 ≤ b x ∧ b x ≤ B) (hb₀ : ∀ x,1<‖x‖ → b x=0)
    (hp' : ∀ x,|p x-b x| ≤ δp*b x)
    (hunit : ∀ x,u x ∈ Icc (0:ℝ) 1 ∧ v x ∈ Icc (0:ℝ) 1)
    (hbC : ContDiffOn ℝ 2 b (ball (0:Pos) 3))
    (huC : ContDiffOn ℝ 2 u (ball (0:Pos) 3))
    (hvC : ContDiffOn ℝ 2 v (ball (0:Pos) 3))
    (hbJ : ∀ x ∈ ball (0:Pos) 3,∀ k ≤ (2:ℕ),‖iteratedFDeriv ℝ k b x‖ ≤ B₁)
    (huJ : ∀ x ∈ ball (0:Pos) 3,∀ k ≤ (2:ℕ),‖iteratedFDeriv ℝ k u x‖ ≤ B₂)
    (hvJ : ∀ x ∈ ball (0:Pos) 3,∀ k ≤ (2:ℕ),‖iteratedFDeriv ℝ k v x‖ ≤ B₃)
    (K : ℝ≥0) (hK : LipschitzWith K F.P.ω)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hb₁ : scBf N ≤ 1) (hs : 8*scRf N ≤ scBf N) (hv₀ : 2*Cf*scTau N ≤ scBf N/2)
    (hrho : scRho N ≤ scRf N/2) (hVR : V ≤ scRf N/8)
    (ψ : Pos → Pos),
    let s := L.I.a
    let i := (M e).1
    let j := (M e).2
    let R := scRf N
    let w := min 1 ‖(F.rel s Zh i j F.α).2‖
    let Z (x : Pos) := shift Zh (freeze M A e (glue M ξ (Function.update ω e (x,y))))
    let Z₀ (x : Pos) := frozenRawArray Zh M ξ A ω e x
    let Y₀ (x : Pos) := (F.path s (Z₀ x) i t+F.corr s (Z₀ x) i j t).1
    let Q (x : Pos) := Qhat F L χ Zh (signedIncrRawLeft Zh M ξ A ω e x y) i j t
    let Y' (x : Pos) := ypos F L false (Z x) i j t
    let Q' (x : Pos) := Qhat F L χ Zh (Z x) i j t
    let D := fineK F.E F.Kt N
    let m := fun x => F.mult s (Z x) i j*F.mark s (Z x) L.Em i j
    scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖ →
    (∀ x,‖x‖ ≤ 1 → F.den s (Z x) i j=1) →
    (∀ x,‖x‖ ≤ 1 → |m x-u x*v x| ≤ δm) →
    (∀ x ∈ ball (0:Pos) 3,DifferentiableAt ℝ (frozenNormalize R Y₀) x) →
    (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ (frozenNormalize R Y₀) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
    ContDiffOn ℝ 2 Q (ball (0:Pos) 3) →
    (∀ x ∈ ball (0:Pos) 3,∀ k ≤ (2:ℕ),‖iteratedFDeriv ℝ k Q x‖ ≤ V) →
    ψ 0=0 → ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) →
    (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
    (∀ x ∈ ball (0:Pos) 3,∀ k : ℕ,1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k ψ x‖ ≤ J₀) →
    (∀ x ∈ ball (0:Pos) 3,dist (frozenNormalize R Y₀ x) (ψ x) ≤ E) →
    (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ (frozenNormalize R Y₀) x-fderiv ℝ ψ x‖ ≤ E) →
    |∫ x, (charge N*m x)*inner ℝ (D (Y' x+Q' x)-D (Y' x)) (F.coef s (Z x) i j t)
      ∂((volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x)))| ≤ 
      C*(charge N/R^3*V)*w*(1+Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)*
        (B₁*B₂*B₃*(2*Cf)*((scRho N/R)^2+E+V/R)+
          B*(δp*(3*Cf)+δm*(3*Cf)+(8*Cf+8*(K:ℝ)*Cf)*(R/scBf N))) := by
  obtain ⟨C,hC,hf⟩ := signed_incr_signed_slice Bs J₀ hJ₀
  refine ⟨C,hC,?_⟩
  intro F N n L χ Zh P T pad Cf cf h hP Λ hL hρ M hM ξ A ω e y hne t ht
    p b u v B B₁ B₂ B₃ V E δp δm hB hB₁ hB₂ hB₃ hV hE hδp hδm hp hb hpb hb₀ hp'
    hunit hbC huC hvC hbJ huJ hvJ K hK hexp hb₁ hs hv₀ hrho hVR ψ
  dsimp only
  intro hw hden hm' hYd hYn hQ hQJ hψ₀ hψ hψn hψJ hval hder
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let R := scRf N
  let A₀ := fun x => freeze M A e (glue M ξ (Function.update ω e (x,y)))
  let Z := fun x => shift Zh (A₀ x)
  let Z₀ := fun x => frozenRawArray Zh M ξ A ω e x
  let Zr := fun x => signedIncrRawLeft Zh M ξ A ω e x y
  let Y₀ := fun x => (F.path s (Z₀ x) i t+F.corr s (Z₀ x) i j t).1
  let Y := fun x => Y₀ x-(F.pred s (Z 0) j i t).1
  let Q := fun x => Qhat F L χ Zh (Zr x) i j t
  let D := fineK F.E F.Kt N
  let Δ := fun x => D (Y x+Q x)-D (Y x)
  let W := fun x => F.coef s (Z x) i j t
  let W₀ := F.coef s Zh i j t
  let m := fun x => F.mult s (Z x) i j*F.mark s (Z x) L.Em i j
  let ν := (volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x))
  let w := min 1 ‖(F.rel s Zh i j F.α).2‖
  have hw₀ : 0 ≤ w := le_min zero_le_one (norm_nonneg _)
  have hN : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hR : 0<R := Real.rpow_pos_of_pos hN _
  have hbpos : 0<scBf N := Real.rpow_pos_of_pos hN _
  have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hN _
  have hCf := h.env.data.C_pos.le
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hta : t ∈ Icc s F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have hZ : Measurable Z := by
    apply (xv_glue_freeze_shift_meas Zh ξ M A e).comp
    apply measurable_pi_iff.mpr
    intro k
    by_cases hk : k=e
    · subst k
      simpa only [Function.update_self, id_eq] using measurable_id.prodMk (measurable_const (a:=y))
    · simpa only [Function.update_of_ne hk] using (measurable_const (a:=ω k))
  have hYm : Measurable Y := signed_incr_raw_left_measurable s Zh M ξ A ω e _ P Bs T pad Cf cf h t hta
  have hZrm : Measurable Zr := by
    have he : Zr=signedIncrRawProbe Zh (A₀ 0) i :=
      funext (fun x => signed_incr_raw_left_probe Zh M ξ A ω e x y)
    rw [he]
    exact (signed_incr_raw_probe_continuous _ _ _).measurable
  obtain ⟨Qc,hQm,hQe⟩ := signed_incr_qhat_measurable L χ Zh P Bs T pad Cf cf h hL i j
  have hQm' : Measurable Q := by
    have he : Q = fun x => Qc (Zr x,t) := funext (fun x => (hQe (Zr x) t ht).symm)
    rw [he]
    exact hQm.comp (hZrm.prodMk measurable_const)
  have hWm : Measurable W := (signed_incr_coef_measurable_at s P Bs T pad Cf cf h hP i j t hta).comp hZ
  have hmm : Measurable m := by
    have hsw : s ∈ paddedWindow F.E.T pad :=
      ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
    have hwin : Icc F.α F.θ ⊆ paddedWindow F.E.T pad := fun x hx =>
      ⟨by linarith [h.env.data.pad_pos,h.ok.start,hx.1],by linarith [h.env.data.pad_pos,h.ok.stop,hx.2]⟩
    exact ((predMult_continuous F h.env h.ok hP h.mem (by exact_mod_cast hN) i j).measurable.mul
      (marker_measurable F h.env hP hsw hwin _ hL.em_mem i j)).comp hZ
  obtain ⟨hY,hY'⟩ := signed_incr_probe_sub_geometry Y₀ (F.pred s (Z 0) j i t).1 R hR hYd hYn
  have hnorm : frozenNormalize R Y=frozenNormalize R Y₀ :=
    signed_incr_normalize_sub_const Y₀ _ R
  have hψLip := signed_incr_reference_lip_deriv ψ J₀ hψ (fun x hx => hψJ x hx 2 (by norm_num) (by norm_num))
  have hQ₀ (x : Pos) (hx : ‖x‖ ≤ 1) : ‖Q x‖ ≤ R/2 := by
    have h := hQJ x (mem_ball.mpr (by rw [dist_zero_right]; linarith)) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (hVR.trans (by linarith))
  have hraw (x : Pos) (hx : ‖x‖ ≤ 1) :
      (F.dz s (Z x) i j t).1=Y x ∧ Qhat F L χ Zh (Z x) i j t=Q x :=
    ⟨signed_incr_relative_raw_left s t Zh M hM ξ A ω e x y hx hne (hden x hx),
      by unfold Q Zr; rw [signed_incr_raw_left_eq Zh M hM ξ A ω e x y hx]⟩
  have hscore (x : Pos) (hx : ‖x‖ ≤ 1) (hΔ : Δ x ≠ 0) :
      ‖W₀‖ ≤ 2*Cf*w ∧ ‖W x‖ ≤ 3*Cf*w ∧
        ‖W x-W₀‖ ≤ (8*Cf+8*(K:ℝ)*Cf)*(R/scBf N)*w := by
    have hh := signed_incr_coarse_score_on_difference s Zh (A₀ x) (signed_incr_frozen_unit M ξ A
      (Function.update ω e (x,y)) e) P Bs T pad Cf cf h hP K hK hexp hR hbpos hb₁ hs hv₀
      i j t hta hw D (scRho N) hrho (fun _ hz => cap_fine_support h.env.cut h.ok.smoothed hε hρ hz.le) (Q x) (hQ₀ x hx)
    have hΔ' : D ((F.dz s (Z x) i j t).1+Q x)-D ((F.dz s (Z x) i j t).1) ≠ 0 := by
      rw [(hraw x hx).1]
      exact hΔ
    exact (hh hΔ').2
  have hunitm (x : Pos) : m x ∈ Icc (0:ℝ) 1 := signed_incr_weight_unit L (Z x) hL hP i j
  have hzero (x : Pos) (hx : 1<‖x‖) : p x=0 := by
    have hh := (hp' x).trans_eq (by rw [hb₀ x hx,mul_zero])
    exact abs_eq_zero.mp (le_antisymm (by simpa only [hb₀ x hx,sub_zero] using hh) (abs_nonneg _))
  have hνs : ν {x | 1<‖x‖}=0 := by
    unfold ν
    rw [withDensity_apply _ (measurableSet_lt measurable_const continuous_norm.measurable)]
    have hh : (fun x => ENNReal.ofReal (p x)) =ᵐ[(volume : Measure Pos).restrict {x | 1<‖x‖}] fun _ => 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const continuous_norm.measurable)] with x hx
      rw [hzero x hx,ENNReal.ofReal_zero]
    rw [lintegral_congr_ae hh,lintegral_zero]
  have hae : ∀ᵐ x ∂ν, ‖x‖ ≤ 1 := by
    simpa only [mem_setOf_eq,not_lt] using (measure_eq_zero_iff_ae_notMem.mp hνs)
  have he :
      (∫ x,(charge N*m x)*inner ℝ (D ((F.dz s (Z x) i j t).1+Qhat F L χ Zh (Z x) i j t)-
        D ((F.dz s (Z x) i j t).1)) (W x) ∂ν)=charge N*(∫ x,m x*inner ℝ (Δ x) (W x) ∂ν) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hae] with x hx
    rw [(hraw x hx).1,(hraw x hx).2]
    unfold Δ
    ring
  change |∫ x,(charge N*m x)*inner ℝ (D ((F.dz s (Z x) i j t).1+Qhat F L χ Zh (Z x) i j t)-
    D ((F.dz s (Z x) i j t).1)) (W x) ∂ν| ≤ _
  rw [he,abs_mul,abs_of_nonneg hq]
  by_cases hΔ₀ : ∀ x,‖x‖ ≤ 1 → Δ x=0
  · have hz : (∫ x,m x*inner ℝ (Δ x) (W x) ∂ν)=0 := by
      rw [←integral_zero (α:=Pos) (G:=ℝ) (μ:=ν)]
      apply integral_congr_ae
      filter_upwards [hae] with x hx
      rw [hΔ₀ x hx,inner_zero_left,mul_zero]
    rw [hz,abs_zero,mul_zero]
    have hr : 1 ≤ (2*scRho N)/(F.E.ε N) := (le_div_iff₀ hε).2 (by linarith)
    have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) hr
    positivity
  push_neg at hΔ₀
  obtain ⟨x,hx,hx'⟩ := hΔ₀
  let δw := (8*Cf+8*(K:ℝ)*Cf)*(R/scBf N)*w
  have hdw : 0 ≤ δw := by unfold δw; positivity
  have hh := hf h.env.cut hε hρ h.ok.smoothed Y Q ψ W W₀ p b u v m R B B₁ B₂ B₃ V E
    (3*Cf*w) (2*Cf*w) δp δm δw hR hB hB₁ hB₂ hB₃ hV hE (by positivity) (by positivity)
    hδp hδm hdw hYm hQm' hWm hp hb hmm hpb hb₀ hp' (fun x => ⟨hunitm x,hunit x⟩)
    hm' hbC huC hvC hbJ huJ hvJ hY hQ hQJ hVR hY' hψ₀ hψ hψn hψJ hψLip
    (by rw [hnorm]; exact hval) (by rw [hnorm]; exact hder)
    (fun x hx hd => (hscore x hx hd).2) (hscore x hx hx').1
  exact (mul_le_mul_of_nonneg_left hh hq).trans_eq (by unfold δw; ring)

end ChaosF.S7
