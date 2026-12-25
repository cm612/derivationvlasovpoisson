module
public import ChaosF.Section7.Proofs.SignedIncrFineSignedSpatial
public import ChaosF.Section7.Proofs.SignedIncrSignedReplacement
public import ChaosF.Section7.Proofs.SignedIncrAmplitudeProduct

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6
open scoped NNReal ENNReal RealInnerProductSpace
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- One signed slice after factoring its three smooth reference
weights. The replacement costs use only the absolute spatial mean;
the spatial cancellation is evaluated only on the reference data. -/
theorem signed_incr_signed_slice (Bs : ℕ → ℝ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0<C ∧ ∀ {F : Pred} {N : ℕ}, Cutoff F.E.ζ → 0<F.E.ε N →
    F.E.ε N ≤ scRho N → IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
    ∀ (Y Q ψ W : Pos → Pos) (W₀ : Pos) (p b u v m : Pos → ℝ)
      (R B B₁ B₂ B₃ V E H J δp δm δw : ℝ),
    0<R → 0 ≤ B → 0 ≤ B₁ → 0 ≤ B₂ → 0 ≤ B₃ → 0 ≤ V → 0 ≤ E → 0 ≤ H → 0 ≤ J →
    0 ≤ δp → 0 ≤ δm → 0 ≤ δw →
    Measurable Y → Measurable Q → Measurable W → Measurable p → Measurable b → Measurable m →
    (∀ x,0 ≤ p x ∧ 0 ≤ b x ∧ b x ≤ B) → (∀ x,1<‖x‖ → b x=0) →
    (∀ x, |p x-b x| ≤ δp*b x) →
    (∀ x,m x ∈ Icc (0:ℝ) 1 ∧ u x ∈ Icc (0:ℝ) 1 ∧ v x ∈ Icc (0:ℝ) 1) →
    (∀ x,‖x‖ ≤ 1 → |m x-u x*v x| ≤ δm) →
    ContDiffOn ℝ 2 b (ball (0:Pos) 3) →
    ContDiffOn ℝ 2 u (ball (0:Pos) 3) →
    ContDiffOn ℝ 2 v (ball (0:Pos) 3) →
    (∀ x ∈ ball (0:Pos) 3,∀ j ≤ (2:ℕ),‖iteratedFDeriv ℝ j b x‖ ≤ B₁) →
    (∀ x ∈ ball (0:Pos) 3,∀ j ≤ (2:ℕ),‖iteratedFDeriv ℝ j u x‖ ≤ B₂) →
    (∀ x ∈ ball (0:Pos) 3,∀ j ≤ (2:ℕ),‖iteratedFDeriv ℝ j v x‖ ≤ B₃) →
    (∀ x ∈ ball (0:Pos) 3,DifferentiableAt ℝ Y x) → ContDiffOn ℝ 2 Q (ball (0:Pos) 3) →
    (∀ x ∈ ball (0:Pos) 3,∀ j ≤ (2:ℕ),‖iteratedFDeriv ℝ j Q x‖ ≤ V) → V ≤ R/8 →
    (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
    ψ 0=0 → ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) →
    (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
    (∀ x ∈ ball (0:Pos) 3,∀ j : ℕ,1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) →
    (∀ x ∈ ball (0:Pos) 3,∀ z ∈ ball (0:Pos) 3,‖fderiv ℝ ψ x-fderiv ℝ ψ z‖ ≤ M*dist x z) →
    (∀ x ∈ ball (0:Pos) 3,dist (frozenNormalize R Y x) (ψ x) ≤ E) →
    (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ (frozenNormalize R Y) x-fderiv ℝ ψ x‖ ≤ E) →
    let D := fineK F.E F.Kt N
    let Δ := fun x => D (Y x+Q x)-D (Y x)
    (∀ x,‖x‖ ≤ 1 → Δ x ≠ 0 → ‖W x‖ ≤ H ∧ ‖W x-W₀‖ ≤ δw) →
    ‖W₀‖ ≤ J →
    |∫ x,m x*inner ℝ (Δ x) (W x) ∂((volume : Measure Pos).withDensity
      (fun x => ENNReal.ofReal (p x)))| ≤ 
      C*(V/R^3)*(1+Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)*
        (B₁*B₂*B₃*J*((scRho N/R)^2+E+V/R)+B*(δp*H+δm*H+δw)) := by
  obtain ⟨Cs,L₀,L₁,hCs,hL₀,hL₁,hs⟩ := signed_incr_fine_signed_spatial Bs M hM
  obtain ⟨Ca,K₀,K₁,hCa,hK₀,hK₁,ha⟩ := signed_incr_fine_absolute_spatial Bs
  let C := 1+64*Cs*(L₀+L₁)+Ca*(K₀+K₁)
  refine ⟨C,by unfold C; positivity,?_⟩
  intro F N hζ hε hερ hsm Y Q ψ W W₀ p b u v m R B B₁ B₂ B₃ V E H J δp δm δw
    hR hB hB₁ hB₂ hB₃ hV hE hH hJ hδp hδm hδw hYm hQm hWm hp hb hm hpb hb₀ hp'
    hunit hm' hbC huC hvC hbJ huJ hvJ hY hQ hQJ hVR hYn hψ₀ hψ hψn hψJ hψLip hval hder D Δ hW hW₀
  classical
  let U := ball (0:Pos) 3
  let S := closedBall (0:Pos) 1
  let c := S.indicator (fun _ => (1:ℝ))
  let m₀ := U.indicator (fun x => u x*v x)
  let b₀ := fun x => b x*u x*v x
  let k := Real.logb 2 ((2*scRho N)/(F.E.ε N))+2
  let ℓ := 1+Real.logb 2 ((2*scRho N)/(F.E.ε N))+2
  let δ := (scRho N/R)^2+E+V/R
  have hk : 0 ≤ k := by
    have hr : 1 ≤ (2*scRho N)/(F.E.ε N) := (le_div_iff₀ hε).2 (by linarith)
    unfold k
    linarith [Real.logb_nonneg (by norm_num : (1:ℝ)<2) hr]
  have hℓeq : ℓ=1+k := by unfold ℓ k; ring
  have hℓ : 0 ≤ ℓ := by rw [hℓeq]; linarith
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hc : Measurable c := measurable_const.indicator measurableSet_closedBall
  have hm₀ : Measurable m₀ := by
    have he : m₀=U.piecewise (fun x => u x*v x) (fun _ => 0) := by
      funext x
      by_cases hx : x∈U <;> simp [m₀,hx]
    rw [he]
    exact ContinuousOn.measurable_piecewise (huC.mul hvC).continuousOn continuousOn_const measurableSet_ball
  have hcs : ∀ x,c x ∈ Icc (0:ℝ) 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [c,indicator_of_mem,indicator_of_notMem,hx]
  have hm₀' (x : Pos) : m₀ x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ U
    · rw [show m₀ x=u x*v x from indicator_of_mem hx _]
      exact ⟨mul_nonneg (hunit x).2.1.1 (hunit x).2.2.1,
        mul_le_one₀ (hunit x).2.1.2 (hunit x).2.2.1 (hunit x).2.2.2⟩
    · simp [m₀,indicator_of_notMem hx]
  have hS : S ⊆ U := closedBall_subset_ball (by norm_num)
  have hSc (x : Pos) (hx : c x ≠ 0) : x ∈ S := by
    by_contra hn
    exact hx (indicator_of_notMem hn _)
  have hbs (x : Pos) : b x*c x*m₀ x=b₀ x := by
    by_cases hx : x ∈ S
    · simp [b₀,c,m₀,indicator_of_mem hx,indicator_of_mem (hS hx),mul_assoc]
    · have hlarge : 1<‖x‖ := by simpa [S,mem_closedBall,dist_zero_right] using hx
      simp [b₀,hb₀ x hlarge]
  have hb₀m : Measurable b₀ := by
    rw [show b₀ = fun x => b x*c x*m₀ x from funext (fun x => (hbs x).symm)]
    exact (hb.mul hc).mul hm₀
  have hb₀B (x : Pos) : 0 ≤ b₀ x ∧ b₀ x ≤ B := by
    rw [←hbs]
    exact ⟨by have := (hpb x).2.1; have := (hcs x).1; have := (hm₀' x).1; positivity,
      ((mul_le_of_le_one_right (mul_nonneg (hpb x).2.1 (hcs x).1) (hm₀' x).2).trans
        (mul_le_of_le_one_right (hpb x).2.1 (hcs x).2)).trans (hpb x).2.2⟩
  have hb₀s (x : Pos) (hx : 1<‖x‖) : b₀ x=0 := by unfold b₀; rw [hb₀ x hx,zero_mul,zero_mul]
  have hQd (x : Pos) (hx : x ∈ U) : DifferentiableAt ℝ Q x :=
    (hQ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)
  have hQ₀ (x : Pos) (hx : x ∈ U) : ‖Q x‖ ≤ V := by
    simpa only [norm_iteratedFDeriv_zero] using hQJ x hx 0 (by norm_num)
  have hQ₁ (x : Pos) (hx : x ∈ U) : ‖fderiv ℝ Q x‖ ≤ V := by
    simpa only [norm_iteratedFDeriv_one] using hQJ x hx 1 (by norm_num)
  obtain ⟨hAM,hA⟩ := ha hζ hε hερ hsm Y Q b R B V hR hB hV hYm hQm hb
    (fun x => (hpb x).2.1) (fun x => (hpb x).2.2) hb₀ hQ₀ hY hQd hYn
    (fun x hx => (hQ₁ x hx).trans hVR) ((hQ₀ 0 (mem_ball_self (by norm_num))).trans hVR)
  obtain ⟨hAreg,hAj⟩ := signed_incr_rank_amplitude_budget b u v Q W₀ U isOpen_ball
    B₁ B₂ B₃ V hB₁ hB₂ hB₃ hV hbC huC hvC hQ hbJ huJ hvJ hQJ
  let L := 64*B₁*B₂*B₃*V*‖W₀‖
  have hsign := hs hζ hε hερ hsm Y Q ψ b₀ W₀ R B V L E hR hB hV (by unfold L; positivity) hE
    hYm hQm hb₀m (fun x => (hb₀B x).1) (fun x => (hb₀B x).2) hb₀s hY hQd hQ₀ hQ₁ hVR
    hYn hψ₀ hψ hψn hψJ hψLip hval hder hAreg hAj
  have hΔm : Measurable Δ := by
    have hD : Continuous D := (ChaosF.Proofs.pi_core_continuous hζ hε).sub hsm.smooth.continuous
    exact (hD.measurable.comp (hYm.add hQm)).sub (hD.measurable.comp hYm)
  have hrep := signed_incr_signed_replacement p b c m m₀ Δ W W₀ hp hb hc hm hm₀ hΔm hWm
    (fun x => ⟨(hpb x).1,(hpb x).2.1⟩) hcs (fun x => ⟨(hunit x).1,hm₀' x⟩)
    δp δm δw H J _ _ hδp hδm hδw hH hJ hp'
    (fun x hx => by
      have hs := hSc x hx
      rw [show m₀ x=u x*v x from indicator_of_mem (hS hs) _]
      exact hm' x (by simpa [S,mem_closedBall,dist_zero_right] using hs))
    (fun x hx hd => hW x (by simpa [S,mem_closedBall,dist_zero_right] using hSc x hx) hd)
    hW₀ hAM hA (by simpa only [hbs] using hsign)
  have heq : (∫ x,m x*inner ℝ (Δ x) (W x) ∂((volume : Measure Pos).withDensity
      (fun x => ENNReal.ofReal (p x)))) =
      ∫ x,(c x*m x)*inner ℝ (Δ x) (W x) ∂((volume : Measure Pos).withDensity
      (fun x => ENNReal.ofReal (p x))) := by
    rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ S
      · simp [c,indicator_of_mem hx]
      · have hlarge : 1<‖x‖ := by simpa [S,mem_closedBall,dist_zero_right] using hx
        have hz := (hp' x).trans_eq (by rw [hb₀ x hlarge,mul_zero])
        have hp₀ : p x=0 := abs_eq_zero.mp (le_antisymm (by simpa only [hb₀ x hlarge,sub_zero] using hz) (abs_nonneg _))
        simp [hp₀]
  rw [heq]
  refine hrep.trans ?_
  have hℓs : L₀+L₁*k ≤ (L₀+L₁)*ℓ := by rw [hℓeq]; nlinarith
  have hℓa : K₀+K₁*k ≤ (K₀+K₁)*ℓ := by rw [hℓeq]; nlinarith
  have hrp : R^(-(3:ℝ))=(R^3)⁻¹ := by rw [Real.rpow_neg hR.le,show R^(3:ℝ)=R^3 from Real.rpow_natCast R 3]
  rw [hrp]
  change (R^3)⁻¹*Cs*L*δ*(L₀+L₁*k)+(δp*H+δm*H+δw)*(V*(Ca*B*(R^3)⁻¹*(K₀+K₁*k))) ≤ 
    C*(V/R^3)*ℓ*(B₁*B₂*B₃*J*δ+B*(δp*H+δm*H+δw))
  calc
    _ ≤ (R^3)⁻¹*Cs*(64*B₁*B₂*B₃*V*J)*δ*((L₀+L₁)*ℓ)+
        (δp*H+δm*H+δw)*(V*(Ca*B*(R^3)⁻¹*((K₀+K₁)*ℓ))) := by
      unfold L
      gcongr
    _ = (64*Cs*(L₀+L₁))*(V/R^3)*ℓ*(B₁*B₂*B₃*J*δ)+
        (Ca*(K₀+K₁))*(V/R^3)*ℓ*(B*(δp*H+δm*H+δw)) := by ring
    _ ≤ C*(V/R^3)*ℓ*(B₁*B₂*B₃*J*δ)+C*(V/R^3)*ℓ*(B*(δp*H+δm*H+δw)) := by
      have hC₁ : 64*Cs*(L₀+L₁) ≤ C := by unfold C; linarith [mul_nonneg hCa.le (add_nonneg hK₀.le hK₁.le)]
      have hC₂ : Ca*(K₀+K₁) ≤ C := by unfold C; linarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤64) hCs) (add_nonneg hL₀.le hL₁.le)]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ (by positivity)) hℓ) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₂ (by positivity)) hℓ) (by positivity))
    _ = _ := by ring

end ChaosF.S7
