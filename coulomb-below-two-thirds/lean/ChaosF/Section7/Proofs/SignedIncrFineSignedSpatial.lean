module
public import ChaosF.Section7.Proofs.SignedIncrFineSpatial
public import ChaosF.Section7.Proofs.SignedIncrSignedSegment
public import ChaosF.Section7.Proofs.SignedIncrSpatialCore
public import ChaosF.Section7.Proofs.SignedIncrGeometryError
public import ChaosF.Section6.Proofs.PairCapKernel

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6 ChaosF.Proofs
open scoped NNReal RealInnerProductSpace
local notation "∞ₛ" => ((⊤ : ENat) : WithTop ENat)

/-- The signed one-coordinate fine moment, after the smooth amplitude
has been substituted. The estimate retains the full second-order
cancellation at the fine radius and the first-order inverse error. -/
theorem signed_incr_fine_signed_spatial (Bs : ℕ → ℝ) (M : ℝ) (hM : 1 ≤ M) :
    ∃ C C₀ C₁ : ℝ, 0 ≤ C ∧ 0<C₀ ∧ 0<C₁ ∧ ∀ {F : Pred} {N : ℕ},
      Cutoff F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
      ∀ (Y Q ψ : Pos → Pos) (b : Pos → ℝ) (W : Pos) (R B V L E : ℝ),
      0<R → 0 ≤ B → 0 ≤ V → 0 ≤ L → 0 ≤ E →
      Measurable Y → Measurable Q → Measurable b →
      (∀ x,0 ≤ b x) → (∀ x,b x ≤ B) → (∀ x,1<‖x‖ → b x=0) →
      (∀ x ∈ ball (0:Pos) 3,DifferentiableAt ℝ Y x) →
      (∀ x ∈ ball (0:Pos) 3,DifferentiableAt ℝ Q x) →
      (∀ x ∈ ball (0:Pos) 3,‖Q x‖ ≤ V) → (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ Q x‖ ≤ V) → V ≤ R/8 →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      ψ 0=0 → ContDiffOn ℝ ∞ₛ ψ (ball (0:Pos) 3) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ ψ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x ∈ ball (0:Pos) 3, ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j ψ x‖ ≤ M) →
      (∀ x ∈ ball (0:Pos) 3, ∀ z ∈ ball (0:Pos) 3,‖fderiv ℝ ψ x-fderiv ℝ ψ z‖ ≤ M*dist x z) →
      (∀ x ∈ ball (0:Pos) 3,dist (frozenNormalize R Y x) (ψ x) ≤ E) →
      (∀ x ∈ ball (0:Pos) 3,‖fderiv ℝ (frozenNormalize R Y) x-fderiv ℝ ψ x‖ ≤ E) →
      let D := fineK F.E F.Kt N
      let A := fun x => b x • ((innerSL ℝ (Q x)).smulRight W)
      ContDiffOn ℝ 2 A (ball (0:Pos) 3) →
      (∀ x ∈ ball (0:Pos) 3, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j A x‖ ≤ L) →
      |∫ x,b x*inner ℝ (D (Y x+Q x)-D (Y x)) W| ≤ 
        (R^3)⁻¹*C*L*((scRho N/R)^2+E+V/R)*(C₀+C₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2)) := by
  obtain ⟨C,hC,hsp⟩ := signed_incr_spatial_core M hM
  obtain ⟨C₀,C₁,hC₀,hC₁,hvar⟩ := signed_incr_fine_derivative_mass Bs
  refine ⟨C,C₀,C₁,hC,hC₀,hC₁,?_⟩
  intro F N hζ hε hερ hsm Y Q ψ b W R B V L E hR hB hV hL hE hYm hQm hbm
    hb hbB hb₀ hY hQ hV₀ hV₁ hVR hYn hψ₀ hψ hψn hψJ hψLip hval hder D A hA hAj
  let U := ball (0:Pos) 3
  let Q' := U.indicator Q
  have hz : (0:Pos) ∈ U := mem_ball_self (by norm_num)
  have hQ'e {x : Pos} (hx : x ∈ U) : Q' =ᶠ[nhds x] Q := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hQ'V (x : Pos) : ‖Q' x‖ ≤ V := by
    by_cases hx : x ∈ U
    · exact (congrArg norm (indicator_of_mem hx Q)).trans_le (hV₀ x hx)
    · simpa [Q',indicator_of_notMem hx] using hV
  have hQd (x : Pos) (hx : x ∈ U) : DifferentiableAt ℝ Q' x :=
    (hQ x hx).congr_of_eventuallyEq (hQ'e hx)
  have hQ'₁ (x : Pos) (hx : x ∈ U) : ‖fderiv ℝ Q' x‖ ≤ V := by
    rw [(hQ'e hx).fderiv_eq]
    exact hV₁ x hx
  have hg (θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) 1) :=
    signed_incr_geometry_from_normalized Y Q' R θ hR hθ hY hQd hYn
      (fun x hx => (hQ'₁ x hx).trans hVR) ((hQ'V _).trans hVR)
  have hρ : 0<scRho N := hε.trans_le hερ
  have hE' : 0 ≤ E+V/R := by positivity
  have hseg (x : Pos) : D (Y x+Q' x)-D (Y x) =
      ∫ θ in Icc (0:ℝ) 1,fderiv ℝ D (Y x+θ • Q' x) (Q' x) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
    exact signed_incr_fine_segment hζ hε hερ hsm (Y x) (Q' x)
  obtain ⟨hDi,hDm⟩ := hvar hζ hε hερ hsm
  have hD : Continuous D := (pi_core_continuous hζ hε).sub hsm.smooth.continuous
  have hDd (x : Pos) (hx : x ≠ 0) : DifferentiableAt ℝ D x :=
    ((restore_core_contDiffAt hζ hε hx).differentiableAt (by simp)).sub
      (hsm.smooth.differentiable (by simp) x)
  have hAA : ContDiffOn ℝ 2 (fun x => b x • ((innerSL ℝ (Q' x)).smulRight W)) U :=
    hA.congr fun x hx => by rw [show Q' x=Q x from indicator_of_mem hx _]
  have hAAj (x : Pos) (hx : x ∈ U) (j : ℕ) (hj : j ≤ 2) :
      ‖iteratedFDeriv ℝ j (fun y => b y • ((innerSL ℝ (Q' y)).smulRight W)) x‖ ≤ L := by
    have hh : (fun y => b y • ((innerSL ℝ (Q' y)).smulRight W)) =ᶠ[nhds x] A :=
      (hQ'e hx).mono fun _ h => by dsimp only [A]; rw [h]
    rw [(hh.iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    exact hAj x hx j hj
  let bound := (R^3)⁻¹*C*L*((scRho N/R)^2+(E+V/R))*(∫ y,‖fderiv ℝ D y‖)
  have hbnd : 0 ≤ bound := by
    unfold bound
    exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hh := signed_incr_signed_segment Y Q' D (fun _ => W) b (Y 0) R B V ‖W‖ bound
    hR hB hV (norm_nonneg W) hbnd hYm (hQm.indicator measurableSet_ball) measurable_const hbm
    hb hbB hb₀ hQ'V (fun _=> le_rfl) hDi
    (fun θ hθ => ⟨_,(hg θ hθ).2.2.2.2.2,(hg θ hθ).2.1,(hg θ hθ).1,
      (hg θ hθ).2.2.1,(hg θ hθ).2.2.2.2.1⟩) hseg ?_
  · have heq : (fun x => b x*inner ℝ (D (Y x+Q x)-D (Y x)) W) =
        fun x => b x*inner ℝ (D (Y x+Q' x)-D (Y x)) W := by
      funext x
      by_cases hx : x ∈ U
      · rw [show Q' x=Q x from indicator_of_mem hx _]
      · have hl : 1<‖x‖ := by
          by_contra! hn
          exact hx (mem_ball.mpr (by rw [dist_zero_right]; linarith))
        rw [hb₀ x hl,zero_mul,zero_mul]
    rw [heq]
    refine hh.trans ?_
    unfold bound
    rw [←add_assoc]
    gcongr
  · intro θ hθ
    obtain ⟨ha,hc,hφ,_,hn,eq⟩ := hg θ hθ
    let φ := signedIncrInterpolated Y Q' R θ
    have hgeom := signed_incr_geometry_error Y Q' ψ R θ E V hR hθ hY hQd
      (fun x _ => hQ'V x) hQ'₁ hval hder
    simp_rw [eq]
    exact hsp φ ψ Q' (fun _ => W) D b (Y 0) R (scRho N) L (E+V/R) hR hρ hL hE'
      ha hc hφ (fun x hx => (hn x hx).trans (by norm_num)) hψ₀ hψ hψn hψJ hψLip
      hgeom.1 hgeom.2 hb₀ hD (fun x hx => cap_fine_support hζ hsm hε hερ hx.le)
      (cap_fine_odd hsm) hDd hDi hAA hAAj

end ChaosF.S7
