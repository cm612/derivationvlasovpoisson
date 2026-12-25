module

public import RieszChaos.ProofsB.Dense.UniformScorePair
public import RieszChaos.ProofsB.Dense.CanonicalPhysicalCaps

/-! # Uniform physical neighborhoods of an oriented initial score pair -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set
open scoped InnerProductSpace RealInnerProductSpace

theorem dense_physical_score_pair {A L E θ : ℝ}
    (hA : 0≤A) (hL : 0≤L) (hE : 0≤E) (hθ : 0<θ) :
    let V := 8000*(A+1)
    ∃ ε : ℝ, 0<ε ∧ ∀ {T : ℝ} {f : ℝ→Phase→ℝ} (u : CbSmoothProfile),u∈profileOA A →
      f 0=normalizedExpDensity u →
      (∀ s∈softTimeInterval T,s≤1→∀ z w,
        ‖velocityScore f s z-velocityScore f 0 w‖ ≤ L*‖z-w‖+E*(1+‖z‖)*s) →
      ∃ v w e : Pos,‖e‖=1 ∧ ⟪e,v-w⟫_ℝ=0 ∧ 1≤‖v-w‖ ∧
        ‖v-w‖≤2*V ∧ ‖v‖≤V ∧ ‖w‖≤V ∧ ‖v‖+‖w‖≤2*V ∧
        (1:ℝ)/24≤⟪velocityScore f 0 (0,v)-velocityScore f 0 (0,w),e⟫_ℝ ∧
        (∀ s∈softTimeInterval T,∀ z,|s|<ε→‖z-(0,v)‖<ε →
          ‖velocityScore f s z-velocityScore f 0 (0,v)‖<θ/2) ∧
        (∀ s∈softTimeInterval T,∀ z,|s|<ε→‖z-(0,w)‖<ε →
          ‖velocityScore f s z-velocityScore f 0 (0,w)‖<θ/2) := by
  intro V
  have hV : 0≤V := by dsimp [V]; positivity
  let C := L+E*(2+V)+1
  have hC : 0<C := by dsimp [C]; positivity
  let ε := min 1 (θ/(4*C))
  have hε : 0<ε := lt_min zero_lt_one (by positivity)
  refine ⟨ε,hε,?_⟩
  intro T f u hu he hMod
  obtain ⟨w,v,e,he₀,hOrt,hSep,hw,hv,hScore⟩ := dense_uniform_initial_score_pair A hA u hu
  have hAt (q : Pos) : velocityScore f 0 (0,q)=
      velocityScore (fun _ : ℝ=>normalizedExpDensity u) 0 (0,q) := by
    unfold velocityScore
    simp only [he]
  have hLoc (v : Pos) (hv : ‖v‖≤V) (s : ℝ) (hs : s∈softTimeInterval T) (z : Phase)
      (hsε : |s|<ε) (hz : ‖z-(0,v)‖<ε) :
      ‖velocityScore f s z-velocityScore f 0 (0,v)‖<θ/2 := by
    have hε₁ : ε≤1 := min_le_left _ _
    have hs' : s<ε := (le_abs_self s).trans_lt hsε
    have hzn := norm_add_le (z-(0,v)) (0,v)
    rw [sub_add_cancel] at hzn
    have hv' : ‖((0,v):Phase)‖=‖v‖ := by simp [Prod.norm_def]
    rw [hv'] at hzn
    have hz' : ‖z‖≤1+V := by linarith
    have hR := hMod s hs (hs'.le.trans hε₁) z (0,v)
    have hR' : L*‖z-(0,v)‖ + E*(1+‖z‖)*s ≤ C*ε := by
      have h₁ := mul_le_mul_of_nonneg_left hz.le hL
      have h₂ : E*(1+‖z‖)*s ≤ E*(2+V)*ε :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hE) hs'.le hs.1 (by positivity)
      dsimp [C]
      nlinarith
    have hsmall : C*ε≤θ/4 := by
      have HH := min_le_right 1 (θ/(4*C))
      have H' := (le_div_iff₀ (by positivity : 0<4*C)).1 HH
      nlinarith
    linarith
  refine ⟨v,w,e,he₀,hOrt,hSep,?_,hv,hw,by linarith,?_,hLoc v hv,hLoc w hw⟩
  · exact (norm_sub_le _ _).trans (by linarith)
  · simpa only [hAt] using hScore

end RieszChaos.ProofsB
