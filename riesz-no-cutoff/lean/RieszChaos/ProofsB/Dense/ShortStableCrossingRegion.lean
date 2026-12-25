module

public import RieszChaos.ProofsB.Dense.ShortTwoBallCrossings
public import RieszChaos.ProofsB.Dense.TwoBallBuffer

/-! # Buffered crossings occupy the full required mass -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

/-- Assemble one actual crossing region supported in the two velocity
groups. Its lower weighted mass is retained while allowing both grid
centres to move inside the buffer. -/
theorem dense_short_stable_crossing_region {t : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase)
    (hPush : ∀ σ∈Icc (t/4) (3*t/4),
      MeasurePreserving (Φ σ 0) (vlasovMeasure f 0) (vlasovMeasure f σ))
    (hf : ∀ σ∈Icc (t/4) (3*t/4), Measurable (f σ))
    (x v w e : Pos) (δ ξ r μ₀ ε M c₀ : ℝ) (hδ : 0  ≤  δ) (hξ : 0 < ξ)
    (hξδ : ξ  ≤  δ/2) (hξmax : ξ  ≤  1/8) (hr : 0 < r) (ht : 0 < t)
    (hr64 : r  ≤  t/64) (hμ₀ : 0  ≤  μ₀) (hε : ε  ≤  ξ/4)
    (hM : 0  ≤  M) (hdr : M*ε  ≤  δ*r/4) (hd : M*ε  ≤  δ/4) (hsep : 1  ≤  ‖v-w‖)
    (hLip : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ z p : Phase,
      ‖Φ σ 0 z-Φ σ 0 p‖  ≤  M*dist z p)
    (hVel : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ z : Phase, ‖(Φ σ 0 z).2-z.2‖  ≤  ξ/4)
    (hMass : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ p ∈ infoGram_encounterBox
      (closedBall x (δ/2)) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r (δ/2),
        μ₀  ≤  f σ p.1 ∧ μ₀  ≤  f σ p.2)
    (henc : ∀ σ ∈ Icc (t/4) (3*t/4), ∀ z z' : Phase,
      (Φ σ 0 z,Φ σ 0 z') ∈ tbStates x v w e δ r →
        c₀/r  ≤  J_kernel (pulledBackKernel 2 f Φ) t z z' ∧
        (∀ s ∈ Icc 0 t, (r+|s-σ|)/4  ≤  ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
        ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖  ≤  2*r) :
    ∃ U : Set (Phase × Phase), MeasurableSet U ∧
      ENNReal.ofReal (((μ₀^2*tbW^4*(δ/2)^6/32)*ξ^6)*(t*r^2))  ≤ 
        ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) U ∧
      ∀ p ∈ U, ∃ σ ∈ Icc (t/4) (3*t/4),
        (Φ σ 0 p.1,Φ σ 0 p.2) ∈ infoGram_encounterBox
          (closedBall x (δ/2)) (closedBall v ξ) (closedBall w ξ) (fun _=>e) r (δ/2) ∧
        ∀ z z' : Phase, dist z p.1  ≤  ε → dist z' p.2  ≤  ε →
          c₀/r  ≤  J_kernel (pulledBackKernel 2 f Φ) t z z' ∧
          (∀ s ∈ Icc 0 t, (r+|s-σ|)/4  ≤  ‖(Φ s 0 z).1-(Φ s 0 z').1‖) ∧
          ‖(Φ σ 0 z).1-(Φ σ 0 z').1‖  ≤  2*r ∧
          denseVelocitySide v ξ z  ≠  denseVelocitySide v ξ z' := by
  have hδ' : 0 ≤ δ/2 := by positivity
  have hEnlarge (p : Phase × Phase) (hp : p∈tbStates x v w e (δ/2) r) :
      p∈tbStates x v w e δ r := by
    have hd' : δ/2 ≤ δ := by linarith
    exact ⟨hp.1.trans hd',hp.2.1.trans hd',
      hp.2.2.trans (mul_le_mul_of_nonneg_right hd' hr.le)⟩
  obtain ⟨U,hU,hV,hProp⟩ := dense_short_two_ball_crossing_mass Φ hPush hf x v w e (δ/2) ξ r μ₀
    hδ' hξ.le hξδ hr ht hr64 hμ₀ hMass
    (fun σ hσ z z' hp=>(henc σ hσ z z' (hEnlarge _ hp)).2)
  refine ⟨U,hU,?_ ,?_⟩
  · convert hV using 2 <;> ring
  · intro p hp
    obtain ⟨σ,hσ,hBox⟩ := hProp p hp
    refine ⟨σ,hσ,hBox,?_⟩
    intro z z' hz hz'
    obtain ⟨hstate,hSide⟩ := dense_two_ball_buffer (Φ σ 0) δ ξ r ε M x v w e
      hδ hξ hξδ hξmax hr.le hε hM hdr hd hsep (hLip σ hσ) (hVel σ hσ) hBox hz hz'
    obtain ⟨hK,hLo,hHi⟩ := henc σ hσ z z' hstate
    exact ⟨hK,hLo,hHi,hSide⟩

end RieszChaos.ProofsB
