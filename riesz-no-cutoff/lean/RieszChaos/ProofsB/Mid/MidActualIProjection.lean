module

public import RieszChaos.ProofsB.Mid.MidActualTransferRows
public import RieszChaos.ProofsB.Mid.MidIProjectionVector
public import RieszChaos.ProofsB.Mid.MidImpulseUniform

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000

/-- Actual A/LU proper i-projection, with the primitive-side inputs
isolated. P is the actual second row (M1); the finite P₀ is used only
for IBP legitimacy. No derivative-row assumption on A or LU remains. -/
theorem mid_actual_i_projection {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤L→2*B≤1→0<ν→ν≤1→0≤d→d<1/2→d≤2-α→
      ∀ p : Phase→Phase→ℝ,
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j))→
      Measurable (Function.uncurry p)→
      Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2)→
      ∀ P₀ P : ℝ,0≤P₀→0≤P→(∀ i j,|p i j|≤P₀)→
      (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖≤P₀)→
      (∀ i,∫ j,p i j^2 ∂(vlasovMeasure f s)≤P^2)→
      let F := n2A α f χ B c ν L s Φ
      let G := n2LU α f χ B c ν L s Φ
      let μ := vlasovMeasure f s
      let V (U : Phase→Phase→Pos) (i j k : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2 (U i k)
      let R := C*(shellJ B c+1 : ℕ)*L^2*B^d*P
      (∫ q : Phase×Phase,midProjI μ (V F) q.1 q.2^2 ∂(μ.prod μ))≤R^2 ∧
      (∫ q : Phase×Phase,midProjI μ (V G) q.1 q.2^2 ∂(μ.prod μ))≤R^2 := by
  obtain ⟨C,hC,HC⟩ := mid_actual_transfer_rows hα hα2 hbase hframe hχ
  obtain ⟨K,hK,HK⟩ := mid_impulse_uniform hα.1 hbase hframe hχ
  refine ⟨C,hC,?_⟩
  intro s hs L hL hL1 c B ν d hc hcB hBL hB2 hν hν1 hd hdhalf hdα p hp hpm hDpm P₀ P hP₀ hP hpb hDpb hprow F G μ V R
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let A (w : ℝ→ℝ) (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  let M := 2*L*c^(-α)+K*L*(c^(-(1+α))+ν⁻¹*c^(-α))
  let D := C*(shellJ B c+1 : ℕ)*L^2*B^d
  have hM : 0≤M := by unfold M; positivity
  have hD : 0≤D := by unfold D; positivity [hc.trans_le hcB]
  have hrow (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1)
      (hW : ∀ k,∫ i,|midVelocityTransfer f s (fun z=>A w z k) i| ∂μ≤D) :
      (∫ q : Phase×Phase,midProjI μ (V (A w)) q.1 q.2^2 ∂(μ.prod μ))≤R^2 := by
    obtain ⟨hAm,hADm⟩ := mid_impulse_joint_measurable hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb
    have hAd (x : Pos) (k : Phase) : Differentiable ℝ (fun v : Pos=>A w (x,v) k) :=
      fun v=>(mid_actual_impulse_velocity_derivative hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb x v k).differentiableAt
    have hAb (i k : Phase) : ‖A w i k‖≤M := (HK s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).1.trans (by unfold M; exact le_add_of_nonneg_right (by positivity))
    have hADb (i k : Phase) : ‖fderiv ℝ (fun v : Pos=>A w (i.1,v) k) i.2‖≤M :=
      (HK s hs L hL hL1 c B ν hc hcB hν w hw hwb i k).2.trans (by unfold M; exact le_add_of_nonneg_left (by positivity))
    exact mid_vector_i_projection_of_rows hbase hframe hs' p (A w) hp hAd hpm hAm hDpm hADm hP₀ hM hP hD hpb hAb hDpb hADb hprow hW
  have hw (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]
    constructor
    · have h := (div_le_one hL).mpr hu.2
      linarith
    · have h := div_nonneg hu.1 hL.le
      linarith
  have hF : ∀ k,∫ i,|midVelocityTransfer f s (fun z=>F z k) i| ∂μ≤D :=
    fun k=>(HC s hs L hL hL1 c B ν d hc hcB hBL hB2 hν hν1 hd hdhalf hdα k).2.2.1
  have hG : ∀ k,∫ i,|midVelocityTransfer f s (fun z=>G z k) i| ∂μ≤D :=
    fun k=>(HC s hs L hL hL1 c B ν d hc hcB hBL hB2 hν hν1 hd hdhalf hdα k).2.2.2
  have hGe : A (fun _=>1)=G := by funext i k; unfold A G n2LU; simp
  refine ⟨hrow (fun u=>1-u/L) (measurable_const.sub (measurable_id.div_const _)) hw hF,?_⟩
  rw [←hGe]
  exact hrow (fun _=>1) measurable_const (fun _ _=>by norm_num) (by rw [hGe]; exact hG)

end RieszChaos.ProofsB
