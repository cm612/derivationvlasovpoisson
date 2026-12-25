module

public import RieszChaos.ProofsB.Mid.MidTransferRow

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 700000

/-- True phase-law transfer rows for the triangular A and unit-clock
LU impulses. The exact bound L² B^d uses B≤L. Dividing by L later
yields the L B^d cost in the paper's proper i-projection. -/
theorem mid_actual_transfer_rows {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ L : ℝ,0<L→L≤1→
      ∀ c B ν d : ℝ,0<c→c≤B→B≤L→2*B≤1→0<ν→ν≤1→0≤d→d<1/2→d≤2-α→
      ∀ k : Phase,
      let F := n2A α f χ B c ν L s Φ
      let G := n2LU α f χ B c ν L s Φ
      let μ := vlasovMeasure f s
      let W (U : Phase→Phase→Pos) (i : Phase) := |midVelocityTransfer f s (fun z=>U z k) i|
      Integrable (W F) μ ∧ Integrable (W G) μ ∧
      (∫ i,W F i ∂μ)≤C*(shellJ B c+1 : ℕ)*L^2*B^d ∧
      (∫ i,W G i ∂μ)≤C*(shellJ B c+1 : ℕ)*L^2*B^d := by
  obtain ⟨C,hC,H⟩ := mid_velocity_transfer_row hbase
  obtain ⟨Kr,hKr,HR⟩ := mid_actual_impulse_derivative_rows hα hα2 hbase hframe hχ
  obtain ⟨Cv,hCv,HV⟩ := measure_laterBall_le hbase hframe
  refine ⟨C*(32*Cv+Kr),by positivity,?_⟩
  intro s hs L hL hL1 c B ν d hc hcB hBL hB2 hν hν1 hd hdhalf hdα k F G μ W
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  obtain ⟨hF,hG⟩ := RowL1Bound_n2A_LU_of_scales (f:=f) (Φ:=Φ)
    (by linarith [hα.1] : 0<α) hbase hframe hχ hB hc hν hcB hB2 (by linarith) hd hdhalf hL hL1 hs hCv (HV s hs')
  let A (w : ℝ→ℝ) (i k : Phase) := ∫ u in (0:ℝ)..L,w u • centredKernel α f χ B c ν Φ (s+u) s i k
  let M := 2*(Cv*16*(shellJ B c : ℝ)*B^(1+d))*L
  let D := Kr*(shellJ B c+1 : ℕ)*L^2*B^d
  have hrow (w : ℝ→ℝ) (hw : Measurable w) (hwb : ∀ u∈Icc 0 L,|w u|≤1)
      (hA : RowL1Bound μ (A w) M) : Integrable (W (A w)) μ ∧
      (∫ i,W (A w) i ∂μ)≤C*(32*Cv+Kr)*(shellJ B c+1 : ℕ)*L^2*B^d := by
    obtain ⟨hAm,hDm⟩ := mid_impulse_joint_measurable hα.1 hbase hframe hχ hs hL hL1 hc hcB hν w hw hwb
    obtain ⟨hI,hR⟩ := H s hs' (A w) hAm hDm M D hA (fun k=>⟨(HR s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb k).2.1,
      (HR s hs L hL hL1 c B ν d hc hcB hBL hν hν1 hd hdα w hw hwb k).2.2.2⟩) k
    refine ⟨hI,hR.trans ?_⟩
    have he : B^(1+d)=B*B^d := by rw [Real.rpow_add hB,Real.rpow_one]
    have hj : (shellJ B c:ℝ)≤(shellJ B c+1:ℕ) := by exact_mod_cast Nat.le_succ _
    have hM : M≤32*Cv*(shellJ B c+1:ℕ)*L^2*B^d := by
      unfold M
      rw [he]
      have h1 := mul_le_mul (show (shellJ B c:ℝ)≤(shellJ B c+1:ℕ) from hj) hBL hB.le (by positivity)
      calc _ = 32*Cv*((shellJ B c:ℝ)*B)*L*B^d := by ring
        _ ≤ 32*Cv*((shellJ B c+1:ℕ)*L)*L*B^d := by gcongr
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left (add_le_add hM le_rfl) hC).trans_eq (by unfold D; ring)
  have hw (u : ℝ) (hu : u∈Icc 0 L) : |1-u/L|≤1 := by
    rw [abs_le]
    constructor
    · have h := (div_le_one hL).mpr hu.2
      linarith
    · have h := div_nonneg hu.1 hL.le
      linarith
  obtain ⟨hFI,hFR⟩ := hrow (fun u=>1-u/L) (measurable_const.sub (measurable_id.div_const _)) hw hF
  have hGe : A (fun _=>1)=G := by funext i k; unfold A G n2LU; simp
  obtain ⟨hGI,hGR⟩ := hrow (fun _=>1) measurable_const (fun _ _=>by norm_num) (by rw [hGe]; exact hG)
  rw [hGe] at hGI hGR
  exact ⟨hFI,hGI,hFR,hGR⟩

end RieszChaos.ProofsB
