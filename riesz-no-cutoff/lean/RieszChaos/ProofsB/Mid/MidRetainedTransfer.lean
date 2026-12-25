module
public import RieszChaos.ProofsB.Mid.MidRetainedFirstRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
/-- At zero clock time the retained annulus has a bounded velocity
transfer row, up to the harmless shell count. -/
theorem mid_retained_transfer {α T d : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hd : 0≤d) (hdα : d≤2-α)
    (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ s∈Icc 0 T,∀ c B ν : ℝ,0<c→c≤B→B≤1→0<ν→ν≤1→
    let R := centredKernel α f χ B c ν Φ s s
    let μ := vlasovMeasure f s
    (∀ k,∫ i,|midVelocityTransfer f s (fun z=>R z k) i| ∂μ≤C*(shellJ B c+1 : ℕ)) := by
  obtain ⟨C,hC,H⟩ := mid_velocity_transfer_row hb
  obtain ⟨M,hM,HM⟩ := mid_retained_first_row hα hb hframe hχ
  obtain ⟨D,hD,HD⟩ := mid_actual_centered_derivative_rows hα hα2 hb hframe hχ
  refine ⟨C*(M+D),by positivity,?_⟩
  intro s hs c B ν hc hcB hB1 hν hν1 R μ k
  have hB : 0<B := hc.trans_le hcB
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  obtain ⟨hRm,_,_,hR⟩ := HM s hs c B ν hc hcB hν
  have hDm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>R (q.1.1,v) q.2) q.1.2) := by
    have HH := mid_actual_centered_time_derivative_measurable hα.1 hb hframe hχ hs (L:=1) zero_le_one le_rfl hc hcB hν
    have hm : Measurable (fun q : Phase×Phase=>((0:ℝ),q)) := measurable_const.prodMk measurable_id
    have HH' := HH.comp hm
    change Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>centredKernel α f χ B c ν Φ (s+clamp01 1 0) s (q.1.1,v) q.2) q.1.2) at HH'
    simpa [clamp01] using HH'
  let V := D*(shellJ B c+1 : ℕ)
  have hDr (k : Phase) : Integrable (fun i=>‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖) μ ∧
      (∫ i,‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖ ∂μ)≤V := by
    have H' := HD s hs 0 le_rfl zero_le_one c B ν d hc hcB hB1 hν hd hdα k
    simp only [zero_mul,zero_add,add_zero] at H'
    have hν2 : ν^2≤1 := by nlinarith
    -- exponent is nonnegative and B≤1
    have hBpow' : B^(1+d)≤1 := Real.rpow_le_one (by positivity) hB1 (by linarith)
    refine ⟨H'.2.1,H'.2.2.2.trans ?_⟩
    exact (mul_le_of_le_one_right (by positivity : 0≤V) (by exact (mul_le_mul hν2 hBpow' (by positivity) zero_le_one).trans_eq (one_mul 1) : ν^2*B^(1+d)≤1)).trans_eq rfl
  have H' := (H s hs' R hRm hDm M V hR hDr k).2
  refine H'.trans ?_
  unfold V
  have hJ : (1:ℝ)≤(shellJ B c+1 : ℕ) := by exact_mod_cast Nat.succ_pos _
  calc C*(M+D*(shellJ B c+1:ℕ)) ≤ C*(M*(shellJ B c+1:ℕ)+D*(shellJ B c+1:ℕ)) := by gcongr; exact le_mul_of_one_le_right hM hJ
    _ = _ := by ring
end RieszChaos.ProofsB
