module

public import RieszChaos.ProofsB.Mid.MidEnlargedImpulse
public import RieszChaos.ProofsB.Mid.MidEnlargeShell

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- The pointwise enlarged dyadic shell majorant holds for the true
annular raw force after a common velocity shift. At the last dyadic
shell the inner radius may be below c; the upper-radius argument
uses c < a_j, so it also covers that transition shell. -/
theorem mid_shifted_shell_domination {α T : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hα2 : α≤2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ K : ℝ,0≤K ∧ ∀ s∈profileTimeInterval T,∀ L : ℝ,0≤L→s+L≤T+1→
      ∀ u∈Icc 0 L,∀ x y v w δ : Pos,∀ c B ν : ℝ,0<c→c≤B→0<ν→4*B≤1→
      ∀ χ,SmoothCutoff χ→K*L^3*‖δ‖≤c/2→
      ‖rawKernel α χ B c ν Φ (s+u) s (x,v) (y,w)‖ ≤
        (4:ℝ)^α*∑ j∈Finset.range (shellJ B c),
          ({z : Phase | ‖relPos Φ (s+u) s z (x,v+δ)‖≤2*shellA B j}).indicator
            (fun _=>(2*shellA B j)^(-α)) (y,w+δ) := by
  obtain ⟨K,hK,H⟩ := mid_common_velocity_variation hbase hframe
  refine ⟨K,hK,?_⟩
  intro s hs L hL htime u hu x y v w δ c B ν hc hcB hν hB4 χ hχ hsmall
  have hB : 0<B := hc.trans_le hcB
  have hd0 : 0<α := by linarith [hα.1]
  let R := rawKernel α χ B c ν Φ (s+u) s (x,v) (y,w)
  let Y := relPos Φ (s+u) s (x,v) (y,w)
  let Y' := relPos Φ (s+u) s (x,v+δ) (y,w+δ)
  have hdiff : ‖Y'-Y‖≤c/2 := by
    have h := (H s hs (s+u) ⟨by linarith [hu.1],by linarith [hu.2]⟩ x y v w δ).1
    change ‖Y'-Y‖≤c/2
    rw [add_sub_cancel_left] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hu.1 hu.2 3) hK) (norm_nonneg _)).trans hsmall)
  have hY' : ‖Y'‖≤‖Y‖+c/2 := by
    have h := norm_add_le (Y'-Y) Y
    rw [sub_add_cancel] at h
    linarith
  have Hraw := norm_rawKernel_le_shellSum (d:=2-α) hχ hB hc hν hcB
    (by ring_nf; linarith) hd0 (by linarith) Φ (s+u) s (x,v) (y,w)
  refine Hraw.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hAj : 0<shellA B j := shellA_pos hB j
  have hcj : c<shellA B j := shellJ_min hB hc (Finset.mem_range.mp hj)
  have hAmp : shellM B (2-α) j=(4:ℝ)^α*(2*shellA B j)^(-α) := by
    unfold shellM
    have he : -(2-(2-α))= -α := by ring
    rw [he]
    have hb : shellA B j/2=(1/4:ℝ)*(2*shellA B j) := by ring
    rw [hb,Real.mul_rpow (by norm_num : 0≤(1/4:ℝ)) (by positivity)]
    congr 1
    rw [one_div,Real.inv_rpow (by norm_num : 0≤(4:ℝ)),Real.rpow_neg (by norm_num : 0≤(4:ℝ)),inv_inv]
  by_cases h : ‖Y‖≤ shellA B j
  · have hjm : ((x,v),(y,w))∈{p : Phase×Phase | ‖relPos Φ (s+u) s p.1 p.2‖≤ shellA B j} := h
    rw [indicator_of_mem hjm,mul_one,hAmp]
    have hNew : ‖Y'‖≤2*shellA B j := by linarith
    have hNew' : (y,w+δ)∈{z : Phase | ‖relPos Φ (s+u) s z (x,v+δ)‖≤2*shellA B j} := by
      change ‖relPos Φ (s+u) s (y,w+δ) (x,v+δ)‖≤2*shellA B j
      unfold relPos
      rw [norm_sub_rev]
      exact hNew
    rw [indicator_of_mem hNew']
  · have hjm : ((x,v),(y,w))∉{p : Phase×Phase | ‖relPos Φ (s+u) s p.1 p.2‖≤ shellA B j} := h
    rw [indicator_of_notMem hjm,mul_zero]
    exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _=>by positivity) _)

end RieszChaos.ProofsB
