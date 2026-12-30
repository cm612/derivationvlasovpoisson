module

public import RieszChaos.ProofsB.N2.N2Shell

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Finset
set_option backward.isDefEq.respectTransparency false

/-- Closed inner cutoff boundary is covered by dyadic balls starting
from c/2. This costs at most one additional shell. -/
theorem mid_shell_count_half {B c : ℝ} (hB : 0<B) (hc : 0<c) :
    shellJ B (c/2)≤ shellJ B c+1 := by
  classical
  have hex := exists_shellJ hB (show 0<c/2 by positivity)
  have H : shellA B (shellJ B c+1)≤c/2 := by
    rw [shellA_succ]
    linarith [shellJ_spec hB hc]
  conv_lhs => rw [shellJ,dif_pos hex]
  exact Nat.find_min' hex H

/-- Pointwise singular power domination on the closed annulus, with
the physical shell amplitude. One extra shell covers |Y|=c exactly,
rather than discarding the derivative at that boundary. -/
theorem mid_closed_annulus_power_le_shell {B c r p : ℝ} (hc : 0<c) (hcB : c≤B) (hp : 0≤p) :
    (if c≤r ∧ r≤2*B then r^(-p) else 0) ≤
      ∑ j∈Finset.range (shellJ B (c/2)),(shellA B j/2)^(-p)*(if r≤ shellA B j then 1 else 0) := by
  have hB : 0<B := hc.trans_le hcB
  have hc2 : 0<c/2 := by positivity
  by_cases h : c≤r ∧ r≤2*B
  · rw [if_pos h]
    have hr : c/2<r := by linarith [h.1]
    obtain ⟨j,hj,hjl,hju⟩ := mem_shell_of_lt hB hc2 (shellJ_spec hB hc2) hr h.2
    have hpos : 0<shellA B j/2 := by positivity [shellA_pos hB j]
    have hlow : shellA B j/2≤r := (shellA_succ B j) ▸ hjl.le
    refine (Real.rpow_le_rpow_of_nonpos hpos hlow (neg_nonpos.mpr hp)).trans ?_
    have H := Finset.single_le_sum (f:=fun j=>(shellA B j/2)^(-p)*(if r≤ shellA B j then 1 else 0))
      (fun k _=>mul_nonneg (by positivity [shellA_pos hB k]) (by split_ifs <;> norm_num))
      (Finset.mem_range.mpr hj)
    simpa [hju] using H
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun j _=>mul_nonneg (by positivity [shellA_pos hB j]) (by split_ifs <;> norm_num))

end RieszChaos.ProofsB
