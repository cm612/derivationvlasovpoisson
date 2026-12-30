module

public import RieszChaos.ProofsB.Cut.TriplePartition

@[expose] public section
namespace RieszChaos.ProofsB
open Finset

/-- Cost per ordered pair, before counting choices and dividing by (Nm)².
At three and four labels the equal and unequal predictions are added. -/
noncomputable def cut_triple_unit (r : ScalesRow) (N k : ℕ) : ℝ :=
  let R := signRstar r N
  let d := (r.d : ℝ)
  let h := signH r N
  let M := signM r N
  let A := h^2 * R^(2+2*d)
  let B := h * R^(2*d)
  if k = 6 then (R^(2+d))^2 * M^2 else
  if k = 5 then A * M^2 else
  if k = 4 then A * M + B * M^2 else B * M + A * cut_tri_scale r N

set_option maxHeartbeats 650000 in
/-- All six powers after normalization, with the same common coefficient. -/
theorem cut_triple_scales (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) (K : ℝ) :
    (((N:ℝ) * signm r N)⁻¹)^2 *
      ((6:ℝ)^6 * ∑ k ∈ Icc 3 6, (N:ℝ)^k * (K * cut_triple_unit r N k)) =
    (6:ℝ)^6 * K * cut_triple_scale r N := by
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hm : 0 < signm r N := lengthScale_pos _ hN
  rw [show Icc (3:ℕ) 6 = {3,4,5,6} by decide]
  norm_num [cut_triple_unit, cut_triple_scale, signM]
  field_simp
  ring

end RieszChaos.ProofsB
