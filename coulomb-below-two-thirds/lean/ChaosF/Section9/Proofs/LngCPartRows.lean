module

public import ChaosF.Section9.LongDefs

/-! # Uniform margins for the four regular partner estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (ep eH)
open S9 Set

structure lngC_PartRow (a b M v ρ : ℝ) : Prop where
  range : -xf ≤ a ∧ a ≤ 184000*eta ∧ -xD ≤ b ∧ b ≤ -xDd
  speed : 0 ≤ v ∧ v ≤ -xr ∧ v + 40*eta ≤ M
  power : M ≤ ep ∧ M ≤ a
  secondary : 1 + 3*xT - 2*min a (-xDm) + xrho + 40*eta ≤ M
  direct : 1 + 3*xT - 2*b + 2*max (b-a) 0 + 20*eta ≤ 3*M
  slab : 1 + 3*xT - 2*b + 3*(max (b-a) 0 + max (a-b) 0) + 40*eta ≤ 4*M
  gap : max (b-a) 0 + max (a-b) 0 + 20*eta ≤ M
  separation : 1 + 3*xT - 2*b - M + 20*eta ≤ min a b
  mesh : max (b-a) 0 + (1 + 3*xT - 2*b - M)/3 + 20*eta ≤ min a b
  mean : 1 + 3*xT - 4*a + ep - 2*M + 2*max (max (b-a) 0) (1 + 3*xT - 2*b - M) + ρ + 20*eta ≤ 0
  positive : 0 ≤ 1 + 3*xT - 2*b - M
  core : max (a-b) 0 + 20*eta ≤ -xb+xT-b
  narrow : 1 + 3*xT - 2*b - M + 20*eta ≤ 2*(-xb+xT-b)

noncomputable def lngC_part_a (y : ℝ) := lev (-xD) (183351*eta) y
noncomputable def lngC_part_b (y : ℝ) := lev (-xD) (-xDd) y

lemma lngC_part_first (y : ℝ) (hy : y ∈ Icc xe xD) :
    lngC_PartRow (lngC_part_a y) (lngC_part_b y) (261/1000+y) (-xVp y) 0 := by
  have hb : lngC_part_b y ≤ lngC_part_a y := by
    norm_num [lngC_part_a, lngC_part_b, lev, xDd, xD, xe, eta, mem_Icc] at hy ⊢
    linarith
  have hmid : -xDm ≤ lngC_part_a y := by
    norm_num [lngC_part_a, lev, xDm, xD, xe, xf, eta, mem_Icc] at hy ⊢
    linarith
  have hA : 0 ≤ 1 + 3*xT - 2*lngC_part_b y - (261/1000+y) := by
    norm_num [lngC_part_b, lev, xDd, xT, xD, xe, eta, mem_Icc] at hy ⊢
    linarith
  have hJ := max_eq_right (sub_nonpos.mpr hb)
  have hK := max_eq_left (sub_nonneg.mpr hb)
  have hm := min_eq_right hb
  have hmi := min_eq_right hmid
  have hr := max_eq_right hA
  norm_num [mem_Icc, xe, xD, eta] at hy
  constructor <;>
    (try simp only [hJ, hK, hm, hmi, hr]) <;>
    norm_num [lngC_part_a, lngC_part_b, xVp, lev, xDm, xDd, xD, xT, xe, xf,
      xr, xrho, xb, xs, ep, eta] <;> (repeat' apply And.intro) <;> linarith

lemma lngC_part_dagger : lngC_PartRow (-xDd) (-xD) (261/1000+xDd) (-xVd) 0 := by
  constructor <;> norm_num [xDm, xDd, xD, xT, xVd, xf, xr, xrho, xb, xs, ep, eH, eta, max_def, min_def]

lemma lngC_part_full : lngC_PartRow (-xD) (-xD) (261/1000+eH) (-xr) 0 := by
  constructor <;> norm_num [xDm, xDd, xD, xT, xVd, xf, xr, xrho, xb, xs, ep, eH, eta, max_def, min_def]

lemma lngC_part_sec : lngC_PartRow (-xf) (-xD) (261/1000+eH) (-xr) xrho := by
  constructor <;> norm_num [xDm, xDd, xD, xT, xVd, xf, xr, xrho, xb, xs, ep, eH, eta, max_def, min_def]

end ChaosF.Proofs
