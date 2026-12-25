module

public import ChaosF.Section9.Proofs.LngCPartGrid
public import ChaosF.Section3.Proofs.DpSetup

/-! # Power margins for counting partners on short intervals -/

@[expose] public section

namespace ChaosF.Proofs
open S3 (sc)
open S9

lemma lngC_part_mul {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) :
    sc a N * sc b N = sc (a+b) N := (dps_sc_add (by omega) _ _).symm

lemma lngC_part_pow {N : ℕ} (_hN : 2 ≤ N) (a : ℝ) (m : ℕ) :
    sc a N ^ m = sc (a*m) N := by
  unfold sc
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]

lemma lngC_part_div {N : ℕ} (hN : 2 ≤ N) (a b : ℝ) :
    sc a N / sc b N = sc (a-b) N := by
  rw [div_eq_iff (dps_sc_pos hN b).ne', lngC_part_mul hN, sub_add_cancel]

lemma lngC_part_one {N : ℕ} (hN : 2 ≤ N) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ sc a N :=
  Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) ha

lemma lngC_part_absorb {N : ℕ} (hN : 2 ≤ N) {a b d K : ℝ}
    (hK : K ≤ sc d N) (h : d+a ≤ b) : K*sc a N ≤ sc b N := by
  refine (mul_le_mul_of_nonneg_right hK (dps_sc_pos hN _).le).trans ?_
  rw [lngC_part_mul hN]
  exact dps_sc_mono (by omega) h

/-- Cover a segment at scale s by intervals at scale r. This includes
the count off the erased set on one slab, where M is reduced by ξ. -/
theorem lngC_part_num {N : ℕ} (hN : 2 ≤ N) (P : Pm)
    (hP : 0 ≤ P.Lc N) (hL : P.Lc N ≤ sc lngC_part_δ N) (h8 : 8 ≤ sc lngC_part_δ N)
    (r s w x M g : ℝ) (h₁ : r-s+x+eta ≤ M)
    (h₂ : 1+3*xT-2*w-s+g-3*x+eta ≤ M) :
    let l := sc (xT-r) N
    let y := sc (xT-w+4*lngC_part_δ) N
    let U := sc (-x+4*lngC_part_δ) N
    4 * sc (r-s) N * (P.Lc N * (1 + sc g N * (N * l * y^2 * (U * min 1 (U^3))))) ≤
      sc (M-x-500*lngC_part_δ) N := by
  intro l y U
  have hl : 0 < l := dps_sc_pos hN _
  have hu : 0 < U := dps_sc_pos hN _
  have hp : 0 < sc (r-s) N := dps_sc_pos hN _
  have hg := dps_sc_pos hN g
  let A := 1+(xT-r)+(xT-w+4*lngC_part_δ)*2+((-x+4*lngC_part_δ)+(-x+4*lngC_part_δ)*3)
  have hval : (N:ℝ) * l * y^2 * (U * min 1 (U^3)) ≤ sc A N := by
    refine le_trans (b := (N:ℝ) * l * y^2 * (U * U^3)) ?_ ?_
    · gcongr
      exact min_le_right _ _
    · have he : (N:ℝ) = sc 1 N := by simp [sc]
      unfold l y U A
      rw [he, lngC_part_pow hN _ 2, lngC_part_pow hN _ 3]
      simp only [lngC_part_mul hN, Nat.cast_ofNat, le_refl]
  let b := M-x-500*lngC_part_δ
  have hfirst : 8*(sc (r-s) N * P.Lc N) ≤ sc b N := by
    rw [mul_comm _ (P.Lc N)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL hp.le)
      (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    rw [lngC_part_mul hN]
    apply lngC_part_absorb hN h8
    unfold b lngC_part_δ
    linarith only [h₁, show 0 < eta by norm_num [eta]]
  have hsecond : 8*((sc (r-s) N * P.Lc N)*(sc g N*sc A N)) ≤ sc b N := by
    have ha := dps_sc_pos hN A
    refine le_trans (b := 8*((sc (r-s) N * sc lngC_part_δ N)*(sc g N*sc A N))) (by gcongr) ?_
    simp only [lngC_part_mul hN]
    apply lngC_part_absorb hN h8
    unfold b A lngC_part_δ
    linarith only [h₂, show 0 < eta by norm_num [eta]]
  refine le_trans (b := 4*sc (r-s) N*(P.Lc N*(1+sc g N*sc A N))) (by gcongr) ?_
  change _ ≤ sc b N
  linear_combination hfirst/2+hsecond/2

end ChaosF.Proofs
