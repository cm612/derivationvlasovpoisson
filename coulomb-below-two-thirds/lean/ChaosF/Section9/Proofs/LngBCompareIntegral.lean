module

public import ChaosF.Section9.Proofs.LngBComparePoint
public import ChaosF.Section9.Proofs.LngBCompareAlign
public import ChaosF.Gen.EnvVel
public import ChaosF.Section9.Proofs.LongVelBridge

/-! # Integral of the difference of the two score sums -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {pad Cf cf : ℝ} {r : RunConst} {E : Env}
    {R : Run N} {Z : ℝ → Config N} {te : ℝ} {g : ℕ} {D : Block N}

lemma lngB_compare_score_int (hN : 2 ≤ N) (ho : Over pad Cf cf r E R Z te g D)
    (S : ℕ → Finset (Fin N)) :
    IntervalIntegrable (fun u => charge N * pairSum (S ⌊(D.t₀ + u) / blockLen E.T N⌋₊)
      (pairS E.s (E.K N) (D.t₀ + u)) (D.γ u)) volume 0 D.tf := by
  let d := blockLen E.T N
  let a := startOf (longLen E.T N) g
  let b := endOf (longLen E.T N) te g
  let F := fun (l : ℕ) t => charge N * pairSum (S l) (pairS E.s (E.K N) t) (Z t)
  let W := fun t => F ⌊t / d⌋₊ t
  have hd : 0 < d := (lngA_ready_len ho.good.data.T_pos hN).1
  obtain ⟨ha, hab, hbte, _⟩ := lngA_ready_times ho.good.data.T_pos hN ho.te_mem ho.idx
  have hW : IntervalIntegrable W volume 0 te := by
    refine lngB_ext_floor_integrable d te hd ho.te_mem.1 F fun l hl => ?_
    have hstart : startOf d l ≤ te := ((lt_div_iff₀ hd).mp (Nat.lt_ceil.mp hl)).le
    have hF := lngB_compare_cont hN ho.good ho.sol (S l)
    refine (hF.mono (Icc_subset_Icc (mul_nonneg (Nat.cast_nonneg l) hd.le)
      ((min_le_right _ _).trans ho.te_mem.2))).intervalIntegrable_of_Icc ?_
    exact le_min (mul_le_mul_of_nonneg_right (by linarith : (l : ℝ) ≤ l + 1) hd.le) hstart
  have hsub : IntervalIntegrable W volume a b := hW.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le ho.te_mem.1]
    exact Icc_subset_Icc ha.1 hbte)
  have htrans := hsub.comp_add_left a
  change IntervalIntegrable (fun u => W (a + u)) volume (a - a) (b - a) at htrans
  rw [ho.eq]
  rw [sub_self] at htrans
  exact htrans

theorem lngB_compare_integral (hN : 2 ≤ N) (ho : Over pad Cf cf r E R Z te g D)
    {T : ℝ} (hD : Physical D T pad E.f) (H : Entries N) (X Y : ℝ)
    (hF :
      let F := fun u => lngB_compare_cost E (D.γ u) (sc xb N) (grp D)
        (oldU R E Z te D u) (before D H H.len)
      IntervalIntegrable F volume 0 D.tf ∧ (∫ u in (0 : ℝ)..D.tf, F u) ≤ X)
    (hG :
      let G := fun u => lngB_compare_reverse_row E (D.γ u) (oldU R E Z te D u)
        (before D H H.len)
      IntervalIntegrable G volume 0 D.tf ∧ (∫ u in (0 : ℝ)..D.tf, G u) ≤ Y) :
    |∑ l ∈ (Finset.range (nSteps (blockLen E.T N) te)).filter (fun l => l / longN E.T N = g),
      R.scoreWork E Z te l - setWork E D (before D H H.len)| ≤
        2 * Cf * (X + deferred R E Z te D H D.tf + Y) := by
  have hJ := lngA_ext_deferred hN D hD H R E Z te D.tf ⟨hD.range.1, le_rfl⟩
  have ha := lngB_compare_score_int hN ho (R.U E Z te)
  have hb := lngB_compare_score_int hN ho (fun _ => before D H H.len)
  have htime (u : ℝ) (hu : u ∈ Icc 0 D.tf) : D.t₀ + u ∈ Icc 0 E.T := by
    obtain ⟨hstart,_,hend,_⟩ := lngA_ready_times ho.good.data.T_pos hN ho.te_mem ho.idx
    have he : D.t₀ + D.tf = endOf (longLen E.T N) te g := by
      rw [ho.eq]
      change startOf (longLen E.T N) g + (_ - startOf (longLen E.T N) g) = _
      ring
    exact ⟨add_nonneg hD.start.1 hu.1, (add_le_add_right hu.2 D.t₀).trans
      (he.le.trans (hend.trans ho.te_mem.2))⟩
  rw [lngB_compare_align hN ho, setWork_eq_vel]
  unfold oldU
  rw [← intervalIntegral.integral_sub ha hb, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hD.range.1).trans ?_
  have h := intervalIntegral.integral_mono_on hD.range.1 (ha.sub hb).norm
    (((hF.1.add hJ).add hG.1).const_mul (2 * Cf))
    (fun u hu => by
      rw [Real.norm_eq_abs]
      exact lngB_compare_point hN ho H (oldU R E Z te D u) (htime u hu))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hF.1.add hJ) hG.1,
    intervalIntegral.integral_add hF.1 hJ] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hF.2 le_rfl) hG.2)
    (mul_nonneg (by norm_num) ho.good.data.C_pos.le))

end ChaosF.Proofs
