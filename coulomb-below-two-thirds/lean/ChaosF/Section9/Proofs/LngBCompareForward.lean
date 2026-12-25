module

public import ChaosF.Section9.Proofs.LngBCompareLift
public import ChaosF.Section9.Proofs.LngBCompareBlock

/-! # The same-group and far contributions to the forward long comparison -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory

theorem lngB_compare_forward (P : Pm) (hp : 0 < P.C) (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (T pad Cf cf : ℝ) (E : Env) (R : Run N) (Z : ℝ → Config N)
        (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        scBigH N / 2 ≤ blockLen E.T N →
        ∀ H : Entries N, IsHistory D H →
          let F := fun u => lngB_compare_cost E (D.γ u) (sc xb N) (grp D)
            (oldU R E Z te D u) (before D H H.len)
          IntervalIntegrable F volume 0 D.tf ∧
            (∫ u in (0 : ℝ)..D.tf, F u) ≤
              4 * (3 * (r.CR * likelihoodScale N) * (N : ℝ) ^ (-(1 / 100 : ℝ))) * sc xT N := by
  obtain ⟨Ni, hInside⟩ := lngB_compare_long_inside P hp
  obtain ⟨Ns, hScale⟩ := lngB_compare_far_cap r.CR
  refine ⟨Ni + Ns, ?_⟩
  intro N hN₀ hN T pad Cf cf E R Z te g D ho hReady hlow H hH F
  let M := (N : ℝ) ^ (-(1 / 100 : ℝ))
  let C := r.CR * likelihoodScale N
  let B := before D H H.len
  let G := fun l v => lngB_compare_cost E (Z v) (sc xb N) (grp D) (R.U E Z te l) B
  have hM : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hr.1) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hG (l : ℕ) : ContinuousOn (G l) (Icc 0 te) :=
    (lngB_compare_cost_cont hN E ho.good.cut Z ho.sol (sc xb N) (grp D) (R.U E Z te l) B).continuousOn
  have hγ : D.γ = fun u => Z (D.t₀ + u) := by rw [ho.eq]; rfl
  have hb (l : ℕ) (hl : l < nSteps (blockLen E.T N) te) (_hg : l / longN E.T N = g)
      (ha : D.t₀ ≤ startOf (blockLen E.T N) l) (hb : endOf (blockLen E.T N) te l ≤ D.t₀ + D.tf) :
      (∫ u in startOf (blockLen E.T N) l..endOf (blockLen E.T N) te l, G l u) ≤ 3 * C * M * scBigH N := by
    let a := startOf (blockLen E.T N) l
    let b := endOf (blockLen E.T N) te l
    let A := R.U E Z te l
    obtain ⟨hR, _, hcardU, _, _⟩ := ho.valid l hl
    have hd : 0 < blockLen E.T N := (lngA_ready_len ho.good.data.T_pos hN).1
    have hat : a < te := (lt_div_iff₀ hd).mp (Nat.lt_ceil.mp hl)
    have hab : a ≤ b :=
      le_min (mul_le_mul_of_nonneg_right (by linarith : (l : ℝ) ≤ l + 1) hd.le) hat.le
    have hcard : (A.card : ℝ) ≤ C := hcardU.trans hR.k_up
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hcap : (A.card : ℝ) * (charge N * (sc xb N ^ 2)⁻¹) ≤ M :=
      (mul_le_mul_of_nonneg_right hcard (mul_nonneg hq (inv_nonneg.mpr (sq_nonneg _)))).trans
        (hScale N (by omega) hN (sc xb N) le_rfl)
    refine lngB_compare_cost_int E Z (sc xb N) (grp D) A B a b C M hab
      (omi_block_tf ho.good.data.T_pos hN te l) hM hcard hcap
      (fun i => (lngB_compare_inside_cont hN E ho.good.cut Z ho.sol (grp D i)).continuousOn) ?_
    intro i hi
    let W := fun v => lngB_compare_inside E (Z v) (grp D i)
    have h := hInside N (by omega) hN T pad Cf cf r E R Z te g D ho hReady H hH i
      (Finset.mem_sdiff.mp hi).2 (a - D.t₀) (b - D.t₀) (sub_nonneg.mpr ha)
      (sub_le_sub_right hab _) (sub_le_iff_le_add.mpr (by simpa only [add_comm D.tf D.t₀] using hb))
    rw [hγ] at h
    change (∫ u in (a - D.t₀)..(b - D.t₀), W (D.t₀ + u)) ≤ _ at h
    rw [intervalIntegral.integral_comp_add_left, show D.t₀ + (a - D.t₀) = a by ring,
      show D.t₀ + (b - D.t₀) = b by ring] at h
    exact h
  have h := lngB_compare_lift hN ho hlow G hG (3 * C * M) (by positivity) hb
  change IntervalIntegrable (fun u => lngB_compare_cost E (D.γ u) (sc xb N) (grp D)
      (oldU R E Z te D u) B) volume 0 D.tf ∧
    (∫ u in (0 : ℝ)..D.tf, lngB_compare_cost E (D.γ u) (sc xb N) (grp D)
      (oldU R E Z te D u) B) ≤ 4 * (3 * C * M) * sc xT N
  rw [hγ]
  exact h

end ChaosF.Proofs
