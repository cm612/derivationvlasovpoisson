module

public import ChaosF.Section9.Proofs.LngBExtFloor
public import ChaosF.Section9.Proofs.LngBExtEnvelope
public import ChaosF.Section9.Proofs.LngBExtOld
public import ChaosF.Section9.Proofs.LngBExtBlock
public import ChaosF.Section9.Proofs.LngAReadyLen

/-! # Part F, Section 9: the old-block envelope on the long interval (L10182–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set MeasureTheory Classical

theorem lngB_ext_spend (T pad Cf cf : ℝ) (hp : 0 < pad) (hc : 0 < Cf) (r : RunConst) (hr : r.Pos) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (E : Env) (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        E.T = T → Over pad Cf cf r E R Z te g D → likelihoodScale N ≤ D.k →
        scBigH N / 2 ≤ blockLen E.T N → blockLen E.T N ≤ sc xT N →
        ∀ t ∈ Icc 0 D.tf, ∀ B : Finset (Fin N), (B.card : ℝ) ≤ D.k →
          let F := fun u => lngB_ext_env E Z B (oldU R E Z te D u) (D.t₀ + u)
          IntervalIntegrable F volume 0 t ∧
            (∫ u in (0 : ℝ)..t, F u) ≤ (24 * r.C * r.CR + 8) * (D.k * sc xT N) := by
  obtain ⟨N₀, hblk⟩ := lngB_ext_block T pad Cf cf hp hc r hr
  refine ⟨N₀, ?_⟩
  intro N hN' hN E R Z te g D hT hov hk hlow hup t ht B hcard F
  let L := blockLen E.T N
  let G := fun l => lngB_ext_env E Z B (R.U E Z te l)
  let W := fun u => G ⌊u / L⌋₊ u
  let K := 2 * ((3 * r.C * r.CR + 1) * D.k)
  have hC : 0 < r.C := hr.2.2.1
  have hCR : 0 ≤ r.CR := zero_le_one.trans hr.1
  have hbig : 0 ≤ scBigH N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hk₀ : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg N) _).trans hk
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hL : 0 < L := (lngA_ready_len hov.good.data.T_pos hN).1
  have hGint (l : ℕ) (_hl : l < nSteps L te) :
      IntervalIntegrable (G l) volume (startOf L l) (endOf L te l) :=
    lngB_ext_env_int hN E hov.good.cut Z hov.sol B _ _ _
  have hGbound (l : ℕ) (hl : l < nSteps L te) : (∫ u in startOf L l..endOf L te l, G l u) ≤ K * L := by
    let U := R.U E Z te l
    have hold := lngB_ext_old hN pad Cf cf r hr E R Z te hov.valid l hl
    have hreg := hblk N hN' hN E R Z te hT hov.good.beta hov.valid l hl B
    have hInt₁ := lngB_ext_env_old_int hN E hov.good.cut Z hov.sol U (startOf L l) (endOf L te l)
    have hInt₂ := lngB_ext_env_regular_int hN E hov.good.cut Z hov.sol B U (startOf L l) (endOf L te l)
    simp only [G, lngB_ext_env]
    rw [intervalIntegral.integral_add hInt₁ hInt₂]
    calc
      _ ≤ 2 * r.C * (r.CR * likelihoodScale N * scBigH N) +
          (r.C * (r.CR * likelihoodScale N) + B.card) * scBigH N := add_le_add hold hreg
      _ = ((3 * r.C * r.CR) * likelihoodScale N + B.card) * scBigH N := by ring
      _ ≤ ((3 * r.C * r.CR) * D.k + D.k) * scBigH N :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hk (by positivity)) hcard) hbig
      _ = ((3 * r.C * r.CR + 1) * D.k) * scBigH N := by ring
      _ ≤ K * L := by
        have hlen : scBigH N ≤ 2 * L := by change scBigH N / 2 ≤ L at hlow; linarith
        calc
          _ ≤ ((3 * r.C * r.CR + 1) * D.k) * (2 * L) :=
            mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = _ := by dsimp only [K]; ring
  obtain ⟨ha', _, hb', htf'⟩ := lngA_ready_times hov.good.data.T_pos hN hov.te_mem hov.idx
  have haD : D.t₀ = startOf (longLen E.T N) g := congrArg Block.t₀ hov.eq
  have htfD : D.tf = endOf (longLen E.T N) te g - startOf (longLen E.T N) g := congrArg Block.tf hov.eq
  have ha : 0 ≤ D.t₀ := haD.symm ▸ ha'.1
  have hb : D.t₀ + t ≤ te := by rw [haD]; linarith [ht.2, htfD]
  have htime : t ≤ 2 * sc xT N := ht.2.trans (htfD.symm ▸ htf')
  have hab : D.t₀ ≤ D.t₀ + t := le_add_of_nonneg_right ht.1
  have hW : IntervalIntegrable W volume 0 te := lngB_ext_floor_integrable L te hL hov.te_mem.1 G hGint
  constructor
  · have hi := hW.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le hov.te_mem.1]
      exact Icc_subset_Icc ha hb)
    have hshift := hi.comp_add_left D.t₀
    change IntervalIntegrable (fun u => W (D.t₀ + u)) volume (D.t₀ - D.t₀) (D.t₀ + t - D.t₀) at hshift
    change IntervalIntegrable (fun u => W (D.t₀ + u)) volume 0 t
    simpa only [sub_self, add_sub_cancel_left] using hshift
  · change (∫ u in (0 : ℝ)..t, W (D.t₀ + u)) ≤ _
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    have h := lngB_ext_floor L te K hL hov.te_mem.1 hK G
      (fun l u => lngB_ext_env_nonneg E Z B (R.U E Z te l) u) hGint hGbound D.t₀ (D.t₀ + t) ha hab hb
    refine h.trans ?_
    have hs : D.t₀ + t - D.t₀ + 2 * L ≤ 4 * sc xT N := by change L ≤ sc xT N at hup; linarith
    exact (mul_le_mul_of_nonneg_left hs hK).trans_eq (by dsimp only [K]; ring)

#print axioms lngB_ext_spend

end ChaosF.Proofs
