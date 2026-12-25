module

public import ChaosF.Section3.Proofs.RegBasic
public import ChaosF.Section3.Proofs.VisitOne
public import ChaosF.Section3.Proofs.MeetProb

/-! # Spatial translates of the launch mark on a short regular block -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set

theorem omi_regular_shift (T pad Cf cf K : ℝ) (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N ≥ N₀, ∀ D : S3.Block N, D.Physical T pad f → D.tf < pad →
      ∀ u ∈ Icc 0 D.tf, ∀ z : Phase, ∀ d : Pos,
        let Z := S3.ref D.φ D.t₀ u z
        let Z' := S3.ref D.φ D.t₀ u (z.1+d,z.2)
        ‖(Z'.1 - Z.1) - d‖ ≤ (K/40)*‖d‖ ∧ ‖Z'.2-Z.2‖ ≤ 2*‖d‖ := by
  have hCf : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨N₀, hsmall⟩ := vp_sc_small (min (K / 160) (Real.log 2 / (2 * max 1 Cf)))
    (lt_min (by positivity) (div_pos hlog (mul_pos two_pos hCf)))
  refine ⟨N₀, ?_⟩
  intro f hf N hn D hD hpad u hu z d
  let a := fun v => ref D.φ D.t₀ v (z.1+d,z.2)
  let b := fun v => ref D.φ D.t₀ v z
  have ht₀ := rg_t0_mem D hD hpad
  have hW (v : ℝ) (hv : v ∈ Icc 0 u) : D.t₀ + v ∈ paddedWindow T pad :=
    rg_shift_mem D hD hpad ⟨hv.1, hv.2.trans hu.2⟩
  have ha (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivAt a ((a v).2, RepulsiveChaos.E f (D.t₀ + v) (a v).1) v :=
    sp_ref_deriv T pad f D.φ hD.flow D.t₀ v ht₀ (hW v hv) _
  have hb (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivAt b ((b v).2, RepulsiveChaos.E f (D.t₀ + v) (b v).1) v :=
    sp_ref_deriv T pad f D.φ hD.flow D.t₀ v ht₀ (hW v hv) _
  have hzero (w : Phase) : ref D.φ D.t₀ 0 w = w := by
    unfold ref
    rw [add_zero]
    exact hD.flow.self D.t₀ ht₀ w
  have ha₀ : a 0 = (z.1 + d, z.2) := hzero _
  have hb₀ : b 0 = z := hzero _
  have hpos₀ : (a 0).1 - (b 0).1 = d := by rw [ha₀,hb₀]; dsimp; abel
  have hstart : ‖a 0 - b 0‖ ≤ ‖d‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, hpos₀, ha₀, hb₀]
    simp [norm_nonneg d]
  have hgr := sp_gron Cf u ‖d‖ 0 a b (fun v => RepulsiveChaos.E f (D.t₀ + v)) hu.1
    (fun v hv => ha v (by simpa only [zero_add] using hv))
    (fun v hv => hb v (by simpa only [zero_add] using hv))
    (fun v hv => sp_E_lip T pad Cf cf f hf (D.t₀ + v)
      (hW v (by simpa only [zero_add] using hv))) hstart
  have hut := hu.2.trans hD.range.2
  have hsK : u ≤ K / 80 := by linarith only [hut, (hsmall N hn).trans (min_le_left _ _)]
  have htime : max 1 Cf * u ≤ Real.log 2 := by
    have hx := (le_div_iff₀ (mul_pos two_pos hCf)).mp ((hsmall N hn).trans (min_le_right _ _))
    have hy := mul_le_mul_of_nonneg_left hut hCf.le
    nlinarith only [hx, hy]
  have hex : Real.exp (max 1 Cf * u) ≤ 2 := by
    simpa only [Real.exp_log two_pos] using Real.exp_le_exp.mpr htime
  have hvel (v : ℝ) (hv : v ∈ Icc 0 u) : ‖(a v).2 - (b v).2‖ ≤ 2 * ‖d‖ := by
    have h := hgr v (by simpa only [zero_add] using hv)
    rw [← Prod.snd_sub]
    exact (norm_snd_le _).trans (h.trans
      ((mul_le_mul_of_nonneg_left hex (norm_nonneg _)).trans_eq (mul_comm _ _)))
  change ‖((a u).1 - (b u).1) - d‖ ≤ (K/40)*‖d‖ ∧ ‖(a u).2-(b u).2‖ ≤ 2*‖d‖
  refine ⟨?_, hvel u ⟨hu.1, le_rfl⟩⟩
  have hder (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivWithinAt (fun x => (a x).1 - (b x).1) ((a v).2 - (b v).2) (Icc 0 u) v :=
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (ha v hv)
      |>.sub ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt v (hb v hv))).hasDerivWithinAt
  have hpos := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hvel
    (convex_Icc 0 u) ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
  rw [hpos₀, sub_zero, Real.norm_of_nonneg hu.1] at hpos
  refine hpos.trans ?_
  have hle := mul_le_mul_of_nonneg_right hsK (norm_nonneg d)
  nlinarith only [hle]

end ChaosF.Proofs
