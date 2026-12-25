module

public import ChaosF.Section7.Proofs.OutGroupTime
public import ChaosF.Section7.Proofs.OutAllowanceSum
public import ChaosF.Section4.Proofs.RegularRunVelocity
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.SparseCells

/-! Speeds of regular labels on the longer contact intervals. -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

private lemma out_contact_velocity_scale (Cf : ℝ) (hCf : 0 ≤ Cf) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 8 * scds N + Cf * sch1 N ≤ 1 := by
  let C := max 1 Cf
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₁, h₁⟩ := cap_small_power (130440 * eta) (1 / 16) (by norm_num [eta]) (by norm_num)
  obtain ⟨N₂, h₂⟩ := cap_small_power (219583 * eta) (1 / (2 * C))
    (by norm_num [eta]) (by positivity)
  refine ⟨max N₁ N₂, ?_⟩
  intro N hN
  have hd : scds N ≤ 1 / 16 := by
    simpa only [scds, powScale, Int.cast_neg, Int.cast_ofNat, neg_mul] using h₁ N ((le_max_left _ _).trans hN)
  have hh : sch1 N ≤ 1 / (2 * C) := by
    simpa only [sch1, powScale, Int.cast_neg, Int.cast_ofNat, neg_mul] using h₂ N ((le_max_right _ _).trans hN)
  have hh' : Cf * sch1 N ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * C by positivity)).mp hh
    have hle := mul_le_mul_of_nonneg_right (le_max_right 1 Cf)
      (show 0 ≤ sch1 N from Real.rpow_nonneg (Nat.cast_nonneg N) _)
    nlinarith only [h, hle]
  linarith

theorem out_contact_velocity (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N ≥ N₀, 2 ≤ N → ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (r : RunConst),
        R.Valid E Z te pad Cf cf r → ∀ jo J I, IsLong R E Z te J jo I → I.InTime T →
          ∀ i, i ∉ outU R E Z te jo → ‖(Z I.a i).2‖ ≤ logScale N ^ 2 →
            ∀ u ∈ Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2 := by
  by_cases hT : 0 < T
  swap
  · exact ⟨0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  by_cases hCf : 0 ≤ Cf
  swap
  · exact ⟨0, fun E hE _ => (hCf hE.data.C_pos.le).elim⟩
  obtain ⟨Np, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨Ns, hsmall⟩ := out_contact_velocity_scale Cf hCf
  refine ⟨max Np Ns, ?_⟩
  intro E hE hET N hN hN2 R Z te r hRun jo J I hI ht i hi hv u hu
  have htE : I.InTime E.T := hET.symm ▸ ht
  obtain ⟨_, _, _, hB, ho, hl, _, _, _⟩ := hpart N ((le_max_left _ _).trans hN)
  rw [← hET] at hB ho hl
  have hNp : 0 < N := by omega
  have hb₀ : 0 < blockLen E.T N := (half_pos (powScale_pos _ hNp)).trans_le hB.1
  have ho₀ : 0 < outerLen E.T N := (half_pos (powScale_pos _ hNp)).trans_le ho.1
  have hl₀ : 0 < innerLen E.T N := (half_pos (powScale_pos _ hNp)).trans_le hl.1
  let l := ⌊startOf (outerLen E.T N) jo / blockLen E.T N⌋₊
  let D := R.block E Z te l
  let H := R.H l
  obtain ⟨hslot, ha, hb, _, _, hh⟩ := out_group_time R E Z te hb₀ ho₀ hl₀ J jo I hI
  obtain ⟨_, _, _, _, hReg⟩ := hRun l hslot
  have hentry : H.entry D i = D.tf + 1 := regular_entry_after D H i hi
  have hguard : S3.guard N (D.kind i) ≤ 4 * scds N := by
    have h := rg_guard_le_eds N (by omega) (D.kind i)
    have he : S3.sc S3.eds N = scds N := by unfold S3.sc S3.eds scds powScale; congr 1; norm_num [eta]
    rwa [he] at h
  have hcompare (t : ℝ) (ht : t ∈ Icc I.a I.b) :
      ‖(Z t i).2 - (E.φ t D.t₀ (Z D.t₀ i)).2‖ ≤ 4 * scds N := by
    have ht' : t-D.t₀ ∈ Icc 0 D.tf := by
      constructor <;> linarith [ht.1, ht.2]
    have h := hReg.velocity (t - D.t₀) ht' i (by rw [hentry]; linarith [ht'.2])
    change ‖(Z (D.t₀ + (t-D.t₀)) i).2 -
      (E.φ (D.t₀ + (t-D.t₀)) D.t₀ (Z (D.t₀ + 0) i)).2‖ ≤ _ at h
    rw [show D.t₀ + (t-D.t₀) = t by ring, add_zero] at h
    exact h.trans hguard
  let v := I.a
  have hvI : v ∈ Icc I.a I.b := ⟨le_rfl, ht.order⟩
  have hwin := miss_padded hE htE
  have ht₀ : D.t₀ ∈ paddedWindow E.T pad := by
    have hstart : 0 ≤ D.t₀ := by unfold D Run.block startOf; positivity
    change -pad < D.t₀ ∧ D.t₀ < E.T + pad
    exact ⟨by linarith [hE.data.pad_pos], by linarith [ha, htE.order, htE.stop, hE.data.pad_pos]⟩
  let w := E.φ v D.t₀ (Z D.t₀ i)
  have heq : E.φ u v w = E.φ u D.t₀ (Z D.t₀ i) :=
    hE.flow.comp u (hwin hu) v (hwin hvI) D.t₀ ht₀ _
  have hclock : I.a + (I.b - I.a) = I.b := by ring
  have hdrift := coarse_abs_velocity_drift hE.data hE.flow
      (show v ∈ Icc I.a (I.a + (I.b-I.a)) by rwa [hclock])
      (show Icc I.a (I.a + (I.b-I.a)) ⊆ paddedWindow E.T pad by rwa [hclock]) w u
      (show u ∈ Icc I.a (I.a + (I.b-I.a)) by rwa [hclock])
  rw [heq] at hdrift
  have hh₁ : I.h ≤ sch1 N := hh.elim (fun h => h.le)
    (fun h => h ▸ (out_allowance_scales hN2).2.2)
  have hdrift' := hdrift.trans (mul_le_mul_of_nonneg_left (ht.length.trans hh₁) hCf)
  have hvdev := hcompare v hvI
  have hudev := hcompare u hu
  have htriangle := norm_sub_le_norm_sub_add_norm_sub (Z u i).2 (E.φ u D.t₀ (Z D.t₀ i)).2 (Z v i).2
  have htriangle' := norm_sub_le_norm_sub_add_norm_sub (E.φ u D.t₀ (Z D.t₀ i)).2 w.2 (Z v i).2
  rw [norm_sub_rev w.2] at htriangle'
  have hvel : ‖(Z u i).2 - (Z v i).2‖ ≤ 1 := by
    have h := hsmall N ((le_max_right _ _).trans hN)
    linarith
  have hlog : 1 ≤ logScale N ^ 2 := one_le_pow₀ (st_logScale_one hN2)
  have h := norm_add_le ((Z u i).2 - (Z v i).2) (Z v i).2
  rw [sub_add_cancel] at h
  linarith

end ChaosF.Proofs
