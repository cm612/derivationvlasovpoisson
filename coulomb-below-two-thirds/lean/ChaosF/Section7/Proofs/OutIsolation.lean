module

public import ChaosF.Section7.Proofs.OutIsolationCover
public import ChaosF.Section7.Proofs.PthShortLog
public import ChaosF.Section4.Proofs.MissPath

/-! # Counting small-pair participants close to omitted paths -/

@[expose] public section
namespace ChaosF.Proofs
open S7 Set Classical MeasureTheory
variable {N : ℕ} {I : Step N} {E : Env} {Z : ℝ → Config N} {pad Cf cf : ℝ}
variable {δ Λ : ℝ} {m : ℕ} {S : Finset (Fin N)}

theorem out_iso_launch (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h) (hh₁ : I.h ≤ 1)
    (h : I.IsContactList E Z δ Λ m S) (hd : δ ≤ I.h)
    (hl : 2 + logScale N ^ 2 + Cf ≤ logScale N ^ 3 / 8)
    (i : Fin N) (hi : i ∈ S) (b : Bool) (u : ℝ) (hu : u ∈ Icc I.a I.b) :
    ‖(Z u i).1 - (Z (I.from' b) i).1‖ + 3*I.h ≤ logScale N ^ 3 * I.h := by
  have hvel := h.list.speed i hi _ (miss_from_mem ht b)
  have hbd := (miss_reference_move I E Z hE ht hh b i u hu).trans
    (mul_le_mul_of_nonneg_left (add_le_add hvel
      (mul_le_of_le_one_right hE.data.C_pos.le hh₁)) hh.le)
  have hm := (norm_sub_le_norm_sub_add_norm_sub (Z u i).1 (I.ref E Z b u i).1
    (Z (I.from' b) i).1).trans (add_le_add ((h.error i hi u hu b).trans hd) hbd)
  linarith only [hm,mul_le_mul_of_nonneg_right hl hh.le,
    mul_nonneg (sq_nonneg (logScale N)) hh.le,mul_nonneg hE.data.C_pos.le hh.le,hh]

theorem out_iso_location (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hh : 0 < I.h) (hh₁ : I.h ≤ 1)
    (h : I.IsContactList E Z δ Λ m S) (hd : δ ≤ I.h)
    (hl : 2 + logScale N ^ 2 + Cf ≤ logScale N ^ 3 / 8)
    (C : Finset Pos) (hc : ∀ k ∈ Sᶜ, ∀ u ∈ Icc I.a I.b,
        (∃ v ∈ C, ‖(Z u k).1 - v‖ ≤ I.h) ∧
          ∀ b, ∃ v ∈ C, ‖(I.ref E Z b u k).1 - v‖ ≤ I.h)
    (i : Fin N) (hi : i ∈ S) (b : Bool) (hn : ¬ Isolated E I Z S i) :
    ∃ v ∈ C, ‖(Z (I.from' b) i).1 - v‖ ≤ logScale N ^ 3 * I.h := by
  by_contra! he
  apply hn
  intro k hk u hu
  obtain ⟨⟨x,hx,hxu⟩,hr⟩ := hc k (Finset.mem_compl.mpr hk) u hu
  have hmove := out_iso_launch hE ht hh hh₁ h hd hl i hi b u hu
  rw [norm_sub_rev] at hmove
  have hv (v : Pos) (hv : v ∈ C) : 3 * I.h ≤ ‖(Z u i).1 - v‖ := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (Z (I.from' b) i).1 (Z u i).1 v
    linarith only [he v hv,htri,hmove]
  constructor
  · linarith only [hv x hx,hxu,norm_sub_le_norm_sub_add_norm_sub (Z u i).1 (Z u k).1 x,hh]
  · intro back
    obtain ⟨v,hv',hvu⟩ := hr back
    have ht₁ := norm_sub_le_norm_sub_add_norm_sub (Z u i).1 (I.ref E Z back u i).1 v
    have ht₂ := norm_sub_le_norm_sub_add_norm_sub (I.ref E Z back u i).1 (I.ref E Z back u k).1 v
    linarith only [ht₁,ht₂,h.error i hi u hu back,hd,hv v hv',hvu]

theorem out_isolation_cost (T pad Cf cf Cl c₀ : ℝ) (hc₀ : 0 < c₀) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.d = scd1 N → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ S₀ : Finset (Fin N), I.IsContactList E Z ((N : ℝ) ^ (-c₀) * I.d) (Cl * logScale N ^ ml) m₁ S₀ → ∀ back, SmallTests E I back (Cl * logScale N ^ ml) S₀ (Z (I.from' back)) →
        ((S₀.filter fun i => (∃ j ∈ S₀, j ≠ i ∧ Small E I back (Z (I.from' back) i) (Z (I.from' back) j)) ∧ ¬ Isolated E I Z S₀ i).card : ℝ) ≤ C * logScale N ^ m * I.P := by
  obtain ⟨N₀,hlog⟩ := pth_short_log Cf
  refine ⟨(3+2*|Cf|)*(1+Cl^2),by positivity,ml+ml,N₀,?_⟩
  intro E hE hT N hn hN I hs _ ht Z hZ S h b hsmall
  have ht' : I.InTime E.T := by rwa [hT]
  obtain ⟨hh,hh₁,hd,hdh,_⟩ := miss_step_scales I hN hs
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hδ : (N:ℝ)^(-c₀) * I.d ≤ I.h :=
    (mul_le_of_le_one_left hd.le (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hc₀.le))).trans hdh
  let Λ := Cl * logScale N ^ ml
  have hΛ : 0 < Λ := by
    have h0 : 0 ≤ Λ := (Nat.cast_nonneg _).trans (hsmall.ball 0)
    by_contra! hneg
    have hz := le_antisymm hneg h0
    have hm : (Sᶜ.card : ℝ) ≤ Λ * I.P := h.list.missing
    rw [hz,zero_mul] at hm
    let i : Fin N := ⟨0,by omega⟩
    have hi : i ∈ S := by
      by_contra hn
      have hc : 0 < (Sᶜ.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨i,Finset.mem_compl.mpr hn⟩
      exact hc.not_ge hm
    have hb := (h.small_ball I.a ⟨le_rfl,ht.order⟩ (Z I.a i).1).1
    have hc : 0 < ((S.filter fun j => ‖(Z I.a j).1 - (Z I.a i).1‖ ≤ I.d).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,by simpa using hd.le⟩⟩
    exact hneg.not_gt (hc.trans_le hb)
  have hP : 0 ≤ I.P := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans h.list.missing) hΛ
  obtain ⟨C,hC,hc⟩ := out_iso_cover hE hZ h ht' hh hh₁
  let A := fun x : Pos => S.filter fun i => ‖(Z (I.from' b) i).1 - x‖ ≤ logScale N ^ 3 * I.h ∧
    ∃ j ∈ S, j ≠ i ∧ Small E I b (Z (I.from' b) i) (Z (I.from' b) j)
  refine le_trans (b := ((C.biUnion A).card : ℝ)) ?_ ?_
  · apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hi,hj,hn'⟩ := Finset.mem_filter.mp hi
    obtain ⟨x,hx,hxi⟩ := out_iso_location hE ht' hh hh₁ h hδ (hlog N hn).1 C hc i hi b hn'
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨hi,hxi,hj⟩⟩
  calc
    _ ≤ ∑ x ∈ C, ((A x).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ C, Λ := Finset.sum_le_sum fun x _ => hsmall.ball x
    _ = C.card * Λ := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (3 + 2 * |Cf|) * (Λ * I.P) * Λ := mul_le_mul_of_nonneg_right hC hΛ.le
    _ = (3 + 2 * |Cf|) * Cl ^ 2 * logScale N ^ (ml+ml) * I.P := by
      unfold Λ
      rw [pow_add]
      ring
    _ ≤ _ := by
      rw [pow_add]
      have hsq : 0 ≤ logScale N ^ ml * logScale N ^ ml := mul_self_nonneg _
      gcongr
      linarith

end ChaosF.Proofs
