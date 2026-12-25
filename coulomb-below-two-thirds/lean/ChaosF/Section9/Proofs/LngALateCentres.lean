module

public import ChaosF.Section9.Proofs.LngALateMarks
public import ChaosF.Section9.Proofs.LngBLongInherited
public import ChaosF.Section3.Proofs.WsAll
public import ChaosF.Section3.Proofs.WbAll
public import ChaosF.Section3.Proofs.WkFixedUnif

/-! # Centres for late encounters with entered partners -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set Classical

def lngA_LateDeferred {N : ℕ} (D : Block N) (H : Entries N) (j : Fin N) : Prop :=
  ∃ u ∈ Ico 0 (att D H (sc xDd N) j), ∃ k ∈ cur D H u, D.r u j k ≤ sc xb N ∧ D.w u j k ≤ 2 * sc xVd N

private lemma lngA_late_launch_norm {N : ℕ} (hN : 2 ≤ N) {z : Phase} (hz : ‖z‖ ≤ (N:ℝ)^2) :
    ‖Sparse.mark (sc xT N) 0 0 z‖ ≤ (N:ℝ)^3 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hx := dps_sc_pos hN xT
  simp only [Sparse.mark, sub_zero, zero_smul, Prod.norm_def]
  refine max_le ?_ ((norm_snd_le z).trans (hz.trans (pow_le_pow_right₀ hn (by decide))))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_fst_le z).trans hz) (inv_nonneg.mpr hx.le)).trans ?_
  rw [show (sc xT N)⁻¹ = sc (-xT) N by unfold sc; rw [Real.rpow_neg (Nat.cast_nonneg N)]]
  rw [← Real.rpow_two]
  change sc (-xT) N * sc 2 N ≤ (N:ℝ)^3
  -- Express the integer powers in the same notation.
  rw [lngC_part_mul hN, ← Real.rpow_natCast]
  exact dps_sc_mono (by omega) (by norm_num [xT, eta])

theorem lngA_late_centres (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ)
    (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          ∃ Q : Finset Phase, (Q.card : ℝ) ≤ 2*D.k ∧ (∀ q∈Q, ‖q‖ ≤ (N:ℝ)^P.m) ∧
          ∀ l j, lngC_LateReached D H t l → lngC_LateReached D H t j →
            (j=l ∨ lngC_LateEdge P D H l j) → lngA_LateDeferred D H j →
            ∃ q∈Q, ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - q‖ ≤ P.Lv N * sc xVd N := by
  obtain ⟨m₁, κ₁, hκ₁, h₁⟩ := lngB_long_inherited fixed_unif (wb_score_all fixed_unif ws_signed_all) ζ hζ T pad Cf cf r hr 0 1 one_pos
  obtain ⟨m₂, κ₂, hκ₂, h₂⟩ := lngA_late_marks ζ hζ T pad Cf cf
  refine ⟨max (max m₁ m₂) 5, min (min κ₁ κ₂) 1, lt_min (lt_min hκ₁ hκ₂) one_pos, ?_⟩
  intro P hP Cs hCs
  have hm₁ : m₁ ≤ max (max m₁ m₂) 5 := (le_max_left _ _).trans (le_max_left _ _)
  have hm₂ : m₂ ≤ max (max m₁ m₂) 5 := (le_max_right _ _).trans (le_max_left _ _)
  have hm : 5 ≤ P.m := (le_max_right _ _).trans hP.m
  obtain ⟨c, hc, _, N₁, hwork⟩ := h₁ P (lngB_inh_big hP hm₁
    ((min_le_left _ _).trans (min_le_left _ _))) Cs hCs
  obtain ⟨N₂, hmarks⟩ := h₂ P (lngB_inh_big hP hm₂ ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨N₁+N₂, ?_⟩
  intro E heζ heT N hn hN R Z te g D ho hR H hH n t ht
  have hDζ : D.ζ = ζ := by rw [ho.eq]; exact heζ
  obtain ⟨_, _, _, _, Q₀, hcard, _, hnear⟩ :=
    hwork E heζ heT N (by omega) hN R Z te g D ho hR H hH n t ht
  let Z₀ (i : Fin N) := Sparse.mark (sc xT N) 0 0 (D.γ 0 i)
  let Q₁ := (before D H n).image Z₀
  let Q := (Q₀ ∪ Q₁).filter (fun q => ‖q‖ ≤ (N:ℝ)^P.m)
  have hN₁ : 1 ≤ N := by omega
  have hk : 0 ≤ D.k := (Nat.cast_nonneg _).trans ht.2.1
  have hQ₀ : (Q₀.card : ℝ) ≤ D.k := hcard.trans
    (mul_le_of_le_one_left hk (dps_sc_le_one hN₁ (by linarith)))
  have hQ₁ : (Q₁.card : ℝ) ≤ D.k := le_trans
    (by exact_mod_cast Finset.card_image_le (s := before D H n) (f := Z₀)) ht.2.1
  have hcardQ : (Q.card : ℝ) ≤ 2*D.k := by
    have hNat : Q.card ≤ Q₀.card + Q₁.card := (Finset.card_filter_le (s := Q₀ ∪ Q₁) (fun q : Phase => ‖q‖ ≤ (N:ℝ)^P.m)).trans (Finset.card_union_le Q₀ Q₁)
    have hreal : (Q.card : ℝ) ≤ (Q₀.card : ℝ)+(Q₁.card : ℝ) := by exact_mod_cast hNat
    linarith only [hreal, hQ₀, hQ₁]
  refine ⟨Q, hcardQ, fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
  intro l j hl hj hedge hjd
  obtain ⟨u, hu, k, hkc, hrk, hwk⟩ := hjd
  have hj' := hj
  obtain ⟨_, _, v, hv, _, ha⟩ := hj'
  have hut : u < t := (hu.2.trans ha).trans_le hv.2
  have htD : t ≤ D.tf := ht.1.2.2.1
  have hku := (lngB_mem_cur D H k ⟨hu.1, hut.le.trans htD⟩).1 hkc
  have hkn := lngB_cur_subset D H hH ht.1 hut hkc
  have hlocal (q : Phase) (hq : q ∈ Q₀ ∪ Q₁)
      (hd : ‖Sparse.mark (sc xT N) 0 u (D.γ u k) - q‖ ≤ 300*sc eW N) :
      ∃ q∈Q, ‖Z₀ l - q‖ ≤ P.Lv N * sc xVd N := by
    have hdist := hmarks E.f N (by omega) hN D hDζ hR H hH t htD l j hl hj hedge u hu k hrk hwk q hd
    have hκ : P.κ ≤ 1 := hP.κ.2.trans (min_le_right _ _)
    have hv : P.Lv N * sc xVd N ≤ 1 := by
      change sc (P.κ/20) N * sc xVd N ≤ 1
      rw [lngC_part_mul hN]
      exact dps_sc_le_one hN₁ (by norm_num [xVd, eta]; linarith)
    have hl₀ := lngA_late_launch_norm hN (hR.box l)
    have hq₀ : ‖q‖ ≤ (N:ℝ)^3 + 1 := by
      have hh := norm_sub_norm_le q (Z₀ l)
      rw [norm_sub_rev] at hh
      change ‖Z₀ l‖ ≤ (N:ℝ)^3 at hl₀
      linarith only [hh, hl₀, hdist.trans hv]
    have hnr : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hsize : (N:ℝ)^3 + 1 ≤ (N:ℝ)^5 := by
      have ha : 1 ≤ (N:ℝ)^3 := one_le_pow₀ (by linarith)
      have hb : 2 * (N:ℝ)^3 ≤ (N:ℝ)^4 := by
        simpa only [pow_succ'] using mul_le_mul_of_nonneg_right hnr (by positivity : 0 ≤ (N:ℝ)^3)
      exact (show (N:ℝ)^3 + 1 ≤ (N:ℝ)^4 by linarith).trans (pow_le_pow_right₀ (by linarith) (by decide))
    exact ⟨q, Finset.mem_filter.mpr ⟨hq, hq₀.trans (hsize.trans (pow_le_pow_right₀ (by linarith) hm))⟩, hdist⟩
  rcases hnear u ⟨hu.1, hut.le⟩ k hkn hku with ⟨q, hq, hd⟩ | ⟨p, hp, _, hd⟩
  · exact hlocal q (Finset.mem_union_left _ hq) hd
  · exact hlocal (Z₀ p) (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p,hp,rfl⟩)) hd

end ChaosF.Proofs
