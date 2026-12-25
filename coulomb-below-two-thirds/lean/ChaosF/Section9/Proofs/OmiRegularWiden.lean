module

public import ChaosF.Section9.Proofs.OmiRegularNet
public import ChaosF.Section3.Proofs.RegBasicRef
public import ChaosF.Section3.Proofs.RegSeparation
public import ChaosF.Section3.Proofs.RegOccupation2

/-! # Widening the additional-medium reference test by a fixed factor -/

@[expose] public section

namespace ChaosF.Proofs

open S3 Set Classical

lemma omi_regular_widen_scales :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ U : ℝ, sc eUm N ≤ U →
      let w := max (sc (eB lStar) N) (sc eb N / U)
      0 < w ∧ w ≤ 1 ∧ 20*w ≤ U ∧ 2*sc ehs N ≤ sc eh0 N := by
  obtain ⟨N₁, h₁⟩ := rg_pow_small (eB lStar) eUm 20 1
    (by norm_num [eB, lStar, eb, eUm, eU, eP, eta]) (by norm_num) (by norm_num)
  obtain ⟨N₂, h₂⟩ := rg_pow_small (eb-eUm) eUm 20 1
    (by norm_num [eb, eUm, eU, lStar, eP, eta]) (by norm_num) (by norm_num)
  obtain ⟨N₃, h₃⟩ := rg_pow_small ehs eh0 2 1 (by norm_num [ehs, eh0, eta]) (by norm_num) (by norm_num)
  refine ⟨N₁+N₂+N₃+1, ?_⟩
  intro N hn U hU
  have hN : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < sc eUm N := rs_sc_pos _ _ hN
  have hdivide : sc eb N / U ≤ sc (eb-eUm) N := by
    refine (div_le_div_of_nonneg_left (rs_sc_pos eb N hN).le ha hU).trans ?_
    rw [div_le_iff₀ ha, rs_sc_mul _ _ _ hN, sub_add_cancel]
  have hbm : 20 * sc (eB lStar) N ≤ sc eUm N := by simpa only [one_mul] using h₁ N (by omega)
  have heb : 20 * sc (eb-eUm) N ≤ sc eUm N := by simpa only [one_mul] using h₂ N (by omega)
  have hm₁ : 20 * sc (eB lStar) N ≤ U := hbm.trans hU
  have hm₂ : 20 * (sc eb N / U) ≤ U :=
    (mul_le_mul_of_nonneg_left hdivide (by norm_num)).trans (heb.trans hU)
  have hw₁ : sc (eB lStar) N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num [eB, eb, lStar, eP, eta])
  have hw₂ : sc (eb-eUm) N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hNr (by norm_num [eb, eUm, eU, lStar, eP, eta])
  refine ⟨(rs_sc_pos (eB lStar) N hN).trans_le (le_max_left _ _), max_le hw₁ (hdivide.trans hw₂), ?_, ?_⟩
  · rcases le_total (sc (eB lStar) N) (sc eb N / U) with h | h
    · simpa only [max_eq_right h] using hm₂
    · simpa only [max_eq_left h] using hm₁
  · simpa only [one_mul] using h₃ N (by omega)

theorem omi_regular_widen (T pad Cf cf K CR : ℝ) (hK : 0<K) (hCR : 0<CR) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ N ≥ N₀, ∀ D : Block N, D.Physical T pad f → D.tf < pad →
      RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O →
      ∀ l : ℕ, ∀ U : ℝ, U = 2^l*sc eUm N → 2*U ≤ (N:ℝ)^5 →
      ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ D.tf → s'-s ≤ sc ehs N / U →
      ∀ z : Phase, ‖z.1‖+‖z.2‖+10 ≤ (N:ℝ)^7 →
      ((tubeCount D.φ D.t₀ (D.γ 0)
        (live D.O fun j => AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j)
        (Icc s s') (10 * max (sc (eB lStar) N) (sc eb N / U)) U z).card : ℝ) ≤ C*logScale N := by
  obtain ⟨m, N₁, h₁⟩ := omi_regular_translate T pad Cf cf K hK
  obtain ⟨N₂, h₂⟩ := omi_regular_widen_scales
  refine ⟨((m : ℝ)+1)*CR, by positivity, N₁+N₂+2, ?_⟩
  intro f hf N hn D hD hpad hRT l U hUl hU₅ s s' hs hss hsD hlen z hz
  have hN : 1 ≤ N := by omega
  have hN₂ : 2 ≤ N := by omega
  have ha : 0 < sc eUm N := rs_sc_pos _ _ hN
  have hlo : sc eUm N ≤ U := hUl ▸ le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))
  have hUpos := ha.trans_le hlo
  let w := max (sc (eB lStar) N) (sc eb N / U)
  obtain ⟨hw, hw₁, hwU, hshort⟩ := h₂ N (by omega) U hlo
  let J := live D.O fun j => AddMedium D.φ D.t₀ (D.γ 0) D.m₀ D.O j
  obtain ⟨S, hSm, hSd, hsub⟩ := h₁ f hf N (by omega) D hD hpad w U hw hwU z J (Icc s s')
    (Icc_subset_Icc hs hsD)
  have hU' : 2 ^ (l+1) * sc eUm N = 2 * U := by rw [pow_succ, hUl]; ring
  have hlen' : s'-s ≤ sc eh0 N / (2*U) := by
    apply (le_div_iff₀ (mul_pos two_pos hUpos)).mpr
    have h := (le_div_iff₀ hUpos).mp hlen
    nlinarith only [h, hshort]
  have htime : s' ≤ 3 * sc eH N := by linarith only [hsD, hD.range.2, (rs_sc_pos eH N hN).le]
  let Tube (d : Pos) := tubeCount D.φ D.t₀ (D.γ 0) J (Icc s s') (K/2*w) (2*U) (z.1+d,z.2)
  have hTube (d : Pos) (hd : d ∈ S) : ((Tube d).card : ℝ) ≤ CR * logScale N := by
    have hz' : ‖(z.1+d,z.2).1‖+‖(z.1+d,z.2).2‖ ≤ (N:ℝ)^7 := by
      dsimp only
      linarith only [norm_add_le z.1 d, hz, hSd d hd, hw₁]
    have hRT' := hRT.tracks_add eUm (by simp) (l+1)
    dsimp only at hRT'
    rw [hU'] at hRT'
    have hout := hRT' (hlo.trans (by linarith only [hUpos])) hU₅ s ⟨hs, hss.trans htime⟩
      s' ⟨hss, htime⟩ hlen' (z.1+d,z.2) hz'
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans hout
    intro i hi
    obtain ⟨hiJ, v, hv, hp, hvel⟩ := Finset.mem_filter.mp hi
    have hrad : K/2*w ≤ K * max (sc (eB lStar) N) (sc eb N / (2*U)) := by
      have hbm := (le_max_left (sc (eB lStar) N) (sc eb N / (2*U)))
      have heb := (le_max_right (sc (eB lStar) N) (sc eb N / (2*U)))
      have hdiv : sc eb N / U = 2 * (sc eb N / (2*U)) := by field_simp
      have hhalf : w / 2 ≤ max (sc (eB lStar) N) (sc eb N / (2*U)) := by
        dsimp only [w]
        rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
        refine max_le ?_ ?_
        · exact (div_le_self (rs_sc_pos _ _ hN).le (by norm_num)).trans hbm
        · rw [hdiv, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
          exact heb
      calc K/2*w = K*(w/2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hhalf hK.le
    exact Finset.mem_filter.mpr ⟨hiJ, v, hv, hp.trans hrad, hvel⟩
  have hh : 0 ≤ CR * logScale N :=
    mul_nonneg hCR.le (zero_le_one.trans (ro_logScale_ge hN₂))
  calc
    _ ≤ ∑ d ∈ S, ((Tube d).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ S, CR * logScale N := Finset.sum_le_sum hTube
    _ = (S.card : ℝ) * (CR * logScale N) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ)+1)*CR*logScale N := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hSm).trans (le_add_of_nonneg_right zero_le_one)) hh

end ChaosF.Proofs
