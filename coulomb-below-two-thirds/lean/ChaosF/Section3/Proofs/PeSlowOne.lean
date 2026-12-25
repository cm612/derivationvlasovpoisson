module

public import ChaosF.Section3.Proofs.RbSlower

/-! # Part F, Section 3: the slow primary groups at the level `E_*` (prefix `pe_`)

`pe_slow_one`: a label `i` of the current set at a time `u` before the crossing time `rch_cr(c_*)` of
a primary group, whose velocity is within `U_{c,1}(E_*)` of the velocity of a member `j₁` of the
group, is close to a velocity centre `q ∈ Q` (of `rch_VelStmt`) or to the launch velocity of an
earlier label `l ∈ before n`. The conclusion has the constant `Ks = 102`, independent of the data.
The proof is the velocity chain of `rch_slower` at the level `g = E_*`, with `R = U_{c,1}(E_*)`.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- **The slow primary groups at `E_*`** (`pe_slow_one`). -/
theorem pe_slow_one (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (hpadpos : 0 < pad)
    (hV : rch_VelStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ Ks : ℝ, 0 < Ks ∧ ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ,
      ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧
      ∀ j : Fin N, rch_cr D H t (sc (eD cStar) N) j ≤ t →
        ∀ j₁ ∈ D.grp j, ∀ u ∈ Ico 0 (rch_cr D H t (sc (eD cStar) N) j), u ≤ H.entry D j₁ →
        ∀ i ∈ H.cur D u, ‖(D.γ u i).2 - (D.bar u j₁).2‖ ≤ Uc N true EStar →
        ∃ v : Pos, ‖(D.γ 0 j₁).2 - v‖ ≤ Ks * sc (-(v1 EStar) * eP) N ∧
          (v ∈ Q ∨ ∃ l ∈ H.before D n, H.entry D l ≤ u ∧ v = (D.γ 0 l).2) := by
  classical
  intro K CR hK hCR
  have hδ : (0 : ℝ) < rch_delta := by unfold rch_delta; norm_num
  obtain ⟨c, hc, mV, N₀V, hVc⟩ := hV K CR (rch_delta / 2) hK hCR (by linarith)
  obtain ⟨N₁, hN₁⟩ := fo_rpow_ge (2 * |Cf|) rch_delta hδ
  obtain ⟨Npad, hPad⟩ := mk_pad pad hpadpos
  refine ⟨102, by norm_num, c, hc, mV, max (max N₀V N₁) Npad, fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  have hNV : N₀V ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1' : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpad : Npad ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hPh := hR.physical
  have hC := hR.data
  have hpad : D.tf < pad := lt_of_le_of_lt hPh.range.2 (hPad N hNpad hN2)
  have hcurT : t ≤ D.tf := hP.1.2.2.1
  have hcg : cStar ≤ EStar := by unfold cStar EStar; norm_num
  have hgE : EStar ≤ EStar := le_refl _
  have hn7a := rch_n7a EStar ⟨hcg, hgE⟩
  have hn7b := rch_n7b EStar ⟨hcg, hgE⟩
  have hn7c := rch_n7c EStar ⟨hcg, hgE⟩
  have hUt : Uc N true EStar = sc (-(v1 EStar) * eP) N := by simp [Uc]
  have hR1 : (N : ℝ) ^ (rch_delta / 2) * sc eW N ≤ Uc N true EStar := by
    rw [hUt]
    have e : (N : ℝ) ^ (rch_delta / 2) * sc eW N = sc (rch_delta / 2 + eW) N := by
      rw [← rch_sc_mul N hN2]; rfl
    rw [e]
    exact rch_sc_mono N (by omega) (by linarith)
  have hR2 : Uc N true EStar ≤ (N : ℝ) ^ (-(rch_delta / 2)) := by
    rw [hUt]
    exact rch_sc_mono N (by omega) (by linarith)
  obtain ⟨Q, hQc, hQn, hQv⟩ := hVc f N hNV hN2 D hζD hR H hH n t hP (Uc N true EStar) hR1 hR2
  refine ⟨Q, hQc, hQn, fun j hcr j₁ hj₁ u hu hu1 i hi hiU => ?_⟩
  have hu' : u < t := lt_of_lt_of_le hu.2 hcr
  have hu0 : 0 ≤ u := hu.1
  have hiB : i ∈ H.before D n := ec_cur_sub hH hP.1 hu' hi
  have hiE : H.entry D i ≤ u := rsl_entry_le D H hH hu0 hi
  have hu_tf : u ∈ Icc 0 D.tf := ⟨hu0, hu'.le.trans hcurT⟩
  have hbar0 : ‖(D.bar u j₁).2 - (D.bar 0 j₁).2‖ ≤ Cf * u :=
    rg_bar_vel_change D hPh hpad hC j₁ hu_tf
  rw [rg_bar_zero D hPh hpad j₁] at hbar0
  have hCfU : Cf * u ≤ Uc N true EStar := by
    have e1 : Cf * u ≤ |Cf| * u := mul_le_mul_of_nonneg_right (le_abs_self _) hu0
    have e2 : |Cf| * u ≤ |Cf| * (2 * sc eH N) :=
      mul_le_mul_of_nonneg_left (hu'.le.trans (hcurT.trans hPh.range.2)) (abs_nonneg _)
    have e3 : (2 * |Cf|) * sc eH N ≤ (N : ℝ) ^ rch_delta * sc eH N :=
      mul_le_mul_of_nonneg_right (hN₁ N hN1') (rch_sc_pos N hN2 _).le
    have e4 : (N : ℝ) ^ rch_delta * sc eH N ≤ Uc N true EStar := by
      rw [hUt]
      have e : (N : ℝ) ^ rch_delta * sc eH N = sc (rch_delta + eH) N := by
        rw [← rch_sc_mul N hN2]; rfl
      rw [e]
      exact rch_sc_mono N (by omega) (by linarith)
    nlinarith
  have hbar : ‖(D.γ 0 j₁).2 - (D.bar u j₁).2‖ ≤ Uc N true EStar := by
    rw [norm_sub_rev]
    linarith
  have hd2 : ‖(D.γ 0 j₁).2 - (D.γ u i).2‖ ≤ 2 * Uc N true EStar := by
    have e1 := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 j₁).2 (D.bar u j₁).2 (D.γ u i).2
    rw [norm_sub_rev (D.bar u j₁).2 (D.γ u i).2] at e1
    linarith
  rcases hQv u ⟨hu0, hu'.le⟩ i hiB hiE with ⟨q, hq, hqd⟩ | ⟨l, hl, hl1, hld⟩
  · refine ⟨q, ?_, Or.inl hq⟩
    have e := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 j₁).2 (D.γ u i).2 q
    rw [← hUt]
    linarith
  · refine ⟨(D.γ 0 l).2, ?_, Or.inr ⟨l, hl, hl1, rfl⟩⟩
    have e := norm_sub_le_norm_sub_add_norm_sub (D.γ 0 j₁).2 (D.γ u i).2 (D.γ 0 l).2
    rw [← hUt]
    linarith

end ChaosF.Proofs
