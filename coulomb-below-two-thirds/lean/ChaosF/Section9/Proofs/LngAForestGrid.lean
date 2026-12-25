module

public import ChaosF.Section9.Proofs.LngAPartnerGrid

/-! # Part F, Section 9: finite rounding of forest visit tests and velocity tolerances -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set Classical

noncomputable def lngA_fgrid (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) :
    Finset (VisitTest × ℝ) :=
  (lngA_long_grid φ t₀ (sc xT N) N m) ×ˢ (vc_rgrid (vc_eps N m) 1 (vc_nn N m))

lemma lngA_fgrid_card (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (hN : 2 ≤ N) :
    (lngA_fgrid φ t₀ N m).card + 1 ≤ (2 * N) ^ (40 * (2 * m + 2) + 62) := by
  let a := (lngA_long_grid φ t₀ (sc xT N) N m).card
  let b := (vc_rgrid (vc_eps N m) 1 (vc_nn N m)).card
  let e := 40 * m + 62
  have ha : a + 1 ≤ (2 * N) ^ e := lngA_long_grid_card φ t₀ (sc xT N) N m hN
  have hb : b + 1 ≤ (2 * N) ^ e := by
    have hr := vc_rgrid_card (vc_eps N m) 1 (vc_nn N m)
    have hp : (2 * vc_nn N m + 2) ^ 1 ≤ (2 * vc_nn N m + 2) ^ 10 :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hn := ol_numeric N m hN
    rw [← vc_nn_eq N m hN] at hn
    dsimp only [b, e]
    rw [pow_one] at hp
    omega
  rw [lngA_fgrid, Finset.card_product]
  change a * b + 1 ≤ _
  calc
    _ ≤ (a + 1) * (b + 1) := by nlinarith
    _ ≤ ((2 * N) ^ e) * ((2 * N) ^ e) := Nat.mul_le_mul ha hb
    _ = (2 * N) ^ (e + e) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by dsimp [e]; omega)

private lemma lngA_fgrid_image_weight (g : VisitTest × ℝ → VisitTest × ℝ)
    (L : Finset (VisitTest × ℝ)) (q : VisitTest × ℝ → ℝ)
    (hq : ∀ e ∈ L, 0 ≤ q (g e)) :
    ∑ a ∈ L.image g, q a ≤ ∑ e ∈ L, q (g e) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert e L he ih =>
    have ih' := ih (fun a ha => hq a (Finset.mem_insert_of_mem ha))
    rw [Finset.image_insert, Finset.sum_insert he]
    by_cases hg : g e ∈ L.image g
    · rw [Finset.insert_eq_of_mem hg]
      linarith [hq e (Finset.mem_insert_self _ _)]
    · rw [Finset.sum_insert hg]
      linarith

theorem lngA_fgrid_round {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (hφ : ReferenceFlow T pad f D.φ)
    (ht : D.t₀ ∈ Icc 0 T)
    (hH1 : 3 * sc xT N ≤ 1) (hHpad : 3 * sc xT N < pad)
    (hHg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21)
    (hK : 1 ≤ P.Lv N) (L : Finset (VisitTest × ℝ)) (hL : ForestLists P D L) :
    ∃ σ ⊆ lngA_fgrid D.φ D.t₀ N P.m, σ.card ≤ L.card ∧ (∀ e ∈ σ, 0 < e.2) ∧
      (N : ℝ) * (∑ e ∈ σ, cost e.1 * e.2 ^ 3) ≤ 128 * (N : ℝ) ^ (-(2 * P.κ)) ∧
      ∀ i v, Qual P D L i v → ∀ w : Pos, ‖v - w‖ ≤ vc_eps N P.m →
        ∃ e ∈ σ, (∃ u, e.1.Hit D.φ D.t₀ (P.Lv N + 1) u (D.γ 0 i)) ∧
          ‖(D.γ 0 i).2 - w‖ ≤ (P.Lv N + 1) * e.2 := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hH0 : 0 ≤ sc xT N := (Real.rpow_pos_of_pos hN0 _).le
  let q (e : VisitTest × ℝ) : ℝ := cost e.1 * e.2 ^ 3
  have hround (e : VisitTest × ℝ) (he : e ∈ L) :
      ∃ a ∈ lngA_fgrid D.φ D.t₀ N P.m,
        (∀ u z, e.1.Hit D.φ D.t₀ (P.Lv N) u z → a.1.Hit D.φ D.t₀ (P.Lv N + 1) u z) ∧
        e.2 ≤ a.2 ∧ 0 < a.2 ∧ 0 ≤ q a ∧ q a ≤ 128 * q e := by
    obtain ⟨hok, hlo, hhi⟩ := hL.ok e he
    have hτ : lngA_GridOk D.φ D.t₀ (sc xT N) N P.m e.1 :=
      ⟨hok.path, hok.slab, hok.mesh, hok.poly⟩
    obtain ⟨γ, hγ, hhit, _, hl, _, hb, _, hu, _, _, _, _⟩ :=
      lngA_long_grid_approx hf hφ ht hN (zero_lt_one.trans_le hK) hH1 hHpad hHg hH0 e.1 hτ
    obtain ⟨r, hr, hlow, hhigh⟩ := lngA_round_radius hN (show e.2 ∈ Icc _ _ from ⟨hlo, hhi⟩)
    have hrpos : 0 < r := (Real.rpow_pos_of_pos hN0 _).trans_le (hlo.trans hlow)
    obtain ⟨hel, heu, _⟩ := lngA_grid_ok_facts hN hτ
    obtain ⟨hgl, hgu, hgb⟩ := lngA_grid_ok_facts hN (lngA_long_grid_mem_ok hγ)
    have hc : cost γ ≤ 16 * cost e.1 := by
      unfold cost
      calc
        _ ≤ ((2 * e.1.len) * (2 * e.1.U)) * (2 * e.1.B) ^ 2 :=
          mul_le_mul (mul_le_mul hl hu hgu.le (by positivity))
            (pow_le_pow_left₀ hgb.le hb _) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hec : 0 ≤ cost e.1 := by unfold cost; positivity
    have hgc : 0 ≤ cost γ := by unfold cost; positivity
    refine ⟨(γ, r), Finset.mem_product.mpr ⟨hγ, hr⟩, hhit, hlow, hrpos,
      mul_nonneg hgc (pow_nonneg hrpos.le _), ?_⟩
    dsimp only [q]
    calc
      _ ≤ 16 * cost e.1 * (2 * e.2) ^ 3 :=
        mul_le_mul hc (pow_le_pow_left₀ hrpos.le hhigh _) (pow_nonneg hrpos.le _) (by positivity)
      _ = _ := by ring
  choose g hg using hround
  let G (e : VisitTest × ℝ) := if h : e ∈ L then g e h else e
  have hG (e : VisitTest × ℝ) (he : e ∈ L) : G e = g e he := dite_eq_left he
  refine ⟨L.image G, ?_, Finset.card_image_le, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    rw [hG e he]
    exact (hg e he).1
  · intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    rw [hG e he]
    exact (hg e he).2.2.2.1
  · have hsum : ∑ a ∈ L.image G, q a ≤ 128 * ∑ e ∈ L, q e := by
      calc
        _ ≤ ∑ e ∈ L, q (G e) := lngA_fgrid_image_weight G L q
          (fun e he => (hG e he).symm ▸ (hg e he).2.2.2.2.1)
        _ ≤ ∑ e ∈ L, 128 * q e := Finset.sum_le_sum
          (fun e he => (hG e he).symm ▸ (hg e he).2.2.2.2.2)
        _ = _ := (Finset.mul_sum ..).symm
    change (N : ℝ) * (∑ a ∈ L.image G, q a) ≤ _
    calc
      _ ≤ (N : ℝ) * (128 * ∑ e ∈ L, q e) := mul_le_mul_of_nonneg_left hsum hN0.le
      _ = 128 * ((N : ℝ) * ∑ e ∈ L, q e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL.mean (by norm_num)
  · rintro i v ⟨e, he, ⟨u, hu⟩, hv⟩ w hw
    refine ⟨G e, Finset.mem_image.mpr ⟨e, he, rfl⟩, ?_⟩
    rw [hG e he]
    obtain ⟨_, hhit, hlow, hr, _, _⟩ := hg e he
    have hε : vc_eps N P.m ≤ e.2 := by
      have h₁ := (vc_eps_facts hN P.m).1
      have h₂ := (hL.ok e he).2.1
      rw [vc_rpow_neg, ← one_div] at h₂
      linarith [vc_eps_pos hN P.m]
    refine ⟨⟨u, hhit u _ hu⟩, ?_⟩
    calc
      ‖(D.γ 0 i).2 - w‖ = ‖((D.γ 0 i).2 - v) + (v - w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖(D.γ 0 i).2 - v‖ + ‖v - w‖ := norm_add_le _ _
      _ ≤ P.Lv N * e.2 + vc_eps N P.m := add_le_add hv hw
      _ ≤ (P.Lv N + 1) * (g e he).2 := by
        have hmul := mul_le_mul_of_nonneg_left hlow (zero_le_one.trans hK)
        linarith

end ChaosF.Proofs
