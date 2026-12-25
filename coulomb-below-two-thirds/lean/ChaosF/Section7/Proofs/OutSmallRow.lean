module

public import ChaosF.Section7.OuterDefs
public import ChaosF.Section6.Proofs.DyadicRadii
public import ChaosF.Section3.Proofs.SparsePolyAux
public import ChaosF.Section5.Proofs.MidDyadicCount
public import ChaosF.Section4.Proofs.RatioGeometry

/-! # Exterior price rows around a small pair -/

@[expose] public section

namespace ChaosF.Proofs

open Set Finset S6 S7

lemma out_small_row_grid {N : ℕ} (hN : 2 ≤ N) {a b : ℝ}
    (ha : (N : ℝ)⁻¹ ≤ a) (hab : a ≤ b) (hb : b ≤ 4 * (N : ℝ) ^ 2) :
    ∃ R : Finset ℝ, (R.card : ℝ) ≤ 12 * logScale N ∧
      (∀ r ∈ R, r ∈ Icc a b) ∧ ∀ r ∈ Icc a b, ∃ q ∈ R, r ≤ q ∧ q ≤ 2 * r := by
  classical
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ha' := (inv_pos.mpr hn).trans_le ha
  obtain ⟨k, hk, hmin, hcover⟩ := dyadic_radii a b ha' hab
  let f (j : ℕ) := min b (a * 2 ^ j)
  let R := (range (k + 1)).image f
  have hL := mid_logScale_one_le N hN
  have hlogN : Real.log (N : ℝ) ≤ logScale N := Real.log_le_log hn (by linarith)
  have hrat : b / a ≤ 4 * (N : ℝ) ^ 3 := by
    calc
      _ ≤ b / (N : ℝ)⁻¹ := div_le_div_of_nonneg_left (ha'.trans_le hab).le (inv_pos.mpr hn) ha
      _ ≤ (4 * (N : ℝ) ^ 2) / (N : ℝ)⁻¹ := div_le_div_of_nonneg_right hb (inv_pos.mpr hn).le
      _ = _ := by rw [div_inv_eq_mul]; ring
  have hlog : Real.log (b / a) ≤ 5 * logScale N := by
    refine (Real.log_le_log (div_pos (ha'.trans_le hab) ha') hrat).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
    linarith only [hlogN, hL, Real.log_two_lt_d9]
  have hlog2 := Real.log_two_gt_d9
  have hlogb : Real.logb 2 (b / a) ≤ 10 * logScale N := by
    rw [Real.logb, div_le_iff₀ (by linarith only [hlog2] : 0 < Real.log 2)]
    have hs := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ≤ Real.log 2 by linarith only [hlog2])
      (show 0 ≤ 10 * logScale N by linarith only [hL])
    exact hlog.trans (by linarith only [hs])
  refine ⟨R, ?_, ?_, ?_⟩
  · have hcard : (R.card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (card_image_le.trans_eq (card_range _) : R.card ≤ k + 1)
    linarith only [hk, hcard, hL, hlogb]
  · intro r hr
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
    exact ⟨(hmin j (Nat.le_of_lt_succ (mem_range.mp hj))).1, min_le_left _ _⟩
  · intro r hr
    obtain ⟨j, hj, hl, hu⟩ := hcover r (ha'.le.trans hr.1) hr.2
    exact ⟨f j, mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩, hl,
      (min_le_right _ _).trans (by simpa only [max_eq_right hr.1] using hu)⟩

lemma out_small_row_cover_sum {ι κ : Type} (A : Finset ι) (G : Finset κ)
    (W : ι → ℝ) (hW : ∀ k ∈ A, 0 ≤ W k) (P : κ → ι → Prop)
    [∀ p k, Decidable (P p k)] (hcover : ∀ k ∈ A, ∃ p ∈ G, P p k) :
    (∑ k ∈ A, W k) ≤ ∑ p ∈ G, ∑ k ∈ A.filter (P p), W k := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨p, hp, hpk⟩ := hcover k hk
  simpa only [ite_eq_left hpk] using
    (single_le_sum (f := fun p => if P p k then W k else 0)
      (fun p _ => by split_ifs <;> first | exact hW k hk | exact le_rfl) hp)

lemma out_small_row_shell {N : ℕ} (hN : 2 ≤ N) (I : Step N) (E : Env) (b : Bool)
    (Z : Config N) (S A : Finset (Fin N)) (i : Fin N) (hi : i ∈ S) (hA : A ⊆ S.erase i)
    (d : ℝ) (hid : I.d ≤ d) (Λ U Y V : ℝ) (hΛ : 0 ≤ Λ) (hU : 0 < U) (hh : 0 < I.h) (hd : 0 < d)
    (hY : Y ∈ Icc d I.h) (hV : 0 < V) (hYV : Y / I.h ≤ 2 * V)
    (h : SmallTests E I b Λ S Z)
    (hy : Fin N → ℝ) (hu : Fin N → ℝ)
    (hydef : ∀ k ∈ A, hy k = max d (I.pr E b (Z i) (Z k)))
    (hudef : ∀ k ∈ A, hu k = max (hy k / I.h) ‖(Z i).2 - (Z k).2‖)
    (hlower : ∀ k ∈ A, d * U ≤ hy k * hu k)
    (hbin : ∀ k ∈ A, hy k ≤ Y ∧ Y ≤ 2 * hy k ∧ hu k ≤ V ∧ V ≤ 2 * hu k) :
    (∑ k ∈ A, charge N / (hy k * hu k)) ≤
      Λ * (charge N / (d * U) + 64 * I.h * Y * V ^ 3) := by
  let q := charge N
  let w₀ := q / (d * U)
  let w₁ := 4 * q / (Y * V)
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hY0 := hd.trans_le hY.1
  have hW : 0 ≤ min w₀ w₁ := le_min (by positivity) (by positivity)
  have hsub : A ⊆ (S.erase i).filter (fun k =>
      I.pr E b (Z i) (Z k) ≤ Y ∧ ‖(Z i).2 - (Z k).2‖ ≤ 2 * V) := by
    intro k hk
    have hpr : I.pr E b (Z i) (Z k) ≤ hy k := by rw [hydef k hk]; exact le_max_right _ _
    have hv : ‖(Z i).2 - (Z k).2‖ ≤ hu k := by rw [hudef k hk]; exact le_max_right _ _
    exact mem_filter.mpr ⟨hA hk, hpr.trans (hbin k hk).1, (hv.trans (hbin k hk).2.2.1).trans (by linarith only [hV])⟩
  have hcard : (A.card : ℝ) ≤ Λ * (1 + N * I.h * Y ^ 2 * (2 * V) ^ 4) :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (h.degree i hi Y ⟨hid.trans hY.1,hY.2⟩ (2 * V) hYV)
  have hw (k : Fin N) (hk : k ∈ A) : q / (hy k * hu k) ≤ min w₀ w₁ := by
    have hy0 : 0 < hy k := hd.trans_le (by rw [hydef k hk]; exact le_max_left _ _)
    have hu0 : 0 < hu k := (div_pos hy0 hh).trans_le (by rw [hudef k hk]; exact le_max_left _ _)
    refine le_min (div_le_div_of_nonneg_left hq (mul_pos hd hU) (hlower k hk)) ?_
    have hmul := mul_le_mul (hbin k hk).2.1 (hbin k hk).2.2.2 hV.le (by positivity : 0 ≤ 2 * hy k)
    have hmul' : Y * V / 4 ≤ hy k * hu k := by linarith only [hmul]
    calc
      _ ≤ q / (Y * V / 4) := div_le_div_of_nonneg_left hq (by positivity) hmul'
      _ = _ := by dsimp [w₁]; ring
  calc
    _ ≤ ∑ _k ∈ A, min w₀ w₁ := sum_le_sum hw
    _ = (A.card : ℝ) * min w₀ w₁ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (Λ * (1 + N * I.h * Y ^ 2 * (2 * V) ^ 4)) * min w₀ w₁ :=
      mul_le_mul_of_nonneg_right hcard hW
    _ = Λ * (min w₀ w₁ + (N * I.h * Y ^ 2 * (2 * V) ^ 4) * min w₀ w₁) := by ring
    _ ≤ Λ * (w₀ + (N * I.h * Y ^ 2 * (2 * V) ^ 4) * w₁) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))) hΛ
    _ = _ := by
      dsimp [w₀, w₁, q]
      rw [charge]
      have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp [hY0.ne', hV.ne', hn, hd.ne', hU.ne']
      ring

/-- A small pair imposes a lower bound on the speed of every third label
in the row. Dyadic price bins sum the remaining occupancies. -/
theorem out_small_row (pad Cf cf Cl : ℝ) (hCl : 0 < Cl) (ml : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.Scales →
      I.d = scd1 N → ∀ E : Env, E.Good pad Cf cf → I.InTime E.T →
      ∀ (b : Bool) (Z : Config N) (S : Finset (Fin N)),
        (∀ i ∈ S, ‖(Z i).2‖ ≤ 2 * logScale N ^ 2) →
        SmallTests E I b (Cl * logScale N ^ ml) S Z →
        ∀ i ∈ S, ∀ j ∈ S, i ≠ j → S7.Small E I b (Z i) (Z j) →
          (∑ k ∈ (S.erase i).filter (fun k => I.pr E b (Z i) (Z k) ≤ scDprime N),
            charge N / (max I.d (I.pr E b (Z i) (Z k)) *
              max (max I.d (I.pr E b (Z i) (Z k)) / I.h) ‖(Z i).2 - (Z k).2‖)) ≤
            C * logScale N ^ m *
              (charge N / (I.d * Uof E I b (Z i) (Z j)) + I.h * scD N) := by
  classical
  refine ⟨144 * 4096 * Cl, by positivity, ml + 8, 0, ?_⟩
  intro N _ hN I hI hd1 E hE ht b Z S hspeed htest i hi j hj hij hsmall
  obtain ⟨hh, hh1, hd, _, _⟩ := miss_step_scales I hN hI
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let L := logScale N
  let Λ := Cl * L ^ ml
  have hL : 1 ≤ L := mid_logScale_one_le N hN
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hΛ : 0 ≤ Λ := by dsimp [Λ]; positivity
  let U := Uof E I b (Z i) (Z j)
  have hU : 0 < U := by
    have hp := (ratio_price_min I E hE ht hN b (Z i) (Z j)).2.1
    unfold U Uof scu0 powScale Env.ε coreRadius
    positivity
  have hdD' : I.d ≤ scDprime N := by
    rw [hd1]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hD'D : scDprime N ≤ scD N := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hD'h : scDprime N ≤ I.h := by
    rcases hI with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;>
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hdinv : (N : ℝ)⁻¹ ≤ I.d := by
    rw [hd1, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hspeedTop : 4 * L ^ 2 ≤ 4 * (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 (sp9_logScale_le N hN) _) (by norm_num)
  have hDtop : scDprime N ≤ 4 * L ^ 2 :=
    (hD'h.trans hh1).trans (by nlinarith only [one_le_pow₀ hL (n := 2)])
  obtain ⟨Y, hY, hYm, hYc⟩ := out_small_row_grid hN hdinv hdD' (hDtop.trans hspeedTop)
  obtain ⟨V, hV, hVm, hVc⟩ := out_small_row_grid hN hdinv (hdD'.trans hDtop) hspeedTop
  let G := Y ×ˢ V
  let A := (S.erase i).filter (fun k => I.pr E b (Z i) (Z k) ≤ scDprime N)
  let y := fun k => max I.d (I.pr E b (Z i) (Z k))
  let u := fun k => max (y k / I.h) ‖(Z i).2 - (Z k).2‖
  let W := fun k => charge N / (y k * u k)
  let P := fun (p : ℝ × ℝ) (k : Fin N) => y k ≤ p.1 ∧ p.1 ≤ 2 * y k ∧ u k ≤ p.2 ∧ p.2 ≤ 2 * u k
  have hym k (hk : k ∈ A) : y k ∈ Icc I.d (scDprime N) :=
    ⟨le_max_left _ _, max_le hdD' (mem_filter.mp hk).2⟩
  have hum k (hk : k ∈ A) : u k ∈ Icc I.d (4 * L ^ 2) := by
    have hkS := mem_of_mem_erase (mem_filter.mp hk).1
    refine ⟨(le_div_iff₀ hh).2 ?_ |>.trans (le_max_left _ _), max_le ?_ ?_⟩
    · exact (mul_le_of_le_one_right hd.le hh1).trans (hym k hk).1
    · exact ((div_le_one hh).2 ((hym k hk).2.trans hD'h)).trans
        (by nlinarith only [one_le_pow₀ hL (n := 2)])
    · exact ((norm_sub_le _ _).trans (add_le_add (hspeed i hi) (hspeed k hkS))).trans_eq (by ring)
  have hW k (hk : k ∈ A) : 0 ≤ W k :=
    div_nonneg (by unfold charge; positivity) (mul_nonneg (hd.le.trans (hym k hk).1) (hd.le.trans (hum k hk).1))
  have hcover k (hk : k ∈ A) : ∃ p ∈ G, P p k := by
    obtain ⟨Y', hY', hl, hu⟩ := hYc _ (hym k hk)
    obtain ⟨V', hV', hl', hu'⟩ := hVc _ (hum k hk)
    exact ⟨(Y', V'), mem_product.mpr ⟨hY', hV'⟩, hl, hu, hl', hu'⟩
  have hLower k (hk : k ∈ A) : I.d * U ≤ y k * u k := by
    have hy0 := hd.trans_le (hym k hk).1
    by_cases hkj : k = j
    · subst k
      have hs := htest.slow i hi j hj hij hsmall
      have hpu : I.pu E b (Z i) (Z j) ≤ u j := by
        unfold Step.pu u
        rw [max_comm ‖(Z i).2 - (Z j).2‖]
        exact max_le_max (div_le_div_of_nonneg_right (le_max_right _ _) hh.le) le_rfl
      exact mul_le_mul (hym j hk).1 ((by linarith only [hU] : U ≤ 2 * U).trans (hs.trans hpu)) hU.le (by positivity)
    · have hki := ne_of_mem_erase (mem_filter.mp hk).1
      have hy : y k ∈ Icc I.d (2 * scDprime N) :=
        ⟨(hym k hk).1, (hym k hk).2.trans (by linarith only [hdD', hd])⟩
      have hs := htest.third i hi j hj hij hsmall k (mem_of_mem_erase (mem_filter.mp hk).1)
        hki hkj (y k) hy (le_max_right _ _)
      have hmul : U * I.d ≤ u k * y k := (div_le_iff₀ hy0).mp hs
      rw [mul_comm I.d, mul_comm (y k)]
      exact hmul
  let Q := charge N / (I.d * U)
  let R := I.h * scD N
  have hQ : 0 ≤ Q := by unfold Q charge; positivity
  have hR : 0 ≤ R := by unfold R scD; positivity
  have hcard : (G.card : ℝ) ≤ 144 * L ^ 2 := by
    change ((Y ×ˢ V).card : ℝ) ≤ _
    rw [card_product, Nat.cast_mul]
    exact (mul_le_mul hY hV (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring)
  have hbin (p : ℝ × ℝ) (hp : p ∈ G) :
      (∑ k ∈ A.filter (P p), W k) ≤ Λ * (Q + 4096 * L ^ 6 * R) := by
    obtain ⟨hpy, hpv⟩ := mem_product.mp hp
    have hy' := hYm p.1 hpy
    have hv' := hVm p.2 hpv
    by_cases hYn : p.1 / I.h ≤ 2 * p.2
    · have hsh := out_small_row_shell hN I E b Z S (A.filter (P p)) i hi
        (fun k hk => (mem_filter.mp (mem_filter.mp hk).1).1)
        I.d le_rfl Λ U p.1 p.2 hΛ hU hh hd ⟨hy'.1, hy'.2.trans hD'h⟩ (hd.trans_le hv'.1) hYn htest
        y u (fun _ _ => rfl) (fun _ _ => rfl) (fun k hk => hLower k (mem_filter.mp hk).1)
        (fun k hk => (mem_filter.mp hk).2)
      have hmass : 64 * I.h * p.1 * p.2 ^ 3 ≤ 4096 * L ^ 6 * R := by
        unfold R
        calc
          _ ≤ 64 * I.h * scD N * (4 * L ^ 2) ^ 3 := by
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left (hy'.2.trans hD'D) (by positivity))
              (pow_le_pow_left₀ (hd.le.trans hv'.1) hv'.2 _)
              (pow_nonneg (hd.le.trans hv'.1) _) (by unfold scD; positivity)
          _ = _ := by ring
      exact hsh.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hmass) hΛ)
    · have hempty : A.filter (P p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨_, hbin⟩ := mem_filter.mp hk
        apply hYn
        have h := div_le_div_of_nonneg_right hbin.2.1 hh.le
        rw [mul_div_assoc] at h
        exact h.trans (mul_le_mul_of_nonneg_left ((le_max_left _ _ : y k / I.h ≤ u k).trans hbin.2.2.1) (by norm_num))
      rw [hempty, Finset.sum_empty]
      positivity
  change (∑ k ∈ A, W k) ≤ _
  calc
    _ ≤ ∑ p ∈ G, ∑ k ∈ A.filter (P p), W k := out_small_row_cover_sum A G W hW P hcover
    _ ≤ ∑ _p ∈ G, Λ * (Q + 4096 * L ^ 6 * R) := sum_le_sum hbin
    _ = (G.card : ℝ) * (Λ * (Q + 4096 * L ^ 6 * R)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 144 * L ^ 2 * (Λ * (4096 * L ^ 6 * (Q + R))) := by
      refine mul_le_mul hcard (mul_le_mul_of_nonneg_left ?_ hΛ) (by positivity) (by positivity)
      have hOne : (1 : ℝ) ≤ 4096 * L ^ 6 :=
        (by norm_num : (1 : ℝ) ≤ 4096).trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL))
      rw [mul_add]
      exact add_le_add (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne hQ) le_rfl
    _ = _ := by
      change _ = (144 * 4096 * Cl) * L ^ (ml + 8) * (Q + R)
      dsimp [Λ]
      rw [pow_add]
      ring

end ChaosF.Proofs
