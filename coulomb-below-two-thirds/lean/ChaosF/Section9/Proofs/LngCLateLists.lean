module

public import ChaosF.Section9.Proofs.LngCLateResize
public import ChaosF.Section9.Proofs.LngCPushCost
public import ChaosF.Section9.Proofs.LngCPushUnion

/-! Pool the resized visit tests over the levels in one bin. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc)
open S9 Set Classical

private lemma lngC_late_cost {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (D' x : ℝ)
    (L : Finset VisitTest) (hL : FinalList P D D' x L) :
    (∑ τ ∈ L, cost τ) ≤ (P.Lv N * sc (xT+x) N)^2 *
      (P.Lv N * (D.k * (sc xD N / D') * (sc xT N * (charge N / D.ε) / sc xD N))) := by
  let B := P.Lv N * sc (xT+x) N
  have hB : 0 ≤ B := mul_nonneg (dps_sc_pos hN _).le (dps_sc_pos hN _).le
  calc
    _ ≤ ∑ τ ∈ L, B^2 * (τ.len * τ.U) := by
      refine Finset.sum_le_sum fun τ hτ => ?_
      have hp := (hL.ok τ hτ).1
      have hb := (dps_sc_pos hN (-(P.m:ℝ))).trans_le (hp.poly τ.B (by simp)).1
      have hu := (dps_sc_pos hN (-(P.m:ℝ))).trans_le (hp.poly τ.U (by simp)).1
      have hl := (div_pos hb hu).trans_le hp.mesh
      rw [cost, mul_comm (τ.len * τ.U)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le (hL.ok τ hτ).2.1 2)
        (mul_nonneg hl.le hu.le)
    _ = B^2 * ∑ τ ∈ L, τ.len * τ.U := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hL.mass (sq_nonneg _)

theorem lngC_late_lists {N : ℕ} (hN : 2≤N) (P : Pm)
    (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m) (D : Block N)
    (hβ : BetaRange D.β) (hk : 0≤D.k) (hk' : D.k ≤ sc (100316*eta) N)
    (S : Finset ℝ) (hs : (S.card : ℝ) ≤ sc P.κ N) (hS : ∀ x, x ∈ S ↔ IsLvl N x)
    (D' : ℝ) (hD' : 0<D') (L : ℝ → Finset VisitTest) (hL : ∀ x, IsLvl N x → FinalList P D D' x (L x))
    (b : ℝ) (hb : b ∈ Icc xe xD) :
    ∃ A : Finset VisitTest, (∀ τ ∈ A, LOk P D τ ∧ τ.B/τ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N) ∧
      (∀ x, IsLvl N x → b≤x → x≤b+P.κ → ∀ τ ∈ L x, ∀ u i, Hits P D τ u i → ∃ σ ∈ A, Hits P D σ u i) ∧
      (A.card : ℝ) ≤ sc (-(2*P.κ)) N * (D.k * (sc xD N / D')) ∧
      N * sc xT N * sc (xT+xD) N ^ 2 * (∑ τ ∈ A, cost τ) / sc (xT+b-xD) N ^ 3 ≤
        sc (-85/1000) N * (sc xD N / D') := by
  let I := S.filter (fun x => b ≤ x ∧ x ≤ b+P.κ)
  have hmem (x : ℝ) (hx : x ∈ I) : IsLvl N x ∧ b ≤ x ∧ x ≤ b+P.κ :=
    ⟨(hS x).mp (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
  have hresize (x : ℝ) (τ : VisitTest) : ∃ σ : VisitTest, x ∈ I → τ ∈ L x →
      LOk P D σ ∧ σ.B/σ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N ∧
      cost σ ≤ sc P.κ N * cost τ ∧ ∀ u i, Hits P D τ u i → Hits P D σ u i := by
    by_cases h : x ∈ I ∧ τ ∈ L x
    · have ht := (hL x (hmem x h.1).1).ok τ h.2
      obtain ⟨σ, hσ⟩ := lngC_late_resize hN P hκ hm D x b (hmem x h.1).1.1 hb
        (hmem x h.1).2.1 (hmem x h.1).2.2 τ ht.1 ht.2.1 ht.2.2
      exact ⟨σ, fun _ _ => hσ⟩
    · exact ⟨τ, fun hx ht => (h ⟨hx, ht⟩).elim⟩
  choose σ hσ using hresize
  let B (x : ℝ) := (L x).image (σ x)
  let A := I.biUnion B
  have hI : (I.card:ℝ) ≤ sc P.κ N :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans hs
  have hok (x : ℝ) (hx : x ∈ I) (τ : VisitTest) (ht : τ ∈ B x) :
      LOk P D τ ∧ τ.B/τ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N := by
    obtain ⟨τ', ht', rfl⟩ := Finset.mem_image.mp ht
    exact ⟨(hσ x τ' hx ht').1, (hσ x τ' hx ht').2.1⟩
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro τ ht
    obtain ⟨x, hx, htx⟩ := Finset.mem_biUnion.mp ht
    exact hok x hx τ htx
  · intro x hx hlo hhi τ ht u i hhit
    have hx' : x ∈ I := Finset.mem_filter.mpr ⟨(hS x).mpr hx, hlo, hhi⟩
    exact ⟨σ x τ, Finset.mem_biUnion.mpr ⟨x, hx', Finset.mem_image_of_mem _ ht⟩,
      (hσ x τ hx' ht).2.2.2 u i hhit⟩
  · have hc : (A.card:ℝ) ≤ ∑ x ∈ I, ((B x).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := I) (t := B))
    refine hc.trans (lngC_push_sum hN P.κ _ (mul_nonneg hk (div_nonneg (dps_sc_pos hN _).le hD'.le))
      I hI _ fun x hx => ?_)
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (hL x (hmem x hx).1).card
  · let R := sc xD N / D'
    let c := (N:ℝ) * sc xT N * sc (xT+xD) N^2 / sc (xT+b-xD) N^3
    have hR : 0 ≤ R := div_nonneg (dps_sc_pos hN _).le hD'.le
    have hc : 0 ≤ c := by
      unfold c
      exact div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (dps_sc_pos hN _).le)
        (sq_nonneg _)) (pow_nonneg (dps_sc_pos hN _).le _)
    have hcost (x : ℝ) (hx : x ∈ I) :
        ∑ τ ∈ B x, cost τ ≤ sc P.κ N * ∑ τ ∈ L x, cost τ := by
      refine (Finset.sum_image_le_of_nonneg (fun τ ht => (lngC_push_nonneg hN (hok x hx τ ht).1).2)).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun τ ht => (hσ x τ hx ht).2.2.1
    have hterm (x : ℝ) (hx : x ∈ I) :
        c * (∑ τ ∈ B x, cost τ) ≤ sc (-85/1000-P.κ) N * R := by
      let F₀ := sc xT N * (charge N / D.ε) / sc xD N
      have hF₀ : 0 ≤ F₀ := by
        unfold F₀
        have hε : 0 < D.ε := dps_sc_pos hN (-D.β)
        have hq : 0 ≤ charge N := by unfold charge; positivity
        exact div_nonneg (mul_nonneg (dps_sc_pos hN _).le (div_nonneg hq hε.le)) (dps_sc_pos hN _).le
      calc
        _ ≤ c * (sc P.κ N * ((P.Lv N * sc (xT + x) N)^2 * (P.Lv N * (D.k * R * F₀)))) :=
          mul_le_mul_of_nonneg_left ((hcost x hx).trans (mul_le_mul_of_nonneg_left
            (lngC_late_cost hN P D D' x (L x) (hL x (hmem x hx).1)) (dps_sc_pos hN _).le)) hc
        _ = (c * sc P.κ N * (P.Lv N * sc (xT + x) N)^2 * P.Lv N * F₀ * D.k) * R := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ hR
          have hc' : 0 ≤ c * sc P.κ N * (P.Lv N * sc (xT+x) N)^2 * P.Lv N * F₀ :=
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (dps_sc_pos hN _).le)
              (sq_nonneg _)) (dps_sc_pos hN _).le) hF₀
          refine (mul_le_mul_of_nonneg_left hk' hc').trans ?_
          have hN₁ : 1 ≤ N := by omega
          have hcoef : c = sc (1+xT+(xT+xD)*2-(xT+b-xD)*3) N := by
            have he : (N:ℝ) = sc 1 N := by simp [sc]
            unfold c
            rw [he, lngC_part_pow hN _ 2, lngC_part_pow hN _ 3]
            simp only [lngC_part_mul hN, lngC_part_div hN, Nat.cast_ofNat]
          have hfactor : F₀ = sc (xT+(-1-(-D.β))-xD) N := by
            unfold F₀
            have hq : charge N = sc (-1) N := (Real.rpow_neg_one _).symm
            have hε : D.ε = sc (-D.β) N := rfl
            rw [hq, hε, lngC_part_div hN, lngC_part_mul hN, lngC_part_div hN]
          change c * sc P.κ N * (sc (P.κ/20) N * sc (xT+x) N)^2 *
            sc (P.κ/20) N * F₀ * sc (100316*eta) N ≤ _
          rw [hcoef, hfactor, lngC_part_mul hN (P.κ/20) (xT+x), lngC_part_pow hN _ 2]
          simp only [lngC_part_mul hN, Nat.cast_ofNat]
          apply dps_sc_mono hN₁
          have hx' := (hmem x hx).2.2
          have hb' := hb.1
          norm_num [xT, xD, xe, eta] at hb' ⊢
          linarith [hβ.2, hκ.2]
    calc
      _ = c * (∑ τ ∈ A, cost τ) := by unfold c; ring
      _ ≤ c * ∑ x ∈ I, ∑ τ ∈ B x, cost τ :=
        mul_le_mul_of_nonneg_left (lngC_push_union I B cost
          (fun x hx τ ht => (lngC_push_nonneg hN (hok x hx τ ht).1).2)) hc
      _ = ∑ x ∈ I, c * ∑ τ ∈ B x, cost τ := Finset.mul_sum ..
      _ ≤ ∑ _x ∈ I, sc (-85/1000-P.κ) N * R := Finset.sum_le_sum hterm
      _ = (I.card:ℝ) * (sc (-85/1000-P.κ) N * R) := by simp
      _ ≤ sc P.κ N * (sc (-85/1000-P.κ) N * R) :=
        mul_le_mul_of_nonneg_right hI (mul_nonneg (dps_sc_pos hN _).le hR)
      _ = _ := by rw [← mul_assoc, lngC_part_mul hN]; congr 2 <;> ring

end ChaosF.Proofs
