module

public import ChaosF.Section9.Proofs.LngCLateExtra
public import ChaosF.Section9.Proofs.LngCLateCap
public import ChaosF.Section9.Proofs.LngCPushMatch

/-! Cover late-source contacts by the first endpoints of a matching and the exceptional sources. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block VisitTest sc live)
open S9 Set Classical

def lngC_LateVisit {N : ℕ} (P : Pm) (D : Block N) (b : ℝ)
    (A : Finset VisitTest) (i l : Fin N) : Prop :=
  ∃ τ' ∈ A, ∃ u' u, sc (xT+b-xD) N ≤ |u-u'| ∧ Hits P D τ' u' i ∧
    u ∈ Icc 0 (2*sc xT N) ∧ ‖(D.bar u i).1 - (D.bar u l).1‖ ≤ P.Lv N * sc (xT+xD) N ∧
    ‖(D.bar u i).2 - (D.bar u l).2‖ ≤ P.Lv N

theorem lngC_late_match (P : Pm) (hκ : 0<P.κ ∧ P.κ≤1/1000000000) (hm : 2≤P.m)
    (hc : 0<P.C) (θ : ℝ) (hθ : 0<θ) :
    ∃ ξ : ℝ, 0<ξ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2≤N →
      ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (D : Block N), Ready P D T pad Cf cf f →
        ∀ R ∈ Icc 1 (sc (12/1000) N), ∀ b ∈ Icc xe xD, ∀ A : Finset VisitTest,
        (∀ τ ∈ A, LOk P D τ ∧ τ.B/τ.U ≤ sc (-P.κ) N*sc (xT+b-xD) N) →
        (A.card : ℝ) ≤ sc (-(2*P.κ)) N * (D.k * R) →
        N * sc xT N * sc (xT+xD) N ^ 2 * (∑ τ ∈ A, cost τ) / sc (xT+b-xD) N ^ 3 ≤
          sc (-85/1000) N * R →
        ∀ (W : Finset (Fin N)) (Q : Fin N → Prop), (W.card:ℝ)≤ξ*(D.k*R) →
        (∀ M, Apart D M → (∀ e ∈ M, Q e.2 ∧ lngC_LateVisit P D b A e.1 e.2) →
          (M.card:ℝ) ≤ ξ*(D.k*R)) →
        ((live D.O fun i => ∃ l ∉ D.O, l≠i ∧ (l∈W ∨ Q l) ∧ lngC_LateVisit P D b A i l).card:ℝ)
          ≤ θ*(D.k*R) := by
  obtain ⟨ε, hε, hε₁, N₁, hcap⟩ := lngC_late_cap P hκ hc (θ/2) (by positivity)
  obtain ⟨N₂, h16⟩ := lp_absorb 16 (1/1000) (by norm_num)
  let c : ℝ := 2 * P.m₀ + 1
  let ξ : ℝ := min ε (θ/2) / c
  have hc₀ : 0 < c := by unfold c; positivity
  have hξ : 0 < ξ := div_pos (lt_min hε (by positivity)) hc₀
  have hcξ : c*ξ = min ε (θ/2) := by
    dsimp only [ξ]
    field_simp
  refine ⟨ξ, hξ, max N₁ N₂, ?_⟩
  intro N hN₀ hN T pad Cf cf f D hD R hR b hb A hA ha hmean W Q hW hmatch
  let k := D.k * R
  let s := sc (-(2*P.κ)) N
  let μ := N * sc xT N * sc (xT+xD) N ^ 2 * (∑ τ ∈ A, cost τ) / sc (xT+b-xD) N ^ 3
  have hDk : 0 ≤ D.k := (Real.rpow_nonneg (Nat.cast_nonneg _) _ : 0 ≤ likelihoodScale N).trans hD.k_low
  have hk : likelihoodScale N ≤ k := hD.k_low.trans (le_mul_of_one_le_right hDk hR.1)
  have hk₀ : 0 ≤ k := mul_nonneg hDk (zero_le_one.trans hR.1)
  let E : Finset (Fin N × Fin N) := Finset.univ.filter (fun e =>
    e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2 ∧ Q e.2 ∧ lngC_LateVisit P D b A e.1 e.2)
  have he (e : Fin N × Fin N) (he : e ∈ E) :
      e.1 ∉ D.O ∧ e.2 ∉ D.O ∧ e.1 ≠ e.2 ∧ Q e.2 ∧ lngC_LateVisit P D b A e.1 e.2 := by
    simpa only [E, Finset.mem_filter, Finset.mem_univ, true_and] using he
  obtain ⟨M, hM, hApart, W', _, _, hW', hcover⟩ := lngC_push_match P D hD.physical.omitted
    hD.launch.size E (fun e hm => ⟨(he e hm).1, (he e hm).2.1, (he e hm).2.2.1⟩)
  have hMc : (M.card:ℝ) ≤ ξ*k := hmatch M hApart (fun e hm => (he e (hM hm)).2.2.2)
  let Z := W ∪ W'
  have hZ : (Z.card:ℝ) ≤ (c*ξ)*k := by
    have hWc : (W'.card:ℝ) ≤ 2 * (P.m₀:ℝ) * M.card := by exact_mod_cast hW'
    calc
      _ ≤ (W.card:ℝ) + W'.card := by exact_mod_cast Finset.card_union_le W W'
      _ ≤ ξ*k + 2 * (P.m₀:ℝ) * (ξ*k) :=
        add_le_add hW (hWc.trans (mul_le_mul_of_nonneg_left hMc (by positivity)))
      _ = _ := by unfold c; ring
  have hZε : (Z.card:ℝ) ≤ ε*k := hZ.trans
    (mul_le_mul_of_nonneg_right (hcξ ▸ min_le_left ε (θ/2)) hk₀)
  have hZθ : (Z.card:ℝ) ≤ (θ/2)*k := hZ.trans
    (mul_le_mul_of_nonneg_right (hcξ ▸ min_le_right ε (θ/2)) hk₀)
  let Y := live D.O (fun i => ∃ l ∈ Z, lngC_LateVisit P D b A i l)
  let S := live D.O (fun i => ∃ l ∉ D.O, l≠i ∧ (l∈W ∨ Q l) ∧ lngC_LateVisit P D b A i l)
  have hsub : S ⊆ Z ∪ Y := by
    intro i hi
    simp only [S, live, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨hiO, l, hlO, hne, hWQ, hvisit⟩ := hi
    have hcases : i ∈ Z ∨ l ∈ Z := by
      rcases hWQ with h | h
      · exact Or.inr (Finset.mem_union_left _ h)
      · have hiE : (i,l) ∈ E := by
          simp only [E, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hiO, hlO, hne.symm, h, hvisit⟩
        exact (hcover (i,l) hiE).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
    rcases hcases with h | h
    · exact Finset.mem_union_left _ h
    · apply Finset.mem_union_right
      simp only [Y, live, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hiO, l, h, hvisit⟩
  have hy : (Y.card:ℝ) ≤ cap (N:=N) P (Z.card + A.card) (16*(P.Lv N)^2*Z.card*μ) :=
    lngC_late_extra hN P hκ hm D hD.box hD.lists.two b hb A hA Z hc
  have hlen : (Z.card:ℝ) + A.card ≤ (ε + 2*s)*k := by
    have h := mul_nonneg (dps_sc_pos hN (-(2*P.κ))).le hk₀
    change 0 ≤ s*k at h
    linarith [hZε, show (A.card:ℝ) ≤ s*k from ha]
  have hμ : 16*(P.Lv N)^2*Z.card*μ ≤ s*k := by
    have hnon : 0 ≤ 16*(P.Lv N)^2*(Z.card:ℝ) := by positivity
    have hlast := (lngC_late_products hN P hκ (h16 N (by omega))).2.2.2
    have hz : (Z.card:ℝ) ≤ k := hZε.trans (mul_le_of_le_one_left hk₀ hε₁)
    let m := sc (-85/1000) N
    have hm₀ : 0 ≤ m := (dps_sc_pos hN _).le
    calc
      _ ≤ (16*(P.Lv N)^2*(Z.card:ℝ))*(m*R) := mul_le_mul_of_nonneg_left hmean hnon
      _ = 16*(P.Lv N)^2*(m*R)*Z.card := by ring
      _ ≤ (16*(P.Lv N)^2*(m*sc (12/1000) N))*k :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR.2 hm₀)
          (by positivity)) hz (Nat.cast_nonneg _) (by positivity [dps_sc_pos hN (12/1000)])
      _ ≤ _ := mul_le_mul_of_nonneg_right hlast hk₀
  have hy' := hy.trans (hcap N (by omega) hN k _ _ hk hlen hμ)
  calc
    _ ≤ (Z.card:ℝ) + Y.card := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le Z Y)
    _ ≤ (θ/2)*k + (θ/2)*k := add_le_add hZθ hy'
    _ = _ := by ring

end ChaosF.Proofs
