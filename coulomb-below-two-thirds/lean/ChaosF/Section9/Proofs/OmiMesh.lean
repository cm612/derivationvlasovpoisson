module

public import ChaosF.Section9.Proofs.OmiPhysical
public import ChaosF.Section7.Proofs.OutFarRef

/-! # Deterministic left-endpoint testing along a physical solution -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- A grid with spacing (N^{-10}), clamped at its right endpoint. -/
theorem omi_mesh_cover {N : ℕ} (hN : 2 ≤ N) {l r : ℝ} (hlr : l ≤ r) :
    ∃ S : Finset ℝ, (S.card : ℝ) ≤ (r - l + 2) * (N : ℝ) ^ (10 : ℕ) ∧
      (∀ s ∈ S, s ∈ Icc l r) ∧
      ∀ u ∈ Icc l r, ∃ s ∈ S, s ≤ u ∧ u - s ≤ (N : ℝ) ^ (-10 : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  let σ := (N : ℝ) ^ (-10 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hNpos _
  let m := ⌈(r - l) / σ⌉₊
  let node := fun j : ℕ => min r (l + (j : ℝ) * σ)
  let S := (Finset.range (m + 1)).image node
  refine ⟨S, ?_, ?_, ?_⟩
  · have hcard : S.card ≤ m + 1 := Finset.card_image_le.trans_eq (Finset.card_range _)
    have hm : (m : ℝ) < (r - l) / σ + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hlr) hσ.le)
    have hσinv : (r - l) / σ = (r - l) * (N : ℝ) ^ (10 : ℕ) := by
      dsimp only [σ]
      rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hNpos.le, Real.rpow_natCast, div_inv_eq_mul]
    have hn10 : 1 ≤ (N : ℝ) ^ (10 : ℕ) := one_le_pow₀ hN1
    have hcardReal : (S.card : ℝ) ≤ m + 1 := by exact_mod_cast hcard
    rw [hσinv] at hm
    linarith
  · intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact ⟨le_min hlr (le_add_of_nonneg_right (by positivity : 0 ≤ (j : ℝ) * σ)),
      min_le_left _ _⟩
  · intro u hu
    let j := ⌊(u - l) / σ⌋₊
    have hj : (j : ℝ) ≤ (u - l) / σ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hu.1) hσ.le)
    have hjr : (j : ℝ) ≤ (m : ℝ) := hj.trans ((div_le_div_of_nonneg_right
      (show u - l ≤ r - l by linarith [hu.2]) hσ.le).trans (Nat.le_ceil _))
    have hidx : j ≤ m := by exact_mod_cast hjr
    have hleft := (le_div_iff₀ hσ).mp hj
    have hright := (div_lt_iff₀ hσ).mp (show (u - l) / σ < j + 1 from Nat.lt_floor_add_one _)
    refine ⟨node j, Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hidx), rfl⟩, ?_⟩
    have heq : node j = l + (j : ℝ) * σ := min_eq_right (by linarith [hu.2])
    rw [heq]
    change _ ∧ _ ≤ σ
    constructor <;> linarith

/-- To test all times it suffices to test static samples at confidence a+1, provided
the conclusion is stable under the displacement accrued since the last sample. -/
theorem omi_tested (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : ℝ → Config N → Prop,
    (∀ s ∈ Icc 0 E.T, ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f s N) G ∧
      ∀ X ∈ G, ∀ t ∈ Icc s E.T, t - s ≤ (N : ℝ) ^ (-10 : ℝ) →
        ∀ Y : Config N, (∀ i, ‖(Y i).1 - (X i).1‖ ≤ charge N ^ 5) → Q t Y) →
    Tested (N := N) E a 11 fun Z te => ∀ t ∈ Icc 0 te, Q t (Z t) := by
  obtain ⟨Ns, hs⟩ := out_speed_good T pad Cf cf a ha
  obtain ⟨Nt, ht⟩ := exists_nat_ge (T + 2)
  refine ⟨max Ns Nt, ?_⟩
  intro E hE hT N hN₀ hN Q h
  subst T
  have hTN : E.T + 2 ≤ (N : ℝ) := ht.trans (by exact_mod_cast (show Nt ≤ N by omega))
  obtain ⟨S, hsize, hS, hcover⟩ := omi_mesh_cover hN hE.data.T_pos.le
  have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ (11 : ℕ) := by
    refine hsize.trans ?_
    rw [sub_zero, pow_succ (N : ℝ) 10, mul_comm _ (N : ℝ)]
    exact mul_le_mul_of_nonneg_right hTN (by positivity)
  have hgood (s : ℝ) : ∃ A : Set (Config N), s ∈ S →
      SampleGood a 1 (productLaw E.f s N) A ∧
      ∀ Z : ℝ → Config N, E.Solution Z → Z s ∈ A →
        ∀ t ∈ Icc s E.T, t - s ≤ (N : ℝ) ^ (-10 : ℝ) → Q t (Z t) := by
    by_cases hmem : s ∈ S
    · obtain ⟨G, hG, hg⟩ := h s (hS s hmem)
      obtain ⟨H, hH, hh⟩ := hs E hE rfl N (by omega) hN s (hS s hmem)
      refine ⟨G ∩ H, fun _ => ⟨out_grid_inter hN _ _ _ _ hG hH, ?_⟩⟩
      intro Z hZ hz t ht hgap
      exact hg _ hz.1 t ht hgap _ fun i => omi_physical_modulus hE hN hZ ht.1 hgap i (hh _ hz.2 i)
    · exact ⟨∅, fun hm => False.elim (hmem hm)⟩
  choose A hA using hgood
  refine ⟨S, A, hcard, fun s hm => ⟨hS s hm, (hA s hm).1⟩, ?_⟩
  intro te hte Z hZ hp t ht
  obtain ⟨l, rfl⟩ := hte
  have htT := ht.2.trans (min_le_left _ _)
  obtain ⟨s, hm, hst, hgap⟩ := hcover t ⟨ht.1, htT⟩
  exact (hA s hm).2 Z hZ (hp s hm (hst.trans ht.2)) t ⟨hst, htT⟩ hgap

end ChaosF.Proofs
