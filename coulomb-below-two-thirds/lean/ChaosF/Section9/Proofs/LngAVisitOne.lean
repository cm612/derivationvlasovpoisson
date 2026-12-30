module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section9.Proofs.LngAVisitCount
public import ChaosF.Section9.Proofs.LngAVisitMass
public import ChaosF.Section9.Proofs.TubeCounts

/-! # Part F, Section 9: the ordinary one-visit bound for prescribed lists -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical
open scoped ENNReal

lemma lngA_one_threshold {pad Cf : ℝ} (hpad : 0 < pad) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      4 * sc xT N ≤ pad / 2 ∧ sc xT N ≤ 1 / 21 ∧
      3 * sc xT N ≤ 1 ∧ 3 * sc xT N < pad ∧ max 1 Cf * (3 * sc xT N) ≤ 1 / 21 := by
  let ε := min (pad / 16) (1 / (63 * max 1 Cf))
  have hA : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := tube_xT_small ε (lt_min (by positivity) (by positivity))
  refine ⟨N₀, fun N hN _ => ?_⟩
  have hH := hN₀ N hN
  have hp : sc xT N ≤ pad / 16 := hH.trans (min_le_left _ _)
  have hq : sc xT N ≤ 1 / (63 * max 1 Cf) := hH.trans (min_le_right _ _)
  have hg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21 := by
    have hmul := (le_div_iff₀ (show 0 < 63 * max 1 Cf by positivity)).mp hq
    nlinarith
  have hsc : 0 ≤ sc xT N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h3 := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) Cf) (show 0 ≤ 3 * sc xT N by positivity)
  refine ⟨by linarith, by linarith, by linarith, by linarith, hg⟩

/-- The probability constant and the rounding loss fit within the remaining exponent. -/
lemma lngA_one_absorb {κ C : ℝ} (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      (N : ℝ) ^ (κ / 2) * (C * ((N : ℝ) ^ (κ / 20)) ^ 4 * 128) ≤ (N : ℝ) ^ κ := by
  obtain ⟨N₀, hN₀⟩ := sp_absorb (128 * C) (3 * κ / 10) (by linarith)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK : ((N : ℝ) ^ (κ / 20)) ^ 4 = (N : ℝ) ^ (κ / 5) := by
    rw [← Real.rpow_mul_natCast hNpos.le]
    congr 1
    push_cast
    ring
  rw [hK]
  calc
    _ = (128 * C) * ((N : ℝ) ^ (κ / 2) * (N : ℝ) ^ (κ / 5)) := by ring
    _ ≤ (N : ℝ) ^ (3 * κ / 10) * ((N : ℝ) ^ (κ / 2) * (N : ℝ) ^ (κ / 5)) :=
      mul_le_mul_of_nonneg_right (hN₀ N hN) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]
      congr 1
      ring

theorem lngA_visit_one (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C →
      ∀ f : ℝ → Phase → ℝ, BaseData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase,
      ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧
        ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
          (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) →
          ∀ Lst : Finset VisitTest, (∀ τ ∈ Lst, LOk P D τ) →
            ((live D.O fun i => ∃ τ ∈ Lst, ∃ u, Hits P D τ u i).card : ℝ) ≤
              cap (N := N) P Lst.card (N * ∑ τ ∈ Lst, τ.mean) := by
  by_cases hpos : 0 < pad ∧ 0 < Cf ∧ 0 < cf
  swap
  · refine ⟨1, one_pos, 0, ?_⟩
    intro P _ _ _ _ f hf
    exact (hpos ⟨hf.pad_pos, hf.C_pos, hf.c_pos⟩).elim
  obtain ⟨hpad, hCf, hcf⟩ := hpos
  obtain ⟨M, hM0, hM⟩ := vp_vel_lint cf hcf
  let Cv := lngA_visit_coeff Cf M
  have hCv : 0 < Cv := (lngA_visit_constant hCf.le hM0).1
  obtain ⟨NH, hNH⟩ := lngA_one_threshold (Cf := Cf) hpad
  obtain ⟨NA, hNA⟩ := lngA_one_absorb (C := Cv) hκ
  obtain ⟨C, hC, NC, hNC⟩ := lngA_single_count a (κ / 2) ha (by linarith) m
  refine ⟨C, hC, max NH (max NA NC), ?_⟩
  intro P _ hPm hPκ hPC f hf φ hφ N hN hN2 t₀ ht
  obtain ⟨hH4, hHsmall, hH1, hHpad, hHg⟩ := hNH N (by omega) hN2
  let K := (N : ℝ) ^ (κ / 20)
  have hK : 1 ≤ K := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by positivity)
  have hPK : P.Lv N = K := by unfold Pm.Lv K; rw [hPκ]
  let Γ := lngA_long_grid φ t₀ (sc xT N) N m
  let A (τ : VisitTest) : Set Phase := {z | ∃ u, τ.Hit φ t₀ (K + 1) u z}
  let ν := RepulsiveChaos.markLaw f t₀
  obtain ⟨hν, hprod⟩ := dns_markLaw_facts hf.toDensData t₀ (vc_t0_win hpad ht)
  obtain ⟨G, hG, hcounts⟩ := hNC N (by omega) hN2 ν hν Γ
    (lngA_long_grid_card φ t₀ (sc xT N) N m hN2) A
  refine ⟨G, ?_, ?_⟩
  · rw [hprod N]
    exact hG
  intro Z hZ D hDφ hDt hDz _ Lst hL
  have hDflow : ReferenceFlow T pad f D.φ := by rwa [hDφ]
  have hDtime : D.t₀ ∈ Icc 0 T := by rwa [hDt]
  obtain ⟨σ, hσ, hσcard, hσmean, hhit⟩ :=
    lngA_long_grid_mean hf hN2 P D hDflow hDtime hH1 hHpad hHg Lst hL
  have hsub : σ ⊆ Γ := by simpa only [hDφ, hDt, hPm, Γ] using hσ
  let S : Set Phase := ⋃ τ ∈ σ, A τ
  have hlabels : live D.O (fun i => ∃ τ ∈ Lst, ∃ u, Hits P D τ u i) ⊆
      Finset.univ.filter (fun i : Fin N => Z i ∈ S) := by
    intro i hi
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨_, τ, hτ, u, hu⟩ := hi
    obtain ⟨γ, hγ, hγhit⟩ := hhit τ hτ
    have hx := hγhit u (D.γ 0 i) hu
    rw [hDφ, hDt, hPK, hDz] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.mem_iUnion₂.mpr ⟨γ, hγ, ⟨u, hx⟩⟩⟩
  have heq : S = {z | ∃ τ ∈ σ, ∃ u, τ.Hit φ t₀ (K + 1) u z} := by
    ext z
    simp [S, A]
  have hmσ : 0 ≤ ∑ τ ∈ σ, τ.mean := by
    apply Finset.sum_nonneg
    intro τ hτ
    obtain ⟨hl, hu, _⟩ := lngA_grid_ok_facts hN2 (lngA_long_grid_mem_ok (hsub hτ))
    exact vp_mean_nonneg τ hl hu.le
  have hmL : 0 ≤ ∑ τ ∈ Lst, τ.mean := by linarith
  have hmass : ν S ≤ ENNReal.ofReal (Cv * K ^ 4 * (128 * ∑ τ ∈ Lst, τ.mean)) := by
    rw [heq]
    exact (lngA_visit_grid_mass hf hφ ht hH4 hHsmall hK hM0 hM hN2 σ hsub).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hσmean (by positivity)))
  have hmassReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (by positivity)] at hmassReal
  have hscaled : (N : ℝ) ^ (κ / 2) * ((N : ℝ) * (ν S).toReal) ≤
      (N : ℝ) ^ κ * ((N : ℝ) * ∑ τ ∈ Lst, τ.mean) := by
    calc
      _ ≤ (N : ℝ) ^ (κ / 2) * ((N : ℝ) * (Cv * K ^ 4 * (128 * ∑ τ ∈ Lst, τ.mean))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmassReal (by positivity)) (by positivity)
      _ = ((N : ℝ) ^ (κ / 2) * (Cv * K ^ 4 * 128)) * ((N : ℝ) * ∑ τ ∈ Lst, τ.mean) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hNA N (by omega) hN2) (by positivity)
  have hcard : (σ.card : ℝ) ≤ Lst.card := by exact_mod_cast hσcard
  have hterm : 0 ≤ (Lst.card : ℝ) + likelihoodScale N / logScale N +
      (N : ℝ) ^ κ * ((N : ℝ) * ∑ τ ∈ Lst, τ.mean) :=
    add_nonneg (add_nonneg (Nat.cast_nonneg _)
      (div_nonneg (by unfold likelihoodScale; positivity) ((vc_L_ge_one hN2).trans' zero_le_one)))
      (by positivity)
  calc
    _ ≤ ((Finset.univ.filter fun i : Fin N => Z i ∈ S).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hlabels
    _ ≤ C * (σ.card + likelihoodScale N / logScale N + (N : ℝ) ^ (κ / 2) * (N * (ν S).toReal)) :=
      hcounts Z hZ σ hsub
    _ ≤ C * (Lst.card + likelihoodScale N / logScale N + (N : ℝ) ^ κ * (N * ∑ τ ∈ Lst, τ.mean)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcard le_rfl) hscaled) hC.le
    _ ≤ _ := by
      unfold cap
      rw [hPκ]
      exact mul_le_mul_of_nonneg_right hPC hterm

end ChaosF.Proofs
