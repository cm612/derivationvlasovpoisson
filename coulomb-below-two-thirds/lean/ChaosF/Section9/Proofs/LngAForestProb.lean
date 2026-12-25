module

public import ChaosF.Section9.Proofs.LngAForestSum
public import ChaosF.Section3.Proofs.ForestTwo
public import ChaosF.Section7.Proofs.PthScales

/-! # Excluding forests with few roots on a common sample (L10994–11030) -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs
open S3

lemma lngA_forest_prob {α : Type} (m m₀ : ℕ) (c a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ k : ℝ, likelihoodScale N ≤ k →
    ∀ (ν : Measure Phase) [IsProbabilityMeasure ν] (Γ : Finset α) (V : Finset Pos)
      (ok : Finset α → Prop) (E : Finset α → ∀ s : ℕ, Set (Pos × (Fin (s + 1) → Phase))),
    (∀ σ s, MeasurableSet (E σ s)) →
    Γ.card ≤ (2*N)^(14*m+35) → V.card ≤ (2*N)^(14*m+35) →
    (∀ σ ⊆ Γ, ok σ →
      ∃ b : ℕ → ℝ≥0∞,
        (∀ s < m₀, ∀ v : Pos, Measure.pi (fun _ : Fin (s + 1) => ν)
          {y | (v, y) ∈ E σ s} ≤ b s) ∧
        ∑ s ∈ range m₀, (N : ℝ≥0∞) ^ (s + 1) * b s ≤ ENNReal.ofReal (sc (-c) N)) →
    ∃ G : Set (Config N), SampleGood a 1 (Measure.pi (fun _ : Fin N => ν)) G ∧
      ∀ Z ∈ G, ∀ σ ⊆ Γ, ok σ → (σ.card : ℝ) ≤ (N : ℝ)^(-(2*c)) * k →
      ∀ W ⊆ V, (W.card : ℝ) ≤ γ*k → ∀ r n : ℕ, (r : ℝ) ≤ γ*k → (n : ℝ) ≤ k →
      k/2 - γ*k ≤ (n : ℝ) * m₀ → ¬ lngA_fev m₀ (E σ) W r n Z := by
  have hM : (0 : ℝ) < (m₀ : ℝ) + 1 := by positivity
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = c / (16 * ((m₀ : ℝ) + 1) * (14 * (m : ℝ) + 38)) := ⟨_, rfl⟩
  have hX0 : 0 < X := by rw [hXdef]; positivity
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = min (1 / 4) X := ⟨_, rfl⟩
  have hγpos : 0 < γ := by rw [hγdef]; exact lt_min (by norm_num) hX0
  have hγ0 : 0 ≤ γ := hγpos.le
  have hγ1 : γ ≤ 1 / 4 := by rw [hγdef]; exact min_le_left _ _
  have hγ2 : γ * (14 * (m : ℝ) + 38) ≤ c / (16 * ((m₀ : ℝ) + 1)) := by
    have h1 : γ ≤ X := by rw [hγdef]; exact min_le_right _ _
    have h2 : X * (14 * (m : ℝ) + 38) = c / (16 * ((m₀ : ℝ) + 1)) := by
      rw [hXdef]; field_simp
    calc γ * (14 * (m : ℝ) + 38) ≤ X * (14 * (m : ℝ) + 38) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := h2
  obtain ⟨N₂, hN₂⟩ := fo2_logScale_ge (((a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1)) / c)
  obtain ⟨N₁,hN₁⟩ := pth_log_small (14 * (m : ℝ) + 37) (2*c) 1 (by positivity)
  refine ⟨γ,hγpos,N₁ + N₂,?_⟩
  intro N hN hN2 k hk1 ν _ Γ V ok E hE hΓ hV hpair
  have hNL : N₂ ≤ N := by omega
  have hlik1 : 1 ≤ likelihoodScale N := fo2_lik_one N (by omega)
  have hk0 : 0 ≤ k := (zero_le_one.trans hlik1).trans hk1
  have hL : ((a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1)) / c ≤ logScale N := hN₂ N hNL
  have hL0 : 0 ≤ logScale N := by
    rw [fo_logScale]
    apply Real.log_nonneg
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have hcL : (a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1) ≤ c * logScale N := by
    have h1 : c * (((a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1)) / c) =
        (a + 5) * (16 * ((m₀ : ℝ) + 1)) + 2 * ((m₀ : ℝ) + 1) := by field_simp
    have h2 := mul_le_mul_of_nonneg_left hL hc.le
    linarith
  have hLc : 2 * ((m₀ : ℝ) + 1) ≤ c * logScale N := by nlinarith
  have hLa : a + 5 ≤ c * logScale N / (16 * ((m₀ : ℝ) + 1)) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hlc : Real.log (fo2_c N m) ≤ (14 * (m : ℝ) + 37) * logScale N := fo2_log_c N m hN2
  let F := (N : ℝ)^(-(2*c)) * k
  have hF : 0 ≤ F := by unfold F; positivity
  have hFk : F * Real.log (fo2_c N m) ≤ k := by
    have h1 := hN₁ N (by omega)
    rw [pow_one] at h1
    refine (mul_le_mul_of_nonneg_left hlc hF).trans ?_
    unfold F
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    calc
      _ = k * ((14 * (m : ℝ) + 37) * logScale N / (N : ℝ)^(2*c)) := by ring
      _ ≤ k * 1 := mul_le_mul_of_nonneg_left (by linarith) hk0
      _ = k := mul_one k
  let U : Set (Config N) := ⋃ ty ∈ lngA_ftypes Γ V m₀ k γ F ok,
    {Z | lngA_fev (N := N) m₀ (E ty.1) ty.2.1 ty.2.2.1 ty.2.2.2 Z}
  have hbad := lngA_fbad ν Γ V ok E hE N m m₀ k γ c F hN2 hk0 hγ0 hγ1 hc hLc hF hFk hΓ hV hpair
  have hexp := fo2_exponent m m₀ k (likelihoodScale N) (logScale N) a c γ
    (Real.log (fo2_c N m)) ha hk0 hk1 hL0 hc hγ0 hγ1 hγ2 hlc hLa
  have hmeas : Measure.pi (fun _ : Fin N => ν) U ≤
      ENNReal.ofReal (Real.exp (-(a + 1) * likelihoodScale N)) := by
    refine hbad.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    linarith
  refine ⟨(toMeasurable (Measure.pi (fun _ : Fin N => ν)) U)ᶜ, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨(measurableSet_toMeasurable _ _).compl, ?_⟩
    rw [compl_compl, measure_toMeasurable, one_mul]
    exact hmeas.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith)))
  · intro Z hZ
    have hZU : Z ∉ U := fun h => hZ (subset_toMeasurable _ _ h)
    intro σ hσ hok hcard W hW hcW r n hr hn hmn hev
    apply hZU
    refine Set.mem_iUnion₂.mpr ⟨(σ,W,r,n), Finset.mem_filter.mpr ⟨?_, hmn, hok⟩, hev⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hσ,hcard⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hW,hcW⟩,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr)),
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hn))⟩⟩⟩

end ChaosF.Proofs
