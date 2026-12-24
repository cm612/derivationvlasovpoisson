module

public import ChaosF.Section3.Proofs.RegCrossJ
public import ChaosF.Section3.Proofs.RegCount
public import ChaosF.Section3.Proofs.RegHyp

/-! # Part F, Section 3: the field `cross` of `RegularBounds` (prefix `rx_`)

`rx_cross_all`: for every target `i` and window `[t₁,t₂]` before the entry of `i`, the impulse `crossI` and the
absolute score work `crossJ` obey the bounds of the field `cross` with exponent `4` in `logScale`. The constant
depends only on `Cf`, `m₀` and `CR`; the threshold `N₀` depends on the datum `f`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rb_Hyp_mono {n : ℕ} {D : Block n} {H : Entries n} {s t : ℝ} (h : rb_Hyp D H s) (hts : t ≤ s) :
    rb_Hyp D H t :=
  fun u hu => h u ⟨hu.1, hu.2.trans hts⟩

/-- Absorption of the `L²` impulse constant into the `L⁴` constant. -/
lemma rx_absorb {K1 C L s Z : ℝ} (hK1 : 0 ≤ K1) (hKC : K1 ≤ C) (hL : 1 ≤ L) (hs : 0 ≤ s) (hZ : 0 ≤ Z) :
    K1 * L ^ 2 * s * Z ≤ C * L ^ 4 * s * Z := by
  have hC0 : 0 ≤ C := hK1.trans hKC
  have hL2one : 1 ≤ L ^ 2 := by nlinarith
  have hL2 : L ^ 2 ≤ L ^ 4 := by
    have := mul_le_mul_of_nonneg_left hL2one (sq_nonneg L)
    nlinarith
  have h1 : K1 * L ^ 2 ≤ C * L ^ 4 := by
    have a1 : K1 * L ^ 2 ≤ C * L ^ 2 := mul_le_mul_of_nonneg_right hKC (sq_nonneg L)
    have a2 : C * L ^ 2 ≤ C * L ^ 4 := mul_le_mul_of_nonneg_left hL2 hC0
    linarith
  calc K1 * L ^ 2 * s * Z = (K1 * L ^ 2) * (s * Z) := by ring
    _ ≤ (C * L ^ 4) * (s * Z) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hs hZ)
    _ = C * L ^ 4 * s * Z := by ring

/-- Monotonicity of the constant with the factor `L⁴ s Z` fixed. -/
lemma rx_absorb0 {K C L s Z : ℝ} (hKC : K ≤ C) (h0 : 0 ≤ L ^ 4 * s * Z) :
    K * L ^ 4 * s * Z ≤ C * L ^ 4 * s * Z := by
  calc K * L ^ 4 * s * Z = K * (L ^ 4 * s * Z) := by ring
    _ ≤ C * (L ^ 4 * s * Z) := mul_le_mul_of_nonneg_right hKC h0
    _ = C * L ^ 4 * s * Z := by ring

/-- The field `cross` of `RegularBounds` with exponent `4`, uniform in the window and the target. -/
lemma rx_cross_all (T pad Cf cf : ℝ) : ∃ K : ℝ, 0 < K ∧ ∀ m₀ : ℕ, ∀ CR : ℝ, 0 < CR →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N →
      ∀ D : Block N, D.Physical T pad f → D.tf < pad → D.m₀ = m₀ →
      RefTests D.φ D.t₀ D.β D.k (D.γ 0) m₀ K CR D.O →
      ∀ H : Entries N, H.IsHistory D →
      ∀ i : Fin N, ∀ t₁ t₂ : ℝ, t₁ ∈ Icc 0 D.tf → t₂ ∈ Icc t₁ D.tf → t₂ ≤ H.entry D i → rb_Hyp D H t₂ →
        H.crossI D t₁ t₂ i ≤ C * logScale N ^ 4 * (charge N / D.ε) *
            (1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i) ∧
          H.crossJ D f t₁ t₂ i ≤ C * logScale N ^ 4 * (charge N / D.ε) *
            (1 + (t₂ - t₁) / H.hi D t₂ i) := by
  obtain ⟨K, hK, hP⟩ := rc_count T pad Cf cf
  refine ⟨K, hK, fun m₀ CR hCR => ?_⟩
  obtain ⟨Cc, hCc, N₅, hN5⟩ := hP m₀ CR hCR
  set C : ℝ := 16 * Real.pi * Cc * (4 * (rxK + 3)) +
    32 * Real.pi * (max Cf 0 * (101 / 100)) * (rxK + 2) * Cc with hCdef
  have hK1 : 0 ≤ 16 * Real.pi * Cc * (4 * (rxK + 3)) := by
    have := rxK_nonneg
    positivity
  have hK2 : 0 ≤ 32 * Real.pi * (max Cf 0 * (101 / 100)) * (rxK + 2) * Cc := by
    have := rxK_nonneg
    have hm0 : 0 ≤ max Cf 0 := le_max_right _ _
    have : 0 ≤ max Cf 0 * (101 / 100) := mul_nonneg hm0 (by norm_num)
    positivity
  have hCpos : 0 < C := by
    have h1 : 0 < 16 * Real.pi * Cc * (4 * (rxK + 3)) := by
      have := rxK_nonneg
      have : 0 < 4 * (rxK + 3) := by linarith
      positivity
    linarith
  obtain ⟨N₁, hN1⟩ := rs_speed_general T pad Cf cf
  obtain ⟨N₂, hN2⟩ := rs_speed_nonsec T pad Cf cf
  obtain ⟨N₃, hN3⟩ := rs_speed_prim_sec T pad Cf cf
  obtain ⟨N₄, hN4⟩ := rx_pair_threshold Cf
  refine ⟨C, hCpos, N₁ + N₂ + N₃ + N₄ + N₅ + 2, fun f hC N hN D hD hpad hm R H hH i t₁ t₂ ht₁ ht₂ hti hrb => ?_⟩
  have hsN1 : N₁ ≤ N := by omega
  have hsN2 : N₂ ≤ N := by omega
  have hsN3 : N₃ ≤ N := by omega
  have hsN4 : N₄ ≤ N := by omega
  have hsN5 : N₅ ≤ N := by omega
  have hn2 : 2 ≤ N := by omega
  have hN1N : 1 ≤ N := by omega
  have hR' : RefTests D.φ D.t₀ D.β D.k (D.γ 0) D.m₀ K CR D.O := by rw [hm]; exact R
  have hsm : 8 * sc eds N + 4 * max Cf 0 * sc eH N ≤ 1 / 100 * sc eUm N := hN4 N hsN4
  have hs : 0 ≤ charge N / D.ε :=
    div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (block_eps_pos D hn2).le
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hn2
  have hLnn : 0 ≤ logScale N := by linarith
  have hC0 : 0 ≤ C := hCpos.le
  have hD' : 0 ≤ (t₂ - t₁) / H.hi D t₂ i := by
    have hhi : 0 < H.hi D t₂ i := lt_of_lt_of_le (rs_sc_pos ehs N (by omega)) (le_max_left _ _)
    exact div_nonneg (by linarith [ht₂.1]) hhi.le
  by_cases hO : i ∈ D.O
  · -- an omitted label enters at time zero, so the window is degenerate
    have hent : H.entry D i = 0 := by unfold Entries.entry; simp [hO]
    have hz2 : t₂ = 0 := by linarith [ht₁.1, ht₂.1, hti, hent]
    have hz1 : t₁ = 0 := by linarith [ht₁.1, ht₂.1, hti, hent]
    have hsame : t₁ = t₂ := by linarith
    have hL0 : H.crossI D t₁ t₂ i = 0 := by
      rw [hsame]; unfold Entries.crossI; simp
    have hJ0 : H.crossJ D f t₁ t₂ i = 0 := by
      rw [hsame]; unfold Entries.crossJ; simp
    have hsc : 0 ≤ 1 / sc (if D.kind i = Cls.primary then eU else eUm) N :=
      one_div_nonneg.2 (rs_sc_pos _ N hN1N).le
    have hhi : 0 < H.hi D t₂ i := lt_of_lt_of_le (rs_sc_pos ehs N hN1N) (le_max_left _ _)
    have hz : (t₂ - t₁) / H.hi D t₂ i = 0 := by rw [hsame, sub_self, zero_div]
    rw [hL0, hJ0]
    refine ⟨?_, ?_⟩
    · refine mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) hs) ?_
      linarith
    · refine mul_nonneg (mul_nonneg (mul_nonneg hC0 (by positivity)) hs) ?_
      linarith
  · -- the window of a non-omitted target
    have hcount : ∀ l : ℕ, ∀ U : ℝ, U = 2 ^ l * sc eUm N → U ≤ (N : ℝ) ^ 5 →
        ((Finset.univ.filter (fun j : Fin N => (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) ∧
            U ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ∧ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ ≤ 2 * U)).card : ℝ) ≤
          Cc * logScale N * (1 + (t₂ - t₁) * U / H.hi D t₂ i) :=
      fun l U hU hU5 => hN5 f hC N hsN5 D hD hpad hm R H hH t₂ hrb ht₂.2 i hO hti l U hU hU5 t₁ t₂
        ht₁.1 ht₂.1 le_rfl
    have hlowG : ∀ j : Fin N, (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) →
        sc eUm N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
      rintro j ⟨u, hu, hj⟩
      have hm' := (rx_mem_partners D H).1 hj
      have hu' : u ∈ Icc 0 D.tf := ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩
      have hent := (rg_notmem_cur_iff D H j hu'.2).1 hm'.1
      exact hN1 f hC N hsN1 D H hD hpad hH hu' i j (hu.2.trans hti) hent.2.le hm'.2.2.2 hm'.2.1
    have hlowT : D.kind i = Cls.primary → ∀ j : Fin N, (∃ u ∈ Icc t₁ t₂, j ∈ H.partners D u i) →
        sc eU N ≤ ‖(D.γ 0 i).2 - (D.γ 0 j).2‖ := by
      intro hprim j hj'
      obtain ⟨u, hu, hj⟩ := hj'
      have hm' := (rx_mem_partners D H).1 hj
      have hu' : u ∈ Icc 0 D.tf := ⟨ht₁.1.trans hu.1, hu.2.trans ht₂.2⟩
      have hent := (rg_notmem_cur_iff D H j hu'.2).1 hm'.1
      have hui : u ≤ H.entry D i := hu.2.trans hti
      by_cases hkj : D.kind j = Cls.secondary
      · exact hN3 f hC N hsN3 D H hD hpad hH hu' i j hprim hkj hui hent.2 hm'.2.2.2 hm'.2.1 hR'
      · have hki : D.kind i ≠ Cls.secondary := by rw [hprim]; decide
        exact hN2 f hC N hsN2 D H hD hpad hH hu' i j hki hkj hui hent.2.le hm'.2.2.2 hm'.2.1
    have hI : H.crossI D t₁ t₂ i ≤ 16 * Real.pi * (charge N / D.ε) * Cc *
        (4 * (rxK + 3) * logScale N ^ 2 *
          (1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i)) := by
      by_cases hprim : D.kind i = Cls.primary
      · rw [if_pos hprim]
        have hab : sc eUm N ≤ sc eU N := by
          have h0 : 0 ≤ lStar * eP := by unfold lStar eP eta; norm_num
          exact rg_sc_le (by unfold eUm; linarith) N hN1N
        have hcount' := hcount
        exact rx_I_gen hC hn2 hsm D H hH hD hpad hR' ht₁.1 ht₂.1 ht₂.2 i hO hti (sc eU N)
          (rs_sc_pos eU N hN1N) hab (hlowT hprim) Cc hCc hcount'
      · rw [if_neg hprim]
        exact rx_I_gen hC hn2 hsm D H hH hD hpad hR' ht₁.1 ht₂.1 ht₂.2 i hO hti (sc eUm N)
          (rs_sc_pos eUm N hN1N) le_rfl hlowG Cc hCc hcount
    have hJ : H.crossJ D f t₁ t₂ i ≤ 32 * Real.pi * (Cf * (101 / 100)) * (rxK + 2) * Cc *
        logScale N ^ 4 * (charge N / D.ε) * (1 + (t₂ - t₁) / H.hi D t₂ i) :=
      rx_J_gen hC hn2 hsm D H hH hD hpad hR' ht₁.1 ht₂.1 ht₂.2 i hO hti hlowG Cc hCc hcount
    have hK1C : 16 * Real.pi * Cc * (4 * (rxK + 3)) ≤ C := by linarith [hK2, hCdef]
    have hK2C : 32 * Real.pi * (Cf * (101 / 100)) * (rxK + 2) * Cc ≤ C := by
      have hcf : Cf * (101 / 100) ≤ max Cf 0 * (101 / 100) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by norm_num)
      have hmono : 32 * Real.pi * (Cf * (101 / 100)) * (rxK + 2) * Cc ≤
          32 * Real.pi * (max Cf 0 * (101 / 100)) * (rxK + 2) * Cc := by
        apply mul_le_mul_of_nonneg_right _ hCc.le
        apply mul_le_mul_of_nonneg_right _ (by linarith [rxK_nonneg])
        exact mul_le_mul_of_nonneg_left hcf (by positivity)
      linarith [hK1, hCdef, hmono]
    have hb1 : 0 ≤ 1 / sc (if D.kind i = Cls.primary then eU else eUm) N := by
      apply one_div_nonneg.2
      exact (rs_sc_pos _ N hN1N).le
    have hZ : 0 ≤ 1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i :=
      add_nonneg hb1 hD'
    constructor
    · calc H.crossI D t₁ t₂ i ≤ _ := hI
        _ = (16 * Real.pi * Cc * (4 * (rxK + 3))) * logScale N ^ 2 * (charge N / D.ε) *
            (1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i) := by ring
        _ ≤ C * logScale N ^ 4 * (charge N / D.ε) *
            (1 / sc (if D.kind i = Cls.primary then eU else eUm) N + (t₂ - t₁) / H.hi D t₂ i) :=
          rx_absorb (by positivity) hK1C hL1 hs hZ
    · calc H.crossJ D f t₁ t₂ i ≤ _ := hJ
        _ = (32 * Real.pi * (Cf * (101 / 100)) * (rxK + 2) * Cc) * logScale N ^ 4 *
            (charge N / D.ε) * (1 + (t₂ - t₁) / H.hi D t₂ i) := by ring
        _ ≤ C * logScale N ^ 4 * (charge N / D.ε) * (1 + (t₂ - t₁) / H.hi D t₂ i) :=
          rx_absorb0 hK2C (mul_nonneg (mul_nonneg (pow_nonneg hLnn 4) hs) (by linarith))

end ChaosF.Proofs
